import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2739526 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553766936676) (lf 57349) (lf 57349)) (lf 7449600047) (lf 53332555817045) (lf 3195179)) (node (lf 113809185431687) (lf 12819325083) (lf 193520556818524) (lf 3539287)) (node (lf 18790662152) (lf 954875284410613892) (lf 8523735143) (lf 3408255)) (node (lf 30239724199943) (lf 14966989007) (lf 1153060608667254972) (lf 15771959336))) (node (node (lf 4630683653) (lf 401449) (lf 105181121531399715726983244) (lf 3424567)) (node (lf 5570224147) (lf 68723570810909) (lf 1603340847750594628) (lf 3514795)) (node (lf 103914386186389) (lf 4765294601) (lf 202317522370640) (lf 10940022812)) (node (lf 10920688686960707141640) (lf 123709085573265) (lf 141304157634784) (lf 13087719478))) (node (node (lf 4765048839) (lf 1387137825643986964) (lf 123709890863261) (lf 3522881)) (node (lf 46732801187861) (lf 8523341879) (lf 1612349146650951718) (lf 3506535)) (node (lf 303139) (lf 1794255) (lf 2089191) (lf 12080021539)) (node (lf 1433773) (lf 121510599237829) (lf 3457297) (lf 1597547))) (node (node (lf 2751602697) (lf 101717107974313) (lf 12913288357382577635406) (lf 3260747)) (node (lf 3691175943) (lf 21475328048) (lf 1941613) (lf 3539315)) (node (lf 88255274414891845003001860) (lf 15906480325) (lf 8523833435) (lf 1925283)) (node (lf 12685025453) (lf 1540282755446259734) (lf 3490077) (lf 14362173526)))) (node (node (node (node (lf 1335429) (lf 16644882534) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 51133398294557) (lf 3326251)) (node (lf 11745222791) (lf 4094124061) (lf 123709622460577) (lf 3293533)) (node (lf 1270064574820999186) (lf 6912860231) (lf 8523735087) (lf 3539327)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 69826438225983) (lf 100067638165556))) (node (node (lf 13221601413) (lf 97318457409704) (lf 105181121517887267174711324) (lf 3359035)) (node (lf 84672462880915) (lf 139100906021045) (lf 130307766132933) (lf 3309923)) (node (lf 8117288054694580748428) (lf 1477224662940811272) (lf 202317387923504) (lf 13087506460)) (node (lf 1333091880732491784) (lf 5839167571) (lf 3227907) (lf 125356540198966))) (node (node (lf 11208417415) (lf 103366442524820) (lf 139103053717661) (lf 3342661)) (node (lf 117108525670547) (lf 11732696719070832541742) (lf 128108608659625) (lf 3342701)) (node (lf 1351843) (lf 5436448837) (lf 1892535) (lf 1597603)) (node (lf 1532067) (lf 120960776315076) (lf 3277079) (lf 117661971955796))) (node (node (lf 92918464454789) (lf 101717040857256) (lf 123710025162959) (lf 3457359)) (node (lf 47832446984199) (lf 5704884293) (lf 8389501005) (lf 3195259)) (node (lf 125906229469349) (lf 8707854109071898083468) (lf 68727732019293) (lf 16912769148)) (node (lf 15906218149) (lf 136904298930391) (lf 3309861) (lf 139652339056726)))) (node (node (node (node (lf 1335443) (lf 2031851) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 53332555767837) (lf 3375413)) (node (lf 6493974569610265067656) (lf 4094074925) (lf 9445746397716005126304) (lf 3293535)) (node (lf 12550643867) (lf 56630687948871) (lf 69826438094895) (lf 100065222246416)) (node (lf 96218610196615) (lf 6510223437) (lf 1720444884026638398) (lf 123157382692916))) (node (node (lf 7231862348606289805445) (lf 3959873587) (lf 123709890977949) (lf 3211583)) (node (lf 5704425491) (lf 139100905971869) (lf 127558718357668) (lf 3424613)) (node (lf 999887088542466190) (lf 647245) (lf 811091) (lf 125354795368476)) (node (lf 6789194545579406164104) (lf 5839151123) (lf 3326211) (lf 16644489270))) (node (node (lf 1122313) (lf 1499191) (lf 69825498701915) (lf 3408201)) (node (lf 117110136348821) (lf 17114325167) (lf 136355080093864) (lf 3408241)) (node (lf 55528357437477) (lf 6241755205) (lf 16711884985) (lf 14362632278)) (node (lf 3288703013) (lf 990910679573102740) (lf 3473689) (lf 14227955796))) (node (node (lf 95117487743109) (lf 4228358203) (lf 17114603743) (lf 3473749)) (node (lf 12282159239) (lf 5704818693) (lf 68726792233005) (lf 3391869)) (node (lf 6641602578041397330052) (lf 7449747535) (lf 1711436586065559612) (lf 100066832859176)) (node (lf 1433647) (lf 136354476007638) (lf 3309863) (lf 15772418144)))) (node (node (node (node (lf 1409359877) (lf 16913465468) (lf 1409359877) (lf 1409359877)) (lf 401455) (lf 68725718556749) (lf 3506485)) (node (lf 7674638256168252833928) (lf 8389107757) (lf 13060772241828668530722) (lf 3408225)) (node (lf 10478020865789331144716) (lf 118211393151111) (lf 7449976913) (lf 123154966773776)) (node (lf 8486322021408760414342) (lf 794705) (lf 141304358969569) (lf 15772057652))) (node (node (lf 4764803079) (lf 29140480991253) (lf 123709890928845) (lf 3408193)) (node (lf 5704491029) (lf 1564735) (lf 61029808136231) (lf 3359079)) (node (lf 10805813393) (lf 1679555) (lf 2089209) (lf 16644276252)) (node (lf 385069) (lf 1531274456545771540) (lf 3482023) (lf 14362894422))) (node (node (lf 1140924421) (lf 1396146124410372118) (lf 69825364451415) (lf 3539273)) (node (lf 954862087049461892) (lf 175926021685296) (lf 876643) (lf 3506545)) (node (lf 55528894341157) (lf 14832771277) (lf 1153058409375531192) (lf 15302156388)) (node (lf 3020201997) (lf 52232641372183) (lf 3293467) (lf 139652204838996))) (node (node (lf 918828891648401540) (lf 4228341787) (lf 17114587343) (lf 3408215)) (node (lf 1543675913) (lf 11953940565911115702276) (lf 130307497500845) (lf 3506557)) (node (lf 56628003282983) (lf 7449862223) (lf 140754468831452) (lf 123156577386536)) (node (lf 4228243495) (lf 6376087579) (lf 3457321) (lf 126459138850916))))) (node (node (node (node (node (lf 155655) (lf 139653278580836) (lf 155655) (lf 155655)) (lf 91277957943850287122137102) (lf 68725987057755) (lf 3244331)) (node (lf 11745239183) (lf 104466222637210) (lf 193520556818512) (lf 3359067)) (node (lf 18790645768) (lf 1026932878448541828) (lf 7449927759) (lf 3441023)) (node (lf 56628540203047) (lf 16040730831) (lf 2089087) (lf 16644374568))) (node (node (lf 4630814725) (lf 401425) (lf 105180088500219139439820828) (lf 3473719)) (node (lf 82814444134824463330082835) (lf 68723570745373) (lf 1603340847750594596) (lf 3539297)) (node (lf 103914654638229) (lf 5436399625) (lf 202317522370608) (lf 92369446043676)) (node (lf 1333091880732508196) (lf 123709085556881) (lf 3162371) (lf 116560447045686))) (node (node (lf 10134560903) (lf 1387141674136010772) (lf 139103322218653) (lf 3547567)) (node (lf 46732801122309) (lf 8523341871) (lf 13208364209366475784230) (lf 3539303)) (node (lf 319523) (lf 1794243) (lf 2089175) (lf 12080930868)) (node (lf 1417379) (lf 121510599237781) (lf 3522833) (lf 2031811))) (node (node (lf 139273) (lf 136901614297269) (lf 123710025195735) (lf 3293515)) (node (lf 5838659591) (lf 1614019) (lf 8389501029) (lf 3252619)) (node (lf 99517413531813) (lf 13758931085) (lf 8523833403) (lf 2031651)) (node (lf 15906250925) (lf 999917878962077846) (lf 3522845) (lf 15772336214)))) (node (node (node (node (lf 1597573) (lf 138553901154406) (lf 1597573) (lf 1597573)) (lf 11745419407) (lf 68725718605853) (lf 3391789)) (node (lf 13892706439) (lf 8389107771) (lf 9445746397716005191888) (lf 3342685)) (node (lf 1270064576834273307) (lf 6912925767) (lf 7449731119) (lf 10939924496)) (node (lf 88859811120682653817520134) (lf 6510223439) (lf 1720444884832075870) (lf 13087703092))) (node (node (lf 11074183301) (lf 3691421747) (lf 105181121531399715324264476) (lf 3391803)) (node (lf 1220629) (lf 139100906021021) (lf 130307497435301) (lf 3342691)) (node (lf 8117414157133615939732) (lf 180324605132808) (lf 1007715) (lf 116558702215196)) (node (lf 101716705222821) (lf 6107603027) (lf 3252619) (lf 126456051843126))) (node (node (lf 13355901063) (lf 101167217803412) (lf 139103053652125) (lf 3211591)) (node (lf 117110136283283) (lf 12819325111) (lf 136904835915945) (lf 3285391)) (node (lf 1368227) (lf 6241787981) (lf 1761463) (lf 14227767331)) (node (lf 1925307) (lf 120960776315028) (lf 3375385) (lf 123159530176596))) (node (node (lf 1155085) (lf 136351858475176) (lf 15101321431) (lf 3375445)) (node (lf 10256777044238822162438) (lf 6778626117) (lf 8389500973) (lf 3219847)) (node (lf 125905424130181) (lf 1695823) (lf 68726792364093) (lf 17046683683)) (node (lf 15906349229) (lf 136904298930389) (lf 3326245) (lf 125359358771296)))) (node (node (node (node (lf 1597587) (lf 16913358972) (lf 1597587) (lf 1597587)) (lf 3288719401) (lf 68725987057741) (lf 3391797)) (node (lf 7674566190327676371080) (lf 4094074909) (lf 9445746397715736690848) (lf 3318163)) (node (lf 14698127515) (lf 47834057990151) (lf 110621361574202983892762670) (lf 13087408144)) (node (lf 127005338443943) (lf 663629) (lf 1153061708313116862) (lf 125356405981236))) (node (node (lf 1105927) (lf 3691405331) (lf 139103053766869) (lf 3277119)) (node (lf 46732801122323) (lf 139100905906333) (lf 129757741613220) (lf 3457381)) (node (lf 999903581619568790) (lf 745549) (lf 811059) (lf 126454307012636)) (node (lf 8560118009301034123428) (lf 1744981) (lf 3350935) (lf 138550679928886))) (node (node (lf 2751537159) (lf 34638307581975) (lf 53332690001999) (lf 3424585)) (node (lf 117110136283269) (lf 1144019321196298414) (lf 1925227) (lf 3441009)) (node (lf 29139809902597) (lf 7315497029) (lf 141303956185273) (lf 15033172003)) (node (lf 4094042157) (lf 1761367) (lf 3490073) (lf 15772319828))) (node (node (lf 95118293082253) (lf 4094124083) (lf 14967070935) (lf 3490133)) (node (lf 14429642887) (lf 6778560517) (lf 110016824868412175078228012) (lf 3416479)) (node (lf 8412490009117514285188) (lf 6375989319) (lf 14020088513050138345532) (lf 13087604776)) (node (lf 3288719399) (lf 136354476007636) (lf 3375401) (lf 16644833376)))) (node (node (node (node (lf 2483101701) (lf 17047683198) (lf 2483101701) (lf 2483101701)) (lf 3288703017) (lf 51132995575837) (lf 3522869)) (node (lf 1204243) (lf 8389107741) (lf 1876069) (lf 3440993)) (node (lf 10478164980977407000588) (lf 127008023044231) (lf 7449976881) (lf 126453501706256)) (node (lf 1384489) (lf 6510223377) (lf 141304224751841) (lf 16644472884))) (node (node (lf 1543626759) (lf 33538661720085) (lf 139103322218709) (lf 3440961)) (node (lf 3556941829) (lf 4228341815) (lf 1612349146651181126) (lf 3408231)) (node (lf 15100813469) (lf 1794253) (lf 2040039) (lf 139648446742556)) (node (lf 483373) (lf 1531270608053633044) (lf 3514795) (lf 15033983072))) (node (node (lf 2751537157) (lf 1396149973036613654) (lf 69825364418639) (lf 3162443)) (node (lf 1237015) (lf 21475344444) (lf 1007723) (lf 3539313)) (node (lf 55528894275589) (lf 15906513101) (lf 8523849851) (lf 15435874339)) (node (lf 7315234853) (lf 1540282755446358086) (lf 3326235) (lf 123159664394326))) (node (node (lf 918828892453707908) (lf 94905178124558541550665754) (lf 1843297) (lf 3424599)) (node (lf 153933104447496) (lf 125908377247941) (lf 1067481769849749676) (lf 3539325)) (node (lf 30239321546759) (lf 7449731087) (lf 140754468831420) (lf 125355600674856)) (node (lf 3154436111) (lf 104576584825608357357961242) (lf 3506473) (lf 15301697636))))) (node (node (node (node (node (lf 1161947396767268868) (lf 15435915366) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 12819243183) (lf 53332555816989) (lf 3260715)) (node (lf 13892722831) (lf 1548349) (lf 193520556802128) (lf 3178845)) (node (lf 1269787) (lf 1630279) (lf 7449927727) (lf 3473791)) (node (lf 56628540137479) (lf 14027448463) (lf 69827243663455) (lf 138549740404776))) (node (node (lf 10000343173) (lf 97318524493969) (lf 105181121531399715726983196) (lf 3506487)) (node (lf 10134659219) (lf 95509714816837451367415836) (lf 1603336999258325028) (lf 3195235)) (node (lf 121508719730837) (lf 5436383241) (lf 1657385143260282928) (lf 98966515908636)) (node (lf 1333088032240467976) (lf 123159329751244) (lf 3187075) (lf 117659958689846))) (node (node (lf 13355786375) (lf 103916265447573) (lf 139103053717709) (lf 3227973)) (node (lf 83418980840616371454885892) (lf 69823216705591) (lf 1071984270166769830) (lf 3178861)) (node (lf 417827) (lf 1053962173398220994) (lf 2089143) (lf 12214255651)) (node (lf 1925293) (lf 119311307415701) (lf 3391763) (lf 16913031292))) (node (node (lf 335881) (lf 136901614297257) (lf 140202833862875) (lf 3342667)) (node (lf 5838921751) (lf 1630403) (lf 7315693645) (lf 3449251)) (node (lf 125905692598437) (lf 15906611405) (lf 114248139091603012690067514) (lf 2031779)) (node (lf 12684992677) (lf 123709622509781) (lf 3178789) (lf 16644751446)))) (node (node (node (node (lf 1335431) (lf 139653412798566) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 53332555767885) (lf 3457327)) (node (lf 13892968591) (lf 68723570860085) (lf 8302034753247350751392) (lf 3211615)) (node (lf 1270064576834265106) (lf 5839052807) (lf 69826438291535) (lf 92368640737296)) (node (lf 88859811120685952352403462) (lf 663631) (lf 1720444884832075838) (lf 116560312827956))) (node (node (lf 13221666949) (lf 3959857203) (lf 123709890978005) (lf 3244349)) (node (lf 1946329107) (lf 103915996946589) (lf 129757943210180) (lf 3375461)) (node (lf 8117414157133615939724) (lf 180325276237832) (lf 1007699) (lf 117658213859356)) (node (lf 128105521225897) (lf 5704933395) (lf 3260675) (lf 12214689846))) (node (node (lf 13356032135) (lf 103366241058964) (lf 1826911) (lf 3342663)) (node (lf 99516339626117) (lf 17114325179) (lf 136904835899561) (lf 3309935)) (node (lf 1351717) (lf 7315529805) (lf 17249018089) (lf 14228414548)) (node (lf 1053944579064430754) (lf 118761551593620) (lf 3408153) (lf 125358553464916))) (node (node (lf 42333143965709) (lf 136351858458792) (lf 140202833862863) (lf 3391829)) (node (lf 12282159251) (lf 5167947781) (lf 68726792429645) (lf 3309947)) (node (lf 125906229502117) (lf 5436465223) (lf 1711436586065690716) (lf 17046986878)) (node (lf 15906218125) (lf 123159866687700) (lf 3211559) (lf 126458870415456)))) (node (node (node (node (lf 873787397950718084) (lf 17046683755) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719401) (lf 53332555702301) (lf 3424565)) (node (lf 7674638256168252850316) (lf 8389107765) (lf 9445746396616225063072) (lf 3342687)) (node (lf 1286173) (lf 56630687883271) (lf 140203773255855) (lf 116557896908816)) (node (lf 100616656707719) (lf 5436448785) (lf 141304359002361) (lf 126455917625396))) (node (node (lf 1543577607) (lf 1482805) (lf 121510733455517) (lf 3350935)) (node (lf 1946329093) (lf 1135011022429913260) (lf 1062977070777794724) (lf 3506533)) (node (lf 999903581619568782) (lf 1486246157188972620) (lf 679987) (lf 10469859356)) (node (lf 8560081976655523119240) (lf 51132995510293) (lf 3416479) (lf 139650191573046))) (node (node (lf 73735) (lf 1396149973036711974) (lf 69825498701911) (lf 3457353)) (node (lf 810733704834072708) (lf 4228358193) (lf 893035) (lf 3457393)) (node (lf 55528894308389) (lf 7315628109) (lf 141303956054201) (lf 15033720928)) (node (lf 7315267629) (lf 52232641470535) (lf 3522841) (lf 16644735060))) (node (node (lf 112710479126669) (lf 8254890043) (lf 17114587355) (lf 3539285)) (node (lf 14429905047) (lf 55531042086981) (lf 139104127590605) (lf 3441021)) (node (lf 1368103) (lf 7449731143) (lf 1711436585126035516) (lf 116559507521576)) (node (lf 4228259887) (lf 6376104027) (lf 3408169) (lf 138553498501216)))) (node (node (node (node (lf 4630585349) (lf 139654889193596) (lf 4630585349) (lf 4630585349)) (lf 401453) (lf 68725718556701) (lf 3359031)) (node (lf 1543675923) (lf 33538661785629) (lf 59930162520101) (lf 3473761)) (node (lf 10478164998020038606868) (lf 963883583311200390) (lf 7449747505) (lf 16644177936)) (node (lf 26940786663461) (lf 663569) (lf 141304291885304) (lf 138550545711156))) (node (node (lf 2617434119) (lf 1387141674136125476) (lf 123709890928797) (lf 3473729)) (node (lf 5704425477) (lf 8523341883) (lf 1612349146651181094) (lf 3424615)) (node (lf 15100813457) (lf 1925325) (lf 2040023) (lf 11274616867)) (node (lf 483375) (lf 12544200348022960848916) (lf 3547567) (lf 15302418532))) (node (node (lf 73733) (lf 11437260579116744491030) (lf 12913153249393756520526) (lf 3195211)) (node (lf 3691175955) (lf 175926021685296) (lf 1941739) (lf 3359091)) (node (lf 88253503491431971867082756) (lf 14027432077) (lf 8389615707) (lf 15436374118)) (node (lf 7315365933) (lf 1540282755446358038) (lf 3391773) (lf 125358687682646))) (node (node (lf 1171471) (lf 12819341499) (lf 53332690051153) (lf 3473751)) (node (lf 18790662164) (lf 117111747289221) (lf 1135037413930401964) (lf 3359103)) (node (lf 56628540153895) (lf 100949364644900102929432590) (lf 140754468700348) (lf 126455112319016)) (node (lf 7449468967) (lf 122060556427418) (lf 3522857) (lf 15772450916))))) (node (node (node (node (node (lf 1106053) (lf 15772467302) (lf 1106053) (lf 1106053)) (lf 11879702671) (lf 68725718605909) (lf 3309867)) (node (lf 113811198713999) (lf 4094124085) (lf 123710025179345) (lf 3277149)) (node (lf 50029725442067) (lf 5839118407) (lf 8523735119) (lf 3506559)) (node (lf 88858040197222780681601030) (lf 8781650092566125265038) (lf 69827243663423) (lf 139649252048936))) (node (node (lf 11074117765) (lf 97318390276241) (lf 105181121531399715726917660) (lf 3522871)) (node (lf 10403094675) (lf 103916399665309) (lf 1603340847750348836) (lf 3228003)) (node (lf 6936696433977169445004) (lf 180325276237892) (lf 202317522141232) (lf 100066027552796)) (node (lf 1333091880732508168) (lf 114912791199888) (lf 3195139) (lf 123157516910646))) (node (node (lf 10134610055) (lf 103366442524836) (lf 121510330736797) (lf 3293509)) (node (lf 99516339626131) (lf 69823216672815) (lf 136904835916005) (lf 3309933)) (node (lf 811043) (lf 1679437) (lf 1892567) (lf 12215148598)) (node (lf 1925295) (lf 121510330671253) (lf 3277077) (lf 17047249022))) (node (node (lf 92918464454791) (lf 136901614280873) (lf 15101321435) (lf 3359055)) (node (lf 47832446984211) (lf 1613893) (lf 7315693613) (lf 3187075)) (node (lf 99517145063557) (lf 15906480269) (lf 2072701) (lf 16912449571)) (node (lf 11611185293) (lf 136903762043093) (lf 3227941) (lf 138552827412566)))) (node (node (node (node (lf 1597575) (lf 2031723) (lf 1597575) (lf 1597575)) (lf 8781505959783715618958) (lf 68725987057749) (lf 3522863)) (node (lf 10035389090457605750792) (lf 68723570860061) (lf 9445746397716005191840) (lf 3277151)) (node (lf 10537361555) (lf 6912794631) (lf 69826438291503) (lf 98965710602256)) (node (lf 100617059377319) (lf 6510223439) (lf 1720444884831944766) (lf 117659824472116))) (node (node (lf 13221798021) (lf 3557187603) (lf 139103322218715) (lf 3277117)) (node (lf 3556941843) (lf 139100905971885) (lf 129757943210148) (lf 3391845)) (node (lf 8117414157133615890572) (lf 180325276221448) (lf 1007667) (lf 123155772080156)) (node (lf 128105521160329) (lf 6107619411) (lf 3293443) (lf 15772074038))) (node (node (lf 7305658333200028598407) (lf 846777897163456660) (lf 53332690034775) (lf 3375433)) (node (lf 117108525670533) (lf 12819292335) (lf 128108541542568) (lf 3375473)) (node (lf 29140078370853) (lf 5436448781) (lf 17249018041) (lf 14362001443)) (node (lf 1417261) (lf 120960574849172) (lf 3424537) (lf 126458065109076))) (node (node (lf 86321394720901) (lf 1531963) (lf 15101321423) (lf 3424597)) (node (lf 14429642899) (lf 6778691653) (lf 68726792429613) (lf 3375485)) (node (lf 125906229436549) (lf 6376005711) (lf 1711436586065690684) (lf 98967321215016)) (node (lf 8707709976289488437388) (lf 136354006221012) (lf 3227943) (lf 15033262176)))) (node (node (node (node (lf 872488965) (lf 17047576702) (lf 872488965) (lf 872488965)) (lf 3288719377) (lf 68725987057693) (lf 3473717)) (node (lf 7674638256168252850312) (lf 4094009373) (lf 6913040483) (lf 3375457)) (node (lf 51129237020685) (lf 12027736550504854511622) (lf 1144045712696983726) (lf 117657408552976)) (node (lf 127004935774343) (lf 6510223437) (lf 141304359002337) (lf 12080472116))) (node (node (lf 2617319431) (lf 33538661834789) (lf 139103053766813) (lf 3375425)) (node (lf 3557007381) (lf 1135011022429847708) (lf 1892455) (lf 3539301)) (node (lf 999903581619536014) (lf 1695949) (lf 1666398938913718322) (lf 15771861020)) (node (lf 8560118005452542083208) (lf 1531274456545771588) (lf 3449251) (lf 14228676692))) (node (node (lf 2751537159) (lf 1396149973036711958) (lf 69825498701903) (lf 3490121)) (node (lf 954848892909928580) (lf 175926021685296) (lf 909419) (lf 3482023)) (node (lf 55528088969221) (lf 14027432133) (lf 136904835801273) (lf 15301640227)) (node (lf 4094009381) (lf 52232641470487) (lf 3244315) (lf 138552693194836))) (node (node (lf 112711552868493) (lf 4228341811) (lf 14967038159) (lf 3359063)) (node (lf 963870385950048390) (lf 55531042021381) (lf 139104127590573) (lf 3473789)) (node (lf 30239724216359) (lf 5302181903) (lf 141304224653501) (lf 117659019165736)) (node (lf 7449485359) (lf 6376087635) (lf 3424553) (lf 139653010145376)))) (node (node (node (lf 2483200005) (lf 3288670225) (lf 68725718491165) (lf 3408183)) (node (lf 1812127763) (lf 68723570810925) (lf 59930162274341) (lf 3490145)) (node (lf 10478164998020038557708) (lf 5436399685) (lf 7315529777) (lf 139647641436176)) (node (lf 22542605918217) (lf 6510223377) (lf 141304291852512) (lf 139650057355316))) (node (node (lf 4764917767) (lf 1387141674136125460) (lf 139103322218701) (lf 3506497)) (node (lf 5704687637) (lf 4228309039) (lf 1612345298024710182) (lf 3457383)) (node (lf 123705863938193) (lf 1695939) (lf 2039991) (lf 11275624488)) (node (lf 10994736881380318609442) (lf 1531274456545656852) (lf 3383707) (lf 15436636262))) (node (node (lf 2751537157) (lf 855785096552431766) (lf 12913288357932669026382) (lf 3244363)) (node (lf 5838659603) (lf 21475344432) (lf 1958123) (lf 3391859)) (node (lf 88255274378863047984037892) (lf 14832738501) (lf 8389615675) (lf 1335403)) (node (lf 90673421238059478307602444) (lf 1540278906820018198) (lf 3440925) (lf 126458199326806))) (node (node (lf 9731956871) (lf 12685107355) (lf 1585320401457348688) (lf 3490135)) (node (lf 153933104447496) (lf 125908377182341) (lf 1957999) (lf 3383707)) (node (lf 56627600613383) (lf 14027448519) (lf 139104060407996) (lf 11275165736)) (node (lf 4228243471) (lf 1810525) (lf 3162411) (lf 16644866148))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf6a2b2c4db0ac9 0x114c1ed481f8616 0x112439c48218622 0xa14149857f1047) (w 0x173c372869a904b 0x3340b3824e904f 0x20ae2ad858e9053 0xeda416c3a907b9)) (q (w 0x19c4417c56d0a5a 0x1acc2db85b90dea 0x138c17784a70d62 0x20c6296858e8b73) (w 0x11bc09b804b070d 0x1aba025c2050412 0x20ce36882098de6 0x172c2df867707c1))) (q (q (w 0x8fa41bc101106b 0x20ee1158839817e 0x193c41ec6ff0ced 0x210637f861c907f) (w 0x8ac07e82570b96 0x1bc2422c0bf1087 0x212634c88478de6 0x104c425c4810ada)) (q (w 0x5dc12a484d89da 0x180c0af81bf058e 0x16a42d285ab0bca 0x3f2427c0050b46) (w 0x14042c6485181ca 0x215641e85ca90a7 0x14bc12b485787ba 0x1c0c31288598b1e)))) (q (q (q (w 0x19ec33f85b70b76 0x11bc233834490b7 0x217e29a83dc90bb 0x1bf2430c3a90771) (w 0x219637788638dfe 0x15b4433c8470da1 0x2dc11f48698a42 0x21b629a829310d7)) (q (w 0x12ea437c5950af1 0x1bcc2ee4871892e 0x19dc37f866a8bbb 0x21d6379863890e7) (w 0x1a5a43bc6eb0cb9 0x21ee37e88798dfe 0x21cc1dd487d8906 0x16fc36e853690ff))) (q (q (w 0x220637286148dbb 0x220e35f86d70cf9 0x1292442c8410c21 0x1bcc33648878a62) (w 0x19da445c6991113 0x1a8434f487990f2 0x120c447c63f111b 0x224e43a86129123)) (q (w 0x1b9433742d785ae 0x47c1de85df112b 0x225e296858a8bbf 0x1ff40e6489987b6) (w 0x226e0a4816302d2 0x18da44ec2c10b1d 0x165c2be489f8dfe 0x228e37f86ee9143))))) (q (q (q (q (w 0x954452c8410c6d 0x7ec12a48a785be 0x8ac12041fb83fe 0xffc270857e83ff) (w 0x8b42c582c89153 0x14f43f448ab8a5e 0x1b3a457c539115b 0x22ce35c88b18dfe)) (q (w 0x198a2f0c5bb0bc1 0x6fc19a86070d26 0x22de0658248916b 0xdee1bb837b1131) (w 0x182244cc2850af9 0xf6a304c1bf0b66 0xac42be48b99062 0x22f622483ca9177))) (q (q (w 0x5245fc6f30c25 0x18623e1c7650f86 0x230e33988c18d42 0x8ac462c3bb0482) (w 0x232636b8670918f 0x12941dd88cb8d66 0x233e4458484919b 0x922468c10f0029)) (q (w 0x63c12f48d38562 0x227e44f86fc91ab 0xefa46bc89305c1 0x1a8433948cf919e) (w 0x236e270858091b3 0x163a46ec6ff0d71 0x14d41dd48df8ac2 0x181e30381be91c3)))) (q (q (q (w 0x1bf2471c43b1141 0x239629388b19162 0x22c42c648e78b22 0x23ae22188ba91d3) (w 0x214a476c0d10491 0x20c41ee48ef913e 0x23ce20b811e91e3 0x96247ac8a505b5)) (q (w 0x1bd247bc5bf0c3a 0x23e611f88819102 0x15c247dc6e50de9 0x235c12148819102) (w 0x8fa46bc1550442 0x88417048fd9126 0x240642086ee91ff 0x1bc2481c2c104a9))) (q (q (w 0x241616d887590ea 0x241e30986f30be9 0x22e2484c8810479 0x16dc2dd87030cfe) (w 0x115412a86210c4a 0x1b9433d48b98582 0xf6c485c7030cf7 0x14bc29a889d121b)) (q (w 0x194a45cc4551172 0x244634d890f8dca 0x1882489c483065a 0x245638186218dca) (w 0x180c48bc6e30b51 0x7a427e4919800a 0x73248dc4ad0962 0x1b942fb491d855e)))))) (q (q (q (q (q (w 0xf3a48fc6d30bef 0xaa448e492187fe 0x1448b865e8553 0x1bc42b84917866a) (w 0x21242b8491d8b6a 0x8f2492c4851247 0x1b8c32f49278456 0x24ae29584a29253)) (q (w 0x1942496c45507b5 0x229a497c66d0de6 0x10dc1fe48a78582 0xb0416f49318226) (w 0x24d614282489267 0x95249bc53304a9 0xacc0e649398456 0xa0416942ab8556))) (q (q (w 0x16c2140c1370262 0x14c425042d38b66 0x16ce41e86ee8b63 0x189449dc6a10cfd) (w 0x24fe0aa81a2927b 0x19dc2df86970901 0xb0449c494187b6 0x25161cc84829287)) (q (w 0xb6a4a3c8490909 0x252e2408949911e 0x1ea24a6c295047d 0xea41ed494f89c6) (w 0x2416482857092a3 0x8fc4a9c89305b5 0x255e1cc848492ab 0x1bc42da89598d32)))) (q (q (q (w 0x248e491848092b7 0xb844aec8750add 0x8840d3495f852a 0x195c2dd85fb12c3) (w 0x9624b1c399065a 0x8ac1f08965927a 0x13ac2b7496781ca 0x195a4b5c29512d3)) (q (w 0x25b62fd86578d42 0x40c2eac5bd0ba9 0x884271895e92df 0x25c6032832c92bf) (w 0xeda4b9c2ef077d 0x2e4392497585de 0x25e644a86f492ef 0x1384173856d077e))) (q (q (w 0xee24bdc4af0962 0x19cc4bec5710a5a 0x18642db85bb0dea 0x16a400245bb8c2a) (w 0x19bc1dc45a98b56 0x8fc37a85350b6e 0xa542d5c5bb0ae2 0x1856271856c8b6f)) (q (w 0x1282337c0650205 0xedc298867389c6 0x1abe2da866d0d5e 0x15c24bfc1110265) (w 0x1941954981850a 0x261617787929307 0x15b22dbc0bf0b6d 0x2fc3c4498786a6))))) (q (q (q (q (w 0x17f62de85fc9313 0xcb2313c5bd0c4d 0x2636032898b8732 0x186a0ffc0bf03fd) (w 0x24640df498f8b7a 0x2646131824a9233 0x12c24c9c9110909 0x16ec11f499585ce)) (q (w 0x2fc4cbc52f0b77 0x103c2dbc5b7052a 0x180e30181be9333 0x15b44cdc9790771) (w 0x267e29584a0933b 0x73232fc65f0669 0x15d2153c2ad054e 0x14b42b849a190ea))) (q (q (w 0x16d433686f1076e 0x1b5636b86d49347 0x121429489a58d3a 0x264e4c9898a934f) (w 0xbbc19349a98732 0x26b608983fc9357 0xe6446749af88ea 0x1bcc2e649b18822)) (q (w 0x82432849b38c26 0x24fe110893e936b 0x190429485bd0db5 0x26de0f282488b7b) (w 0x19524dcc0bf0481 0x26f62e889bb8dae 0x40a4bbc0bf12ed 0x24bc1dd49bf937a)))) (q (q (q (w 0x270e31d82de9383 0x1c324e2c1110505 0x262a4e3c06500c6 0x12124e4c065137e) (w 0x273608189cb904e 0x163a4e7c4f7095d 0x22242e649d18a5e 0x124eac3bb13a7)) (q (w 0x6922d1c5a50b46 0x19b41dc45a580ca 0x172c080466d8b6a 0x18422dfc6770b7e) (w 0x1b5c2fc49d7907a 0xf7a4edc5d113b3 0x39442889dd90aa 0x25941ef49df8752))) (q (q (w 0x278e4c789b893c3 0xee44f2c9d301f9 0x27a6070810093cf 0x18ec2e7c6e50b9d) (w 0xb7c4f6c0fd13d7 0x27c605580fc93df 0x2512172c2e50639 0x174081431d8d2e)) (q (w 0x244a4fac0bb13e7 0xffc1e549f78732 0x4e409749f98156 0x147424149fb80e6) (w 0xf7c29a82588a3b 0x27fe17f84b093fb 0xb84500c9eb0201 0x2412502c0651407))))))) (q (q (q (q (q (q (w 0x15ba482c55b0582 0x2ec0814a07852a 0x282e47a89389413 0x15c2506c10f0255) (w 0x1bc4507c23f0a5e 0x282a2dac5b50c26 0x230411f4613852a 0x2342378c0fd0ba6)) (q (w 0xf04097812b00de 0x21e424143c1878a 0x402468c3e11183 0xbfc1e84a0b937a) (w 0x1ddc22a87869423 0x32408780a89427 0x25be4b786a2942b 0x283e37c8619141d))) (q (q (w 0xe9250bc39911a1 0x286604b809106ba 0x187450dc6ff0be5 0x2876089812a8c3b) (w 0x16ee15080c10b75 0x11fa4a9c9530479 0x21dc3464a1f90f2 0x11862308877866a)) (q (w 0xb8213fc27f0569 0x121434f86a10c7e 0x1a7e49e83de856b 0x22c4291425d84ba) (w 0x142410a8a218b16 0x28962ad889c9447 0x96a513c885047d 0x15ba452c2df114a)))) (q (q (q (w 0x174408148f991f2 0x17e60d385f90dae 0x28a62588361095d 0x277a515c4e10a45) (w 0x25e41db4a2d8172 0x69a517c2ef0aea 0x27b4170491f923e 0x28c614d82e093db)) (q (w 0x1ab22ddc41d0b75 0x14cc2514a338dfe 0x1ac451bc241146b 0x1bd432186e50c36) (w 0x25e42b8461b8df6 0xa84060841d10c2 0x17e603285f89473 0x148a51dc065034d))) (q (q (w 0x14c425d48e991d2 0x2e43934a3d87be 0x2e420e8860947f 0x290e21d83c89483) (w 0xe741964a4587d6 0x29260418096948f 0xee2525c5010b15 0x28cc37e4a4d883a)) (q (w 0x2396472858a8dfb 0x4ba527c6e50e05 0x24bc1974a5180e6 0x15bc47d86b094a7) (w 0x221c1dd48fb894e 0x156c40d488785de 0x20b443983b894ab 0x296617384b294af))))) (q (q (q (q (w 0x12f42b788a30d71 0x15c2451c49709c6 0x156c4cdc41d1336 0x130444183de94b7) (w 0x296e05c8a5a94bb 0x3ee19689bd01f5 0x4ba4dec14d049d 0x143c45a4a5f83ce)) (q (w 0x14c425f4a618a1a 0x148c45984ba94c7 0x299e41f832a94cb 0x148c534c6e50da5) (w 0x1b3c2934a6b8d7a 0x29ae53584bc94db 0x228e2ad85011145 0xc2c430887307bd))) (q (q (w 0x138c5354a6f8752 0x148a538c4970a02 0x1b0425f4a739066 0x19fe33f85330d42) (w 0x97253ac52b0975 0x15ca33fc3df0cfe 0xbd427683bd12f2 0x15ce37286b0877b)) (q (w 0x1282358c3230a4d 0x13842bd4a779196 0x293e52786bc94f3 0x2172472c55b11c9) (w 0x1afa42ec78b0f32 0x10c424746bf8dae 0x286c35c4a7b88c6 0x286e271856e8d73)))) (q (q (q (w 0x23ee17784e311f5 0x194a359c6d70d65 0xcbc294865394d2 0x298e53183de94d3) (w 0x4aa4dec0ab1379 0xea43ef4a7d8222 0x28cc33b4a7f8f9e 0xc2c17783df094a)) (q (w 0xb9c1974677892e 0xb4e16980049467 0x195632a88c9076d 0x1302464c30b0cfd) (w 0x20c09b4a818616 0x2a160b7824a9507 0x140429386530659 0x125c25e4a87873a))) (q (q (w 0x26de4db824a9513 0x97a545c9c10655 0x148a546c1750572 0x190c3204a8f8a02) (w 0x1c24548c2dd0c83 0x97c10581369527 0xe74294420b859e 0xc2c24b84be952b)) (q (w 0x2a662ad8570952f 0x2976280830b14b9 0x164252dc3a914b5 0x1b9435e4a9b949e) (w 0x1b9621d83ca8d7b 0x163252bc3a914ad 0xa6c3934a9d8ab6 0xa6c3994a9f8f66)))))) (q (q (q (q (q (w 0x24a43224aa19016 0xbbc4004929866a 0x9c0f381729547 0x52c0cc41738292) (w 0x66626f85168297 0xc0a0f3c2e30601 0x137427d430185c6 0x137e26e84fc8607)) (q (w 0x13ca0b8c14902e1 0x50c0c544f389aa 0x61e0a181868317 0x6220c6c1430319) (w 0x5040ae41898286 0x13ee26b851282bb 0x57a24cc4d90931 0x5040b0415f8282))) (q (q (w 0xef620c83bc82c3 0x29821bdc45b06f5 0x81c02544fd89ae 0x81e17183c08097) (w 0x213a1e0c22b1155 0x16bc00245138282 0x169e2d380048a2f 0x28a002c5ad0009)) (q (w 0x17fc0df40a38b8a 0x16be30081be8b5b 0x77a0dfc605037d 0x183410141df8c16) (w 0x80e30782028b8b 0x9ea2ffc62904f5 0x196c19a427b8c56 0x181632e83348c03)))) (q (q (q (w 0xcd2305c6610669 0x199419a460d8cc6 0x183e333837c866b 0xfea1bec66906f9) (w 0x1a9c24c43fb8d06 0x18ae35584988c53 0x126232dc6a50931 0x1b7c29b44998d52)) (q (w 0x14de37085368cbb 0x1592330c6e90ac9 0x1bfc2ff45658dda 0x183e37f860e8bff) (w 0x28a1fdc6ff07f5 0x1bcc0ef40a38de6 0x9ee379827a83bf 0x170232ec6f30cb9))) (q (q (w 0x1b5c2e245c18dae 0xdf636b837c8b8b 0x178a2e9c6a10ba5 0x190c2e145e38c86) (w 0x80e32182028b87 0x18022d6c6e70b59 0x1bac2d346018dce 0x16be37585ae8b4f)) (q (w 0x196a302c6eb0c09 0x1bac33046438dd6 0x179e37185e68cb7 0x19122f7c6e30bdd) (w 0x1b8c31446458dc6 0x1636580048c53 0x182a0dfc6cb037d 0x1a4c2ec460b8d96))))) (q (q (q (q (w 0x191e34986468bb3 0x1a42330c6930d11 0x1a4c28b46638d26 0x1836349860c8a2f) (w 0x176a2f5c6350bd5 0xcfc00a45db8c6a 0xb8e1718014867f 0x5231ac7c10029)) (q (w 0xd0c00a43398672 0x19963b980148687 0x52333c7bd0029 0x1f1400a46698f6e) (w 0x1a263e380148d07 0x52348c7b90029 0x1efc00a46938f42 0x1a963dd80148d43))) (q (q (w 0x52353c78b0029 0x1ca400a46a98e26 0x4e0098344802b 0xd12355c7490689) (w 0x3c1a2400b8016 0xd163b086aa801f 0x18aa31ac75f0c69 0x51c24c462b828e)) (q (w 0x190e0a386428933 0x1992314c1470c51 0x1d6433346658e7e 0x19a63a686688ccf) (w 0x1a22341c7690d05 0x1d4434846898eda 0x1a4e3a386928d23 0x1a92350c75d0d41)))) (q (q (q (w 0x1d0c35346a58eaa 0x1aa638586a88d4f 0x81a00ac7210029 0x55451b42078272) (w 0x8bc11689188d57 0x90c11f81530d97 0x3c00987c28daf 0x128a36fc8110016)) (q (w 0x14ac31c86e18412 0x554271895f05c2 0x1b9e31382568dc7 0x7ac2be46e98e12) (w 0x92a376c3030dd7 0xb9c1e646f382d2 0x138c54a46ff864e 0xc2c3ca470b8446))) (q (q (w 0xec418685a88e27 0x1e52390c3dd07c2 0xbbc40147298a02 0x1d260b3824a8e8f) (w 0x1c9614a829b0e49 0xd84376c6ed0af1 0x20b23afc5790792 0xa54371476190b6)) (q (w 0xac12346e38442 0xeb41d589168ee7 0x1e8605c83be8f17 0x15d23dbc399065d) (w 0x274c1df47b992b6 0x2e43dec1030f77 0x53425247bf8822 0xedc0558531049e)))))))) (q (q (q (q (q (q (q (w 0x7a418147c1877e 0x222410487c083d3 0x91c1b281e88f8b 0x8fa0f4c57b0afa) (w 0xd9645f888911c2 0x24622d5c9970b55 0x16a23e3c17902fe 0x114446f484f81ba)) (q (w 0xe3c1cb83349157 0x238604f810891bf 0x5ce09781730499 0x40a4adc4e50a41) (w 0x5f4544495f816a 0x142e480ea932f 0x1214454852881d7 0x40412981a68b93))) (q (q (w 0x28de11889189153 0x298629385890905 0x2a5626a84d70a45 0x2a960a181410345) (w 0x1b6a239c4731261 0x3bc05449318baa 0x22a2054c0c7021e 0x2982454c5fd0baa)) (q (w 0x3aa530c6a30db6 0x2f405880eb807a 0x17540818101034e 0x13ca553c5fd154a) (w 0x1202363c60d0d8e 0x100422888ab10f6 0x2aa6119825690f7 0x10041db4aab81ba)))) (q (q (q (w 0x2abe2288480955b 0x20c41dc4ab18802 0x1a6434b888910c6 0x14d412b4ab38902) (w 0x2ac0a6824c956b 0x1ec42a587e4956f 0xa940df862e9573 0x40c55b81a88c5f)) (q (w 0x171a55bc5f70b9e 0x10145574005800a 0xd8e1b1807a955f 0x69c05680b501d5) (w 0x17f42ea81030202 0x2aee224857c81d7 0x140455ec5471011 0x2b0606883ca957f))) (q (q (w 0x194c1974ac38892 0x1a6c36985c8958b 0x17260328399156e 0x12ea55bc0ad0a2d) (w 0x1212563c4970a02 0x127c2944ac9871e 0x1941cc832f0352 0x2b3632082e09597)) (q (w 0x243c36a8acb0ffd 0xb8431d863d0bee 0x9522e4c5c9050a 0xbbc1974acf8a5e) (w 0x5ec12c4ad180ca 0x2b56270852095a7 0x148256bc3970909 0x213a56cc4d509ae))))) (q (q (q (q (w 0x2ac490484f81c2 0x2166431885895b7 0x2b7635186970c4e 0x12122e4c2210b91) (w 0x156c50d4adf881e 0x2b8e05583ca95c3 0x15c2572c4db0ad9 0x150c40d4ae78abe)) (q (w 0x269e1cc89a695d3 0x3be07780f30f85 0x20643ff84e3134d 0x29a24d3c2210b92) (w 0xf3c17380650732 0x105c3ea873901a2 0x8844d383ff081e 0x17243ff881909c6))) (q (q (w 0x7d40fb858c8b93 0x7d40f98acf134f 0x2b3e26c84a294d3 0x2bae0fa81f304b5) (w 0x15d2572c4d515c9 0xa2c5734aed83a6 0x2bbe4cf856c95cf 0x12fa002c0050189)) (q (w 0x2f40814af1807e 0xbd43c54af380b6 0x12ea57ac3b9077e 0x2bc257bc37306f2) (w 0x14cc12b4af1807a 0x2bee24b84a095f3 0x10a257ec38b0cbd 0x16a434380b1015a)))) (q (q (q (w 0x162a57fc65f0c16 0x162a580c4db09ae 0x2c0e22b848306e2 0xb6a567c4d5159d) (w 0x267c2b74b05857a 0x2c1e04e8004933f 0x27a2584c0ab0499 0x2841dc49e980a6)) (q (w 0x3c33340a18162 0x2bb2585c00b0026 0x16c0d44aed83aa 0xf45834b0d82ae) (w 0x2a940d381010206 0x2c3e2e980fc954b 0x2c4608189db0351 0x2a92589c0d1079d))) (q (q (w 0x11341f14aa5961a 0x2c5e0a684a6962b 0x128258ac3051629 0x163258cc4d509b2) (w 0x209c0804b1b8ac6 0x2c161458b04963b 0x2c7e109821b0c0d 0x1a42590c2b10499)) (q (w 0x1f8c009800b001e 0xe6c09c871c9647 0x2c9e3208b04964b 0x2ca631b88630b1d) (w 0xb6a595c6330591 0x2ca416d4b2d8c82 0xeda597c2891653 0x18ec16d4b318756)))))) (q (q (q (q (q (w 0xd3c08d4b338b9e 0x27ae4f58102966b 0x10de22584370dbd 0x18dc42cc84110b1) (w 0x1ae40d34b3785be 0x17444dd832e9673 0x2cf6179832a9677 0xf2c1e6835f0601)) (q (w 0x2cfe005830086bf 0xb6a5a0c6270d85 0x1144306495d92ba 0x114432f4b4388ae) (w 0x2e45594b4588ae 0xeac5564ab38822 0x2d1e36e866a955b 0x2c625a4c7090b21))) (q (q (w 0x223c2404b4b8412 0x276e4ed8100911f 0x2a9c32c4b4d834e 0x14f42e44aa795a2) (w 0x243c36a8aca969f 0x2b2e31d863d0bee 0x1a8c32088a905bd 0x12025a8c2210906)) (q (w 0x105c2404b53881e 0x2d5e0a4824696ab 0x2d6608188270905 0x1f163e282851345) (w 0x95a357c40f0d5d 0x14bc4d1c6371082 0x26841704b5b85b6 0xb824d0c29909d6)))) (q (q (q (w 0x1a8c2424b5d90ea 0x2166160885896bf 0xb7a4e1c5cf1385 0xb0459b4b618c6e) (w 0x120444583b8966f 0x1dce3b9824896c7 0x23be2ad88ef05bd 0x148a53cc28514f1)) (q (w 0x1b542518a89033a 0x2d9e2ad858a96cb 0x17225b4c075025d 0x20c04a45c98a72) (w 0x17f40758aa496d7 0xb045308aa70baa 0xe641108acb05be 0x8d403285c90fd2))) (q (q (w 0x3ae5a787dd0e9e 0xc5a2e4c07f0121 0x1540804aa58c9a 0x2b2e1918100954f) (w 0x2d3e17584ed0941 0x9525b6c3610601 0x96212ac2bf0306 0x180c28b884f030a)) (q (w 0xdb425d4b6f8c0e 0x76c0ae437186e2 0xbdc05e83be82bb 0x2dce16082da96e3) (w 0x21a25bac0db04bd 0x2882434c5010ab6 0x23a2510c5010ab6 0x1482474c4e30ab6))))) (q (q (q (q (w 0x1c2a5bbc67d0daa 0x267a385c39d158a 0xc2c5434ac589c6 0x2de61858912950f) (w 0x21e6240887907b9 0x2dee28183090975 0x12125bec5010b21 0x15d25bfc527134a)) (q (w 0x3c43324947928e 0xbbc3d04b8181da 0x2e0e18583e08f43 0xb4a5c2c5070b15) (w 0xcd439080df01c6 0xdec3074b878cbe 0x218c41e8507060e 0x183e44184ba86f7))) (q (q (w 0x125c3394b8987c2 0x2e3644184be9717 0x472458c8b10a41 0x18c5434b8f820a) (w 0x2e4e1f283ca9723 0x28f641e88dd1479 0x16325cac64f0659 0x29dc1dd4b97949e)) (q (w 0x2e6e0318a469733 0x2a1252ec3a914b9 0x16c41dd4b9d819a 0x2e7e24b84a28b63) (w 0x113c5d0c3af10f1 0x13a43dc4ba38806 0x2bb417047b98826 0x28da5d2c29915db)))) (q (q (q (w 0x96c12b8aab0306 0xfd41fb83b8946f 0x2e9e07283de87ef 0x18625d4c22b047d) (w 0x2dc3784bab961e 0xf2401683ca975b 0x1eee3dd80fc975f 0x2ec614d841d1209)) (q (w 0xefa5d9c0b701f9 0x216a5dac0b90822 0x8fa5dbc4550582 0x260412648c39186) (w 0x87414882e09303 0x306060823e9773 0x15fa5ddc4710b25 0x20f45d34bbd8892))) (q (q (w 0x2b365668658977f 0x124a5e0c59b11d5 0x215407e4bc38742 0x2ed25e3c3df178b) (w 0xb0416d86391112 0x2f261f586e4976b 0x2f2e30b86b30949 0xa545e6c9a305b5)) (q (w 0x24ec3838a24979f 0x2f4e160858c97a3 0x12325eac64105bd 0x28ea5ebc38907fe) (w 0x2f6616f863b0bee 0x2ce25edc43907a1 0xc641f14b3980ca 0x20cc2904bdd81e6))))))) (q (q (q (q (q (q (w 0x20fc5d34bdf8942 0x123a5f0c32b107f 0xb0412b4be38276 0x9625f3c22b17cb) (w 0x18c0804be981ca 0x2fb6313890297d7 0x5f445c4bef8d86 0xae403e813697e3)) (q (w 0x2fce025809680fb 0xf2a5fac22b0cb9 0x7b426f4bf7887a 0x230e46183ba97f3) (w 0xf22435c2a110d5 0xa644b44bfb86ae 0x110409d848c92d3 0x2ffe0728be697fb))) (q (q (w 0x3006111839d0a4d 0x18ea601c1eb09bd 0x8842934c05921e 0x302614a8574980f) (w 0x8f2292c6d50a49 0x189c5a44c0b852a 0x303643e85909693 0xf1625883c50495)) (q (w 0x1972607c3890921 0x165c2bc42398472 0x304e13086f29823 0x214260ac29505b5) (w 0x217c12c4c17817e 0x2c00986689833 0x271260dc7d3001e 0x151c17249c5859a)))) (q (q (q (w 0x67c19542e5898a 0xcd20cfca970616 0x212a60ec35507ea 0x61a60fc40f0ab6) (w 0x308625d84bf03fa 0x308e05980c305a5 0x2104072885f04ad 0x940d84c25907a)) (q (w 0x1b2c11f40258056 0x8f40ed85748d97 0x309e42388bf053e 0x30a6160845511e1) (w 0x1dac3ad830b1171 0x22e60a185390a76 0x1d2c49d83a9174d 0x240c18583eb0c4a))) (q (q (w 0x22e43b5875b0ea6 0x5140a185390a76 0x5040a28c0a9173 0x19de1d486769817) (w 0xc2c54b888307c1 0x105c14d89229857 0x2cce59980fc985b 0x12f2617c4e30945)) (q (w 0x14fc3b14c318a02 0x225e44b83dc9867 0x1d3a61ac59b0ec5 0x22e629e85591172) (w 0x30de48185390ed5 0x50c0d285f31082 0x99c39e8141028a 0x30cc3a28c351172))))) (q (q (q (q (w 0x99c39e80650ec6 0x30d461987451172 0x51461b48b98ec6 0x6942f988410ec6) (w 0x1d140a0814300ca 0xb9c5224c359866 0x2e9c1d484a50e96 0x1aec36082091276)) (q (w 0x1d6c3a78a970616 0x1334265853d0eae 0x1d8c45c8c350e7a 0x1d140a381410286) (w 0x115461548b99866 0x14e429d876b0eb6 0xf141f64c2b8286 0x1d5c26681690ab2))) (q (q (w 0x1d141e980e51856 0x22e43a982671866 0x1d5e29e874e878b 0x3941f043c5878a) (w 0x273e0b689ce9173 0x96431189d90b49 0x5040a2814301ca 0x30cc3a283c50e7a)) (q (w 0x66c13543c58eae 0xf161e287628b4b 0x1d8a39ec2850afd 0x30c21e2c3c50b2a) (w 0x50c48186230d7e 0x2d82615c147028a 0x14ec3b14b619082 0xf143b58c2b0eb6)))) (q (q (q (w 0x12f21e2cc330e8a 0x14ec3ad4a9b9536 0x30d61cc85269857 0x2fa261bc36103cd) (w 0x1d140a2c1450286 0x1d3e29e874f1866 0xb042c685011855 0x1c2429c876b0ab6)) (q (w 0x30cc3a2874f0c4e 0x30c21e2c3c50ece 0x162a0a3c1470286 0x22723a7c55b08aa) (w 0x103c4304be98e02 0xf161e2876290c3 0xb96262837f05c9 0xf143a088bf1815))) (q (q (w 0x1dac0a3875a86ff 0x1aec3b185390a76 0x22140a2414786fe 0xf143a0814103fe) (w 0xd9c0f68302828b 0x22162068ad686ff 0x1d8c0a2853f0e89 0x302e221857c828b)) (q (w 0x90c30888411285 0x1d143b582850156 0x14fc29c857d0796 0x50c2cd83eb0876) (w 0x1d2c1e287410282 0x5060a38767028a 0x51622a830b12cd 0x14ec3a2876b0eb6)))))) (q (q (q (q (q (w 0x1d040a1853f0a72 0x5060a08753078a 0x12520a1c2251491 0x115424041478702) (w 0x1d062b0865c878b 0x24b20a0c1410ec5 0x1d16581836d0a5a 0x1d2e1aa834b0a51)) (q (w 0x5063b181410ead 0x1b92017c02f03cd 0x293c525475387ca 0x1d6e1b38bf88eaf) (w 0x2fea3b1c2610e91 0x135460e435986b2 0x1b1e26a86c68ecf 0xdea3b5c21d1341))) (q (q (w 0xcd21bdc38d08b6 0x2ada496c401081a 0x2aea4b3c141016a 0x8e41dd49a18562) (w 0x2ade1bf812e949f 0x9c404e8af11231 0x68c120823d03ea 0x17f44c7893904b2)) (q (w 0x5040be822b0c4e 0x68c0e9823c9233 0x8ac2fe898f1232 0x64120491982fa) (w 0x2466115898f1232 0x246435b83210949 0x12fc0d2899709ae 0x90248cc49702fa)))) (q (q (q (w 0x294c1db499782b6 0x2aee1d482ef14a7 0x2c0e420883d1831 0xc2c07f8855174d) (w 0xf7a5fcc0e500ca 0x2fee18583b101be 0x123a5e5cbcb0481 0x21544164c1987de)) (q (w 0x6ca60ec0fd10ab 0x3945374c2b899a 0x15c44bc8a4c9863 0x12f2619c52f0a6a) (w 0x7dc0fa8937926e 0xe6427189469873 0x30f618584ba9877 0x39407f4c3f892e))) (q (q (w 0x2c2e3fe8b0a9883 0x245a621c0df07b9 0x20b41ed80df0622 0x1a3422f49178282) (w 0xc2c1ef4c458c0a 0x1bfe48786fe988f 0x312654b8b4104b1 0x312e073823304b1)) (q (w 0x222420c8987076d 0x24ac50d4987908e 0x51e0a3848e989b 0x149a627c4430afd) (w 0x2e12628c1f303fa 0xf945214b858a5a 0x1aae10486aa9487 0x15c2629c87d1495))))) (q (q (q (q (w 0x268c16c4c558532 0xf8a4d1c2c10456 0xf8a026c049009a 0x22d21f1c043008a) (w 0x1294251835309ce 0x11642c54c578282 0x4f40984c598ac2 0x116422d88b48263)) (q (w 0x2a4437d4c5b8282 0x20e611688389523 0x31761d183a10015 0x317e241834b0901) (w 0x1b5a27ec14109f9 0x5043e346d78282 0x168e0a085a28f8f 0x1e2a2d3c1410b4d))) (q (q (w 0x504169478b8282 0x16a60a085a885a7 0x181a28bc1410a2d 0x50430446078282) (w 0x180e0a086028c13 0x16ba2d6c1410b59 0x5040df45af8282 0x1c860a08720837f)) (q (w 0x22d257ac14115e9 0x50458f48b58282 0x18be0a0862e963f 0x1257fc14115fd) (w 0x50458340058282 0x213e0a0884e960f 0x28da5b7c14116dd 0x5045c34a378282)))) (q (q (q (w 0x1b2e0a086ca970f 0x22d20a0c1411845 0xa5454c4c238716 0x318e29d87aa98c3) (w 0xbac2504c658a7e 0x17c40c44c67916a 0x182c3434c698a2e 0x31b628b860698d7)) (q (w 0x1c22637c0bf12a9 0x145c2f44b2d965a 0x14e43da4c7182be 0x61a63ac53f18e7) (w 0x164263bc6030bde 0xe644734c7988b6 0x113c2008b6298f7 0x31fe29d880c98fb))) (q (q (w 0x39460e4c818a72 0x1a92642c0b91907 0x1fc4009800b001e 0x321e16983348d4b) (w 0x32261c58307064d 0x16ee51c852f0b75 0x7b60f681eb025d 0x108e30086850845)) (q (w 0x8f411f801f18e1 0xc340a0862a9917 0x6fc5954c8d8616 0x323e13082469657) (w 0x3246229844f0cbd 0x321a060c2930181 0x34c1e74c9385d2 0x325e2fb8702992b))))))))) (q (q (q (q (q (q (q (q (w 0x326611580e504ad 0x12ba64dc4dd0af5 0x137419e84ad005e 0xcf60be8938805f) (w 0x23a264ec55b10a5 0x53452c4c9f8a02 0x328e2ea80fe9943 0x1302652c4eb1169)) (q (w 0x30f259cc5011672 0x14e440b4ca78a66 0x32ae441881e9953 0xc9a656c0410b51) (w 0x3945814caf8616 0x28ce0328a329963 0x32ce4098bbd0e6d 0x15e265ac4e30a45))) (q (q (w 0x39459b4cb789ba 0x7141144b3788aa 0x226c2574cb9838e 0x13740e581c70ffa) (w 0x226e29d88108397 0x2eba55acab5174d 0x14ac61e4cbb8876 0xa546594cbd90a6)) (q (w 0x32ce26e82850526 0x128a65fc2c310a5 0x2042660c1d703ba 0x14fc4084cc38a72) (w 0x95c2978852998b 0x1a0449d86270e0e 0x1ebc16080e5174e 0x1f8c1d4830b198a)))) (q (q (q (w 0x20441f583e90fa6 0x226c4038cc3102e 0x331e2808c34998b 0x3314408853d07d9) (w 0xa1c148860887db 0x218c418881e9993 0x14fc3d74831907a 0xf9c3f18b371997)) (q (w 0x84466287f107da 0xfb666188171022 0xf74145818318b5 0x19ec16c825b12d2) (w 0x261c3208627108e 0x156c38487010e06 0x1fc42cd8813193a 0x1f8c1d48b3701ca))) (q (q (w 0x84426985590a7a 0x2dba662c89b100e 0x60c42088bf132e 0x18e4143829101ba) (w 0x31bc42288a70c6e 0x201c10884d305be 0x134e05f822b1136 0x31be2cd8c9f1025)) (q (w 0x12bc3cc84d30ff9 0x137466281ab04ce 0x134e29e87e28357 0x1e6465989a301ca) (w 0x1fc2659c7af0422 0x14f43f18b3718de 0x32cc13381cb0ab2 0x1ebc16081ab0fa6))))) (q (q (q (q (w 0x226c40382110a7e 0x2044661881707da 0x10746198b468357 0x298a0e5c29b149a) (w 0x8a21f6c31501d2 0x6ae0e381c50356 0x7162ae84070ad9 0x71e4d58519187d)) (q (w 0x8a661a8bd50db5 0x10ec3e983a912e9 0x166c65b83ff14c7 0x148c3f884e31026) (w 0x237444486cf186a 0x125c1088c3d0d76 0x32e428084cd0ffa 0x201c66188170356))) (q (q (w 0x6a20d5c4d31136 0x6ac408489b80ca 0x2d1e15c8b748357 0xb825bac5051169) (w 0x13742574bd58476 0x2e442884d29867 0x10ec22187d30e6e 0x173c44689570fe2)) (q (w 0xa1416d863b0c7e 0x13742bc83ff1936 0x205c29f87af0582 0x3262637c8130a72) (w 0xb0465448f591ea 0x32a447a84d29953 0x99c3cc82950f5e 0x2f62637c53f18de)))) (q (q (q (w 0x201c5ecc17d0442 0x32a463787810a76 0x2e0a637c53f0f5e 0x3943a787030cf6) (w 0x205c3f1850108aa 0x12823a7c5390a7a 0x125c1778a3d0d5a 0x1ff4185850109c6)) (q (w 0x14e40178807102e 0x1f4c1f487e30a76 0xbe637855907d6 0x252c40b84550fc5) (w 0xa141ff85390a7a 0x32a426e8c9b0af2 0x252c3a788129297 0x28b23a7c53b100e))) (q (q (w 0x201c39b894b8616 0x13742bc853b0886 0xfa43f183eb0fa6 0x31bc2ac874f0fe2) (w 0x1cdc01788128e6f 0x1fc41f487e301ca 0x332c63785590e9e 0x14ac46e8c3c805f)) (q (w 0xe642418c530d2e 0x164239bc4550a02 0xb045db885f0dd2 0x201a3a7c45501ca) (w 0x165440b853b0e6e 0x1f4e017859b0fe2 0x134a637c21d1169 0x22244ac47d38fa6)))))) (q (q (q (q (q (w 0x6ce0a681b292b3 0x8fc12b809d1915 0x286c0c2822b067a 0x156c14a894312d2) (w 0x211c384898f0c4e 0x2761608c9d0e02 0xbbc4ab86af0d31 0x145c2f8433d881e)) (q (w 0x6cc25146af9842 0x138c64f82210f02 0x1c0410481ab092e 0x30ca0d5c55b10a6) (w 0x1ff43cc878102d2 0x5d40d5809d02fa 0x214c384862704b6 0x1ebc3f182c101ca))) (q (q (w 0x14ec29f853d100e 0x204c29c88170ab6 0xbe017854f0fa6 0x1bdc46e857316c9) (w 0x6ae24b86ef0dea 0x6ce0be80e514b9 0x22341e28a630fe1 0x30fc35d86c11112)) (q (w 0x205c269850107fe 0x201c26e85790a72 0xbc26687fd0996 0x148c16a885289bb) (w 0x211c36787051436 0x138c35d88dd0d7e 0xd922a7c55b0a02 0x30fc2694799817e)))) (q (q (q (w 0x14e440b85010a9e 0x13343fe84dd1026 0x137601784cb100e 0xc9a3d7c8b31879) (w 0x13723e9c4a1136a 0x137601787810a9a 0x22d22a6c88f05c1 0x133a3c0c4e709ca)) (q (w 0x13740cd802f0a76 0x1f8e51e85ca899f 0xc2c59c817d1995 0x14e440b84dd0442) (w 0xbc26784c7100e 0x27ac170402f89a6 0x216c42f86e8899f 0xb04269c0e5144a))) (q (q (w 0x1ba64bc897489bb 0x243452547f18ada 0x201e32989708ffb 0x30f2409c54f158d) (w 0x1ff438185310d7a 0x205e18585011496 0x255a42dc1550479 0x2a4450d488f92de)) (q (w 0x327464b8a3a921b 0x25be11082c102fa 0xb84477864114c1 0x2a4c64e49b58732) (w 0x2a4e17783ba94c7 0x22e259cc0af16dd 0x37407e48b988aa 0x12940ae84a096cb))))) (q (q (q (q (w 0x30ce116823c82bb 0x143622b850d0b15 0x325e169864905f1 0x326e05f82ef06c9) (w 0x10f423583e50919 0xbbc2038b30993f 0x54410d81a89663 0x28560768a149953)) (q (w 0x37c659c0b101fd 0x55c17b84a4996f 0x330e15e8b1a9973 0x2e161b68b8507b5) (w 0x145a662c5070a4d 0x1941974ccb80b6 0x180c0bd85a8999b 0x33461108528999f))) (q (q (w 0x2e9a669c22105b1 0xfd42b64cd58616 0x100c46f4cd78aba 0xb4a66cc4810906) (w 0x15ba66dc0df01c6 0x1f4a66ec55f051a 0x156c5254cdf85d6 0xa6410e82d899c3)) (q (w 0x339646f848299c7 0x149c673c1d50a41 0x33ae20688b499d3 0x27f2676c2eb064d) (w 0x27f60728039006e 0x181a017c02f1021 0x214a408c2c3057a 0x33c62808cef94ea)))) (q (q (q (w 0x2842679c3a9130d 0x14ac25e4a11819e 0x33de2808a4b19eb 0x2b5a611c4031845) (w 0x67449c4ad78826 0x6141f64cf985b2 0x33ee17883be87db 0x3fa67ec1dd0a51)) (q (w 0x149a67fc05301c6 0x199a680c37906de 0x202a681c0cd018e 0x34163f6873311d6) (w 0x1a1e3058687084d 0x5ca683c0530201 0xcd2684c2b10886 0x34361838d0b9662))) (q (q (w 0x342a684c13b1a11 0x13bc2b74d0b85a6 0x343e1868d0a89df 0x24b2688c8891525) (w 0x1040d24d1399b6 0x696071805307be 0x1b7268ac55f0add 0x75c0d445658aca)) (q (w 0xf7c19080fe9a2f 0x14a268cc3a90776 0x15144064d1b8446 0x135426d8a069a3b) (w 0x34862ea866e9a3f 0xecc691c13b1831 0x156c67983349a4b 0x90a693c45908b6))))))) (q (q (q (q (q (q (w 0x2a4a694c29102b2 0x13ba695c3a9017e 0x67454444ef8532 0x34b61458d14833b) (w 0x34be1788307190d 0x2df213ac2750db9 0x2c5a546ccf7151a 0x2c5e2c0824d09c2)) (q (w 0x34c600c801f0351 0xdd61b683750a41 0x34ce0a782910485 0x554115814f0a25) (w 0xb4c685862a9a6b 0x13e03f804e9a17 0x109c34283070c01 0x183424c4d3786a2))) (q (q (w 0x159224cc3070616 0x126618384990c1a 0x197a279c35509e5 0x30ca2b2c419080e) (w 0x14bc2b64c33851a 0xba41868d2e9a73 0xfd43a586869a5f 0x8dc36e474b9a02)) (q (w 0x53c14e82429a77 0x34f61fa8426853b 0x5c2554c0e71551 0xdbc1934d3f89ee) (w 0x73601781cc9a83 0xa9a155c02f0555 0xbc48d42a7805e 0xaa601782a89237)))) (q (q (q (w 0x3a005c02f0015 0xbc009400f805e 0x2cfe0178b3e8027 0x13ea017c02f18b9) (w 0x13ee290852903ee 0x190e321865b0db9 0x1a9a13ac23104e9 0xdcc622465b8016)) (q (w 0x317615f86068dbb 0x2c62191c3230a51 0x7b41814d4385de 0xac4097857f06ce) (w 0x35160df868e8607 0x2c009800f0d41 0x35061b98d409a8f 0x196a6a4c873188d))) (q (q (w 0x117a32dc013001e 0x148a6a5c3310666 0x4c3324d4d8daa 0xd4c2904d4f8016) (w 0x354616881cc86a7 0xc2578caf11841 0xe41ef403180de 0x3556297823c9aa7)) (q (w 0x8f464581d105b1 0xa1c14886069aaf 0x356e14d87229ab3 0xf7a6aacd550ae1) (w 0x357e0748d5d861a 0x1e4a6b0c4970949 0x13fc2c94d63817e 0x311c18f84fa9acb))))) (q (q (q (q (w 0xaac2be44fb87be 0x35a627184a69acf 0xfd420784191889 0x35b604180909ad7) (w 0x7326b7c21d02bd 0x4ac0398d718222 0x57a6b9c2ab025e 0x15143b84d758bca)) (q (w 0x35e60b48c8e9aef 0xb2e16782cb0399 0xeea6bdc163191d 0x3c00a4d7d9a5e) (w 0x8f200ac00b0026 0x353a6bfc29102b2 0xa446384d4f801e 0xbdc6434d818046))) (q (q (w 0x1524185880c9b07 0x361e28285269b0b 0x29f61558a7d0399 0x2aa46c4c1f90311) (w 0xdb419a4c4b9896 0x120c5588c5f19b6 0x4ca6c5c455017a 0x7326c6c135008e)) (q (w 0xb2c46a42838506 0xabc6c8c2a91b1f 0x36560fe81889b27 0xb4a649c2f11925) (w 0xeea6cbc0b1017a 0x366e6cb8d999926 0x324a6cec34b064d 0x16326cfc0df01c6)))) (q (q (q (w 0x18ac3a04da18a12 0x368e0b484b08e83 0x20442c6851b05b1 0x156c14a856f12d6) (w 0xb2c4bf81cc9b4b 0x369e4d382d892ff 0x15926d4c5090a45 0x2cc0618dab8b52)) (q (w 0x57a6d6c3bb076e 0x36be120823f03ae 0x24e649c8d950b21 0xbbc64982d30e81) (w 0x116c649474185e2 0x36c64318bd29b2b 0x5243a189910ec9 0x3c407687c29323))) (q (q (w 0x36ce29f879a81db 0x1cba6dac0b90e71 0x151440d4db78172 0x21c44418c469b73) (w 0x149a441c7950e26 0x2e439d4dbb934a 0x26dc6c782a69b7b 0x26443a480ed0492)) (q (w 0x26466da80ab0e93 0x363e4008aa30949 0xf6a4c8c53f1321 0x24ec446882d1b16) (w 0x26446d94d8b8752 0x36fe1a886869323 0xb3c16582a71af5 0x1f0c0ca80ed04be)))))) (q (q (q (q (q (w 0x1d943a480c7019a 0x72e2ad81ca8e93 0x206412489b71b21 0x152440484970396) (w 0x304c3ff876501da 0x72e39c83a90ec6 0x1d8e2ad829b1335 0x106c17a806d0bbd)) (q (w 0x8945c8871c80db 0x152401288090422 0x3b43b982a9031e 0xea43b188190eca) (w 0xb2c46a8282804b 0x323c06b8163014e 0xecc0128d930ee6 0x1ce43b188190eca))) (q (q (w 0x26443a481cb0752 0xbbc031870a804b 0x14fc0128db8814f 0x166c60540259b66) (w 0x72e29c879e81af 0x98613282610f35 0x219c50d4025804a 0x177e031871c8507)) (q (w 0xa6c20e86e91531 0xeec6af8d968dd3 0x18944448d271276 0x20b2385c3a90c3e) (w 0x23323a4c45517a2 0x91c124814d0156 0x123c1ff8a2e8ec7 0xea4142859d09c6)))) (q (q (q (w 0x14cc3b185830ace 0x1374226870b04ae 0xecc17783ef01ca 0x4ec16083a907a6) (w 0x3943a447638f62 0x943d887630fe6 0x1d2437487388e93 0xe8c36f46e98752)) (q (w 0x123408987498742 0xb4404183ff026a 0x1d9414282a7145e 0x1d8e09d847109c6) (w 0x195c4168d411889 0x1ad420c8407107a 0xbbc6b485b90d5a 0x2e9c108832290cf))) (q (q (w 0x20f436a81b101fe 0x19c402480430baa 0xeec07b86750cd6 0x53412780ab014a) (w 0x29c38e876310ce 0xea41d983ef09c6 0x11ec40d83d30f62 0x732021c2ef01b6)) (q (w 0x9402140a5938a 0xae457c40438dd2 0x189c35981370942 0x1f0c33a867100fe) (w 0x93c05580c70776 0x1c740a687631052 0x11c427180a710ce 0xbbc23d83a90276))))) (q (q (q (q (w 0x3941d983d307de 0x274c42843239036 0x219e1d483bb1053 0xdbc1bc8b77174d) (w 0xc8a46acc4506e6 0x1ba401287b10086 0x2e9c56584848087 0x19e4191c69901ca)) (q (w 0xea417787c50b9a 0x1ba63f9840f0f62 0x1ba23e2cb8d174d 0x28ba021c0250086) (w 0x2932374c3a909c6 0x1ce41d48db51052 0xa6c20e86e89053 0xb72021c0430e72))) (q (q (w 0x11bc36f4217842e 0x1ba617a868685bb 0x320c433845908b6 0x228440d82490156) (w 0x1fcc40c81150562 0xd6c248499187fe 0x165c23886ed0af2 0x2aa4656825a9337)) (q (w 0x311432f88410582 0x3f41b982f70b96 0x36d45168c8510ce 0x264439c841b0812) (w 0x279a4c8c7b101ca 0x2ac4f349b79b6a 0x26dc1588249138b 0xea44c880e513a7)))) (q (q (q (w 0x25d24c8c8190f62 0x11d436f495992b2 0x11545db882c88eb 0x2ac1778866949b) (w 0x8245cf88089597 0x88c29486d10a82 0x4e40a6871d073e 0x13845658303049e)) (q (w 0x104439c82b10afe 0x293440d849b07fe 0x264407289d301ca 0xe7e40c87b10752) (w 0xa141588db51665 0xea46a489749323 0x94021839e93a7 0x13742268d228087))) (q (q (w 0xf4c1d9881b0b3a 0x36343e1439f8ace 0x1bcc06380cd0242 0xa9c09d82d108e2) (w 0x1fcc1cf81218eca 0x24ec68c46f38f62 0x189444485d31597 0x1bcc1234b778c3e)) (q (w 0x5a41ff841d0e72 0x49412546f38ffe 0x5a40908829073e 0x93a090c7b11052) (w 0xea43798121138a 0x3943f987ff02d2 0x2ac12541218f62 0x5a41d489e7024b)))))))) (q (q (q (q (q (q (q (w 0x1ec409080e5081e 0x48602187ff004a 0xe7e1bd83071729 0x29d2379c2b1048d) (w 0x264412349c58a02 0x2644160845e9323 0x106c204860b0d1e 0x28b44db8c8506e6)) (q (w 0x11ec37987390752 0x20643ff81690f62 0x1ce420889b68c17 0x20641d486f30d1f) (w 0x1ffc0b4860b0fe6 0x1bce10281368c17 0x10c09080e50c15 0x324a021c0250f62))) (q (q (w 0xb04599412181ce 0xa141588db50c17 0x2e362a088089323 0xa9c0524b958616) (w 0x1acc37c8aee814b 0x25d4271867111b2 0x2f461f682d295df 0xc9c327883d19a9)) (q (w 0x137a605c3a90616 0x16a46484c1386c2 0x128428c8326991f 0x48266acc3f195b) (w 0x20846238327089e 0xea46af830b103e 0xf1644583c48243 0xc2c1dd8bbf0cd5)))) (q (q (q (w 0x3352445c3a905de 0x19f410489bb0d7e 0x125c1858c470cf2 0x138c3e94bbf81ca) (w 0x19c43598ac499ab 0xbbc1dd88d90df2 0x202a6a4c3a9158b 0x946a487b31116)) (q (w 0x2ac12382850a76 0x28da445c0430496 0xcc16082d903aa 0xeec2b78d0305e2) (w 0x189c44488470e62 0x1a0433c841d0c82 0x156c0728c471862 0x1ea440088030ff2))) (q (q (w 0x222c05582850752 0x14e429d82470496 0x3572445c043004a 0xcd41dd8d9701c6) (w 0x1ad441e837b11b2 0x129c20c84070d5a 0x1ecc639894f0b72 0x36a24a7c2ef0752)) (q (w 0x365c19a4d03934e 0xeec6cb8d0c9a93 0x20f446c8d5f174e 0x16e435686b50832) (w 0x16e617783a91ad2 0x1b4412d8c510311 0x129c35b82090c4e 0x17c419a84e50726))))) (q (q (q (q (w 0x365c28b830708b2 0xea46af8ba7105a 0x2c4072867705de 0x14cc6c744a7817a) (w 0x19e4313820904ae 0x14cc3734d0d8d02 0x129c1dd88cd0cea 0x14e440e82c11a1a)) (q (w 0xbbc4a785b901ca 0x10c012819b0752 0x214a253c88b029a 0x31a22dccc471216) (w 0x357c2c6805d0a12 0x175441e886301fe 0x1b9e07286750cd6 0x3522445cca30d01))) (q (q (w 0x1064203838d00aa 0x253e1db83270656 0x116469381851b35 0x2274555825b08b6) (w 0x189c44487070582 0x311c34086791276 0x200c3fc80e50ab6 0x14ec25387a91002)) (q (w 0x10c01283a90a72 0x2ac4698a3e894f 0x23744dd81c691a7 0x2e641dd866b0ce2) (w 0x1eac24b830b11a6 0x71e17783a90a76 0x219a469c73718c9 0x14bc3734ca38172)))) (q (q (q (w 0xb04555825704b6 0x1b9e33a862701ca 0xbbc2b38ca31a09 0x34162cd853b08f6) (w 0x53444481250775 0x3945d386770cf2 0x10c1d48d050616 0xc3457f412585de)) (q (w 0xc9c644840d017a 0x26ec4ba8aad0776 0x20b433c867d1112 0x203407284550732) (w 0x2efc17783a90fda 0x71c09285390a76 0x10c01283a905de 0x3112092c4a70ace))) (q (q (w 0x277c4f383110812 0x71e07283a91906 0x1cc2556c1d10a45 0x182a5dfc0b91782) (w 0x3942cd857d050a 0x2f040e387308c17 0xeec1ff83510c16 0x19e4444847b1862)) (q (w 0x39429d87f9188e 0x2e220e3cbbf0752 0x140418588170a56 0x14ec40187f908aa) (w 0x3940e387eb0a72 0x9425381250f52 0x7ac60941258086 0x12bc0168c36838f)))))) (q (q (q (q (q (w 0x129e12581eb8962 0x494305c4cd02d2 0x19fa021c0430766 0x2a22092c315030a) (w 0x27f4080467f9682 0xe3c18888d09713 0x103c4f34bbf88a6 0x30de0728a4c9827)) (q (w 0x311a652c4e91949 0x34163ca871314ce 0x343621884410025 0x22242ea883d0645) (w 0x349a191c6750cd6 0x49402e867905a6 0xea43ca8d05188e 0x13743858aa901ca))) (q (q (w 0x1e24385c53b0582 0x1e6c29c879f004a 0x189c5554d278086 0x311c09286811926) (w 0x1e52092c0e50752 0x35ee0928d5d8a76 0x137422d84591a4e 0x943c4879d0582)) (q (w 0x10c3cd85390f3e 0x29de53b83b69a4f 0x261424b8cad1105 0x1c4c3ca83a90f26) (w 0x13d442e84908f27 0xe243878579027e 0xc9c03183ff12ee 0x166c68283b70776)))) (q (q (q (w 0x19e444480e50f36 0x1c4c5d3867d1376 0x32dc649485d8752 0x148462c8325071a) (w 0x138452e8501030a 0x217407282e7095a 0x1e4c26685390f3e 0x8244dd86d50e0e)) (q (w 0x19e433e893b0baa 0x1c4c0728ba70d02 0x1e241d4853b0f2a 0x10c3cd8d27004a) (w 0x1e7c61b87888f27 0x1e6c3c987910a72 0x302a021c0250086 0xfbc17789d317ae))) (q (q (w 0x1e4e07283d30766 0x31540fe84ed18b5 0x96c2c6856d15ce 0x236431388630df2) (w 0x156c16086750cd6 0x20a42ce8d2290bb 0x220e1e983b30ace 0x26161d486e70775)) (q (w 0x58c36f83a100f1 0x4bc1268113004e 0x12344c280ab0256 0x1a1c09d83470f26) (w 0xfbc1778ca30e72 0x264422c845b0766 0x11341ff88831032 0x160c16083d30ec2))))) (q (q (q (q (w 0x66c07287ff0fe6 0x10c13380250f62 0xea442e8974804f 0x1e607282c10ec2) (w 0x357c42ecc5118d1 0x189c41e86d504b6 0x19c41c480b1017a 0x12344c286750cd6)) (q (w 0xfbc3c982ef12ea 0x1d8422683d30766 0xea407289b70276 0x1e440c84430582) (w 0x3941d48027136e 0x1ffc01287b10336 0x9e02182670fe6 0xd741d081130dbd))) (q (q (w 0x1d8c246812b025e 0x21fa03cc13f08e2 0x235403c882d0156 0xfbc17780a70e3a) (w 0x3941d483d30766 0x138c414881b0fe6 0x1e6203841907fe 0x1e41d482ef15dd)) (q (w 0x10c13380250f62 0x28b436e8c8480f3 0x1ce44db84090836 0x1e440c859711d6) (w 0xea43f980271036 0x1ffc01287b101ca 0x357a013c04304ce 0x16a41d4897510e6)))) (q (q (q (w 0x304c05e80b11922 0x3941d4840f10f2 0x14ac37c856c80f3 0xbd41db8a7711b2) (w 0x1e43d840a789da 0x9c20780a7004a 0xea402182670ffe 0x357c02a85be80f3)) (q (w 0x219c05e8aff014f 0x114c07283a905de 0x120a1aec401081a 0x2ac34b8303164a) (w 0xd744168c83107a 0x1a3c03c881907fe 0x943d880e5004e 0xea402182670ffe))) (q (q (w 0xea43ff802712b2 0x2f8a013c04304ce 0x1e62b385830b3a 0xd76183883f1a81) (w 0xfbc03c85bf988a 0x20a41d483d30766 0x101c20c83ff0fe6 0x26bc36f46dd889a)) (q (w 0x99c1da86dc8ec7 0x219c69789de8dbb 0x16fa41fc4070f27 0x2aac41f45bf8752) (w 0x1ec407286dd16ee 0xed41ae46dd84ce 0x2e9c34085d501fa 0x1b741608c4506e6))))))) (q (q (q (q (q (q (w 0x99c3d880e50752 0x36aa36ec4070832 0xed44a7830d060e 0x320c1d480b1017a) (w 0x19f44dd86791112 0x1ec436e80e5105a 0x217412d46dd84ce 0x15431386d5146e)) (q (w 0xedc52986750ce2 0x40241fc0bd0162 0x18c11188739386 0xe841d187629107) (w 0x123444188d58e3a 0x11343f980e50276 0x11343f980791036 0x137c0e7883e80f3))) (q (q (w 0x368c257838905ce 0x202409d84c90926 0x160c2ad85b90b3a 0x5a4072819b0752) (w 0x6b404b41cf8ace 0x147c66b41af835e 0x190437c8c4505be 0x20fc33a88d90726)) (q (w 0x6bc4ca876b076e 0x220c38e83a1010a 0x1fcc0b4819b0276 0x1b7c0e7836b04ce) (w 0xea403c84310882 0x99c22687f301ca 0x14bc264897a80f3 0x2ddc53782571012)))) (q (q (q (w 0x20a40b480e500f2 0xecc13383d307de 0x181c053851680f3 0x2f40d7c0e50ed6) (w 0x279c3d883a90162 0xea403c82bb057e 0x1b7413387b101ca 0x73e297898080f3)) (q (w 0x73c12b82bf035d 0x2f4313884715ce 0x1a0433c80ab0162 0xea403c882d14ae) (w 0x99c3d8816901ca 0x29c64940798dba 0x21e42298323076e 0x29e05880e50752))) (q (q (w 0x1e42078ba31826 0x99c3d880e50752 0x2ac5908db480f3 0x2aac3c941af82d2) (w 0x320c1fa80e516ee 0x9320e7c819035e 0xac440484c903d6 0xea41d989b714de)) (q (w 0x73c0d7816901ca 0x252c40441af9032 0x165c47585410e72 0x20640d782c11036) (w 0x86416f41af8fe6 0x2c245ca89de839f 0x21e422780a68647 0xc8a053c0e50752))))) (q (q (q (q (w 0x5a420887390562 0x175418f8b5e8647 0x29c07e89df0f76 0x394526881b0646) (w 0x9c03c8819035e 0x10c01282670f62 0x357c1868a66804f 0xcd41838be080f3)) (q (w 0x29e1d480791b2e 0x72a0d7cb3b0201 0x19ac4a743238582 0xc1c1ae8c250c9e) (w 0x29c02a8d97066a 0x101c20c83a9076a 0x1e6c38585be86bb 0x324c57b885c8b73))) (q (q (w 0x1b5407f8055064a 0x1a0433e85d50d7e 0x16e41788d2f174e 0x14cc64180e50752) (w 0x2ddc555825b04ae 0x101c20c80e506ba 0x123a1aec79b0646 0x1e6c2cd813b0aa2)) (q (w 0x1e4422685b992ee 0x1e241ae879d07fe 0x66c0218027004a 0x1b763b081ca8b7f) (w 0x1e243cd80e50b7e 0x34ba2dfc027004a 0x1a1c5bb8a2d1556 0x39422d886705d2)))) (q (q (q (w 0x1e6c0e583f506ba 0x1e2407285bf0dba 0x9c3cd819b004a 0x1e6c01287890646) (w 0x1c2c3cd435d804e 0x116422d879b1af6 0x943c480e50ec2 0x26ec19645bf804e)) (q (w 0x25dc22185b88dbb 0x1e240728761089a 0x16fc3ce8043004a 0xee2021c0270f22) (w 0xd741d481250dce 0x3943b0845908b6 0x9c0cd80250f12 0x39402187bb0086))) (q (q (w 0xd7401380250f12 0x4961d1891a8087 0x9c02181cb0f35 0xd762218be28087) (w 0x943c483230085 0x72a021c0270f36 0x1e240728043149a 0x96013879b004a)) (q (w 0x1b7a013c6e10b99 0x11d2021c46508da 0x14e4406432388f2 0x11b6133860a88cb) (w 0x189c35f8ca704ad 0x11d662386810cfa 0x19dc33c8889149d 0x125c17783a9188e)))))) (q (q (q (q (q (w 0x24ec6af8dac8b73 0x187c312845b1112 0x8ac16082570ec2 0x289448589508b7f) (w 0x16fa305c45b060e 0xb0c6d345bf8752 0x34a40ad86cb0cef 0x1c0433a898f0486)) (q (w 0x1b8664d83bb0c72 0xdd418680b31a15 0x1b541ef83bb0942 0x1bdc41e88950ae6) (w 0x16e40ad86ef0dea 0x106417788fb1436 0x16e61d484e3145e 0x1b441ef83751a1d))) (q (q (w 0x1ad4104883d11b2 0x128405980c30d5a 0x10642dc852b1732 0x138c1d482ef145e) (w 0x1ec2061c025052a 0x1b9e07285b98a8a 0xdd462240c38186 0x20f436a83df105a)) (q (w 0xdd61d486ef0dee 0x86419a850b0a45 0x56c0ac86cb19b6 0x1bdc30d898f0daa) (w 0x1672285c0e30df6 0x30e40c87ff0186 0xf6a30dc2191b51 0x1b2c62d88b50626)))) (q (q (q (w 0xc4e11f822d0c36 0x38c365c05501fd 0xbbc64d86e10b9a 0x2fc012470b8752) (w 0xc4c28583748f27 0xeec694840705ee 0x1b543c9899d077a 0x1bdc4c7883d112a)) (q (w 0x286c37d86ef0dea 0x9427182950752 0x2fc3a38b988627 0x138c189852b0ab6) (w 0x942cc847b0752 0x236455183ba8627 0x20721bac23f0c32 0x166401280bf0e16))) (q (q (w 0xef42978374877b 0xc4c01280bf0752 0x13fc26243758186 0x142e1858ac6877b) (w 0xea455189e50775 0x34ec3354829817e 0x180a41fc3bb119a 0x265c24e85a90c36)) (q (w 0x14cc4c786d50482 0x37c07186750ce2 0x2a8c41483bb107e 0xc4c05f881d0752) (w 0xa1c14880c30b32 0x1ac2414c02506ea 0x3fc1ef82190a12 0x20f41bd86d5116a))))) (q (q (q (q (w 0x19ac33884e50baa 0x2a8c1dd8b990cea 0x14ac01280bf0752 0xcd2358c81d0ac2) (w 0x13941bd885d99b6 0x2f2c5cc866b02b6 0x2fc1d48aa30776 0x14bc29585610d62)) (q (w 0xdd414882871052 0x30c1898599103a 0x146c5034313804a 0x1bec2c682d906eb) (w 0x22fc4c788630c72 0xb046b1823f0c22 0x8d429f87a90456 0x200c2ad8025052a))) (q (q (w 0x2ddc64c451b8b32 0x2002358c2c101ca 0x30e06183130a36 0x1672189cd011889) (w 0x217c11f451b8a8a 0x197c62386289053 0x116c22c865d1276 0x1d8430f862505d2)) (q (w 0x8ac1d482570b7e 0x3942dfc2c10ab6 0x20b41838c448c53 0x101c308883d07be) (w 0xea42d5823f0832 0x11ec31480bf01ca 0x9424d82950456 0x19044c78d568b57)))) (q (q (q (w 0x2a642038c928c53 0x18a433a86fb1b5a 0x16fc07480e70c16 0x8ac14a83a90582) (w 0x16ae2d587b08c17 0x20f42e988d91a31 0x20ec314c6110c32 0x206428d85aa90bf)) (q (w 0x25e4503451b8186 0x12bc17384e10776 0x173407f45ab8962 0x321c011801b06ca) (w 0x90c0a685aa86cb 0x156c14a83a90c52 0xdec46c8d98912b 0x53412186110c32))) (q (q (w 0x225406f80e30b56 0x182c4c485b7080e 0x126c11a819b0752 0x16ae2ad8025052a) (w 0x39442f460b899a 0x1ed444ac0bf10bf 0x9414a853f0c16 0x30e28d85990186)) (q (w 0x1eca305c2c318ed 0x207405f853f0d62 0x9428d85990186 0x20644cc87f28187) (w 0x15ba28dc0c3004a 0x211c32e823d093a 0x2e5c544449d917e 0x146e29f851a8d63)))))))))) (q (q (q (q (q (w 0xb0447dc3731ad5 0x20f464c882d174e 0x39441d86111082 0xea42db851b0f4e) (w 0x242e01282950186 0x242a4a5c14d173d 0x22d2485c0251332 0xaec15f88bf1a52)) (q (w 0x279c2e6835106e6 0x219c4ef8c83108a 0x146c3d980e5182e 0xea405f8c7d1002) (w 0x30c48587f5004a 0xa445df88b49003 0x263c12b823f0576 0x278434081830c4e))) (q (q (w 0x253e185822b188e 0x19c441e89bb0241 0x103424c41218cd6 0x21144f385cb0576) (w 0x305c4ef8c7d149a 0x1ecc11580bf01ca 0x126c48587f50a36 0x30c01283a91002)) (q (w 0x106420388b48187 0xe6450f881e8a37 0x207c295860e9003 0x1154307c8170616) (w 0x127430f490b8a02 0xa541d485bf04ae 0x1276160822b0ab6 0x16fe0318223099d)))) (q (q (q (w 0x119c36f83a30e3a 0xfbc24a848f028e 0x1ce44acc13b12a3 0x1fcc2db83ff083a) (w 0xa5406183d30766 0x266401280bf1032 0x12724bcc819004a 0xa5442f449d81ca)) (q (w 0x20b447d83b890bf 0x186441e88d9174e 0xffc33648fb8c22 0x2e6429988c292f7) (w 0x25e24c0c4e305de 0xea44c049858a7e 0x11c45f14981817e 0x9414a89809313))) (q (q (w 0x264608981289303 0x79c014802f005a 0x16fc38881250746 0x1ed4238813b0922) (w 0x16ec2d583ff0e4e 0x22543d484cd0b6e 0x2fc4bc80c30766 0xb64c08025052a)) (q (w 0xbe07283a911f5 0x1c2a016c9850059 0x2fc1d488c30a5e 0x1a2c1a88d3c8187) (w 0x18244f388671906 0xa1c5bb8c99057e 0x39444a82930522 0x2fc016853f0f66))))) (q (q (q (w 0x25e401283a908f6 0x4962a7850a805b 0x1e9c24e802f1075 0x9414a80bf1332) (w 0x33aa017c985005a 0x113c1488287057e 0x225442289e706e6 0x1ecc07289df1906)) (q (w 0xbc3fa80bf0a7e 0x25e401283a9005a 0xc541888c86805b 0x79e18283bc805f) (w 0xcaa1dec9c10f6d 0x189c4dd85130036 0x19d43388291050e 0x8ac46383bb1186))) (q (q (w 0x11642b08816893b 0x16ae01b832c8a27 0xcd2385c22305bd 0x148247dc1410726) (w 0x1974279834b0b0a 0x1b2419a83b70522 0x5046978d57191a 0x24ec31b8d5f07be)) (q (w 0x188c31288410daa 0x159c0cd83a904ae 0x116c160822b005a 0x2cc44488bf08b2) (w 0x6c9804a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389360799403214108672004),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(18,761166616981053492),(19,1265570875697807396),(22,1135000021944164437),(23,262474421489161483201370275844),(24,59243416400319521383055493),(33,1148554259522642124),(37,68009752131199995640807559),(38,999917878961823879),(39,7305658333200229924999),(54,250089580634926464646554746897),(60,3210102801381992759303),(62,999887088273317903),(78,572025879065452597),(80,1531274456545288211),(81,126033542186047456325828627),(82,9408654724793481052317),(83,2150158273491421298809564418973704),(84,118209647976595),(96,1387155418031472669),(97,314468810239340540288226000949),(107,1139547610023428253),(117,1026920227353051177),(118,136351724003460),(119,136353871487108),(125,360326454573170696),(144,844307147127315311336815722551),(146,572025879065829463),(152,8302034716959037333646),(160,1842018980395655174),(161,7674633757517434462344),(162,38387195238940656766722086),(163,9445746396616225054880),(165,1035927981128999046),(174,881501563282706316697627066372),(175,10773348923201055662084),(176,10773348927599102173188),(184,810742502202318980),(185,564567155771003225575670390932),(195,10846928735012546469894),(196,10847144907794660253702),(197,10847144912192706764806),(198,10847144912193109417990),(204,139654017630382),(206,108202919603131817482592293),(207,886464203846024866999950450725),(210,103374078441400680801665031),(213,14056914439506230026281),(215,43985028694024),(217,4685936913318305783849),(223,1806001728584532012),(226,1711436585126027349),(227,138554371514557),(229,136901278285876),(230,102266259734690),(231,21475344431),(239,126034501461787381667758092),(243,1044962118283944007),(244,9445872501801958703285),(245,1044961021859758229),(246,8744747577974843482260),(253,1396146124410445839),(255,1387155418165714980),(257,130870278536229392593764366),(259,537330359618613449152261136518),(260,3416421),(261,8191183131675536392342),(267,1441185969645936657),(276,60479649595440),(284,126035018141776923609833493),(298,1396172513025081391),(302,215426352397781691466688806934),(304,101717107875892),(314,15237452002731642806327),(317,126035017979635242799349786),(319,1135011022027194523),(320,76774980719648480066453646),(321,1661896990164557884),(334,11363433064927097757716),(339,851279847053607069),(340,1139514621721690274),(341,1139514621251829917),(346,436899746759016496),(357,105015642783906),(361,224851335888900),(363,169878707732528),(366,1117016417613070540),(369,887298196832829572),(370,8781695141206916644998),(384,125358017388676),(385,76472970796814341418229908),(393,911161953988499884568253923376),(398,27649646686),(401,140204377366732),(410,1837526928123871308),(412,923326993851793540),(414,68726255525973),(415,932334193106534532),(417,986377388634980484),(418,119860593524899),(425,1657385141381210181),(428,118761551700173),(430,9445872500154973225117),(431,1026939476591673476),(433,887303695062114436),(434,1182062011298844235697077677398594815134941190),(440,1612345298024800335),(442,14020088513050339352625),(445,227057674674255),(446,128452427041132916653998094),(447,15906668685),(463,572004986801217544),(478,3579051201352519811080),(480,945882303675396962261567692846),(482,1535797298432016471),(497,999917878961578119),(502,13209409044479287418887),(507,1531276106215890964),(509,124826092304153396034289690),(529,262472305979671137239970709532),(539,1139547059999326365),(560,38085074455495893823635532),(562,136904633729126),(566,1121522215525195945),(569,139102919516317),(570,33249260460539738191224854),(588,4605275406414685949412106369298170022514343986),(590,1416241616447343202567110538080888031633620998),(595,8560320691076481851556),(615,32988570222600),(617,4686035996358532907063),(622,572025878461734967),(623,138554371571884),(631,1711436586065633325),(633,13429788191944442880044),(637,61151912014810138684356836490926923798),(638,38387490413869084560539692),(645,1612358492500041815),(646,14093884496543895789647),(649,69825901322327),(651,222652312633348),(653,309517049787042102961060036652),(654,1585328098240086065),(658,1914090322020401200),(667,1945622115810689074),(678,436900847075950640),(679,1616862093603823717),(690,14610384314611744284750),(697,3449189),(721,213856219611140),(722,136351858475049),(723,216055242866692),(724,218254266122244),(725,1477224662940573703),(726,1751958533056086060),(727,1769972931565568044),(728,107606942218116409841975316),(729,3121495),(730,15385147558008749203476),(731,68725651447861),(732,17114791990),(733,562997787881807901),(734,176478864670768),(735,4026695697),(736,3481873),(737,3547409),(738,128452426897000134244352014),(740,6493974569610130817159),(743,3449113),(745,3514649),(746,3547417),(748,3318043),(749,3350811),(750,3416349),(751,16644177929),(752,3514653),(753,3547421),(755,3252517),(757,3350821),(759,3252519),(763,3449129),(764,26391030841364),(766,3547433),(767,124826092160020613624643610),(768,1751958535203831884),(769,1783483730447679532),(770,1769972933713313868),(771,1819512527466643500),(772,1842030525603495980),(773,2576128481994812368921111155761158),(774,1824016129241759820),(775,4685968447312394641490),(777,562984041973194790),(778,1711436586065633372),(781,202318663221295),(782,2548009),(784,3449143),(787,3547447),(788,1391660119317725204),(789,224307217989731),(791,307041168527758110209454997532),(794,80273342496875),(800,3547457),(801,68629366581368887409045734018735620146),(802,3252549),(803,3318085),(809,3023177),(810,1481734860644696132),(811,3514697),(813,981897982156111924),(814,1878068121400131634),(815,1783483732595425356),(816,3318109),(817,3318111),(818,756685010740740136),(819,1026900988382969956),(820,954843394345042004),(822,1878051627853299732),(823,18790817812),(825,1603350193599430724),(827,14094753694022032130095),(829,3449175),(831,1400679964164792358),(833,1134987379439861884),(835,307041169819187842248950251548),(836,1143994578694602878),(839,9150287675433826271254),(840,963850593599782998),(841,819735405523927094),(847,1400667318371532822),(848,1035908187637710950),(850,1008926177124515936),(851,810728206269186100),(852,657604719426961424),(853,126041880375618785197236244),(855,7261357683376656168054850616082436),(856,38387896273771052065603622),(857,3481957),(860,2941225),(862,3449191),(863,3481959),(867,37480722248671019093557292),(868,567619070541664806583465346179552025690133),(869,153933104447495),(874,3481969),(875,6247244619348885847475057709973510),(878,233651590184968),(879,136354073264332),(880,172883715272957966974168034503667682017286),(881,68726255165481),(882,1139534415280119956),(883,140204376252439),(884,20605184120177088693891282883716882460),(885,1153060608734363821),(886,1153060608130384076),(888,270245118055989268),(889,8191151602079091572878),(894,3137893),(895,15533131404690875613254),(901,21475344401),(905,1035926876180766772),(912,14648255077280829849604),(914,98966516506685),(916,1035926878865449012),(923,69825901371479),(926,139104060407869),(928,567612091668746426044181759805425155457030),(930,945892588104301574292467490895),(931,1144039658134085701),(932,1117016417277452433),(933,911161349525590077253867667484),(935,572017632325853239),(937,1139534415213011092),(939,1616862093402497118),(941,16913375373),(943,9445872501804106449109),(944,38386863152510234679238678),(945,9408956491259564359837),(947,1837528577726980174),(949,8389361709),(953,103366442524805),(960,32947139749155317058322478),(965,32039670540121858879045636),(969,761166616981053461),(972,1878047778421571637),(976,1531279404817883165),(983,1661888742552256599),(987,180326417072136),(988,68725986926652),(989,414377899525849108),(990,414377899525832712),(991,436895897662758920),(992,7221379674953011468425913254453316),(993,136349240836228),(994,31133455808773400576843814),(995,262474420308376188456381071364),(1001,3984951637365066612804),(1009,10367565622014466637846),(1016,37783433354955438108090450),(1022,38387896242240905932324934),(1024,3800466180031243804754),(1027,202865264607273),(1032,1819524075560099884),(1033,572025879065829446),(1035,572024229798330455),(1039,1540287703718486098),(1040,12618036870511105556559),(1041,1139547059999383580),(1042,9335169523761287766069),(1043,2892057),(1044,846844077627690166491336065044),(1045,1720444885033271358),(1046,1540282755446382614),(1047,114860497212369227316109380),(1048,15237582618667923464254),(1049,3023205),(1050,1265563178176659478),(1051,423386198426435592),(1052,1387155418501308469),(1053,1387155418501275701),(1054,3383639),(1055,2474704065155258334920596617863188),(1056,3383607),(1057,279253417023684628),(1058,382840056878374934),(1059,3416445),(1060,3121505),(1061,4612235516962065334364),(1062,4612235513113774637133),(1063,218256749289476),(1064,153937466810388),(1065,1720444884832018494),(1066,1265563178176782358),(1067,1265563178176757782),(1068,1860056471401062422),(1069,11363649245956354228265),(1070,32039855025576994484183044),(1071,4612077878327904739348),(1072,12544348973408069525524),(1073,3383679),(1074,3137917),(1075,391859901389266964),(1076,4686036004056188289104),(1077,1387177408264028189),(1078,169330361147421),(1079,1148557009912430812),(1080,1612349146651205702),(1081,34088081866760),(1082,3121473),(1083,1580821749363753036),(1084,3579091739247999860758),(1085,572010485097603134),(1086,210562987049040),(1087,1544781406935744532),(1088,1391681012522254396),(1089,4160929809),(1090,193520556744781),(1091,13135613059885548470292),(1092,3416405),(1093,188567720722440),(1094,3514721),(1095,53332488126472),(1096,176478126587984),(1097,2629941),(1098,391859900852396085),(1099,115465033918161135642271766),(1100,140754468700221),(1101,162730942472228),(1102,1720444884831944759),(1103,3137857),(1104,1148557008301686972),(1105,4686036001307274739750),(1106,279253416688271382),(1107,571987392601653286),(1108,15975164124848787365896),(1109,1720444883154198590),(1110,139654687866966),(1111,16711139414),(1112,210563859578960),(1113,3023207),(1114,32039854985043497118449708),(1115,959370087072440467),(1116,12618144956902162350135),(1117,1153060607593193629),(1118,1139529467276009620),(1119,3416373),(1120,188572754493520),(1121,25692699239116721896177684),(1122,25692699239112873404039188),(1123,25692699239113973116993556),(1124,31133049957874784706805782),(1125,2924885),(1126,30528992889958886600376340),(1127,3579082728199984545812),(1128,3579091736498750930966),(1129,1121466132713889846),(1130,77078171598924046289575952),(1131,454896551270359060),(1132,3514709),(1133,1153060607593250925),(1134,3383655),(1135,1837526928593731665),(1136,1270064574820999191),(1137,1148557008301629628),(1138,4686036005155095838768),(1139,4685968442363652587568),(1140,4686036005155565453360),(1141,1153060607928737949),(1142,959370087072440477),(1143,572025879065509936),(1144,115465033918152339079282710),(1145,85838345315539249942134796),(1146,391847256468676661),(1147,1860016886029533206),(1148,37783433354932895502188564),(1149,262470492295753274419996434438),(1150,1445688469291941908),(1151,21475328041),(1152,3121463),(1153,1396185707164614694),(1154,572025878327296055),(1155,2531625),(1156,37783433282875301464260644),(1157,572013784035156050),(1158,4612235513111425548336),(1159,3449161),(1160,2892105),(1161,436900846270726152),(1162,3137847),(1163,465523892308108917260761201217490842075140),(1164,886454532439467932373360123940),(1165,1135034664815788228),(1166,1878069772278267964),(1167,1661854653530554376),(1168,117111142907997),(1169,4612235510914550038588),(1170,4612235510914415722556),(1171,1387141674270367780),(1172,1463728159052120140),(1173,1603349094557589540),(1174,15053020599040051159118),(1175,2793801),(1176,3023129),(1177,175930383720496),(1178,101167217672253),(1179,108210298332287599078989862),(1180,520002970203373528736757681221962320642054),(1181,3514711),(1182,2810167),(1183,1333121018595975206),(1184,3579091739247999860806),(1185,1396185707164639270),(1186,23623114846),(1187,4612172460519632535612),(1188,23689936956),(1189,1603372184301789285),(1190,1387177408264028180),(1191,144296839352540226358780054589420771393556),(1192,5192910944804508061749048802508820),(1193,279256165802983460),(1194,279256165802983444),(1195,23623114844),(1196,5192910944804508061749048601182228),(1197,1657385142790520909),(1198,563017030878871612),(1199,153933574111237),(1200,162730472685576),(1201,436887649513685000),(1202,1544764912113598486),(1203,222653050953734),(1204,208915598884909),(1205,1711436586065240109),(1206,2695465),(1207,572025879065452585),(1208,180325276237865),(1209,1531279404817883156),(1210,1531279404817883218),(1211,98966516178965),(1213,1878122546353291284),(1214,114860497212360430753120276),(1215,549700692219197857197966205078),(1217,180324605132841),(1219,15385147574503101579341),(1220,9445881507354093748381),(1221,180326417088520),(1222,180326417088553),(1223,3547445),(1224,8117553768722064375948),(1225,436899746759098376),(1227,11363649242107861958661),(1228,68725986992181),(1229,9408979013657022922912),(1231,114861087508179586625601596),(1232,1153060607123431581),(1233,4685743240939995267094),(1234,3023201),(1235,1720444884831576111),(1236,53332488536072),(1237,1477236208819634246),(1238,122060556427421),(1239,140202498285725),(1240,436895897662758932),(1241,2531609),(1242,4686036001307006304304),(1243,9150287672685047201814),(1244,1387155418031472676),(1245,3481929),(1246,846777897162416149),(1247,22078980104),(1250,1612358493842235462),(1251,11275468809),(1252,53331011903508),(1253,154487894016080),(1254,436899746758688776),(1255,1139538264442970285),(1256,1720444882952634419),(1257,3800484193329906098198),(1258,1265558230038773780),(1259,2810165),(1260,3481897),(1261,19931512840),(1262,1265559329550417942),(1263,391859901523484692),(1264,26297162157928486757777430),(1265,1950105371452784676),(1267,414377900465373204),(1268,153935319212039),(1269,21542109192),(1270,32988570238996),(1271,34088081866772),(1272,18791702550),(1273,18790645765),(1274,18790916101),(1275,53332622753800),(1276,118761550749717),(1277,8117414164280441471121),(1278,12618969110134265028615),(1279,1044961021926867077),(1280,21542125576),(1281,32988570238984),(1282,32988570394646),(1283,1711436586065690677),(1284,153935184723973),(1285,22078996488),(1286,8117414157133615890579),(1287,15790975927630359339028),(1288,8449599696438547423365),(1289,9371909852130196578344),(1290,117110270566547),(1291,436900846740488214),(1292,67707446749699107198189704),(1293,1711436586065633340),(1294,8117553784115428565140),(1296,4686036004056188305456),(1297,4686022493256701829161),(1298,1720444885033271351),(1299,1400652473018236948),(1300,127558718431396),(1301,202326045212720),(1304,175930249445405),(1305,180333128056873),(1306,1603340847750209572),(1308,4612235505416387600413),(1309,162730942472230),(1310,15237506057473788264470),(1311,819740899793092629),(1312,1531292598621872157),(1313,1139534415213011140),(1314,1139547610023633092),(1315,180324604715016),(1316,7674638264415596716168),(1317,1720444884832018526),(1318,4685909891720541560854),(1320,66497856833787026402869393),(1322,139654620749947),(1324,129757741350981),(1325,4686035992510107975709),(1327,66497856833789775383339156),(1328,15938558890169411821616),(1329,4686036001304657494064),(1330,4058770141607283441712),(1332,14094708658021262041135),(1333,4058770141607283261478),(1334,226506777952304),(1336,4686036001307274641446),(1337,196270208417840),(1338,1612356293946564678),(1340,140754467790909),(1341,77379554476576516559077533),(1342,626464157218722869561577939092),(1343,1035945576267300947),(1344,1612349146651090982),(1345,8191210148874247389329),(1346,1031425481885515909),(1347,4685936913315822444552),(1348,1612349146651205670),(1349,3136315826187538694152),(1350,945894395664112099662886658142),(1351,1657394489109307440),(1352,209461126332464),(1353,1531279404348096532),(1354,24696938544),(1355,1612345298226176038),(1356,1711437685778513980),(1357,38387453520385336395939878),(1358,1720444885033402430),(1359,1135007172124975158),(1360,1135033560404377661),(1362,15053002578593220976646),(1363,18790662151),(1364,1396163717401862163),(1365,170428463505427),(1366,1657385143259996197),(1367,1585336894333083677),(1368,1585336894333083733),(1369,4685909895568832315421),(1370,103374594950228149008785430),(1371,71637267518359673010102420),(1372,16643702838),(1373,3726656681889508229128),(1374,16644759654),(1375,136353871290479),(1376,990910679572979869),(1377,1139529467276206237),(1378,4612140928724499922964),(1379,1612358492500041798),(1380,193520556802127),(1381,129669839200694831606317076),(1382,22079307824),(1383,195720251220004),(1384,1477236208819634217),(1385,11437229051169969717255),(1386,202326045212752),(1387,193522435891277),(1388,24696938576),(1389,117111142457365),(1390,13023973324872827199510),(1391,1585335794821406800),(1392,1711437685778587708),(1393,120960776314901),(1394,208915598762076),(1395,208915598639163),(1396,16644759678),(1397,1396146124343336982),(1398,14020966716625669029933),(1400,886453927976544622506294968343),(1401,153937332477957),(1402,6896281739058667973788143892611076),(1403,1612345298024915023),(1404,1396170314471628822),(1405,1603340847884836932),(1406,14610298741270820560972),(1407,2515281262251981704483687591100420),(1408,210015244607582),(1409,15237433991081509568534),(1410,175930384293947),(1411,25389360799404313821626372),(1413,1026940575633997924),(1414,1333121018260430853),(1415,28789882900),(1416,216195324518236168),(1417,990909029164687517),(1418,972895727079120967),(1419,7221171720672784290419942993207364),(1420,195720251220036),(1421,1720444884026376251),(1422,23689609224),(1423,1819512527466668073),(1425,981902380337037398),(1427,238052791263291),(1428,572024229194088508),(1429,38085074311363111413989420),(1430,25703202876),(1431,4686022485557973049373),(1432,1531292599561445461),(1433,34088887173140),(1434,85837127758382136922685460),(1435,572010484828921904),(1436,421967749342139651675265246215633931247620),(1438,1477236207812411397),(1439,1026940575633998021),(1440,2941239),(1441,14942434715138039472204),(1442,14610393321811267543116),(1443,828762947890700311),(1444,1400689310483333182),(1445,229255355867204),(1446,216195324652470280),(1447,1603350193599430733),(1448,3579091732648782274568),(1449,1585335794821480533),(1450,1585335794821480477),(1451,103366442524835),(1452,436900846270316552),(1453,553976843054014486),(1454,25568968752),(1456,20871364656),(1457,3579091739247865643028),(1458,153935319040019),(1459,1720444885033402462),(1460,66498484090639526938181777),(1461,7674638264415596716172),(1462,130307430326404),(1463,51509735027116656698627264127892078596),(1464,1531279404817883141),(1465,175930383761463),(1466,274854729056008854737420501036),(1467,1400667318572466196),(1468,3800466180030908203016),(1469,196819494387791),(1470,1720444883556876350),(1471,495449291499372592),(1472,824251100920053800),(1473,1540287703718486038),(1474,115465033918152339079438415),(1475,846783026873813153361980653572),(1476,103374595819432222470094855),(1477,1603350193733673028),(1478,17114792038),(1479,10478448742390829391892),(1480,572013783363747857),(1481,1013430876867567764),(1485,22012280849),(1486,1031425481885589637),(1487,1603340847884836900),(1488,3579091739248268337174),(1489,563003285842878486),(1490,1711543788650594349),(1491,1540278906820018231),(1492,1387141674270367764),(1493,20736819220),(1494,270245118056046614),(1495,120960776315013),(1496,572025877857493021),(1497,153935184896022),(1498,38386973823958131698753565),(1499,12655038445049581330454),(1500,21475270701),(1501,1153061708313141438),(1502,1139540462392541341),(1503,463924093772226582),(1504,1139547610023370909),(1505,77379554490087314904318097),(1506,23018520596),(1507,391858252255772692),(1508,1139547610023633044),(1509,30528992813381748808515604),(1510,279256165937201174),(1511,4611965271844411818006),(1512,1012743163614333439190019227652),(1513,1720444884832075831),(1514,1441181021038223381),(1516,56629010030633),(1517,8302007727800557535380),(1518,999917878962151559),(1519,4058770140507771895876),(1521,9445746397716005191837),(1522,1396185707164614678),(1523,1396185707164639254),(1524,1873567272162541623),(1525,18790662161),(1526,1950128461331185702),(1527,1616862088905768998),(1528,38387195238940657773371433),(1529,4564057206446336809721012212007047),(1530,15385134050509878386741),(1531,1013428677709635732),(1532,3800421137435416928276),(1533,188023401275411),(1534,8302034751047790600349),(1535,1396185709312139317),(1536,24696963089),(1537,138554371571901),(1538,2695489),(1539,202317522141225),(1540,1711436585126035509),(1542,4685968444013859700798),(1543,9445746397716004733009),(1544,1148557009039925468),(1546,175930249560117),(1547,1261055730124251189),(1548,633900261816965561004399952032),(1549,981901280825409620),(1550,423386199433068564),(1551,4686036004055785652309),(1552,886453927976544622506294968326),(1553,2535563673064669888497507639869484),(1554,1860038328989499447),(1555,15385147558008279416877),(1556,115465033918153988346667030),(1557,75264081708555524902273188),(1558,563017030140936221),(1559,1603350193599430692),(1560,3800443658184346230804),(1561,1387177408666705956),(1562,202317522280496),(1564,108210298300736012535848998),(1565,563005485268828220),(1566,1612349146651181143),(1567,1612349146651205719),(1568,1261055728110698504),(1569,1540282755446358035),(1570,38085074460002242498510924),(1571,1540287703248683030),(1572,31133566489222998084861974),(1573,767611684168205080125381959686),(1574,114861087508179586625536036),(1575,1139540463197847709),(1576,202315508604967),(1577,4686022490508124471376),(1578,1711436586065559597),(1579,7220800292717316084018185115123748),(1580,1720444884026613847),(1581,314468810017979606455237853228),(1582,14905446627756328017964),(1583,193520556818509),(1584,1711437685778513973),(1585,136901412306998),(1586,16710942774),(1587,59152836575139768046038293449271525420),(1588,30829305680793252013326340),(1589,1571814550109012044),(1590,32038674249289996760563716),(1591,32039854985043497118474286),(1592,30224768984008543076139012),(1593,136901412503606),(1594,16711139382),(1595,262460819745340580137078677510),(1596,14093884489945752133694),(1597,4685968444013859553328),(1598,3579078225700204462100),(1599,139654687866982),(1600,16711139430),(1601,423386199433338900),(1603,32039854985043494433767428),(1604,1477234009930588228),(1605,6247229764068414440926157362839558),(1607,262472608284899501991146864644),(1608,14610298741271156154444),(1609,32039855016569794759639046),(1610,990909029164687493),(1611,30226244885681618611650564),(1612,1396163717401862197),(1614,1720444885033345086),(1615,8302003224201131196573),(1616,129757740572709),(1618,37782953730596274151309358),(1619,1612349146651090995),(1620,1333121018059104264),(1621,1616848897383784530),(1623,1477237308465479748),(1624,1860038328989442086),(1625,1261054626384470024),(1626,1657393389731881008),(1627,1261055730123956232),(1628,13134536697925339521029),(1629,1139534415280119941),(1630,115465624213971494951903294),(1631,1720444884832018479),(1632,1603336999258267693),(1633,210015244632123),(1634,1657394487230062640),(1635,1657394488773713968),(1636,1842030525804879918),(1637,1823980390281453574),(1638,180325276221481),(1639,2150079035656061487387155575750660),(1640,202317387923497),(1641,175926021685289),(1642,4612140935871191367748),(1643,1711436585126060123),(1644,15054128499942419603550),(1645,224855966539780),(1646,1711436585125765173),(1647,3984951637365066670150),(1648,1720444885033345118),(1649,175930249560109),(1650,15054128489496455135322),(1651,1657385141380980781),(1652,202317522141229),(1654,1477236208484065350),(1655,115465624213971494951764030),(1656,14094924830806597222462),(1657,15385147574503235821645),(1658,1612356293946564646),(1659,14094924830806597419046),(1660,792375319181330021054232731685),(1661,1531274456545263621),(1662,1657368647431487533),(1663,1261055727171174407),(1664,202316515500080),(1665,14094969866804146307119),(1667,153934379532295),(1668,76472970819332340091953300),(1670,1013431426018943123),(1672,1878056575655624724),(1673,262472608211112530648137654276),(1674,1711436585125773371),(1675,10920747237604623458312),(1676,103375702624076647056457748),(1677,202317387923473),(1678,126456119148646),(1679,208915598762037),(1680,29058474004),(1682,633900261816965561004399501397),(1684,1387164214124453908),(1685,1531279404482338869),(1686,208915598770235),(1687,32039855025580842439712786),(1688,1333091880732368901),(1689,1387137825308483604),(1690,421971238626475815890386589443662727397380),(1691,2515281263158786803708347927797788),(1692,1711436585126035507),(1695,76473302878739515617616004),(1697,195720251220053),(1698,1580821747216007212),(1699,1035947774888738918),(1700,32039855016569795229425670),(1701,1576329145255452749),(1702,233653603762224),(1703,981897982156013608),(1704,1148522920823586978),(1705,12617964804666367746055),(1706,114859316620739711664037924),(1708,1819512527668027438),(1709,756690507694317608),(1710,136901278089268),(1711,1540278906819895303),(1712,1603338098971279396),(1714,1153061707239112815),(1715,9445872497402972487837),(1716,1603350193599184932),(1718,6494042131851214160008),(1719,10773348925949834731524),(1720,783720904035377307),(1721,626464157218677832465591206033),(1722,14315123785353289572356),(1723,140199007273000),(1724,1031427681043259561),(1726,6896281735733937502409379012575250),(1727,1387164214124494893),(1728,247608864078205897098620190726),(1729,2150185509078979950898182321487878),(1730,1144014919122477127),(1731,1657381293090275375),(1732,10847144917140509089798),(1733,1062190941012775684812911058965),(1738,2576128491667399666100191602294790),(1739,224855832305670),(1740,6896281735733863701920082846433286),(1742,1477231810236170308),(1743,32039855025580842909474839),(1744,1720444884831682607),(1746,1000371018179327176932072439861),(1748,1657394489108856879),(1751,762659319474213650280250245124),(1752,1860056473280561207),(1754,136349911523349),(1755,1008892084881104917),(1756,16644497534),(1757,194071184932912),(1758,1144000075715485717),(1759,307041169819187842248950194204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739526,get4 s2739526 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739526 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9c4bcc6530a41 0xd541a585851303 0x18ac19a83b70cba 0x3a41ec81411926) (w 0x116c11583a90d92 0x94059888908b2 0xd541a589808d93 0x5046498335076e)) (q (w 0xc2c280847501d2 0x941d480b30d92 0x222422c845b0582 0xee417486868167) (w 0x222405981418776 0x116c01685670752 0x23ec24e40b388b2 0x357c1ec8c93064e))) (q (q (w 0x194433c82571552 0x116c22c80b30c3e 0xb04012822b0752 0x1c1436a8c508167) (w 0xb044a1893918d2 0x16aa24ec5a70bda 0xc3433e89e11376 0xafc0c445ab9abe)) (q (w 0x190c12b82590bda 0x19ac09082870c4e 0x66c1dd88c30cea 0x8ac2d5802d0ace) (w 0x13ea090c3a9004a 0x189427086d51276 0x132462584ad0c46 0x183440485ef0d9a)))) (q (q (q (w 0xba4649894f1922 0xea42d5812105ce 0xe64012822b0336 0x48622784530ffe) (w 0xee227dc8c11059 0x222406083bb0dd2 0xbd46c145ab917e 0xee469b83de8c87)) (q (w 0x222449d80c10776 0x95c30f8625117e 0x3392364c22b0752 0xea4148860918fa) (w 0x1ba61ec80fc8d9b 0x4ec24683891356 0x1ce42ea89bb0886 0xeec14986750ce2))) (q (q (w 0xecc1f782ef0186 0x113405f83a907a6 0xb42cb881b004a 0x14bc41f86e08187) (w 0x8bc32186e18a66 0x180c272861a907f 0x265c16985a9066a 0x19d41488287131e)) (q (w 0x186e32183bb1186 0x173433c8d5301fd 0x30c3f9464381c6 0x230e2a488088187) (w 0x22240a048fb988e 0x2cc3d888fb0cf2 0x9405f85670752 0x165c40d845908b6))))) (q (q (q (q (w 0x2ce061802d0fe6 0x90c117841b06c9 0x45414980c1136e 0xea431480b3017e) (w 0x116422d8025017e 0xb43f985971036 0xd9628b88108167 0x2fc11f8d811371)) (q (w 0xe4c02e885c9273 0x19c44dd83270656 0x37c1d48c930776 0x2cc4a7c3d910bb) (w 0x116422d8025017e 0xb43f985971036 0x90c6b789ec8167 0x36fc19a82930bd6))) (q (q (w 0x22241dd83b906a2 0x407186430c52 0x116c22c80c30166 0xea43f985971036) (w 0xb405f85670336 0xa1c08540b3804a 0xb4c11780a3047e 0x22242ed83bb05ee)) (q (w 0x4542e6892d117e 0x2fc34780fd13ce 0x30e4428c8e8147 0xeec1dc82f71a25) (w 0x1b9c051410b8752 0x113c22980250752 0x28e05984551036 0x38c07e8d110b99)))) (q (q (q (w 0x9405f83a90146 0x151409087b08147 0x115440d8025017e 0x253a051c0a30166) (w 0x113c051812181c6 0x9405f80b308a6 0x20b468886788147 0x2ce01280bf0752)) (q (w 0x20fc2d586d10c35 0x18e410e82e08b57 0x3044aa88bf1022 0x145c34584270526) (w 0xeec1dc82f719b6 0x38c06f80bf0752 0x31e416a8526884f 0x218c36a823f170a))) (q (q (w 0x19ac338898f107a 0x141c19884270cea 0x2cc06f80e30b56 0x940168567017e) (w 0x86410142d58752 0x181c40883770316 0x17b469483db122e 0x169c28b898f0cf6)) (q (w 0x162c17b87090e06 0xb54297822d0dc2 0xea42d583310a0e 0x2fc01685670336) (w 0x38c06f80e5004a 0xd942c7418b8166 0x263c4318d29132e 0x2fc69586750cd6)))))) (q (q (q (q (q (w 0x80e2b080e301be 0x62c10182ef0dc1 0x2fc1d480b301c6 0x2fc60e40b3804a) (w 0x2df43058cf68317 0x237443185491012 0xeec14882870cd6 0x66c1d48939047e)) (q (w 0x206c0598025017e 0x28c01687f30b2e 0x3943d880e301be 0x23646be83da8407) (w 0xea43088619107a 0x205c40442d5817e 0x80c29783318a92 0x39406f87b105aa))) (q (q (w 0x165c40d80250316 0x80e051802d0fe6 0x202416ac5490f61 0xd962b08a4b113a) (w 0x346407283310f61 0x1c0c2ea88890cf6 0x15841b287090e02 0x1fcc2cb881b0406)) (q (w 0x28c01280bf005a 0x265c68984808407 0x19d4444898f0d32 0x2512085c0bf0216) (w 0x2302198c8890d32 0xc8466d83db11be 0x34bc1ed4321803a 0xc8408185cb107a)))) (q (q (q (w 0xcc41dd80df0752 0x62c1d480bf18fa 0x9405182030317 0xaec15f8c6c8147) (w 0x31e448a849c8407 0x100449688df0a0e 0xb4c16080250336 0xcc615d8c5c8643)) (q (w 0xd9622c82c10d91 0xb442c985150ec5 0x15e42be84f50556 0x13d419143778eca) (w 0xd72191c3770af2 0xecc226835d87de 0xb4051837787a6 0x151440d80b30fe6))) (q (q (w 0x204410b8608884f 0x22fc31f8d291072 0xa4c05f85cd0ba6 0x40c02c8cda842f) (w 0xcd4306821701fa 0xa4c05f83a900da 0x4c202cc45908b6 0x19d404285e3171e)) (q (w 0x26dc1dc86df01b6 0x30641ff842f087e 0x113402c871d027a 0x2fc1d483d30766) (w 0x206c05987390526 0x1fcc051802d0a8a 0x322202cc427004a 0x1b84338810b1376))))) (q (q (q (q (w 0x38c1d482ef0776 0x9405f8455183a 0x1ec46dc87b100b2 0x1604142895880b3) (w 0x11bc23386df09ea 0x28c1e983b306ba 0x1643ff8025017e 0x1b63f9802d0886)) (q (w 0x3f42e5883d11f5 0x2172059c0bf0752 0x2cc1ec80e3017e 0x151440d845b08b2) (w 0x1c72059c0250f62 0xecc4a885bf027a 0x1ce43f9829307a6 0x764638410b817e))) (q (q (w 0x40c121811f0036 0x19d42ea898f0bc6 0x38c08583ff0772 0xea40598c1d01be) (w 0x16405f80a30336 0x1b439c80250526 0x1b622a8db880b3 0x943d880590316)) (q (w 0x2ce1bb87f280b3 0x305a085c0bf1905 0x30611580c11366 0x30439c80b30215) (w 0x1824148883a8167 0x24b415d82bf117e 0x62e42289e70b9a 0x2cc0ecc0fd08a6)))) (q (q (q (w 0xea402c80e50216 0x9405f80a3005a 0xd92051c53f00b3 0x1e9c05f80b381ca) (w 0x1fdc2b380250146 0x164016859b0b2a 0x28c08587a6842f 0x1642cd8025042e)) (q (w 0x36141ef4217805a 0xea407e85cb107a 0x16543da8025017e 0x16410b8455005a) (w 0x2fc22784530242 0x3f2090c025042e 0x48405f80e50316 0x85c01283a908a6))) (q (q (w 0xc84336861e8243 0x11fa0c5c2f1093a 0x1a641698c89125a 0x19c4444801b1376) (w 0xea41dd88c7077a 0xe6427d80e701d2 0x22241bd8d988643 0xe6424186990d2e)) (q (w 0x37c07183a918fa 0x48405f835d983a 0x1ed210bc025042e 0x42c10b83778a7e) (w 0x48402c802d0b2a 0xe4c3434121804a 0xef61118a86842f 0x311a213c5010c1d))))))) (q (q (q (q (q (q (w 0x36ba21fc3a9178a 0x17c46108533092e 0xcac02e85170bd2 0x19c44c788dd1376) (w 0x324c1dd86750cd6 0xc2c21f80df01c6 0x13ee169862a893b 0x3f2059c0b30215)) (q (w 0x175432185ab01be 0xbbc1dd86751112 0x116422d85670752 0x1606012802d0f26) (w 0x190c374885d07bd 0x19ac44485d5107a 0x90a2c9c3a90cea 0xa4c0a68cdb0c52))) (q (q (w 0xbc46df84b1066a 0xeec1dc82e705d2 0x132c2c087a90b26 0x159c1d480a30f56) (w 0x1643c9845908b6 0x116424e8025005a 0x940cd83a908b6 0x28c631449d8f26)) (q (w 0x1641d4849d084e 0xd7622a835c8147 0x31da051c7930146 0x127615e82c3043a) (w 0xb42b380b30049 0x62a059c0a30f26 0x293419080e901ce 0x2cc22a83991216)))) (q (q (q (w 0x943c9819b0752 0x16463a80a38146 0x14844d284828167 0x110c44c88948317) (w 0x762060c0c10e76 0x39408580bf0752 0x76406087f683b3 0x9405180b30a72)) (q (w 0xb60908059005a 0x34d2051c8dd1231 0x25941ee40b382a6 0x55417788c48183) (w 0x189c13a80b28243 0x54c27d86750cd6 0x19d44c7823f0482 0x36c54640b38456))) (q (q (w 0x20f446e886307ba 0x9d629f87aa83b3 0xc861d483c50771 0x1adc35685fd0145) (w 0x28e24b81550946 0x23321e2c6d51869 0x20b2090c1210a66 0xbbc09044cb9116)) (q (w 0x222c623412182aa 0xa7614e86d689f7 0x3941158b7704b1 0x14c1c78afe8b03) (w 0x21e424188851562 0x175405e83a90202 0x20b441e86970d02 0x2fc2c0459388aa))))) (q (q (q (q (w 0x16ae04481cc8b03 0x306074817b0181 0x12c22f5c5091169 0x33da305c4ad1a7e) (w 0x1602307c8dd10c6 0x2fd43cb458182fa 0x25d41ff8b168c37 0x18a617788890412)) (q (w 0x2d8a315c9d10481 0x5d40f3466d817e 0x162c15e84fc83cf 0xb346a844fd8b1e) (w 0x162e1858bf0859b 0x4822c7c4431141 0x38c6ca468b817e 0x34bc1d483df07b6))) (q (q (w 0x1b2609d84948d1f 0x2b3a370ca73173d 0x3562373cb010dfa 0x1bf60bb86e98a2e) (w 0x175434c8af30185 0x19d444480e301be 0x30e1d483b913ce 0x112e27a844b0af1)) (q (w 0x132a3b1c5011a99 0x14923c9c0e300a6 0x1b1446f869d09e6 0x18243668c7d16c6) (w 0x159c1d482c30b5a 0x13ce143829108aa 0x1824283892d16c5 0x11541d4829109e6)))) (q (q (q (w 0x1b1a279c2c3057a 0x301c291834d869a 0x1b362808c628d8b 0xb8428b8d171021) (w 0x17ec07180f905be 0x2c405e85930c7e 0x115411085671b16 0x1c242998bec8b27)) (q (w 0x1945ac45fb9536 0x272241cc399105b 0x2fc29c880d0616 0x8b445a483f8a76) (w 0x222e29c878690f3 0xd6c376483f907e 0xea434588028ddb 0x1b5c14387c68d17))) (q (q (w 0x1943c98a3b196e 0x34cc2fe85d50442 0xeec1788681131e 0xc2c1ed86791112) (w 0x15e23c9c8150752 0x20c04683a709ea 0x4ec16581370922 0x160427d87b501b6)) (q (w 0x11340e083a900ca 0x110c6b381f10f26 0x20fc3fb876d0d16 0xa72046c53b101a) (w 0x38c0bc85cd117e 0x19427d85f90206 0x1cec14ec2930442 0x203440a83a9011a)))))) (q (q (q (q (q (w 0x222c29c80bf0a76 0x16063768578811b 0x1b12345c4551071 0x19c44c786d51a66) (w 0x502362c2210cea 0x116c22c86c5053a 0x14ec3f68501084e 0x2342b3868b0fde)) (q (w 0x133a376c3a90242 0x20e6110879380ca 0x116c22c86c50281 0x20fe071885c8d8b) (w 0x1ebc402485d88b2 0x1ebe26b84d9152a 0xea4213810b04e9 0x190c4a780fe912b))) (q (q (w 0x50433a88890baa 0x225422d84590752 0x45423d856700ca 0x1e4a321c2210f5e) (w 0x2a2a3c9c7330526 0xea4032843f1b3e 0x116c22c830b112b 0x1ebc3c98899884e)) (q (w 0x14ec32183a90442 0x190e05f808d0dda 0x116c22c883f087d 0x14ec3be830b084e) (w 0x190c21fc77f0752 0x31fa046c0bf011a 0x166c3fb89c90616 0x1fb2321c0bf0b2a)))) (q (q (q (w 0x1a2c3f7853b1132 0x190e321859b0752 0xe341bd850714d9 0x23405f86428ddb) (w 0x1e4e10c8d588c87 0x16543c3877f06b9 0x190c046859b0ef2 0xd760e5808d817e)) (q (w 0x64698896d0f6d 0x1a2e2c9868a8c87 0x110c6b347af8f2e 0x8845668ad0907f) (w 0x1e543cb88949133 0x201c60348958e26 0x4f422184910712 0x2e4444a870f12ee))) (q (q (w 0x1c4c213844d08b2 0x166c29d87290f2a 0xd7437687af0f22 0xea4046876f0442) (w 0xea4061866c811b 0xd762818b748187 0x1b12336c89105c1 0x172a362c5670752)) (q (w 0x31f420682370932 0x27240618b110206 0x484110856700ca 0x30e40782870752) (w 0x27b224cc58f0fe5 0x8844e4882d07b2 0x110c191458f8732 0x1ca62a0881a8647))))) (q (q (q (q (w 0x30c24c47af811a 0x206c14282930e72 0x48419187fe8187 0x1ce2191c5970752) (w 0x163c3f98323053a 0x206c3d788090186 0xea43cd8783101e 0x17ac63d40c3811a)) (q (w 0xc84279840d0802 0xa1c14886ed08aa 0xba41c98ccc853b 0x14243388c5b1376) (w 0x159c22c86c50282 0xa1c14882930dda 0x8841d48121053a 0x1d042b08be88643))) (q (q (w 0x39c05983bb0282 0x8ac16080c10ec2 0x159c25b85490f62 0x48414e82930dda) (w 0x30c19082210752 0x234407879b0f06 0x2cc21388088167 0x1e6c40783a90642)) (q (w 0x2ce04680c30f06 0x20e2060c057034d 0x2ce04687830166 0x8ac16082d7047d) (w 0x1e6c05f80b28187 0xa41b140b3811a 0x4861f28cba8053 0x329214ec13b193d)))) (q (q (q (w 0x13543c042d789aa 0xc8e26b835c8643 0xe7a1aec1831871 0x2a543a54363871a) (w 0x10065678c56873f 0xc0224cc2b111d9 0xd842ac84a9175e 0x10ec2bc83eb0792)) (q (w 0x3944f344d58b36 0x15660328c4089e7 0x20343c38bf90f69 0x14ec29f85390752) (w 0x14042fd8b7c8b1f 0x109c42e84fa8bd7 0xd8c29d87ab0616 0x1941d4853f0f5a))) (q (q (w 0x17ee29d880489f7 0x2aa45d383bb1a5e 0x11644448841107a 0x2fe426585cd0b96) (w 0x13ec16080e50ab2 0x321a265c3a900ca 0x324a27dc39300be 0x17f441e8aa9034a)) (q (w 0xea436d86cf0c4e 0x2aa46af8c92834b 0x6a42f98841107a 0x5340d28cd1064a) (w 0xb9c25684b109c2 0x149a0d2c2210752 0x14fc3b84325869a 0x163c265843e8a4f)))))))) (q (q (q (q (q (q (q (w 0x132e3cb8024887f 0x14da2acc5390fed 0xd9431384db09b2 0xea4115810b1932) (w 0x42e0728a4d0582 0xd9629c88150059 0x19c43598b190059 0x14de1d482ef1526)) (q (w 0x10fa2c7c7fb0059 0x18c081436586ca 0x1d0629f87ac8d8b 0x42c265474b805a) (w 0x10fc1b285670e96 0x11b429b858e8217 0x42e21f810b0766 0xb721b2c5150dbd))) (q (q (w 0x19bc3c142dd88ce 0x145640882de887f 0x14de1658a8312fd 0x206c1d484271185) (w 0x301c1c98c5a8b1f 0xaf4161858903ae 0x1b5431f82df05c2 0x1942e885d31622)) (q (w 0x203c3c1843f0442 0x206c407858f00b2 0x1d820ebc10b0f62 0x75c40d80e50582) (w 0x1a3c433443f8216 0x172c420883d1556 0x203c21f845910a2 0x42c40d81d70582)))) (q (q (q (w 0x10fe5a084be83af 0x12fe19384fb0655 0x75a27dc8f70b95 0x2e322c7c10b0b72) (w 0x163c3c183a917f2 0x203c02c810b03ae 0x22fc315410b8216 0x163e0a9824083af)) (q (w 0x18dc31c886303ad 0x18ae149873883af 0x1dc2337c5611169 0x164e3da87ad0b26) (w 0x3943e2853313c1 0x18603088728d1f 0x17541da86a312ad 0x1941cc8101035e))) (q (q (w 0x164c0728a4d0f0e 0xe4c55d45938a7e 0x5cc17783ff014e 0x1943f780ab0fd6) (w 0xeda0b9c7790562 0x195c44486d9073e 0x29c1c98ccd0ca2 0x5cc26380a7834a)) (q (w 0x116438c87ed0272 0x220c11081b306c6 0x19416080e50ec2 0x1de43fb87a70172) (w 0x14fc2c987ef1b6e 0x42c1d48567011a 0x1e0c407868a82e7 0x5ce0b987f31036))))) (q (q (q (q (w 0x5ca0d2cd4d0c79 0x9ac12441b38a72 0x36d4158854504d7 0x5cc059810b0156) (w 0x14e43f941738366 0xe7e29f8a3e8367 0x2ac0b9808d1a12 0x8c430145938216)) (q (w 0x96c12b8ca902ee 0x1e2345c61f0bea 0xa1444c407980ae 0xcd434583930c52) (w 0x1d846cb85a908b2 0x1cc4177836300f2 0x2c407280650e6a 0x2ac1d480bd0172))) (q (q (w 0x2ac684859b0582 0x18a605c872280f3 0x36f40558d0900f2 0x42c0558d090b26) (w 0xe7a03cc08d02e6 0xe84248439f9782 0x1a2e0be88c88b27 0x1d841b18459014d)) (q (w 0x1a2c39984c70442 0x2e4072873500ca 0xb0423d83a90ace 0xe7c5e08dbd0c52) (w 0x1e404681730216 0x2adc62740798a72 0x4ec046c2b10886 0x5cc08580ab014f)))) (q (q (q (w 0x1e40858db50166 0xa063798280873f 0x1a2e09d82dd0921 0x2fc22188bb0f35) (w 0x1e40b9810b1b6a 0x202422684268de7 0x3b41658549026e 0x734044826b0eca)) (q (w 0x4ac08781110f86 0x9340b6816f0276 0xea46da84430562 0xe7c3b2810b0156) (w 0x5cc37985971036 0x214a03cc0b300f2 0x173c5c4408999ea 0x18ec059c841107a))) (q (q (w 0x2d2412a412b8c6e 0x1e20b9c2c10a1e 0x42e08580bf0996 0x30fc1778b4b0d75) (w 0xb426b88050ff6 0x42c1d9846d0a76 0x864304410b80f2 0x16403c426b843a)) (q (w 0x3f202cc10b101e 0x7f46344079817e 0x7f6154857c8217 0xe7e0dd82871915) (w 0x2f9a265c6470661 0x215c07e46f381b6 0x75e0eb82de8e63 0x37c39acbab0481)))))) (q (q (q (q (q (w 0x20440eb474b845e 0x5541438291163e 0x1d840298cca8ec3 0x88446b86e71622) (w 0x1b9e22a81550e96 0x1cc61d880df0e61 0x1aaa3a5c83501f9 0xdc0c646ab917e)) (q (w 0x90428c83c0831b 0x22fc355886314c2 0x5542fa85f30bfa 0x24fc0c681a88483) (w 0x16bc31985ed0482 0xa440eb82c3037e 0x8840aa88d7050e 0xe84246418d88aa))) (q (q (w 0x90629d879a83af 0x22f21e0cdbb0905 0x209c07e45af8192 0x1aae37585788c67) (w 0x1bae16d879305bd 0x21409b47619022 0x12ca3c9c46f0f03 0x2caa3d7c4f505f6)) (q (w 0x8140e647c58432 0x152429d87b0840b 0x20d61c98520900f 0xe7436ec6dd0ba1) (w 0x204242bc6c500c6 0x110c395485d843a 0xa5c30348678876 0x217417048918512)))) (q (q (q (w 0x139441a485d85b6 0xc0241acc59066a 0x6e46ac435786ae 0x145c0dcc76110ba) (w 0x18341c98cec8ec3 0x13a44ac3d908b2 0x8b411f489980ce 0x22861d88c68913b)) (q (w 0x22e458181e7112d 0x23060648a0c83cf 0x201a462c3a11835 0x21045f348c790a2) (w 0x201c07288c70b96 0xf7416388a0900f 0x39441e8c251606 0x201e403872887bb))) (q (q (w 0x121418683510651 0x22d42f783910312 0xca622784530c06 0xa4412181d105c1) (w 0x27f4194872083a3 0x180c2f781890002 0x14ec403432981ca 0x20f443181e68e43)) (q (w 0x4d20f3c45501ca 0xe0c1c0820f1ae2 0x90639082408703 0xe0e148821d0185) (w 0x6a2390c04107c1 0x4c171480797aa 0xbfc17d8345001e 0x228659f83ce868b))))) (q (q (q (q (w 0x2bc05d80530ec1 0x15418688368ec3 0x23260718d06918f 0x26b2463c0e3118d) (w 0x14408048d78892 0x113446b87490286 0x1fcc09d8d730ba6 0x189416088830e3a)) (q (w 0x1f5422480e517ce 0x23c43b2873900b2 0x1c24312893b0582 0x30a40728be70c4e) (w 0x1894313893b0e12 0x1bf2476c0e517ce 0x8ec3b081a102f6 0x21044d189d90c6e))) (q (q (w 0x1e0c5f382210c46 0x39405588ed101e 0x1e6c05780bb016e 0xf720d0c2d50482) (w 0x20f40728b030e42 0x68629d81a08477 0x201a1eec9db0351 0x17442e989d90c7e)) (q (w 0x1bf611080650202 0x2f9c5db891511e1 0x2c7a390c4550582 0x1d8617082db057a) (w 0x28aa476c1a10e51 0x17f440348f78402 0xf6424148078c82 0x201c32c86a3131a)))) (q (q (q (w 0x1941cc82210dfa 0x23b247dc7870dfb 0xe041d249158a7e 0x24447a80750572) (w 0x8940a181931ab2 0x35cc04181c103e2 0x18c28b871f0272 0x20543b6805100aa)) (q (w 0xafc5dc83288287 0x1a8c64c82590576 0x210441e89bb0c7e 0x172c2e885d30baa) (w 0x205425b81430202 0x1fdc0cd822b01ca 0x2ec47d84491792 0x23b45e487f7015e))) (q (q (w 0x90405b873b0156 0x15040d089150f6a 0x90629c87d88287 0x23b40d080590286) (w 0x6842a0879e8287 0x4e46b941438286 0x120c5578afc8343 0xf44b1432998be)) (q (w 0x15e186805707c2 0x22d2321c0210c85 0x88433648ed882a 0x88c386466d8732) (w 0x3a456948fb8442 0x245e51a885a922b 0x241e0d489070485 0x15f248cc4e114b1))))))) (q (q (q (q (q (q (w 0x208e14282931046 0x24b607e89b31751 0x253e11580e51759 0x172c45f883d1051) (w 0x22f2414c0fd0b9a 0xa4c41448bd8156 0x1b7636e810292a3 0x8ac0518a7910b5)) (q (w 0x8ac0728c488147 0x514401485b8f6a 0xaec59c41458f52 0x263c64c80fd1afe) (w 0x1a0402e86270baa 0x39411583e1106e 0x15443af48378616 0x1d7e505832c8aa3))) (q (q (w 0x278412c8531087d 0x1a3e3478535087f 0x24b24acc17d152d 0x8c4636496581ca) (w 0x1a3e072868e92db 0xc2c347497782fa 0xebc643497f82fa 0x26066238bfb16f6)) (q (w 0x261651e82b91ac9 0x15f24c6ca271931 0x16024cac43b048a 0x10ec2be45818876) (w 0x252e104894a933b 0x268e1c884150909 0x245a109c21305bd 0x15f42bc828509c2)))) (q (q (q (w 0xb0c109491782aa 0x269618589828427 0x7624d5c0ad0b51 0x109a0ecca4b0a5a) (w 0x1d0a213c8170a5a 0x1134213481796ae 0xb6c10e8330936f 0x34418149b985c2)) (q (w 0x31ac21443038892 0x17c17987b68853 0x257e02d895e80bf 0x21c24e0c05b1411) (w 0x120a4e1c5030622 0x1d16431883d0e8a 0xb824e8c38b0905 0x12024edc2970436))) (q (q (w 0x2bfa4f2c44f080a 0x101446f49e7882a 0x3162505c4830902 0xafc0e74a0d8a02) (w 0x289e4dc8891143f 0x22444dc4a2b8c1a 0xc9c00e82f8945b 0x19146484a2f865a)) (q (w 0x268c5154a35945e 0x28fe0728bb2946f 0x293605d80af05a5 0x2b624f2c9e5146d) (w 0xf5425d4a4f8732 0x218c0ec43d58a62 0x294e68e87aa83b3 0x325a52bc0230941))))) (q (q (q (q (w 0x6a41c9817f0046 0x224252cc9711476 0x259c4484895912a 0x29862c48c3e94bb) (w 0xcaa533c05d1679 0xc541f040218042 0xec46214a6d81c6 0x3f44b38a2c94df)) (q (w 0xc2c5fd86ae94e7 0x38c18a8a3c8d5f 0x28f412984c094ef 0x218c65e425391ba) (w 0xe7a53cc50111ba 0x174195439f845a 0x311434685a705da 0xebc26b837908be))) (q (q (w 0xfb45d38a3d07c2 0x2fec18588dd01ca 0x259c4f943ed907a 0x135e2f685f10b4e) (w 0x167a541c4671a8d 0x27cc28b4a878b06 0x2a2e30389f392ce 0x2564361898f0145)) (q (w 0x1ffc3c188090f36 0x1b0c2fe893e8147 0x20243cd895902fa 0x1e1a49fc7ff0f06) (w 0x1de43be8a13084e 0x25fc3b74a8d87a6 0x1cdc3da4a958f2a 0x1fb44bf8778952f)))) (q (q (q (w 0x28e29c80a29537 0x284c3c38173106d 0xf4c3be877f0ef6 0x216c0a241738456) (w 0x516128817d0b16 0x51440680e50e41 0x28c0a2ca9b02e6 0x24fc2ca81448147)) (q (w 0x1aba051ca950146 0x1a5c0a2c83d11ba 0x244c241805500ba 0x1b433641738616) (w 0x27222c5c7b11046 0x14e42c546af8dfa 0x15143d5458b9aee 0x6cc051858a8e43))) (q (q (w 0x162e18586ae8367 0x1fe440686fd0dcd 0x6a2373ca8d0b16 0x1ae6110850b0d72) (w 0x1fdc3bdc15500ca 0x1b9c3f687eb0ef2 0x1abc3c141b38366 0x16543578a8c8dcf)) (q (w 0x1b9e0d9830b0dce 0x165440686fd0319 0x202440287f90efa 0x28e0d980a30dce) (w 0x1942ca86b90fed 0x1fac3bc87f302aa 0x28e0d980a30fda 0x1e543c887370395)))))) (q (q (q (q (q (w 0x1352051c0a30f36 0x10ec3c1818d8aa2 0x22fc10489168367 0x55411081a90bea) (w 0x634032843b0ffe 0x206a0d9c43b0366 0x165c3ff87830ef6 0x6ce05181b30b36)) (q (w 0x20240c6c59b0319 0x6ce051843b0366 0x10ec0d9818d0f35 0x1b43d840a38146) (w 0xe6403289771226 0x1b618587f30f06 0x14d41ea8b4104ad 0x72e29c8a8c8367))) (q (q (w 0x190c229844f13cd 0x27240bf89131326 0x1c9c11089630732 0x1944bb87a70f5a) (w 0x2684036853f0396 0x1b618580a30ace 0x68c193849f19a1 0x23742fe86570d9e)) (q (w 0x5f44ac86c30d82 0x15143d882210616 0x1ffc3c1859f0732 0x279a0d1c06d0fe6) (w 0x258c05a899302fe 0x205439d83991392 0x159c22a8453089e 0x12644fb830b00ca)))) (q (q (q (w 0x25dc0328a9704c6 0x2254080417f8616 0x175432b821305c2 0x1b0c360872f0c82) (w 0x142c21383630932 0x1e9c3fb82630442 0x25dc0bf87ef0fd6 0x68c2ca8a8d00ca)) (q (w 0x1b6051830b00da 0xbac0bfc63f1455 0x6bc229844f0ba6 0x1eac0728b510202) (w 0x1ccc032853f0732 0x201440480a31342 0x1b43be87f90fda 0x2ac13189348347))) (q (q (w 0x2cdc41687ab0cda 0x203422a83990442 0x1fb43be81a30b2a 0x1b6051806d1012) (w 0x68e31b85cb14e5 0x190446e8a6105bd 0x303a0d7c6590c9e 0x6bc38e8971027a)) (q (w 0x206c2138b91089a 0x25fc3d882210a8a 0x1ffc3c188090616 0x1b920d7c06d0876) (w 0xfac26a81cb932a 0x28e03680a3035e 0x1834408873d05b1 0xe4c1c684e109ce))))) (q (q (q (q (w 0x1c14603852318b2 0x237435f86410d9e 0x884280850b0d86 0x1ffc3c188091036) (w 0x28c2cd8597101e 0xfea036c06d0876 0xc841d88107080a 0x17c66885a90b0e)) (q (w 0x1b5430182df00ae 0xa24320883d121e 0x1a6c34e8509052e 0xf0433686a30d2e) (w 0x1bb422a83990906 0x26840a140578442 0x150440d80570e72 0x1fcc03687ff101e))) (q (q (w 0x2a1c39440578f06 0x50a02bc05700da 0x14ec036405f846a 0x21ca02bc0570147) (w 0x1e9a083c2c101ca 0xb043b841af8a7e 0x155456143d58f0e 0x39416a43fb8932)) (q (w 0xb8431d85cf0202 0x1942be82850442 0x1e0c02b843b00da 0x41c3d8449f8146) (w 0x1e0c11080650a92 0x28c24f85971036 0x22d202bc06d00ae 0x14d4466406d85d6)))) (q (q (q (w 0x28e0aa82ef1796 0x293a083c0d31509 0x299224fc6f70daa 0xa8449145518442) (w 0xb5c2b74555882e 0x5dc66745878462 0x1bec1ba858c8b2b 0x30c308898f10c6)) (q (w 0x30e2ad822b047e 0x1ac20ebc46f03ad 0x2b2a1bac2c70306 0xe9a358c5d311b2) (w 0x4f4245833b0682 0xb821a0c42f091e 0x4f460c442f8446 0x1e3402c878e8d73))) (q (q (w 0x1bf61048afa8dcf 0x1d3239ec2ef15f5 0x2f0a3bdc75100b2 0x19458e482388d2) (w 0x115c2838590905b 0x40c00e83be8b23 0x222435185d5017a 0x10d44d748378d32)) (q (w 0x40400c80fc90b7 0x61418a868e90e7 0xa641458c5a912b 0x2aac43982d2919b) (w 0x18dc31d88410b9e 0x2e945738602922f 0x40c01a8af4926b 0x128a49fcb7101fa))))))))) (q (q (q (q (q (q (q (q (w 0x1c0c10486bd033a 0x33842808a210e02 0xf220cec4e3092e 0xcd24acc3450872) (w 0x743c549778806 0x40c1df83b9006a 0x3445c9499581fa 0xb042ad890c935f)) (q (w 0x1e9402c87a2921b 0x256e1cb895a93ef 0x28862af855d05ad 0x298a50bc30b142d) (w 0x14ec3e74a618442 0x1b0432b8a6694c7 0x2636115898c94cb 0x22fc41e886d188d))) (q (q (w 0x2dc07e85cd0b96 0x28c2988a9294cf 0x135429e877a950b 0x2a1e1d18bfc8ef7) (w 0x108a546c3511b39 0x21dc22e4a9586aa 0xdc4184832690ef 0x61418784c086e3)) (q (w 0x32745a38a3c952f 0x205a54dc8630a02 0x28a2551c285052a 0x28a625784df0292) (w 0x3400880090f85 0x2aee29c876c956f 0x1d72348c53d0d21 0x2aea3aecab70a76)))) (q (q (q (w 0x1a443ae8ab70e6e 0x340048011156e 0x5240e18a288ebb 0x2ade06a83cc9453) (w 0x2a12565c2c51635 0x13a44174a85817e 0x2d8412b42e985d2 0x275e4eb8ba6905f)) (q (w 0xada566c6e30d4d 0x70c40b824b01a2 0x5263a181c90292 0x8840be8a711575) (w 0x99c13186650d26 0x14ec35081490387 0x1da400680090022 0x70c3504149846a))) (q (q (w 0x3400480110a76 0x156c14185228387 0x1cf20e4c4e30a02 0x156c50d86f50ae6) (w 0x70c55185390eda 0x14ec35081490e9a 0x138c00680090022 0x14fc34941498ed2)) (q (w 0x14ec350809d0387 0x2aec00680090022 0x443b481490d4e 0x70a0a4c00d0012) (w 0x199429c876d12de 0x5243ac8a29099a 0x4429d86a10ed2 0x72a0a4c00d0012))))) (q (q (q (q (w 0x123a0e5c3eb0b36 0x48c3b68751136e 0x267406a85390a7a 0x4429d86a11792) (w 0xfac2cd800d0012 0x5243bd81cb0876 0x1a4206ac75d0eaa 0x2406a874d00b2)) (q (w 0x3560a4800d0022 0x26ba0a4c42d091d 0x3543e141cb887a 0x2600680110012) (w 0x1282006c5450d25 0x3d429b40d591b6 0xa0e203857084c7 0x1a464dc82990661))) (q (q (w 0x15b2349c22b179d 0xc7c250456d89d2 0x95c02a896c8e87 0x188408088731556) (w 0x14f43e146218b9e 0xba620c82e88e9b 0x1d5605880bd0a2d 0x49a3acc3e50791)) (q (w 0x10f41e4412780e6 0x1da62cc89888ebb 0x1db641e88dd1301 0x2c2c3bdc4cd1235) (w 0x1bbc1e483ff0c2a 0x14043528a3d07d6 0x14e434487370ab6 0x14ec350830b0d06)))) (q (q (q (w 0x18d4012866901ca 0x1d3459182e3046a 0x241a18339067e 0x1cdc29c8688902f) (w 0x205c26a86a511b7 0x19a429d86a104ce 0x2c8c11a8635004a 0xd0c19c833f0e9a)) (q (w 0x70a40bc1c30012 0x1a820e1c66512fe 0x205c0e1896d8a76 0xce419f874d1646) (w 0x12fa0e1c0090686 0x3a40738c930caa 0xb433240e78752 0x2c8c31a802c81d3))) (q (q (w 0xd0c19c833f0e9a 0x137c259402d8012 0x79452f417182e2 0x1aa409f81ed0966) (w 0x2fc2db885707fe 0xc2c1d982e301b2 0x1a0c35385bb002a 0xce43a68b2300b2)) (q (w 0x5c4004833f0686 0xb433286e31616 0x70c35382e30d4a 0x1d3459180590d06) (w 0x241a18339067e 0x1994073800c802b 0xb8c31a891b099a 0x114c48586890616)))))) (q (q (q (q (q (w 0x1a0c2078801089e 0x1d3459183a900b2 0x241a18339067e 0x125c66a400d802a) (w 0xe64006866705de 0x164341830b002a 0xce419f874d1646 0x3a2006c0090686)) (q (w 0x16434186350dc6 0xce419f874d1646 0x1a9c00ac0090686 0x131c48d402d8386) (w 0x34350802d1616 0x1d34591805905c6 0x241a18339067e 0x190414a88fe801b))) (q (q (w 0x1a843328c470d02 0xb8c48d84c7099a 0x1a0c0e186a70752 0xcfc3a68b2300b2) (w 0x3400483430672 0x3400a8666801b 0x15ba006c1c30d4e 0x211c32e8b9f046e)) (q (w 0x156c28586bb0412 0x1a244b6849709c6 0x159c3bd86670a72 0xcfc3a68b2305c6) (w 0x1a9c00483430672 0x291435240158386 0x14e43448737005b 0x5434181430d42)))) (q (q (q (w 0xcfc3a68b2305c6 0x70c00483430672 0x2ada00ac00d0cd2 0x3ea073c3eb0eba) (w 0xec464885a900aa 0x14c43e982f305d6 0xe6418584e3142e 0xf5c072817281d3)) (q (w 0xffc4c940fb8a62 0x2ac16983cf00aa 0x3ec5df80e9066a 0x18d43e982eb05e6) (w 0xebc1d885310336 0x1d34591830b09c6 0x199c07386a50732 0x19a400a86830ef6))) (q (q (w 0xcfc17181c3001a 0x25b400483430672 0x50c46d86a0802b 0x1d3459181c3002a) (w 0x241a18339067e 0xb8c1a18015005a 0x19a40048339067e 0x70c55b4015801a)) (q (w 0x3433483eb0eba 0x2b32016c00905c6 0x39e00a86650386 0x3a6263858b0d41) (w 0x159c0738b0b1236 0x2c8c01686a505c6 0x1a9c00a86650e9a 0xd0c19f83390386))))) (q (q (q (q (w 0x3a430540e78012 0x1a94073868300ae 0x19a400a8665005a 0xb8c0e186a7001a) (w 0xce419f874d1646 0x30f2006c0090686 0x343e140158a02 0xebc66b83da801b)) (q (w 0x39e29683de805b 0xa3c1518d030c11 0x3ee05785a681d3 0x165548c990009) (w 0x5c61d489d71075 0x5ce2ba887511fd 0x22bc640897f0f69 0x211c6aa41c38a7e))) (q (q (w 0x139466f41e5917e 0x138c01380fc83db 0x22bc29f87b501ca 0x107c45a4027892e) (w 0x18fc35189e4846f 0x2efc07e85d30baa 0x9c40e84d50fee 0x14fc45787b501ca)) (q (w 0x27cc5164027902a 0x534013428f81ba 0x34439d853b101a 0x59c133835f0156) (w 0x2c3a013c1691006 0xbcc3b6433981ca 0xce435a84a505d6 0x1fa40728497102a)))) (q (q (q (w 0x200c07e88950b96 0xbce1f387e901ca 0xce618583990ebd 0xc2c24b81ed0ed9) (w 0x30bc21441ed81ca 0x28dc193895705d6 0x18dc32786970d5a 0x285c5df844f03da)) (q (w 0x225419c80190732 0x1fdc40a80e505e6 0xc2c401849707d6 0x663ec83e70fd2) (w 0x51602e80550289 0x9c640801906ed 0x1e7c3ec814d02d2 0x70c3c340199036))) (q (q (w 0x70e2098484804f 0x9a0f6c97f1019 0x24200cc81b0032 0x254a013c099070a) (w 0xc2c21f42f3852a 0xe2c468433982fa 0x13ec080434388a6 0x130a1afc055030a)) (q (w 0x20bc29886bf03ee 0x95415f825d0c46 0x26e20fbc0e50306 0x21cc05789fd0a2e) (w 0x210407280fd0202 0x18642e98611107a 0x205449388bf0c72 0x14fc3da814d115a))))))) (q (q (q (q (q (q (w 0x1ba212ec81b0032 0x1cd40fb80af0176 0x394115830b06be 0x14f43f48143101a) (w 0x1ed412e8295103a 0x206c0a688150a7e 0x40200cc019046a 0x2a12ec055007a)) (q (w 0x15d21ebc447086a 0xb6a151c2a309d6 0x4ba1f3c2e10f8a 0xbe213fc12904fe) (w 0x14c406a42f98692 0x8243cc83bb050a 0xe3410b40d59112 0x10fe21a83ca842f))) (q (q (w 0x129611580b712a9 0x1ec01483670969 0x1ee41684828053 0x196a1b3c2fb17b5) (w 0x2eea25ac3a30742 0x14c43f844bf89fe 0x185437a85730942 0x2d6c4ae44a18ab6)) (q (w 0x131e283851a8987 0x1ad20a1c1430f29 0x5f42f545bb911a 0x1cdc0a145eb8582) (w 0x50e3ce85390f3e 0x50c305c53d0f1d 0xe6c4e586c48287 0x195616087888c6b)))) (q (q (q (w 0x196e31386bd126d 0x1c3c32ec2231721 0x11341a0848b096a 0x1b9c1f5843b084e) (w 0x166c29c879f0f1e 0x50e0a187910f3a 0x50a1a0c46b091d 0x4fc24a41438a7a)) (q (w 0x50e0a18d5c896b 0x21c2332c30f0655 0x1bd446e85730e86 0xcba2b9c4970dde) (w 0x8c42ca466780ba 0x3840bd84fa8cd3 0x1c0a27dc53513d2 0x196e2c687090cb6))) (q (q (w 0x134a341c1130269 0x18cc24244d388aa 0x17402a85a88c67 0x1a8641088b48d13) (w 0x140446e886319dd 0x1a9e18b832a8d4b 0x1b42131c13904c5 0x8245c546a98dfa)) (q (w 0x18562ad86148dcf 0xca2374c4351321 0x1fc04a46fd968a 0x1c3e17f83ce812b) (w 0x15523a1c13f0919 0x211c4cf45558ab6 0x1aa4291474d8412 0x138c2d846a98a02))))) (q (q (q (q (w 0x16c6104888905de 0x116c40883550c19 0x2d9c2c6856f0ae2 0x263c43186fb18b2) (w 0x3ea3bdc55b0c22 0x11543a240fb8176 0x9f40f082048e8b 0xf6c2988af083c3)) (q (w 0x81646e883d07c2 0x9f621583330849 0xb8e25889ff05c5 0x32199c5d513e1) (w 0x23fa0b7c2e302de 0x109603282e39402 0x10ae08984670261 0x323cac9610eed))) (q (q (w 0x1dda3ccc0c7019a 0x12b23cec77500b2 0x1643f244ad868a 0x10e46a747c58faa) (w 0x23242d4442d885a 0x14d46af47d392be 0x308c241481784ae 0x962417cc5f0902)) (q (w 0x2a4a438c2571b12 0x17a42d18755075a 0x168e02a805d0bca 0xa6416c81d50add) (w 0xb6443a8a9883ab 0x96a43ac2c10536 0x1a7e1d480e50d3e 0x26723c9c13d0f25)))) (q (q (q (w 0xfac3ae48d18b36 0x14de09c85368ebb 0x1821a1c3070685 0xe141c04061843e) (w 0xd7e070835e843f 0x24d20a2c0650289 0x2fc06a438195ca 0x136430d87ac81ab)) (q (w 0x2c006438589b6 0x1366089810f0017 0x136e2ae83f50ae1 0x186e3ee80590f99) (w 0x40c08080e11b2d 0xb4c6cb8b6491b7 0x236e46d805d00aa 0x9c6139827104ad))) (q (q (w 0x1da2139c97f0fd9 0x196a3b4c43d07d6 0x2cb45e9490b8582 0x3241e5491b8582) (w 0xfde1fb8876926b 0x66249bc6890c05 0xc6409b8387041a 0x43c098419981e6)) (q (w 0x51c541848e8263 0x20242cd83eb0886 0x8363ef80590f9e 0x8345e4812311a1) (w 0x1f3c40483eb06b2 0x166c36487df00b2 0x1f3c40483eb0886 0xd02106c7df00b2)))))) (q (q (q (q (q (w 0xfa42cd84430276 0x15b2106c809041a 0x20b44ab431986a2 0x7e410084c08683) (w 0xcb417c832a83f3 0x52623381488403 0x95c17cc5330029 0x1a24332432b81ca)) (q (w 0xeb41b8865f0f16 0x21fc62343718756 0x14fc3d943878752 0x15b63f380e507d3) (w 0x6ce16081b308e9 0x14043f3842707d2 0x14ec4058539103a 0x24ca1f4c53d0ada))) (q (q (w 0x187412d456d8446 0x14cc4f1461d9476 0x55454280a30cea 0x82444340a3817e) (w 0x55644d85f51112 0x44e089843107f9 0x33e21fec4b9112d 0x1d12332c6270c82)) (q (w 0x1b262e585d50d46 0xb4a416c3e91031 0x1cdc405487f82a6 0xeac1d68c92910f) (w 0x7121d6c3bf0772 0x192c46c86050df2 0x12e43c583171526 0x260c1c9838d007a)))) (q (q (q (w 0x28ec29180ff161a 0x17d432886d10a52 0x16c427182210b9a 0x3fe3f0806505de) (w 0xdb40e2ccb90f15 0x2b444c1853109f6 0x222410489bb1526 0x1ef42e685d10836)) (q (w 0xc5e03282ef0206 0x13ee58f85951475 0x19043f0833119a5 0x1d5403285fd1952) (w 0x225e29f87e48c97 0x192e325889b8f4a 0x192c14584fb1135 0x17f465487e10eaa))) (q (q (w 0x13ee05e80b100ca 0x1f9429f89e90f49 0x19408185d509f6 0xeac10b44fb8baa) (w 0x2e4053872c842f 0x13ec3f38d210156 0x28c3c780eb0fb6 0x29c3ed44fb8936)) (q (w 0x2e43c7872d01d6 0x29e24d80ab017e 0xeac1b683950d0d 0x26ec5498ad11306) (w 0x1ef42e685d11112 0x11ec03282ef0206 0x1f9c08a80a70fc2 0xdb41a5878a872b))))) (q (q (q (q (w 0x260c54983bf02ae 0x196433a815515a2 0x1e6401984fb0442 0xe5438b813f011a) (w 0x126c3f080a30f1e 0x2363f380a705de 0x23439683171135 0x1f9c05380eb0fb6)) (q (w 0x28c3c7849b0fc2 0x712051c0ff011b 0x25d2053c531169e 0xfc05385a90aca) (w 0x1adc568898306da 0x2f427d86590cea 0x23417787e10162 0xc3c5a78d48814f))) (q (q (w 0x365c55240ff892e 0x188c4ec879482ab 0x1f9429f87a504b2 0x29c032819b0a66) (w 0x2cc407f81550082 0x1f8404686b70cea 0x19644c18ad106da 0x19cc17780a309f6)) (q (w 0xbbc04684fb0d6e 0xcd446f81c2811b 0x28e66c8453089e 0x2d9a053c2231461) (w 0x261c43184ef18b6 0x1b3c16182bd108e 0x156c65a88e90da2 0x2a4468a40ff8752)))) (q (q (q (w 0x12f20aac28b057a 0x1fc20abc50502f2 0x35720e1c4ed0832 0x13720e2c78912fe) (w 0x8c45e6425988aa 0x245c05143178516 0x18fc0c0836d911a 0x39410c82df114a)) (q (w 0x3941b6863e8303 0x28c310869a86db 0x39418b8ce30c12 0x1e5c0a187890302) (w 0x18ec059836c872b 0x50c3cb83950c6e 0x4aa059c78901ca 0x1a7c062412b81ca))) (q (q (w 0x40407e80370072 0x6000800301ca 0x172c420883d102d 0xa6c0df85c70002) (w 0x338c16f82db0432 0x607283170256 0x17bc0c484b70e25 0x14d410c83df0c06)) (q (w 0x96c12b8ce305be 0x174c420883d0c7e 0x50c18b87970b96 0x17bc18581888007) (w 0x1201bc2190c06 0xb7c31b8841004a 0x3f418b876f006e 0x1e5c000800310e6)))))))) (q (q (q (q (q (q (q (w 0xa6c3c480e5038a 0x2ad2002c1430532 0x2aa201bc841107a 0x16a40c48bfb127a) (w 0xb7c10c86030bde 0xc5c00280370c6e 0x1e5c000800310e6 0xa643c480e5038a)) (q (w 0xfac5fb40058286 0x86430387550f1a 0x1c9414c8005114a 0xc07e80ab062e) (w 0x2cc3c887970002 0x1e240728143038a 0xdcc26d83348007 0x309401b884709d2))) (q (q (w 0x18dc31c891712ba 0xc5e682db0a5e 0x3940a187970002 0x1e7a000c53f0f12) (w 0x429c853f0caa 0xe1ce875e8003 0x21d2000c0010c15 0x1d543034005883a)) (q (w 0xe0434881ce8073 0x2c402a86890a2e 0x175442380fd0202 0x255c35186990c82) (w 0x255c209860c8167 0x31631d869b0d22 0xa6410d8b5d09dd 0x18fc44687448287)))) (q (q (q (w 0x105c15a41898c6e 0x14b448e41bf8536 0x236c19a41c58d32 0x213c50f8602856b) (w 0x19043b588370166 0x1a644238ae70d46 0xc1c48940b392ae 0xebc4a043818716)) (q (w 0x51434b4395889e 0xeae3218b06828b 0x1742d1853102b9 0xf9a25bc1031526) (w 0xba1f3cae7174a 0x16b2017c3e110e6 0x38436544bd857e 0x13be21e874289db))) (q (q (w 0x1e6a27dcd970d29 0x9c430140018002 0x3e6555868901f2 0x9ea046c08d0f91) (w 0x9ee2b18231058a 0x2872162c3a117e5 0x19944934435886a 0x25244ab4565931e)) (q (w 0x171e12680008b47 0x19a22f7c9c51495 0x103c1dc42338466 0x33c064800c8c17) (w 0x192e4278b448193 0x1712089c4670225 0x7ec287818306ba 0x2b2449f41fb858e))))) (q (q (q (q (w 0x17162f4815c86bb 0x10a232ac0bf0f9d 0x24bc1df466598be 0x84c6ac87608cd3) (w 0x8fc0578c8a8ce7 0x1a562978a068d0f 0x9fa34fc0590fb5 0x2d0c0dc427f8276)) (q (w 0x1c4e53787d28d97 0x212a392c3a30929 0x9a23a1c55d089e 0x50c45a4269846a) (w 0x3fc0aa85070a12 0x106427182210ab6 0x3fe02c882d080e 0x18223a2c2e71241))) (q (q (w 0x14b447c47618532 0x8fa3b7c2950a6a 0x1dbc56246958d2a 0x1dbe2718295017e) (w 0x2ac4878a3307a1 0x10bc2df839d0c76 0x1cac02c872c87a3 0xf661ec82e28f13)) (q (w 0x23c5c2d30145 0x211c62640eb81d6 0x25323c6c4e30412 0x2184416478f8456) (w 0x110c25a479180b2 0x936065824c896b 0x26e46ac8331039d 0xa6c21241cf8a2e)))) (q (q (q (w 0x182415f8180884b 0x18fc57647958146 0xa642e685d3108e 0x223415d87948f2f) (w 0xdb631f812b06da 0xb6a18bc2bb062d 0x4041b6818101f2 0x1e5435186270baa)) (q (w 0x17fa07cc0e5062e 0x1b3a084c1090abe 0x2f7c290852b1b62 0xdb634f87ca8303) (w 0x8ce12b823304b5 0x157e27182ef0e99 0x125234fccc118cd 0x23cdc43b0b02))) (q (q (w 0x2454101479f8f82 0x80e11586270aca 0x14722b2c92b140d 0xb4409a451d95ba) (w 0xa9c09341358106 0x31c0878135014a 0x49e01b8636818f 0x211c12b8da10b0d)) (q (w 0x18dc31c884110c6 0x4d6160855b05b2 0x1e12168c29b14b5 0x88451845879ab6) (w 0x4d611081348f83 0x1852005c00f0015 0x10c4005400f9092 0x1f723f8c4411a1a)))))) (q (q (q (q (q (w 0x4c005408d811a 0x4e09f87248017 0x4c53d88230015 0x6944994725827e) (w 0x128627184a0834b 0xe9a059c40f0165 0x1c26c812900de 0x4a62838c0c800f)) (q (w 0x21da40bc885190d 0x2bcc636437986f2 0x2c141098aab13d2 0xb0432086270baa) (w 0x35a414289bc9047 0xbbc104855f0b62 0x17345538a728abf 0xbbc25045b18c72))) (q (q (w 0x338a424c40f0943 0x18fc2e78795018a 0x212e2ea86a30ba6 0x218622784051741) (w 0x1a246a18b450901 0x3741c886b30d32 0x1ef446786711112 0x1eee17789730f76)) (q (w 0x34e23dec0b30f99 0x1f3612b823309d6 0x12921aec41106b9 0x26cc4cb44a58526) (w 0x303243ac05d1412 0x197c301838b0a22 0x20cc6a14511968a 0x10344278511149e)))) (q (q (q (w 0x21ec42287bb10ea 0xb044aa8291050e 0x2a206c22b017e 0x1f22219c433088a) (w 0x1592222c7db1332 0x185c4c786b30df6 0x3682288c295047a 0x159616385091162)) (q (w 0x2b82133c2670001 0x1ace670861790ca 0x25523ddc43d1269 0x1272419c22b0582) (w 0x564370449d862a 0x250a422c21d09ce 0xaec25e467f8cfe 0x4e2208012897b))) (q (q (w 0x219638486c319e1 0xf22024c0490295 0x13a4517414b868a 0x56c5e5434589c6) (w 0x2ac428415b85ee 0x1dce3b980008793 0xe223cc4790f01 0x128a01cc183030a)) (q (w 0x2251c4e7155a 0x1ba445047819582 0x1bc1e7870f05fa 0x3f217ec13907ae) (w 0x30c207cc0e501f2 0x140c11880390a36 0x60c671847504ae 0xf7c34086270d1e))))) (q (q (q (q (w 0xf5e072830b0752 0x1dd41eb853907a9 0x1e0c29d83eb0efa 0xf7e128877f0c6e) (w 0x1e0a374c53b0f05 0x311c1d4877507d6 0x1daa387c83d01ca 0x243c5b7876d151a)) (q (w 0x1de442580c510e6 0x14c41d78af70e1e 0x311c44a83e10a6a 0x1ba43be8bfb0616) (w 0x21043bb80e50efe 0xafc15d88dd107a 0x1834209876a8e1f 0x18fc35186910f2a))) (q (q (w 0x1a4615d85d30baa 0x1b3c294821d0f29 0x1dfc38783990d2e 0x2e8c5df82d707a6) (w 0xafc15d877901ca 0x31437f87748e1f 0x1dfc059830b0732 0x1c3c0728bbf1746)) (q (w 0x2efc34880fd0156 0x1de4072877f1746 0x8161858204818b 0x20e5c1cb0001) (w 0x161c14a869181a2 0x151450946ff8ace 0x21445aa870f8ee2 0x18ec31f85cf111a)))) (q (q (q (w 0x114c5aa476d8eee 0x17543cb88b50d46 0x39415d83c910c2 0xb840fa853f0ee2) (w 0x1c8c20b876d05b6 0x1dfc05586ff01a2 0x149a1e4c0010eee 0x29bc017476d81ca)) (q (w 0x1a8c34b85d5107a 0x1db45d1877f128a 0x1ddc29d877d068e 0xbc29c8a12805f) (w 0xe52017c53d0f0a 0x5c2d443958806 0x23cc07180df1922 0x178407e810316aa))) (q (q (w 0x16d450785cd0d32 0x1a823cbc417016e 0xb8429a822d03ea 0x8fc0e88403182a) (w 0x22fc2da883d0c7e 0xa542e685cb0ba6 0x21443878b528d43 0x222434c86750baa)) (q (w 0x47a387c7770f22 0x1a642f08485069e 0x105c3cb85b5141e 0x12141a783c88f23) (w 0x1dfc20b8791023e 0x1c3c3ba86ff0eee 0x1a8c2e685dd0156 0x104c2da434f8baa))))))) (q (q (q (w 0x1c8a1e4c5cd0d42 0xf2400080d1069e 0x1ddc29d877d0efe 0x2ac38787750dfe) (w 0x3443b680fc81a3 0x1e1429e80ab0eee 0xd3e350810281a3 0x7d40e88879047d)) (q (w 0x248a350c2db05c2 0x1df237fc55d0806 0x149a387c53b0e6e 0x1ddc3c38a1309ba) (w 0x87c5c080488a4f 0x24404b806f00e6 0xb8415c821108f2 0x2fec340864105b6))) (q (q (w 0x1df439f80510d12 0xc2c3af80850a76 0x1d7a024c53b0efa 0x14ec3be830b138e) (w 0x12223cc53d0eee 0x285c23e84790272 0x197c293885b1a9e 0x1df43bf876d0686)) (w 0x14f43bb802f0a76 0x105c39184130806 0xbe3c2840f0eea 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,38484383506440),(2,4686035991408582983709),(3,544756791260619565993779429509),(4,163),(5,14631420108),(6,9798992004),(7,1589840495839584348),(9,9445746394416463192209),(10,1612358492500017239),(12,139649050722388),(16,1477219162093846533),(18,761166616981053492),(19,7637744768020833730696),(20,70126146921143557438939268),(22,114860570999345522087223366),(23,76171513870928415317000232),(24,59243416400319521383055493),(27,15237402456538739040278),(28,262474421304563426528397156373),(33,1148554259522642124),(37,68009752131199995640807559),(38,999917878961823879),(39,7305658333200229924999),(43,1139536064345866327),(44,16979255381),(47,139103723774005),(48,34087612104721),(54,262473817026211139640973705260),(60,153937332576278),(61,436900846270488598),(62,999887088273317903),(68,115465624213971494951698470),(70,1026938377012428841),(74,7674638256168252833927),(78,572025879065452597),(80,1531274456545288211),(81,15054128499942419603543),(82,9408654724793481052317),(83,175930249289745),(84,118209647976595),(89,563008234047840311),(96,1333091880732508167),(97,38388006738039069622050836),(98,554647917096424114602136494120),(99,631416522096983577911708770449),(100,117108525670534),(104,9298280501825806016552),(106,1032519373351505834279147438133),(107,1139547610023428253),(115,1540298698364862486),(116,67964530076134675861357247571545268253),(117,1026874047126208553),(118,136351724003460),(119,136353871487108),(124,693284204842822551728416022572),(125,216057591799814),(127,38387305937422798216142889),(131,1031441425005715589),(132,68627115231416724649671504049622712338),(133,33551454810262423126196228),(137,15101288605),(144,1139534415213011077),(146,572025879065829463),(147,11843201546976181542934),(148,4685909895568496910398),(149,176477455179783),(152,68010268414839232853581966),(154,314474552231114794013781467158),(160,56494705102122083274512523221138636820),(161,563017030408970281),(162,13023865240682471276553),(163,9445746396616225054880),(164,9445746396066469290144),(165,8449599697538260836558),(170,572025879401029680),(171,1612345298024521769),(173,30528992889942942473682949),(174,881501563282706316697627066372),(175,10773348923201055662084),(176,10773348927599102173188),(183,70126147105800488412659846),(184,3210116313280722427957),(185,563009333223718953),(191,129358973813875800636055581),(192,38387453542904982860759095),(195,10846928735012546469894),(196,1445725305884565583),(197,495455339148984400),(198,9335174022963675234517),(204,5152301558848911588035202412298375),(206,4686036001307275018281),(207,886464203846024866999950450725),(208,76472675441733133644497041),(209,124523270377773701638832134),(210,572017633063788592),(213,14056914439506230026281),(215,136904230830134),(217,38387453520383686658678806),(220,1819630179841818677),(223,563003285104361501),(225,4612235513112969232461),(226,1589839394113216572),(227,138554371514557),(228,4686036001307274739760),(229,1013428127953821748),(230,102266259734690),(231,792313663706243726687334350852),(232,1441321209106374676),(234,14020966716627682312237),(235,8302025743848468381841),(236,124828380101258145113555031),(239,126034501461787381667758092),(240,105016045478050),(242,15385147558008749203492),(243,124830151204862002941583415),(244,9445872501801958703285),(245,1044961021859758229),(246,9371981886633818906665),(251,3800421130838347235375),(252,1612345296145604655),(253,1052357243690982082456530075695),(254,9445872497403442348194),(255,1387155418165714980),(256,99143871148965503038455812),(257,71946615422696261450314445896686911492),(258,124832438024648248009343016),(259,537330359618613449152261136518),(260,3416421),(261,8191183131675536392342),(262,1139537164662710374),(265,175930383654953),(267,307041169819187839500506767388),(271,4239536171769933726358021562695837),(276,60479649595440),(281,767554863178799545422083964932),(283,2535563671855633374897740915769373),(284,126035018141776923609833493),(285,1022576859608056048777142009860),(288,136903425769556),(294,959370086870974611),(297,124825649622825273462874167),(298,1396172513025081391),(300,572025878663061559),(302,18790801415),(304,101717107875892),(305,67103315912816914985099409),(307,136901614182452),(308,101717040758837),(309,224857241894961),(312,1396149423549374486),(313,8486511133005321789481),(314,136904633532470),(317,15385156547615750807578),(318,12839492374438441811996),(319,623989789994563116373902524556),(320,76774980719650129333895310),(321,14020088513048997437500),(327,792366253860973866874313039878),(334,1013428127954239645),(337,1711436584051908637),(339,851279847053607069),(340,1139514621721690274),(341,1139514621251829917),(346,84628718488138369597014071),(354,557135586046667262227242877063),(357,105015642783906),(358,140200551743650),(360,572025877991956509),(361,224851335888900),(362,16644890678),(363,4612176960270029504558),(366,136354543165644),(369,32988100476936),(370,8781695141206916644998),(372,1711554783766814797),(377,562984041838952484),(380,1612358492499927091),(382,7859240803245103390853),(384,125358017388676),(385,9335079439122209964189),(393,911161953988499884568253923376),(395,68723436609558),(396,1711436586065436741),(398,27649646686),(400,4021845121114304888878),(401,4095641104608263618604),(402,7464233776523039370340580437917740),(404,119696643221691613122904093),(405,108210298408848794422067255),(408,1819512527802261548),(409,29059358742),(410,1837526928123871308),(412,3800421122591674408982),(414,68726255525973),(415,932334193106534532),(416,53332488298518),(417,53332153065494),(418,99143871261569238558179398),(422,37480722248671019294900268),(423,2535563674878206218893638506807304),(425,1657385141381210181),(427,125358352932996),(428,118761551700173),(430,7140250064340820585500926894383124),(431,56628540227591),(433,69824827482120),(434,9408956501705730130095),(435,8449622214436684669076),(438,1139533865390080096),(440,59489605704199404844644805676062244868),(442,38387896273771052065546287),(443,139654687866934),(444,33551602636447383093428300),(445,227057674674255),(446,128452427041132916653998094),(447,15906668685),(448,436900846740561928),(449,571987392802955284),(450,1878101112252096594),(451,3800421139085556629524),(458,563003285842878534),(463,93090977724882706120196102),(469,1967601721198618702093301244403718),(470,102762605791365006471888902),(478,572013783363493896),(480,495449291633590320),(482,233653603672112),(484,5699666615676275420161756327485460),(488,8117540287053729964049),(490,1144014372185038888),(491,792319407985679995319653744695),(492,3505273226209085693960),(494,216195324518252552),(495,1020130602455150270860614885416),(497,999917878961578119),(499,940931148571600694065830002742),(500,16913473660),(502,124833692506833000094949431),(507,6896281737547621384241751492493332),(509,9482766001495927595165),(510,7748727257969004527485739950465046),(512,881443836964103230413219414052),(518,4685927911616609181749),(529,262472305979671137239970709532),(530,68722228437014),(531,69825901346903),(532,307041169708493863709275947036),(533,8302021207809422663822),(534,8302030245798761267240),(535,21475328017),(537,139103053717710),(538,8080633274370245238932),(539,1139547059999326365),(543,986407079945412756),(546,8265105231898758266933),(549,1153060608197370013),(560,38085074455495893823635532),(562,136904633729126),(566,1121522215525195945),(569,139102919516317),(570,33249260460539738191224854),(572,9187235232614961184790),(588,1139527816062607517),(590,21103644623545471408499245237739520039),(591,25569353825),(592,572025878931538005),(593,13578406980197492211757),(594,34088551882781),(595,8560320691076481851556),(598,8707908163813171175630),(602,77380587521266241588404369),(603,7221379702755242727682439632977940),(606,1751958533391704108),(607,1153061707440439407),(609,4612172441276031361046),(611,2576175538225186111841110199746604),(613,1463728157239992364),(615,32988570222600),(617,4686035998007800348727),(618,1139547610023633080),(619,1328715823648489478),(620,927853683961716870),(621,1711436584253612092),(622,572025878461734967),(623,138554371571884),(630,153935319040007),(631,68010268680586249578455185),(633,3394592769464886288404),(637,192969995100166),(638,945824577910272770929064509484),(645,1612358492500041815),(646,14093884496543895789647),(648,4612172462716038299684),(649,69825901322327),(650,14906410433264178561068),(651,222652312633348),(653,309517049787042102961060036652),(654,314470321249072618537153339414),(658,1914090322020401200),(659,76775976987940347573968936),(667,67102135271651103778979985),(678,436900847075950640),(679,1616862093603823717),(680,4058770141607283441705),(682,4686035998008270037021),(684,136904231075936),(687,15385413319319393968213),(690,4686022493255762370607),(694,175930383720465),(697,14056914439506230026321),(704,9445872501804441968849),(707,1134999475543580712),(709,463924093772013609),(711,11363433067675876753413),(712,1720444883154100286),(713,77379554490089513927573649),(714,262460819782225059435908317188),(721,53332488470588),(722,136351858475049),(723,216055242866692),(724,218254266122244),(725,837764099563708551),(726,1751958533056086060),(727,1139529467276009619),(728,15348168481126505226262),(729,3121495),(730,15385147558008749203476),(731,68725651447861),(732,17114791990),(733,2924897),(734,176478864670768),(735,4026695697),(736,3481873),(737,3547409),(738,1000363149867216657154738290692),(739,103365100077108),(740,6493974569610130817159),(743,3449113),(745,3514649),(746,3547417),(748,3318043),(749,3350811),(750,3416349),(751,16644177929),(752,3514653),(753,3547421),(755,3252517),(757,572013783833567273),(759,14094924830806597419078),(763,3449129),(764,26391030841364),(765,16710983782),(766,3547433),(767,124826092160020613624643610),(768,1751958535203831884),(769,1783483730447679532),(770,1769972933713313868),(771,1819512527466643500),(772,1842030525603495980),(773,12544348973407935283220),(774,1824016129241759820),(775,1860056472005361702),(777,562984041973194790),(778,1711437685778587740),(779,1724948484660699196),(781,1139536064413335652),(782,2287643989510520619030),(784,127243353503436763616870422),(787,3547447),(788,756690505009790997),(789,136349911326773),(791,307041168527758110209454997532),(793,436899746758705172),(794,53332488126481),(800,3547457),(801,436875554885640197),(802,3252549),(803,3318085),(805,314468810091802611546893508612),(809,3023177),(810,1035944469373296661),(811,3514697),(813,38387896273771049448300582),(814,69825901289489),(815,1783483732595425356),(816,3318109),(817,3318111),(818,58488547095799759462933123253997781020),(819,180325276221445),(820,1481734860644581396),(822,53332622671913),(823,314473948358500805854194155564),(825,14906410433264178602025),(827,14094753694022032130095),(829,3449175),(831,38387453520386983046062118),(833,8191340761509778399374),(835,762601289559132622183368818694),(836,26642366473),(837,77380403053827703516528797),(839,463918595073040422),(840,117108525670452),(841,562984041973194774),(842,114859316620748507757060116),(847,59152836575139768046038293449472950318),(848,6491133676272589314955955524771860),(850,1860056472005165118),(851,812187196989031196101783388166),(852,4685959440113609506864),(853,140754468700333),(855,436896997308801065),(856,1932092074602184724),(857,4686036001307275018300),(860,633900261816965561004399952017),(862,3449191),(863,3481959),(866,18790645777),(867,37480722248671019093557292),(868,1265581320789745743),(869,96718751519599949393788981),(870,1121496371297116214),(874,3481969),(875,6247244619348885847475057709973510),(878,43985162895368),(879,136354073264332),(880,4058770141607484588068),(881,68726255165481),(882,1139534415280119956),(883,1878069771003273284),(884,15503523880),(885,1819630178432172085),(886,69824827482160),(888,270245118055989268),(889,1396198906136027189),(894,119696643221691613122756637),(895,563003286044237884),(901,21475344401),(903,9187235223270253584424),(905,119998506430757941471944733),(912,140203168415798),(914,77379554481080116186423441),(916,16644890750),(920,51682885140499),(922,238718270457430036),(923,69825901371479),(926,1603340847884836949),(928,16710983734),(929,4612172460519632625751),(930,117107921231941),(931,1144039658134085701),(932,1117016417277452433),(933,423386198426435604),(934,15385147566807593812028),(935,572017632325853239),(937,1139534415213011092),(938,222656809050118),(939,1616862093402497118),(940,1013430876867567812),(941,16913375373),(942,1121520016569172125),(943,43985162911752),(944,15089999660526044921902),(945,1914099667869425712),(947,1837528577726980174),(948,1148554809278374045),(949,8389361709),(950,1121488672030785559),(951,68726255427637),(953,103366442131508),(957,765085332285319247030309584940),(960,990910679572783156),(964,1139528367697264668),(965,871547570499917311310936719364),(966,1878069770868719652),(967,1387177408398270484),(969,1013423728363749521),(970,871547570499917311313621475372),(972,99516339626118),(973,77380587534781988810170528),(974,1139528367697362984),(975,7221379674953011108132994792587316),(976,1531279404817883165),(983,1139536614101983396),(987,180326417072136),(988,68725986926652),(989,1013428677709635731),(990,68916593700529350057402423),(991,436895897662758920),(992,175930249388061),(993,136349240836228),(994,139104865665236),(995,262474420308376188456381071364),(998,63144617656277685730807278387901677572),(1001,14647975850252555231250),(1009,10367565622014466637846),(1016,123709890871453),(1022,38387896242240905932324934),(1024,3800466180031243804754),(1027,15975119085003753037832),(1032,1819524075560099884),(1033,572025879065829446),(1035,7139670653093488412284586760912900),(1039,1540287703718486098),(1040,12618036870511105556559),(1041,1072094462028075529259763204137),(1042,9335169523761287766069),(1043,2892057),(1044,3468379732013882720276),(1045,1720444885033271358),(1046,2064508),(1047,871547570499917315161912098860),(1048,15237582618667923464254),(1049,571990141716307988),(1050,8276169015705756936495347660415054),(1051,194069977014277),(1052,4026867732),(1053,1387155418501275701),(1054,3383639),(1055,9445872500151751557277),(1056,3383607),(1057,279253417023684628),(1058,495452590638014509),(1059,3416445),(1060,572025878931578965),(1062,4612235513113774637133),(1063,218256749289476),(1064,153937466810388),(1065,1720444884832018494),(1066,1265563178176782358),(1067,4697784337),(1068,1860056471401062422),(1069,140202431127709),(1070,1819630179841818684),(1071,4612077878327904739348),(1073,3383679),(1074,1945624864925204542),(1075,1139534415614607388),(1076,4686036004056188289104),(1077,1387177408264028189),(1078,169330361147421),(1079,1148557009912430812),(1080,767611684168060962188527058950),(1081,18790662149),(1083,32040076422541273759072332),(1085,572010485097603134),(1086,210562987049040),(1087,15089675365617135403014),(1088,1391681012522254396),(1089,4160929809),(1090,193520556744781),(1091,9298194910891219886167),(1092,3416405),(1093,136900472979496),(1094,3514721),(1095,53332488126472),(1096,1819512527667970077),(1097,2629941),(1098,56630687752199),(1099,14362796118),(1100,7305671852795540676743),(1102,1387141674538803220),(1103,3137857),(1105,4686036001307274739750),(1106,279253416688271382),(1107,571987392601653286),(1108,15975164124848787365896),(1109,1720444883154198590),(1110,139654687866966),(1111,16711139414),(1112,210563859578960),(1113,3023207),(1114,32039854985043497118449708),(1115,959370087072440467),(1116,12618144956902162350135),(1117,1153060607593193629),(1118,1139529467276009493),(1119,3416373),(1120,8117526762517664342163),(1121,16644497510),(1122,68010121088617062100770900),(1123,6308945927),(1124,153937466695687),(1125,2924885),(1126,314474552821487180410968842286),(1127,3579082728199984545812),(1128,1139547610023633084),(1129,1121466132713889846),(1130,77078171598924046289575952),(1131,1139532766214004893),(1132,3514709),(1134,3383655),(1136,1270064574820999191),(1137,1148557008301629628),(1138,4686036005155095838768),(1139,4685968442363652587568),(1140,4686036005155565453360),(1141,1153060607928737949),(1142,2150175606465544499997794957099037),(1143,572025879065509936),(1144,115465033918152339079282710),(1146,391847256468676661),(1147,1657454959228485679),(1149,11275468849),(1150,1445688469291941908),(1151,21475328041),(1152,3121463),(1153,1396185707164614694),(1154,572025878327296055),(1155,18135842865286575351300104),(1156,37783433282875301464260644),(1157,4686022494356817502246),(1158,4686036000205011607600),(1159,3449161),(1160,2892105),(1161,436900846270726152),(1163,15090882341863350779910),(1164,125905088127045),(1165,572024230267813943),(1167,1661854653530554376),(1170,4612235510914415722556),(1171,1387141674270367780),(1172,1463728159052120140),(1174,270246217768943636),(1176,3023129),(1177,175930383720496),(1179,3910970977696532807689),(1180,6247229771624791122842045827399686),(1181,3514711),(1185,1396185707164639270),(1187,4612172460519632535612),(1189,1878091761571389541),(1191,391846156621488157),(1192,3468379728163981410324),(1194,279256165802983444),(1195,23623114844),(1196,69219305189674169868599501),(1197,1657385142790660173),(1198,563017030878871612),(1199,153934379589637),(1201,436887649513685000),(1202,391846156621488148),(1203,222653050953734),(1204,208915598884909),(1205,1711436586065240109),(1207,572025879065452585),(1208,180325276237865),(1209,1531279404817883156),(1211,123315045764145496264917068),(1212,180877045629008),(1213,1878122546353291284),(1214,114860497212360430753120276),(1215,56630687752233),(1218,8377269068685465818510895134269462),(1219,15385147574503101579341),(1221,180326417088520),(1222,3210012724991399206932),(1223,3547445),(1225,436899746759098376),(1226,841883855432555732500256227348),(1228,68725986992181),(1229,9408979013657022922912),(1230,1153060607929000124),(1232,1153060607123431581),(1233,193520556679197),(1234,1477237308465381417),(1235,1720444884831576111),(1236,53332488536072),(1237,1787944996394024964),(1238,122060556427421),(1240,436895897662758932),(1242,4686036001307006304304),(1244,1819630178432155703),(1245,3481929),(1247,22078980104),(1248,153935184994309),(1249,1612345298226176079),(1252,53331011903508),(1254,436899746758688776),(1255,1139538264442970285),(1256,193520556818511),(1257,3800484193329906098198),(1258,1265558230038773780),(1260,3481897),(1261,175924880678941),(1262,1265559329550417942),(1263,391859901523484692),(1264,26297162157928486757777430),(1267,20605184110272661574508991284705804292),(1269,21542109192),(1270,32988570238996),(1271,34088081866772),(1273,1824111782659244038),(1274,18790916101),(1275,1139528367697477686),(1276,118761550749717),(1277,8117414164280441471121),(1279,1044961021926867077),(1281,32988570238984),(1282,32988570394646),(1283,1711436586065690677),(1285,15054128489496455135261),(1286,1720444883556851799),(1288,8449599696438547423365),(1290,117110270566547),(1291,463924094242054166),(1292,67707446749699107198189704),(1293,1711436586065633340),(1296,563017580701925422),(1297,4686022493256701829161),(1298,1720444885033271351),(1299,1819630178432114717),(1301,96717976684280812918988829),(1303,99143871148965503710101574),(1304,175930249445405),(1306,54500498010216865679595970974695653446),(1308,4612235505416387600413),(1309,162730942472230),(1310,15237506057473788264470),(1311,1261055728110968861),(1312,1531292598621872157),(1313,1139534415213011140),(1315,180324604715016),(1316,7674638264415596716168),(1317,1720444884832018526),(1318,224853684822022),(1320,66497856833787026402869393),(1321,126452293746742),(1322,139654620749947),(1323,13134568224772870938629),(1324,446499648925451108525249122385554298781704),(1325,4686035992510107975709),(1326,3910984488494408310790),(1328,4686036001304657494057),(1329,136903425572948),(1330,197369115754501),(1331,463918593931976726),(1332,14094708658021262041135),(1333,4058770141607283261478),(1334,1540287703718486023),(1335,188022797295635),(1337,792366253860973866874313031686),(1338,1612356293946564678),(1339,1860047126156468231),(1340,1860056472005304382),(1342,626464157218722869561577939092),(1343,1035945576267300947),(1344,1612349146651090982),(1347,8302034751047588880529),(1348,1612349146651205670),(1349,693278460674062243941008424966),(1350,180326148710470),(1351,1657394489109307440),(1353,1531279404348096532),(1354,269902968640626434002379194396),(1355,1612349146650828807),(1356,1711437685778513980),(1357,8377090783557078043459013038497862),(1358,1720444885033402430),(1359,1135007172124975158),(1360,1135033560404377661),(1364,1396163717401862163),(1365,170428463505427),(1367,1585336894333083677),(1368,1585336894333083733),(1369,4685909895568832315421),(1372,16643702838),(1374,16644759654),(1375,136353871290479),(1377,1139529467276206237),(1379,1612358492500041798),(1381,1720444884026351671),(1386,202326045212752),(1387,193522435891277),(1389,117111142457365),(1391,1585335794821406800),(1392,1711437685778587708),(1393,120960776314901),(1395,208915598639163),(1396,16644759678),(1397,1396146124343336982),(1400,886453927976544622506294968343),(1401,153937332477957),(1404,1396170314471628822),(1407,2515281262251981704483687591100420),(1410,175930384293947),(1411,25389360799404313821626372),(1414,1333121018260430853),(1417,990909029164687517),(1418,972895727079120967),(1421,1720444884026376251),(1427,238052791263291),(1428,572024229194088508),(1429,38085074311363111413989420),(1431,4686022485557973049373),(1433,34088887173140),(1434,85837127758382136922685460),(1435,572010484828921904),(1436,421967749342139651675265246215633931247620),(1441,14942434715138039472204),(1446,216195324652470280),(1447,1603350193599430733),(1448,3579091732648782274568),(1450,1585335794821480477),(1452,436900846270316552),(1459,1720444885033402462),(1460,66498484090639526938181777),(1461,7674638264415596716172),(1462,130307430326404),(1463,51509735027116656698627264127892078596),(1465,175930383761463),(1467,1400667318572466196),(1468,3800466180030908203016),(1469,196819494387791),(1470,1720444883556876350),(1471,495449291499372592),(1473,1540287703718486038),(1475,846783026873813153361980653572),(1477,1603350193733673028),(1478,17114792038),(1480,572013783363747857),(1485,22012280849),(1486,1031425481885589637),(1489,563003285842878486),(1491,1540278906820018231),(1492,1387141674270367764),(1496,572025877857493021),(1498,38386973823958131698753565),(1501,1153061708313141438),(1502,1139540462392541341),(1503,463924093772226582),(1507,391858252255772692),(1508,1139547610023633044),(1510,279256165937201174),(1512,1012743163614333439190019227652),(1513,1720444884832075831),(1516,56629010030633),(1518,999917878962151559),(1519,4058770140507771895876),(1521,9445746397716005191837),(1522,1396185707164614678),(1523,1396185707164639254),(1525,18790662161),(1527,1616862088905768998),(1533,188023401275411),(1535,1396185709312139317),(1536,24696963089),(1537,138554371571901),(1538,2695489),(1539,202317522141225),(1540,1711436585126035509),(1542,4685968444013859700798),(1544,1148557009039925468),(1546,175930249560117),(1550,423386199433068564),(1551,4686036004055785652309),(1552,886453927976544622506294968326),(1555,15385147558008279416877),(1557,75264081708555524902273188),(1558,563017030140936221),(1560,3800443658184346230804),(1561,1387177408666705956),(1565,563005485268828220),(1567,1612349146651205719),(1570,38085074460002242498510924),(1571,1540287703248683030),(1575,1139540463197847709),(1576,202315508604967),(1577,4686022490508124471376),(1578,1711436586065559597),(1581,314468810017979606455237853228),(1583,193520556818509),(1584,1711437685778513973),(1586,16710942774),(1589,1571814550109012044),(1591,32039854985043497118474286),(1593,136901412503606),(1594,16711139382),(1595,262460819745340580137078677510),(1596,14093884489945752133694),(1600,16711139430),(1608,14610298741271156154444),(1609,32039855016569794759639046),(1610,990909029164687493),(1614,1720444885033345086),(1616,129757740572709),(1619,1612349146651090995),(1621,1616848897383784530),(1623,1477237308465479748),(1624,1860038328989442086),(1625,1261054626384470024),(1631,1720444884832018479),(1633,210015244632123),(1634,1657394487230062640),(1635,1657394488773713968),(1636,1842030525804879918),(1638,180325276221481),(1640,202317387923497),(1641,175926021685289),(1645,224855966539780),(1646,1711436585125765173),(1648,1720444885033345118),(1649,175930249560109),(1651,1657385141380980781),(1652,202317522141229),(1657,15385147574503235821645),(1658,1612356293946564646),(1661,1531274456545263621),(1662,1657368647431487533),(1663,1261055727171174407),(1664,202316515500080),(1677,202317387923473),(1679,208915598762037),(1682,633900261816965561004399501397),(1686,208915598770235),(1688,1333091880732368901),(1689,1387137825308483604),(1697,195720251220053),(1698,1580821747216007212),(1699,1035947774888738918),(1701,1576329145255452749),(1703,981897982156013608),(1708,1819512527668027438),(1712,1603338098971279396),(1715,9445872497402972487837),(1718,6494042131851214160008),(1722,14315123785353289572356),(1724,1031427681043259561),(1731,1657381293090275375),(1744,1720444884831682607),(1746,1000371018179327176932072439861),(1748,1657394489108856879),(1754,136349911523349),(1756,16644497534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739526 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29423e89fb08f1 0xd0c45a81f1142e 0xa2c000876d0a4e 0xbc14282950532) (w 0x14ec3be873f0efe 0xffc068853d0eee 0x105c39184130806 0x31407c402f8f0a)) (q (w 0xc5c3ca86a30baa 0x1dfc3b5853f0ee2 0x1db429d877d08f6 0x14f43bb8785005e) (w 0x12609382da805f 0x4dc543807f09b1 0x742062c7930266 0x166c3ea40d1816e))) (q (q (w 0x49e1d188c481f3 0x109c3e7853b07dd 0x11ac3ec87c9089a 0x4f407c849108e2) (w 0x49a23cc11510ce 0x11e424384d9935a 0x12d223cc11510ce 0x11e4233812701f2)) (q (w 0x3e426c848c81f3 0x45409e886708f2 0x37400b851681f3 0x3f4081811f01c2) (w 0x19042ea85e31372 0x19d437d897c802f 0x86413c8b2a823f 0x1dac00b8a3105b6)))) (q (q (q (w 0xa6c2f1811d0c82 0x49e1568000802f 0x20b1c1630001 0x92c0004247848e) (w 0x92612480008497 0x362127c24f0001 0x33400040d9846a 0x32e0658000819b)) (q (w 0x2122c2450001 0x59c00040d381a6 0x5a60b4800082cf 0x9b20b6c16d0001) (w 0xac4000426d846a 0xabe1578000855b 0x2158c8bb0001 0xaa400042a7854e))) (q (q (w 0x119e56180008553 0x2054c0a90001 0x2c4c00041e983d2 0x1366475800088f3) (w 0x2293cb9d0001 0x3254000473f9342 0x29605280008edb 0x23c8cd790001)) (q (w 0x11b400044a7894e 0x126624c800088db 0x23c9c9cf0001 0xc0c00041fd83fa) (w 0xfee1fd80008607 0x23cac8b70001 0x8d41c2416f82de 0x1e5e3cc8000870b))))) (q (q (q (q (w 0x2083c1070001 0x8d413f424d849a 0x31e0638000846b 0x1f52000c55f0001) (w 0xde4415427f94c6 0x90a2afc55b0b1a 0x26fc3db414f829e 0x163e05d858e8f33)) (q (w 0xffc39e88cb0f41 0x15ee2bd857d09c2 0x1ede0c18219114d 0x1b6c17586410d95) (w 0xbae1cc852117be 0xc8421482870b45 0x115c22882eb09ca 0xb042528399181a))) (q (q (w 0x2aac5658b6e85d7 0x110c06a861f0e02 0x1034177815b0fb6 0x125c11587e1017e) (w 0x1294396867f0306 0xe7447340d58582 0x122c38b844d0446 0x1f6c1f58581096a)) (q (w 0x3543e482eb0892 0x19fc25281830e5a 0x1f8424d8497108a 0x2743f382c10a02) (w 0x2ac142883281ab 0x2743f38bc911a2 0x2dec0a0415b8fca 0x184430c88dd11b2)))) (q (q (q (w 0x15842be82851076 0xbae05f852b0a5a 0xefc1dd8217065d 0xe7c49c8b6f0036) (w 0x22244878aab03fe 0x5f40c28627131e 0x196c38487010e06 0x359c0f882eb10a6)) (q (w 0x12941c1872d0886 0x3540ad87c9017e 0x140411587510fc2 0x1f6c04e87e70582) (w 0x1f9c3ed87e50b36 0xbb43cc401b813a 0x2dbc45a80bb00ba 0x21044318aab1596))) (q (q (w 0x303422884570456 0x1d9a0adc5010732 0xb6c4ab85211992 0x56c31b86970d9e) (w 0x8a4606821d08ae 0xe6416085010f6e 0x1643ef415b8456 0x294405241ff84fe)) (q (w 0xf940a54217854e 0xbae14587608297 0x1f6047807d05bd 0x23e2ca80c10a2d) (w 0x18ec41e85cf0e25 0x276c40840c18c6e 0x183432f80c105b6 0xbb620a840508aa)))))) (q (q (q (q (q (w 0x23242d489670e61 0x257c15e88110c06 0x1b2416d89db0426 0xbb622a82ed0312) (w 0x1822056c0ad0e61 0xa14144857f11ee 0x88447f8a0b05be 0x20644ed848107fe)) (q (w 0x175436a86a316aa 0x203c06087d30ba2 0x211c34a40c1815a 0x2be434f432f917e) (w 0xe0e13884590b12 0x2f321cfc0591059 0x246a1ddc22b0526 0x10361608bcd0a5e))) (q (q (w 0x10540868b350909 0x115c44888b50bb2 0x210442c8aeb1556 0xa242e685cb0bba) (w 0x1f8459980fd052e 0x1c2445586a30156 0x27bc160872d0666 0x18ba086c2c10156)) (q (w 0x2bac13885350c16 0x172c444884104ae 0x3f44f781d30b9a 0x2ac34887c91666) (w 0x20ba138c1150fc2 0x88466343339686 0x12d643b84fc894b 0x218c4298b1b0cdd)))) (q (q (q (w 0x86410e838d0726 0x1cf43548bdf0d5a 0x13f6280849705de 0x33d22c4c6171939) (w 0x176632d852f17de 0x188c32d86bf19e9 0x182e16089430a02 0x35d230bc17d1215)) (q (w 0xbfc3b644bd897a 0x18be10a8d868c47 0x1ec2202c40511d9 0x11545ac40f581ea) (w 0x22e41fe823a8cdf 0x20f422a80e51962 0xa844a7423b90c6 0x15c428c8a7487fb))) (q (q (w 0x14e43c145198aea 0x5b60b685c68cff 0x1e0a223c44716d1 0xe6460646958a7a) (w 0x1dec37d896a8d3f 0xcaa364c55b131e 0x1c2438186270d7a 0x1ddc3b883d517a6)) (q (w 0x14042ad85830d2a 0xcae3c1853b0efa 0xcae195853f0f05 0xcb21eac43d0f01) (w 0x29c1858063180a 0x122c09e83890e1a 0x1ddc29d877d091e 0x1c8c1f585990d2a))))) (q (q (q (q (w 0x1e0c19587870ed2 0x243c1858b9a8d97 0x14ec3be80a70c76 0x1c3434a87770f06) (w 0x1da4391813d014f 0x29a389c7830f0e 0x10b438984930742 0x16643b487230d96)) (q (w 0x1e0c1f5832b0f0e 0x1c345c8888a814f 0x10ec247813d11f6 0x1df405383e90b36) (w 0xfac34a87770a76 0x1c3c3bb40a78f06 0x1a5433f87870f06 0x29e053832b8ef2))) (q (q (w 0x109c216c67f0f0d 0x11343c1853b0efa 0x29e34a8777014e 0x19fe21386950eed) (w 0x87411e81db0a45 0x10463b41db8522 0x148c0ee82d88083 0x19fc216423d843a)) (q (w 0x19fe05f86c4885b 0x10b621686e90ef9 0x33603780cd025d 0x33d2362c38d0a41) (w 0x34020f9c9a703e6 0xf9a1b7c36f19ce 0x23644ef86410df2 0x161c520841d023e)))) (q (q (q (w 0xe7c3bf87230c52 0x2f8a1f3c0a70eea 0x1dc45d3883d07be 0x166418583e70a7e) (w 0xe7c216844d0b06 0x1df43ba87770752 0x1e0c01787790a76 0xbe05386950f3a)) (q (w 0x1df407285010365 0x1e0c29f87710a76 0x1a543bb802f0f0e 0x24c4600402f885a) (w 0x161c00b811e87bf 0x1ddc3ce839f05a2 0x1dd4391877f0a7a 0x29c3ba8629014e))) (q (q (w 0x20ca00bc02f07fe 0x5c3c1411f8526 0x315419883d6802f 0x211c1db8c930aba) (w 0x1a0433c86411112 0x30c45d380b10eaa 0x1dc444a830b0752 0xdac3bf87770a7e)) (q (w 0x1df422084311a9e 0x110c3c287830a76 0x1dd401783ff002e 0x2b9c01c4017814e) (w 0x14f400b402f875a 0x265200bc32b0f06 0x13ca053c3bf0692 0xe7c20e83a90172))))))) (q (q (q (q (q (q (w 0xd2623785928657 0x351a1dbcb830fc9 0x1fea1dfc6df0a76 0x23c30343d79a86) (w 0x214452e82da811f 0x2fac38a80f90e56 0x39401b86370b96 0x90207cc0590fa2)) (q (w 0x22540c180f90582 0x3e602c830b0d1e 0x7fc06b857b0f11 0x7fc07c87c90a76) (w 0x186c29d826709aa 0x297206bc26709aa 0xb6c49989a700aa 0x18dc38488510202))) (q (q (w 0x189442086270ba6 0x1f121f3c2c101ca 0x1f1206bc0d7133a 0x29ca216c0d70b36) (w 0x189c2ea825b04ba 0xe0c2c283e684bb 0x116c22c8321106a 0x82412e868111e2)) (q (w 0x18242d886d30e06 0xa5c14482190c42 0xb0407282db1266 0x20d4439810a84bb) (w 0x173c36a825b1552 0x2104431837b14f2 0x18ec31e812b122e 0x42e16080e50c6e)))) (q (q (q (w 0x4f4181873904ba 0x39416088830e3a 0x1f9440787ff1036 0x35c2cd8597085a) (w 0x42c16d40d78336 0x203c3ff881b0582 0x97613384d48217 0x18ec48783ed1719)) (q (w 0xdee2c1847b0c6e 0x10bc38e813d1335 0x10ec12e810b06f6 0x3e413f410b8336) (w 0xa1402c810b0f8a 0x2dec25a410b81ae 0x21bc46e88630fd2 0xffc20485cb0a5a))) (q (q (w 0x1f843d084b71526 0x138405c82ef092e 0x1f7c39e84e509ce 0x27cc2e2437b8a76) (w 0x13b408180dd00ba 0xdec33a85d501fa 0xbbc29d87df092e 0x106c1b8437b8172)) (q (w 0x40c3d08a9300ba 0x175446e865711b2 0x125c35b86ad0d6a 0xdec1b8c0b905de) (w 0x14ec12e87df0f92 0x1f943f0819b08f6 0xab408587dd0e5a 0x3943a540d781ae))))) (q (q (q (q (w 0x2542085c44d0616 0x42c106873301ca 0x1604055848b089a 0x14ec2cd83eb0dca) (w 0x189c432410b8876 0x266a12ec2c117fe 0x10ec12e881b0276 0x394533830b0e72)) (q (w 0x42e085805f1012 0x122c06a84710fd1 0x166c1f587df0b02 0x42c3ee87e50a76) (w 0x22ba085c0d70876 0x14ec0ff859b01aa 0x14ec0ff80f90f8a 0x35c085861b0f8a))) (q (q (w 0x15c0c687e481ab 0x25fc0ff40578876 0x15c3e2808d0a76 0x109a02bc0d5002e) (w 0x23607285010366 0x4b206ac757158d 0x11245de811106fe 0x270428b867281af)) (q (w 0x1a403387c281f3 0x884048810b802e 0x33c17e40918422 0x23744318088819f) (w 0x27e42b840898a02 0x6ce3c88016831b 0x1574141425d850a 0x1f6402c87e88507)))) (q (q (q (w 0xdee29c87e885fb 0x24ca1bfc0890be5 0x1f7c11080890c6e 0x1bf21c1c2c10a76) (w 0x3f44d1805d109e 0xf9e2e9888d0206 0x192a086c2710219 0x9c659982f505ee)) (q (w 0x1742204c90f1999 0x17e408184b9078a 0xf1611080651392 0x1f7c0be8383115d) (w 0x14fc3d280170a76 0x1f740b48c2a885b 0x148467a832102ea 0x1b542c68b1b03e6))) (q (q (w 0x1a7410888dd10c6 0x255c5bf84510d2e 0x1f6c1b58399181a 0x1fa428084d50866) (w 0x99c29d87df0a72 0x1e920f9c3ff085a 0x13f43ee44318a7e 0x14ec3ef87e108da)) (q (w 0x10b429c87e90f92 0x11b60b482468883 0x25ec2bc41e983d2 0x14b416d84e10c72) (w 0x246c16084410172 0x7a414282ad0e5a 0x14e43f485010f92 0x1e94133853b0fbe)))))) (q (q (q (q (q (w 0x31ba0f4c42d0a7e 0x168c1148457082a 0xb0434f85610ac6 0xa1415481f11236) (w 0x14fc3d285010fc2 0x1cb429c87e90ea2 0x1f6c29d87df0932 0x10b413381e909aa)) (q (w 0x122e458858c8883 0x11040f481f30af9 0x1fa429f87a50582 0xb0421841e98a72) (w 0x99c086824883e7 0x1f6c21887e903e6 0x7a421685390b36 0x1b444ad88b4821b))) (q (q (w 0x10043708209043a 0x22ac58d85910642 0x1cb2220c4970a02 0xc1444c879707ce) (w 0x2a24563871702ea 0x1c1c32086bd0ada 0x14043f087090e06 0x99c23643058156)) (q (w 0x60410e806c88db 0x1b619083990452 0x2c6c2c8852f0f6e 0x1f84182858d1156) (w 0x14ec3ef81f30a02 0x36c23687dd0492 0x14e43f48431021a 0x166c3ed842d04ce)))) (q (q (q (w 0x227c220410d83d2 0x1f7421882c105b6 0x1f7c3f0814d02d2 0xa143ed87e90a76) (w 0x1334257418183e2 0x218c2c8806c83e7 0xb6c2b085630c6e 0x1b628082c11236)) (q (w 0x1f8403681f30fb9 0x7c40c0853b0fbe 0xa142bb87510552 0x7a42cd87db021a) (w 0x10c421685390fd2 0x1f7c3f0815a80db 0x1b429c87e90a76 0x6c218410d8862))) (q (q (w 0x1f7c29c87e9021a 0x346a00dc06d0a76 0x5a400b406d873a 0x5a60bb88a4821b) (w 0x22fc423818d1751 0x6364ac83be8303 0x206a0dbc1b7002d 0x105c49241e98d3e)) (q (w 0x8a629d87de83e7 0x2032182c4d50f11 0xefe40e88031716 0x316a216c34b0845) (w 0x19444d24441960a 0x12d626d86fe88db 0x75a25bc47717b9 0x4f41a441d7827a))))) (q (q (q (q (w 0xc1629e83048693 0xe7a272ca39073d 0x33cc1cf44f394b6 0xfee1fd873e8aef) (w 0xdd2168c2d1073d 0x240b743758a1e 0xe06229838082df 0x31a043c0870589)) (q (w 0xa5419740118022 0x30e14a80c2818f 0x19da162c4030e85 0x4e410b432f8ab6) (w 0x22e0458198842f 0x274c39e85690471 0x67c00b8025092e 0xf5c33e86bf1376))) (q (q (w 0x8246b083870936 0xe7c1d48c470cf2 0x89c00b402585de 0x58e0b180168333) (w 0x5a0cfc4cd002d 0x99400b42278992 0x89611280168473 0x5a0d6c1ad002d)) (q (w 0x19c00b406980d2 0x59e0b3801680cf 0x5a130c261002d 0x64400b418f831e) (w 0x64e0c980168323 0x5a0cbc197002d 0x5ac00b416582ca 0x6560ca801682d7)))) (q (q (q (w 0x5a132c267002d 0x6d400b41b18362 0x6d60cd84d0802f 0x9a2133c19b04d9) (w 0x2e41ae419b8336 0x9b614a83c884d3 0x90a1aec10d0961 0x31a1c3c1e515b6)) (q (w 0x12cc2708c0915b6 0xe1e4238387029a 0xe4420984f1128d 0xf2626b8af08723) (w 0x1c40cc80690131 0x1ce405b892c80e3 0x17ec40743d7852a 0x1c1c36085ee8993))) (q (q (w 0x1c742ef8a46899b 0xcdc0da84ac89a3 0x29620dac3eb0676 0xc2c33d85f717f6) (w 0x36e2278c9a500ca 0x13c22b4c809151e 0x1b4c2b444f1921e 0x6d4270822109e2)) (q (w 0x25fc3d8849b0766 0xbec3ac87e51012 0x2a2a0dac3eb0872 0x38c10e821904f2) (w 0x3f408c82e105b6 0x178431c873917f6 0x22fc03a883d0ba6 0x90c38e86110c32)))))))) (q (q (q (q (q (q (q (w 0x1ac185880f10ae 0x1344602842e8233 0x1ce403a82438e3a 0x43414a8119016e) (w 0xf2208cc30b029a 0x173c5fd80fd10a2 0x18dc31d883d11ba 0x46425943c98616)) (q (w 0x1d640da87e51012 0xfac40c843905f6 0x19042e1807c8233 0x88c3af865901b6) (w 0x1d2438e85df09a2 0x121e1c48489090e 0x40c2e685dd0235 0xb2c05a8133020a))) (q (q (w 0x1d403b813d0e72 0x336c34483bd0e3a 0x1ac3b280db01be 0x116419a865f089a) (w 0x109c1a3880f08b6 0x21740dc825c80d7 0x10840358a3d0c6e 0x1ec430686010d0a)) (q (w 0x1404213845b08b2 0x159c608881b011a 0x11ec1a383690232 0x121c0da880f0766) (w 0x1d643f288090616 0xcec1f5843905f6 0x1de220842680d7 0x9dc15b886b0365)))) (q (q (q (w 0xfb43d88b2b04de 0xb6c10e821900ee 0x19044c7890f1462 0x203c37d86ef0dea) (w 0x1de40c87390536 0x337415b81b30f61 0x41640c826f0576 0x191c2908653145d)) (q (w 0x22d43038323071a 0xb6c10e8219020a 0xa6c407849b1462 0x1b12082c8190e72) (w 0x2d410041198a06 0x197c32286890206 0x173c36a8bfb0232 0x18ec31e883d121e))) (q (q (w 0x203c24d81050c6e 0x15d420587390616 0x206439c829b00ee 0x1574503847880ef) (w 0x113406d8536820b 0x207c62384d10f62 0x1bd441e890f174e 0x1d941d781050dde)) (q (w 0xfac3ac87e50616 0x40c0108200820b 0x46432f86450d12 0x20f448786d517f6) (w 0x1bbc37a86f70baa 0x28ba010c30b0df6 0xb4c32f8649071a 0x46e02e80550d12))))) (q (q (q (q (w 0x30241428691025d 0xe34211812f8aea 0x134409f811b065a 0x45440783b308f6) (w 0x108c09f812e8237 0x11ec03681190e3a 0x1b608a880f0766 0x20f44878bfb0235)) (q (w 0x8403686cf0da6 0xecc23d8077020a 0x1f94185880f0936 0x861f588190eb2) (w 0x82036c22516d5 0x138427a875b09f2 0x6d4404834700d6 0x8621c82fb07d6))) (q (q (w 0x1ae0ca80ed04bd 0x25941eb80ab0469 0xb5440c829501ca 0xd7427a875b09f2) (w 0x1f9419b8227095a 0x8419d84390eb2 0xe1a03bc2fb07d6 0xa5447f8639117e)) (q (w 0x1ce2082c05f1032 0x2064348811b884a 0x53414287af049e 0x169407283dd1406) (w 0x88408285490f62 0x1d643f2807700ca 0xfac010843905f6 0x1de00f815e8043)))) (q (q (q (w 0x416113816b13fd 0x218c5be8b150d49 0x8841bf81a6825f 0x4442d5800c829b) (w 0x4ce0998137021e 0x207c17482830625 0x19d434086db0df6 0x4de1d4839f0fde)) (q (w 0x2a3a0afc5010d91 0x92a0d3c501064a 0xa3444e41b5821a 0x30cc43f83348403) (w 0x32fa11ac2d709d2 0x330c66d860901ce 0x24ec3678705106a 0x211436088dd0d7e))) (q (q (w 0x116c280830b0a16 0x19c2e440e7884e 0xb0c2878a9c849f 0xc544ee8cfe84bb) (w 0x54c483427781c6 0x330c3e3405b80b6 0xb6431b88630112 0x54e28082211022)) (q (w 0x22fc2e9863901f1 0x145c0a98d330c32 0x182a02dc22100b6 0x163c5c340f982fa) (w 0x54e40f8535075e 0x5260a4846f0015 0x7ba0a8c1510465 0x5960b280730332)))))) (q (q (q (q (q (w 0x6c20b1c163048d 0x1baa119c19500ce 0xabc0b142b78a2e 0x9ac19a416384c2) (w 0x74e0e98cfc84d7 0xada157c01f0979 0x59c2e342b79556 0x2a40798797001a)) (q (w 0x1bc034809285a7 0x1d4040800a8127 0x2a040c095012e 0x20404ac3a30742) (w 0xc4e5bd82d6812f 0x94a18ac1751501 0x592191c2b9097e 0xd6c1d2416589ee))) (q (q (w 0x1cc04c802703de 0xc964cc87a683df 0x4e403981990131 0x19c079804e865b) (w 0x83a027c31b032e 0x3042079c083044a 0x49c0b6420f89ea 0x5b63cb8248824f)) (q (w 0x333218dc59709b1 0xe644ab83c5076a 0xcee2a287a4866f 0x24221a3cd3119f5) (w 0x1a4006435b852a 0x1d4127406780ce 0x1a6067800b001a 0x33e2118c271169)))) (q (q (q (w 0x4a2147c28f14e5 0x263c0e8412988ae 0x19040dc41d18c82 0xdfe2a587b086d3) (w 0x151c407880902b6 0x18fa0adc53d15d2 0x133a1c3cb7307ce 0x8bc116868904d6)) (q (w 0x8be47e822d8cbe 0x2ce21d2c227095d 0x1e3c15d821d003e 0x30541708255124e) (w 0xa543208627131e 0x175c08442bb8456 0x60c420884f16de 0x255431b80dd003e))) (q (q (w 0x305434982f30c26 0x8d200fc2950456 0x340401f8c51015e 0x262c51d81030a52) (w 0x243c2fb85cf0daa 0x18e431d863d117e 0xe6417188ff0cda 0x42603282950442)) (q (w 0x1fb211ac8070d45 0xf7c33f420d841a 0x2104379812e85c7 0xacc0b242f38582) (w 0x3401581ee82cb 0x4b4127810f00ce 0xacc0e081390342 0xae00480730332))))) (q (q (q (q (w 0x1baa039c5450fed 0x1ec417982c10c6e 0x19842a388090a96 0x159c2a1827d1036) (w 0x1f541f28115101e 0x66629e815b0fe6 0x10bc31c818106fd 0x156c2ce87250e3a)) (q (w 0x1f541f283ff0b06 0x206414a815b0fe6 0x14f4574853d0332 0x2af407c837e8303) (w 0x1f20ccc53d01f3 0x170431f856d01ea 0x3203ec5d10ba6 0x24e04980ef0262))) (q (q (w 0x22e09f80850116 0x44406c80710399 0xaac0d0812d021e 0x22c005807500da) (w 0x2409f84730e92 0x22e037800c80e3 0x19c09f8027012e 0x26403a800a81b3)) (q (w 0x19c09f874901b2 0x1c7423580708133 0xecc404850105c6 0x6641ff81810b06) (w 0x36629e815b0fe6 0x24e09d846b0125 0x444033832d0399 0x2c03a812d021e)))) (q (q (q (w 0x24c04180850556 0x11cc09d804f0e92 0xe7403e40758012 0x1c742ef82230cfe) (w 0x1d6235813b00ea 0x1fcc1ff819901b2 0x1f629e818102b6 0x16fc38e81130e91)) (q (w 0xffc235813b0922 0x60405f815b0fe6 0x1f42ce8819052a 0x14f457485830a7a) (w 0x152c08f87b080fb 0x1f4042c739016e 0x1f629e8ae90a7a 0x122a049c2251ad9))) (q (q (w 0x10426640d98a02 0xa7c0a740418c1e 0x139c0fa804081df 0x303434b888d0ac6) (w 0x120c629818b0782 0x21f428640418a02 0x213c08040f58716 0x11a40a5410f8d12)) (q (w 0xbc4333411188c6 0x4b6184845c8227 0x1efa098c509098d 0x2ea20a5c2f100ba) (w 0xe6c4e6414f9102 0x73a0adc71d0bbe 0x40c27680dd00ba 0x19041cc863303a2))))))) (q (q (q (q (q (q (w 0x6064ab86a30baa 0xb045f380e1056d 0x190431380bb15d2 0x1fcc0c089570d46) (w 0x24da0c0c07d101e 0x40c0fa8279013e 0x34408e82e10c66 0x27e14980b705b6)) (q (w 0x11dc03482251acd 0x1124239802b04c6 0x2062034c0090272 0x145c04d806918c2) (w 0x203c2c181b90b3e 0x1a6442386a30c82 0x36e403e87f312ae 0x18cc081803500ba))) (q (q (w 0x178c04f873902b6 0x1a8c32085d5131e 0x203c3f9839912ae 0xfc4d4406980fa) (w 0x206a01fc0550202 0xfc28b81b90b72 0x1ec403480bb015e 0x255c35186410baa)) (q (w 0xfe03e880f0fe6 0xd405085351271 0x1e41dc89730206 0xfc3ea80bf119e) (w 0x1a642ea898f1112 0x1f41cc89570d46 0x223a01fc1810fe6 0x8d44ab406980ca)))) (q (q (q (w 0xfc110806900ca 0x44a01fc07d0fe6 0x732034c2f10cd2 0x2415540798012) (w 0x28600482a68137 0xaa208ec009040d 0x2419f415b8012 0x62e00482ca8303)) (q (w 0x20fa052c0090149 0x246b341998012 0x7360048a7c8383 0x7f20e7c0090a6d) (w 0x240d041ef8012 0x7d6004821e8343 0x7820fec0090599 0x2410b41e18012))) (q (q (w 0x260048132840f 0x2092042c08515d1 0x13bc16d838915aa 0x18dc367856d0e3a) (w 0xb04404850105e6 0x206c2a587b10a8e 0x1f541f285430222 0x1c72099c03f0886)) (q (w 0x2024038850105c6 0x214221846b00ea 0x1c62c183b3007e 0x21409985431036) (w 0x290c1ab829c80eb 0x1f52099c03f0242 0x1d4042813300e2 0x16dc3ea407195d2))))) (q (q (q (q (w 0x150c52a814e80eb 0xf2c2a580ab0f62 0x10f41f2829500fa 0x1c440c8075007e) (w 0x206a01fc07d010a 0xfe01f854301f2 0x1c64c785e3013d 0x7ca01fc53d007d)) (q (w 0x5e448f40758542 0xb6a03ec62f042a 0x19042da81e5055e 0x1dac24286a30d32) (w 0x12dc0c04085852a 0x2dec5108c08813f 0x187c35d86fb04aa 0x53c2da898f0a56))) (q (q (w 0x3e614a822b0f1e 0x1854280857310d1 0x1954061413389c6 0x1eca061c2c1013a) (w 0x202a0a7c7a3064a 0x2a6a0c0c7cf1332 0xc2c28088dd062a 0xd2c4bc8a8c83cb)) (q (w 0x24ec410421786aa 0xc4406a84cd0a5a 0x116c3fe421f88aa 0xd2c5ef42358622) (w 0x116c06a425586a2 0x108206ac55b0622 0x85c1fa845b18d6 0x203c39b830b084e)))) (q (q (q (w 0x98e28087e5073e 0x202212ac35504a9 0x1f9440c805f04c6 0x21aa131c81b007e) (w 0x8b614a80b7045a 0x8b439c8d250845 0x1fcc10b844d07ea 0x57c39b830b084e)) (q (w 0xffc40788090a02 0x85e01f87e5052a 0x108c11688930371 0x2ffc16a422d8c1a) (w 0x281c13cc6fb0c4e 0xfd422a822d06aa 0x1f9440d855b101e 0x137416a422d807e))) (q (q (w 0xfc3f2822d1036 0x98c2b3859d042e 0x4c16e42179036 0x1fcc39c871d0d72) (w 0x266427283ef0b7e 0xffc10b83b3017e 0xa542b3859d0ab6 0x98c01f87e51036)) (q (w 0x14d44b886868027 0xdf41f083db0076 0xfc3f28307071a 0x19ec48789691436) (w 0x1c043818705108e 0x141c22d86c916ce 0x98c14a855b0026 0xfc3f2881b101e)))))) (q (q (q (q (q (w 0x2dc11781b88027 0x5ac018403b8c1a 0x3c407680c905fe 0x73a018ca1500ce) (w 0x1ce4018c03102ca 0x9ac5c8871d0076 0x1ec422685011986 0x109c22d87c5011a)) (q (w 0x1f9440c805f1012 0x5ae407881b007e 0x18340b583690e11 0x17c404842708b6) (w 0x206c01f87e51032 0x18ec0dc416b901e 0xe7c407822109e2 0x1f9440c805f1012))) (q (q (w 0x29e436741cf807e 0x1b1c408826b1b52 0x5ac14882871ab2 0x116c407860d039e) (w 0x206402f8809084e 0x1ffc40d803f0fca 0x1b3c1a98cae82d7 0xe4c36088dd0cae)) (q (w 0x61c2e984d6839f 0x8fc07180df0c32 0x1f9439c80b714ce 0xb0c4aa4187807e) (w 0xc439c8187016e 0x1f1404687b1089a 0x202432e871d084e 0x61e01f87e500be)))) (q (q (q (w 0x88460384f10da5 0xc43158186842f 0x130425d8533042e 0x1ffc0b58393039e) (w 0x11341858501073e 0x109c3e2808d0f62 0x17c404865d0e3a 0xfc3f2881b1032)) (q (w 0x30fc53280e68063 0x1404407830b0062 0x1f9440c805f1012 0x2024289881b007e) (w 0x1f9440d881900be 0xb1c0b44031807e 0x2a62073c21501ca 0x1f9440d829504f2))) (q (q (w 0x76c63b4169807e 0x29dc540853304ce 0x140400a81e51986 0x263c40781691012) (w 0xcbc37b86d511ba 0x1ec432086ef10c6 0x2a6437d862717fe 0x206c01882950026)) (q (w 0xd9a009c03f0fca 0x1a2450140158042 0x1ee41a1826b0cbe 0x2e8c49680af01ca) (w 0x17c40c8295062e 0x1f943d880e5101e 0x22f407e4021807e 0x10a454686590baa))))) (q (q (q (q (w 0x3ca018c39f01ca 0x2ac51e81a109fe 0xc44ab86330d2e 0x5d4224802b03fa) (w 0x113c34787390bbe 0xce41858a670ebe 0x203c1f88399142e 0x2efc115847b0026)) (q (w 0x1f943d880e51012 0x8401f88190f8a 0x2bc5e880a28063 0x1a0435186c30176) (w 0xc414a82bb125a 0x1ec407280211012 0x8601f87e5101e 0xd0c19a8a4d1051))) (q (q (w 0x15140094031918e 0x81434b40218042 0x145c6488a0b0be2 0x1b7402e868919b6) (w 0x299c20a80e301be 0xc2c3578399016e 0x293413680fc8147 0xd0c3af833500aa)) (q (w 0xd3a079c30b072a 0x324419a8689149a 0x5a6185839508a6 0x1dac37d82030979) (w 0x15741fa84db06b6 0x5436f836b188a 0xfc3f2880f0ffe 0x5ae14a822b0fe6)))) (q (q (q (w 0x211c067883d0059 0x1d7c2e685cb071a 0x145c344830d0202 0x14440ac83310c06) (w 0xecc407816b09c6 0x2bc05d80ab062e 0xafc11582950de2 0xfc3f280e50d26)) (q (w 0x4ac4dc402d8f62 0x33e346866301f6 0x1bc40678d4b0059 0x1ec414a822b01ca) (w 0xb6407803f0fca 0x280c420806510e1 0x17c44dc821d0c6e 0x231c2d485170c06))) (q (q (w 0x2ec05782bf005a 0x203c18b86f10d26 0x1f943d880e50456 0x4542c18295007e) (w 0x4c1eb881910b6 0x17c40c80e50042 0xfc3f287b11012 0x83c42d836480bf)) (q (w 0x299c02b87390332 0x2eec01f87e501ca 0x165c21d86ab03fa 0x1a0432089b8819f) (w 0x2bc1db81598a2e 0x203c378802d0176 0x225414a80e50456 0xb63d8803f0fca))))))))) (q (q (q (q (q (q (q (q (w 0xebc26d85b3188d 0x31c3288a8c82d7 0x1a3427480fb01f2 0x3940b5845f188a) (w 0x31e1858895052a 0x216c40c81150059 0x2064072858307ae 0x1f943d8805f019e)) (q (w 0x843f98013007e 0x1c72016c0130a8a 0x17e10882230132 0x123204cc5bd05c1) (w 0x2fc1f785bf11aa 0x4c23883ff052a 0x16dc20e87390276 0x1f9401687d5073e))) (q (q (w 0x4e01087f3007e 0x22fc41e886d103d 0x20c2010c5cd0b96 0x1a8c34b81d11022) (w 0x40c4f986890652 0x38c05b84550042 0x8da010ca6701be 0x116c54c832f01a2)) (q (w 0x218c423829508b2 0x8042e9863f0b96 0xb62e688bf016e 0x156c54c8a950add) (w 0x11fc0e28800819f 0x24045f240d18732 0xa0c30640f995c2 0x19c43828da505d2)))) (q (q (q (w 0x3ee14a863d0dee 0x5ae16c889f1539 0x1f9c40587371039 0x1cdc39d41878a76) (w 0x1cdc38c41c58e66 0x74638b871b0e3e 0x76e3f485550e59 0x47c3d680210f55)) (q (w 0x3945334021816e 0x714010880d0f6a 0x47e04687a68043 0x843fb81fd8fda) (w 0x4c29d803f0036 0x19042ea80708043 0x34440640718d46 0x71415084170aaa))) (q (q (w 0x4c29d803f03b6 0x1cb41cc807481a3 0x1f9c0ed84550ab6 0x34444340758fd2) (w 0x1d4009853b08aa 0x28fc13a40d1807e 0xe6424186a30baa 0x6c22a853b0e6e)) (q (w 0x6c0e28013007e 0x76e009853b007e 0x944051807112ad 0x203440a83990042) (w 0x6c29d81c503b6 0x1f8a010c013007e 0x6bc038ca3f01ca 0x14ec3f6830b0a02))))) (q (q (q (q (w 0x4c01f801b0fee 0x512010c0210e5e 0x7cc4ab89a90a56 0x105c1fe830b0732) (w 0x3440c3880d0542 0xfc0108075038a 0x308203ac0130a76 0x73c10b853309ae)) (q (w 0x21ac06f80e30726 0xec01686c91026 0x14043f7807114ce 0x13cc22d84590616) (w 0x14ec3f684270542 0x1fdc3ed872f07d2 0x4c01f802100ea 0x8429c80128043))) (q (q (w 0xe6461d80848043 0x1c622d82d68077 0x1e941f4809d06f5 0x14ec01f801b0fbe) (w 0xb0423240758026 0x14ec3d580e50776 0xd640a440858026 0xfac21d848f092a)) (q (w 0x39438889f7027a 0x2dc1498a670b7e 0x214009859b007e 0x4c010807507d2) (w 0x28e4b287aa810b 0x14cc4f983c910b9 0x109c02d886b005a 0x37c05b829302be)))) (q (q (q (w 0x1eb46398a6701c6 0x4c05b829312ca 0x14ec03a80850146 0xb605b82930026) (w 0xb6016853f0025 0x60c36c81191169 0x101c2b5828d053e 0x5c44f086b10832)) (q (w 0xea411580e51862 0x14e439d405b8616 0x1ccc396808d00eb 0xc1411c87270a76) (w 0x14fc0cd408587d2 0xfa404283050147 0xb40108013007e 0x263419186108043))) (q (q (w 0x27403a40859752 0x14fc393853b0e66 0x8601680210026 0xb63768a0d019d) (w 0x116416b876301f5 0x298416182bd0dda 0x1d61108295084e 0x145a00dc01b0fcd)) (q (w 0x20f40dc8a6f13ea 0x1a8c34b86410baa 0xe6422a88c70906 0x14ec4028c81016f) (w 0x51629d87ed01a3 0x51439b853f023d 0x7041128016823f 0x7d450c4149833e)))))) (q (q (q (q (q (w 0x210c040807f0572 0x155c1e580ab0192 0x11240158139035a 0x57e11281c08103) (w 0x57c0d88081002d 0xa4425e40818892 0x210c39a89ed0936 0x26c03c80ab01ae)) (q (w 0x112410882250342 0x26e09c80e50456 0x26c0d88553002d 0x235c0e8802b0102) (w 0x64028805d00c6 0x1d7c0ba844d102a 0x3943478a170a72 0x47c224839f0a76))) (q (q (w 0xfc00d81450616 0x31cc1cc80130042 0xfc009801b023e 0x47c2ac80130a7e) (w 0xfa401f80130036 0x742d3402b8026 0x207c2f68caf0762 0x1a6c41e8205121e)) (q (w 0x244c24180350d2e 0x27b200ec3990616 0x34201ac2850156 0x4c01f801b0b16) (w 0x25fc0d7405d8056 0x6c29d80818fda 0xac02e8013007e 0x17629c82fc8057)))) (q (q (q (w 0x26e29d81ff0e6e 0x1f5a068c6650901 0x4c00d839f0136 0xe7c01587cb007e) (w 0xae01f80130036 0x26e4ce81230f35 0xe9c25580670291 0x51c24a844b0eba)) (q (w 0x66409181910af2 0x166c221809b11a2 0x2f2406483eb0b5e 0x26c05184d48137) (w 0x4c010802b07d2 0x1e8c046805c8137 0x14ec23d820d0a7e 0x26c01583e90042))) (q (q (w 0xfc009801b073e 0xd1418c89288057 0x14042ad8caf0a42 0x109c22d84590616) (w 0x176367864f0dde 0x285a04dc0630ebd 0x274218401d803a 0x4c29d87df0056)) (q (w 0x132c00f40a3807e 0x140c08c836f068a 0x1b6c20184610612 0x1f8415d803b0cb2) (w 0x7e14a87b90732 0x7c3d285450fd1 0xecc29d87df0146 0xfc01081150056))))) (q (q (q (q (w 0xaec19d401f8026 0x1fa400f84830d46 0x1f843ef83990146 0xfc01580130a76) (w 0x26e40958a4c803f 0xcd4390829512ca 0x201440687b90c1a 0xac14a80130a76)) (q (w 0x7c22a8453089e 0x37c07181688077 0x127c68f40a381e6 0xe643dc80a30193) (w 0x7c01d802b052a 0x2dc0728a528077 0x4c29d88050062 0xec37f87b9003e))) (q (q (w 0x72018c02b052a 0x1e2a00eca1701ca 0x1a8c05d80af14da 0xa5415d89650d02) (w 0xec00e80308147 0x18dc4dc401f803e 0x2ec05782530a2e 0x259447a88950a06)) (q (w 0x1fbc14a809d018e 0xc629d87ed0616 0x116c0f286ef019d 0x1e9c11c807308b2) (w 0x1fbc01f87db0062 0xa54009853b0fda 0x8408a802b0766 0x22cc08c4031803e)))) (q (q (q (w 0x2bc0ac403b9386 0x3944b283e10176 0x109c03940b78fde 0xc446380b70f4e) (w 0x1f6c29d87ed0616 0x7c0158295007e 0xe44301401f8026 0x2ec05785a902d2)) (q (w 0x25941af81f7062e 0xc614a822b01ca 0x42440386fb0969 0x19414a8221078a) (w 0x14ec3ef87e10056 0x19b2039c03f0026 0x19414a86af07b2 0x1ce00f80730056))) (q (q (w 0x31141c984e919a1 0x1c0c26d8d01005a 0x1b8c27886f50da6 0xecc08a82950442) (w 0xb629d87ed0fde 0x13a44c7883d02a5 0x334432c864f0a06 0x1b4c1858971042e)) (q (w 0x2de371822109e2 0x26ec0d48ca11349 0x1384340867d0bfa 0x15741d78a07103e) (w 0x32aa063c22100ca 0x108c2b885190a5a 0x2dc1c68393018e 0x1b8c27887eb0dea))))))) (q (q (q (q (q (q (w 0xc2c01682950442 0x1fb43f783b3022a 0x1cc01f87db0a76 0x4c010802b003e) (w 0x87403b8c32803f 0x26e435081f90592 0x263c46e82db05c2 0x28bc32c864f0c82)) (q (w 0x18c430682950616 0x32442f386450c0a 0x1154229844f0f72 0x1fa2016c399052a) (w 0xfc3ef809d0ed2 0x8400f80130a76 0x2b8c37840738056 0x10f414a80e50456))) (q (q (w 0x8400f807307d6 0x10c2039c02b0026 0x31da03bc013007e 0x130412e8cc319d2) (w 0x23744318a770daa 0xc2c067805d0dee 0x109c22d84590a02 0x113424683890e82)) (q (w 0x11ec08a84270276 0xa5403b8c6518ea 0x1cc01083b3087a 0xac009801f07d6) (w 0x2de039807680bb 0x75c03f842b0319 0x3407883d10e36 0x10f43d587f91422)))) (q (q (q (w 0x7c01083eb0f76 0xa5403980130a76 0x31e02e802b0dc6 0x11342468389042d) (w 0x31d4067c501084e 0xfac21e83b30276 0x1cc05b80c70dc6 0x17400f80210056)) (q (w 0x14fc3d1401f8026 0x1760c087ec8043 0x2664064802d0039 0x5c429f814e805b) (w 0xa54185802d0f96 0xb629d856700ba 0x1f2c01080310145 0xc2c016876f0fa2))) (q (q (w 0x159c009853b00ba 0xfc015801f088a 0x3bc0bc86d6805b 0x9dc2fe898f1476) (w 0x1d41d480bf026e 0x162c11087ef0f96 0xfc222805d005a 0x7c2b380130a76)) (q (w 0x16a016c02b052a 0x9445d38679070a 0xc605f830b0752 0x4c29d80c3115d) (w 0xfe03b801f0056 0x23d44dc83230c6d 0x21405d80af0a2e 0x30c44a87d90b32))))) (q (q (q (q (w 0x1f3c18587d1052a 0x7c00980210a76 0x7e01f802b005a 0x14fc05f885f0f55) (w 0x1afc65340218a76 0x1eb436480fb047e 0x2742ad8501046a 0x31ca016c3a9052a)) (q (w 0x14fc05f802d0062 0xac009801f0042 0x1c45474013807e 0x218c36a8ce1141a) (w 0x3d200fc6ef0dee 0x261401b402188ae 0x1a942b0812c8057 0x140443182c117a6))) (q (q (w 0x2d0c4e8860c805b 0x1cca018c9a3155e 0x292201fc80b041a 0x104c4bb405b844a) (w 0x1c625c8bd280bb 0x1ce21a84470015 0x171a03ac0db025d 0x1de009857f078e)) (q (w 0x119a042c89110b9 0xf0c25b409d8026 0x32c069800d0866 0x14f440c40a38026) (w 0x171c051857c815f 0x38457f40a38026 0x168c20680b5082a 0x11440518285070e)))) (q (q (q (w 0x151c404850103d2 0xb040948583101e 0x4c39f87390732 0x1ec408685830b3e) (w 0x14f4057847b0a96 0x28e29e8ae90026 0x12a400b82110349 0x2de009810d09c2)) (q (w 0xb6c20680750c6d 0x140405b8077050a 0x206c16085471012 0x1f0c08883e3009a) (w 0xf9452185430196 0x1fcc3a981210876 0x152c29e87b10146 0x13600980af021a))) (q (q (w 0x101203ac0130491 0xa2414b837302ee 0x20e44e485f9139a 0xe640328b510442) (w 0x151c5ec880880ef 0x1ec440d80a38582 0x14f4026854b0a86 0x1ec40f3831c809b)) (q (w 0x1cdc4048549044e 0x3b410540af88aa 0x6cc09e810702b6 0x1c7422687b104c2) (w 0x202432e8427011a 0x19c04340b78026 0x230408e8073039a 0x4f421d82ad013a)))))) (q (q (q (q (q (w 0x4342e340738026 0x93c17240878026 0x64c112806d09fe 0x21c142815b081a) (w 0x41408680730052 0x1e4c1ae85490f62 0x1b6009813d044e 0xa43e1807f0121)) (q (w 0x2ac34880cb13de 0x1e4c082810d00da 0x220c38e813d044e 0x4c2a487b10582) (w 0x2dc2a487b101ca 0x1343f280af0fe6 0x244465740299032 0xf341ff82e712ae))) (q (q (w 0x5fa036c3990796 0x214431985d3082a 0x2ac2dc807381ca 0x74229844f00da) (w 0xe6404e8739101e 0x1f9423d83f1171a 0xa440d8819009a 0x225401581a2803b)) (q (w 0x150407288090616 0x1ce402181f10f62 0xc6c107815b0a8a 0x1fcc21d88e30b2e) (w 0x203c014881b003a 0x4c40c804d0fca 0x20442b18b28803b 0x40c4f9860314ba)))) (q (q (q (w 0x19042ea89db0426 0x30405683290d46 0x1944078455118e 0x231c1d5807a8053) (w 0x19422a80290cde 0xa600983990442 0x113c05a803d13cd 0xf144b189a90ebe)) (q (w 0xe041cc830b16f2 0x27439c8b8d00ca 0x11ec1f880291036 0x1343f2880f0766) (w 0x23fa014c01d1032 0x1b4c29181a703ba 0x13c428084590c76 0x126c2a48809084e))) (q (q (w 0xf603283630442 0x5ec4f78a5d1405 0x39c24c861d0e72 0x1ec42d280e50582) (w 0x1f9440783b3007a 0x8840328819009a 0x202201ec013003a 0x23fc2a0863b09e2)) (q (w 0xf440d88e3050a 0x7401487f30442 0x1343f283b30936 0x1440db401d9032) (w 0xa6347875f02ea 0x234201ec3e90039 0x4c5e484d5048a 0x1754439823a8087))))) (q (q (q (q (w 0xe6424186a30d2e 0x115439b87ab01ca 0x6c29d853f03fa 0xf400e8043009a) (w 0xe640328b5080db 0x20422a873718ca 0x13400d853b00da 0x1b601e801d0086)) (q (w 0x9940cf83990051 0xc2c072897f021a 0x6c0368c750026 0x10c2ac801d009a) (w 0x320400e803d00da 0x185a00ec01d00da 0x71c25840298a02 0x742b38227074a))) (q (q (w 0x17201ec013021a 0x254277404385d6 0x81c033805a809b 0x11c4348843d0022) (w 0x25a202dc013027a 0x1b632f86030aba 0x16a03dc0cb0495 0x2c9c1354081812a)) (q (w 0x327427484510e12 0x202406c88ef18a6 0xe64094855b101e 0x1fcc00e82c10a8e) (w 0x2afc48d408795d2 0x1ce400e829b0ab6 0x21c57480130396 0x2b5c51a40878fca)))) (q (q (q (w 0x1134015864f0d2e 0x203c404830b142e 0x206c2d085410732 0x159c1d9849b04b2) (w 0x1fcc04380e5003a 0x1ee009807a8057 0x24600986910b8d 0xa14121874900b5)) (q (w 0x43439c885b0122 0xc2c046881b0056 0xae0098809010e 0xebc46e83130add) (w 0x2f1c2e5852d0a62 0xc2c072831710a2 0x45c0ef405b8536 0x58410e82a309d6))) (q (q (w 0x2d44b385e90c0e 0xa6c2d8884700b6 0xc2c34781830056 0x203c24d8809112a) (w 0x21c072801d062e 0x13fc292402b8026 0x13142e8839d0446 0x19c02281010e3a)) (q (w 0x5bc0cb801700a2 0xd8426f824d03c6 0xe9401e835d09c2 0x742b3802b044e) (w 0x4c04380e5021a 0x21c12c801c802f 0xf639488088057 0x5c043802b12fe)))))))) (q (q (q (q (q (w 0x1d2414284348057 0x1164345871d026a 0x13741b1859d00c2 0x3942b385830582) (w 0x19409d843d0d22 0x25fc40487290026 0x1a4401587f3002a 0x4c00b8087003a)) (q (w 0x5c04380e50236 0x7841194017803a 0x1f0c185824300d6 0x1ec08387e5050a) (w 0x434130854b0366 0x5c3d885491012 0x10c5bf402b8026 0x156c28089b50042))) (q (q (w 0xe6403e8db90732 0x194407801d0442 0x862a488090056 0x1ec2021c0171571) (w 0x22010c0170042 0x4c09d843d0c46 0x2431180ec8013 0x10f400a818b05ba)) (q (w 0x5c3d88691024e 0x1ce400980210fe6 0x884278863b0f82 0xac00e83b30936) (w 0x5c3d885491012 0x5629e80098086 0x12c425782fb1805 0x434132819f048e)))) (q (q (q (w 0x4c004801d0ace 0x190c1878b06802f 0xf144b181bf169a 0x741d980650732) (w 0x2429d87df0442 0x1da439640218026 0x28ec4ec863d0f82 0x8843f480210fb6)) (q (w 0x7400b817d0706 0x14ec00a87df0f4a 0x4c1ea40158012 0x1a4421f804c8043) (w 0x18422687330e36 0x25fc3f684dd084a 0x134c07280090a76 0xae00982c1003a))) (q (q (w 0x134c01583eb04e5 0x2429d801d0582 0x5a015c017002a 0x262021c01512fe) (w 0x5dc23e805d05d6 0xd0c5a68b510ad6 0x1941a08399140a 0x884264801501ca)) (q (w 0x11600e8043002e 0x1fb421287690e65 0x203400a80e5008a 0x14ec02180170056) (w 0x172015c01d0012 0x264c321875f19b6 0xc2c1e283990702 0x5400e822100ca))))) (q (q (q (q (w 0x14ec3d587ad002e 0x1ed2021c02b0012 0x10f43b4813b019e 0x13c431d87c10e4e) (w 0x88402187a707d6 0x126c00b802b0f56 0x2429d801d0766 0x14fc0044015802a)) (q (w 0x4c1584009802a 0x5e55882b4802b 0xffc20780151031 0x1f5423d85830b3e) (w 0x2bcc40b401d8012 0x173c4468aab0b22 0x18fc019884110c6 0x21ec0b686370c76))) (q (q (w 0x88416085a51266 0x1ec440780090faa 0x74574402b8026 0x243ea839f0fca) (w 0x2864037809e803b 0x84403c80830126 0xcc415282df04de 0x4e431689b903a6)) (q (w 0x374427851702ca 0x3f4276871d00a2 0xfcc4078635139a 0x45440c839908f6) (w 0x20dc1cf87e50152 0x175432080090faa 0x255c34e86d50d46 0x2ac2e340338026)))) (q (q (q (w 0x1ec4156801d0066 0x76009810d1032 0x1a8c28b8641144d 0x18cc4ab805501ba) (w 0x36d4208814b139a 0x243ea801d0e72 0x761cc87b1101e 0x2064156802b15d1)) (q (w 0x243ea839f0fca 0x1da015c013003a 0x1f5401587391b6a 0x743d8880f0012) (w 0x1f5440787b10166 0x221400b401d8012 0x18ec31f85cf111a 0xb040be8088802f))) (w 0x57 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15385413288531457646644),(1,38484383506440),(2,4686035991408582983709),(3,544756791260619565993779429509),(4,1876181),(5,14631420108),(6,9798992004),(7,1589840495839584348),(8,77077212075463598836686900),(9,53),(10,140754468700317),(11,97020982974503606016393271),(12,139649050722388),(13,136903559970902),(14,136354811265121),(15,943348697942382470971085160494),(16,123709555384477),(18,463926292795531286),(19,7637744768020833730696),(20,572024229798010921),(21,1860056472005042217),(22,1022644258144877305386242850871),(23,4237604392511168497802850775393496257739939846),(24,14943448036599673921565),(26,103913848438806),(27,15237402456538739040278),(28,262474421304563426528397156373),(29,486445391383552079),(30,16644030566),(31,1035896090862026780),(32,2576128494085657178740016376365096),(36,3210048754888265359382),(37,68009752131199995640807559),(39,1040449721154461736),(43,1139536065151549495),(44,16979255381),(45,940872212589173088676449853460),(46,15053106172381042024526),(47,74961702832811218357854248),(51,80274080735272),(52,414377900331139077),(53,74960411407617964272287784),(54,980563363679048010365646880814),(56,115457101795687592563761191),(57,2150175605558739463840575793635348),(58,12617973908),(61,117110337732755),(64,77077323017167606478151720),(66,14906410433264178544669),(69,707145415577936006),(70,69825901289527),(71,49183585923077543432724233529443106820),(74,123709689569425),(75,557138910629564697202163515527),(77,43985162911761),(80,103915527053364),(81,1117010913611145257),(82,1148513574035103796),(83,841883855432555732500457570324),(84,118208037281844),(86,51682885214227),(89,563008234047840311),(96,119995037618713352267440157),(98,557140121031258947366996328593),(102,66497856775238581174181940),(104,7139715221655244075063428852072476),(105,117107988668468),(106,4686036001307274960975),(108,4686022493257306079294),(115,572004985123233833),(116,67964530076134675861357247571545268253),(117,1026874047126208553),(118,136351724003460),(124,38388006913679455089475606),(127,38387305937422798216142889),(133,1116972981668618280),(134,125905154768936),(135,1788082987385110532),(137,180325611864069),(140,202317388111951),(144,1139534415213011077),(146,572025879065829463),(147,1031419432960950324),(148,572010484359356478),(152,314474553006004164043104272428),(153,572025879065829468),(160,56494705102122083274512523221138636820),(161,563017030408970281),(166,4685936899571457507336),(168,6287809450948010921296975135686660),(170,572025879401029680),(171,1612345298024521769),(173,139100905914420),(174,881501563282706316697627066372),(177,1139511322648936488),(179,90718635196456),(181,4686036005152948191280),(185,563009333223718953),(196,1445725305884565583),(197,12819292332),(199,100617059360808),(202,100616522227752),(206,4686036001307275018281),(207,136904835899432),(213,14056914439506230026281),(215,136904230830134),(216,6789194543930004275240),(217,1031427681042202664),(218,1031425479670136872),(225,4612235513112969232461),(228,4686036001307274739760),(229,1013428127953821748),(231,1616852746278461517),(234,14020966716627682312237),(236,124828380101258145113555031),(245,1044961021859758229),(246,9371981886633818906665),(247,1153060607593136180),(253,1052357243690982082456530075695),(255,1139537163924963430),(260,3416421),(265,175930383654953),(271,4685936921015692746831),(275,128108608659496),(276,136903559790678),(286,1657500592115269677),(288,136903425769556),(290,103916265185332),(291,103366442385460),(293,101166076821556),(298,495451490925387853),(300,572025878663061559),(304,101717106917416),(306,136901613223976),(308,871612556682229075378531115037),(309,3911115110478942519345),(312,172881056715544448626274825733326475026452),(317,15385156547615750807578),(319,14227914836),(320,76774980719650129333895310),(321,1711436583985127484),(327,96724396223263411483680774),(342,139100905775156),(354,563009333559517271),(360,69824827531293),(361,7932946714746849493032),(363,4612176960270029504558),(372,1711554783766814797),(373,1842040974185308206),(374,314468810091793610395288412189),(380,1612358492499927091),(384,125358017388676),(385,9335079439120800653364),(395,68723436609558),(396,1711436586065436741),(400,4021845121114304888878),(405,47834460512285),(406,7674624743720103247912),(409,67299307009266404275240643420846669868),(410,1837526928123871308),(411,12987985065200660946985),(414,68726255525973),(417,53332153065494),(419,102769615554113014088409093),(420,1153045214430617745),(422,37480722248671019294900268),(431,56628540227591),(433,69824827482120),(438,1139533865390080096),(440,13171452706820748648477),(442,4686022490508392587311),(443,139654687866934),(444,33551602636447383093428300),(463,8322211925),(470,102762605791365006471888902),(479,107603770026725006237483076),(482,56631358726164),(499,129661980104098591719792660),(500,16913473660),(502,124833692506833000094949431),(507,6896281737547621384241751492493332),(509,1139547609217867828),(512,881443836964103230413219414052),(516,231452566913065),(529,262472305979671137239970709532),(531,69825901346903),(534,262472305979671137240172052508),(536,136903559659574),(539,1139547059999326365),(566,1873554075673985065),(569,139102919516317),(570,33249260460539738191224854),(590,21103644623545471408499245237739520039),(592,572025878931538005),(593,13578406980197492211757),(594,1657394488773713961),(595,8560320691076481712180),(603,118761685901447),(609,4612172441276031361046),(612,876646),(616,180336551133254),(618,1139547610023633080),(622,572025878461734967),(623,138554371571884),(637,192969995100166),(638,38387379746922589688864830),(645,1612358492500041815),(650,14906410433264178561068),(651,222652312633348),(653,309517049787042102961060036652),(654,314470321249072618537153339414),(659,1031425480274780212),(678,436900847075950640),(679,1616862093603823717),(680,4058770141607283441705),(687,7748194943147759593633510526124094),(690,4686022493255762370607),(694,175930383720465),(699,1878068120661958733),(708,4686036001307274756156),(714,262460819782225059435908317188),(722,136351858475049),(726,1751958533056086060),(728,15348168481126505226262),(733,2924897),(743,3449113),(746,3547417),(748,4685968447310246895654),(749,3350811),(757,572013783833567273),(763,3449129),(767,124826092160020613624643610),(769,1783483730447679532),(771,1819512527466643500),(774,1824016129241759820),(778,1711437685778587740),(782,2287643989510520619030),(784,127243353503436763616870422),(787,3547447),(800,3547457),(813,38387896273771049448300582),(815,1783483732595425356),(833,8191340761509778399374),(839,463918595073040422),(840,117108525670452),(850,1860056472005165118),(851,812187196989031196101783388166),(852,4685959440113609506864),(857,4686036001307275018300),(862,3449191),(863,3481959),(870,1121496371297116214),(874,3481969),(879,136354073264332),(883,1878069771003273284),(886,69824827482160),(894,119696643221691613122756637),(901,21475344401),(927,1153060607123234868),(930,117107921231941),(931,1144039658134085701),(934,15385147566807593812028),(935,572017632325853239),(938,222656809050118),(949,8389361709),(953,103366442131508),(966,1878069770868719652),(970,959370087072161844),(971,86321663098932),(975,7221379674953011108132994792587316),(987,572013781216280623),(990,68916593700529350057402423),(994,139104865665236),(998,63144617656277685730807278387901677572),(1001,14647975850252555231250),(1016,123709890871453),(1032,1819524075560099884),(1033,572025879065829446),(1041,1072094462028075529259763204137),(1043,2892057),(1046,2064508),(1056,3383607),(1059,3416445),(1060,572025878931578965),(1062,4612235513113774637133),(1063,218256749289476),(1064,153937466810388),(1065,1720444884832018494),(1066,1265563178176782358),(1068,1860056471401062422),(1069,140202431127709),(1073,3383679),(1083,32040076422541273759072332),(1085,572010485097603134),(1089,4160929809),(1092,3416405),(1094,3514721),(1098,56630687752199),(1099,14362796118),(1105,4686036001307274739750),(1106,279253416688271382),(1107,571987392601653286),(1108,15975164124848787365896),(1109,1720444883154198590),(1110,139654687866966),(1111,16711139414),(1114,32039854985043497118449708),(1121,16644497510),(1126,314474552821487180410968842286),(1129,1121466132713889846),(1134,3383655),(1136,1270064574820999191),(1138,4686036005155095838768),(1140,4686036005155565453360),(1153,1396185707164614694),(1154,572025878327296055),(1158,4686036000205011607600),(1159,3449161),(1164,125905088127045),(1165,572024230267813943),(1177,175930383720496),(1189,1878091761571389541),(1198,563017030878871612),(1203,222653050953734),(1204,208915598884909),(1207,572025879065452585),(1215,56630687752233),(1219,15385147574503101579341),(1230,1153060607929000124),(1233,193520556679197),(1237,1787944996394024964),(1240,436895897662758932),(1245,3481929),(1258,1265558230038773780),(1269,21542109192),(1273,1824111782659244038),(1275,1139528367697477686),(1291,463924094242054166),(1297,4686022493256701829161),(1298,1720444885033271351),(1299,1819630178432114717),(1301,96717976684280812918988829),(1309,162730942472230),(1313,1139534415213011140),(1317,1720444884832018526),(1323,13134568224772870938629),(1326,3910984488494408310790),(1328,4686036001304657494057),(1332,14094708658021262041135),(1333,4058770141607283261478),(1337,792366253860973866874313031686),(1343,1035945576267300947),(1347,8302034751047588880529),(1355,1612349146650828807),(1358,1720444885033402430),(1359,1135007172124975158),(1360,1135033560404377661),(1365,170428463505427),(1367,1585336894333083677),(1369,4685909895568832315421),(1374,16644759654),(1381,1720444884026351671),(1387,193522435891277),(1391,1585335794821406800),(1392,1711437685778587708),(1395,208915598639163),(1396,16644759678),(1401,153937332477957),(1414,1333121018260430853),(1428,572024229194088508),(1429,38085074311363111413989420),(1431,4686022485557973049373),(1435,572010484828921904),(1447,1603350193599430733),(1462,130307430326404),(1463,51509735027116656698627264127892078596),(1467,1400667318572466196),(1469,196819494387791),(1470,1720444883556876350),(1471,495449291499372592),(1478,17114792038),(1489,563003285842878486),(1496,572025877857493021),(1498,38386973823958131698753565),(1508,1139547610023633044),(1516,56629010030633),(1522,1396185707164614678),(1539,202317522141225),(1550,423386199433068564),(1551,4686036004055785652309),(1558,563017030140936221),(1567,1612349146651205719),(1571,1540287703248683030),(1575,1139540463197847709),(1581,314468810017979606455237853228),(1583,193520556818509),(1593,136901412503606),(1596,14093884489945752133694),(1614,1720444885033345086),(1623,1477237308465479748),(1625,1261054626384470024),(1633,210015244632123),(1634,1657394487230062640),(1641,175926021685289),(1649,175930249560109),(1664,202316515500080),(1686,208915598770235),(1698,1580821747216007212),(1744,1720444884831682607),(1754,136349911523349),(1756,16644497534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739526 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x434132819f094d 0x10e00980090067 0x884014852f114d 0xe7c00d404582fa) (w 0x24019801c809b 0x11412040338026 0x1964351833680a3 0x8845ec80651152)) (q (w 0x2400e803300a2 0x15629e804c80a3 0x14426487cf0166 0x14600e853b0012) (w 0x211c16f8ae71655 0x1a8c34c85050c82 0x1dac1108adf16fe 0xed42044061881e))) (q (q (w 0x1b342528b7f0da6 0x8841cc80090f46 0x14ec3d58033078a 0x1e8a037c051003a) (w 0x14400e800900aa 0xe64019806f00c2 0x1443d187ad0f56 0x7600e853b0012)) (q (w 0x92a019c013048d 0x4c34840518026 0x1be009824480c3 0xab203bc01301a5) (w 0x4c05040798026 0x20e009815a80fb 0x1e7a043c0130151 0x4c07540898026)))) (q (q (q (w 0x24e00987728123 0x1cfa04cc0130a4d 0x4c052409d8026 0x28600984a6813f) (w 0xc0a052c01303dd 0x4c0e540a98026 0x2ce00983fa815f 0x57205bc0130f29)) (q (w 0x4c00840bb8026 0x2fe00987968023 0x332000c0130001 0x4c13240c38026) (w 0x326009810c818f 0x982065c01302cd 0x4c0d940cd8026 0x34e00981b4819f))) (q (q (w 0x58a06bc01305a5 0x4c09340db8026 0x3ae42381d48027 0x208a077cbb10e71) (w 0x1c24380864101d6 0x10642ad82c10abe 0x25fc3f240eb880e 0x1e427a8c4e81e3)) (q (w 0x15dc18c846c81e7 0x8f4680834c81eb 0x1b3c60385230ac2 0x14042f580290c6e) (w 0xae11082c10056 0x3ee00e853d0fe5 0x1fcc29d80290fd9 0x7402187f281fb))))) (q (q (q (q (w 0xdb4416855b01fa 0x3ee00e800901f6 0x11740a0818509f5 0x17c270836b14d6) (w 0x3cc0438c4f0dbe 0xf4c39c807908e6 0x14ac5be8501101e 0xb0442985610a5a)) (q (w 0x243ea88091032 0x17e07d853d003a 0x1a9431b85cb051d 0xd7c20d88770612) (w 0x17c05c83b90f6e 0x14bc5be880f07a6 0xb0442985610a5a 0x14f400487d51012))) (q (q (w 0x8f46a2405f803a 0x237401686d503f6 0x19ac33886410c4e 0x2df4297805f0cea) (w 0xf4c00e8acb10a6 0xb044048501101e 0x1fc140402d8a7a 0x35c033800d012e)) (q (w 0x1e423980870186 0x17e09e846b0886 0x17c39c89f3144d 0x15b45558a970e3a) (w 0x190431385d50d7a 0xb0401687090e06 0x140440785831032 0xb607d853d1012)))) (q (q (q (w 0x9ec2ed88e117c9 0x22d419a82310516 0x46448c832680f3 0x1c0c487838d0612) (w 0xeb203fc7050daa 0x101c01740398072 0x8f4174807f00f2 0x189c44488470daa)) (q (w 0x1c140c181850c82 0x196c08a87090e02 0x203c16080ef10a6 0x243ea855b0a02) (w 0x14f40648809005a 0x27ac499402d8a8e 0x1f3c01f80b900ca 0x740048221008a))) (q (q (w 0x14bc481402f805a 0x210416081771b42 0x151c017403f90c6 0x1fe1c68cc4805f) (w 0x1f3205cc0dd1965 0x180c1fb80bd109e 0x211c4b482e90a36 0x193435340c39112)) (q (w 0x23c175802302f6 0x334c67181a91476 0x30c31c85f50ca2 0x2aac54e8a250a0e) (w 0xb044208863007e 0x1942ad80290442 0x165428d8346807f 0x2e451d807f02ee)))))) (q (q (q (q (q (w 0x17cc33586cf19c6 0xb0401f86370b96 0x289201fc0650442 0x218c2ff807907f2) (w 0x18dc31c85071082 0x554669816b09d2 0x6ec0de82310516 0xb041e9801d007e)) (q (w 0x2413f80050992 0x884017855b0052 0x1343e24029805a 0x8a43f2402d905a) (w 0x2c45bb8aaa805f 0xe843f8403f81ca 0x1134249848f0e3a 0x13742ce88830276))) (q (q (w 0xfbc2c182c101de 0x1f543e2882d01ca 0x3ec004804d8fca 0x31c050407f8052) (w 0x32403f808f833e 0xa0c03c40a18012 0x2104423898712d2 0x5ac31b86390a12)) (q (w 0x14160855b19a6 0x25bc00d40058442 0xac0ff4079805e 0x1fc29d849b105a) (w 0xae00480290142 0x10641c980bd00d1 0x233414582990b2a 0x1374002803f0c3a)))) (q (q (q (w 0x39407382c10442 0x201453f806506c6 0x1e4015897f0f9e 0x24050807f0a76) (w 0x2ba43f240058052 0xe2015c0050053 0x95c28182310a36 0x22541cf847519c6)) (q (w 0x1904185868f0306 0x19e444486810c4e 0xe607283a9188e 0x2c196804b013d) (w 0x11c3418095012e 0xe415c80c501ee 0x13440088067150e 0x19f4238813b1376))) (q (q (w 0xf4c404830b188e 0x2e072880f0752 0x12c41b0801309bd 0x2c11384af03d6) (w 0x164064832b0e72 0xf4c1f7881b0fe6 0x2400e80050faa 0x2ba2005c0430056)) (q (w 0x3c44044011800a 0x206c2a080110016 0x4e29e8011800a 0x14ec00281ed0fd1) (w 0x14e400580130022 0x14f43d840058022 0x324047400b800a 0x4600280090f62))))) (q (q (q (q (w 0xa2c0bc857718b5 0x29840a687010532 0x2332009c55b10a6 0xb5c00f856f01ea) (w 0x116400982c3057a 0x8842ad84270dda 0x1eb4639801380ca 0x1ec429d87ab005a)) (q (w 0x1e8c00587a50022 0x152c002c009000a 0x1429f87d48017 0x243ea40118012) (w 0x2fc167806a8013 0xb4439c809900fa 0x4406780cd01a6 0x36e400587e5000a))) (q (q (w 0x46002853f000a 0x19ac34b80a70909 0x14fc002401d8b96 0x2e00587e4803f) (w 0x20244078013073d 0x142a4800b0012 0x151400240098022 0x1600f80091036)) (q (w 0x2656b83330c0d 0x268c05a810f0df9 0x32005c88d07ce 0x142008c0b70126) (w 0x42009c0770196 0x97c0c781950106 0x4606680db0316 0x289c14788270061)))) (q (q (q (w 0x173c555800a803f 0x18dc31d863f1082 0x1a6c07086208017 0x87410c8031003e) (w 0xb040058933144e 0x17400780088017 0x1594175828b0532 0x20642ad84e312ba)) (q (w 0x4a40058739013a 0x203c3ff82c10732 0x142c1859f0f62 0x1f942a587f30faa) (w 0x12dc04580268013 0x42c09c8015086e 0xb7c38582110e3a 0x20640948017010e))) (q (q (w 0xfcc42483990b3e 0xb043ff880f0766 0x143f987b10b06 0x2acc1388bb48017) (w 0x2234134400f8582 0x18ec31f88890b9e 0xbd44d840158c72 0x5416f8a69116a)) (q (w 0x218c0078289052e 0x2acc22b801d1082 0x2c39c8db50822 0x1fcc160809110f6) (w 0x243d8880f0ffe 0x263f2854b000a 0x2e5a785bb15ad 0x3e00287fb0f79))))))) (q (q (q (q (q (q (w 0x156c160839901b1 0x1f7400d802f09c6 0x2429e8431000a 0x5429e87da802b) (w 0x5612c80098012 0xe7c06887d30cbd 0xbb42a6401798be 0x6e22a821b052e)) (q (w 0x7616182bd0c05 0x5a00fc563165d 0x218c2e7888d1156 0x18dc31d863f0312) (w 0x2b400f86030426 0x6c00e801b08aa 0x5e40784550182 0x39459b851d0e9d))) (q (q (w 0x6e160800908aa 0x21200ec0050ffd 0x18341ff80a503e2 0x18dc34b8aaf0902) (w 0x1040ec821f072e 0x1ce446180cd08aa 0x167c40c809d101e 0x6c3d8801d0b06)) (q (w 0x5c39c401f8012 0x167c00f8819013a 0xe7c3ea80090b06 0x5600a80178012) (w 0x1d414286b31185 0x30b4066873900c2 0x115400a801d0f62 0x5600b855b0012)))) (q (q (q (w 0x22d4283838f11c9 0x2134162814302aa 0x138c511880f0442 0x2422a8015003a) (w 0x1f5200ac0170ab6 0x5400e84e3183e 0x560048455002e 0x2400a801b11a5)) (q (w 0x60c52e8850802b 0x1a3c02488950b96 0xb04072830b006e 0x1cbc29d87ed0fde) (w 0x243f987f50166 0x543f981af002a 0xdc038825a802f 0x24072884110c6))) (q (q (w 0x10b430a401b8582 0x172c22c80d914e6 0xb0444a86370dde 0xecc3f7801b09ba) (w 0x2407280d509c6 0x1fb43f5855b06ea 0x5c00a87f30a76 0x543f981af000a)) (q (w 0xe7c2a78c3e802f 0x1fcc29d87ed0a02 0x1fac00480170f96 0x222004c005002a) (w 0x241433a86b7050a 0x11ec0a180eb1046 0x1f54177855b0012 0x5612885a5101e))))) (q (q (q (q (w 0x2ca420f840b06f1 0xa6c16089051236 0x203c2ad800908f6 0x1ec200bc7b10e72) (w 0x3b4008401b80ae 0x18439c40118026 0x4e142829b00ea 0x40200fc00500ad)) (q (w 0x2754579402790aa 0x37c3aa851705ee 0x1d52015c3a901c6 0x9e0138c1d00a6) (w 0xfa4002805713ed 0xbe037899c805b 0x143d480450ff1 0x114550890c8063))) (q (q (w 0xc7c37340378442 0x204c64e80d90e02 0x290c5b6857e8073 0xfe002843b0242) (w 0x2ec2e889bb0225 0x13f41b8828f0a3e 0xfc2f287d505de 0xa2449982850b5a)) (q (w 0x17c39c82db052e 0x203c2c1856d0e3a 0x1ffc24b8009105a 0x14042ec81850306) (w 0xfe00287b10582 0x10041908a5716dd 0x330c29785610946 0x1b545558b7b10a6)))) (q (q (q (w 0x210446e88630412 0xfc31b86390c7a 0x140424b85d90306 0x1ec4160880f0ffe) (w 0x1ec40518abd000a 0x341d18006807f 0x21c1a48491017e 0x20241ff846b009e)) (q (w 0x1c7409f84fd0942 0x160c2b3859d0ada 0xb043ff84e3101e 0x1400480af0faa) (w 0x18546968130801b 0x218c4238a9d12d2 0x138c2ad86370c72 0x10400a800c8083))) (q (q (w 0xb0400b80af0faa 0xfc3ff880f0f62 0x14f42a580050012 0x2400f87e6801b) (w 0x343f24015801a 0x14ec01c87de802f 0x542ad84e3002e 0x14160800d0fba)) (q (w 0x3444b800d0f4a 0x342838c78801b 0x1ffc29d8030802b 0xbe45f24017800a) (w 0x1c0c31386bd01ca 0x13541f48c9d0e12 0xb043fc8017018e 0x243ff87a90a76)))))) (q (q (q (q (q (w 0x6a00bc005001a 0x2400683d3018e 0x135400d401f800a 0x341e98009003e) (w 0x494006401b800a 0xf3c0038300803f 0x11341a484910746 0x4ec44184dd0e3a)) (q (w 0xb04004843d00c2 0x1e002800d01ca 0x1c39c829b12b9 0x160c3d8859d0582) (w 0x6c41684e30ab6 0xfac0104007802e 0x2a8426140318012 0x3416080e5003e))) (q (q (w 0x162201cc82d09c6 0x228c0e48813093a 0xe454f87ad0f56 0x20b4003853b0062) (w 0x1e00b800d0036 0x16945e4859b005d 0x544200401b8012 0x116458685330462)) (q (w 0x8242fb8be5002a 0x5dc420886310b2 0x229431b86390c76 0x1ec416080e51266) (w 0x3400d84d5101e 0x1c11080170012 0x20b40108036802b 0x6e00483eb0a76)))) (q (q (q (w 0x6ac0ab83191199 0x153c354819d0392 0x1eb43d58501092e 0x138c2ad853b0036) (w 0x88400a882d002e 0x243200dc007001a 0x6c3d885a50026 0x1c1108015105a)) (q (w 0x1343d84007802e 0x1c00683d30012 0xf4c01680088027 0x2343fc4015801a) (w 0x5e002800d0a76 0x2334135850911d1 0x7c26482c10516 0x3426e845908b6))) (q (q (w 0x3e4118826a8037 0x116c22c801b121a 0x1f3c53f84dd0386 0x39400b801f0992) (w 0x156c29d800d07a6 0x1ea409287aa802f 0x5429d800d002e 0x1e00280070026)) (q (w 0x20b400380cd0021 0x46006839f0faa 0x183432084e70a29 0x116436181cf0aa2) (w 0x125c213850b0616 0x1bb43ff880f0a02 0x1400680110442 0x20242a480068023))))) (q (q (q (q (w 0x252c01940118022 0x1acc52582850e02 0x1ffc00884e30ab6 0x3a45704013800a) (w 0x1b3c38283350846 0x1afc12a8459108e 0x4cc00986bb11ba 0x140406a84970a16)) (q (w 0x203c006800908f6 0x1ffc00884e30ab6 0x3341d988c3000a 0x142c4614013800e) (w 0x4c3ea80010d76 0x1ffc003800d019a 0x108a009c0050022 0x2b8430a82550536))) (q (q (w 0x35424b81ab08b2 0x2423d8501033a 0x44271880f001a 0x141d980130ffe) (w 0xb7a004c0071186 0x443ff880f0082 0x4c11080090faa 0x23340b94015800a)) (q (w 0x3fc01580270386 0x50c00a82c31022 0x44271855b101e 0x1f541d480130ffe) (w 0x14fc002800d0012 0x1d142424007800e 0x18fc487888d195e 0xb84004c3990c76)))) (q (q (q (w 0x460038028801b 0x28ac4b3839700e5 0x4e40544013944e 0x2ac0044015800a) (w 0x5439c801300e6 0xe64227809b0e3a 0x22543f98343142e 0x3943e280570616)) (q (w 0x1ec440c801107a6 0xa004c005101e 0x32001c30b00c6 0xd0c45a8299043a) (w 0x60c24b8ba30016 0x203c18b830b0d1e 0x943ea80610012 0x443d880e5003a))) (q (q (w 0x2c04087f28017 0x943ea881b10b6 0x1ec407280030e3a 0x2e003801d0022) (w 0x1b402d80231355 0x211c3c6874d169e 0x138c2d8803b0412 0xc5c00587390536)) (q (w 0x60c44a880f092e 0x1ec4072830b0d1e 0x36e400e80090022 0x26003803d000e) (w 0xd4019400b8a7a 0x19c0d8821100a2 0xc347871f02ea 0x2c3f480e50616)))))))) (q (q (q (w 0x20343ec801900f6 0x24063853b0f6a 0xe0048539000e 0x3a005c00900aa) (w 0x1ea2006c3b3067a 0xc005800d067a 0xfb4456400d800a 0xefc00086ad0ca2)) (q (w 0x159c40688030e8e 0x14e400280070a76 0x2c004800d018e 0x1c0048c730006) (w 0x429f80088003 0xe003881a8003 0xc3d880f11719 0xe000801107a6))) (q (w 0xe00180071b71 0x160018007115d 0x14ec29c81ed06ed 0xc0028001000e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739526 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4146,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1144 21),Z2330,Z3519⟩,⟨Z333,(R u85 Z1487 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3724⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z1760 u100 100),(R u56 Z2811 56),Z3882⟩,⟨Z953,(R u101 Z1986 101),(R Z3210 u122 122),Z4029⟩⟩,⟨⟨(R u1 Z44 1),(R u56 (R u32 Z1200 32) 56),Z2350,Z3575⟩,⟨(R u1 Z421 1),Z1519,(R (R Z2562 u52 52) u58 58),Z3763⟩,⟨Z703,(R u36 Z1822 36),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3942⟩,⟨(R Z1010 u28 28),Z2046,(R (R Z3316 u96 96) u120 120),Z4052⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1312 u28 28) u58 58),Z2370,Z3619⟩,⟨Z478,(R u32 Z1560 32),(R (R Z2619 u52 52) u59 59),Z3791⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),(R u123 (R u121 Z3036 121) 123),Z3983⟩,⟨(R u85 Z1060 85),Z2154,Z3395,Z4093⟩⟩,⟨⟨(R u12 Z158 12),Z1422,(R Z2408 u15 15),Z3666⟩,⟨(R u12 Z520 12),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2753,Z3841⟩,⟨Z907,(R u101 Z1937 101),(R u57 Z3117 57),Z4008⟩,⟨(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),Z3456,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4151 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1159 85),Z2336,Z3525⟩,⟨(R u79 Z343 79),(R u32 Z1503 32),Z2479,Z3747⟩,⟨(R (R Z640 u5 5) u15 15),(R u36 Z1771 36),(R u56 Z2815 56),Z3886⟩,⟨Z959,Z2011,Z3231,Z4034⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1230 u96 96) u120 120),Z2354,Z3589⟩,⟨(R (R Z455 u89 89) u105 105),Z1533,Z2579,Z3773⟩,⟨Z719,(R (R u36 Z1840 36) u44 44),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3948⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 Z2067 57),Z3321,Z4057⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1337 u89 89) u122 122),Z2374,Z3641⟩,⟨Z492,(R Z1579 u15 15),Z2677,Z3817⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1906 37),(R u123 (R u121 Z3040 121) 123),Z3992⟩,⟨(R u85 Z1069 85),(R (R Z2164 u105 105) u122 122),Z3427,Z4114⟩⟩,⟨⟨Z179,(R (R Z1441 u76 76) u96 96),Z2413,Z3684⟩,⟨Z532,(R u36 Z1723 36),(R u56 Z2767 56),Z3867⟩,⟨Z924,Z1957,Z3166,Z4014⟩,⟨(R u85 Z1109 85),Z2255,Z3495,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4157 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,Z2342,Z3563⟩,⟨Z400,(R u32 Z1511 32),Z2485,Z3755⟩,⟨(R u79 Z647 79),Z1782,Z2826,Z3902⟩,⟨Z968,(R u36 Z2022 36),(R (R Z3236 u59 59) u64 64),Z4041⟩⟩,⟨⟨Z87,(R u57 Z1248 57),Z2359,Z3608⟩,⟨(R u12 Z463 12),Z1545,(R (R Z2591 u113 113) u122 122),Z3778⟩,⟨(R u79 Z772 79),(R u37 Z1873 37),(R u57 Z2926 57),Z3953⟩,⟨Z1036,(R u57 Z2080 57),Z3327,(R Z4062 u60 60)⟩⟩,⟨⟨Z141,Z1341,Z2385,Z3653⟩,⟨Z504,(R u79 Z1599 79),(R (R Z2698 u100 100) u120 120),Z3827⟩,⟨Z896,(R u37 Z1910 37),(R u123 Z3088 123),Z3998⟩,⟨(R u21 Z1077 21),(R Z2169 u122 122),Z3436,Z4118⟩⟩,⟨⟨Z285,(R u21 Z1449 21),(R u79 Z2418 79),Z3712⟩,⟨(R u79 Z555 79),(R u36 Z1727 36),Z2773,Z3874⟩,⟨Z930,(R u37 Z1961 37),(R (R Z3181 u58 58) u64 64),Z4018⟩,⟨Z1129,(R (R Z2274 u76 76) u100 100),Z3505,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4165 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u56 (R u32 Z1191 32) 56),Z2346,Z3569⟩,⟨Z405,(R u32 Z1515 32),(R Z2511 u33 33),Z3759⟩,⟨(R Z692 u16 16),Z1809,(R u56 Z2862 56),Z3909⟩,⟨Z986,(R u56 (R u36 Z2028 36) 56),Z3296,Z4045⟩⟩,⟨⟨(R u1 Z92 1),Z1296,Z2366,Z3615⟩,⟨(R u12 Z472 12),Z1553,Z2613,Z3784⟩,⟨(R u79 Z805 79),(R u101 Z1890 101),(R u123 (R u121 Z3026 121) 123),(R Z3958 u60 60)⟩,⟨(R u21 Z1044 21),(R (R Z2140 u44 44) u58 58),Z3335,Z4084⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1365 u28 28) u59 59),Z2394,Z3660⟩,⟨(R Z509 u76 76),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u37 (R u21 Z2719 21) 37),Z3831⟩,⟨Z901,(R u101 Z1933 101),(R Z3104 u122 122),Z4002⟩,⟨(R u21 Z1082 21),Z2188,Z3447,Z4123⟩⟩,⟨⟨(R Z296 u69 69),(R u21 Z1461 21),(R u79 Z2428 79),Z3718⟩,⟨(R u12 Z567 12),(R Z1737 u33 33),Z2798,Z3878⟩,⟨Z943,(R u37 Z1972 37),(R (R Z3205 u122 122) u125 125),Z4025⟩,⟨(R u21 Z1140 21),(R u37 Z2291 37),Z3512,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4147,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1154,Z2332,Z3521⟩,⟨(R u79 Z334 79),(R (R Z1496 u89 89) u125 125),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3733⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z1761 u100 100),(R u56 Z2812 56),Z3883⟩,⟨Z954,(R u101 Z1987 101),Z3211,(R Z4031 u60 60)⟩⟩,⟨⟨(R u1 Z45 1),(R u56 (R u32 Z1202 32) 56),Z2351,Z3577⟩,⟨Z429,Z1520,(R (R Z2563 u52 52) u58 58),Z3764⟩,⟨Z709,(R u36 Z1825 36),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3943⟩,⟨(R (R Z1011 u28 28) u52 52),Z2052,Z3317,Z4054⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1314 u28 28) u58 58),Z2371,Z3620⟩,⟨Z479,(R u32 Z1562 32),(R Z2620 u59 59),Z3792⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1898 101),(R u123 (R u121 Z3037 121) 123),Z3984⟩,⟨(R u85 Z1061 85),Z2156,Z3399,(R Z4098 u60 60)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1424,Z2409,Z3668⟩,⟨(R u12 Z521 12),(R u101 (R u65 Z1692 65) 101),(R u56 Z2764 56),Z3854⟩,⟨Z920,(R u101 Z1938 101),(R u57 Z3118 57),(R Z4011 u60 60)⟩,⟨(R u85 Z1106 85),(R Z2218 u105 105),Z3458,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4152,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1167 85),Z2339,Z3528⟩,⟨(R u79 Z344 79),(R u32 Z1504 32),Z2482,Z3749⟩,⟨(R (R Z642 u5 5) u15 15),(R u36 Z1773 36),(R u56 Z2816 56),Z3899⟩,⟨Z960,(R u36 Z2016 36),(R (R Z3232 u59 59) u64 64),Z4037⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1239 57),Z2355,Z3591⟩,⟨Z459,Z1536,Z2586,Z3774⟩,⟨Z720,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z2923 57),Z3950⟩,⟨Z1026,(R u57 Z2070 57),Z3322,Z4058⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1338 u89 89) u122 122),Z2375,Z3644⟩,⟨Z495,(R u79 Z1591 79),Z2682,Z3823⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1907 37),(R u123 (R u121 Z3041 121) 123),Z3995⟩,⟨(R u85 Z1073 85),(R (R Z2166 u105 105) u122 122),Z3432,Z4115⟩⟩,⟨⟨Z247,(R (R Z1445 u76 76) u96 96),(R u79 Z2415 79),Z3707⟩,⟨(R Z538 u15 15),(R u36 Z1724 36),(R u56 Z2768 56),Z3868⟩,⟨Z925,Z1958,Z3178,Z4015⟩,⟨(R u85 Z1111 85),Z2261,Z3496,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4159,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1187 32),Z2343,Z3564⟩,⟨Z401,(R u32 Z1512 32),Z2486,Z3756⟩,⟨(R u79 Z648 79),Z1783,Z2832,Z3905⟩,⟨Z969,(R u56 (R u36 Z2023 36) 56),(R Z3261 u125 125),Z4042⟩⟩,⟨⟨Z88,(R u57 Z1251 57),Z2361,Z3610⟩,⟨Z469,Z1546,(R (R Z2592 u113 113) u122 122),Z3780⟩,⟨(R u79 Z773 79),(R u37 Z1875 37),(R u57 Z2927 57),Z3954⟩,⟨Z1037,Z2117,Z3328,Z4063⟩⟩,⟨⟨(R u12 Z149 12),Z1358,Z2387,Z3654⟩,⟨Z505,(R Z1601 u96 96),Z2700,Z3828⟩,⟨Z897,(R u37 Z1911 37),Z3096,Z3999⟩,⟨(R u21 Z1078 21),Z2170,Z3437,Z4119⟩⟩,⟨⟨Z287,(R u21 Z1452 21),(R u79 Z2421 79),Z3713⟩,⟨(R u79 Z556 79),(R u36 Z1728 36),Z2778,Z3875⟩,⟨Z932,(R u37 Z1969 37),(R Z3183 u58 58),Z4021⟩,⟨(R u21 Z1130 21),(R (R Z2275 u76 76) u100 100),Z3508,(R Z4138 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4166 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1193 32),Z2347,Z3570⟩,⟨Z406,(R u32 Z1516 32),Z2541,Z3760⟩,⟨(R Z693 u16 16),Z1811,(R u56 Z2863 56),Z3911⟩,⟨Z989,(R u36 Z2029 36),Z3302,(R Z4047 u60 60)⟩⟩,⟨⟨(R u1 Z99 1),Z1305,Z2367,Z3616⟩,⟨(R u12 Z473 12),(R u32 Z1554 32),(R (R Z2615 u52 52) u59 59),Z3786⟩,⟨(R u79 Z807 79),(R u101 Z1891 101),(R u123 (R u121 Z3027 121) 123),Z3960⟩,⟨(R u21 Z1046 21),(R (R Z2141 u44 44) u58 58),Z3337,Z4086⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1366 u28 28) u59 59),Z2399,Z3661⟩,⟨Z512,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u37 (R u21 Z2720 21) 37),Z3832⟩,⟨Z903,(R u101 Z1934 101),(R u57 Z3106 57),Z4003⟩,⟨(R u21 Z1083 21),(R (R Z2191 u44 44) u59 59),Z3449,Z4124⟩⟩,⟨⟨(R Z298 u69 69),Z1470,Z2435,Z3719⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z1755,(R Z2802 u120 120),Z3879⟩,⟨Z944,(R u37 Z1974 37),(R (R Z3206 u122 122) u125 125),Z4026⟩,⟨(R u21 Z1141 21),Z2299,Z3514,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4148,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1157 85),Z2333,Z3522⟩,⟨(R u79 Z335 79),Z1500,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3742⟩,⟨Z618,Z1765,(R u56 Z2813 56),Z3884⟩,⟨Z956,(R u101 Z1988 101),Z3225,Z4032⟩⟩,⟨⟨(R u65 Z63 65),Z1214,Z2352,Z3578⟩,⟨(R u65 Z434 65),Z1525,(R (R Z2565 u52 52) u58 58),Z3767⟩,⟨Z716,(R u36 Z1831 36),(R (R u56 Z2883 56) u64 64),Z3944⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2058 u100 100) u120 120),Z3318,Z4055⟩⟩,⟨⟨(R u65 Z118 65),Z1326,Z2372,Z3635⟩,⟨Z484,Z1566,(R Z2643 u113 113),Z3810⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R Z1904 u69 69) 101),(R u123 (R u121 Z3038 121) 123),Z3985⟩,⟨(R u85 Z1064 85),Z2158,Z3403,Z4100⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1429,Z2411,Z3670⟩,⟨(R u12 Z522 12),(R u101 (R u65 Z1698 65) 101),(R u56 Z2765 56),Z3861⟩,⟨Z922,(R u101 Z1939 101),Z3129,(R Z4012 u60 60)⟩,⟨(R u85 Z1107 85),Z2250,Z3488,(R Z4130 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4153,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1170 85),Z2340,Z3540⟩,⟨(R u79 Z346 79),Z1507,Z2483,Z3752⟩,⟨(R (R Z644 u5 5) u15 15),(R u36 Z1774 36),Z2823,Z3900⟩,⟨Z962,(R u56 (R u36 Z2017 36) 56),(R (R Z3233 u59 59) u64 64),Z4039⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1242 57),Z2356,Z3601⟩,⟨(R u12 Z460 12),Z1543,(R (R Z2588 u113 113) u122 122),Z3775⟩,⟨Z721,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z2924 57),Z3951⟩,⟨Z1033,(R u57 Z2074 57),Z3323,Z4059⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1339 u89 89) u122 122),Z2382,Z3651⟩,⟨Z502,(R u79 Z1595 79),Z2688,Z3824⟩,⟨Z883,(R u37 Z1908 37),(R u123 Z3083 123),Z3996⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2167 u105 105) u122 122),Z3433,Z4116⟩⟩,⟨⟨Z262,(R (R Z1446 u76 76) u96 96),Z2416,Z3708⟩,⟨(R u79 Z550 79),(R u36 Z1725 36),Z2770,Z3871⟩,⟨Z927,(R u37 Z1959 37),(R (R Z3179 u58 58) u64 64),Z4016⟩,⟨(R u85 Z1112 85),(R (R Z2271 u76 76) u100 100),Z3500,Z4134⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4160,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u56 Z1189 56),Z2344,Z3566⟩,⟨Z403,(R u32 Z1513 32),Z2487,Z3757⟩,⟨Z671,Z1785,Z2852,Z3907⟩,⟨Z970,(R u36 Z2024 36),Z3291,Z4043⟩⟩,⟨⟨(R u1 Z90 1),Z1288,Z2362,Z3613⟩,⟨(R u12 Z470 12),(R Z1548 u96 96),(R Z2593 u122 122),Z3782⟩,⟨(R u79 Z774 79),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z2928 57),Z3955⟩,⟨Z1038,Z2135,Z3331,Z4064⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R Z1363 u28 28) u59 59),Z2388,Z3656⟩,⟨(R Z506 u76 76),(R u32 Z1608 32),(R u37 (R u21 Z2710 21) 37),Z3829⟩,⟨Z898,(R u37 Z1913 37),Z3097,Z4000⟩,⟨(R u21 Z1080 21),Z2181,Z3439,(R Z4121 u60 60)⟩⟩,⟨⟨Z288,(R u21 Z1456 21),(R u79 Z2424 79),Z3715⟩,⟨(R u79 Z557 79),Z1729,Z2796,Z3876⟩,⟨Z936,(R u37 Z1970 37),(R (R Z3184 u58 58) u64 64),Z4023⟩,⟨(R u21 Z1131 21),(R u37 Z2278 37),Z3509,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4167,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u56 (R u32 Z1197 32) 56),Z2348,Z3572⟩,⟨(R u1 Z408 1),Z1517,Z2548,Z3761⟩,⟨(R Z694 u16 16),(R Z1813 u100 100),(R u56 Z2869 56),(R Z3915 u60 60)⟩,⟨Z990,(R u56 (R u36 Z2030 36) 56),(R (R Z3312 u96 96) u120 120),Z4048⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1310 u28 28) u58 58),Z2368,Z3617⟩,⟨(R u12 Z474 12),(R u32 Z1557 32),(R (R Z2616 u52 52) u59 59),Z3787⟩,⟨(R u79 Z812 79),(R u101 Z1892 101),(R u123 (R u121 Z3028 121) 123),Z3981⟩,⟨(R u21 Z1050 21),(R Z2142 u58 58),Z3339,Z4088⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R Z1367 u59 59),(R Z2404 u15 15),Z3663⟩,⟨(R u12 Z515 12),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u101 (R u85 Z2736 85) 101),Z3833⟩,⟨Z904,(R u101 Z1935 101),(R u57 Z3111 57),Z4004⟩,⟨(R u21 Z1085 21),(R (R Z2193 u44 44) u59 59),Z3452,Z4125⟩⟩,⟨⟨Z300,(R u85 Z1475 85),Z2437,Z3721⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1756,(R Z2803 u120 120),Z3880⟩,⟨Z945,Z1983,(R (R Z3207 u122 122) u125 125),Z4027⟩,⟨(R u21 Z1142 21),(R (R Z2325 u105 105) u125 125),Z3515,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4149,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1158 85),Z2335,Z3524⟩,⟨Z336,(R u32 Z1501 32),Z2466,Z3746⟩,⟨Z625,(R u36 Z1770 36),(R u56 Z2814 56),Z3885⟩,⟨Z957,Z2009,Z3226,Z4033⟩⟩,⟨⟨(R u65 Z67 65),Z1220,Z2353,Z3579⟩,⟨(R u65 Z437 65),Z1532,(R (R Z2567 u52 52) u58 58),Z3769⟩,⟨Z718,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3945⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2060 u100 100) u120 120),Z3319,Z4056⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1336 u89 89) u122 122),Z2373,Z3639⟩,⟨Z491,Z1571,Z2675,Z3816⟩,⟨(R u21 (R u1 Z849 1) 21),Z1905,(R u123 (R u121 Z3039 121) 123),Z3986⟩,⟨(R u85 Z1068 85),Z2161,Z3417,Z4102⟩⟩,⟨⟨Z173,Z1435,(R u79 Z2412 79),Z3680⟩,⟨Z528,Z1712,(R u56 Z2766 56),Z3866⟩,⟨Z923,(R u101 Z1941 101),Z3158,Z4013⟩,⟨(R u85 Z1108 85),Z2252,Z3491,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4156 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1180,Z2341,Z3543⟩,⟨(R Z378 u16 16),Z1510,Z2484,Z3754⟩,⟨(R u79 Z645 79),(R u36 Z1775 36),Z2824,Z3901⟩,⟨Z967,(R u56 Z2019 56),(R (R Z3234 u59 59) u64 64),Z4040⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1245 57),Z2358,Z3602⟩,⟨(R u12 Z462 12),Z1544,(R (R Z2589 u113 113) u122 122),Z3776⟩,⟨Z723,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u57 Z2925 57),Z3952⟩,⟨Z1035,(R u57 Z2076 57),Z3325,Z4060⟩⟩,⟨⟨Z139,(R Z1340 u122 122),Z2383,Z3652⟩,⟨Z503,(R u79 Z1596 79),(R (R Z2696 u100 100) u120 120),Z3826⟩,⟨Z894,(R u37 Z1909 37),(R u123 Z3085 123),Z3997⟩,⟨Z1076,(R (R Z2168 u105 105) u122 122),Z3434,Z4117⟩⟩,⟨⟨Z284,Z1447,(R u79 Z2417 79),Z3710⟩,⟨(R u79 Z551 79),(R u36 Z1726 36),Z2771,Z3873⟩,⟨Z929,(R u37 Z1960 37),(R (R Z3180 u58 58) u64 64),Z4017⟩,⟨Z1128,(R (R Z2273 u76 76) u100 100),Z3501,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4161,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 Z1190 32),Z2345,Z3568⟩,⟨Z404,(R u32 Z1514 32),(R u57 Z2490 57),Z3758⟩,⟨Z689,(R Z1791 u33 33),(R Z2854 u120 120),Z3908⟩,⟨Z972,(R u56 Z2025 56),Z3293,Z4044⟩⟩,⟨⟨(R u1 Z91 1),Z1293,Z2365,Z3614⟩,⟨(R u12 Z471 12),(R Z1550 u96 96),Z2594,Z3783⟩,⟨(R u79 Z775 79),(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3956⟩,⟨Z1039,(R (R Z2138 u44 44) u58 58),Z3333,Z4082⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1364 u28 28) u59 59),Z2390,Z3658⟩,⟨(R Z507 u76 76),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u37 (R u21 Z2716 21) 37),Z3830⟩,⟨Z899,(R u101 Z1932 101),Z3098,Z4001⟩,⟨(R u21 Z1081 21),Z2183,Z3445,Z4122⟩⟩,⟨⟨Z289,(R u21 Z1458 21),(R u79 Z2426 79),Z3716⟩,⟨(R Z562 u76 76),Z1732,Z2797,Z3877⟩,⟨Z941,(R u37 Z1971 37),Z3199,Z4024⟩,⟨(R u21 Z1133 21),(R u37 Z2287 37),Z3510,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1199 32),Z2349,Z3574⟩,⟨(R u1 Z417 1),Z1518,Z2560,Z3762⟩,⟨(R Z697 u16 16),(R u36 Z1819 36),(R u56 Z2875 56),Z3917⟩,⟨Z992,(R u56 Z2031 56),(R (R Z3315 u96 96) u120 120),Z4049⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1311 u28 28) u58 58),Z2369,Z3618⟩,⟨(R u12 Z475 12),(R u32 Z1558 32),(R (R Z2618 u52 52) u59 59),Z3789⟩,⟨Z818,(R u101 Z1894 101),(R u123 (R u121 Z3029 121) 123),Z3982⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2143 u44 44) u58 58),Z3341,Z4090⟩⟩,⟨⟨(R u36 Z157 36),(R Z1388 u89 89),(R Z2406 u15 15),Z3665⟩,⟨(R u12 Z516 12),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u101 (R u85 Z2742 85) 101),Z3835⟩,⟨Z906,(R u101 Z1936 101),(R u57 Z3112 57),Z4007⟩,⟨Z1102,(R (R Z2194 u44 44) u59 59),Z3454,Z4126⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1481 85),(R (R Z2456 u44 44) u64 64),Z3722⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1758,Z2806,Z3881⟩,⟨Z946,(R u101 Z1985 101),(R (R Z3209 u122 122) u125 125),Z4028⟩,⟨(R u21 Z1143 21),Z2329,Z3517,(R Z4145 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
