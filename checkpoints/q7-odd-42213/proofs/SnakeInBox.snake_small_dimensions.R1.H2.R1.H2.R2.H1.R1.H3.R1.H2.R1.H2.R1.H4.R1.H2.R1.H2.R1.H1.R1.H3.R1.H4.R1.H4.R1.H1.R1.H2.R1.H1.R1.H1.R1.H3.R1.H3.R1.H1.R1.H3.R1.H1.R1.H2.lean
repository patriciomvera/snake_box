import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315234853) (lf 14832853147) (lf 3195179)) (node (lf 918828891648401540) (lf 855785096552431766) (lf 9445746397716005191840) (lf 3244399)) (node (lf 10268893319) (lf 5839118407) (lf 13503584177088541343790) (lf 131956428636256)) (node (lf 55528894308389) (lf 7583965263) (lf 141304358887615) (lf 55528894308389))) (node (node (lf 10000343173) (lf 16040468655) (lf 14832853205) (lf 3309885)) (node (lf 7674638256168252850316) (lf 8254890043) (lf 61029808365639) (lf 116558433779736)) (node (lf 18143619768329) (lf 5436383241) (lf 62129789829200) (lf 18143619768329)) (node (lf 30239724216359) (lf 132505178579089) (lf 3227907) (lf 30239724216359))) (node (node (lf 13356032135) (lf 11216124826914795126800) (lf 69825364451415) (lf 3342663)) (node (lf 29138736029701) (lf 16980091061) (lf 132506789404841) (lf 131953475846196)) (node (lf 1794203) (lf 6241755205) (lf 2072805) (lf 1794203)) (node (lf 127004935774343) (lf 50583239802900) (lf 3227925) (lf 127004935774343))) (node (node (lf 79790579942186610048679940) (lf 33538661834773) (lf 140202699579599) (lf 3342685)) (node (lf 12147925125) (lf 17114325175) (lf 132507057823949) (lf 2064508)) (node (lf 158336117121048) (lf 5302181903) (lf 68727731888189) (lf 158336117121048)) (node (lf 8560118009301034123428) (lf 122060220711062) (lf 3211553) (lf 8560118009301034123428)))) (node (node (node (lf 1106053) (lf 15906218125) (lf 68725987057755) (lf 3326251)) (node (lf 13892722831) (lf 104465886920854) (lf 194620404039779) (lf 3252619)) (node (lf 118207768879239) (lf 5839052807) (lf 132507192058031) (lf 131956697071716)) (node (lf 55528894275589) (lf 5436448785) (lf 1153061708313116862) (lf 55528894275589))) (node (node (lf 1105927) (lf 12819226767) (lf 139103322218701) (lf 3277119)) (node (lf 3422724115) (lf 4501284810151336230938) (lf 60480052543558) (lf 126454038577176)) (node (lf 17593863946248) (lf 5369282568) (lf 62129655382064) (lf 17593863946248)) (node (lf 56628540153895) (lf 6107603027) (lf 3318163) (lf 56628540153895))) (node (node (lf 1140924423) (lf 97318390276241) (lf 12913288357382577635406) (lf 3260747)) (node (lf 10182836929063844724740) (lf 69823216705591) (lf 1941613) (lf 117659958689846)) (node (lf 990895282853200020) (lf 14832771277) (lf 1876149) (lf 990895282853200020)) (node (lf 1384489) (lf 1761367) (lf 3162391) (lf 1384489))) (node (node (lf 84122371432581) (lf 32988906012692) (lf 1843297) (lf 3318163)) (node (lf 47830433718291) (lf 6778626117) (lf 132507057627309) (lf 126458065109076)) (node (lf 1843361) (lf 4058707078566841466894) (lf 68727664771132) (lf 1843361)) (node (lf 385069) (lf 123709622493337) (lf 3178789) (lf 385069)))) (node (node (node (lf 2483101701) (lf 4228259887) (lf 68725987057741) (lf 3260721)) (node (lf 26940249612297) (lf 101716973658265) (lf 55531981545509) (lf 3342715)) (node (lf 118209782145171) (lf 12027736550504854511622) (lf 140203773452463) (lf 139653412798566)) (node (lf 99517413531813) (lf 7583965201) (lf 141304358904033) (lf 99517413531813))) (node (node (lf 2617434119) (lf 1450033) (lf 16980353229) (lf 3178821)) (node (lf 5570224147) (lf 1548349) (lf 131407277777095) (lf 100066832859176)) (node (lf 7969822190145161576596) (lf 745551) (lf 9445818463007429755056) (lf 7969822190145161576596)) (node (lf 56628540137479) (lf 6107586579) (lf 3178765) (lf 56628540137479))) (node (node (lf 1140924421) (lf 3691421747) (lf 140202833862871) (lf 3211601)) (node (lf 99516071190675) (lf 1432213954964701230) (lf 68727060930637) (lf 131953610063926)) (node (lf 855771900466610318) (lf 15906480269) (lf 8389615675) (lf 855771900466610318)) (node (lf 26940786647049) (lf 51682885648454) (lf 3293463) (lf 26940786647049))) (node (node (lf 1207006484530069517) (lf 1499191) (lf 53332555735073) (lf 3309923)) (node (lf 47832446984211) (lf 6778560517) (lf 69826572574823) (lf 123159664394326)) (node (lf 10805780625) (lf 14966972615) (lf 2089087) (lf 10805780625)) (node (lf 1433773) (lf 123159866671256) (lf 3326245) (lf 1433773)))) (node (node (node (lf 2483200005) (lf 7449468967) (lf 12839492372788973043788) (lf 3309875)) (node (lf 2951695242168969052172) (lf 101716906541208) (lf 55531914428452) (lf 139647641436176)) (node (lf 118209782145159) (lf 126457663250566) (lf 1974385) (lf 118209782145159)) (node (lf 125906229469349) (lf 123709085573265) (lf 141304157569248) (lf 125906229469349))) (node (node (lf 10134560903) (lf 26941055115281) (lf 69825498701915) (lf 3162439)) (node (lf 1220629) (lf 1423205656064114732) (lf 127558852591782) (lf 100067638165556)) (node (lf 155037179535378) (lf 1679437) (lf 811091) (lf 155037179535378)) (node (lf 100617059377319) (lf 51132995624981) (lf 3244303) (lf 100617059377319))) (node (node (lf 22541666230281) (lf 3691405331) (lf 17114603743) (lf 3178845)) (node (lf 10268876933) (lf 140200551866551) (lf 13429734148748914294828) (lf 1835104)) (node (lf 999903581619536014) (lf 6376005711) (lf 13946306041455445753914) (lf 999903581619536014)) (node (lf 26391030824968) (lf 122060287959238) (lf 3244315) (lf 26391030824968))) (node (node (lf 13758505101) (lf 34088551858214) (lf 53332622835744) (lf 3309933)) (node (lf 10256777044238822162438) (lf 117111747289221) (lf 69826572574767) (lf 138552827412566)) (node (lf 1351717) (lf 16040714383) (lf 69827176546398) (lf 1351717)) (node (lf 3288703013) (lf 8255152219) (lf 3260711) (lf 3288703013))))) (node (node (node (node (lf 155653) (lf 7315365933) (lf 122060556427418) (lf 3244331)) (node (lf 1216014783430647814) (lf 104465954168998) (lf 9445746397716005126304) (lf 3285391)) (node (lf 12282175639) (lf 6912860231) (lf 13503584176538181550126) (lf 138553498501216)) (node (lf 55528088969221) (lf 62128917192783) (lf 140754603065566) (lf 55528088969221))) (node (node (lf 11074084997) (lf 12819226791) (lf 16980353243) (lf 3326269)) (node (lf 7674638256168252850312) (lf 4228341811) (lf 61029808365607) (lf 117657945423896)) (node (lf 18143619751945) (lf 5369282628) (lf 62129789829168) (lf 18143619751945)) (node (lf 25841275035655) (lf 132506252353681) (lf 3252619) (lf 25841275035655))) (node (node (lf 7305658333200028598407) (lf 97318524493969) (lf 69825364418639) (lf 3162443)) (node (lf 46730922074117) (lf 16980091053) (lf 132506789388457) (lf 138550545711156)) (node (lf 12550627475) (lf 7315497029) (lf 2072789) (lf 12550627475)) (node (lf 127005875364007) (lf 46734747664404) (lf 3277077) (lf 127005875364007))) (node (node (lf 84122371432583) (lf 29140480991253) (lf 14967038159) (lf 3211615)) (node (lf 14295408773) (lf 17114325167) (lf 132507057823917) (lf 2080894)) (node (lf 158336117121040) (lf 7449862223) (lf 68726792364093) (lf 158336117121040)) (node (lf 8560081976655523119240) (lf 123709622509781) (lf 3244321) (lf 8560081976655523119240)))) (node (node (node (lf 9798992004) (lf 8707709976289488437388) (lf 68725718605909) (lf 3178801)) (node (lf 13892706439) (lf 101717107974313) (lf 1876069) (lf 3187075)) (node (lf 118209782161559) (lf 6912794631) (lf 140203907735759) (lf 138553766936676)) (node (lf 10773132750418941878276) (lf 62128917192781) (lf 140203706269886) (lf 10773132750418941878276))) (node (node (lf 1543577607) (lf 16040583343) (lf 15101305037) (lf 3309887)) (node (lf 5570207763) (lf 12819341499) (lf 60480052543526) (lf 131951596797976)) (node (lf 17593863929864) (lf 5369266184) (lf 132507192107217) (lf 17593863929864)) (node (lf 56627600613383) (lf 5704933395) (lf 3326211) (lf 56627600613383))) (node (node (lf 22541666164743) (lf 132503030833321) (lf 123710025195735) (lf 3293515)) (node (lf 10182981044251920580612) (lf 69823216672815) (lf 68727060930661) (lf 123157516910646)) (node (lf 990895282853150860) (lf 14027432077) (lf 1745077) (lf 990895282853150860)) (node (lf 26940786663461) (lf 52232641470487) (lf 3211543) (lf 26940786663461))) (node (node (lf 92918464454789) (lf 29140413874196) (lf 53332690051153) (lf 3342687)) (node (lf 30238247673863) (lf 5167947781) (lf 130307497500845) (lf 131955623329876)) (node (lf 10805780625) (lf 14027448519) (lf 563017030879117372) (lf 10805780625)) (node (lf 483373) (lf 123159866687700) (lf 3195173) (lf 483373)))) (node (node (node (lf 4630585349) (lf 7449485359) (lf 68725718556749) (lf 3309873)) (node (lf 44533509529617) (lf 101717040857256) (lf 59930162274341) (lf 1179664)) (node (lf 12282159239) (lf 127008023109831) (lf 1080995317645164718) (lf 138554572243056)) (node (lf 95119098552453) (lf 62128917192721) (lf 141304224686305) (lf 95119098552453))) (node (node (lf 4764917767) (lf 26941189333009) (lf 9298167940976811344076) (lf 3227973)) (node (lf 3025491222364862709779) (lf 68723570860085) (lf 130857454854342) (lf 1376296)) (node (lf 7969822186296669536392) (lf 181425459019852) (lf 1007715) (lf 7969822186296669536392)) (node (lf 10846928735012546469894) (lf 12470404365078758055954) (lf 3195149) (lf 10846928735012546469894))) (node (node (lf 22541666164741) (lf 3959857203) (lf 15101321431) (lf 3162451)) (node (lf 117108257235091) (lf 1432213954964668462) (lf 68727060930605) (lf 138550679928886)) (node (lf 999887088542466190) (lf 8707854109071898083468) (lf 8523833435) (lf 999887088542466190)) (node (lf 26391030841380) (lf 51682885648406) (lf 3326231) (lf 26391030841380))) (node (node (lf 1207006484530044932) (lf 34638307680279) (lf 53332622934096) (lf 3342691)) (node (lf 47832446984199) (lf 55531042086981) (lf 62129856897103) (lf 125358687682646)) (node (lf 15100813465) (lf 16040714439) (lf 69827243663455) (lf 15100813465)) (node (lf 1532079) (lf 1794139) (lf 3162407) (lf 1532079)))) (node (node (node (lf 4630683653) (lf 4228243471) (lf 123709890978005) (lf 3178813)) (node (lf 97316511015053) (lf 4228358203) (lf 59380406452260) (lf 98966247473176)) (node (lf 1253401) (lf 5436399685) (lf 62129856946257) (lf 1253401)) (node (lf 125905424130181) (lf 132505178595473) (lf 3162371) (lf 125905424130181))) (node (node (lf 13355786375) (lf 62125695672361) (lf 53332690001999) (lf 3211591)) (node (lf 29138736029715) (lf 12685107381) (lf 130857387475110) (lf 1474612)) (node (lf 155037179789339) (lf 5436448837) (lf 811059) (lf 155037179789339)) (node (lf 127005338443943) (lf 46734814781461) (lf 3293455) (lf 127005338443943))) (node (node (lf 1677860873) (lf 3959840787) (lf 140202699612375) (lf 3244381)) (node (lf 12147957909) (lf 17114325179) (lf 13429788193594314162220) (lf 1867876)) (node (lf 1318945) (lf 7449747535) (lf 2072701) (lf 1318945)) (node (lf 101716705222823) (lf 999917878962077846) (lf 3277083) (lf 101716705222823))) (node (node (lf 112711552868493) (lf 34088551858198) (lf 53332488618016) (lf 3342701)) (node (lf 10268893331) (lf 116561924366468) (lf 69826438291535) (lf 139652339056726)) (node (lf 29140078370853) (lf 8781650092566125265038) (lf 69827176546366) (lf 29140078370853)) (node (lf 4094042157) (lf 6241869851) (lf 3309863) (lf 4094042157))))) (node (node (node (node (lf 155655) (lf 11611185293) (lf 1810525) (lf 3260715)) (node (lf 9731956871) (lf 104465954168982) (lf 9445746397715736690848) (lf 3309935)) (node (lf 14429659287) (lf 5302181895) (lf 140203907735783) (lf 139653010145376)) (node (lf 29140078338053) (lf 6510223437) (lf 140754603065534) (lf 29140078338053))) (node (node (lf 13221568645) (lf 11745419407) (lf 123709890928845) (lf 3211583)) (node (lf 7674638256168252833928) (lf 4228341787) (lf 56631493189671) (lf 123155503644696)) (node (lf 17593863946260) (lf 43985163288584) (lf 508967238280806448) (lf 17593863946260)) (node (lf 56628003282983) (lf 1080987069898670284) (lf 3260675) (lf 56628003282983))) (node (node (lf 1122313) (lf 132503030849705) (lf 12913153249393756520526) (lf 3195211)) (node (lf 46732801155093) (lf 1135011022429913260) (lf 131957033582760) (lf 1490998)) (node (lf 846764701211852940) (lf 7315628109) (lf 2072757) (lf 846764701211852940)) (node (lf 127005875298439) (lf 50583239688212) (lf 3293461) (lf 127005875298439))) (node (node (lf 92918464454791) (lf 33538661720085) (lf 17114587351) (lf 3277151)) (node (lf 1237015) (lf 1613893) (lf 139104396091597) (lf 117661971955796)) (node (lf 1319065) (lf 6375989263) (lf 68727664902236) (lf 1319065)) (node (lf 8560118009301034123400) (lf 119311441764505) (lf 3293473) (lf 8560118009301034123400)))) (node (node (node (lf 1089541) (lf 1433647) (lf 53332555767885) (lf 3211569)) (node (lf 13892968591) (lf 101717107974297) (lf 59930162520133) (lf 3219847)) (node (lf 12282159251) (lf 56630687948871) (lf 140203907735727) (lf 139653278580836)) (node (lf 10773348923201055662084) (lf 7584096337) (lf 141304359002353) (lf 10773348923201055662084))) (node (node (lf 2617319431) (lf 16040452239) (lf 16980386013) (lf 3326271)) (node (lf 1812127763) (lf 12685107355) (lf 56631426072614) (lf 138548666662936)) (node (lf 6789122479188201341064) (lf 647245) (lf 9445818464107210014896) (lf 6789122479188201341064)) (node (lf 56628540203047) (lf 6107619411) (lf 3350935) (lf 56628540203047))) (node (node (lf 1677795335) (lf 132503030833297) (lf 15101321435) (lf 3342667)) (node (lf 10182981059645083369476) (lf 1432179320012849198) (lf 62129722662989) (lf 125356540198966)) (node (lf 12819112087) (lf 14832738501) (lf 8523849851) (lf 12819112087)) (node (lf 22542605918217) (lf 47834326425623) (lf 3227927) (lf 22542605918217))) (node (node (lf 92919001325701) (lf 32988905898004) (lf 53332690051105) (lf 3162467)) (node (lf 47830433718279) (lf 6778691653) (lf 1080994217999302828) (lf 138552693194836)) (node (lf 15100813465) (lf 16040730831) (lf 68726725247036) (lf 15100813465)) (node (lf 483375) (lf 119311374647448) (lf 3227941) (lf 483375)))) (node (node (node (lf 1409392645) (lf 4228243495) (lf 12839366271999406669900) (lf 3326257)) (node (lf 2951623176328392572936) (lf 101717040857240) (lf 59380406698052) (lf 125353990062096)) (node (lf 14429642887) (lf 118211393151111) (lf 1144046262788145326) (lf 139654083887216)) (node (lf 125905692598437) (lf 101553901350691461298487312) (lf 141304291885296) (lf 125905692598437))) (node (node (lf 4765048839) (lf 62125695688745) (lf 1826911) (lf 3293509)) (node (lf 10403111059) (lf 68723570810925) (lf 130857454854310) (lf 123156577386536)) (node (lf 7969822190145161576584) (lf 1794255) (lf 1007699) (lf 7969822190145161576584)) (node (lf 10847144907794660253702) (lf 1744981) (lf 3260685) (lf 10847144907794660253702))) (node (node (lf 1677795333) (lf 3557187603) (lf 140202833862863) (lf 3227987)) (node (lf 12147925139) (lf 11732696719070832541742) (lf 68726792429645) (lf 1736788)) (node (lf 999903581619568790) (lf 1695823) (lf 8523833403) (lf 999903581619568790)) (node (lf 22542538801160) (lf 47834259308566) (lf 3162395) (lf 22542538801160))) (node (node (lf 9731940485) (lf 30239992635415) (lf 436900847076114464) (lf 3178861)) (node (lf 10256632912558071889926) (lf 55531042021381) (lf 62129856897071) (lf 126458199326806)) (node (lf 15100813457) (lf 13893165199) (lf 69827243532351) (lf 15100813457)) (node (lf 12483674284) (lf 6376104027) (lf 3211559) (lf 12483674284)))) (node (node (node (lf 4630814725) (lf 7449600047) (lf 139103322218715) (lf 3244349)) (node (lf 6493974569610265067656) (lf 4094124083) (lf 1062977070777794724) (lf 100065759117336)) (node (lf 18143619768341) (lf 4765294601) (lf 62129856716849) (lf 18143619768341)) (node (lf 99517413499013) (lf 132506252353741) (lf 3187075) (lf 99517413499013))) (node (node (lf 13355835527) (lf 62125695639569) (lf 69825498701911) (lf 3227975)) (node (lf 46730922074131) (lf 16980091067) (lf 132506789404901) (lf 123157382692916)) (node (lf 1269907) (lf 6241787981) (lf 679987) (lf 1269907)) (node (lf 100616656707719) (lf 51132995510293) (lf 3178773) (lf 100616656707719))) (node (node (lf 2751602697) (lf 11289668611578937106450) (lf 14967070935) (lf 3277149)) (node (lf 14295441557) (lf 12819292335) (lf 13429788191944442740780) (lf 1884262)) (node (lf 53328528744465) (lf 6375989319) (lf 68727732019293) (lf 53328528744465)) (node (lf 128105521160359) (lf 122060287959190) (lf 3326235) (lf 128105521160359))) (node (node (lf 11610988677) (lf 30239925518358) (lf 141302345441441) (lf 3162479)) (node (lf 100615582834835) (lf 125358017388676) (lf 69826438291503) (lf 125359358771296)) (node (lf 55528357437477) (lf 1712209) (lf 69827176415294) (lf 55528357437477)) (node (lf 7315267629) (lf 6376087635) (lf 3326247) (lf 7315267629))))) (node (node (node (node (lf 141838207991812) (lf 12684992653) (lf 53332555817045) (lf 3309867)) (node (lf 11745239183) (lf 101167352037526) (lf 6913040483) (lf 3342703)) (node (lf 100615582834823) (lf 6912925767) (lf 132507192058063) (lf 126459138850916)) (node (lf 55528894341157) (lf 7583965261) (lf 140754602934462) (lf 55528894341157))) (node (node (lf 13221601413) (lf 16040452263) (lf 15101305045) (lf 3244351)) (node (lf 1543675923) (lf 8254906427) (lf 61029808136231) (lf 125354526933016)) (node (lf 13745371906056) (lf 4698177544) (lf 62129789599792) (lf 13745371906056)) (node (lf 30239321546759) (lf 5839167571) (lf 3293443) (lf 30239321546759))) (node (node (lf 22541129293831) (lf 132503030849681) (lf 12913288357932669026382) (lf 3244363)) (node (lf 46732801122309) (lf 1564735) (lf 131957033566376) (lf 116560447045686)) (node (lf 990879889287708812) (lf 6241755149) (lf 1876181) (lf 990879889287708812)) (node (lf 819750800968704134) (lf 990910679573102740) (lf 3326229) (lf 819750800968704134))) (node (node (lf 92919001325703) (lf 32988906012708) (lf 17114587343) (lf 3293535)) (node (lf 30238247673875) (lf 5704884293) (lf 139104396091565) (lf 123159530176596)) (node (lf 1319057) (lf 7449731087) (lf 68727664902204) (lf 1319057)) (node (lf 8560118009301034107016) (lf 123709622509721) (lf 3326241) (lf 8560118009301034107016)))) (node (node (node (lf 1409359877) (lf 3288719399) (lf 68725987057749) (lf 3244337)) (node (lf 1187857) (lf 101717107875993) (lf 59930162520101) (lf 3309947)) (node (lf 14429642899) (lf 56630687883271) (lf 140203773452495) (lf 138553901154406)) (node (lf 10773348927599370608644) (lf 6510223377) (lf 141304359002337) (lf 10773348927599370608644))) (node (node (lf 4764803079) (lf 8781505959783715618958) (lf 14832804045) (lf 3350935)) (node (lf 3422740499) (lf 104466222637210) (lf 60480052314150) (lf 139648178307096)) (node (lf 7969714099905612644488) (lf 745549) (lf 8892402629997261095088) (lf 7969714099905612644488)) (node (lf 56628003266567) (lf 5839151123) (lf 3178761) (lf 56628003266567))) (node (node (lf 2751537159) (lf 132503030800529) (lf 123710025162959) (lf 3178833)) (node (lf 10268876947) (lf 1432213954964701238) (lf 62129722662957) (lf 126456051843126)) (node (lf 12819062935) (lf 13758931085) (lf 8389615707) (lf 12819062935)) (node (lf 26940786663433) (lf 52232641372183) (lf 3277079) (lf 26940786663433))) (node (node (lf 92919001391241) (lf 846777897163456660) (lf 53332689952801) (lf 3228003)) (node (lf 47832447000599) (lf 5704818693) (lf 1957999) (lf 139652204838996)) (node (lf 15100813457) (lf 14027448463) (lf 1153060608667254972) (lf 15100813457)) (node (lf 163831125229612) (lf 123159866687640) (lf 3309861) (lf 163831125229612)))) (node (node (node (lf 4630618117) (lf 3154436111) (lf 12839492374438441861196) (lf 3162419)) (node (lf 2951695233922430500872) (lf 101717040758936) (lf 59380406698020) (lf 126453501706256)) (node (lf 14429905047) (lf 127008023044231) (lf 1144045712428351662) (lf 139654889193596)) (node (lf 99517145063557) (lf 132506252353743) (lf 141304291786976) (lf 99517145063557))) (node (node (lf 2582715319200744800263) (lf 62125695688721) (lf 53332690034775) (lf 3342661)) (node (lf 84672462880915) (lf 1423171021246464044) (lf 1071984270166769830) (lf 138549740404776)) (node (lf 7969822190145161560200) (lf 14631420108) (lf 1007667) (lf 7969822190145161560200)) (node (lf 10847144912193109417990) (lf 51132995625029) (lf 3293453) (lf 10847144912193109417990))) (node (node (lf 2751537157) (lf 3959873587) (lf 15101321423) (lf 3277139)) (node (lf 14295408787) (lf 12819325111) (lf 68726792429613) (lf 1753174)) (node (lf 999903581619568782) (lf 5436465223) (lf 8255135803) (lf 999903581619568782)) (node (lf 26391030841352) (lf 51682885550102) (lf 3195163) (lf 26391030841352))) (node (node (lf 11611021453) (lf 34638307581975) (lf 53332622934048) (lf 3244397)) (node (lf 10256777027746147745798) (lf 11953940565911115702276) (lf 69826572574799) (lf 131955757547606)) (node (lf 123705863905425) (lf 16040845519) (lf 69826438225983) (lf 123705863905425)) (node (lf 1417261) (lf 6241869907) (lf 3227943) (lf 1417261)))) (node (node (node (lf 2508919334607006007301) (lf 4058562945784431820814) (lf 15101305051) (lf 3277117)) (node (lf 7674566190327676371080) (lf 4094124059) (lf 1892455) (lf 1245208)) (node (lf 13745439023113) (lf 5436399625) (lf 62129722499121) (lf 13745439023113)) (node (lf 1368103) (lf 123709085556881) (lf 3195139) (lf 1368103))) (node (node (lf 13355901063) (lf 11215841098488869093392) (lf 69825498701903) (lf 3293511)) (node (lf 46732801122323) (lf 12685058221) (lf 128108608659625) (lf 125356405981236)) (node (lf 1532059) (lf 7315529805) (lf 67076786634802) (lf 1532059)) (node (lf 127005875314855) (lf 50583239802948) (lf 3195157) (lf 127005875314855))) (node (node (lf 2751668233) (lf 1482805) (lf 17114587355) (lf 3293533)) (node (lf 117108257235077) (lf 140200551833775) (lf 139104396091621) (lf 1966192)) (node (lf 158331889188880) (lf 7449731143) (lf 68727732019261) (lf 158331889188880)) (node (lf 6789194545579406164104) (lf 118761685827734) (lf 3178785) (lf 6789194545579406164104))) (node (node (lf 13758734477) (lf 34088551759894) (lf 8302034753247350751392) (lf 3211631)) (node (lf 118207768879251) (lf 1630279) (lf 13503521126143398363182) (lf 126458870415456)) (node (lf 29139809902597) (lf 6510223439) (lf 69826371108926) (lf 29139809902597)) (node (lf 4094009381) (lf 8255168603) (lf 3162411) (lf 4094009381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4238cc30707a1 0x9ba38dc30d0876 0x676070819d057e 0x1c76070819704dd) (w 0xf4a38fc54d0af9 0x14d41df4721874e 0x14d42be47238aca 0x1c9e06282688e4b)) (q (w 0xc1c1eb472984a2 0x161411382888e57 0xaf416181f505be 0x68413c472d8ade) (w 0x180c0c681ef0596 0x16842ce85a30bd2 0x492397c0070b36 0x14f41e9473181de))) (q (q (w 0x1cd6128827a8e67 0xf7239bc3a70781 0x15342b44739820a 0x3ec080800a8e77) (w 0x17e634185f88e7b 0x1aca39fc16d0269 0x121c25447418522 0x1d162a186e08e87)) (q (w 0x1a3432247478daa 0x1d2e17181f48e93 0xa023a6c16d0db1 0x14e424c474f85c2) (w 0x1d4e17082848ea3 0x1d56359828f0d89 0x1d4c36247578d3e 0x15342bc47598dc6)))) (q (q (q (w 0x1d76128826a8eb7 0x15e23afc45307b9 0x1d8e1e887618a6a 0x15ea3b2c7410d3d) (w 0x1a342eb47678a9a 0x1da62e580f68baf 0x1d723b5c1650259 0x9e23b6c011001e)) (q (w 0x54a10bc21b042e 0x137c2b7476f82ca 0x16a62d485d089bf 0x192a2e8c7410d75) (w 0x7bc19986070cd2 0xd841b387628e83 0x7bc2d6860886cf 0x1d8e0de82808c13))) (q (q (w 0x12623b8c3a70785 0x119439c47738a76 0x173634485cc8eeb 0x2a2e9c5ad0ba5) (w 0x4f405b4777827a 0xb640fa477981ae 0x1dee243849885b3 0xf6a3bec4c90add)) (q (w 0x154c2be477f88a6 0x1e0e29e83c28f03 0x15fa303c60703dd 0x13c4254478589e2) (w 0x92c2984787890e 0x4140ac453189ce 0x1e2e067800a8f13 0x14f4134478d81b2))))) (q (q (q (q (w 0xccc3a4867e8f1f 0x1a242d0479189fe 0x1e5600386030f27 0xccc00387930c8d) (w 0x1e5e12882668f27 0xf423ccc533092d 0x108c201479b887a 0x94413c479d8282)) (q (w 0xaf416181f48f3f 0xb0e2d685aa857b 0xefc2d5c5390929 0x1e860c081d28b5b) (w 0x15923d1c3a707a1 0x14e41e147a58a9a 0x1ea60c084988f4f 0x11ea3d5c2ed0db5))) (q (q (w 0x3bc1eb47ad871a 0x1ec617683be8f5f 0x16862d185a1000d 0x168e135853d0781) (w 0xc9a3d9c13f02a9 0xbb436647b580be 0x1ee61a185648f6f 0x15ea3ddc1bb03e9)) (q (w 0xe3419447bd858e 0x1d723e0c05f0f7f 0x1e540f747c3818a 0x1f1629b82688f2b) (w 0x9e2301c60303dd 0x14d42b247c78a76 0x14cc24a47c98782 0x1f360ad812a8f97)))) (q (q (q (w 0x7d2323c6470665 0x15a215dc2bf0576 0x1f461df87cf8a6a 0x100a3e9c2ed0645) (w 0x1f5e22f87d58282 0x9aa3ecc78304d5 0x1d40a547db818a 0x1f7e29b857c8fbb)) (q (w 0x1a3f0c40d077d 0xf5a2cdc59d0b36 0x3ac094459d81ca 0x1f96128827c8fc7) (w 0x9f23f3c0450251 0x14f41ea47e98a7a 0x1fb626585648fd7 0x4aa3f7c2e10b15))) (q (q (w 0x6040ea47f18182 0x1fd609e81488fe7 0x15a23fbc0770141 0x1a2c2ea47f98a6e) (w 0x1fee02f87f28bab 0x1aca3fec2db0b15 0x200636287ff837e 0xca20a8c13d02a1)) (q (w 0x1eac1df4803808a 0x134c15a8566900b 0xccc3a48662900f 0xb12224c4490e93) (w 0xb941e342ad855a 0x9ac29d84969013 0x203602f81d69017 0xf54407c5390951)))))) (q (q (q (q (q (w 0x204e1c883289023 0x15e240ac0870145 0x1dc0a5481789e2 0x206e22783d89033) (w 0xf0a40ec11107bd 0xf0a40fc2ed0ea2 0x121c25548218f56 0x1d6607287589047)) (q (w 0x1452412c17904dd 0x13f43a0482786e6 0x14e4256482989f6 0x20b618f85269057) (w 0x1212417c4530909 0x159a242c397089e 0x132c24d48318996 0x4d401081309067))) (q (q (w 0x20d620283c68043 0x17441bc3910655 0x20ee0e182829073 0x20f624383070959) (w 0xaba41fc82b07a9 0xf8c1ee42af827e 0x209605c88249083 0x20ae183882b07a1)) (q (w 0x210e37584f10dd1 0x1d6a422c30707a9 0x12ec262484789e2 0xb0e1618006898b) (w 0x14a2424c05d0655 0xb7c16c484b8722 0xa14111828685b3 0x213622883dc85bf)))) (q (q (q (w 0x562427c4f10a45 0x89616e8281044a 0x12b2428c2d90509 0xc1c1934853890e) (w 0x215e11e86de90ab 0x40c3a948598d26 0x1ff43a5858690b7 0xb6c2c3485d8a0a)) (q (w 0xbb4385485f83ea 0x218e146885a90c3 0xd9a3acc0ef0eb1 0x243c643678886) (w 0x169e2d380068013 0x1a2cfc59f000d 0x17fc0f740078b4a 0x17fe30081ee8b4b))) (q (q (w 0x9720f7c60503dd 0x185c12e46018c32 0x1816321833284bb 0xcca30bc6450665) (w 0x192c19946198c92 0xcce32683328c87 0xeca322c6550765 0x194c1d946498cae)) (q (w 0x192e33784888767 0x1222326c6730911 0x19b424446538ce2 0x195634885588913) (w 0x17222acc68f0ab1 0x1a2c2f945c98d16 0x18e634586388be7 0x169232bc68b0cf9))))) (q (q (q (q (w 0x1a2c12e45a58d16 0x1816345860484bb 0x12221d9c68b0765 0x1a342d944898d16) (w 0x16fe34685be8b67 0x167a2f5c68d0bd5 0x1a342ff459f8d1a 0x185e34686168bff)) (q (w 0x17b22e0c6890b81 0x1a242fb45ed8d12 0x18ce34486328bef 0x191231ec6890c79) (w 0x1a2432546458d12 0x16d634185b48c97 0x1a308c6830c21 0x1a0c0f740078d06))) (q (q (w 0x1866341861883df 0x16ea2dbc6690b6d 0x19a42e245bb8cd2 0x179633485e48b8b) (w 0x18fa31ac6690c69 0x19a432f463f8cd2 0x199e33486668cbf 0x190a2d3c6690b4d)) (q (w 0x18bc31646438cd2 0x17c631785f08c5b 0x17f22eec62f0bb9 0x18bc2e345fd8c5e) (w 0x188e31786228b8f 0x18522f3c62f0bcd 0x14ec13546158c5e 0x19a60c0880a8c5f)))) (q (q (q (w 0x3f608380fd0015 0x99a336c1810935 0x1e52337c1810ee6 0x9a40bf825504a6) (w 0x6fc25c467184da 0x19f612882688ce7 0xebc341c3090b41 0x1c32344c3d307ae)) (q (w 0x604133468b85da 0x1a3e41885370d1b 0x1a4624b85330ac9 0x202e1d583a90f25) (w 0x11ea432c38d0655 0x5e424c48678716 0xefc05c853904de 0x1e0c1344869878a))) (q (q (w 0x1f163e285688f07 0x21ae0d281ab0f29 0x4aa436c0e70b41 0x10e43c0486f80be) (w 0xe0c1c5833290e3 0x2b6056813890e7 0x9fa43ac4cd0a41 0x208a43bc127039e)) (q (w 0x173c07c48798352 0x95c3ca487b800e 0x21fe40583c090fb 0x1e72440c6530a7d) (w 0x43c05b479d88ba 0x9ea441c0d5027a 0x1372442c3c1023a 0xb0a443c6430cf2))))))) (q (q (q (q (q (q (w 0x4a406180bd01d6 0x2f409248898256 0x12c161488b81ce 0x222e445888900a6) (w 0x39c446c25904f5 0x2246246853e911f 0xefa449c1390551 0x10e423b4895880e)) (q (w 0x6dc0e94897880e 0x226e23285869133 0xb4a44ec4050ef9 0x14fa167c2cf03da) (w 0x14f413d42d38922 0x228640583c2913f 0x1062433c40d10cd 0x228e1fa86050cb2))) (q (q (w 0x762452c1670d25 0x124c29448a780be 0x22ae29b82789153 0x22b602f82ed0655) (w 0x21f2457c1a704f9 0x9fc13d80c3034e 0x148243bc88f10ee 0xd8c290487d8992)) (q (w 0x21b6075886c9163 0x33409348b384fa 0x60c459827304b2 0x4a2139c5c103aa) (w 0x13c429048b580be 0x22e62658494916f 0x20c245dc40f08f5 0x186c15b48bd8a9a)))) (q (q (q (w 0xa84460c5a5117f 0x103c461c56d0aca 0x103c34848c58996 0x2f42d048c78996) (w 0xf0430181a70186 0x14dc29a855104fa 0x15a414d88c09193 0x9e243bc8771192)) (q (w 0x7440e5860304e6 0x14dc2998551092e 0x1b6c46286d484e7 0x97c11a823b0dc2) (w 0x181445f48c58a8a 0xe0c1c5854f0542 0x5f4294856d0aca 0xe0e20788c70996))) (q (q (w 0x232616881ef0c51 0xe3429348cb8536 0x233e20787ac919b 0x97c37083830db5) (w 0xe0e2a288c50daa 0xbf61a7802705f9 0x1cec2b4854f0891 0x181c14d857a918b)) (q (w 0xe0a468c6430892 0x95c29f43838a96 0x23562a8856891a7 0x15ea46bc5a70bdd) (w 0x15fa46cc2110426 0x221246dc2110426 0x752442c5370a6a 0x237602581290062))))) (q (q (q (q (w 0x237e302867509b5 0x1b52470c3a90f61 0x22ac46c48e38a96 0x182a455c211041e) (w 0x239e12088e58b4a 0x193a474c01b0935 0x7f426d464f8c0a 0x166c2de80cc91d7)) (q (w 0x23be2c6858291db 0x161a478c2e10b0d 0x151437048f38b1a 0x23de30a833291eb) (w 0x23640fd84d50482 0x1cec21c843f0aca 0x83c13f48f98a9a 0x21de43b88fb8422))) (q (q (w 0x754306820f0481 0xf1417a84930b3e 0x48408e80e701d6 0x230a43bc1fd10ee) (w 0x15940fd88850422 0x22b243bc8770ada 0x45c1f0488588de 0xca436282ff1187)) (q (w 0x7c2d048fd80be 0x123c090811d01d6 0x14fc13d8071091a 0x1834307829d0b66) (w 0x232c12088e7111e 0x60c0ea401f83fa 0x187c09080eb000e 0x83c15b888f04fe)))) (q (q (q (w 0xff400f81ed0422 0x135422488c50a9e 0x84413c407183fa 0x14dc13981cb0b67) (w 0x15b42b2869103f6 0x232c44783b284e7 0x182c2a88569003e 0x13540fe824111ce)) (q (w 0xadc2d0861c803f 0x14dc0ea85690306 0x9fc13c812101d6 0x7b4108820f111e) (w 0x7f40388331003e 0x221447c88fd04e6 0x10d412f815d08de 0x123c25684fe803f))) (q (q (w 0x2374018803311a2 0x4ac09480bd01f2 0x7ec46c88f900b2 0x1a1430c85cf0e76) (w 0x159426a84390c86 0x222c23d83590a9a 0x10e423d83590666 0x1c62a6856509aa)) (q (w 0x173c07c80010199 0x29c30286190b7a 0x23e402c812b0252 0x10e423d835904be) (w 0x1c42a6856509aa 0x2216243853e84e7 0x1d04468825709fe 0x186432486430d0a)))))) (q (q (q (q (q (w 0x1640958129014e 0x1354038827311f2 0x10e42b288d903f6 0xd641c1854d0e76) (w 0x7ec2b6407188f6 0x1122445c4d704e7 0x231623d835911c2 0x234626a82f30b59)) (q (w 0x21e418848c5918a 0x417880f90f6a 0x4ac09480a7019a 0x18e432b850100be) (w 0x183430585bf0b92 0x11ec1ac888b0482 0x21ec01987b4819b 0x75405381830926))) (q (q (w 0x1ed22dfc12b0252 0x21e416186410622 0x39c0c1849301d6 0x17c09481d50b7e) (w 0xd64224854f0aca 0x1f2c2b245bf88f6 0x16fa32bc4d50676 0x97c0668213041e)) (q (w 0x33600f847b0cae 0x3322dfc6350c25 0x11ec03888c5071e 0x7e47a8383003e) (w 0x1c7c46d829b11cd 0x119437140718e76 0x21e608b83dc819b 0x231636283f108ca)))) (q (q (q (w 0x11a446ec11b0dc6 0x57412f8877076a 0x11dc0ae807111c6 0xe0c47a888b003e) (w 0x1c601984ac803f 0x4aa1c1c5050e1d 0x125a43bc0530186 0xd8c254488b890e)) (q (w 0x1c247cc35d11c3 0xb8444d40718062 0x23fe37186c511fb 0x1c5a475c33f11d5) (w 0xb1c13c490188ca 0x241624384949207 0x237a474c18311d1 0xd1424d4907868a))) (q (q (w 0x2f420c49098682 0x191c30c85a10cba 0x2436166857a9217 0xee41fb80ab0765) (w 0x2446304867a921f 0x1b7a489c5550af9 0x1b8437189158b1a 0x24661a28494922f)) (q (w 0xca248dc48700e1 0x135c24d491d80be 0x11e41ad8578923f 0x7ec2b34921887e) (w 0x103c471492389ae 0x1574247853e924b 0x1f2e3e58566924f 0x23b2494c37f0651))))) (q (q (q (q (w 0x158c24d48ed814e 0x135c3cc89229257 0x7c49288f49247 0x249602587e2803f) (w 0x75200fc01f0db5 0x7f4139492d8032 0x162c282859884e7 0x14c0ec492f8b0e)) (q (w 0xc447649318306 0x17c0eb81290256 0x23b600f825f1262 0x23b4498c40f11e9) (w 0x11c445688e291db 0xcfc2d648ed91da 0x1a0427f49338676 0xdfc01a8792926b))) (q (q (w 0xc9c1d483ab1266 0x17c0eb83bf115a 0x17c0ec818305da 0x7e476801f11c6) (w 0xdea471c5550af5 0x2241cd85070626 0x7c36d48ed88c6 0x190c33c84d8803f)) (q (w 0x13fa49cc203126f 0x139c105493b8d0e 0x24fe2a78568927b 0x1b5a4a0c1c30969) (w 0x18a416a401f803e 0x250e1d483be85ab 0xc9a16bc2d703e9 0xbfc1ed494585e2)))) (q (q (q (w 0x2824a4c0e5128f 0xb9419340a180ea 0x253617185869297 0x253e21f84390c85) (w 0x254621f84390c8d 0xcda44ac3a91129 0x1d4a231c45d08c6 0x140c2914953822e)) (q (w 0x255e265852892ab 0xf824acc38f08f1 0x2576072895b85fe 0x21a643482b10fa1) (w 0x257e20784cb0b59 0x52a4b0c54f0ac9 0xb7441d496380f2 0x25961b685149077))) (q (q (w 0xdfc191835d08f1 0x25a6026812892cf 0x25ae17484d50929 0x9f24b6c6350cf1) (w 0x169c436896f8362 0x12a24b8c6070c06 0x2a4b9c35b06ae 0x28c052808500ea)) (q (w 0x25de33f850092eb 0xf624bcc1b90505 0x30c1e2497b88b6 0x13bc255497d85ea) (w 0x25fe2b485330b16 0x2606212841b066d 0x260e00385cf01e9 0x148a4acc15d12b1)))))))) (q (q (q (q (q (q (q (w 0xbb443449858996 0xbb426587ca90d3 0x26261768326930f 0xec18c498b860e) (w 0xf9c082875e931b 0x263e08583dc8ebf 0xc624c8c38d08f1 0x12a24c9c3dd06e2)) (q (w 0xc8a4cac4f30606 0xe409b4997860e 0x200c09649998262 0xe34239499b81ca) (w 0x364034812c933b 0x267e06283c080d3 0x237a4d0c4f70af1 0x3b416149a38402))) (q (q (w 0xccc34489a581d2 0xd9c1b449a78c8e 0x26a627b830106cf 0x20da4d5c5ed0c8d) (w 0x16c40949ad80b6 0x26be08c83de9027 0xf024d8c2ed0789 0xf524d9c3f507fa)) (q (w 0x8b40ac49b581de 0x66413749b78b12 0x14142c149b98522 0x1dd61f287749377) (w 0x115628584550b11 0x26f60978045064d 0xdc61ee837107bd 0x26fe0b5806f0259)))) (q (q (q (w 0xfe1ec803f07b9 0x4ba4e0c05b0251 0xc541f049c381ba 0x59408089c2862b) (w 0x271627887669387 0x271e07f80d1016d 0x27261d080790149 0x12724e5c5c10c39)) (q (w 0x41409749cd82f2 0x274618c83d8939f 0xf724e9c40f077d 0x5cc098445d88ba) (w 0x275e170828893ab 0x140226fc59309bd 0x6fc14349d98432 0x2776085873e93b7))) (q (q (w 0xaba4efc73304f9 0xabe0fa82bb05b6 0x7924f0c0d90015 0xf524f1c1bb048a) (w 0xfd419949e5874e 0xb2c3a049e7868a 0x8640d949e98592 0x11e24f5c4a9095a)) (q (w 0xb0a4f6c3290242 0x1f424f7c0bf018e 0xb642c247d1881e 0x3bc399827a93e3) (w 0x27ce15581f48e67 0x159c00c82c313cd 0x27d6133856904d2 0x4c24fbc2b50ad1))))) (q (q (q (q (w 0xc6c23949f987d6 0x260a4fec3d113f7 0x9b41288255003a 0x19ca4ffc3bd04d2) (w 0x22bc0c64673897e 0x180c2d385ed01e6 0x8042b64a018c0e 0x8b41bc85129407)) (q (w 0xad45018266845b 0x9f401a83d48a27 0x153c29f4a0381e6 0x1d863b083d2940b) (w 0xc8a2c2c5050b09 0x18643244a078686 0x153421e85789413 0x41c033812c9417))) (q (q (w 0xd4410484ec941b 0xd46081812c8413 0x14fa276c0b91011 0x44c0ac48098aa6) (w 0x2276158889c941f 0x27c2401c2ff1005 0xbf24f8c4e70a0a 0x28460a583c70a8e)) (q (w 0x161228fc51f11d5 0x13044f145858b1a 0x278e1478a0c91d7 0x248a468c41311a1) (w 0x59c4ba492383f2 0x26a622189a892eb 0x195a499c33d1265 0xe044d44657867a)))) (q (q (q (w 0x28360c0875c9353 0x284e203840d0665 0x1b1250ac4870f51 0x22743364a17822e) (w 0x52a44ec66f0f62 0x1e52104c56f0412 0x84414d80a700e2 0x9f40e9826b04ce)) (q (w 0x28660d482510f3e 0x28640e981fb04cd 0x9aa50cc1a904a2 0x7541288a19001e) (w 0x286e326853e9433 0x75250ec18904d5 0x160a50fc1ab0096 0x6a413e4a218b1e))) (q (q (w 0x28961be83289447 0x1ec41e189ef1425 0xebc07483d4944f 0xfb42404a29860e) (w 0xa6c14e82789457 0x1f1e3e384aa945b 0x12a2517c2130422 0x28ce2438a31860e)) (q (w 0x12ba51ac0ef024d 0xc2427883d50062 0xccc32182c30ca6 0xf0251bc5391352) (w 0xc343c94a398a72 0x28ee39083d101d2 0x28f630b8663088d 0x14e417484cd0929)))))) (q (q (q (q (q (w 0x3c412c827c947f 0x104c3dc83be9483 0x166c2de80c89487 0x291e14889f8948b) (w 0x4c2524c1f9031d 0x277a068c0ff01a2 0x144425b4a4b81de 0x293e288858a949b)) (q (w 0x20c2080c1010259 0x103c23947998f32 0x3c40798a4494a3 0x11441f04a5381de) (w 0xe74215848294ab 0xfdc1fe8472873b 0x83c10c852694af 0x268629a89a094b3))) (q (q (w 0x148429381fd110d 0x19261fe864894b7 0x524114820713e5 0x81e0aa876f028e) (w 0x9ec13c803101ed 0xe401d83da8453 0x154c22085788edf 0x54e0b7815293e7)) (q (w 0x297622084430e81 0xcda393c2530e4d 0x23c21cfc39f0732 0xcf423b4a5f8b1e) (w 0xdfc3a04a6188f2 0x1aa4037869694c7 0x169c2fd81b48d2f 0x6fc25f84b494cb)))) (q (q (q (w 0x235e46b818c94cf 0x6ce30185f70365 0x29a62188423066d 0x29ae0d682cb0f3d) (w 0x1052536c18104d5 0xfec537c6050cb2 0x9a400c88d687f7 0xd642904a7184ce)) (q (w 0x126a539c4f70af2 0x29d617683c304ca 0xc240d784fd095d 0xccc32389ef0c96) (w 0xc041e841af8e82 0x27bc3264a778886 0xb5253cc3070612 0x61c13342d583de))) (q (q (w 0x70418b84b894f7 0x29fe0538a4494fb 0x2a0621d84370c8d 0x1e4a541c21309fd) (w 0x3bc13d4a8585ce 0x103c1e04a8784a2 0x2a2e21e871e9513 0x762546c4bd0969)) (q (w 0x17c51a4a8f8302 0x2a4e08582869523 0x9e254ac4a304f1 0x6a40eb4a978352) (w 0x2a5e1288a969533 0x49a54dc0cf0261 0x2a7e0728a9d818a 0x181a550c4d30e81))))) (q (q (q (q (w 0x1640eb4aa38566 0xa2417f859c954b 0x9f429e89b48b3b 0x14fa554c0ef154f) (w 0x192c29f4aab875e 0x2abe07883d2955b 0xf52558c80b077d 0x109c2414ab39306)) (q (w 0x17d40ff85fe956b 0x2ae613283c4956f 0x2aee18189730645 0x62a55ec0e51089) (w 0x80c24b4abf8032 0x9544354ac183fe 0xb0c3204ac384a6 0x1da62cf8768958b))) (q (q (w 0x20fe18780f3107d 0x1592563c5ed0c05 0x4ba564c54f0816 0x260a4c6c3df131a) (w 0x18243434acb817e 0x1d02567c501159b 0x6044454ad189ea 0x15342b34ad38996)) (q (w 0xc1c4f683d695ab 0x169c2fd49ed871a 0x10244144ad793d6 0x2b6e21e847295b3) (w 0x3143c14add871a 0xf601e831895bf 0x25c2570c2ed0785 0x1eba571c0c10176)))) (q (q (q (w 0x102423947af887a 0x2b9e073812495cb 0x1e4a434c40f10d1 0xbbc43f4ae98176) (w 0x94c133487f85ce 0x10fc27d857895d7 0x314176878295db 0x114c1f1847e95df)) (q (w 0x2bce491879495e3 0x250a578c42715e1 0x2bd617689438816 0xc1c1d6844107a1) (w 0x2be612a887a95ef 0x1de2327c64f0729 0x2f40934779821a 0x126257ec0e915f7))) (q (q (w 0x214a57fc18305ea 0x11ea580c1ab061e 0x2c0e1c2832b0682 0x58a582c86d0249) (w 0x179c0b14b078bca 0x72c4454b098666 0xacc39348239046 0x2c3612c853e9617)) (q (w 0xcaa587c4130ac9 0x8540eb4b1180be 0x180c0d385a09627 0x2c5e0778720962b) (w 0x2c662a783f50ac9 0x2c6e390811d0e6d 0x2c762a882b30acd 0xa1258fc2b10add))))))) (q (q (q (q (q (q (w 0x7ec3a04b218516 0x121c17688b89647 0x149c0fe8520964b 0x186432e8416964f) (w 0x25a607689688cbb 0xc8a594c3090651 0xd0432e4b2b85d2 0x2cbe206847a965b)) (q (w 0x17d209dc2a50275 0x134453742a58bfe 0x159419e85209663 0xd741914b3389a2) (w 0x2cde1728b3586b2 0x6d259cc1171081 0xe9c52142a5854a 0x2cf61c88a589677))) (q (q (w 0xf1a012c025078d 0x7e41334b3f884e 0x291e06d8a469683 0x12aa5a1c2ed0cdd) (w 0x13c440b8b458a66 0x169430d82b8968f 0x298e2048a629693 0x11ea5a5c40f0f61)) (q (w 0x149a5a6c411070a 0x3cc2d04b4f843a 0x20fe0d8883e96a3 0x2d4e10a821d0955) (w 0x2d5611480070b9d 0x1ea25abc0451295 0x18be0c082ed0c5e 0x14a25acc2ef0789)))) (q (q (q (w 0x121c50c4b5b8406 0xbb43a84a198302 0x2d7606385a08ea3 0x2d7e02580ed024d) (w 0x149a5b0c03503ad 0x29fa5b1c36306b2 0x1c841e88b658066 0x60c0ec4b67874e)) (q (w 0x116452f4183801e 0x2da600e81d894bf 0x161a5b5c1a70b3d 0xc3c1ea4b6d8b1e) (w 0xefa5b7c9a50586 0x14fa5b8c2f31232 0xc344704b7387f2 0xd7c3ad48e19476))) (q (q (w 0x168447086469477 0x198420b48e1874e 0xf541e889a51366 0xe9c1e083c30682) (w 0x2dde198841696eb 0x262a5bcc3a715c1 0x12c5b0498b80be 0x2d864d282c307aa)) (q (w 0x116417085910b11 0x14cc2bd4b7b8a0a 0x1a1c1998a8316e2 0x14ec5b8861696fb) (w 0x155427f82a90cfe 0x1774304813911c6 0x102c49f4b7d96fa 0x2df65be8a3c96ff))))) (q (q (q (q (w 0xc2449983f51215 0x30c1d388ad0f62 0x2bd4199490b86ba 0x135c2b34b818586) (w 0x2e1617983be9707 0x22b448589331701 0x22b605e80c306ba 0x2c4a485c57d0dc5)) (q (w 0x297c371493391b6 0x18025c3c6d90d8a 0x83c0db4b898546 0xcda5c5c1d503b2) (w 0x2e360a587d700f2 0x10ae20f842b066d 0x2e3420284750db2 0x22944eb81c30576))) (q (q (w 0x1b1436e86930dc6 0xd7c1b080950eb6 0x2e04039835506ae 0x5f42a286e111a2) (w 0x166c2fa85b11716 0x30c08e811f0b3e 0x3b44c58b790172 0x1c841e880e501d2)) (q (w 0x11b45844361874e 0xf54092805906ba 0x26cc47080e915fa 0x2bfc58083610782) (w 0x11d61d3848716e2 0xa745c38b7f0dc1 0xffc220853f0c02 0x2f447085a7086e)))) (q (q (q (w 0x2c0457f8b7108ea 0xd8412f83a7090e 0x16c61ae860488eb 0x26cc20b8b750cb2) (w 0xe9c1e083c30682 0x4944d28a128c03 0xe9c1e0846d0876 0x262e01a81d491c3)) (q (w 0x2bf6076804b07aa 0xf542fa811f1715 0xe9c57e88ad0b3e 0x22fa580c0bd0186) (w 0x15ac29f829d04ba 0xffc1df84930922 0x1e9422348bf87ea 0x159a584c3bd0926))) (q (q (w 0x238c5c4829b124e 0x236411e860709fe 0x111c0be854d02c6 0x7440948b09077e) (w 0x26945b086650cfe 0x186430b86430bce 0x22fc46880c30666 0x2de405e8b0102fa)) (q (w 0x2472332c3a704be 0x1996332835d06b2 0x10f437182e1125d 0x1514370866508d2) (w 0x11d421a86c50dba 0x1894168436186c2 0x8445b885ff14ba 0x14ec12b81d702fa)))))) (q (q (q (q (q (w 0x280c0258afd04fe 0x26d45bc88ad034e 0xd840778721074e 0x27a45608b8286c3) (w 0xd8435944758882 0x19962a8856686c3 0x63c0eb81e9036d 0x2e2a456cb8b1492)) (q (w 0xd6419948bf8bfa 0x2bf61e789a5123a 0x22b22acc5590a7d 0x167c2d385f50bde) (w 0x2c2617383329603 0xd845b0c5490db5 0x75452481d686c3 0xf5418e81269493))) (q (q (w 0x11b4009812a96e3 0xe9c1e183c111c2 0xe9c5b883c291c3 0xadc0f482d096e3) (w 0x167c2d386250c42 0x2e062b1826c96eb 0x1b6c5c1c5410dc1 0x2e2420589a69713)) (q (w 0xd041e88b790602 0x2e361d383c10786 0x2d2230fc1ef0c3d 0xb1c4854b8f83f6) (w 0x1f6c140874f0a6e 0x7540cf86bb0d8a 0xf0c5c68013003a 0x1c8407780e5074e)))) (q (q (q (w 0x242e06286ba8503 0x46c1b082990502 0x2e362538b8a8503 0x2e463ad835f0e81) (w 0x2e4e06182ef0785 0xd044d98afd16e1 0xa041d383c10786 0x153459d83328503)) (q (w 0x242a57ec4410886 0x2e4a140c28106c2 0x2e2a140c281074e 0x17fc1b185f50952) (w 0x7540ec820f0e82 0x242e14086b286c3 0x1d6c38f821d1721 0xccc31682cc9723))) (q (q (w 0x1a725c9c35f043a 0x16445154b9594be 0x2e6612b8606972f 0x191c2f485f71159) (w 0x9d45244b9b8c0a 0x17f445642758a7e 0x22b6244864d0bd2 0x22b429f83f91735)) (q (w 0x9d2057cb01015e 0xccc32685ef07f2 0x2bc07882c30b4e 0xe9c180831d060e) (w 0x1c8417780330682 0x1aea057c3a707a2 0xc043c9427596c2 0x2bc1e148ad85de))))) (q (q (q (q (w 0x2be5bc83a70782 0x292618681a50e81 0x2da2580c2a10a7d 0xc740ea4b698026) (w 0x24b6007892c96f3 0x2e6e007801903b1 0x2e325cec55b11e9 0x190c0ea85fb04ee)) (q (w 0x2d9c1af800f0032 0x104c205875b0e3e 0x2bc4858b9d0dc2 0x1c841d383d10066) (w 0x120c1be832a8bf7 0x18c0214b8d8db2 0x164442b8693010a 0x4f40cf800b171a))) (q (q (w 0x645cd820703aa 0x11645b3800d001e 0x1b6434f86e302da 0x3941de84050172) (w 0x1c841d383d105fe 0x2bc48585fb10af 0x2e762fa8b8a8bf7 0x14822fdc25f0bf5)) (q (w 0x260a5cfc35706be 0x1c841d383d10066 0x2e8e11986029743 0xefc1e8801b16c9) (w 0x242c5b2c3a70e42 0x17ec12f8ba5815e 0x2b2e0638aca8bf7 0x1aea5d3c90b0d3d)))) (q (q (q (w 0x7ec1364ba98bf6 0x154c1994bab82f6 0x2eb62bf857d06be 0xb5a5d7c1fd03b1) (w 0xb7614282d785ba 0x6045d8c5410db5 0x2ece5d0825504d6 0x1cbc45682c90f01)) (q (w 0x3c43ae818102f6 0x1c841e8803304a2 0xe9c1e083c30682 0x2e2a5d9cbb30f03) (w 0x180c36f85f7102e 0xac40fd820f09be 0x1b6436d853704a6 0x9ac13681d903aa))) (q (q (w 0x5fc17a80130eba 0xf041e184051766 0x1c841d383d10066 0x19bc10182b889bf) (w 0x29e44044bb38936 0xe9c17682e7115a 0x147c0ec4bb5817e 0x14fc53c81810936)) (q (w 0xcac19e841707f2 0x4b40228bb5077e 0x198405c83a70e9a 0x94414989ef0cf6) (w 0xcc07285fb04e2 0x2ea439083a707a2 0x2ea426f8acb0bf7 0xf44019890b174e))))))))) (q (q (q (q (q (q (q (q (w 0x137e2ad8721074e 0x1e063ae817f0f01 0x2ede18e83071715 0x22725dcc0c71305) (w 0xb24489489d85da 0x9440bd872e9227 0xacc5c8472f8302 0x95413486e10816)) (q (w 0xf440bf817b1742 0xe9c1e083c30682 0x102c15a8b909777 0x9ac13682530dc2) (w 0xf0c1a083d11776 0xae25c8c3a70782 0x186c5c584a70eb6 0x2eac30185a50bee))) (q (q (w 0x7540ec8253041e 0x5fc009826b04da 0xf0c39083d10066 0x2b2c5c84bbb874e) (w 0x1c841d383d10066 0x1e042fd86ac9723 0x242c5d484df1722 0xad416586028bf7)) (q (w 0x2140214bbd8e3e 0x99c5de85fa8087 0x31c2d089130e5e 0x2e4412880f10f02) (w 0xf4401984df1752 0x137e48583a70e42 0x2e2a2fdc8f50d75 0x173c30b85f90e36)))) (q (q (q (w 0x17dc5c545f98b96 0x1c6e0ea86031492 0x225420685f901e9 0x3c00d8019077e) (w 0xe9c1e8803316ce 0x2a0a2fcc721014e 0x1824321823b0d0a 0x15f45d6835f0aaa)) (q (w 0x9dc0d4840d0afe 0x7541df889511b6 0x3c00d80191736 0x242c05785f916ce) (w 0x137c1d383d10e42 0x155414d857c8bf3 0x284c31182b89493 0x9a41808a49081e))) (q (q (w 0x5fc0bd8ba104aa 0x2a0e1d383c107a2 0x9ac12a8bbb1741 0xf440198acb1506) (w 0x74a541c721074e 0x2e4613b82b903f6 0xd7c27f840d15b9 0x1e7c2bf8bad0342)) (q (w 0x99c5de8b91152e 0x1a1c30e89130e5e 0x1e0406389ef0b42 0x17e4541825101e2) (w 0xe9c1e880331216 0x1eda26fc4df0e42 0x27c439645f98a82 0x150438687070e12))))) (q (q (q (q (w 0x86429245f98bf2 0x12ca292c23503ae 0x27c625e87818a0a 0x149448b85f90dc1) (w 0x14fc26e82530c06 0xc6c32983f90816 0xc7433d8307115a 0x5ec16185a10b4e)) (q (w 0x10141d3817f0302 0x17d45db45f98682 0xf4401983c30b3e 0xae2541c721074e) (w 0x169438d861b0816 0x7540ec8bab041e 0x9b41298a830026 0xd0407285f904d6))) (q (q (w 0xf4401983c10786 0x18122fcc721074e 0xd0420b86590602 0x186c18384889507) (w 0xfe4205853f0572 0x190c3294b91874e 0x2ea618083071743 0x2a0c2b08bab8a7e)) (q (w 0x9040eb4bbb8682 0x140c0db80950a42 0x1cc041816109ba 0x183c33b86810bfa) (w 0x19342db85bb0bca 0xc7418d86530c96 0x2e4429f81ed060e 0x2eec19883f90816)))) (q (q (q (w 0x156226ec341074e 0x15661808ba90c86 0x9a40c0817b09b9 0x17e4001825504d6) (w 0xf4401983c10786 0x242c0578721074e 0x8d430144dd89be 0x102c32345b78476)) (q (w 0xb6414445bb8826 0x8e611c8ba28bf3 0x2baa5c8c42d0db1 0x22140db4aeb8566) (w 0x2dda442c1ed0542 0x2541204b77865a 0x29c4858bb89747 0xe9c1e8803309ba))) (q (q (w 0x29c4c14bb98e42 0xe9c1e88033177b 0x14841204bbf8e42 0x123e0e8848f012a) (w 0xc1c19985fd036d 0x104c20581b78602 0x7541df820f0bf6 0x3c00d80191736)) (q (w 0xcc26e890b177e 0x2ee439083a707a2 0x22b43298b7289bb 0xf041e181810682) (w 0xc1c1d382510eba 0x1e7c0e6832a9773 0x2f061508654977f 0x16dc0e94bc387f2)))))) (q (q (q (q (q (w 0x6840e94bc5945a 0x31c0bf875c978f 0x2f242d38bb89793 0xcf41538bbe9773) (w 0xef41fc84170caa 0x8440eb43f98cc2 0x155c50081a10f3e 0xefc18e82e70666)) (q (w 0x9441d3817b07f2 0xc740ec43f98602 0x2f0c15c83bf03f6 0xe9c1fc82670542) (w 0x2c241df43f984a2 0xfe42dd854f0aaf 0xe9c1288a790a7e 0x7621fcc3010c3a))) (q (q (w 0x147c195482d905a 0x28b4281882d039e 0x80c5d984db03da 0x2d0c33685bb1212) (w 0xfe40c082ed0f62 0x19ec1d38301060e 0x168430e82c30d0e 0x3c40798bb91792)) (q (w 0x20e10d8082839f 0x15921fcc3430ad9 0x242c5b3451f8a6e 0xe9c1e881cf015e) (w 0x20b626f84dd0e42 0x6c1df890b10ad 0xf440e780af105a 0xe9c26e84df0e42)))) (q (q (q (w 0x13764fd83be839f 0x9542ac8b0104d1 0x15661d38ba9115a 0x103450989ef0786) (w 0x20b618083a7080e 0x1c841e8803309ba 0x103c26e4857874e 0x137c1d383d110ae)) (q (w 0x150436144df839e 0x103c26f88f50d7e 0x137c5d246c3839e 0x8f40af44df8d86) (w 0x80c26d84790a4e 0x19b4337835706be 0x19ec20683bd1426 0x2fc2d085e313de))) (q (q (w 0x1c840198ae1018e 0x137c3d883a707a2 0x2d2c1d3890b039e 0x137e26f81cf074e) (w 0x103c5b246c38bf6 0x2bc0e7890b0d86 0xc242ac40af89be 0x137e0158328839f)) (q (w 0x156617383091159 0x1b2a361c59111e1 0xbc4c5485791e2 0xc401581d491e3) (w 0x14a2478c8f107aa 0x2e54357498b8686 0x215e42b870493f7 0x21ce439898b0665))))) (q (q (q (q (w 0x1b624c5c343110d 0x1b825a1c6e30b1e 0x9541614b4b970e 0x19a413582f513ce) (w 0x2d9e0c083c10786 0x9545c3c35d1565 0xf0c1358b6705ea 0x105a5b3c181074e)) (q (w 0xefc48483f51502 0x27bc2d0866105da 0x23c45b380c7017e 0x242c1d38b890302) (w 0x3c42cd4b95815e 0x105c541865907aa 0x3c405946598682 0x73c07883d49507))) (q (q (w 0x196421e8a810b42 0xf041e189b30682 0xe9c1288a031792 0x12bc10e8500839f) (w 0x29e432981a9152e 0x94419883ff0a7e 0x195232cc687074e 0x12bc326853f054e)) (q (w 0x14fa153c2510f3e 0x73432682671782 0xd8c19482a70352 0x944223835d06b2) (w 0x150438642a78cd6 0x13bc3708b430b12 0x6a454b84af058e 0xffc29f8a790ca6)))) (q (q (q (w 0x169c4f78435054e 0x19561d38251017e 0x195422084431611 0xe9c153465593de) (w 0x15d450d42a793de 0x286e13e827b0352 0xa9c50d83cf0645 0xefc1fa8417067a)) (q (w 0x73c4f786610caa 0x9445018bc9015e 0xefa153cb95074e 0x10ec5408a1305ce) (w 0x2fc4f785a1054e 0x280c5e480af039e 0x73e5ca83a704a2 0x1ec448483f5082d))) (q (q (w 0x27bc3308181074e 0x2a045098b84854f 0x27bc2d082a70876 0x73c0c0875d017e) (w 0x2e541288bc91406 0x13620e7c0af074e 0x22b455942a796c6 0x12ba20bc3a704aa)) (q (w 0x198c0d284471052 0x191c30b87410c96 0x12bc0e683288cab 0x73410f4a1b8c9a) (w 0x1824167832903a2 0xd8c2218a1b0c5a 0x14fc32a835906ca 0x5ec15985611776))))))) (q (q (q (q (q (q (w 0x103c20b826b04d2 0xf0c4d983c10826 0x8cc1ca4417874e 0x68c19481d7046a) (w 0x1d04184804f0ca2 0x137c1ea43958c2e 0x19461ae84df86b2 0x23c40bd8253072a)) (q (w 0x2eec26f83949567 0x5ec55982690566 0x104c207841711e2 0xe9c1e189b30782) (w 0x83c38d8360872b 0x76429d8253056a 0x4c135826d03aa 0x104c1ca800102fe))) (q (q (w 0xe9c1e083c31366 0x260c5db83d486c3 0x98c478859f0bea 0xe5605f80c7074e) (w 0x23c42d08b870b75 0x105e05f80c7074e 0xe9c1318395077e 0xffc29f439586c2)) (q (w 0x260c1ea855914f2 0x137e1d380bf018e 0x137a38dc5051519 0x28f21cac361072a) (w 0x2dfc1fc83a70ca2 0xe5447882650e76 0x73c1b083a7077a 0x136226fc90b015e)))) (q (q (q (w 0xc2402786790f7e 0x10dc2b683430c86 0x5ec13284df0876 0xd841de839511e2) (w 0xe9c48580af039e 0xd7407a83d4872b 0x27bc00383330b9e 0x3d605f80c7074e)) (q (w 0x137e184804f064d 0x3d2328c2cf1125 0xefc1fa841309be 0x2bc4858361072a) (w 0x1ec21b0c3a7039e 0x6044788b67082e 0x2bc48583a706c2 0xb0c50d4361839e))) (q (q (w 0x1954078835906c6 0x15845dd853f07aa 0x103c209817b0566 0xf0c3ae89b304d2) (w 0x9445018bc90782 0x6a42574395874e 0xef459a85ba882f 0x280c1ca80bf0b42)) (q (w 0x19565e483a704a2 0x2dfc0d482651789 0xffc32c853f0c9a 0x2f2405f85a10b4e) (w 0x280c1ca89ef15fa 0x181a32cc3a704a2 0x9941598239178e 0x11ec289856d02be))))) (q (q (q (q (w 0xccc223833b0686 0x15b211cc66b04a2 0x99c0bd81d1054e 0x74a153c32d04a2) (w 0x181c0d0879f0422 0x15441538265056a 0xca420b864d0a7e 0x8e41ae835906c6)) (q (w 0x177c32a83bf0cb2 0x169c2d0867b15fa 0xe5405f89ef0b36 0x2f240e780af1216) (w 0xd841d382511406 0x1e84108879e8473 0xad42d386070342 0x1d7413380bf0566))) (q (q (w 0x2f2450182390302 0xe9c0e7836104a2 0x8e651586a4839f 0x110c3818b4310ad) (w 0x2202153c4350876 0x1b421b0c57309e2 0x17ea1cac6cb0b26 0x218c3714573839e)) (q (w 0x195635d86c50d3e 0x223232cc5111441 0x151435d46d181e2 0x14ec481858890c7) (w 0x6a420b84ad09de 0x22060d382c2882f 0xcda446c2c70b0d 0xc8a20ec41d0852)))) (q (q (q (w 0xc241ea4429867a 0x1544469489381e6 0x7240e7827491a7 0x4b402288549207) (w 0x1b64146810302da 0x4b242ac6c50d3e 0xd7451e4a1b957a 0xe9c3d84a2b87aa)) (q (w 0x2262559c903151b 0xfd451e48998482 0x5840f68ba2957b 0x18442f1825d00e6) (w 0x170c2e089270b6a 0x32447881d70b7a 0x29c5de80310056 0xd741ac836507aa))) (q (q (w 0x97626584d7157a 0x175c2ff86270ca1 0x83c5c585f50bee 0x2bfc496853b090e) (w 0x400780190306 0x157426b825d0006 0x2bc1fa83a70f96 0x73c481840f0826)) (q (w 0x2acc1de81c90502 0xe9c0538a2a84bb 0x103c20980af07ea 0x75a2ebc1c91566) (w 0x123c01886518056 0xadc0b083d503da 0xd641b2836300e6 0x184431085e306ba)))))) (q (q (q (q (q (w 0x17142e086050b6a 0x32452285bd0b86 0x125424d817d0bae 0xe9c12e856311d2) (w 0x103c20980af07ea 0x72414081cf1206 0x1d9a039cab3077a 0x74c12ec219042a)) (q (w 0x17444c854d11b2 0x20c426b89271716 0x14a2247c54d0f96 0xcaa2dac1d7063e) (w 0x13fc2da81d10a3a 0x7b414d88850af6 0x158c24d817d056e 0xf5429f8487091e))) (q (q (w 0x153400280a70152 0x2e2a054c6430d0a 0x3c00c8aff090e 0x185405480c90002) (w 0x2bf42fe85c70c46 0xfd41d380730886 0x73c4818413015e 0x2acc1de81c90502)) (q (w 0x2a62ae889080e7 0x240c1d3807315c1 0x746176890280e7 0x247a247c9e91479) (w 0xd74176848f02fa 0xe9c07886d107aa 0x103c481807311a2 0x14760e480af07ea)))) (q (q (q (w 0x2df22dac5370acd 0x72405783a7091e 0x170e481807311a2 0x179404ac1610129) (w 0x9022e2c60711ce 0x175430885df012a 0x171415480ad0bb6 0xd641b283d504ee)) (q (w 0x24b40d085c306ba 0x291400780150306 0x132c2b1853b090e 0x1264478855d09ae) (w 0x103c14081cf0936 0x14740e480af07ea 0xe9c0e883c31566 0x16f200ac90300e6))) (q (q (w 0x294c06483d50b62 0x7441e180150032 0xe9c55983f50a3a 0x72414081cf015e) (w 0x56481807311a2 0x5600a81c90ae5 0x1ce35d899f0d3d 0x22c204ac2511405)) (q (w 0x2c64056ca3d06b2 0x2544f740af8996 0x73e11b86068307 0x57c024c0490651) (w 0x21cc2f389ef0ab2 0x8dc0af41d1817e 0xccc3a085e704ef 0x15b413985510686))))) (q (q (q (q (w 0xefc3d681d10ad2 0x138c24e4281874e 0x1ca28ec4c3032a 0x2a3436d83a70a92) (w 0x15ce08188508abb 0x16c604a89ef1611 0x1aec1d385730d8a 0x1d5a2b9c6db0a92)) (q (w 0x46c1d385730b62 0x15ce36d85490d76 0x9de2f182770c05 0x254362875710b5) (w 0xa0415982770b42 0x1b7c3d6846f03a2 0x2fc2b981f70a3a 0xb9400d85490d76))) (q (q (w 0xe9c21d843713a6 0x1b6c37080150d66 0xaac16241d18236 0x20409e8155028a) (w 0x1bc03380e50016 0x1b7450d884500da 0x15240b2839d10ba 0x164405c8435074e)) (q (w 0x206172851d0db2 0x14cc1ff88f91479 0x29c4100856a8503 0x83442f42ab84ce) (w 0xaac15982b50c06 0xb9c42e86dd0502 0x2fc12880950b42 0x147404085d10eae)))) (q (q (q (w 0xe9c1df82e50036 0x1b8400a86b3086a 0x1b7c2c8811b0db6 0x2a342ae81d10db2) (w 0x13d425740818dc6 0xa0653c8653035a 0x14fc1ff855f0159 0xacc30180ad8502)) (q (w 0x144c2d085a714e2 0x216c3628251012a 0x1aec05f801b05ce 0x2041d383bf0a92) (w 0x74400a86e10db6 0xa062ae8a8d0dc6 0x2b4196832f088d 0x2fc00d85a704a2))) (q (q (w 0xe9c04a89ef0cd6 0x168453882b30c06 0x1d5c12880950a26 0x152435d80bf0502) (w 0x74404083bf0036 0x1b6c3708015074e 0x157408d86e3151a 0x151403940818e6e)) (q (w 0x155a056c081074e 0x1b1404a81d193de 0xe9c2a286bb10b6 0xf02140c7370dc6) (w 0x17443ab809503a2 0xe9c21d84370502 0x2b408d8081002a 0x2884295820883a3)))))))) (q (q (q (q (q (q (q (w 0x826241856f0a82 0x1d34104894d0579 0x1b6421a80b91722 0x2d0c05686e30e6e) (w 0x1a72040c1d10102 0x60a056c6b9018a 0x14dc1334183874e 0xa341458ba683a3)) (q (w 0xaae25281b48503 0xb1635280c50d79 0x1c72196c1d10ad1 0x6e41ffc00b0576) (w 0x1d4c1418113021a 0x8b40ac41b985c2 0x155e17189b68a57 0x157635580c50d81))) (q (q (w 0x15ae35f80c50d4d 0x16222b9c2e3149d 0xa3c42d45b189de 0x171649880808b87) (w 0xa0a2e3c8e10d3d 0x26d2141c00b037a 0x1a7c36285d5874e 0x104c1fa8a3d06ba)) (q (w 0x17142a286e10102 0x176e4cd83d48baf 0xfd451e841311e9 0x176a308c5c50102) (w 0x17440b283a701b6 0x18441ae8359002a 0x5e441945d78bae 0xa444dc826f0db6)))) (q (q (q (w 0x18462a487aa8523 0x39451e835d13c9 0x20420983f50ea6 0xb644bc46a78502) (w 0xa0a35cc2bf0576 0x81442882d9016a 0x1c740a5814904de 0x175c2e286a6816b)) (q (w 0x2d635c80b4840b 0xa0e00a85450d6d 0x81414182810371 0x104c51e42058bae) (w 0xd7404083f5081e 0x81435d42838baa 0x163c15e8208840b 0xb660df822c8413))) (q (q (w 0x1716040840f0db1 0x2a0a083c1070ec5 0x742d086d10276 0x9440c1826b0786) (w 0x4ee2ee83a7012a 0x171c2eac0c50d3d 0x3bc5b845c7840a 0xfd4153865c8baf)) (q (w 0x175c1d383c30682 0x2042e386a5058a 0xa9e2e2820504be 0x7d22e3c75510b5) (w 0x52c0a48077027e 0x4ec36245dd857a 0x10ec509840d0c8e 0x1a9e102808107ea))))) (q (q (q (q (w 0x1d3c0ac82d90b15 0x40c0b282e10b1a 0x542e386a685b3 0x284c20686470276) (w 0xa9c04083f50876 0xb6442b45c7840a 0xa9c21a86cb051e 0x171c38180150d6a)) (q (w 0x27bc1e142a78b8a 0x28f422383410cd6 0x4ec32d42d987ea 0xfd416c8b770cc2) (w 0xa9c32dc3a7012a 0x81404085c50b8e 0x275c0ee849c854f 0x158c13681790ea6))) (q (q (w 0x2bc29086db0992 0x28f41b183590dbe 0x5a45cb846907ea 0x1a7c06283c305ca) (w 0x10d41d383c9076a 0x2e9c1538205080a 0x39436280810826 0x28f41ae83a707aa)) (q (w 0x11a404083f50826 0x17a40c640af854e 0x25c0fd82b88b8b 0x188c2f3816304a6) (w 0x1984095826b04da 0x2ddc009801d002e 0xb641e1835906ca 0xe9c06286010002)))) (q (q (q (w 0xa9c23482050102 0x5c4fd86ac802f 0x2d2a00bc2a7015e 0x170c359409788d2) (w 0x1b721b2c6c5015f 0x1eac18385c38ce6 0x541b245c785fe 0xbc16c4017802e)) (q (w 0xb6659a832b0646 0x1d742cd82b50b89 0xef417682ef13fe 0xfd451e835905b2) (w 0xd741ea80f10826 0x11a41fa8015147a 0xa0c20983a7012a 0xa9c0408205002e))) (q (q (w 0xaae155853e8507 0x11a404082830cb5 0x5e1028017054e 0x1b8a040c48713d5) (w 0x6e43694017802e 0x81614086c48373 0x6c0198b1b1305 0x29c1df83d108ee)) (q (w 0xa061d387210e6e 0x103c5d385450371 0x1aea0dcc2810d76 0x5c0dc8205840a) (w 0x97c1d380728373 0xf4407688ac80e7 0x1c841e180e9074e 0x101c1d3869f018a)))))) (q (q (q (q (q (w 0x5c0dc8073081a 0x6e60ae869280e7 0x1dc4140c2ed1059 0xa9e1d384dc8507) (w 0xb661d38b650781 0xb6420785450d59 0x5c0398b170d36 0x60c1808a1285b3)) (q (w 0xb64153840f0506 0x1cc39080f307a2 0x1aca039c017074e 0x17d40404283802a) (w 0xa9e1b985828103 0x2e423b815b13f1 0x11a41e483b50e6e 0x543ab872101ca))) (q (q (w 0x139c39642d98236 0x1a4a1b2c9150dbe 0x56c0b884790726 0x2c0de82868727) (w 0x137609680d9019e 0x19c00583eb1535 0xd941c984dd00da 0xed439080e510a2)) (q (w 0x1b8436284690792 0xb64202840f0d66 0xb6608d80150eae 0xd961d389fd077d) (w 0xb0c2488bc30a7d 0xc041408a268727 0x5945234281905a 0xd9600b836487d7)))) (q (q (q (w 0xf4420783a70501 0x151435d83a7012a 0x5c16c840f0dc2 0xe4a039c07306ca) (w 0xf0c1358269143a 0xf440198aca8503 0xd9600b872085b3 0x8141b287590d3d)) (q (w 0x137658b869e8727 0x20121c9c0170726 0x2d22a2c3a70a92 0x1514202874d01b6) (w 0x174414186c50d76 0x19c3bb40b5802a 0x294c0968207001a 0xe9c30883c30172))) (q (q (w 0x5b422c80e5080a 0x81e09e82068b8b 0x151436c85c506c9 0x2d414180150ba2) (w 0x2d635d80730726 0x2eea1b2c0e90ab1 0x1584205853f0922 0x9a41e083c307a2)) (q (w 0x1cc36c43938eba 0x102c1b2869e8b8b 0x5c39083c30782 0x25c05a85d5074e) (w 0x5c1d383d10b8a 0x2b2a04bc01709ba 0xd961e88033018a 0x16ec3d885c30db5))))) (q (q (q (q (w 0xc1c18083090b42 0x1acc1e883a705fe 0x5c00a83a70d8a 0x137605a80c7017e) (w 0x1ec42ac8a791409 0xf4418085bb077e 0x137412880950b42 0x31c05f8017074e)) (q (w 0x297c37044dd816a 0x196410446018d8a 0x1b8436e84591722 0x13741e8830702e6) (w 0x1cc00b83a70172 0xf4204bc0970b8a 0x1acc1d383c30b8e 0x25c00b80150d8a))) (q (q (w 0x82412883928413 0x2d40398017074e 0xa0446b4073812e 0xf041e1801d03fe) (w 0x1c84078875d04d2 0x1cc3008251012a 0x5c00a83a7012e 0x5e37185c5016a)) (q (w 0x1b44039c2150369 0xbbc19340979482 0x26941ab8332816b 0x30c23c889714c2) (w 0x1c8434f843d023a 0xe9c00b879b087a 0xbbc4d3869e8413 0xf0c1a0843d14ee)))) (q (q (q (w 0xe9c10483c1080e 0x3c42ac4209802e 0xe4e4d28afc8503 0x276c41d810d07fd) (w 0x2dbc16186dd0052 0x1b1457e80bd0186 0x5c14183a70d3e 0x30c44982c2821b)) (q (w 0x11d45b043ff817a 0x280c01a853b04fe 0x26d405e80c30586 0x43457e869f01de) (w 0x153459d8443074e 0x44c16f410d802e 0x4fc09e81f50016 0x9bc38e81490322))) (q (q (w 0x1b7412d8b6e85bf 0x20ec05484d714ba 0xac415d8567041a 0x152436d82f505be) (w 0x96e202854d074e 0x2c0de8113050d 0x1b1412d80d501c2 0x1b6434f85d702d2)) (q (w 0x4341e183c115fa 0x2cec1048283074e 0x35635d80170a9a 0x1d94086c3ff0bad) (w 0x5c57e8015074e 0x824086869a8413 0xe9c06a820515fa 0x35635d88f5002e))))))) (q (q (q (q (q (q (w 0x9f42ba82cb0555 0x1284329410d84f6 0x199415180a90a7e 0x2a62a685791492) (w 0xe9c1e88b930af1 0xd7c32180a90502 0x102c1e183d10af2 0x1c7c39b87210826)) (q (w 0x2a600b83a70a9a 0x1c8416380e51641 0x2c5c36288f50e3e 0x35414180170d3e) (w 0x194c46940d58d76 0x15243d58854840b 0x40c4ed86dd01b6 0x12d2104c11b0d8a))) (q (q (w 0x130409f84ef0f76 0x27a436e81490af6 0x101436f84d7090e 0x1ec4148849b0932) (w 0x5e40c886db0f56 0x5262a6826f1372 0x11452e8a1b0409 0x1b7c5c684cb09a6)) (q (w 0x5b421a85710b2a 0x190c2ad843d0db2 0x402102c4430882 0x3ec103410180ce) (w 0x1844475820481f7 0x2c0368a1b0dba 0x1014106810101f6 0xac439d85670576)))) (q (q (q (w 0x110421a83a70292 0x2cec36c816d0886 0x5c21e82090a9a 0x174414188f501b6) (w 0x40635d80d5002a 0xed439080e507d5 0x354141816d0792 0xe4427f41498202)) (q (w 0x874342832b0d26 0x190c022806f060e 0x4b41e88a770eb6 0x39459d840b077a) (w 0x1c7c05487210a8a 0x5c08083a70a9a 0xa0c06a80150ba2 0xf0a054c8f50292))) (q (q (w 0x2a405c83a70c22 0x8640da40a98d76 0xf0c007832681ab 0x10b407d410185de) (w 0xbbc542414982da 0x2f406182c2840b 0x82627c857a840f 0xc241ea802b064d)) (q (w 0x15342058baa84b7 0x19344044281874e 0x19cc4138a668507 0xcac02283508523) (w 0x2e407a8165067a 0x2a41d3825b0786 0x46c14780170882 0xe9c2ea83c28547))))) (q (q (q (q (w 0x5a411c42ab8152 0x97c1da80c5058a 0xaac15186c48473 0x1daa151c3a7077e) (w 0x80413342ab8172 0x1aac2c9823885bf 0xe5c2414239818a 0x1d5409643518b26)) (q (w 0x3d419e832b008a 0xf0c1df80b904b6 0x1ac435a810302da 0xe9c151890b174e) (w 0x110421e80a9002a 0x1ecc0fa425b802e 0x208428e82a385ae 0xb1c08343eb844a))) (q (q (w 0x33c36e800b138a 0x25942ed8a670012 0x16542e3848306fa 0x156c1f586df1042) (w 0xb9400b8571074e 0x40c11283bd080a 0x1b82004c28f02da 0x2432e41078b26)) (q (w 0x110c2208341087a 0x2621a825b002e 0x1e940d7c48d035d 0xad4159853f1676) (w 0x153439d873704c2 0xfae0548017074e 0xffe0b680fb0015 0x147409e82d702a9)))) (q (q (q (w 0xffc21688610016 0x5b44f1810305ca 0x1c4c0a4800a87ff 0x1b40b689e307fe) (w 0x1a5414886968293 0x146451b839100e2 0x1141ea83290292 0xaac4f789bf0ab2)) (q (w 0xe9c39b80b9017e 0x46c05480170ae2 0xa3c0b68103044a 0xccc17682e705de) (w 0x241f5843505ce 0x5c220844304b6 0x2600b843d0db2 0x10f422184411659))) (q (q (w 0x9541404149802e 0x1b12140c2ed0ab2 0x6bc29f40098012 0x1e944fb82610566) (w 0x1a7a0d7c73b0e6e 0xbbc14083d50726 0xe9c2a68b3b0882 0xe4e27c85228557)) (q (w 0x2a412d80090555 0x110c22081af002e 0x5c2a68b3b04b6 0x96a0d7c3a70152) (w 0x28920a4c1af0292 0xfb41ea847f0056 0xe9c1e483b50ab2 0x2fc12d844101ea)))))) (q (q (q (q (w 0x1cdc356842d02d2 0x6bc1d3899f0d4a 0x5c21e80090292 0x1aa207ac0a9086a) (w 0x148427784f114ce 0xbcc19d83430ad6 0x1cdc216823901ea 0x96c21a825f0792)) (q (w 0x1ab400b843d0d4a 0xe9c0548149133e 0x1acc36281af0012 0x16842dd4009802a) (w 0xf0c1df80bf018e 0x1c841b283c281eb 0x52600480a9074e 0xef418385c31041))) (q (q (w 0x6be1d383d105fe 0x8e62ff86250599 0x1b140a48009035d 0x2416c87208293) (w 0x5241d383c1133e 0x102c14040098152 0x29dc2a68b3b01ea 0x2435940f5874e)) (q (w 0x7fc0c64009802a 0x6be13582690293 0x14fc3268a7514f5 0x15d416485ff13ce) (w 0x9ec2fa85fd042a 0xf3c183810d04fa 0x4362218251074e 0xb0c10284290665)))) (q (q (q (w 0x4341ea810101e2 0x241d38095002a 0x5c22184410152 0x133c0c3849a8203) (w 0x14fc27f86030c9a 0x154c4f982cb0592 0x1a1c128865d175a 0x1e7c06a857e821b)) (q (w 0x2640fd8b4081ab 0xb2c16480830c06 0xd1c195806101aa 0x17d40b0810d067a) (w 0x167c2dc85e30b5e 0x31c0c185a10b36 0x29dc12880150786 0x1e8c00b80f5060e))) (w 0x1c8407883a7012a 0xac0090152 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(4,5839167542),(10,29017688077519557394726936),(11,8456429653),(15,8412530502476195242009),(16,7969822190145161576581),(18,8117540287059636330629),(30,126457663250575),(31,122060287959175),(33,7305658333200229924999),(36,43985162870791),(52,6789122479188201316485),(56,56631425687559),(57,10847144917140509089798),(64,118478530806414892184436742),(74,391858251249393671),(75,88859811269309687924940806),(80,7674638256168252850309),(84,5839167540),(86,6715425574331791884309),(87,140200014716968),(90,46733941866501),(102,14967038078),(104,65289927187903518518485139),(125,8191345248616261517459),(126,100615582834820),(128,52233044156501),(131,141303419248764),(157,123627312175762159421546549),(164,10773348932546904498180),(168,855771900198150286),(169,8302034716959037333646),(206,101167217877125),(215,88255274419400942389723140),(217,17531416839961858464342022),(219,222855504012169952133688647686),(220,79171347030041),(231,14905478150204336472081),(232,67623992074276),(247,220455974060076),(258,3320796782121629925382),(259,1842018978516606982),(260,572024230469156911),(267,30239925592079),(274,8191183131675536392342),(276,84023517582450822507331602),(278,131957436235919),(284,283758665985802284),(302,69827377356839),(313,68725651152941),(314,819252),(315,119687825367244666030006296),(321,123315119533109041726898226),(328,76775645023141753464930473),(337,8191178623127905370262),(338,30829748429675369062522886),(339,1153061707239252167),(342,1135011022027194523),(343,140199880671404),(349,12685058222),(350,16980091054),(353,224851335888900),(354,8264952076524132671509),(359,174830805049398),(361,4501460462632102674469),(362,4648863265240792809516),(363,12819292332),(366,101167352086678),(367,490925348289396781),(382,15302434957),(394,999917328668999815),(406,563000534983155748),(409,224306412503116),(424,76473450434700800018735264),(432,1000293939306824141793743487026),(435,38387453479846891496267846),(440,118761685901462),(449,9408974517205159870566),(457,572019282331172911),(458,9482765964655509372982),(462,9445818456959444689056),(463,123709689569425),(473,14351972260597132320786),(508,563000536124137532),(509,3542193743102302847003),(523,77380661294669605875671081),(526,139103322218702),(532,51132458647620),(533,15101305038),(548,4649007398023202455628),(554,9445881516150522241214),(558,120411020517526),(561,14967038156),(578,77380144799408473029337248),(580,213861857525859),(583,237713202851774116047855476780),(610,8855509140198292521126),(623,47833319546887),(630,990910679572062229),(649,563000534513369133),(655,68726725247027),(658,4169450593401734242312),(661,72544367756494956485935254),(664,77380587593332631719485609),(683,9445881505701805949078),(686,8855247886883912065045),(697,140203236507823),(706,1148557009375518910),(717,213856219611140),(718,7342659925882056720471),(719,216055242866692),(720,218254266122244),(721,414377898519330836),(722,213858904293420),(723,222652312633348),(724,3318039),(725,59380406575172),(726,486444291267928132),(728,1153061707239112815),(729,247725470584791078),(730,68726724984883),(731,1783487578738401321),(733,1783494178157273166),(735,2662705),(736,3252501),(737,1031433178601300070),(740,3186967),(742,3252503),(744,101715093651496),(745,3350807),(750,9335043388883304874129),(754,3318049),(755,3350817),(757,3219749),(758,3252517),(760,3350821),(761,3186983),(763,3252519),(764,1148518521837502614),(765,1015860),(767,216057927548972),(769,217707194990636),(770,213861052039244),(771,222105241501740),(772,224854020571180),(778,3350833),(779,216060075294796),(780,220458121805900),(783,174276485693484),(785,3350845),(790,3350847),(791,454910295165706260),(793,3252549),(794,3318085),(796,3187015),(798,3252551),(799,3318087),(801,222657145061452),(802,14647120165776485146642),(803,217709342736460),(804,14757823148216879308818),(805,218259904036963),(806,224307217989731),(807,33853465129440271045066768),(808,216195324652478471),(809,222108194734179),(810,69272856854552),(811,68726255394893),(814,4575224926977527496780),(815,3318109),(818,68726724984891),(819,3318111),(820,486444288650321940),(822,486444289657053225),(823,454900949786730537),(824,18135842856281025699545094),(830,32989040254996),(833,1787976885586771972),(836,1787980734951243780),(837,1144039658134085701),(838,454896551270432809),(839,4612194980714644938793),(840,563009333827960868),(865,1148550411231936695),(872,47832917008403),(908,56631157776466),(909,1148550411634647206),(911,69827377741886),(912,51682885672982),(913,563009333223923780),(914,69825297276990),(915,382838957635182617),(916,382838957366747161),(917,56631157776406),(919,2576009637333004807194080471728132),(920,391843406298685460),(921,423386197889835033),(922,34088551882774),(924,122060287959193),(925,69827377725500),(926,10268893316),(927,8302007711854148894856),(928,3320765255823988736044),(929,60480052568134),(930,1745020),(931,1015892),(932,192970331111500),(933,140200551858348),(934,10805780576),(935,1148519072331514006),(936,55531042136100),(939,101708449775640),(941,69827377872990),(942,30240126828564),(943,15101255833),(944,572017632124526614),(946,101716972601368),(947,69827377872958),(948,3172948079714691497988),(950,30240126607365),(951,999917878961578119),(953,55529901023268),(954,140202162692249),(955,10402971780),(956,14295687315),(957,56631627382820),(958,1153060607593250925),(959,1013428677844189334),(960,1148550411701772486),(961,382843355748802580),(962,572019281996005438),(963,572019281996062790),(964,8191322747111268884622),(965,84122639843460),(966,10268876934),(967,45633759518740),(968,33854018585810625662386222),(969,3320765255821304053764),(970,2140029502323630850052),(971,32989040255012),(972,4612194984565687156772),(973,572010484829143110),(974,16980336855),(975,34088551882790),(976,454892702644117542),(977,51682885673030),(978,69827377856604),(979,54431530385428),(980,454917442998018089),(981,15301517381),(982,62128917282848),(983,4685909891719534927897),(984,55531511914578),(985,999903583431557270),(986,38487470710809),(987,1026920776303419446),(988,563017029805252677),(989,1040433780048076967),(990,105011884277870),(991,62128917102600),(992,508960088904769561),(993,382836208453320729),(994,563000534983155732),(995,495452588020785190),(996,563009333223923732),(997,563009333827764284),(998,88512363921416),(999,68725651431484),(1000,563003285440069692),(1001,55531042111558),(1002,14899970267),(1003,17114562779),(1004,382843355278901268),(1005,382835108740366361),(1006,8117414157133011886213),(1007,69825297104947),(1008,436895898602676292),(1009,247715573369208839),(1010,30240126844950),(1011,75318694191126),(1012,45633423851542),(1013,47833453846550),(1014,563017031214735452),(1015,140203706269879),(1016,238708374114467845),(1017,454892702174330888),(1018,990895282853150867),(1019,7674638263316085088398),(1020,68725651243059),(1021,454892702174330905),(1022,140203706269883),(1023,127005875298344),(1024,127004800630824),(1025,13355786320),(1027,563017031214342189),(1029,3136320334185749331972),(1030,26391030841369),(1031,60480052420678),(1032,495452589698629654),(1033,62127104794641),(1034,7674638264415596716168),(1035,572024230469492830),(1036,8117414164280642797713),(1037,1013428677844263110),(1038,972895730301067411),(1039,55531041751060),(1040,125350030491668),(1041,4058770141607484596265),(1042,846777897162416149),(1044,38387490413869084560539692),(1045,56631157776422),(1047,9445746394417134698656),(1049,563012082606833700),(1050,972894630654935133),(1051,62126970511368),(1052,62126970707985),(1054,56631627538470),(1055,56630687752199),(1056,1013431976379195542),(1057,8855473099851636269140),(1058,56630687973398),(1059,572025879736934494),(1060,43985028849681),(1061,62129655119889),(1062,1148541614534877334),(1063,572019282331623472),(1064,1148519072331563158),(1065,56631627399206),(1068,131951059410985),(1072,1135032458745126981),(1073,2072628),(1074,62128917086216),(1075,508960089911697440),(1076,6789217039383924580437),(1077,31131979875570177766735876),(1078,1787959290313760772),(1079,22542136057876),(1080,69825498669118),(1081,123314603001751481291939888),(1082,508967237811044429),(1083,382828510462550021),(1084,122060287959223),(1085,3173083187703512612868),(1086,130299712094288),(1087,3394583758416468148230),(1088,15089684372816524361732),(1089,14429888659),(1091,37480722248671019093557292),(1092,15089819488501457166344),(1093,59380540940324),(1094,140754602934335),(1095,34088551653395),(1097,47834259185671),(1098,53332421550148),(1099,572010485097603104),(1101,140754602877118),(1102,77380586962747861326274601),(1103,45633893752854),(1104,25692551701197325070286852),(1105,4575220423377497473100),(1106,1318928),(1107,26391030824985),(1108,4169419068205819101221),(1109,69822679752751),(1111,247725470047715335),(1113,14646962519995230396420),(1114,22542136057878),(1115,572019282331623504),(1116,563012082607079492),(1117,563003285440167968),(1118,572025879736918076),(1119,123616428434603792144596998),(1120,274751466596843564),(1121,122060220711095),(1122,9408848402120130625590),(1123,4612194980717128228900),(1124,567488191557648428),(1125,567488191758975020),(1126,62129789739056),(1127,563012082338537504),(1128,68726255427661),(1129,563003834994483255),(1130,68725651243067),(1131,30224768984008543076139012),(1132,69827176046639),(1133,69825296998447),(1134,8265109735498452484121),(1135,37480832969667857997201452),(1137,69826370846779),(1138,167679415926828),(1139,4132331908230449299472),(1140,486444287844851717),(1142,1085494518219399313),(1143,1148557009375576286),(1144,391858250309730311),(1145,1148557009375445182),(1147,167681563672652),(1148,56631426277455),(1149,30239858483222),(1150,140754602877111),(1151,140751917793334),(1152,1135029716073300092),(1154,59380540940356),(1155,37480832969669508069965868),(1156,55531578957860),(1158,96114288681857373186736174),(1159,1751951388109856789),(1160,200664764760108),(1161,69825297080375),(1163,141295700902000),(1164,454917444675936324),(1165,56631627014151),(1166,43985163067417),(1168,572024229395554336),(1169,68726255132717),(1170,247720521641435143),(1171,37782953708079925550268453),(1172,53331616120840),(1173,4612140933121606918180),(1175,9408974511706595901630),(1177,4685896367724969664520),(1178,14610325770565971460142),(1179,33853944789827131569438764),(1180,33853944789827131569438781),(1181,15053047628335000698926),(1182,76473450268042321884119180),(1183,68725651497020),(1184,1071984270166646959),(1185,68725584339012),(1186,55530034888709),(1187,999917878961684551),(1188,999917878961037335),(1189,13221019656),(1191,1824027674583752780),(1192,1783495277937418316),(1193,140202162454711),(1194,906210194089666827543604756526),(1195,563012082606932016),(1196,53332622385169),(1197,122060220317767),(1198,122060219670551),(1199,4612194980717128228932),(1200,68726725247067),(1201,8117490733720645304465),(1203,53331616104480),(1204,47830903496711),(1205,68726255534157),(1206,2990405),(1207,463901001544548359),(1208,2089231806845254059076751080964100),(1209,56631426162767),(1210,936845489315389576),(1211,14462814868921438027822),(1213,1148538315999994054),(1214,454914145603756037),(1215,631416522428858306711823810598),(1216,123709890928846),(1218,563012083211083824),(1219,563012082606972988),(1220,55531042029576),(1221,37480722248671019093499948),(1222,569517707998561897618575900820),(1223,999917878961954969),(1224,62128917299232),(1225,8486475169636761649286),(1226,62129319985231),(1227,56630687957060),(1228,7969822190145161560199),(1230,62128917299292),(1232,572019281391935567),(1233,37480832969667857997201445),(1234,1842020078028251140),(1235,28413077566733106960080900),(1236,69826572378191),(1237,161084493905996),(1238,62126970576913),(1239,972895730301067399),(1240,55531511914516),(1241,52232909922324),(1242,391858252256043033),(1245,1153061708514517214),(1246,65287897906426778783105092),(1248,17593863946257),(1249,972894627769155719),(1250,572025879736934462),(1251,968373436022988947),(1252,8892253978219376681096),(1253,2597141),(1254,1062977070777794597),(1255,7969961801733610045576),(1256,8486502191785355886726),(1258,8302007711854148894868),(1259,140200014823574),(1260,13503584177088541343783),(1261,1040432681274646678),(1262,68010047315137820840108168),(1263,423386197419933718),(1264,84122639941766),(1267,1837528577726980174),(1268,38386715538020300621275180),(1270,4169428084752600719385),(1271,1842018980395655174),(1272,1148550411634647238),(1273,69826371084375),(1274,2535603286540910613948541442342918),(1275,563017029805056045),(1280,16617114660564635238629881849370001412),(1283,59928753053766),(1284,27204004159657838140555282),(1285,572025879535558743),(1286,454893802491289620),(1287,8191210153272293834887),(1288,8117540287062320873620),(1289,1837521980522930254),(1290,463926291520200745),(1291,14429642806),(1292,3800484172986658922534),(1294,454892702778163205),(1295,463893304023654407),(1296,1148557009174143198),(1297,463901001544704022),(1298,14026326024),(1300,56630687506451),(1302,33539064520742),(1303,463901001477644326),(1304,60480052543575),(1305,60480052568151),(1306,391843405828882440),(1308,54432000286740),(1309,572025878461669447),(1310,4649011904371877331020),(1311,62129185644621),(1312,47832447107091),(1313,563017029335531597),(1314,1918569481602930360324),(1316,69825297096763),(1317,423386197419933721),(1318,9408884439712303276198),(1320,563003286044188752),(1322,1148541614467629206),(1323,53332421533776),(1324,62127776063527),(1325,307043285955912527111399260236),(1326,38386900045993434027507756),(1328,53332622811168),(1329,309514329703929954547395837996),(1330,30829305680793252013326340),(1331,1071983720276615337),(1332,16980353230),(1333,572013781216305199),(1334,454892702778335252),(1335,3542193746401240399948),(1336,247606143699950350403966746630),(1337,572024230469533775),(1339,69824827506767),(1342,1044962121572753543),(1343,1918569482702643314692),(1344,1783478785128718412),(1347,391847256133115929),(1348,563003285440184340),(1349,572025878663061566),(1351,454892702644117512),(1352,391843406902665236),(1353,968375087236694169),(1354,4095641109555126394930),(1355,463904850171043881),(1356,463901001410486280),(1358,382835107062530056),(1359,680090276534099976),(1360,309519165997544756920166334510),(1361,14905532195049400811564),(1362,216195324652494865),(1363,3210048751038498021398),(1364,391851654179504153),(1365,549493036447842323),(1366,14647264289761727758386),(1367,423386199232012307),(1368,27808430148951558582222852),(1370,9445746397715535364256),(1371,1328595429071634469),(1372,3394583752918373408805),(1373,56631426146372),(1375,10773132750418941878293),(1376,55531914371117),(1377,31131795439656287464644612),(1378,179771359150084),(1379,161082346160172),(1380,68726725238869),(1382,201764276387884),(1383,38085295888475773427105836),(1384,279808000370424894123485380652),(1385,4612194981816908029993),(1386,69827377856572),(1387,255045269358156281734655688708),(1388,2576175538225075449395465706487852),(1389,572010485164728400),(1390,572019281593335895),(1391,382843355748802585),(1392,55531042127892),(1393,2089231806845364757556692634509333),(1394,563003286044237904),(1395,247715573369307155),(1396,222852783928994738480156295172),(1397,68723436593188),(1398,572024229798355023),(1399,454910295635566617),(1400,1013428127954239648),(1401,309515537338333352333466976260),(1402,68726255476821),(1403,69825901322327),(1404,25993897608793307228454916),(1405,382819713698390024),(1407,454917444138770437),(1408,441397847553171506),(1409,53331481591816),(1410,14646962510098753290244),(1411,222657547345936),(1413,562996686625349657),(1414,549493036112338963),(1415,563017030879060045),(1416,43985028849689),(1417,283753167957860360),(1418,143617668984422448746939432964),(1419,423386199433338905),(1420,68726725271643),(1422,68726724976693),(1423,1153060608667254845),(1424,855784546662424726),(1425,27203708975711765798461486),(1426,563012082741321813),(1427,62129789599789),(1428,47834124582919),(1429,55530706542662),(1431,436895898468458528),(1432,309519165997571786765207502926),(1433,563017031214809165),(1434,6375989316),(1435,13221224527),(1436,1013431976379195575),(1438,62125561405457),(1439,1013428677709955220),(1442,67627347927078),(1443,572019281996005414),(1444,558479892791279660),(1446,68725986926624),(1447,508950742586228783),(1448,14647106637931078631428),(1449,56631426015279),(1450,212944427136656475319624056836),(1451,13221568582),(1452,50583239294981),(1453,508950742452011053),(1454,14647097629632178044934),(1455,391835709247488007),(1460,37936372719621),(1461,14499388562457818710020),(1462,1148557008301703358),(1463,123616465476733266517180420),(1465,441403896880578610),(1466,311979932732338774043544043524),(1468,319793509446238244),(1469,1148550411634614455),(1471,68725584339004),(1472,4612176961917619044372),(1473,1876092),(1476,1015908),(1477,88859811120683203371794438),(1479,558479892791304238),(1484,1819484489450373164),(1485,26391030702085),(1486,118478493701241618152095750),(1487,62129655373895),(1488,3763586205431351590988),(1492,3689794720588882346055),(1494,15053115172981817532478),(1495,490917101146767368),(1496,2072676),(1498,2576081446922891215255984782090246),(1502,1992356458997481521156),(1508,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb410282c30505 0x29dc183801505de 0xe9c04a8251002e 0x2a439080f10f46) (w 0x4ec32340158012 0x54509840d080e 0x2c5c00b83a714ee 0x5608080090152)) (q (w 0x5c22084430409 0xf0405f8095077e 0x2a400483a7002a 0x1845da87a280c3) (w 0x94400a83bf0782 0x2a400b83a7012a 0x40c4ea40098012 0x5e10188c0802b))) (q (q (w 0x1f40a24061843a 0x25628484b48107 0x9ba04cc33f0645 0x2a02054c0db0576) (w 0xe144d140d58b42 0x40646c839281eb 0x2a82086c1ad0955 0x2964532413b89a2)) (q (w 0x60e11582bc82c3 0x12da12dc04d024d 0xc1c3c3428189de 0x564116858a8507) (w 0xb6600e87828557 0xbce209840b0e81 0x232a1a3c4910785 0xe4e13e8365842a)))) (q (q (q (w 0x244426c43a7950e 0xfb616d87b287d7 0x1e521cbc3970a2d 0xbfc14043ff8362) (w 0x11d6563818c8503 0x123615c82cb0c3d 0x2d2226ec2d70511 0x145e14d850983fe)) (q (w 0x197228ec38f0651 0x2adc0da4545870e 0x15ae0bf872e8ab3 0x1ca22d7c38f1091) (w 0x20522dcc7c30292 0x67c1404247848e 0xb6e16d874a8503 0x4a209ac1030269))) (q (q (w 0x13c3df404b8096 0x171e28787ee8b8b 0x1fba2eac4f315a1 0x14ae17081030a56) (w 0x1f722ebc17b04cd 0x13c0eb45db81b2 0x180622d83e08bfb 0x276a308c3e5131d)) (q (w 0x5a4578461f8516 0x196e0d68a2e8cb3 0x6da04bc005012d 0xa6c5ba41b78612) (w 0x3ee06780fa8cbb 0x19ae1c380570f25 0x148a339c05b0255 0x19ac19346858406))))) (q (q (q (q (w 0x2b34281466b8646 0x1a560a081548a07 0x120a34bc17f04d5 0xbfc25c469b8732) (w 0x8ac14846a78f36 0x1aae12a826a8d53 0x1b52356c0ed07a5 0x1ad600486b18a86)) (q (w 0x52a35bc17f1715 0x56203ac07501c6 0x1af622b86b98112 0x1afe10081f90a51) (w 0x12da360c0090da9 0x15e416384ef0b3a 0x10f435385350e4a 0x16763548a66896f))) (q (q (w 0x1dca353c089066d 0xbc60c48a1d05e2 0x1a241d68a3f0c8d 0x2eb419146a987a6) (w 0x1c7612982688e27 0x1d8417f84ef0975 0x1342ac44bb87ae 0x28d433e829b042a)) (q (w 0x9443ae827b04fa 0xebc532455981de 0x1cb614087608e43 0x1fd2397c0d70015) (w 0xb2c39040d781ae 0x3bc39989df07a6 0x1cce01a83d68e43 0x24d239bc0f304fa)))) (q (q (q (w 0xf5c3b0868906be 0x1d2e2a186e68d13 0x167c5ce47538012 0x1d66091832a8eab) (w 0xc9a3b1c63105ed 0x3b4025476b8676 0xf4c10e87248097 0x2802344c6890ec2)) (q (w 0x1c823b8c18102f6 0x1c8607789df0e66 0x122399c2510ee1 0xeb41e940498722) (w 0x32a3b9c4410ee3 0x99a2dec59b0b7a 0x2aba3c1c5bd0032 0x59c2ee4787875e))) (q (q (w 0x2ef41d783d28bbb 0x6843cf47938b7a 0x20e434947a38596 0x27e042809e8f67) (w 0x9b23eec0f3115d 0x13b60c0866f09da 0x19f23fac6091275 0x1a323c1c2510f06)) (q (w 0x40c3a7480584a2 0x20261288a228e9f 0x2caa40ac53907a1 0x14f438c4827870a) (w 0x20c610788e6905b 0x19b241cc05b0a39 0x14e4518466d85ca 0xc1c554483b8e32)))))) (q (q (q (q (q (w 0xb1c2d848498352 0x6a450c45b19022 0x215e164860690ab 0x208a42dc9bb0db9) (w 0x16f2411c84f09e2 0x70c526485d8f0e 0x221602989a490bf 0x1d0a029c0530fe1)) (q (w 0x283a448c4f3061a 0x14f43464899810a 0x15e410e84fe915b 0x22c629a8725115f) (w 0x1aa2460c39b066d 0x170c36246a98602 0x23864c886de8b87 0x25da475c0f116a1))) (q (q (w 0x28cc41e86170432 0xc8c00982f6907b 0x18cc54048f58652 0xb43f4490391ea) (w 0x2ec16147e99126 0xc1c3da490b8182 0x24560b784829223 0xa2248fc9a50c6d)) (q (w 0x227c422492d8226 0x24c60fc884e913f 0xf5a49ac0551289 0x2b5a187c0ed061e) (w 0x1aea49dc3071452 0x15419345498a92 0x198c2cf82eb128b 0xeb41b18447147a)))) (q (q (q (w 0x20fc4da881107ae 0x111e514830701de 0x24b2354c6a907ad 0x29c2de41c5838a) (w 0x88611081e2925b 0x10ca4a6c2ed12bd 0x103c2b444018802 0x25961f183d88867)) (q (w 0xf024bbc5070965 0x3042d0478f8f1e 0x260e0d08b1492f3 0x266e2d085bb0b79) (w 0x20524cfc34309b1 0x22ca40ac97306b2 0x94405d80c11306 0x25ce01f83189167))) (q (q (w 0x26de094895d0651 0xac02a825115f1 0x26e6092812b04d2 0x17c3f9820f03b1) (w 0xbb448249bf8302 0xbfc27784c493a7 0x27562298480898b 0x276e21f84f70afd)) (q (w 0x12ca4f1c4210fad 0x1b624f2c50f0626 0x76c14248e191c2 0x76e16b81170512) (w 0x1c6a4f5c45116d9 0x175a020c9f10082 0x21743c945d7856a 0x217620483328f27))))) (q (q (q (q (w 0xf0401580131015 0x27c6092812b078a 0x4a4016802f0959 0x24363491b9236) (w 0x2436b49f98d92 0x21d24fec6b113f7 0x153c09d438b8716 0xfd41e848758aa2)) (q (w 0xd0421449ff875a 0x28061a28a6e8853 0x28823a4c7490889 0x10142b64a0388a2) (w 0x28161728493078e 0x2d52507c3030645 0x286612880bf018e 0x162a50dc35d0e81))) (q (q (w 0x1cd21bcc15906f2 0x2fc5ae4a2181ca 0x6c418584ae9447 0x28ae1d583c0944f) (w 0x1472517c37502b1 0xdac18c4a33808a 0x12a42998aec946f 0x8fa254c4fb0606)) (q (w 0xb2447148e591ca 0x2936062862e948f 0x293e17384d10e45 0x158629b856104d1) (w 0x21023e4c40f0f91 0xd242404a5388a2 0x106e20d84808693 0x202a240c11713ad)))) (q (q (q (w 0x14e445c49d78702 0x1ab252fc2ed15c2 0x10542d383ad0882 0x197c06080c50176) (w 0x2b8413288328d5b 0x29d645c89870a72 0x1df424a4a7785da 0x4143bf477d880a)) (q (w 0x11941f0477f87ce 0x293e2098a4e94f3 0x29ee05e80c30b4d 0x12e425982270a29) (w 0x12e62a687ec844f 0x20d228ac05f1539 0x61c0e848358172 0xf420e8c807056a))) (q (q (w 0x2cfa541c3ad1632 0x16444dd4a8587d2 0x2a6e29a83d4951b 0x1a32550c0bb0b3d) (w 0x1d441df47f98ff2 0x154026893a8ea3 0x2aa618086429277 0x2724bbc31312ed)) (q (w 0xf5a1b7c0a506de 0xddc1ec4aaf8876 0xc409443778966 0x2ec4bc4ab3809a) (w 0x10bc210833692f3 0x206e189881a956f 0x12b43a18219159d 0x1343f14abd890e))))))) (q (q (q (q (q (q (w 0x2b1e16387348fc7 0x304565c2b31305 0x1d743cb85d70176 0x3ea567c25104fa) (w 0xab40a540fb82ca 0xe4c13d42ad828e 0x2b5e19d82f695a3 0xf722a2c3810a89)) (q (w 0x3745424af18896 0x7ec0fc826c950b 0x454087800a95f3 0xf257ec3dd021f) (w 0x7e4445403d86ea 0x26ba0fcc4cf109e 0x95c4c14375862e 0x26be11e8aa4899f))) (q (q (w 0x14a2552c38d0a41 0x25cc4bd4b098476 0x15402685a092f7 0x9ec2fa8072962b) (w 0x18cc47a4b1784fa 0x25be038896e9637 0x1f9a0edc24b03b5 0x95c15447e781ca)) (q (w 0x142c23088ee9657 0xbbc00c83c288c3 0xb9c3f048ef831e 0x25de25e89768fc3) (w 0xc8a457c8af0af9 0x10fc1bf857906be 0xcac0178310965b 0xdfc2394b3b8646)))) (q (q (q (w 0x1d6a5a0c43f167f 0x1cec14d856500c2 0x29f2030c54d0e3e 0x30c5584a7d897e) (w 0x2d0e18b83de9563 0x925a5c111050d 0x38c397402581be 0x2d460ff849a8e5f)) (q (w 0x1f525aacb530af5 0x5744e044218842 0x2d7608a83149383 0x57a5b0cb150c8d) (w 0xd3c17d4b6380ba 0x3045504027804e 0xd3e1ab881485f7 0x1fc406080110eb9))) (q (q (w 0x20565418a6e8fe3 0x124c4cf896d15ad 0x2b324b6c01d0402 0x1c7c4578a49043a) (w 0x27ce2a6844113e6 0x2a8637680090df1 0x70c4a0822b0511 0x1bec00486ee8387)) (q (w 0xc843e684828457 0x2d2c00547cd86fa 0x50422681529283 0x2b364fd86d482a7) (w 0x5a2d6c2ed0b59 0x14f444940178536 0x1b6454686de9127 0x214c4ec8742951b))))) (q (q (q (q (w 0x11dc531847893b3 0x1cc13e4a6394c2 0xeac570407384f6 0x17a42f7859b14f6) (w 0xf125a5c04d00aa 0x2bc41cf4ab19562 0x1e94175809895e3 0x20a430384290b4e)) (q (w 0x2a54469409989fa 0x110404c83cb04ae 0xc1c38f86d1113e 0xeb404c42eb907e) (w 0xb242bb87870e32 0x266183883f05d6 0x10a43d2833f140d 0xf2e10e875a85d7))) (q (q (w 0x4fc0ab489f8e3e 0x281e2298b3882af 0x1af22edc1710bb5 0x119c1bc46bd82de) (w 0xdde189837686f3 0x1d4254ac301155d 0x2ec355475185da 0x26361b8898c8d57)) (q (w 0x14fa49dc05f1275 0x8043cb4aaf9742 0x15a259cc2b515aa 0x2cba5b2c54f07ea) (w 0x81c5734b2f870a 0x222402a804d0586 0x10b4160814a9113 0x16ce2d981d28583)))) (q (q (q (w 0x2b9e14e829b04f5 0x20ba01fc451007d 0x1ba21a4c4530692 0x1d22417c0090a86) (w 0x113c23f4b679366 0x20bc37a444f8732 0x28ee1ae8a3a905f 0xd661ad83590eb5)) (q (w 0xd6e10a821d095d 0x2db61948ad7064d 0x117c34ac1650d29 0x106e226841a96e3) (w 0x2b824b9c97307b1 0x107c2014b75818a 0x129c3b041418282 0x107e22f85868807))) (q (q (w 0xda222fc02b0fd1 0x21fc1e243698602 0xf9c07f884c8ec3 0x102c209864e8fd3) (w 0x27a42e9822890ff 0x14f41d483ab0666 0x494442812a8ba7 0x135c5608ad4910b)) (q (w 0x2df621e889e96ef 0x185c58a876b0651 0x1406280867f0d02 0xf423b5c4650b05) (w 0x195c1954b85973e 0xc04494465785d2 0x1fae3f5827a9253 0xb0a17cc2f9078d)))))) (q (q (q (q (q (w 0x5c2b4496992d2 0x2b5200bc54d0f4a 0xd5c1884b879402 0x81c193832b0c82) (w 0x9c1054b8b823e 0x83c10984ae971b 0x11cc19f8564895f 0x25742564b918822)) (q (w 0x257629e853904fa 0x2cae2aa82c91655 0x14ba584c4d31611 0x10e409d44e189c2) (w 0x2e564ad87d29727 0x96a5cbc0550655 0x7f4472425b81d6 0x1072472c5210a4e))) (q (q (w 0x16ca517c105145e 0xd043dc45b38342 0x1ee608f81d48683 0x1f725cec553115d) (w 0x1bc14948939126 0x1e4a5d0c12f0262 0xd043a04ba38e6e 0x1c944d089e8974b)) (q (w 0x29461c68a509343 0x29f400581110511 0x2d0e0848b4294fb 0xf12267c259099d) (w 0xe5c2964ba7933e 0x15ac3dc875c872f 0x202416480e701d6 0x502296c1a90f3e)))) (q (q (q (w 0x196c10f4141889a 0xb2c10b84fd035a 0x1ee63f8886c889b 0x2352455c8ab043d) (w 0x60456748d58566 0x2b9c10a8508959f 0x1fe25d5c27d04f6 0x19b41e347f9880a)) (q (w 0xffa336c4050ac6 0x94439a827d042a 0x2aae12a8aaa87ff 0x2ece3578a9d0ddd) (w 0x27325dac0c50b45 0x1d024e6c4c905ca 0x8041364bb7963a 0x2eee15a8ad51773))) (q (q (w 0x1c7a56cc41115b1 0x3045744bbd8472 0x9a405d8a7095d3 0xdb61b683a494e3) (w 0x1d603a80d70015 0x35e06080bb12d1 0x16ac05687b70785 0x19b2056c6cd0f6e)) (q (w 0x60434886690172 0xd2e1a5836c874b 0x114c08b8af108fd 0x1b6c52686d486db) (w 0x13b63fc84ec8b57 0xccc06bc0d71109 0x11e4530840906fe 0x7c35d466988ee))))) (q (q (q (q (w 0x19b62658798803f 0x5122d5c5ab0d3d 0x10dc3b841458802 0xcdc55b82f88803) (w 0x3cc18483d685f3 0x1e6604b80ca8ee3 0x2eda3fcc46515f9 0xc450c4885900e)) (q (w 0x25a6128827b04f2 0x1eec0fa82210969 0x1eee084800a8443 0x133e13d84cf04fd) (w 0x2b2a3ddc7bb07b9 0x29361338a19856a 0x1eee3dd80ff07b9 0x132c3e58a050cd9))) (q (q (w 0x1f2e45184788cdb 0x20922a9c5530e91 0x261c52f88330562 0x10dc572482585da) (w 0x281627b813a9147 0x249443b82071609 0x944526827c90ef 0x180c4598a90924b)) (q (w 0x944077827d0342 0x1d8e3028762949b 0xb7e15a82df0acd 0x159e12885d71499) (w 0x175c33e88b30c05 0xa9c4b948b384a2 0x114c37942a787b2 0x14a419e85d487b3)))) (q (q (q (w 0x134447a433d8a46 0x17bc2dc49738996 0x23ec5a74a4d8b4e 0x3741f2813091f7) (w 0x1ae623386b89597 0x2bc602a80c1024d 0xf123b2c7650d75 0x10fc2394b058926)) (q (w 0x29bc25c4b4f86b2 0x14e41a387da976f 0x149a1a3c0c50a76 0x28da46dc4f911b6) (w 0x1dc3fb809d0076 0x24e43d24a37807a 0x153420782eb0866 0x22ba49cc43f0872))) (q (q (w 0xdfc23586170cfe 0x2aae2a88aaa977f 0x2d822a5c54b0d75 0x36c35d4bc19452) (w 0xcd422d897a81b7 0x25ee29e82de866b 0x2f0e27c88d90a4d 0xacc12988bd14e1)) (q (w 0x213a5e2c54d100e 0xe1c195484f8402 0xafc35d4bc78682 0x6460c886ba857f) (w 0x1aea0cec19d0d75 0x38435d426f84de 0x65e0cb86ba81c3 0x1aea145c28b0d75)))))))) (q (q (q (q (q (q (q (w 0x66435d428d851a 0xa6612f82988333 0xa4a14ac25f0529 0xaec35d429384be) (w 0x220e44186ba8577 0x1aea4e3c9c70d75 0x21a435d40d181a2 0x2c8659086ba90d3)) (q (w 0x1aea162c25f0589 0xabc35d461f8c3e 0x157612f855c855f 0xab2054c0a90d75) (w 0xb0435d42ad84be 0x2e8612f8ba08583 0x1aea056c25f0159 0x14f43ed425f904a))) (q (q (w 0x4e00980110786 0x76235dc3a10149 0xd8c3a44825847a 0x2f2e2a6857b0e3e) (w 0x3da5e6c86d024d 0xb6413640f78b9e 0x131424e42d9818e 0x13242938329033e)) (q (w 0xe440eb82e502f2 0x17441b88251096 0x13160e48519047a 0x15aa2e7c17b04d9) (w 0x30434b456b8592 0xa6c46c8b228d2f 0x2b5453985231632 0x1534599875b0ece)))) (q (q (q (w 0xaec40c82ae904b 0xaee0b4839c855f 0xe764ef872d07ad 0x2b52396c9e90ecd) (w 0x5ec15a81d303fa 0x1684530864683fb 0x1b4a40cc0c1023a 0x1bb438186f9140e)) (q (w 0x1af420e49df8d62 0xdf41c884830d26 0xa8a241c6df0a4e 0x29865668453022e) (w 0x20040ee83970a61 0x7243628289050a 0x120c0ed8a6109ce 0x2b3408b84530ae2))) (q (q (w 0x2d9c5a341db8d8a 0x31414488010dba 0x107423f83e70d3e 0xcfc1c886930d7a) (w 0x148c293837d0702 0x240ed81070dbe 0x2c840e486d908a6 0xed43708acd022e)) (q (w 0x76e36c81690d8a 0x1dfc1f38a2f06d9 0x17434f869302da 0x76c35981d700be) (w 0x1b8456686d908a6 0x8743a386c5076a 0x8341658211042a 0x152400f41db858e))))) (q (q (q (q (w 0x1b6c3d588b883bb 0x38c3eb82f8867f 0xf8c40d842715fa 0x19640268a2486db) (w 0x1f9416582c9054a 0x150c3708b390e6a 0x3940e4849f0d8a 0x1b8c4b282ff1082)) (q (w 0xdb6420811706da 0x56c23f837d1239 0xdb4359805f0252 0x39417f89810a96) (w 0x206c229884112ca 0x131c113436d87c6 0x145407283e0872f 0x15c422983970a92))) (q (q (w 0xe5e359836d0daa 0x1ec275842b06a5 0x1ec0a0833680f7 0xa6428a80e505ba) (w 0xdf41c885490d26 0xc9c48e86db05ca 0x17c1cb82ff1312 0xdb436a811b0d66)) (q (w 0x11454f407b8dbe 0x7cc0cd82210386 0x16741488a7d03e2 0x66e0df84bf0a92) (w 0x2e54144851b0f79 0x208424a8535142e 0x1b6c13880c5068e 0x97c2fd41c38f56)))) (q (q (q (w 0x66c36d81c30516 0x15c4229807b037e 0x1ee36f836d0daa 0x165425c84051229) (w 0x218c2b886df0dc2 0x1eac4d686930732 0x1b5422985490db6 0x66e03d86df06da)) (q (w 0x1acc40085c30385 0x66c1f080e50a2a 0x1b5424f807b0626 0x1b7c138845306da) (w 0x217c21582ae80f7 0x2e40ad869305fe 0x49c09489ad1312 0x279402f836d0daa))) (q (q (w 0xcc5c58a5e8337 0x218c37087b50336 0x1b6c2d587ab098e 0x1b5408d849f0792) (w 0x1b7c03d86e306da 0x254c371419b8392 0x46c2a4829900f6 0x2d820cdc19b0392)) (q (w 0x102c1d581bf8702 0xf141e183270646 0x1f3443e849c8387 0x293c21581c305ca) (w 0x16042a081950dc2 0x299c27782890bf2 0x70e17f861f018a 0xeac1d48a3f037d)))))) (q (q (q (q (q (w 0x1b6c4108b951312 0x27941f082ff0386 0x1b5430f80c508a6 0x12c450141bf86da) (w 0x1b6c52f86e107c2 0x187c06281bf097e 0x45c0cd86b31002 0x1b54138807b0dc6)) (q (w 0x1ee36f845306da 0x24d43e98a3f13ad 0x25120cdc6db1042 0xe041c3880b040a) (w 0x15220dfc3a90756 0x6fc19182ef149a 0x1ca0dfc48b0756 0x17a42f9859b01ce))) (q (q (w 0xbbc2a482510b72 0x96c24f81bf0786 0x178c0b141bf8916 0x39c17781c38b42) (w 0x4ac09383270722 0x66c0df805f123a 0x15243d5419b84b6 0x1e416041bf818a)) (q (w 0x16ec1f986e1066e 0xe1c0ba8ab10666 0x26b419186930702 0xc4c10385a1037e) (w 0x2f406180c50172 0xbfc36f84690336 0x6fe1b686d50d8a 0x6fc026898904e9)))) (q (q (q (w 0xdb436a819b018a 0x11a436f82ff0d8a 0x9f44b787688337 0x2eba0dfc53d0756) (w 0x24ac3a841f182f6 0xd1426c41f385da 0x8865e18b92840f 0x87610c821d0f3d)) (q (w 0x81a148c2350a4e 0x7ac5758b1d0302 0xabe4058b74840f 0x292c3d784030e41) (w 0x304160c43d01de 0xc3440783d085bb 0x6321a9c43b09e6 0x164422a43979356))) (q (q (w 0xf4601782c28733 0x16944a783cb10e1 0x2d0433a8679126e 0x15ea1e5c56309b2) (w 0x10bc4b14403843a 0x256421a89b6883b 0xa6c10183ca8857 0x10cc20787a51722)) (q (w 0x24fa1e5c54d0e3e 0x2b54269874105e6 0x11fe1c0852088ab 0x2ed2241c3e7131d) (w 0x4b2258c0c51702 0x25a2031c0630212 0xeac58644bf818a 0x139e31d8b3a89a7))))) (q (q (q (q (w 0x13c45e18a591689 0xb9c1c2832289d7 0x169c5518a448a37 0xcac1d5800f0246) (w 0xb9c1c28a43165e 0xc2c1018761126e 0x103c21989390f4a 0x14c62a68439087e)) (q (w 0x160646c820f1689 0xf822cec40d0891 0xb9c4d541118222 0xf1400e818d0752) (w 0x170e0628bb50782 0x17e63cf80310e69 0x516013834d0289 0xeac01780c71589))) (q (q (w 0x146c1e288651676 0xd361c682e70fc2 0x139a30fca230ec1 0xe342a244e78c2e) (w 0x1af659686468a8b 0x280c4f581830add 0x2cfa0c1c42d0b1e 0x80c5a8456f966a)) (q (w 0x1dfe55c87508e43 0x126446f85331659 0x2efc59d44998936 0x274c24a863b0a66) (w 0x1ebe20688df0c2e 0xc1426d8a230ced 0xdfc2998323092a 0x136e20687af165a)))) (q (q (q (w 0xd5e19583571311 0x1a6a33bc5630789 0x2464157445788ae 0xbb41a381890efe) (w 0xbb457787c31576 0x1a6e128848712de 0x1ebe01680351311 0x2c6a201c2cb0805)) (q (w 0xd9a327c6470c9e 0xd9e1ac84fb0886 0xf423dec2eb129d 0xf461958323001e) (w 0x3ae07380eb0b35 0x1f9454e802d00e5 0x16e42f485f301d6 0xb2c59c8856805b))) (q (q (w 0x5160a2814a8be7 0x2a323e9c19b0db1 0xb23ebc6d908a2 0xcc43d47e184a2) (w 0x79e0f386b2901f 0x174a0ccc1990d65 0x210c46645d3969e 0x11da42bc6ef0dd6)) (q (w 0x2a42fcb2f0892 0x8e4cc81370046 0x19aa033c0670d65 0x1f941c08ad7079a) (w 0x166c50c82910c62 0x1f740bf81810e66 0xacc1d683af04a2 0x2f1c55483268cd7))))))) (q (q (q (q (q (q (w 0x16f430380570036 0xacc335875d0b66 0x14d41d783ad0f06 0x15e12885d70fba) (w 0x14fc2a6887512a9 0x290432586870396 0x94439986030c12 0x2ea21d7c18102fe)) (q (w 0x15a43c984d107ea 0x154458e88d30cfa 0x19ae12887dd0566 0x68411a831f03ad) (w 0xc1c33583af0522 0x5fc02b82510bae 0x67c55343af8302 0x3bc25984b505fe))) (q (q (w 0xa6c47144b38a0a 0xee43bf866e8cd7 0xee644e82ed0c5e 0x1dfe085828d10a1) (w 0x8223c1c3630fe9 0x134445b487583b6 0x227600c892c90fb 0x1e404f48b98bf2)) (q (w 0x13541a08904813f 0x237e4d9844491a7 0x1452471c54313f1 0x26542e1876100e2) (w 0x1e3c4d88a3903fe 0x49a482c0c5176a 0x191c3b08b1500e2 0x26cc4ca83ab05ce)))) (q (q (q (w 0x245651c83c1078a 0x24664b485f90ec1 0x29e2495c32108f1 0x5c4034492d820a) (w 0x38e07182f880d3 0x1d20b7c16f08ad 0x84c2c0407582ce 0x115e27c8a0485f3)) (q (w 0xd9a2c0c40f10fd 0x5fc399430d861a 0x4e061801286cf 0x27ca399c4871235) (w 0xe94276487f8662 0x92612486b2874b 0x1aca125c24b0d65 0x64435941938326))) (q (q (w 0x130e26186b28323 0x1aca260c4c10d65 0x914359424f849e 0x90e12186b2848b) (w 0x1aca037c06f0d65 0x1ac359406d80da 0x19603286b280d7 0x1aca0cbc1970d65)) (q (w 0xa2c359428f851e 0x6ee0dd86b28517 0x1aca0e0c1c10d65 0x6f43594195832a) (w 0x7860f086b2837b 0x1aca0efc1df0d65 0x78c35941e583ca 0x71e0e481c683c7))))) (q (q (q (q (w 0x131a14bc1c9052d 0x72414c44c78392 0x7260e482928533 0xa4e15a81f115a9) (w 0x17c4062801f0315 0x7cc390897d1362 0x23443e8840f0666 0x2d52276c48b1286)) (q (w 0x2ac2de46b389fa 0x43610e810c8157 0x95400d88f10b79 0x1a34337826d0a7a) (w 0x71a478c11b0302 0x9944d841c78446 0xbb420787510fa2 0x274c33b8aee8447))) (q (q (w 0x2b7a48dc0c505da 0x31425884930cee 0x2bac0188af28963 0x6043fd89bf151e) (w 0x474567467780be 0x248c418493f941a 0x1a1a418c1d903aa 0x20f44ec83ad16de)) (q (w 0x299241eca29060e 0x248e01a830715e2 0x304093801104d5 0x1ffc26081e29287) (w 0x92c0ca81e2928b 0xa3c036894083c7 0x25561478a929283 0x2eaa05ac0130169)))) (q (q (q (w 0x93c35d496981d6 0x53c15f80828d77 0x20e070814d05b6 0x38653d8a2b0b4d) (w 0x11ec23c843f1425 0xedc1dd85a2829f 0x7d215fc181142a 0xaaa4c0c24b048a)) (q (w 0x263e0b2810508ca 0x23d223fc4f308fd 0xb0c32386370702 0x23d602a804d162a) (w 0x3bc4da84a50fc9 0xac450849998a72 0xe1c1c086469357 0xb9426f832b0b42))) (q (q (w 0x49c05c80bb078e 0x2f1226fcaf100be 0xacc00080c10ce2 0x12ec072828693af) (w 0x640c644bb8ffe 0xacc1298aeb04d2 0xe924ecc5eb0bfe 0xdb436e43a58996)) (q (w 0x2b0c018875486db 0x29b4178812704aa 0x1d563fd805f0302 0xbe0178033024d) (w 0x19b205bc143016d 0xf7a336c67d0172 0xec1ef49939326 0x1ffc4a040398072)))))) (q (q (q (q (q (w 0x1d4e3a987029283 0x1e824f2c24b03cd 0x1e8611a89850432 0x6e00e801b0eb9) (w 0x132c0e88b1d1191 0x19f41598366930b 0xacc38e43678eba 0xf541ae83d28e3b)) (q (w 0x2c24281852086bb 0x1344214856493e7 0x28f2501c48f13f3 0x28a458a4a05966e) (w 0x1d6c5a98a1a9423 0x121c414857b0e86 0x61c24b47438a9a 0x10f41874a1589ae))) (q (q (w 0x3945638586861f 0xc641f04a1b88ca 0x1dec55d89a28633 0x23fa3bdc48713a6) (w 0x14143b548ff84e2 0x235e17788d68ed7 0x25626081bb0129 0xf823e3c1a90f8d)) (q (w 0x1ec3e986c51442 0x1c8448347d388d2 0x274c1e283a91576 0x1eac410848715de) (w 0x156c06285410db6 0x2c7c57749078a32 0x150405686cd0992 0xfc4e840ad8d3a)))) (q (q (q (w 0xc2c429403f88a2 0x234455d8ab10f5e 0x1a763d586db090e 0x24d4194834f1079) (w 0x121c183893b12d6 0x16241b9803e8d9b 0xdce22883e312ca 0xbfc429c0e514a9)) (q (w 0x11440d4841704fe 0x106c2428336882f 0x269a1a4c3e30692 0x1c6429e83ad0d2e) (w 0x28c1a5809c8837 0x13bc11685270462 0xd2e232852a813b 0x19e033806d0015))) (q (q (w 0xd2e0b2834b0d89 0x16641a580af11c5 0x119417082aa815f 0x27f405788c48697) (w 0x46414340af8b32 0x23f208cc28b037a 0x2be56686c5015e 0x6f605f83bd07a1)) (q (w 0x1eaa242c1fb16b5 0xfd422489670a82 0x15c44708b2f08f6 0x14ae36f838d0792) (w 0x3340828b951761 0x15c436a86df071a 0x2386163898e918b 0x12fc48c8a391329))))) (q (q (q (q (w 0x1b7c207898f058e 0x231437086d50dba 0x23161e480af0236 0x441d485450655) (w 0x6c3ae83c50786 0x231436c4545818e 0x155c05448c5959a 0x24d64e986da8aaf)) (q (w 0x1b6c0ad81990aad 0x1b84207886908f6 0x33408288630b32 0x1b5436f8acd071a) (w 0x1b6446285d10ae2 0xaac3f3809c8333 0x25a42f445578b16 0x103c2a285b98b72))) (q (q (w 0x1ca448287db0d36 0x1b5436e86df0d3e 0x1b6405782510332 0x1a6e035810e815f) (w 0x1b7c2c582ab013a 0x218c2cc82a68fcf 0xfc42b88acd019a 0x512057c0af0332)) (q (w 0x1f441e282b10172 0x9e20782e5004e 0x14720a2c3f716e5 0x16c21a80e5128e) (w 0x1b120ccc9591382 0xfc408588631436 0xcdc17f83350c02 0x22543bd83390a36)))) (q (q (q (w 0x11842a087ab0db6 0x2bc28c855b0b1a 0xcd636a86dd159a 0x42c0f3819510a1) (w 0x79e08d86c50eae 0x187c2b2853312dd 0x9442898647126e 0xfce1f986a687ef)) (q (w 0x5c44e480a307ee 0x1a4c127806f03ce 0x11ec1be837f071e 0x130c2078519165e) (w 0x12720f3c2230db6 0x130c2718195004e 0x7d4286858a804f 0x33408282db07da))) (q (q (w 0x79c0ad80270ae2 0x2b3405782230db6 0x1b5419a86e10dba 0x17444348274804f) (w 0xcd437086d5004e 0x1f244e683c4804f 0x152420780c5176a 0x9c34f869d0986)) (q (w 0x1b7419a86e1081e 0x9e36c80af0daa 0xa9a057c28f13b9 0x1b8422883e70b1e) (w 0x2ba0f3c027159a 0x2e44e740af87ce 0xa9e03383e70cfa 0x1d7219ac3e71099))))))))) (q (q (q (q (q (q (q (q (w 0x180c2f48a23031a 0x8540d8800d0b4a 0x4243f287350016 0xad4159833501ca) (w 0x2bc3628173054e 0x1b7c3f48b2500ce 0x9c0f38acd0dba 0x15042648934815f)) (q (w 0xe5a084c6dd0306 0x14dc29d8807132a 0xb645bf826904da 0x158c51c4183949e) (w 0x12aa0d8c99508fe 0x83c257831b0f4e 0xbcc2ea833d0a42 0x6c42e1840b0ac6))) (q (q (w 0x293c38e8183056a 0x31408486e1164a 0x2b3436e86df0d3e 0xaaa057c027015e) (w 0x2c9413a410988a2 0x1b7436f88630dc2 0xcda057c6d5015e 0x60e2c88399083e)) (q (w 0x50419b850b0b05 0x50622885910576 0x2b320d8c2190365 0x9e01380af0282) (w 0x1f0c39482510b71 0x6ce0288836815f 0x21920f3c4ef0b15 0x2f02153c01b0eda)))) (q (q (q (w 0xd4c4cb83290682 0x23fa16cc307071a 0xc6e28c8571122e 0x1e7c124819f03bd) (w 0x4920efc2c705b6 0x166447e43358f72 0x2dc435c8336867b 0x6444f2435382d6)) (q (w 0x175432d85228323 0x30415a856312e2 0x1d743558aeb04ce 0xad423a439784a2) (w 0xe6633e875d0e3a 0xb1c25f879f14b2 0x15042cc86e10b0e 0x1194245838d054e))) (q (q (w 0xfde36f86c50792 0x41436d838d1729 0xfdc36f84650d3e 0x343fc43f78db2) (w 0x2eac0728b94883f 0x1b6419f838d08ca 0x1f8424583470dbe 0x1d741288729083e)) (q (w 0x46c06283f10d8a 0x2b34013849f07ee 0x1ffc4aa869e867f 0x15c446e8027067e) (w 0xcfe566833f04e2 0x66c3f088531285 0x127c245875f0d3e 0x1a7a0cdc6c504a2))))) (q (q (q (q (w 0x27ac3af82c70fa6 0x1eac36d8a750dc2 0x9c22886df0336 0x1a7a0cdcacd067e) (w 0x1144241807b80f6 0x2b34013819b067e 0xcfe3ff84808337 0x9e416380cd0b15)) (q (w 0x1c6c0cf880104a2 0x9c0cd85050ae2 0x15c448b876a87ef 0x1b6c111841f8a32) (w 0x9c0cd86d907ee 0x11444dd43f7959a 0xfdc56684618b22 0x5820cdc0270336))) (q (q (w 0xb20b0c2a7071a 0x1f241e284cb0036 0x1a8c128840f018a 0x66c2fd402d8dee) (w 0x11fe3ce833687ef 0x59c03b82490149 0xadc2f6861c814b 0x15445608abf0903)) (q (w 0x1fb4248856d0f92 0x1b6c463895f0996 0x66c20786df0a92 0x13b2264c6d907ee) (w 0x1eac43487650ade 0x17ec20785490db6 0x1522276c3c90336 0x13043c0450d8336)))) (q (q (q (w 0x9140dd81e48a37 0x50c4e341e58982 0x2a40fa81970016 0x2624022819103ca) (w 0x174428d82ff062e 0x20c1ee40a98982 0xfc423287f9125e 0x218c28686fd0152)) (q (w 0x13b4013819b0992 0x45402140a993f6 0x10e18b81c100ca 0x17a45a583570c09) (w 0x20cc39080190316 0x293c4c38af514be 0x1f5c36d87ab0d3e 0xfdc2a4875f08d2))) (q (q (w 0x2b34054819b004e 0x1484109823e804f 0xbdc265895703a2 0x18cc31e86131676) (w 0x2a61c686470c86 0x16820a1c3090091 0x26420c8c5f7012e 0x255a0cbcb4d1502)) (q (w 0x17bc0ff818d04ee 0x169c3ae867d0e3a 0xe620cdc7870f26 0x1cd406588fb130a) (w 0x17042fb88eb012e 0x141422c8582812f 0x90c11740cb8b22 0x14440dd82e3010e)))))) (q (q (q (q (q (w 0x9e01386d48377 0x2a5a0d5c1ab0bf9 0xc2c2e241c1911a 0xd2c0ad852a83cb) (w 0xaaa117ca170d8a 0x15c426280cd114a 0x215436d80090dae 0x20240728a97058e)) (q (w 0x2436b822f0dba 0x1b12117c6df004e 0x2411786d7067a 0x10d452889008487) (w 0xaae08b834a848b 0xf72171c8e1152d 0xb8c2b8824507e2 0x9c117880901ca))) (q (q (w 0x28aa122c6dd0486 0xa9c3b442e3817e 0x240f2c80903ca 0x103c482840f05c6) (w 0x90c1228aa10dea 0x1b7c11780270012 0x5a4155422f8db2 0x422121c22f0d8a)) (q (w 0xb1c07283dd08fa 0x90c54b88090382 0x1b74013822f08a2 0x1772084c0090dae) (w 0x5640428a690f1a 0x143c293885902d6 0xb843f7857309de 0x9c08486d9071a)))) (q (q (q (w 0x258a0b5c6c50216 0x11940b541c182e2 0x156c19e416b8dc2 0x1b6a0b5c6c502d6) (w 0x52c2a080b9141a 0x8be534833700fe 0x7d411783131259 0x15cc3ce83ed057a)) (q (w 0x9c0848165020a 0x1214465422f82d6 0x8be11786e08487 0xacc122c5510865) (w 0x1da411a8650862f 0x260c3cf87e51192 0x175c20782e3062e 0x46c1e48571045e))) (q (q (w 0x9c0b58bc904a2 0x168446a860282d7 0x5ac36c422f85c6 0x252428a416b88ca) (w 0x9c1f8869f0f82 0x23320b5c46502d6 0x39c50c434b846a 0x1b621abc515101a)) (q (w 0x1d7c0b5c6df02d6 0xfb62a085aa87bb 0xfde37083dd004e 0x42403dc07b0d89) (w 0x16da084c3dd02d6 0x5ae28a835710da 0x31439486970e3a 0x4241fb82510d3e))))) (q (q (q (q (w 0x1b5c36f802707ba 0xd5e2fd81098012 0x1a7a1eec9010b11 0x29fc54443f783ba) (w 0x11f62b886548867 0xd5c084894d04e9 0xf9c39c43578db2 0x1b12264c35708a2)) (q (w 0x13241ab807b0556 0x1b8412f82748557 0x9c1558271052e 0x426264810910c6) (w 0x247429384c70501 0x8f41c884c5101a 0xd5c0b4810884bf 0x2d62084c9fb0dbe))) (q (q (w 0x42436a42819736 0x132c5cf88848213 0x228c0db42978f42 0x166a155c38d14b2) (w 0x18c42d284891556 0x75411a817f05ee 0x17c15587fb101a 0xc24183838d1612)) (q (w 0xd5e29289f28557 0xc1c15584d1163a 0x17c3e08b111252 0x16f41b344c5871a) (w 0x1e5a1b3c2510fba 0x29bc2b244c98396 0x2da43ec44ed973e 0x1b12286c17f018e)))) (q (q (q (w 0x42400486d70636 0x5ec5a982d48637 0x14462b4832d0a66 0x74c29c82651511) (w 0xad416a886b16a6 0xb8c28683170a22 0x33449742d5881e 0xb1c16a86dd0ae2)) (q (w 0xc6c01385710ab6 0x15c40ee865485ab 0xb540eec3c9004e 0x15b216ac6d913f6) (w 0x144620787d1133e 0x14642b889171135 0x2436b82c70a37 0x17c3b445238212))) (q (q (w 0x75c1718bc90056 0xb8c2eb89830fca 0x103c5e48251062e 0x17c447785b28a4b) (w 0x154433a867b0b4a 0x15a428887cf0a6e 0x2e9c3e4452b881e 0x12040c7456f881e)) (q (w 0x14ac14d836503a6 0x124c2d988c8831f 0x1f442b685370aa2 0x1f22240c40f0ad2) (w 0x9f2295c40f160a 0x32212cc259014e 0x14ac12c82b71396 0x120414d836503a6))))))) (q (q (q (q (q (q (w 0x14940c7848b003e 0x11ea0c7c40f0502 0x966190805d02be 0xb4431585e501c2) (w 0x8040e981d9034e 0x103c14087d10ada 0x962070c1e903d6 0x197431580bd0bca)) (q (w 0x1f2439181a705a2 0x7fc10181d303b2 0x7ac207828101c2 0xf24292818f03d2) (w 0x9c08485190ae2 0x1b644fd852305aa 0x3862288586817b 0xb1c22c82bb0305))) (q (q (w 0x2f605e81090b22 0x164400480e10dad 0x146c08440e18212 0x14e418e84ac831f) (w 0x25fc13283c1078a 0xc5c43581d303ae 0x77420782e30a1a 0x24bc36e41d3804e)) (q (w 0x156c36c81d303b3 0x10ca0c7c465031e 0x2a640d4802b12ba 0x1f1a015c40f0502) (w 0xe0c2c441d383ce 0x245c23288f303a6 0x9c08485190ae2 0xc5c171898283bb)))) (q (q (q (w 0x7620f3c40f0f3e 0x7742ad802703a6 0x1b620c7c0bd031e 0x63a0e9cbc903ce) (w 0xb84369418f88ca 0x7a617086c483bb 0x63a027c04f0409 0x1040e3420583d2)) (q (w 0x2a5c36e40418e36 0x17ec084841f004e 0x47c4ae8a88838f 0xae54c81a90056) (w 0x8a413c8b6b0b95 0xf141df80a70a7a 0x1b74020801f0f56 0x9c400481090056))) (q (q (w 0x2f40e3840f0502 0xa0426780cd004e 0x15c40e3840f03a6 0x814013818f017a) (w 0xae00486d70db2 0xc6c20782b50659 0xfda0c7c02702f6 0x63c01386c50efe)) (q (w 0x7dc00486d70db2 0x71c36b418f8056 0x9442eb41c78012 0x15a4101856483a7) (w 0x11942ad81d8840b 0x9e40d482db0dae 0x71c20782050a6e 0x2401581f7017a))))) (q (q (q (q (w 0xae36c818f004e 0x216a070c1e901c2 0x2f40708027082e 0x164400486d708a2) (w 0xfaa015c1090056 0x75205ec51f1486 0x288c36e886b008e 0x15bc28880c704ca)) (q (w 0x180c2d288e70cea 0x9cc17181090a32 0x103c01388d50056 0x15a45a286dc808f) (w 0x9945bc40e1881e 0x12bc29c8a89077e 0x84c107840f0956 0x83c10980e10dba))) (q (q (w 0x11e013802b008e 0x1b6418d848b04ea 0x121c15f853e81c3 0x168c2af82610dba) (w 0x11c0c08691065a 0x11f2023c40f004e 0x9c023818f803e 0x38418d86d90012)) (q (w 0x11c29181c6808f 0x79c10888c881c3 0x103c1398bc9062e 0x14f412b80bc83b3) (w 0x232c12240bd8a6e 0x196c05e82791192 0x2f620782730352 0x7c57f81bf0f61)))) (q (q (q (w 0x6a405e848b090e 0x15c420781d90dba 0x9c01581090a32 0x11c07086d90012) (w 0xb1c2c283dc808f 0x15c448b81c70dae 0x42402385050a32 0x138205ec31b0012)) (q (w 0x116c239833706fa 0x156c49740e1886a 0x103c25e897701c2 0xac11880470a0a) (w 0xb8402040e18212 0x9c05e86d701c2 0x10608480470012 0x10405e82230db5))) (q (q (w 0x240138041031e 0x9e410888e6808f 0x16bc0e5853d145a 0xbb43a887b10fa2) (w 0x9cc02086db081e 0x1464013840f008e 0x9e05e802b0212 0x1b62015cbcd0c05)) (q (w 0x50436b4027804e 0x9e08480270012 0x1b52020c10306a5 0x11e3ba8027804e) (w 0x166405ec543004d 0x194035800a81c3 0x5e40ef85888283 0x2d344528397013a)))))) (q (q (q (q (q (w 0x38414a80bd0dc2 0x1eb41fa86c50dba 0x26dc02d8693008a 0x1b7c1c68991086a) (w 0x152c023869f0db2 0x1a6c0ac418f804e 0xe342c4822d013a 0x20a04ec6d90dbe)) (q (w 0xf84072810f0e6a 0xb1c16d8249146e 0x5740668693013a 0x1b1434f818f02b6) (w 0x11c2b880e10db2 0xb840b385568107 0xe344db805b0d26 0x184434f86d90dbe))) (q (q (w 0xb843f3409d804e 0x2740ad815d0d26 0x1a7c36c86df071a 0x33401380830c22) (w 0x1ddc0a340838ae2 0x10bc03c806500d6 0x1a7a04ec24f1392 0x1962066c0270eea)) (q (w 0xf8c01f896506d6 0x19ca01fc0270106 0x17e40b0408382ba 0x24ba070c88f0f3e) (w 0x51e24f80e1058e 0x1a7c362803f0dbe 0x11e36c80bd008e 0x39439a82c70b15)))) (q (q (q (w 0x63e287831307c2 0x6a653785130e81 0x9c3fc89e301c5 0x11c01f83e31036) (w 0x2c54193403f804e 0xfc05e833c808f 0x6fe3e5847a817b 0x9c01f8a070179)) (q (w 0x1aea01fc0270a96 0x1e634988a500f2 0xf8417f803b1072 0xfc5ae8115066e) (w 0xcda01dc02713c6 0x16c224807906aa 0x26dc23c8409008a 0x2f65a683c908f6))) (q (q (w 0xcdc087806b00f1 0xde203cc6930632 0x2843fb810f05b6 0x229412780790112) (w 0x2861be838f0d26 0x2241bd88030145 0x1e4127839b0a16 0x2f40ad815d0d26)) (q (w 0x1b844f1803b0142 0x150c36c8571019a 0x9a01dc027007e 0x6e405e40798e8a) (w 0x13a4297837d0742 0x1ff44c08571066e 0x63c34f89e3007e 0x1dd426080790d8a))))) (q (q (q (q (w 0x14143fe81f5004e 0x25601d803f012a 0x1b62050c86d0fc9 0x256013854b012a) (w 0x2f60f589371639 0xee04a833f0075 0xd24230814d06e5 0xfc01d859114a6)) (q (w 0x151c36d403b804e 0x2b3c3558676807f 0x1a5c2a386db0302 0xec01386c504a2) (w 0x254a03cc079019a 0x1e4308803b0532 0x152c013403b804e 0x23ec464403b8076))) (q (q (w 0xee232803a80f3 0x272204ac0df0015 0x1e7437040cd82e2 0x1b5446786de81bf) (w 0x27dc49b40df81be 0x1e7438b410f8f4a 0xca417f8110822b 0x1bba088c04500ce)) (q (w 0xfd41aa83c90b3a 0x2e5452d414d8076 0xe3436e810509e2 0xd54207840d031f) (w 0x11ec0a683f5086a 0x53636a8991071a 0x264421a810507c1 0x53634f814d0626)))) (q (q (q (w 0x2de07f80cf016d 0x19f457082ef0291 0x11ec0de8b3b0eba 0x2de05b81f481ff) (w 0x37c19b814d0dbd 0x1c5c1aa847e81bf 0x219c45d84070892 0x1bbc1c687ad1322)) (q (w 0x53601d83c90e2a 0x2c54157818d0d55 0x17c4009804d090a 0x53c09589b912a2) (w 0x10fc1c680c510ce 0x10143ea414f9322 0x6e63d68991086a 0x279c30a8199047d))) (q (q (w 0x210c17c8aa5164e 0xe3401d88570dd2 0x53c4c8843f0f5a 0x5843f241c78792) (w 0x4a436280bb009a 0xf6c0728117024a 0xcdc0e3849f0626 0xfc44c884350372)) (q (w 0x37c0a684690236 0x2c540a486aa82c3 0x10fc4a882af0bda 0x22820a4c04d0026) (w 0x6e623c837f0642 0x26e4009804d0292 0x157459780138256 0xf240a681610dd6)))))))) (q (q (q (q (q (q (q (w 0x1a2a06fc0df0236 0x11240a6c9670a82 0x1c5c20383390792 0xec1c6847b081e) (w 0x37c01d86ef1322 0x63e19c818e82c3 0x4b416180290f19 0x3fc1b0875704aa)) (q (w 0x2e5417783b714b6 0x19c0c7849f1676 0xf240b2810501f6 0x17b44a78405086a) (w 0x11ec20789510c7a 0xce421c8333071a 0x58434f8991087e 0x134a07fc6d501be))) (q (q (w 0x3fc36f418f8946 0x11240a6871681ff 0x66400680a8829b 0x10fc24f81bf15fa) (w 0xfd40b081c7029e 0xe344c887ad086a 0xfc406f83390792 0x2a607f84690236)) (q (w 0x1bac38a855d0025 0xf2407f811b0152 0x4e06f83390076 0x11ec1fa840f0299) (w 0x2a6597803b0792 0x33405183f310bd 0x1a640378171049e 0xdf41c7837f08d6)))) (q (q (q (w 0x2a601d83c90152 0x334051808908fd 0x1c5c0378171049e 0xe3c1bf85810d32) (w 0x2a423c847706fa 0x146401d86ef0d5e 0xc544f040a98026 0x63c0da40cd825a)) (q (w 0x28b452382290bf2 0xae44f481ed0aaa 0x9443ae867d03fe 0x37c3ab80cc81bf) (w 0x4143ce80fb066e 0x10fc21a83c90dc2 0x17dc2e6840f080a 0x5944a7862112a2))) (q (q (w 0x65440f86da819b 0x92c03f820b02f2 0x139411282bd0546 0x1b8406686c5142e) (w 0x37c3ab8165086a 0x17342fb894f0c42 0xf2421f840f12a2 0x6f406f86c50222)) (q (w 0xccc2e685f70c42 0x225c1e48951129e 0x103c21f8435165e 0x42c096407f88f6) (w 0x91c05b40cd851e 0x1bc12780a512ea 0xdf405bc1650d26 0x1fc07dc38f01bf))))) (q (q (q (q (w 0x1fe05480130d3e 0x2a63ae85090cf9 0xe3c34f80df08f1 0x1fe009807f08f2) (w 0x1b52051c6a70145 0x22ec08a407f80fe 0x37e1aa837f066e 0x101c1e184491255)) (q (w 0x272406f89f11016 0xf2434c824f02ce 0x11459780c50076 0x37e026805b00aa) (w 0x2cbc1e481491371 0x37c0dc80c50256 0x2cbc0958055009a 0x28a06fc6d5018a))) (q (q (w 0x1fa051c1671392 0x43a009c01301be 0x10e421f854d0446 0x272446080a280ff) (w 0xec37140a3849e 0x3fe147828481bf 0x3643b080290015 0x2072067c0b9019e)) (q (w 0x1ac194800b05fe 0x196051804500ca 0x19f43ae81ff0571 0x15fa06cc623037a) (w 0x2082087c2cb043a 0x3fc16385410e4a 0x45608286e10d8a 0x6f41de82c70e25)))) (q (q (q (w 0x414362811501fe 0x4c236847101be 0x1f9207fc40d081e 0xc14532800701ee) (w 0x31c1de83230606 0x284c08780a9017e 0x103c07f891301b2 0x37c1e4847108da)) (q (w 0x44406640bf8026 0x56c21a846f0d8a 0xe3405b86de818f 0x31c239837d071e) (w 0x2de06f8b41019e 0x27a404882e710c9 0xb2c593852711ca 0x24642bb86df0592))) (q (q (w 0x2d041e4846f0872 0x11cc1c686de8123 0x24606f80b70122 0xb9c17683bb155d) (w 0x9444f783d1144e 0x1f40c9893c818f 0x23400582bd03ea 0xccc19c83370116)) (q (w 0x260437080a9018e 0xb9c31f8b3a80fb 0x1fc11185f30a62 0x1f2045c2cb1682) (w 0x5540ac813f027a 0xb2404581050d2a 0xb1c2ba85770596 0x10d423784391232)))))) (q (q (q (q (q (w 0x2d04171815b0792 0x3ec239407d8a32 0x2dc06f809100fa 0x1f634f8013017e) (w 0x9a2045ca490e4d 0x1d0416684850fbe 0x101c0628a130c5a 0x13dc46d808b081a)) (q (w 0x23604588db11ca 0x11b404680650dbd 0xec0ad86e308e2 0x1b1422e815d0d26) (w 0x7fc2e14065942e 0x2d045da878f1362 0xec37180c500ca 0x11a408d83f10026))) (q (q (w 0xbb4057406580fa 0x2eac090832b05de 0x1ca41288471081e 0x26c446b408d8f86) (w 0x234048c2e3078a 0x1ca43e1825b03fe 0x1f4062801300ca 0x13c407040138daa)) (q (w 0x2942032ca470592 0x1f62a6838d0442 0xc5c3d28b410dbe 0x37c5c1808d881e) (w 0x2de3358b48815f 0x6f42998b2d1425 0x60431787a90ea2 0x165c1dc86da817f)))) (q (q (q (w 0x4c05784690076 0x1c2c43080be819b 0x4c1c680cd011a 0x126205fc0af01be) (w 0x126c44a866f0406 0x60417687511212 0x4c05f87090446 0xca2057c0af01be)) (q (w 0x1d42027c323009e 0x5ec15c40bf8302 0x19ba066c26904d6 0xbb431784db0e42) (w 0x103c5c48407081e 0x2bc28c83c90026 0x256c02740cf81be 0x13e21c84351682))) (q (q (w 0x13c1c2807f1711 0x42c06f80af0a32 0x33c05f82e30d8a 0xf2c5c4404f8026) (w 0x4c06780bf009e 0x13e06f80af0a32 0x188c28489331759 0x95435580cd04d2)) (q (w 0x22c01782ef10f6 0x11c4236891d1622 0x31402f851510de 0x1fe207840d0d3e) (w 0x75a066c43510f1 0xc429a850911b2 0x22c1e0878f0ec2 0x31402f8515176a))))) (q (q (q (q (w 0x2fc06683cb0d3e 0x13c1f8807f1682 0x4c23480df0d8a 0x13e05785190792) (w 0x2334294835f110d 0x28b40e681cb0f7e 0x19f43ae80a9090a 0x2a03fc38d0522)) (q (w 0x1774034808702a2 0x1a4c0e48063020a 0xb9c03f406382ca 0x11cc05f83c51366) (w 0x7941a64069871a 0x31425f857714b6 0x2d0405f82e300d2 0x1a61c684730872))) (q (q (w 0x1a43d288d500f9 0x69c51640699682 0x1f633e80a90ec2 0x15dc2ba80c70665) (w 0x1fe5a084730872 0xf2406f80690dbd 0x286401987e480d3 0x2ce41e58939045e)) (q (w 0x2243c440878e76 0x108c19b869308c6 0x1a7c0b280630862 0xe3c173807e80c7) (w 0x18c370407f8b5e 0x31425f82c700fe 0x9c41e4807d0172 0x37c3d18b4105c6)))) (q (q (q (w 0x2fc1718bc9010e 0x1a428c80df0f46 0x13e0278013019e 0x9aa031c4f90695) (w 0x2cb2034c2690a2e 0x5fc49b863505ee 0x81c575868d0cf2 0x7ac1298b1d0566)) (q (w 0x1f620484110a9a 0x3e203fc04f0da9 0x59c051408780e2 0x6545c6849c8113) (w 0xcda045c24b09c6 0x114c0b482bb06a2 0x103c37040a38b26 0x1d02057c6d50db2))) (q (q (w 0x2fe33e871d056a 0x2ba2063c2b50b9d 0xbda066c3030616 0x30413540cf803a) (w 0x2e5a067c2f7019e 0x296445540d985de 0x180a07bc2cb042e 0x75a07dc2b3056a)) (q (w 0xb9c49b40ff91ce 0xf041e285650752 0x44601a8328821f 0xf60ac803d1185) (w 0x283a08ac0d300cd 0xacc09d413d86fe 0xf608b803c827f 0x5260d282f903ad))))))) (q (q (q (q (q (q (w 0x5360738393111d 0xb320a8c16301ad 0x269c060867d0e3a 0x1864314889f0e3e) (w 0x1c7c44f823882ab 0x2c5459441598882 0x1cc419980bb1216 0xe342368a951502)) (q (w 0x2a54199416181de 0x3bc33e87711216 0x3bc12883a682cf 0x1ffc25a418f856a) (w 0x6963ff84dc8333 0x2d22033c0670259 0x1ffc143412d890a 0x34c04a41b9851e))) (q (q (w 0x5943bc8066812b 0x19e06e828f0206 0x180a037c06f0111 0x45409a40d391d6) (w 0xfa4147816d002a 0x40e22c86c2802b 0x55a08ac4870db5 0x4fc33e409b8136)) (q (w 0x21f421c843f110a 0x211c2a68a6b071a 0x22dc3198972827f 0x21f421c8951019a) (w 0x4fe09f8847071a 0x26e0fa809b0559 0x55e34882650ad9 0x11402d80890d25)))) (q (q (q (w 0x6f610c84ac8113 0x1faa0e3c46b1205 0xb2c23a41cb8b62 0x1684088827c839b) (w 0xb2c301886d162a 0x944032838d01c2 0x6436f86e30223 0x94413480bb0f2e)) (q (w 0x124c32286bc83b3 0x15342088409124e 0x1e5c128873b15aa 0x1e5c0c381d883bf) (w 0x61e34f86d9007e 0x38415380650399 0x94413581ff0dbe 0xe342428110839b))) (q (q (w 0x1b7c088c0bb0182 0x15620e6c1cd03b3 0xd45b641e585ba 0x21b458a827d03cf) (w 0x7a630186330b42 0x73636c81cd0dc5 0x17d40f681b51459 0x39c30d859f0572)) (q (w 0x6d60ff8bab01d6 0x3ec050c2a50141 0x6d42a682b30806 0x96c1358a1d03fe) (w 0x7340ec81ed84a2 0x87410888cc839b 0x1c541c680e10486 0x28430141cd839a))))) (q (q (q (q (w 0x7360e686d88143 0x3de128821d01ed 0x10442048a730c85 0xacc25c84cb0c0e) (w 0x73434f41d98a9a 0x641604187830e 0x1e5c13486e50dde 0x1a20e6c2510e52)) (q (w 0x384088802d01ee 0x79437b86e5071a 0x734115801304a2 0x2682016c1870026) (w 0xf0c1c384350752 0x3400d80d915fa 0x7b437881ff0fc2 0xb1400487290fb6))) (q (q (w 0xb438086e70e0a 0x360c383f104a2 0x1a84004804f0d45 0x360c3800d0d4a) (w 0x1942788b2712e1 0x1e5c00c844d071a 0xb612882690176 0x1cd409c886d0bb1)) (q (w 0x244c16482a90872 0x2ec3cb80190aaa 0x1b7a027c25104d2 0x194096402d805a) (w 0x944226813f071a 0x21b4581895080cb 0xed403286de80d3 0x4c566402d805a)))) (q (q (q (w 0x2332016c02d00cb 0x1b8a07bc21d0cb6 0x804498402d805a 0x9a400c80bb12e2) (w 0x2a2088c2510f2e 0x13c45238251089a 0x26b448a80ce8153 0x58c59984cb0ac6)) (q (w 0x2a42a68847104a 0x180c3198111066a 0x13c452386070bca 0x180c4bc8251089a) (w 0x291c5138251089a 0x7ec34240a989e2 0x291c08880a9025b 0x1c0438284f1089a))) (q (q (w 0x1a7c0068251005a 0xca401780f8801b 0x1f7c58a843d024e 0x17341c6826904aa) (w 0x44611f8872805b 0x2c54581886502ba 0x276c321802d0176 0x169411c860b10e2)) (q (w 0xb630186070c12 0x124c4e0823f0a51 0x18341c68b3b10f6 0x1b8209cc59f0c76) (w 0x4e4538413f8d6a 0x9a405d82670032 0x14fc52b83b2830f 0x7360c685e90912)))))) (q (w 0x14fc11f8a5711ed 0xba424984910a52 0x219419480331382 0x2ec0e68187009a) (w 0x1c9c13382690032 0xe34016855504a6 0x67 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(4,712789),(6,76775644991574216284741672),(9,968390474627194920),(10,1013427026428895272),(11,4686035995257410584622),(13,37936842579973),(15,8412152194057900466201),(16,7969822190145161576581),(17,65288783404191010264350866),(18,8117540287059971874949),(19,2089172),(21,143617668984422439949571260420),(22,172882219708819503266442215094091616944153),(23,39034340671495),(25,11601929377269083231121393021835656671529479241753),(28,118761685328007),(29,2089175),(30,8486502191233922162848),(31,1744996),(32,9408758316381741719697),(33,1040449721154461736),(35,1787967539536666642),(36,62127104729095),(37,391835709717291015),(39,38386973711363192876605465),(41,238713322386694149),(43,2535581001202573302387110565978136),(48,572025878461775924),(49,572019281592967209),(50,116554742538280),(51,117110270533672),(52,2576106208745401009439115808145412),(53,79723788017704),(54,84121834528808),(55,1085487367232561192),(56,56631425687559),(57,88859811125191751070040070),(58,990909028627521670),(60,311995045006082753008345907222),(61,8855477610603995136054),(62,2576175538527085525350891032846377),(63,118211727859765),(64,118478530806414892184436742),(65,53327991832593),(67,84024144933895957916082194),(68,1085487359648276489),(69,72846340952472484526268456),(70,8855009181259247820853),(72,227806658857729833640933883910),(74,117108257235078),(75,36264914493380496962117746860115997359175792525316),(76,38388006958739093010702380),(77,343041516395789586106238382302100762796085),(78,72845639868082702519509032),(79,7674768860557446545543),(80,16948833462204113462208488191410880516),(81,9335137992517053268183),(82,936843839980765224),(84,314470925933352358087085096985),(85,3099426816347825291268),(86,633901772789592457176624316469),(87,138553499222109),(90,382844454790438917),(91,4686031501553253597228),(94,309518863434048459936100737077),(95,309512213530320777191709065236),(99,562979093499682836),(101,140203907670241),(102,31133160611322576867893269),(103,802215371701812099755593318425),(104,65289927187891973176582196),(105,26296276646654006083641348),(106,29319956398883712532529156),(107,15089828494601804316697),(108,46734613094405),(109,10268876852),(111,1761406),(112,279805280065843718887833927705),(113,981903480318443653),(117,1751930493294796804),(122,307042983687550624507871477797),(123,4169428084749983195183),(125,1783494176009527342),(126,100615582834820),(127,277316099921608229407858753544),(128,572024230469533743),(129,140203907621047),(131,141303419248764),(132,17114726612),(134,463924641380343855),(135,2535603291679657148182740796276756),(136,555391335770963871959366769854627329671184),(138,15301664867),(140,968374534258720808),(150,62129789444141),(154,7969822202790015082632),(156,692764319159700521915521821017525256643905489316515725316),(157,37783101318059662709833774),(158,56631359037508),(159,1015895),(160,80274080735272),(161,62128245579783),(162,53882311630898),(163,347129889627015740263326677449753797918745),(164,572013780679335944),(166,38083414068363281817608211),(167,2576145823432264988253971714146329),(168,1012721998336620022627687407632),(169,1013430322749120654),(170,21104029967045927367828542707693166617),(171,4612172462718655569941),(172,38388006868658302424105004),(176,18777313069430209227131478189413933081),(179,1967626491485638699719107023380505),(181,20771479556892768090213700853664260100),(183,1153045214430617745),(193,1148550411231789246),(199,38085775395725952768450585),(200,119989651124386389173518340),(201,95118829854760),(202,125905692565544),(203,14610384318460303433760),(204,1071984270166646824),(205,296333799213776940494682828504375551379489893390532612),(206,101166680678452),(210,1040432130780479528),(212,20771134768315858466097421907279626286),(213,56628070391815),(215,88255274419400942389723140),(216,33549831559837081724575750),(217,62126970511365),(218,20605102891491077868082918441514745860),(219,27204041017110589860069415),(220,1040432129505411112),(221,1148544910317723688),(222,499956190064197679),(223,37480279454750158468251680),(224,8117490733720175542417),(225,3541923490836615577604),(226,127006345191559),(227,247617327813501966341865308230),(228,101717039816745),(229,633902377325933420680353079318),(230,11145087458782325215402816682407229950603907186692),(231,14905478150204336472081),(232,563012082606710829),(233,562980193548214313),(236,2576175538829464572208891725987884),(237,572025328839942191),(238,1148556456263385142),(239,21104029984379203501141716811253194770),(240,8560118009300832780328),(241,72846340952451042572828712),(242,314467601165946956575693668377),(243,97926681115923514774315012),(244,16617053813335824283618610006810836996),(246,2576118589959404057190878809366548),(247,220455974060076),(248,490921499461754888),(249,563005484463267876),(252,572019281996062765),(254,4686035973815725793318),(258,68727664771117),(259,110016861775403971802210345),(260,572024230469156911),(267,30239925592079),(270,61026586763311),(275,9372026980913873797318),(277,139652339761278),(279,309512818251381413798393987076),(284,283758665985802284),(289,4649088457317393342510),(293,132503030833192),(295,132503030603816),(301,30238247649287),(302,69827377356839),(303,8855477549019665997841),(311,846777896022474804),(315,119687825367244666030006296),(321,572019281996062807),(325,101717106917416),(326,101717107744820),(327,101717107744808),(328,4169324478868675223593),(329,4686035973815725793288),(330,101717040627765),(331,2535603291981925487562397982302249),(332,101715026550825),(337,8191178623127905370262),(338,30829748429675369062522886),(339,508960087898234885),(341,1393950398656666437055989301913626438904651801),(353,224851335888900),(359,174830805049398),(361,4501460462632102674469),(363,12819292332),(364,309521886228271399666941878297),(367,563017027187785773),(373,69827377602630),(376,55528894136325),(377,37782363340203724858834988),(380,69825900978223),(381,1769943792292634630),(382,15302434957),(390,572025879065714767),(391,4685936918815997894663),(395,563003285439995957),(409,224306412503116),(410,14646962521644095184916),(416,68727664648261),(419,454917993894682649),(423,56630687965263),(427,20937876514619975096159613612529623048),(428,69827377635407),(429,56629546967087),(430,47834259382294),(435,20770952211765379494974515999617990660),(436,4058707082415199346702),(438,1013428127953371161),(439,7637744768020833730696),(440,118761685901462),(442,1040450275608289415),(443,1044962121640239311),(453,508967237811183693),(458,9482765964655509372982),(460,309515234996215998633901981700),(462,70126220505419381507285014),(463,123709689569425),(466,65289853135177458309832745),(471,170159960570687326689360508631059458727960),(492,1026944425064693846),(501,33853944789819433645621292),(502,1139527264158261289),(508,563000536124137532),(509,3542193743102302847003),(511,255033179546553311831286497284),(512,53332421566486),(513,572024226576769071),(525,255044061059634071796221026329),(526,7859236316688711581841),(528,14899962069),(532,6241755206),(533,64983341832942181847015432),(547,4649043430118823223321),(550,572013781216280623),(551,68010194893611054184792209),(554,2576175538828874190838386907365422),(555,38388006967750691788636218),(558,120411020517526),(559,47832446869511),(577,1013431976378949785),(578,62127776178221),(580,213861857525859),(582,38387969849055071787474988),(583,237713202851774116047855476780),(596,69825901371471),(600,4612176966317813178393),(601,77077913376038250873282585),(603,70126220757660545743331415),(604,572025879736918108),(605,69822255308792517060386856),(608,132506789404712),(609,132506789388328),(610,20937876514616649996771352375047036953),(611,131957033566249),(612,2213857015964998377511),(623,36558151411956187476448152720309952534),(627,30830929201459865328386116),(629,572019281995890735),(630,2535603291982183769008725134245959),(640,2555860942179922658157415312334866),(641,38085258954455229361668140),(649,563000534513369133),(654,53331011706888),(662,4685936895723972141081),(674,4575301483770797268997),(676,1876020),(677,1744948),(681,38387933104204405648506956),(684,30830818381368988665061396),(688,563017579627978772),(691,37782141857665005685907481),(693,314455812589526081664652034054),(717,213856219611140),(720,218254266122244),(723,222652312633348),(724,3318039),(726,59380406648917),(727,53330877685777),(729,247725470450524196),(730,68726724984883),(731,1783487578738401321),(733,1783494178157273166),(735,2662705),(736,3252501),(739,1148544913472348343),(740,3186967),(745,172884213550892417266390405701732030316568),(749,990895282383364229),(754,3318049),(755,3350817),(757,3219749),(758,3252517),(760,3350821),(761,14905541237433698803765),(763,3252519),(764,34088551882759),(765,1015860),(767,216057927548972),(769,217707194990636),(771,222105241501740),(772,224854020571180),(778,3350833),(779,216060075294796),(793,3252549),(794,3318085),(796,3187015),(798,3252551),(801,222657145061452),(802,14647120165776485146642),(803,217709342736460),(804,14757823148216879308818),(805,218259904036963),(806,224307217989731),(807,2271877492634384626566694634569744),(809,222108194734179),(811,68726255362056),(813,56628540219439),(815,3318109),(818,68726724984891),(819,3318111),(820,309514329740850451647054479385),(821,69826370838587),(822,534854476883373738474619723829),(824,18135842856281025699545094),(825,17593863929873),(827,309515537153829871254816047108),(830,32989040254996),(833,1787976885586771972),(836,38387527302855832113430532),(838,454896551270432809),(839,4612194980714644938793),(840,563009333827960868),(843,238718270792998917),(852,4169419075903608242180),(853,29139474259987),(854,8214690355266556165292223898001429),(856,2072660),(857,572024229798363183),(859,727939572700690847966047551493),(863,62127776047141),(864,1736791),(870,311998672964313385240023711769),(872,47832917008403),(908,56631157776466),(910,68723436593172),(911,69827377741886),(915,382838957635182617),(916,382838957366747161),(917,56631157776406),(918,314474552969038610054706028588),(919,14295408774),(920,391843406298685460),(921,463926289104052231),(922,34088551882774),(923,423386197420032007),(925,69827377725500),(926,10268893316),(927,8302007711854148894856),(928,3320765255823988736044),(929,314474552710833739215743172652),(930,1745020),(931,1015892),(932,3542202753600629358668),(933,139103254085716),(934,10805780576),(935,1148519072331514009),(936,55531511914532),(937,123153624596567),(938,30527369432344319551021076),(939,101708449775640),(940,360325355799781397),(941,69827377872990),(942,30240126828564),(943,15101255833),(944,414377900196921350),(945,30226466282644251840389124),(946,101708315557912),(947,69827377872958),(951,999917878961578119),(952,51682885427207),(953,69825095983126),(956,14295687315),(958,77380587354569826074599492),(961,33854018585813373099032620),(962,572019281996005438),(963,51682885427219),(965,84122639843460),(968,33854018585810625662386222),(970,2140029502323630850052),(971,32989040255012),(972,48854727042712331440346837525182193668),(973,572010484829143110),(974,16980336855),(975,34088551882790),(976,4612194980714175127593),(977,571987392802971689),(978,69827377856604),(979,54431530385428),(981,15301517381),(982,62128917282848),(983,55531041775623),(984,55531511914578),(985,79172421058601),(986,38487470710809),(987,1026920776303419446),(989,999917878961709188),(990,14942434725583399936070),(991,62128917102600),(992,508960088904769561),(993,382836208453320729),(994,563000534983155732),(998,633893310382813228819342893076),(999,68725651431484),(1008,252569994295902161458660843524),(1009,30238717452295),(1010,30240126844950),(1016,247727118711201797),(1017,454892702174330888),(1018,33854018585804027250196524),(1021,454892702174330905),(1024,127004800630824),(1026,454896551404675113),(1027,563017031214342189),(1029,3136320334185749331972),(1030,26391030841369),(1031,3173159765939943784452),(1032,495452589698629654),(1033,62127104794641),(1034,2535568624522595602140947095846982),(1035,572024230469492830),(1036,16118796218247631296296920847959080966),(1041,4685981960860659916841),(1042,572025879736991852),(1043,55531847393350),(1044,38387490413869084560539692),(1045,56631157776422),(1046,56631157776435),(1047,139103657705574),(1048,309518863470797812551794163720),(1050,972894630654484501),(1053,60480052510807),(1054,2555860939762476887834575279169540),(1055,56630687752199),(1056,1013431976379195542),(1058,56630687973398),(1059,572025879736934494),(1060,463918594066292761),(1061,62129655119889),(1063,4685981958108189401125),(1068,131951059410985),(1070,15053106167432971141196),(1073,2072628),(1074,62128917086216),(1076,6788964824610383765556),(1077,31131979875570177766735876),(1078,1787959290313760772),(1079,22542136057876),(1080,69825498669118),(1081,123314603001751481291939888),(1082,4686031508153813434415),(1083,123627312153226566145671193),(1085,3173083187703512612868),(1087,314474553042879636692636508204),(1088,15089684372816524361732),(1089,14429610036),(1090,2535603291982183741980529763196974),(1091,37480722248671019093557292),(1092,1842018980529963033),(1093,59380540940324),(1096,508963389520404559),(1097,47832447131655),(1098,53332421550148),(1099,572010485097603104),(1100,8191210153272293859463),(1102,3099219650765100589062),(1103,69827377741871),(1105,563003285842878544),(1106,1318928),(1107,26391030824985),(1108,4169419068205819101221),(1110,454909196123938857),(1111,110621398517234025747955790),(1112,110621398472192531379150926),(1113,309503145848709327832360493081),(1114,22542136057878),(1116,207992666979528472166138044437),(1118,572025879736918076),(1119,123616428434603792144596998),(1121,122060220711095),(1124,567488191557648428),(1125,567488191758975020),(1128,68726255427661),(1129,563017030543646797),(1130,68725651234869),(1132,69827176046639),(1133,572019281391910959),(1135,105784551419031454325784596),(1137,139102583701558),(1139,4132331908230449299472),(1140,486444287844851717),(1141,1787976884513071108),(1142,1085494518219399313),(1144,46245139234421806358503465),(1146,2292159900424426170606615120723977),(1148,56631426277455),(1153,247617327813474943094565208134),(1155,9335137925437782925337),(1157,1842001386330562566),(1158,96114288681857373186736174),(1159,1751951388109856789),(1160,463918594938707993),(1161,69825297080375),(1163,141295700902000),(1165,4612149944720048955417),(1166,43985163067417),(1167,1463717709329129476),(1168,572024229395554336),(1169,1764745439023238241396491630592018),(1170,309501634506904309066553769988),(1171,37782953708079925550268453),(1172,53332153065480),(1175,9408974511706595901630),(1181,3800470679780029833225),(1183,37782658352987170354241561),(1184,69823399006939383589814312),(1186,72846303851798961427906600),(1189,13221019656),(1191,1824027674583752780),(1192,1783495277937418316),(1200,68726725247067),(1205,68726255534157),(1206,4132561611055247695909),(1208,2089231806845254059076751080964100),(1210,936845489315389576),(1213,563017029201076269),(1214,454914145603756037),(1221,37480722248671019093499948),(1222,69521204589642911155667092),(1224,62128917299232),(1225,1035946675980648582),(1226,62129319985231),(1228,3800475183379724541977),(1229,309513120224451282288920018948),(1230,62128917299292),(1231,13429734148748914237484),(1234,1842020078028251140),(1235,28413077566733106960080900),(1236,69826572378191),(1237,8117540287060441727037),(1239,508929300431577105),(1240,55531511914516),(1242,391858252256043033),(1246,65287897906426778783105092),(1247,454892702577008665),(1249,972894627769155719),(1250,572025879736934462),(1258,9445746396616225120416),(1259,2576175538827914847540069577990149),(1260,118781573913544846685339688),(1263,558499136124125238),(1265,17114554581),(1268,38386715538020300621275180),(1270,4169428084752600719385),(1273,20937876514619975096159613612529664041),(1274,2535603286540910613948541442342918),(1275,563017029805056045),(1276,563017031214538822),(1278,2072790),(1279,51133398310982),(1280,4021822604766240997454),(1281,170161456479554950114239618792342096896044),(1282,7268584671377546231884),(1283,123709488275639),(1284,27204004159657838140555282),(1285,572025879535558743),(1286,454893802491289620),(1288,1787985682753593353),(1290,563005485335617581),(1291,14429642806),(1294,454892702778163205),(1295,463893304023654407),(1300,56630687506451),(1302,33539064520742),(1304,60480052543575),(1305,75323056635921),(1306,391843405828882440),(1309,69827377619015),(1310,4649011904371877331020),(1311,62129185644621),(1315,69826370822199),(1316,69825297096763),(1319,68727060734029),(1324,62127776063527),(1326,38386900045993434027507756),(1327,563012082606972948),(1329,37782510954677715259981856),(1330,30829305680793252013326340),(1335,3542193746401240399948),(1336,247606143699950350403966803974),(1337,572024230469533775),(1339,563012082606972981),(1344,1783478785128718412),(1345,563009333156831302),(1346,123709353918617),(1347,391847256133115929),(1349,572025878663061566),(1351,454892702644117512),(1352,391843406902665236),(1357,67625804152854),(1362,62129789829217),(1366,14647264289761727758386),(1369,21442624430087),(1370,9445746397715535364256),(1371,14832804046),(1373,56631426146372),(1374,311994743623349224523654709292),(1380,68726725238869),(1381,7933059319581545537686),(1382,1753300),(1384,4648854256392002174998),(1385,4612194981816908029993),(1386,69827377856572),(1387,11953940565911451246596),(1388,314474553005990655443782287404),(1389,572010485164728400),(1390,572019281593335895),(1391,382843355748802585),(1393,2089231806845364757556692634509333),(1394,563003286044237904),(1395,33539064520726),(1397,68723436593188),(1398,572024229798355023),(1400,29138736037893),(1402,68726255476821),(1403,69825901322327),(1404,29140346839060),(1405,382819713698390024),(1407,454917444138770437),(1408,441397847553171506),(1409,53331481591816),(1411,222657547345936),(1412,563012081197359145),(1413,562996686625349657),(1415,563017030879060045),(1417,283753167957860360),(1418,218254735982601),(1419,118478493705750165850341382),(1420,68726725271643),(1422,68726724976693),(1427,62129789599789),(1429,571990141984759834),(1432,309519165997571786765207502926),(1433,563017031214809165),(1436,572025875844210733),(1437,12027736550504988786756),(1438,62125561405457),(1440,69825498677327),(1441,1040450275608043655),(1444,558479892791279660),(1446,68725986926624),(1449,56631426015279),(1451,13221568582),(1455,391835709247488007),(1457,1297059234885861385),(1458,68725852823612),(1459,29017724939481407440912404),(1462,11953940565910712549380),(1463,123616465476733266517180420),(1467,572025878931587117),(1469,1148550411634614455),(1470,572025878663061551),(1474,4169450601101000327247),(1475,314474552452543293387327520828),(1479,558479892791304238),(1480,563017030140936269),(1484,1819484489450373164),(1486,110621398472192531379216462),(1488,534845108999723981187220381749),(1489,232759024621528839717696741380),(1490,309521885379608566890307633196),(1497,76774611649632621593542664),(1499,2576175538829464567721237097857100),(1500,490925348289355796),(1501,572025875709927444),(1502,38388006882153158119112748),(1505,572024230469304367),(1506,314474553079579449162203340806),(1507,563017031214538760),(1508,382836208453361669),(1509,38388006891177951707627582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61e27b843f0af1 0x4fc572841102a9 0x61c019843d15ba 0xce1c6802d0aaa) (w 0xb0c538838b0665 0x9a405d82670032 0x2194249898a82ab 0x15341338155009a)) (q (w 0x2a9421c843f0a6e 0xcc27c88db1786 0x1d140094033871a 0x201c0c3c13f0dae) (w 0xcc35f82670a6e 0x18e42f44033871a 0x154214818d0622 0xe3409587ad037e))) (q (q (w 0x15400e886483eb 0x5740888b3a83ef 0x17b40fa86390c1e 0x63400285e90be2) (w 0x1b5c00983b5039a 0x7dc27b84f9071a 0x1854320400584d6 0x209c2948311047e)) (q (w 0x53c33981bf099a 0x44627b84f9071a 0x49c43280b105a5 0x8fc4548b3a829f) (w 0x190c32386130c7a 0x53c09080b3147e 0xe3409c811102ba 0x9ac0fb84f709f2)))) (q (q (q (w 0x13401783288167 0x21c40598004805f 0x155414d829d053e 0xcc242813f1692) (w 0x1627c838d005e 0x21c45458ba51675 0xacc07d82390c7a 0x13e427b80050a9a)) (q (w 0x161c68033090a 0xd0c2f486391675 0x139a059c887031a 0x7dc059838b0926) (w 0x10e421f853704d6 0x4fc5a488db1786 0x19ac552838d090a 0x1d9c5e182388167))) (q (q (w 0x19ac05981118a9a 0xe340198485000a 0x21c45e38740800b 0xacc07d8239162a) (w 0x13e427b81870a9a 0x2ec1c68033090a 0xd0c59d4005800a 0x188421f894f0c72)) (q (w 0x2d2415c88db0c36 0x4441c68485027e 0x12140028aa50cd6 0x3436f838d0066) (w 0x13419440058dc6 0x10e40aa40338616 0x1554129881715da 0x13c459384eb005a))))) (q (q (q (q (w 0x2712016c38d0066 0xb43358b490472 0xe3427884eb164e 0x3400286e30dbe) (w 0x2642002c69f0db2 0x3602f88b500d2 0x1fa016c04f1165 0x29245a440698a86)) (q (w 0xa5c4eb87628167 0x267438f84090472 0xe34584806310ca 0x28ec2a6805f178e) (w 0x1a44fe41118f82 0x18cc06740698dc2 0xb415980fb02d6 0x1a42a68bc7127e))) (q (q (w 0x219412882a7001a 0x1b5a006c06300be 0x44415584351186 0x1a42a6808d178e) (w 0x17c432800d0d8a 0x1b8c00287c105fe 0x10641bf8b9c800b 0x1a1c4a8847708f2)) (q (w 0x314485886d0cc2 0x21bc45a87e31606 0x36128869700be 0x1d2a002c0050dbd) (w 0x1b62016c86f018a 0x79c0ea4005800a 0x181c13286350b4e 0x822031c8d50ad2)))) (q (q (q (w 0x58a034c2351626 0x1c74046c5ff0bc2 0x15340348807018a 0xd6448e411180be) (w 0x18c1fa80cd14de 0x14c43780c50176 0x1a7a09cc54d00be 0xed43584005800a)) (q (w 0x143708109029f 0x1bd40a386c882ab 0x264421a855b0076 0x26445a68160828f) (w 0x51c36287ad0812 0x1b5a0a3c00502aa 0x144c03c41618076 0xe3412880e101de))) (q (q (w 0x15c423686c511aa 0x140aa814702c2 0x10440c7816680f3 0x1e4362899d0812) (w 0x140aa857102c2 0x386071800a80f3 0x119c07181c50015 0x1b743bc89e3125e)) (q (w 0xec1f7810905c2 0x1e40aa855b000a 0x20bc38740798dbe 0x90c264887281c7) (w 0x28d4485827d0802 0x94414880ef150e 0x1be436988931252 0x51e02f8865071a)))))) (q (q (q (q (q (w 0xf3c26f85c7156d 0x1efc0848435086e 0x714397416780be 0x59c4ce8405078e) (w 0x53c37c814705c2 0xfbc084857101c6 0x219417280050076 0x7a2071c07900be)) (q (w 0x51e12888b3029a 0x53638e883511a9 0x2c2414882a7028d 0x13143644147871a) (w 0x151c3794147828e 0x51c13884c5029f 0xb9407183a5029a 0x4241da857110ca))) (q (q (w 0x17c002803b07de 0x2ec06a407980f2 0x21bc5a6804b0cd2 0x5fc45f404b80a6) (w 0xca44d383330612 0x11b423884110812 0x356025805f1252 0x2a6a03cc0790dbd)) (q (w 0x284416c81970242 0xe344f68329086e 0x55436b86df060e 0x1603c80050076) (w 0xee00180f915e1 0x3bc3f182fb162d 0x28f203cc2510ab2 0xf5c1c08387075a)))) (q (q (q (w 0x8544918329136a 0x2a1c05d81230fca 0x1b62071c55901de 0x2ec0e14005800a) (w 0x94454888930d2e 0xc041c0891c81f3 0xeb44038a02828f 0x26d43958a9b132a)) (q (w 0xc1c0778a871332 0x16002869e82ab 0x144c26882770a51 0x66c2368a8111aa) (w 0x25c2f1815f0286 0x59e1c68251054e 0xf5456883af0f2d 0xd9c02b80f106ba))) (q (q (w 0x2c2412882a70522 0xdb40024057871a 0x1f840f68728830f 0x63e36a86e3018a) (w 0x63a03dc07b0db9 0x1403d86d50a8a 0x27c19b4187830e 0x61c36b409f873e)) (q (w 0x141b683ec830f 0xf7a0c3c1870dae 0x61c370418f85fe 0x100c5e280a0830f) (w 0x153440387e30fe2 0x5a421389d48337 0x7162ad859507c6 0x179400d81b302c5))))) (q (q (q (q (w 0x1c7412d86070142 0x6ce2a684031672 0x17cc01a8049160d 0x4743f2827b14ca) (w 0x100c0d980c10176 0x282024c2510a9a 0x6ce33e825b056a 0x1ea0e2c1c50dad)) (q (w 0x66e0c380050336 0x4ac02a87e100f5 0x66c37780c514ee 0x66e0028187038a) (w 0xbc51d82f3045d 0xe4440980d91786 0x31438e854d100e 0x66c024807a805f))) (q (q (w 0x1b8c0c3800508d2 0x63c3da419b8dae 0xf8c21383c705ca 0x2e406280e50daa) (w 0x63e02f886f0252 0x15aa015c71d0055 0x1f9413d8925034e 0x1a5c01580bb023a)) (q (w 0xddc11341c584a2 0x1ed4263870705fe 0x10141e382e50a8e 0x49c05c80bb00c6) (w 0x79e1da805f15e2 0x394420854707b1 0x1534034880703ce 0x141f183a500be)))) (q (q (q (w 0x1c320f3c1870336 0xf8c1d281e70a8e 0x79e00281870336 0x12017c02f0221) (w 0x1a440381c500f6 0x512088c05f0a9a 0xd420a81d504c6 0x192c2d0865f16da)) (q (w 0x17c30186070c66 0x2f1c40380630176 0x1ca20f4c0bb00be 0x31438e8bc902d6) (w 0x158412a8aac82d7 0x1d8443d85bb1016 0x5fc52c80310702 0x23411a88a7101a))) (q (q (w 0x31c53b8a4f04be 0x2ecc0b580c50e3a 0x79c08887110dde 0x61c0028469031e) (w 0x1b92088c19b00be 0x31405d8677029e 0x17c029886f0252 0x236403808c80a7)) (q (w 0x234159868f029d 0x14c12f802f0dca 0x1bd402f854d00d2 0x11a40cd81110df6) (w 0x1e12029c187000a 0x21d41c083870aa6 0x9b2046c4eb03b6 0x1c2a088caf9109e))))))) (q (q (q (q (q (q (w 0x53e0fc85430a8e 0x14dc12982390af5 0x13c405480b704d2 0x277a046c469011a) (w 0x23406284690152 0x5ae06286d4811b 0x234096814f0222 0x1b8c029800509e2)) (q (w 0x13ac18f835a811b 0x1c7409580a90472 0x4462a68807138a 0x3341ac88f50651) (w 0x153459988470e92 0x31427888250996 0x21ec094412d8176 0x13ac1ad830b063e))) (q (q (w 0x4b45b282b30472 0x44406080bb0152 0x15344038847138a 0xee01d818c8223) (w 0x17842ef85eb0b92 0x14ec185816304d6 0x13ac5a9835b0722 0x201c4e280a90472)) (q (w 0x13c441284cb0a9a 0x70a0a7c71d0222 0x13ac1ad83910616 0x4b45b282b30472) (w 0x2a40a780c10176 0x211c2a688070222 0x23423486e3138a 0x8e2054c053000a)))) (q (q (q (w 0xfd403141118e3a 0x44406080bb025a 0x1a45998139005e 0x14b42a684f1100e) (w 0x2b4c02f89c5108e 0x11a4054808d0dc6 0xbe0b08053000a 0x14e0428153013d)) (q (w 0x1682042c13f005d 0x1c5a046c5f70d6e 0x27e1e4822b0a86 0x2439d8b3115a9) (w 0x4ec27640a99352 0x16c4098bc3178e 0x14a088c54d0722 0x5040b780750226))) (q (q (w 0x1a4c2ca84270ef2 0xac408886c5114a 0x26a45dd81590152 0x1c742ad800908d2) (w 0x2436a85590dc6 0x58c59e880c80a7 0x2342f186030b6e 0x2a445af812701d2)) (q (w 0x17c054c86f018e 0x14e38e846900a6 0x27145dd835b0471 0x55418386e30e3a) (w 0x14042846900a6 0xac44564053805e 0xc2403a83d516da 0x18cc046802901da))))) (q (q (q (q (w 0x17c05d80c10012 0x12602480788053 0x1d8c3238683064d 0x5640768bc4811b) (w 0x4462a688070ee6 0x44e0048bc70119 0x191c30184d10201 0x201c0268b15178a)) (q (w 0x2edc08941018a9a 0x1240888101178e 0x1264d4854d0012 0x1ab412986530289) (w 0x24031811303d2 0x201c4d480bb0182 0x153402f8bc700d2 0x1aa458c88848203))) (q (q (w 0x2f1c08084cb0cee 0x304024805f00d2 0x1264d4854d0176 0xd5a034c0e300f1) (w 0x2342a8838709a2 0x51c02f80090226 0x1d041fa86a880f3 0x19dc32b82b30d22)) (q (w 0x11a402486e281c7 0xbc0298085000a 0xbac47a81128093 0x15344d4828315ee) (w 0x55a080c3070012 0x132c448896b102a 0x4461838009090e 0x1b8a089c91f16d9)))) (q (q (q (w 0x2ec04280490202 0x12601780530182 0x148418082370a05 0x1a4c1c888131096) (w 0x1c7401f84cb03a2 0x4062da826880a7 0x1164170889900e9 0x1d61588175084e)) (q (w 0x151c36d84cb0202 0x142ac80530d8a 0x1240848571005e 0x73c4254053810a) (w 0x132c0e885a7163a 0x424349803f0286 0x15c403486c4825b 0x26c4ba406988d2))) (q (q (w 0x1de41cf8141014a 0x11640dd89e305c2 0x2e42a18175084e 0x4b403486dd0212) (w 0x1402980c10176 0x14e042802f0092 0x1a602f871d0151 0xf4c29f89a50c99)) (q (w 0x1e42a783ad16ca 0x229c547826504c6 0x26e05d80c100be 0x17c07780f90251) (w 0xaa431382ce814b 0xacc12983fb0052 0xcbc2a781e900c6 0x51c02f800900f2)))))) (q (q (q (q (q (w 0x8d411d80bb0182 0x1a404d823d014a 0x60426580e28053 0x216421380290d1e) (w 0x2ec04d823b046a 0x17c0a380690182 0x15c4002846900a6 0x21401780490212)) (q (w 0xc1c40986928053 0x1a64ca8a6e80a7 0x1f3c27989f914dd 0x21144088a9b16ca) (w 0x1e618380090e56 0x1b1204dc11f0225 0x10a403440a582aa 0x9a43e2853b13fe))) (q (q (w 0x29403a83070012 0xacc0d4406988d2 0xeb427984f513f2 0x204454d80790a7a) (w 0x1d61838009108a 0x1a406081110135 0xc1c004846900ea 0x424017800500a6)) (q (w 0x1b7c01480850092 0xd1c2588494800b 0xbe3d181c48053 0x8e438f87830ecd) (w 0x58c1c483248093 0x19ec10340538682 0x224c2b3890b11aa 0xbac32340699522)))) (q (q (q (w 0x56444f8443079e 0x68c4fa40758c06 0x229c0eb826504c6 0x17c44f88d90886) (w 0x19e203cc54d0176 0x2c7410383450d5a 0x1a402f80630092 0x1e42a680bb0182)) (q (w 0x2bac52e868880c7 0x18c0c086770cae 0x30402f80790526 0xd6c3b340638176) (w 0xbac5dd88290e82 0x1c74183830d15ee 0x2354289874280f3 0x2dbc537808d0a7a))) (q (q (w 0x191c19980c11422 0xc3457b82eb00f2 0xc9a042ca29060e 0x4429f8073079a) (w 0xe6432580010036 0x3ec2fb875d04a2 0x1434f40118cfa 0x1c0c2a086fc800b)) (q (w 0x4ac0da815d143a 0x96c33e825100b6 0xe3c215408d8eba 0x28b424640a582ba) (w 0x93c0f0819f0f3e 0x7fc0bc808d0d26 0x236260867d0eba 0x16c36c80a50dad))))) (q (q (q (q (w 0x1e7404e8336814b 0x1b5c37088ed114a 0x23405c80a50d26 0x27600286dd052a) (w 0x2a637f80130de9 0x2e637380130dc9 0x2e406282950119 0x1b14002809d0152)) (q (w 0x2764fe86f8811b 0x1df2054c08d06da 0x1eac36d83c5068e 0x164c2a080e38daa) (w 0x3e6370867d0562 0x28e216879d0145 0x2a407c80c50dda 0x2a60468005013a))) (q (q (w 0x10142a087b70789 0x150c36380c5015a 0x11a405486d3072a 0x2360028519011a) (w 0x23604680df0139 0x276094880f064d 0x1b5c3a280130db1 0x2b7c15880e28153)) (q (w 0x150436a87ab018a 0x1b840028593015b 0x1b5c04680a9140e 0x2a62258336811b) (w 0x2e3a046c13f0119 0x2014547811d15ce 0x146400686db141a 0x3636287a300be)))) (q (q (q (w 0x47457381fb0f29 0x2a3c0d386ab0182 0x60450689bf100a 0xb437e86cb0ff6) (w 0x23402f8005001a 0xa6450b8286801b 0x150436d87fb033e 0x2342a0800d04e2)) (q (w 0x150c056400d8dae 0x1b84002800d0b26 0x1a22006c6d701be 0x4fc006402d95e2) (w 0x13fc21c872c801b 0x15345a68921115e 0x2ec23881cc811b 0x19f43cb873b0182))) (q (q (w 0x2b659c82510a9a 0x191432483311161 0xc05d81b281bf 0x7bc325853f01be) (w 0x23405682b301f6 0x2ce412889d90cfe 0xcd2001c54d0806 0x1f8c33f868105f6)) (q (w 0x15342018b39011a 0x4740f681de811b 0xd6445740ad81ce 0xd41758329129e) (w 0x6cc05086870246 0x1f9416485f30c12 0x2340568af10e6a 0xd41da8002806b)))))))) (q (q (q (q (q (q (q (w 0x15342018b39076a 0x103c12d80908007 0xc05c80c50f86 0xfd45e540039672) (w 0x2354164891309aa 0xbc40d94035963a 0x3400186d88123 0x249a001c0050a32)) (q (w 0x135c56a40a19412 0xc36240ad856a 0x64c03589448007 0x1a4c12580430016) (w 0x285c05281a50ef2 0x43a021c6d704e2 0x103c5dd8b411362 0x1b7402180b9018a))) (q (q (w 0xc36c854d0a32 0x232001c00d000a 0xbe02f8293005e 0x6044df8aeb0091) (w 0x1b12021c05f0526 0x340028519005e 0x75a017c6d90006 0x1ae2a688d904ba)) (q (w 0x12446a831700f9 0x23602f806b0526 0xacc39385470dcd 0xa4c02180490dfa) (w 0x1464046805f00d6 0x140068271011b 0xc42001c003005e 0x96c06c80b506b2)))) (q (q (q (w 0x18ec36a80c50fc2 0x15342018b3913b2 0x5ac048402f801a 0x100c234802f006a) (w 0xdb400680030a9a 0xbe36286d70006 0x138c022894b0939 0xa201ac1e3032a)) (q (w 0xbfc01a86db0f56 0x200450b81a507c2 0x114c36a84c104e2 0x1436b86dd06da) (w 0xa60178003001a 0x1a5c36a80c50055 0x2c2c024402b84a2 0x14641b6802b0d8e))) (q (q (w 0x1436b806b0526 0xa402f8003001a 0x1224487853e8007 0x1c7446a82070cea) (w 0x1534021804904a6 0x146402f806b0526 0x9c4014800d000a 0x13402940038006)) (q (w 0x248c221848f0bca 0xb42f985a71566 0x30405d87730fca 0x2ce40778a870806) (w 0x1b142a681e50ab2 0xc00680050a32 0x2eec38e80488053 0x200426084b68057))))) (q (q (q (q (w 0xc13886dd0db2 0x1d2017c029000a 0x151c36d82f10b42 0x2eec13880ed01d2) (w 0x93c4ba40358e3a 0x11402d86930746 0x2b343bc8035024e 0x280446a40358792)) (q (w 0x1fd43b34043963a 0x2e1c10240498472 0x110c0218049056a 0xa22021c54d0882) (w 0x1c7c01682c701ca 0xc244d28036805b 0x86c19c83331216 0x141c3b38337042a))) (q (q (w 0x22425a80c109de 0x110422180430842 0x130401a802d086a 0x2436e8801159a) (w 0xa4138802f08d2 0x146400183c9001a 0x1a40464029800a 0x18c015402d8a32)) (q (w 0x1a402f806b0012 0x34014802d08d2 0xe00285190006 0xa646582a504f1) (w 0xc015c1610dc5 0xbe26084b2805b 0x141401781990d89 0xb400286dd0982)))) (q (q (q (w 0x20c2017c0030dc6 0xfc01340358302 0x3540ae88d5006a 0x1b8c36c805f0096) (w 0x1464001802d00d2 0xd6002800d005e 0xde38881030d9d 0xdc3718b7b0d89)) (q (w 0x1428c8069006a 0xb40178003001a 0x1b8448386b08007 0x13a006c003000a) (w 0x944571402d8566 0x14fc1d88742805f 0xffc1cc848712d6 0x2ce42a6802f15e2))) (q (q (w 0x1e9201ac251089a 0xcac1c2847107d6 0x21b4090801b143a 0x180c0178335006a) (w 0xb459c8251089a 0x1d6c2508144805b 0x190c1f58b190f4a 0xc9c19583030712)) (q (w 0x4840b1801b143a 0xd42f2833510da 0x113438e86070c06 0xfea01acb3904a2) (w 0x291c595834509f6 0xbc1598b1d11aa 0xea017c035018a 0x1e941c284d50066)))))) (q (q (q (q (q (w 0x1d9c38f8ad9129e 0x180c11c85a90bda 0xce5dd871d0c0e 0x16a458a8087024d) (w 0x14ec35986070c06 0x1ef201ac6ab04d6 0x8e42d3871f0616 0xd043ac40378c0e)) (q (w 0x33201dc385169a 0x1d9c3ad835b0872 0xfe2a6803b09fa 0x235420480a10179) (w 0x10e1298aeb163a 0x3343238763008d 0x2bb405689f70812 0xec05d80c1018a))) (q (q (w 0xfc02180370a9a 0x2ec06080c515da 0xba01bc54d0076 0x9442268b39005a) (w 0x1acc2a38114805b 0x153400980350066 0x1c7428c802d0dae 0x13ec46f402f9776)) (q (w 0x181c3b3871f0cce 0x14ec13440338472 0x1d9c0458b530562 0xcc10684fd0546) (w 0x246c0b486db0986 0x285c2298a070daa 0x146401686c50dae 0xbc36c8bbb0e3a)))) (q (q (q (w 0x1b5450386d8805f 0x1b1401780c5006e 0x1428c86d7005a 0x2582006c00d0006) (w 0xe1423880bf09b2 0x287433d813d0656 0x18243f8801b00aa 0x7fc128871d12e2)) (q (w 0xaa016c67d0eba 0x1ccc5b6400d801a 0x18d42d38b150616 0xc2c5b6402f8c06) (w 0xd631a85a70067 0x1d1a017c02f0c0d 0x206201dc00900f2 0xc3c41d872b09f6))) (q (q (w 0xfe57b8a29087a 0xec01f80850e8d 0x238c369403b8012 0x121c2f781ae807f) (w 0x15449d85a70a76 0x1cc4092812b01da 0xd6c01640439452 0xb61838a29150e)) (q (w 0x1f14134846d1059 0x11bc416826a808f 0x1541938329003a 0x1345b64049860e) (w 0x17a42f7859b0c6a 0x211401881b08097 0x14ec29e8a31095a 0xc6183818d04d6))))) (q (q (q (q (w 0x11c024804b056a 0x1d1c38e802d0d9a 0xc1c51480090a32 0xffa016c0430076) (w 0x1d7433e8af103fe 0x10e38e8a2901de 0x14ec51881b10959 0x74136826b056a)) (q (w 0xc1c0008055064e 0x2ee408040018e3a 0x40258031056a 0xc1c38e80430d9a) (w 0xfa000ca290012 0x1d4c223809f0206 0xf2428c8001005a 0x23e428040018076))) (q (q (w 0x1cac408835b075a 0x3bc5438999136a 0x140200eca29060e 0x14e41d68363037a) (w 0xc1c39588451022 0xbec040402d9452 0x7401680ed0136 0x146401d80010182)) (q (w 0x140068009060e 0x2be45a440018006 0x229c136825305f2 0x2c02006c17f0d2e) (w 0x5ec05b8b490942 0x95435580b104d2 0x14b4093800d10f6 0x36185805f0292)))) (q (q (q (w 0x8e40eb84a70ecd 0x3438e80c711ce 0x20c02f81490a5a 0x14ec5248268803b) (w 0xc60d5807111ce 0xc601880b30ce1 0xee0bd8af9114d 0x11bc018871d1779)) (q (w 0x21bc041801d123a 0x524296803b024e 0x14ec038401d80be 0x75a018c67104d2) (w 0x179c25181630126 0x2b5c1fe86370a7e 0x292434b8b670e92 0x2d2427d82530542))) (q (q (w 0x743aa886f016e 0xec29681490062 0x247419d805f024e 0x2c62006c00d0f6a) (w 0x13ec222832f07d6 0x8e42be857b0cce 0x34159854d0c0e 0x5243aa801d0062)) (q (w 0xec02f81270a5a 0xc00285190056 0x16fc120400d8002 0xe3c0d58733019e) (w 0x94c0df887b013a 0x52445a802f1606 0x76254852d00be 0x14fa017c86b01fd))))))) (q (q (q (q (q (q (w 0x129c25285790c92 0x1c306824103ae 0x94c062830b05f6 0x2ec0a4802f0aaa) (w 0x6aa003c05f0182 0x18dc2cd86150482 0x29243468b6d0c62 0x94c003891d08de)) (q (w 0xdc00e815d005e 0x52405d80c1018a 0xd2003c52d00be 0x17c43586070ff6) (w 0x7605d80c1018a 0x146400380c513bd 0x18d401940078a5a 0x81c33a86790b36))) (q (q (w 0x1c15988d50d1a 0x31428c801d04a6 0x17c0a480bb0182 0x2db4253890c800f) (w 0x99c31b86250a6e 0x222c0fd890b05f6 0x7c44538a1f03aa 0x31400381eb02f6)) (q (w 0x17c0a4852d0182 0xc002800d0056 0x2ad436a40078002 0x35c3a9815b020e) (w 0x2bdc21e8333010a 0x106c21a837d0012 0x24741a789110676 0x7740c1400d860e)))) (q (q (q (w 0x1b543e68543084a 0x14643a98917013e 0x179c1198150803b 0x19ec453871d07d6) (w 0x74541899f12da 0xec19d80090a32 0xec2378755147a 0x106c21a884910de)) (q (w 0x24741a789110676 0x26a00ec00d060e 0xb400e80c1107a 0x24741a7833b001a) (w 0x1c18389110012 0x1428c80030002 0x19f40ff875c8003 0x6000869e8007))) (q (q (w 0x195c221843d091d 0x64422f87710bf2 0x440c4860310fe 0x100c3ae871d0cfa) (w 0x3c19240058a9a 0x23ac51d83590036 0x244c1ce88af0c06 0x9ea003c54d0806)) (q (w 0x9441648aeb1172 0x462438a14801b 0xbac18680990e59 0x1c6200ecaf7060e) (w 0x14d44cd8a3106c6 0x144c16f81850a66 0x20fc001879701e2 0xc8a001c2b504a2))))) (q (q (q (q (w 0xb61c2841107f2 0xbe2a6897b0f35 0x9440018a9b05bd 0x1f446a4003860e) (w 0x24a42f08b628063 0xc453187f50bfe 0x245be843d1416 0x2df401886068067)) (q (w 0x5243a040318012 0xbac32780bd00ba 0x6045758742806b 0xbac3218031006a) (w 0xc1c0048af7061a 0xbc02e864e8063 0xbac01880110526 0xc1c0048af7061a))) (q (q (w 0xc601386ee8023 0x76201ac41110b9 0x1534403868f0f42 0x1b5c3af8000806f) (w 0x28ec1ac83228077 0xee01d86d8807f 0x4d2021c1050001 0x6e407e806d0e9a)) (q (w 0x1b641f4811b0eae 0xf2456686c50002 0xf3c03940478076 0x297432b82eb08be) (w 0x17fc2fa867f000e 0x142a6840304a2 0x1b6c002800d1672 0x2ce400080090236)))) (q (q (q (w 0x130437080470076 0xf2456686df0a86 0x5400040058076 0x3636c80078d8a) (w 0x19b421380dd1355 0x5b41f486db0dc2 0x1b642a180158002 0x2436a8005001a)) (q (w 0x37400040058076 0x240038030801b 0x1e01d86d9000a 0x52a023c0cb0dc5) (w 0x5436f404985fa 0xc42a18007008e 0xec36c8009000a 0xec00486d50a8e))) (q (q (w 0x250409940058dba 0xdd404a828f0216 0x19c000400787ca 0x99c44e8268802b) (w 0x65a018c0010236 0x46c1c68167012e 0x1e62023c0050002 0xc2025c5c10bee)) (q (w 0x2e8a018c25101e6 0x99c00c80010236 0x2352026c25104d2 0x13454082d10822) (w 0xc439a87e5042a 0x9a400c804b0c4e 0x944000811b04ce 0xa9c0234031800a)))))) (q (q (q (q (q (w 0xf3c4134047800a 0xda401a404b9502 0x85c10e804b08e6 0x1a4c1618029071e) (w 0x3c407988eb0db6 0x2b444f1854700de 0xacc15a82510002 0x1b7c37180050062)) (q (w 0xed40158745008e 0x1441954029893e 0x278c0374031871e 0x12c01886928097) (w 0x11c36f80290036 0xac00280010dc6 0xa63a2849f076a 0x1b8c400874f0d89))) (q (q (w 0x408d80290eae 0xc9451d80348053 0x57c1c7805115b6 0x1824000811b14c6) (w 0x2ce45be86070bca 0xae00d843d1226 0x2df402680fb0322 0x1cdc2a183b50dc2)) (q (w 0xa4002843d04a2 0x12ec3624035893e 0x127c0028029087a 0x408d80350eae) (w 0xbfc51986928053 0x4141ef8ba1025e 0xf945a1809502ca 0x127c00280010dae)))) (q (q (q (w 0x1b1201ac2710052 0xa401a86d7000e 0x4c56680078002 0x1e24f8005000e) (w 0x43407d40138dba 0xd04568853311d6 0x240c1918051005a 0x2af4349838f0a3a)) (q (w 0x1b8c12885190096 0xc1c000811b0006 0xa621d83b50026 0xa9c07b80d30395) (w 0x11a401486df0b32 0x408d80030dc6 0x10d42a18013060e 0x2ac49381c68053))) (q (q (w 0x1c7446a802d0032 0xa4159866515d6 0x20fc12880010236 0x661da8013060e) (w 0x1d042d3801b1575 0x6b41598b910c0e 0x13429a8539075a 0x6438c882b0f0e)) (q (w 0x408d883f0006 0x150c37083b50026 0x8741ad821e8027 0x9440d682170cb6) (w 0x39400d89bc8033 0x181c13d86d10b4e 0xa612880011192 0x5345b283451409))))) (q (q (q (q (w 0xa4159866511aa 0x3400083e902da 0x408d8003107e 0x532016c3070032) (w 0x5b4014812f16ae 0x64016872b01ca 0x3441f8003060e 0x1400083e90236)) (q (w 0x4c36c85430dc2 0x5436240138dae 0x2ce404c40138026 0x1c50586dd0d8a) (w 0xc00e40198026 0x14000811b0d8a 0x150c37080130032 0xe56686d7002a))) (q (q (w 0x340b281051319 0xc00083e5000e 0xc1e4803b00ca 0x40b28aca8007) (w 0x1fc00180430392 0x1e1f2807e800b 0x270a002c0050db1 0x408589930072)) (q (w 0x11743bc80e08027 0x42c1b8801306ea 0x1b6403f80050002 0x140038000800b) (w 0x1dbc3c540058db2 0x114c39f81310042 0x722003c10507ce 0x1d3422980070906)))) (q (q (q (w 0xc000800508d2 0x1cf42138024800b 0x1b5a003c131026e 0xac1b34013800a) (w 0x1e8c009843d0f0e 0xc1da80010236 0xc441840158e8a 0x2b44475801b001e)) (q (w 0x28342d98aeb01f6 0x151c36d8181100a 0x5400981d304a2 0x46c02b87450006) (w 0xc00a80130002 0x2007c3b50e8a 0x1b1200ac00311e2 0x5b4003400f801e))) (q (q (w 0x724006800107d2 0x1e00786d90006 0x7f44fb8409036d 0x46c0088033005e) (w 0x2df42a680030002 0x2b32006c43d1722 0x32003c007000a 0x4c00382710a9a)) (q (w 0x147411981b6801b 0xba44518a8f0fe6 0x1b6c2d7838f00ba 0x4c00382710d26) (w 0x3e2a186e10006 0x9340a5836f156d 0xb5c020401180ee 0x20c420e80450022))))))))) (q (q (q (q (q (w 0x543718aeb0562 0x1b7c36d800d0302 0x150c00480070dc2 0x23c001801301ba) (w 0x1b642a3800f02e2 0x10ec5c240078002 0x2bac24b89f30a72 0xdc26587a115a6)) (q (w 0xe3400980030302 0x151c00386e10db6 0x122001c6d90a86 0x2436d80150562) (w 0x2a1421385470026 0x4001817301ba 0x1524000c005159a 0x1600088628007))) (q (q (w 0x2e62003c0010a95 0x2613f827b0342 0xcca006c36d0dad 0x672007c8971112) (w 0x413740118002 0x5600080c88027 0x1d9200cc0010315 0x4441401b8002)) (q (w 0x7e000801e803b 0x21a2010c00101a1 0x42fd40258002 0xae00080608053) (w 0xa3200bc001002d 0x406d402d8002 0xc6000828a805f 0x1eea000c0010231)))) (q (q (q (w 0xf9c2ed81c10152 0x1d6a019c44f005e 0x104c20587490f22 0x212c0b14017802e) (w 0x11540fd85e71112 0x13dc22b89e90666 0x2bea01ac2cb0592 0xf9c019403781ce)) (q (w 0x1c36a403382ee 0x2bd44688bca8073 0x9601280288077 0x174a020c005015d) (w 0x153446883bf040a 0x1b641da86e1015e 0x1eac00280030db6 0x1600180390d8a))) (q (q (w 0x3d2020c3b50081 0x1d445a0899d0056 0x225402084730b5a 0xc36d86d90f56) (w 0x1034236800e8057 0x1ebc13e400f887e 0xeac2f480eb0b36 0x1ec410080190a7a)) (q (w 0x3c4be85ad0ea2 0x1b64002801f0056 0xc01c86db0d8a 0x2c00882d6800b) (w 0xc408b801d050a 0x1b6a000c01f0002 0x1a7c0168003004a 0x1401c86d90002))))) (q (q (q (q (w 0x2202000c6d70006 0x58c02c89af006e 0xccc32385e710ee 0xbd43d38afe800b) (w 0x3e00186da8017 0x600386c10001 0x4600080a30dc1 0x11a45e582c90e85)) (q (w 0x2ddc2a688d30002 0x3436a4019890e 0xfc00c8016801b 0xec1768af50596) (w 0xe4007800108d2 0x127c01e40178022 0xec4578453058e 0x198c33f844502d2))) (q (q (w 0x1eac57a803f0c2e 0x5c00084690d8a 0x3c00888d10a9a 0x1b7c36b80030072) (w 0x5e26a8b0e8023 0x661e480071599 0x8c00940118022 0xf9c0b9802f0042)) (q (w 0x4e000801b0d3e 0x5c00980350075 0x2b5415880391592 0x1b6c36284cb104a) (w 0x442a6800108d2 0x1eca00dc0030052 0x4434f87ab0066 0xc00080070daa)))) (q (q (q (w 0x27a405380088007 0x7cc474817d002a 0x16ec32185c114be 0x1c36a80171592) (w 0x15342658a730d8a 0x6c00784b9117a 0x2a003c0110052 0x5c56480050186)) (q (w 0x423486c5001a 0x15342658a731046 0x3c00380110052 0x46c00940058036) (w 0x4428c800100f6 0x132c56a82b104e2 0x46c00140078022 0x4428c800100f6))) (q (w 0xac4278800704e2 0x1e9456a8825080a 0x44014800f0996 0x1b8c00c86d7000a) (w 0xe41da80268003 0x2 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h33 h36 h44 h52 h58 h59 h60 h64 h78 h79 h96 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1083 21),(R u101 Z2311 101),Z3519⟩,⟨(R Z296 u69 69),(R Z1388 u89 89),Z2484,Z3821⟩,⟨(R u79 Z543 79),(R u36 Z1770 36),(R Z2830 u53 53),Z4137⟩,⟨Z898,(R u36 Z2017 36),Z3246,Z898⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1159 85),(R u78 Z2362 78),Z3603⟩,⟨Z403,(R u21 Z1456 21),Z2606,Z3929⟩,⟨Z570,(R u36 Z1831 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z570⟩,⟨Z941,Z2053,Z3321,Z941⟩⟩,⟨⟨(R u65 Z130 65),(R Z1206 u32 32),Z2394,Z3651⟩,⟨Z473,(R u78 Z1545 78),Z2680,Z4046⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1910 37),(R u122 (R u121 Z2977 121) 122),(R u79 (R u78 Z648 78) 79)⟩,⟨Z972,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3415,Z972⟩⟩,⟨⟨Z162,Z1294,Z2425,Z3749⟩,⟨(R u78 Z502 78),(R u79 Z1598 79),Z2791,(R (R Z4077 u32 32) u96 96)⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R u37 Z1971 37),Z3168,(R (R (R Z800 u14 14) u15 15) u32 32)⟩,⟨Z1037,(R (R Z2222 u105 105) u123 123),Z3470,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1112 85),Z2332,Z3525⟩,⟨(R u79 Z335 79),(R (R Z1393 u89 89) u123 123),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3854⟩,⟨Z547,(R u36 Z1774 36),Z2839,Z4144⟩,⟨Z903,(R u36 Z2024 36),(R Z3261 u125 125),Z903⟩⟩,⟨⟨Z88,(R u85 Z1169 85),Z2369,Z3610⟩,⟨(R u1 Z414 1),(R Z1470 u157 157),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3933⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z945,(R u57 Z2070 57),Z3326,Z945⟩⟩,⟨⟨(R u36 Z148 36),Z1220,(R Z2408 u15 15),Z3666⟩,⟨(R Z480 u14 14),Z1566,Z2753,Z4055⟩,⟨(R u78 Z720 78),(R u101 Z1933 101),(R u122 (R u121 Z2981 121) 122),(R u78 Z720 78)⟩,⟨Z989,Z2170,Z3422,Z989⟩⟩,⟨⟨Z178,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2435,Z3756⟩,⟨Z516,(R u36 Z1724 36),Z2795,Z4117⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z1983 u167 167),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1044 21),Z2262,Z3488,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1131 21),Z2343,Z3548⟩,⟨Z370,Z1434,Z2551,Z3872⟩,⟨Z554,(R Z1791 u33 33),Z2850,Z4153⟩,⟨Z920,(R u36 Z2030 36),Z3298,Z920⟩⟩,⟨⟨(R u1 Z102 1),Z1182,(R u78 Z2375 78),Z3632⟩,⟨(R u1 Z421 1),Z1500,Z2626,Z4018⟩,⟨Z614,(R u37 Z1879 37),Z2911,Z614⟩,⟨Z956,(R u57 Z2083 57),Z3372,Z956⟩⟩,⟨⟨(R u36 Z154 36),(R u57 Z1239 57),Z2414,Z3690⟩,⟨Z488,(R (R Z1577 u15 15) u32 32),Z2767,Z4061⟩,⟨(R u79 Z771 79),(R u101 Z1941 101),(R u57 Z3112 57),(R u79 Z771 79)⟩,⟨Z1001,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3428,Z1001⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z1341,Z2450,Z3773⟩,⟨Z528,(R u36 Z1728 36),Z2811,Z4124⟩,⟨(R u78 Z814 78),(R u101 Z1995 101),Z3211,(R u78 Z814 78)⟩,⟨(R u85 Z1060 85),(R (R Z2275 u100 100) u124 124),Z3496,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1142 21),(R Z2354 u14 14),Z3560⟩,⟨(R Z377 u136 136),(R (R Z1446 u96 96) u124 124),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3917⟩,⟨Z558,(R (R Z1814 u97 97) u100 100),Z2859,Z558⟩,⟨Z924,Z2046,(R (R Z3316 u96 96) u124 124),Z924⟩⟩,⟨⟨(R u65 Z116 65),Z1194,Z2385,Z3642⟩,⟨Z459,(R (R Z1524 u14 14) u32 32),(R (R Z2644 u113 113) u123 123),Z4034⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1905,(R u57 Z2926 57),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z967,Z2124,Z3385,Z967⟩⟩,⟨⟨Z158,(R u57 Z1251 57),(R u79 Z2418 79),Z3742⟩,⟨(R u78 Z496 78),Z1592,(R Z2776 u53 53),(R (R Z4070 u32 32) u96 96)⟩,⟨(R u79 Z775 79),(R u37 Z1960 37),(R Z3129 u53 53),(R u79 Z775 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R Z2217 u105 105) u123 123),Z3445,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3816⟩,⟨(R Z538 u15 15),Z1756,Z2815,Z4131⟩,⟨Z883,(R u101 Z2000 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z883⟩,⟨(R u21 Z1077 21),(R u37 Z2284 37),Z3503,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1085 21),(R (R Z2325 u105 105) u125 125),Z3521⟩,⟨(R (R Z326 u5 5) u15 15),(R (R Z1389 u89 89) u123 123),Z2485,Z3823⟩,⟨(R u79 Z544 79),(R u36 Z1771 36),(R Z2832 u53 53),Z4139⟩,⟨Z899,Z2019,(R (R Z3258 u123 123) u125 125),Z899⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1166 85),(R u78 Z2365 78),Z3604⟩,⟨Z404,(R u21 Z1458 21),Z2607,Z3930⟩,⟨Z576,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),Z576⟩,⟨Z942,Z2057,Z3322,Z942⟩⟩,⟨⟨Z139,Z1214,Z2399,Z3661⟩,⟨Z474,(R u78 Z1546 78),Z2686,Z4048⟩,⟨(R u78 Z650 78),(R u37 Z1911 37),(R u122 (R u121 Z2978 121) 122),(R u78 Z650 78)⟩,⟨Z980,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3417,Z980⟩⟩,⟨⟨Z172,Z1296,(R u79 Z2426 79),Z3752⟩,⟨(R u78 Z503 78),(R u79 Z1599 79),Z2792,(R (R Z4078 u32 32) u96 96)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u37 Z1972 37),Z3178,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨Z1038,Z2250,Z3471,Z1038⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1128,Z2335,Z3545⟩,⟨(R u79 Z344 79),Z1422,Z2541,Z3866⟩,⟨Z548,(R u36 Z1775 36),Z2840,Z4146⟩,⟨(R Z904 u17 17),Z2025,(R (R Z3263 u123 123) u125 125),(R Z904 u17 17)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1170 85),(R u78 Z2370 78),Z3611⟩,⟨(R u1 Z415 1),(R u85 Z1475 85),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3936⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2888,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z946,(R u57 Z2074 57),Z3327,Z946⟩⟩,⟨⟨Z149,Z1221,Z2409,Z3668⟩,⟨(R Z481 u14 14),Z1571,Z2764,Z4056⟩,⟨(R u78 Z723 78),(R u101 Z1935 101),(R u122 (R u121 Z2982 121) 122),(R u78 Z723 78)⟩,⟨Z990,Z2183,Z3424,Z990⟩⟩,⟨⟨Z179,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2437,Z3757⟩,⟨Z520,(R u36 Z1725 36),Z2798,Z4120⟩,⟨(R u79 Z808 79),(R u101 Z1985 101),(R (R Z3183 u58 58) u190 190),(R u79 Z808 79)⟩,⟨(R u21 Z1046 21),(R (R Z2270 u100 100) u124 124),Z3489,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1133 21),Z2346,Z3550⟩,⟨Z373,(R (R Z1442 u96 96) u124 124),Z2560,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u79 Z555 79),Z1808,(R Z2855 u117 117),Z4163⟩,⟨Z921,Z2031,Z3304,Z921⟩⟩,⟨⟨(R u1 Z103 1),Z1188,Z2376,Z3635⟩,⟨(R Z429 u137 137),Z1507,(R (R Z2641 u113 113) u123 123),(R (R Z4019 u32 32) u96 96)⟩,⟨Z615,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2923 57),Z615⟩,⟨(R Z957 u17 17),(R Z2086 u33 33),Z3373,(R Z957 u17 17)⟩⟩,⟨⟨Z155,(R u57 Z1242 57),(R u79 Z2415 79),Z3697⟩,⟨Z489,(R (R Z1578 u15 15) u32 32),Z2768,Z4063⟩,⟨(R u79 Z772 79),Z1957,(R u57 Z3117 57),(R u79 Z772 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3430,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1353,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3774⟩,⟨Z532,Z1729,Z2812,Z4125⟩,⟨(R u78 Z816 78),(R u101 Z1996 101),Z3225,(R u78 Z816 78)⟩,⟨(R u85 Z1066 85),Z2276,Z3498,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1143 21),Z2356,Z3598⟩,⟨Z382,(R u21 Z1449 21),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3923⟩,⟨Z565,(R u36 Z1819 36),Z2862,Z565⟩,⟨Z925,Z2047,Z3317,Z925⟩⟩,⟨⟨(R u65 Z118 65),Z1195,Z2387,Z3644⟩,⟨Z462,(R u78 Z1532 78),(R (R Z2646 u113 113) u123 123),(R (R Z4035 u32 32) u96 96)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1906 37),(R u57 Z2927 57),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z969,Z2126,Z3388,Z969⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1254 57),Z2420,Z3745⟩,⟨(R u78 Z497 78),(R u79 Z1595 79),(R Z2777 u53 53),(R (R Z4071 u32 32) u96 96)⟩,⟨Z777,(R u37 Z1961 37),Z3158,Z777⟩,⟨Z1020,(R Z2218 u105 105),Z3446,Z1020⟩⟩,⟨⟨Z289,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3817⟩,⟨(R u79 Z539 79),(R (R Z1760 u97 97) u100 100),Z2823,Z4132⟩,⟨Z894,Z2009,(R (R (R Z3233 u59 59) u64 64) u191 191),Z894⟩,⟨(R u21 Z1078 21),(R u37 Z2285 37),Z3505,(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1108 85),Z2329,Z3522⟩,⟨(R u79 Z331 79),(R (R Z1390 u89 89) u123 123),Z2486,Z3824⟩,⟨(R u79 Z545 79),(R u36 Z1772 36),Z2837,Z4140⟩,⟨Z900,(R u36 Z2022 36),(R (R Z3259 u123 123) u125 125),Z900⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1167 85),Z2366,Z3608⟩,⟨Z405,(R u21 Z1461 21),Z2610,Z3931⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R Z2882 u52 52) u184 184),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z943,(R Z2058 u100 100),Z3323,Z943⟩⟩,⟨⟨Z141,Z1215,(R Z2404 u15 15),Z3663⟩,⟨Z475,(R Z1548 u96 96),(R (R Z2698 u100 100) u124 124),(R (R Z4050 u32 32) u96 96)⟩,⟨(R u78 Z718 78),(R u37 Z1913 37),(R u122 (R u121 Z2979 121) 122),(R u78 Z718 78)⟩,⟨Z982,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3418,Z982⟩⟩,⟨⟨Z173,Z1305,(R u79 Z2427 79),Z3754⟩,⟨Z512,Z1712,Z2793,Z4114⟩,⟨(R u79 (R u78 Z804 78) 79),(R u37 Z1973 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u79 (R u78 Z804 78) 79)⟩,⟨Z1040,Z2253,Z3473,Z1040⟩⟩⟩,⟨⟨⟨Z35,Z1129,Z2340,Z3546⟩,⟨(R u79 Z346 79),Z1423,Z2547,Z3868⟩,⟨(R u79 Z550 79),Z1782,Z2841,Z4147⟩,⟨(R Z906 u17 17),(R u36 Z2028 36),Z3292,(R Z906 u17 17)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1171 85),(R u78 Z2371 78),Z3612⟩,⟨(R u1 Z417 1),(R u85 Z1481 85),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3938⟩,⟨Z612,(R u37 Z1873 37),Z2907,Z612⟩,⟨Z954,(R u57 Z2076 57),Z3328,Z954⟩⟩,⟨⟨(R u36 Z150 36),Z1224,(R u79 Z2412 79),Z3670⟩,⟨(R Z484 u14 14),(R (R Z1574 u15 15) u32 32),Z2765,Z4057⟩,⟨(R u79 Z756 79),(R u101 Z1936 101),(R u57 Z3106 57),(R u79 Z756 79)⟩,⟨Z992,Z2185,Z3425,Z992⟩⟩,⟨⟨Z181,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2439,Z3765⟩,⟨Z521,(R u36 Z1726 36),(R Z2802 u117 117),Z4122⟩,⟨(R u79 Z810 79),(R u101 Z1987 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 Z810 79)⟩,⟨(R u21 Z1050 21),(R (R Z2273 u100 100) u124 124),Z3491,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u21 Z1140 21),(R Z2351 u14 14),Z3551⟩,⟨(R Z375 u136 136),(R (R Z1443 u96 96) u124 124),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3910⟩,⟨(R u79 Z556 79),Z1809,(R Z2856 u117 117),Z4164⟩,⟨Z922,Z2035,(R (R Z3312 u96 96) u124 124),Z922⟩⟩,⟨⟨(R u1 Z104 1),Z1189,Z2382,Z3639⟩,⟨(R u65 Z443 65),Z1518,(R (R Z2642 u113 113) u123 123),Z4025⟩,⟨Z616,(R u101 Z1895 101),(R u57 Z2924 57),Z616⟩,⟨(R Z959 u17 17),Z2117,Z3376,(R Z959 u17 17)⟩⟩,⟨⟨(R u36 Z156 36),(R u57 Z1245 57),Z2416,Z3701⟩,⟨(R u78 Z491 78),(R Z1579 u15 15),Z2770,(R (R Z4068 u32 32) u96 96)⟩,⟨(R u79 Z773 79),Z1958,(R u57 Z3118 57),(R u79 Z773 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3441,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u78 Z284 78),Z1355,(R (R Z2457 u44 44) u176 176),Z3810⟩,⟨(R Z533 u15 15),Z1732,Z2813,Z4126⟩,⟨(R u78 Z818 78),(R u101 Z1997 101),Z3227,(R u78 Z818 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2278 37),Z3500,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1144 21),Z2358,Z3601⟩,⟨Z400,(R u21 Z1452 21),(R Z2590 u113 113),Z3924⟩,⟨Z566,(R u36 Z1822 36),Z2869,Z566⟩,⟨Z926,Z2051,Z3318,Z926⟩⟩,⟨⟨(R u65 Z127 65),Z1201,Z2388,Z3645⟩,⟨Z463,(R u78 Z1536 78),Z2674,Z4041⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1907 37),(R u57 Z2928 57),(R u79 (R u78 Z645 78) 79)⟩,⟨Z970,Z2135,Z3412,Z970⟩⟩,⟨⟨(R u36 Z160 36),(R Z1256 u17 17),(R u79 Z2421 79),Z3746⟩,⟨(R u78 Z498 78),(R u79 Z1596 79),(R Z2778 u53 53),(R (R Z4072 u32 32) u96 96)⟩,⟨Z795,(R u37 Z1969 37),Z3166,Z795⟩,⟨Z1024,(R (R Z2219 u105 105) u123 123),Z3449,Z1024⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2480,Z3818⟩,⟨Z541,(R (R Z1761 u97 97) u100 100),Z2824,Z4133⟩,⟨Z896,Z2011,(R (R (R Z3234 u59 59) u64 64) u191 191),Z896⟩,⟨(R u21 Z1080 21),(R u37 Z2287 37),Z3506,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1110 85),Z2330,Z3524⟩,⟨(R u79 Z334 79),(R (R Z1391 u89 89) u123 123),(R u57 Z2490 57),Z3825⟩,⟨Z546,(R u36 Z1773 36),Z2838,Z4141⟩,⟨Z901,(R u36 Z2023 36),(R (R Z3260 u123 123) u125 125),Z901⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1168 85),(R u78 Z2368 78),Z3609⟩,⟨(R u1 Z408 1),(R u21 Z1462 21),Z2613,Z3932⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z944,(R u57 Z2067 57),Z3325,Z944⟩⟩,⟨⟨Z147,Z1218,(R Z2406 u15 15),Z3665⟩,⟨Z479,Z1553,(R (R Z2699 u100 100) u124 124),Z4054⟩,⟨(R u78 Z719 78),(R u37 Z1914 37),(R u122 (R u121 Z2980 121) 122),(R u78 Z719 78)⟩,⟨(R Z983 u81 81),(R Z2165 u105 105),Z3420,(R Z983 u81 81)⟩⟩,⟨⟨Z175,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2428 79),Z3755⟩,⟨Z515,(R u36 Z1723 36),Z2794,Z4115⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1974 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 (R u78 Z805 78) 79)⟩,⟨Z1041,Z2256,Z3475,Z1041⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1130 21),Z2341,Z3547⟩,⟨Z353,Z1428,Z2548,Z3871⟩,⟨(R u79 Z551 79),Z1785,Z2849,Z4152⟩,⟨(R Z908 u17 17),(R u36 Z2029 36),Z3293,(R Z908 u17 17)⟩⟩,⟨⟨(R u1 Z92 1),Z1180,(R u78 Z2373 78),Z3613⟩,⟨(R u1 Z420 1),(R (R Z1496 u89 89) u125 125),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3939⟩,⟨Z613,(R u37 Z1875 37),Z2908,Z613⟩,⟨Z955,(R u57 Z2080 57),Z3351,Z955⟩⟩,⟨⟨(R u36 Z151 36),Z1227,Z2413,Z3689⟩,⟨(R u78 Z486 78),(R (R Z1576 u15 15) u32 32),Z2766,Z4058⟩,⟨(R u79 Z762 79),(R u101 Z1938 101),(R u57 Z3111 57),(R u79 Z762 79)⟩,⟨Z995,Z2188,Z3427,Z995⟩⟩,⟨⟨Z184,(R Z1335 u89 89),Z2444,Z3769⟩,⟨Z522,(R u36 Z1727 36),Z2806,Z4123⟩,⟨(R u79 Z812 79),(R u101 Z1988 101),(R Z3208 u125 125),(R u79 Z812 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2274 u100 100) u124 124),Z3495,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1141 21),(R Z2353 u14 14),Z3553⟩,⟨(R Z376 u136 136),(R (R Z1445 u96 96) u124 124),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3911⟩,⟨(R u79 Z557 79),Z1811,(R Z2858 u117 117),Z4167⟩,⟨Z923,Z2045,(R (R Z3315 u96 96) u124 124),Z923⟩⟩,⟨⟨(R Z113 u131 131),Z1192,Z2383,Z3641⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1521 u14 14) u32 32),(R Z2643 u113 113),Z4032⟩,⟨Z617,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2925 57),Z617⟩,⟨(R Z962 u17 17),Z2122,Z3378,(R Z962 u17 17)⟩⟩,⟨⟨(R u36 Z157 36),(R u57 Z1248 57),(R u79 Z2417 79),Z3703⟩,⟨(R u78 Z492 78),(R u79 Z1591 79),Z2771,(R (R Z4069 u32 32) u96 96)⟩,⟨(R u79 Z774 79),(R u37 Z1959 37),(R u57 Z3124 57),(R u79 Z774 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3443,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u78 Z287 78),Z1358,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3813⟩,⟨(R Z534 u15 15),(R Z1737 u33 33),Z2814,Z4129⟩,⟨Z821,(R u101 Z1998 101),Z3231,Z821⟩,⟨Z1076,(R u37 Z2281 37),Z3501,Z1076⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z1154 u151 151),(R u78 Z2359 78),Z3602⟩,⟨Z401,(R u21 Z1455 21),Z2594,(R (R Z3925 u32 32) u96 96)⟩,⟨Z567,(R u36 Z1825 36),Z2875,Z567⟩,⟨Z936,Z2052,Z3319,Z936⟩⟩,⟨⟨(R u65 Z129 65),(R Z1203 u32 32),Z2390,Z3649⟩,⟨Z469,(R u78 Z1543 78),Z2677,Z4042⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1908 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 (R u78 Z647 78) 79)⟩,⟨Z971,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3413,Z971⟩⟩,⟨⟨(R u36 Z161 36),Z1288,(R u79 Z2424 79),Z3747⟩,⟨Z500,Z1597,Z2790,(R (R Z4075 u32 32) u96 96)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u37 Z1970 37),Z3167,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨Z1036,(R (R Z2220 u105 105) u123 123),Z3469,Z1036⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2483,Z3820⟩,⟨Z542,Z1765,(R Z2829 u53 53),Z4134⟩,⟨Z897,(R u36 Z2016 36),(R (R (R Z3236 u59 59) u64 64) u191 191),Z897⟩,⟨(R u21 Z1081 21),(R u37 Z2290 37),Z3517,(R u21 Z1081 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
