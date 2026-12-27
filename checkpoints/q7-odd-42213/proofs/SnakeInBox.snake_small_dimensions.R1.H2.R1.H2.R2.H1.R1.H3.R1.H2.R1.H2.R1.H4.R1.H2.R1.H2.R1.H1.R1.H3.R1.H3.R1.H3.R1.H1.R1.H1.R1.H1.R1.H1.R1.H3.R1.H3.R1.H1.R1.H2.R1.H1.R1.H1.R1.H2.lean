import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2711032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659824472116) (lf 57349) (lf 57349)) (lf 7315267629) (lf 8781650092566125265038) (lf 3260675)) (node (node (lf 112711552966797) (lf 14362173526) (lf 112711552966797) (lf 112711552966797)) (lf 33538661834773) (lf 136354006220952) (lf 3408193)) (node (lf 14429642887) (lf 139101174472885) (lf 130307497435301) (lf 3457393)) (node (lf 1297089471120080912) (lf 1026932878448541828) (lf 2056439) (lf 98966515908636))) (node (node (node (lf 4630683653) (lf 15436529718) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488437388) (lf 5704933395) (lf 3227925)) (node (node (lf 936845489248256136) (lf 138553766936676) (lf 936845489248256136) (lf 936845489248256136)) (lf 1396146124410372118) (lf 68725718605853) (lf 3260747)) (node (lf 10537361555) (lf 69823216672815) (lf 909419) (lf 3441021)) (node (lf 99517413531813) (lf 1477237857080344584) (lf 16577650871) (lf 12214255651))) (node (node (node (lf 4765048839) (lf 138551351017536) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 1531270608053633044) (lf 3227941)) (node (lf 29138736029701) (lf 12685107379) (lf 139103053717709) (lf 3539287)) (node (lf 103364630364300) (lf 141300197744829) (lf 110016824868412175078228012) (lf 100065222246416)) (node (lf 100616656707719) (lf 6241755205) (lf 2072701) (lf 1884195))) (node (node (node (lf 84122371432583) (lf 16912449603) (lf 84122371432583) (lf 84122371432583)) (lf 797232803100295312) (lf 119311441748119) (lf 3473717)) (node (lf 47832446984199) (lf 68723839311925) (lf 14967038159) (lf 3309923)) (node (lf 122056126677134) (lf 1859779) (lf 7449976881) (lf 100065759117336)) (node (lf 96768366002312) (lf 6376005711) (lf 1153060608667254972) (lf 1597608)))) (node (node (node (node (lf 1335429) (lf 12080472116) (lf 1335429) (lf 1335429)) (lf 7315234829) (lf 6510223439) (lf 3391749)) (node (node (lf 13892722831) (lf 14362329174) (lf 13892722831) (lf 13892722831)) (lf 1387137825643986964) (lf 14967087323) (lf 3162439)) (node (lf 1677910037) (lf 103915996946589) (lf 131407143526599) (lf 3391859)) (node (lf 417827) (lf 5839052807) (lf 2056419) (lf 117658213859356))) (node (node (node (lf 11074084997) (lf 138550679928886) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 14698586323) (lf 3408153)) (node (node (lf 10403111059) (lf 2031846) (lf 10403111059) (lf 10403111059)) (lf 105015642841239) (lf 68725987057741) (lf 3457359)) (node (lf 120407060603027) (lf 12953575611) (lf 1958123) (lf 3359103)) (node (lf 125906229469349) (lf 1695949) (lf 16712122584) (lf 548899))) (node (node (node (lf 11208351879) (lf 14362001475) (lf 11208351879) (lf 11208351879)) (lf 3288719377) (lf 990910679573217476) (lf 3326247)) (node (lf 46731190509573) (lf 12819325083) (lf 1135028616763703500) (lf 3178845)) (node (lf 990895282651873420) (lf 1153027620231151792) (lf 139104127393965) (lf 9664462864)) (node (lf 127005338427527) (lf 14027432133) (lf 1711436586065690684) (lf 1335403))) (node (node (node (lf 92918464454789) (lf 117661971955796) (lf 92918464454789) (lf 92918464454789)) (lf 3959857203) (lf 9076798002144061571270) (lf 3408183)) (node (lf 100615582834835) (lf 68723570745373) (lf 1859683) (lf 3424613)) (node (lf 999903581216882830) (lf 6778691653) (lf 1657385143260479568) (lf 116558433779736)) (node (lf 483375) (lf 7449862223) (lf 1720444884832075838) (lf 15302197348)))) (node (node (node (node (lf 1335443) (lf 12080627764) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 663569) (lf 3514795)) (node (node (lf 3288473609) (lf 1925216) (lf 3288473609) (lf 3288473609)) (lf 12617949362) (lf 14698569883) (lf 3408201)) (node (lf 119307280507017) (lf 9298023808194401697964) (lf 1108016365720846534) (lf 3539315)) (node (lf 1466531) (lf 127007486173319) (lf 1859763) (lf 10469859356))) (node (node (node (lf 13221798021) (lf 116561118134336) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 14698569875) (lf 3244315)) (node (node (lf 14161240211) (lf 2031851) (lf 14161240211) (lf 14161240211)) (lf 1107989974220161190) (lf 68725718556701) (lf 3473749)) (node (lf 33537051025429) (lf 12819325111) (lf 8389501029) (lf 3473791)) (node (lf 6641602578041397330052) (lf 1695939) (lf 8389615707) (lf 14227767331))) (node (node (node (lf 13356032135) (lf 15301640259) (lf 13356032135) (lf 13356032135)) (lf 11215908654132681342992) (lf 120960776315076) (lf 3260715)) (node (lf 83418980732527781374738436) (lf 9224227824150620029082) (lf 69825498701915) (lf 3318163)) (node (lf 14966546583) (lf 140750441906352) (lf 1957999) (lf 16644177936)) (node (lf 8486322024707295297670) (lf 14832738501) (lf 141304224768237) (lf 16912449571))) (node (node (node (lf 756688309476966532) (lf 14227955796) (lf 756688309476966532) (lf 756688309476966532)) (lf 12550840499) (lf 9076798002144061472918) (lf 3522871)) (node (lf 14429659287) (lf 106115557187765) (lf 1876069) (lf 3178861)) (node (lf 4362313745) (lf 55531042021381) (lf 1657384043480219696) (lf 15436283928)) (node (lf 1532077) (lf 14966989007) (lf 17249042680) (lf 2031784)))) (node (node (node (node (lf 1409359877) (lf 116560447045686) (lf 1409359877) (lf 1409359877)) (lf 15906218149) (lf 14027423888) (lf 3211529)) (node (node (lf 792713258540826760) (lf 15436906596) (lf 792713258540826760) (lf 792713258540826760)) (lf 1499191) (lf 53332555817045) (lf 3539273)) (node (lf 118757524684936) (lf 35738356211759) (lf 1108016365720617126) (lf 3219847)) (node (lf 55528894341157) (lf 7047012421) (lf 16712130775) (lf 1376291))) (node (node (node (lf 4764803079) (lf 15436611648) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 46734814781461) (lf 3244321)) (node (node (lf 46730922074131) (lf 1925246) (lf 46730922074131) (lf 46730922074131)) (lf 9076653868811560468630) (lf 105181121517887267174711324) (lf 3408215)) (node (lf 85837127663780156267462668) (lf 4362592317) (lf 8389500973) (lf 85771570872336)) (node (lf 1324083581831888902) (lf 1925339) (lf 16980599003) (lf 786467))) (node (node (node (lf 1140924421) (lf 1925187) (lf 1140924421) (lf 1140924421)) (lf 106114751766697) (lf 1540282755446358038) (lf 3178801)) (node (lf 30238247673863) (lf 68723570860085) (lf 69825364451415) (lf 3490145)) (node (lf 12819030159) (lf 811075) (lf 131407143362735) (lf 10200834072)) (node (lf 792726454291169416) (lf 14832738445) (lf 141304224522429) (lf 12080971828))) (node (node (node (lf 86321394720901) (lf 14228111444) (lf 86321394720901) (lf 86321394720901)) (lf 12550824083) (lf 136903762043033) (lf 3211583)) (node (lf 12282159251) (lf 139100906021045) (lf 13134568226422340206628) (lf 3342703)) (node (lf 6509764625) (lf 125907840311429) (lf 811091) (lf 138548666662936)) (node (lf 1925307) (lf 16040714439) (lf 3187075) (lf 105565196386356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080382004) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 1712209) (lf 3293443)) (node (node (lf 918828891648401540) (lf 15772336214) (lf 918828891648401540) (lf 918828891648401540)) (lf 33538661720085) (lf 136354006204568) (lf 3522881)) (node (lf 14429905047) (lf 106115557073053) (lf 129757741859012) (lf 3482023)) (node (lf 1335331) (lf 1026937276495052932) (lf 2023651) (lf 100066027552796))) (node (node (node (lf 4630814725) (lf 12214689846) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 6107619411) (lf 3211543)) (node (node (lf 936845489248239752) (lf 15301853284) (lf 936845489248239752) (lf 936845489248239752)) (lf 1396149973036613654) (lf 53332555767885) (lf 3293515)) (node (lf 12550643867) (lf 11732417495893935570990) (lf 876643) (lf 3473789)) (node (lf 95119098552453) (lf 1477237857751449608) (lf 140754200477912) (lf 12215148598))) (node (node (node (lf 10134560903) (lf 12885934144) (lf 10134560903) (lf 10134560903)) (lf 8781505959783715618958) (lf 1531274456545656852) (lf 3211559)) (node (lf 46730922074117) (lf 12685107355) (lf 121510330736797) (lf 3359067)) (node (lf 120956816408716) (lf 141300197744817) (lf 139104127590605) (lf 105562780467216)) (node (lf 127005875314855) (lf 7315497029) (lf 68727732019261) (lf 1884323))) (node (node (node (lf 92918464454791) (lf 16913031292) (lf 92918464454791) (lf 92918464454791)) (lf 864788446912544912) (lf 122610110881991) (lf 3506485)) (node (lf 10256632912558071889926) (lf 68723839311917) (lf 122610177982670) (lf 3342691)) (node (lf 122058542629014) (lf 1613893) (lf 7449944145) (lf 105563317338136)) (node (lf 96768365985928) (lf 6375989319) (lf 69827243663455) (lf 14228455508)))) (node (node (node (node (lf 1597573) (lf 15772057652) (lf 1597573) (lf 1597573)) (lf 90673421238059478307602444) (lf 663629) (lf 3416479)) (node (node (lf 11745222791) (lf 15301640288) (lf 11745222791) (lf 11745222791)) (lf 11363464594523139899412) (lf 14967070931) (lf 3211591)) (node (lf 1677910025) (lf 139100905971885) (lf 131407143526567) (lf 3424627)) (node (lf 811043) (lf 12027664488512300269574) (lf 2056403) (lf 10469769244))) (node (node (node (lf 13221568645) (lf 12214845494) (lf 13221568645) (lf 13221568645)) (lf 4228243495) (lf 14295916691) (lf 3490073)) (node (node (lf 12013723795) (lf 16913318012) (lf 12013723795) (lf 12013723795)) (lf 100617327796375) (lf 68725987057693) (lf 3375445)) (node (lf 12550627475) (lf 106115691372719) (lf 1925347) (lf 3383707)) (node (lf 125905424130181) (lf 1679555) (lf 17181909208) (lf 1597475))) (node (node (node (lf 13355835527) (lf 14362894422) (lf 13355835527) (lf 13355835527)) (lf 4362477613) (lf 120960776315090) (lf 3162411)) (node (lf 46732801187861) (lf 16845889723) (lf 1135028616763637916) (lf 3277149)) (node (lf 120958896808076) (lf 140750441922748) (lf 1135037413930598604) (lf 125353990062096)) (node (lf 127005875298439) (lf 14832771277) (lf 1711436586065559612) (lf 1925283))) (node (node (node (lf 92919001325701) (lf 14227865684) (lf 92919001325701) (lf 92919001325701)) (lf 3557187603) (lf 8191327264458147414166) (lf 3424567)) (node (lf 118207768879251) (lf 95507501207548606221221916) (lf 13060772240729089523746) (lf 3457381)) (node (lf 1946361873) (lf 5704818693) (lf 1657385143260479536) (lf 117657945423896)) (node (lf 483363) (lf 7449731087) (lf 1720444884831944766) (lf 1884328)))) (node (node (node (node (lf 1597587) (lf 105565330604086) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 6510223377) (lf 3547567)) (node (node (lf 97316511015053) (lf 2031712) (lf 97316511015053) (lf 97316511015053)) (lf 12148162724) (lf 16846119067) (lf 3424585)) (node (lf 10268885128) (lf 1564735) (lf 1108016365720846502) (lf 3252619)) (node (lf 1859747) (lf 127008023044231) (lf 1728691) (lf 16644276252))) (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 8043744303020015894674) (lf 3293467)) (node (node (lf 945853788618670227) (lf 16912449643) (lf 945853788618670227) (lf 945853788618670227)) (lf 1107989974220161174) (lf 68725718491165) (lf 3490133)) (node (lf 4093878293) (lf 12819292335) (lf 7315693645) (lf 3506559)) (node (lf 8412490009117514285188) (lf 1794255) (lf 8389615675) (lf 14228414548))) (node (node (node (lf 7305658333200028598407) (lf 15302418532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783081) (lf 1761367) (lf 3309867)) (node (lf 1237015) (lf 1548349) (lf 53332690001999) (lf 3375457)) (node (lf 12819062927) (lf 565315) (lf 8523735119) (lf 138548129792016)) (node (lf 97318121824421) (lf 15906480325) (lf 141304224768221) (lf 16912769148))) (node (node (node (lf 15944059559941) (lf 15772319828) (lf 15944059559941) (lf 15944059559941)) (lf 12148170899) (lf 9076798001593970114710) (lf 3178813)) (node (lf 100615582834823) (lf 106115557187741) (lf 59930162520101) (lf 3309933)) (node (lf 6509797393) (lf 97926681115943859833552900) (lf 1007715) (lf 10201423896)) (node (lf 1433763) (lf 16040730831) (lf 17249042624) (lf 16912810108)))) (node (node (node (node (lf 2483101701) (lf 117659958689846) (lf 2483101701) (lf 2483101701)) (lf 12684992653) (lf 1728595) (lf 3326217)) (node (node (lf 936828446616682632) (lf 15301697636) (lf 936828446616682632) (lf 936828446616682632)) (lf 34638307680279) (lf 68725987057755) (lf 3162443)) (node (lf 14496768136) (lf 69823350956087) (lf 9076870067985174806694) (lf 3375485)) (node (lf 55528357404677) (lf 4765294601) (lf 16712130743) (lf 1376419))) (node (node (node (lf 1543626759) (lf 12885778496) (lf 1543626759) (lf 1543626759)) (lf 16040452263) (lf 51132995510293) (lf 3293473)) (node (node (lf 46732801122323) (lf 16913465468) (lf 46732801122323) (lf 46732801122323)) (lf 4228358203) (lf 139103053766869) (lf 3424599)) (node (lf 103914386186381) (lf 4362592305) (lf 7315497005) (lf 9663963152)) (node (lf 100617059377319) (lf 1053962173398220994) (lf 16980598971) (lf 1335392))) (node (node (node (lf 1677795333) (lf 1597547) (lf 1677795333) (lf 1677795333)) (lf 97318390276241) (lf 1540278906820018198) (lf 3375413)) (node (lf 47830433718279) (lf 68723570860061) (lf 69825364418639) (lf 3514795)) (node (lf 14966513807) (lf 1614019) (lf 131407344877774) (lf 10939990040)) (node (lf 96768366002340) (lf 15906480269) (lf 1153060609606910140) (lf 12215189558))) (node (node (node (lf 95118293082253) (lf 14362083414) (lf 95118293082253) (lf 95118293082253)) (lf 6863008549520194945170) (lf 136903762026649) (lf 3277119)) (node (lf 14429642899) (lf 139100906021021) (lf 13134550210374361710628) (lf 3375473)) (node (lf 6510092313) (lf 125908377182341) (lf 811059) (lf 10201579544)) (node (lf 1053944579064430754) (lf 13893165199) (lf 3195139) (lf 12080144436))))) (node (node (node (node (node (lf 1106053) (lf 125356405981236) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 6510223439) (lf 3326211)) (node (node (lf 9731956871) (lf 16644751446) (lf 9731956871) (lf 9731956871)) (lf 1387141674136125476) (lf 6376104027) (lf 3547567)) (node (lf 7896026202252887867526) (lf 139101174472877) (lf 129757741858980) (lf 3506545)) (node (lf 303139) (lf 1630279) (lf 2023635) (lf 105563585773596))) (node (node (node (lf 78582687194285503361908741) (lf 15772074038) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288719399) (lf 5839151123) (lf 3277079)) (node (node (lf 1204243) (lf 1884267) (lf 1204243) (lf 1204243)) (lf 11437260579116744491030) (lf 68725987057749) (lf 3342667)) (node (lf 14698127515) (lf 11732696719620923932718) (lf 1007723) (lf 3506557)) (node (lf 125905692598437) (lf 1477237857751433224) (lf 17181909238) (lf 12885426211))) (node (node (node (lf 11208302727) (lf 14227767363) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 119311307530437) (lf 3227943)) (node (lf 46732801155093) (lf 16845873339) (lf 139103053717661) (lf 3440987)) (node (lf 120958896808090) (lf 141300197728433) (lf 139104127590573) (lf 116557896908816)) (node (lf 127004935774343) (lf 7315628109) (lf 68726792364093) (lf 876579))) (node (node (node (lf 92919001325703) (lf 1032259) (lf 92919001325703) (lf 92919001325703)) (lf 1466419) (lf 119311441649815) (lf 3522869)) (node (lf 10256777027746147745798) (lf 68723570810925) (lf 6510338141) (lf 3375461)) (node (lf 122058542629006) (lf 5704884293) (lf 7449944113) (lf 10201096216)) (node (lf 368675) (lf 7449731143) (lf 69826438225983) (lf 14362673238)))) (node (node (node (node (lf 1335431) (lf 16644472884) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 6510223437) (lf 3449251)) (node (node (lf 13892968591) (lf 1884256) (lf 13892968591) (lf 13892968591)) (lf 1387141674136010772) (lf 16846151899) (lf 3227975)) (node (lf 1677893641) (lf 139100905971869) (lf 127008828350631) (lf 3473779)) (node (lf 1351843) (lf 127008023109831) (lf 2056371) (lf 125354795368476))) (node (node (node (lf 11074117765) (lf 12885450816) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 14698602707) (lf 3522841)) (node (node (lf 14161207443) (lf 1884286) (lf 14161207443) (lf 14161207443)) (lf 105015642742935) (lf 68725718556749) (lf 3391829)) (node (lf 981886983818403986) (lf 12953575607) (lf 2056427) (lf 3408255)) (node (lf 125906229502117) (lf 1794253) (lf 2056315) (lf 1335363))) (node (node (node (lf 11208417415) (lf 786499) (lf 11208417415) (lf 11208417415)) (lf 3288702993) (lf 118761551708356) (lf 3195179)) (node (lf 46732801122309) (lf 12550824091) (lf 1826911) (lf 3293533)) (node (lf 10403111055) (lf 1153027620231151792) (lf 1067481769849749676) (lf 15436218384)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 14020088513050138345532) (lf 2031651))) (node (node (node (lf 92919001391241) (lf 125358553464916) (lf 92919001391241) (lf 92919001391241)) (lf 3691405331) (lf 9076798002144061571222) (lf 3473719)) (node (lf 10268893319) (lf 95509714830349899919622172) (lf 15504023779) (lf 3506533)) (node (lf 4362313753) (lf 6778560517) (lf 1657385143260282928) (lf 10201333784)) (node (lf 10994736881380318609442) (lf 100949364644900102929432590) (lf 1720444884026638398) (lf 1376363)))) (node (node (node (node (lf 873787397950718084) (lf 12214362166) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 14027440332) (lf 3383707)) (node (node (lf 97316510998665) (lf 16912449632) (lf 97316510998665) (lf 97316510998665)) (lf 103366241173668) (lf 9224371956933029675162) (lf 3457353)) (node (lf 118757524684936) (lf 35738356244535) (lf 1071983720075411622) (lf 3449251)) (node (lf 1351717) (lf 963883583311200390) (lf 1126035161941164210) (lf 138548935098396))) (node (node (node (lf 1543577607) (lf 12885688384) (lf 1543577607) (lf 1543577607)) (lf 16040468655) (lf 1744981) (lf 3490077)) (node (node (lf 15944596496403) (lf 16913358972) (lf 15944596496403) (lf 15944596496403)) (lf 1107986125593821334) (lf 105180088500219139439820828) (lf 3539285)) (node (lf 6241361941) (lf 864796144299327662) (lf 7315693613) (lf 3539327)) (node (lf 8412526040113556504708) (lf 1925327) (lf 8523833435) (lf 14362001443))) (node (node (node (lf 1122313) (lf 1884227) (lf 1122313) (lf 1122313)) (lf 97318524493969) (lf 52232641372183) (lf 3326251)) (node (lf 30238247673875) (lf 35738222026805) (lf 69825498701911) (lf 3408225)) (node (lf 14966546575) (lf 581699) (lf 8523735087) (lf 9664708624)) (node (lf 92919941079177) (lf 13758931085) (lf 141304224653533) (lf 1032227))) (node (node (node (lf 24740152582149) (lf 16644735060) (lf 24740152582149) (lf 24740152582149)) (lf 12550856883) (lf 136903762043093) (lf 3277117)) (node (lf 118207768879239) (lf 139101174472891) (lf 59930162274341) (lf 3342701)) (node (lf 6510092317) (lf 125908377247941) (lf 1007699) (lf 15771828248)) (node (lf 1532079) (lf 14027448463) (lf 17249009856) (lf 1376382)))) (node (node (node (node (lf 4630585349) (lf 12214599734) (lf 4630585349) (lf 4630585349)) (lf 15906349229) (lf 5839167571) (lf 3244301)) (node (node (lf 7674638247921714299016) (lf 15772450916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396149973036711974) (lf 68725718605909) (lf 3195211)) (node (lf 1270046982634954770) (lf 69823350956079) (lf 860261) (lf 3391869)) (node (lf 55528894275589) (lf 1477237857751449668) (lf 16577781975) (lf 12080021539))) (node (node (node (lf 2617434119) (lf 15772155968) (lf 2617434119) (lf 2617434119)) (lf 12819226767) (lf 1531274456545771588) (lf 3326241)) (node (node (lf 29139004497941) (lf 2031742) (lf 29139004497941) (lf 29139004497941)) (lf 4228341787) (lf 121510733455517) (lf 3473751)) (node (lf 121506572230797) (lf 4362575921) (lf 68726792429645) (lf 11275468816)) (node (lf 96218610196615) (lf 6241787981) (lf 16846119099) (lf 15301640227))) (node (node (node (lf 1677860873) (lf 2031683) (lf 1677860873) (lf 1677860873)) (lf 106114751766673) (lf 1540282755446259734) (lf 3391797)) (node (lf 47832447000599) (lf 35738221977645) (lf 12913288357932669026382) (lf 3539297)) (node (lf 14966841495) (lf 1630403) (lf 131407344681134) (lf 11275534360)) (node (lf 792726454291169416) (lf 1695823) (lf 1153060609606779068) (lf 12886278208))) (node (node (node (lf 112710479126669) (lf 125358687682646) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 136354006221012) (lf 3350935)) (node (lf 118209782145171) (lf 106115557138605) (lf 13134568226422339960868) (lf 3408241)) (node (lf 6510092305) (lf 1026937276964839618) (lf 679987) (lf 10469269532)) (node (lf 3288703013) (lf 16040845519) (lf 3227907) (lf 13087703092))))) (node (node (node (node (node (lf 1204357) (lf 15436513332) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 663631) (lf 3350935)) (node (node (lf 11745239183) (lf 138552827412566) (lf 11745239183) (lf 11745239183)) (lf 1387141674136125460) (lf 104576584825608357357961242) (lf 3178821)) (node (lf 1253401) (lf 139101174472861) (lf 125909249589412) (lf 3359091)) (node (lf 319523) (lf 5839118407) (lf 2023603) (lf 116558702215196))) (node (node (node (lf 9463472261) (lf 16644489270) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 14430150867) (lf 3375385)) (node (node (lf 1543675923) (lf 1925350) (lf 1543675923) (lf 1543675923)) (lf 105015642841255) (lf 53332555767837) (lf 3359055)) (node (lf 102814874558611) (lf 106115691405495) (lf 1941739) (lf 3539325)) (node (lf 99517145063557) (lf 12175328519692063703106) (lf 140754200477912) (lf 12886237248))) (node (node (node (lf 13355786375) (lf 14228676692) (lf 13355786375) (lf 13355786375)) (lf 4362477615) (lf 121510599237829) (lf 3309863)) (node (lf 29139004465157) (lf 12819325107) (lf 139103053652125) (lf 3490139)) (node (lf 990895282651873420) (lf 106115624304816) (lf 130307497500845) (lf 117657408552976)) (node (lf 127005875364007) (lf 7315496973) (lf 1711436586065690716) (lf 1925155))) (node (node (node (lf 84122371432581) (lf 1597566) (lf 84122371432581) (lf 84122371432581)) (lf 3691421747) (lf 122609976533143) (lf 3359031)) (node (lf 10268893331) (lf 68723570810909) (lf 1585320401457348688) (lf 3391845)) (node (lf 122058542596238) (lf 6778626117) (lf 7449747505) (lf 13087473688)) (node (lf 385059) (lf 5302181903) (lf 1720444884832075870) (lf 1376352)))) (node (node (node (node (lf 1597575) (lf 138550545711156) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 794705) (lf 3482023)) (node (node (lf 927837190414786694) (lf 876640) (lf 927837190414786694) (lf 927837190414786694)) (lf 103366241173668) (lf 14967070875) (lf 3375433)) (node (lf 1261021641035644936) (lf 139100905906333) (lf 131407143297191) (lf 3506547)) (node (lf 1368227) (lf 118211393151111) (lf 1859795) (lf 15436316700))) (node (node (node (lf 13221601413) (lf 13087801408) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 14430134419) (lf 3195163)) (node (node (lf 12013756563) (lf 2031723) (lf 12013756563) (lf 12013756563)) (lf 855784546461073558) (lf 51132995575837) (lf 3424597)) (node (lf 1286173) (lf 12953575599) (lf 1941613) (lf 3441023)) (node (lf 125906229436549) (lf 1925325) (lf 8523849851) (lf 1597603))) (node (node (node (lf 13355901063) (lf 1597536) (lf 13355901063) (lf 13355901063)) (lf 4362477585) (lf 120960574963908) (lf 3244331)) (node (lf 83417800140907063963435012) (lf 16845856923) (lf 53332690034775) (lf 3211615)) (node (lf 12819062935) (lf 140750441922736) (lf 1135037413930401964) (lf 9664552976)) (node (lf 8486285992611741450374) (lf 14027432077) (lf 1711436585126035516) (lf 2031779))) (node (node (node (lf 684626317392527492) (lf 15436775508) (lf 684626317392527492) (lf 684626317392527492)) (lf 12282405043) (lf 9076770979996205891734) (lf 3506487)) (node (lf 12282175639) (lf 95509714816837451367415836) (lf 8634112179769926238370) (lf 3539301)) (node (lf 6509797401) (lf 55531042086981) (lf 1657385142991847472) (lf 125354526933016)) (node (lf 1433773) (lf 14027448519) (lf 141304224751809) (lf 1925288)))) (node (node (node (node (lf 1089541) (lf 13087719478) (lf 1089541) (lf 1089541)) (lf 11611185293) (lf 14027440272) (lf 3178761)) (node (node (lf 114908697043081) (lf 1032288) (lf 114908697043081) (lf 114908697043081)) (lf 12617949348) (lf 1810525) (lf 3490121)) (node (lf 14496768150) (lf 69823350956091) (lf 1108012517094375590) (lf 3187075)) (node (lf 29140078338053) (lf 1035941177349128326) (lf 16712130791) (lf 10470015004))) (node (node (node (lf 2617319431) (lf 125357211287616) (lf 2617319431) (lf 2617319431)) (lf 12819226791) (lf 51132995624981) (lf 3178785)) (node (node (lf 29138736029715) (lf 1032299) (lf 29138736029715) (lf 29138736029715)) (lf 1107989974220062870) (lf 105181121531399715726917660) (lf 3359063)) (node (lf 6241624093) (lf 1581121) (lf 8389501005) (lf 83572547584016)) (node (lf 1368103) (lf 1794243) (lf 8523833403) (lf 14362632278))) (node (node (node (lf 1677795335) (lf 1884355) (lf 1677795335) (lf 1677795335)) (lf 106114751783057) (lf 1540282755446358086) (lf 3457325)) (node (lf 47830433718291) (lf 33539064504349) (lf 69825498701903) (lf 3473761)) (node (lf 14966841499) (lf 680003) (lf 13503584176538449985582) (lf 85772107743256)) (node (lf 97318121808009) (lf 15906611405) (lf 141304224653501) (lf 1335422))) (node (node (node (lf 9887797121270329483268) (lf 138552693194836) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12282388627) (lf 119311441764505) (lf 3309885)) (node (lf 118209782161559) (lf 103916399665309) (lf 13134568226422340206660) (lf 3285391)) (node (lf 4362280977) (lf 117111747289221) (lf 1007667) (lf 16644243480)) (node (lf 1925295) (lf 14966972615) (lf 3162371) (lf 100067638165556)))) (node (node (node (node (lf 2483200005) (lf 125356540198966) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 6107603027) (lf 3178773)) (node (node (lf 936845489248256140) (lf 16644866148) (lf 936845489248256140) (lf 936845489248256140)) (lf 1396149973036711958) (lf 51133398294557) (lf 3244363)) (node (lf 1270064576834265106) (lf 69823216705591) (lf 893035) (lf 3416479)) (node (lf 10773348923200854310916) (lf 1477224662940811272) (lf 16577781943) (lf 12080930868))) (node (node (node (lf 4764917767) (lf 16644571200) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 1531274456545771540) (lf 3178789)) (node (node (lf 46731190542357) (lf 16912466044) (lf 46731190542357) (lf 46731190542357)) (lf 12819341499) (lf 139103053766813) (lf 3490135)) (node (lf 121508719730829) (lf 1441187619047702576) (lf 68726792429613) (lf 98965710602256)) (node (lf 127005338443943) (lf 7315529805) (lf 1135045110511911098) (lf 15302156388))) (node (node (node (lf 9739988966106397196292) (lf 2031811) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 106114751733905) (lf 119311441748167) (lf 3424565)) (node (lf 47832446984211) (lf 35738221977629) (lf 14967070935) (lf 3228003)) (node (lf 104463940632718) (lf 1728707) (lf 7449976913) (lf 98966247473176)) (node (lf 92919873962120) (lf 5436465223) (lf 1139548160517701820) (lf 1376323))) (node (node (node (lf 95118293049477) (lf 15436791894) (lf 95118293049477) (lf 95118293049477)) (lf 33538661834789) (lf 119311374647448) (lf 3375425)) (node (lf 12282159239) (lf 106115557138589) (lf 125909316706469) (lf 3441009)) (node (lf 1297071878934036496) (lf 954875284410613892) (lf 1666398938913718322) (lf 11275567132)) (node (lf 4094042157) (lf 16040714383) (lf 3252619) (lf 116560312827956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabe1578587056d 0xa5a15bc26f0565 0x16bc2f548c1834e 0x231620e84589187) (w 0x231e10a82170281 0x1ac42e385750879 0x1bac306860f0e42 0xda428e84fd0dd2)) (q (w 0x15d42f5460f8a62 0x232e38f86e69193 0xf5404148cd8dfa 0x99c0628286919f) (w 0x234e17f829091a3 0x1a3c46ac72b0d6d 0x2366395866691af 0x1b5446dc71f0e39))) (q (q (w 0x67a46fc5c711bb 0xc2fb85f90c7e 0x238e120808e91c3 0x23962c385910a25) (w 0x19bc2f58577053d 0x1afc30686110e5e 0x15f422c48e78d76 0x23ae133829e91d3)) (q (w 0x23b613c82770669 0x1ca2477c41d087d 0x23ce38d88f18e56 0x23d607380ed0029) (w 0x161423848f780f2 0x236c37e446b88d6 0x23e62b485c708e3 0x20d247dc0bd050d)))) (q (q (q (w 0x23fe44a88fd8bde 0x2406194832f03f5 0x240e35b872b0d55 0x241630a87070afd) (w 0x210a483c71f0d01 0x1b4a484c8bf0bde 0x2436394890b8e56 0x22f2487c7150cbd)) (q (w 0xcb441549119212 0x24562bc84fa9227 0x1b5448bc71f0d59 0x242e48586b69233) (w 0x1b6248dc6670539 0x241c32e46d98db6 0x24762d785e6920f 0xa2248fc7150d5d))) (q (q (w 0x248635986110cc6 0x115c491c5750bcd 0x246e30a891a924b 0x17aa493c5af0bd1) (w 0x24ae2d789298636 0x18ba496c1c500a5 0x188c071462f8e32 0x188e0d081fa81c7)) (q (w 0x7ea497c5870521 0x99c144493184b2 0x24d639586fa9267 0x1a8a31ac6110c69) (w 0x7b41d386530da2 0x24e62cd85a6926f 0x249249dc2730521 0xa5a1f3c3e707d6))))) (q (q (q (q (w 0x181c32a43eb8342 0x232422b465583da 0xcb40e082ae924b 0x24fe2dd81fa927b) (w 0xeea4a0c4c50895 0xa424a1c4bd0986 0x8340fd494584de 0x252638f865c928f)) (q (w 0x217e3e7885f0029 0x252e35986db0cc5 0x99c490c9210881 0x1bac38186b0929b) (w 0x254627d8441129f 0x9dc4a9c1210165 0x70c2cf851892ab 0x2566186829092af))) (q (q (w 0x1aca4adc1bb055d 0xcb4159495d8db6 0x6340c781de92bf 0x258e2da85ea92c3) (w 0x25962c285930569 0x11024b3c4bf0775 0x194c0f649698afa 0x24d649a87288ca7)) (q (w 0x12524b5c1c503c1 0x78a094c4310252 0x11624b6c2590342 0x1adc394896f9192) (w 0x94c0f049718c2a 0x1edc42588f492e7 0x168415a48f581e2 0x25d60c781910f46)))) (q (q (q (w 0x524acc26f12b1 0x20ac4bbc0f301d2 0x243c390497990ce 0xb9c2e58287121f) (w 0x112a4bdc0bd0956 0x1c5439049439286 0x25fe48785ca92fb 0x1d1a4c0c4ab0b95)) (q (w 0x141443e49838142 0x7d424685be930b 0x23cc2e4448d83ee 0x262646c871a930f) (w 0x16bc18d85cb053a 0x263618d829c9317 0x1724252853110d9 0x8c41a3498f8b96))) (q (q (w 0x14143b74991846e 0xa124c9c52f0a62 0x153a4cac98f121e 0x123c271499787a6) (w 0x59c0af83f71333 0x16542e9844a9337 0x267e3098726933b 0xd741ca84271285)) (q (w 0x1afc492494380a2 0x19bc30686110e5e 0xc6c26a829d0cd6 0x268638a86ba924b) (w 0x24a422b89a38e5e 0x135449285770afa 0x26962cb85a8924b 0x17224d3c7150d25)))))) (q (q (q (q (q (w 0x19aa4cfc671133e 0xa74335c72f0e2a 0x6fc3ae49a98bd6 0x26b638985fc9357) (w 0x59a4d7c0030c9e 0x17ac4d8c0d30626 0x135435b872908ba 0x7fc12849b38b5e)) (q (w 0x15a42e480910aaa 0x1a1c1b985310ae2 0xe9c34d85f90cb2 0x139c00e84a90936) (w 0x1bec38d83a3073a 0x26cc30a868f0da6 0x103c26a87650ee6 0x8642a740918b5e))) (q (q (w 0x78a128c5030a0e 0xdce2a782130432 0x233c17981270291 0x74c0d280a103f6) (w 0xe7c02a83730a0a 0x139c24b84ab0eae 0x103c0c7868f0da6 0x1dd412883630ef2)) (q (w 0x19662df85948293 0xc4c0b480af0256 0x1ca422e85eb01a6 0x540a486150d6e) (w 0x1dbc128844506f6 0x26ac3ae80910a3a 0x1d8c2f787790b5e 0xea421a8775031e)))) (q (q (q (w 0xfdc2d283dd0766 0xd741ca83fb07de 0x165c1c280510a1a 0x269423a876b09aa) (w 0x14142eb82968123 0xc2c0fd41498352 0x164c2ec844e888b 0x1d822ecc293052e)) (q (w 0x6dc1c281c3124a 0x111617c84448d0f 0x1a1c3ae49b38522 0x269423a876b0122) (w 0xc4d6869e8123 0xb2c2df4687874e 0x26b613b85950566 0x172a46fc8df09cd))) (q (q (w 0x172a4dac60b0e3a 0x262415049b791ba 0x188e31182929313 0xa124dcc37b04a1) (w 0x9bc14949bb84ce 0x246048877a937b 0x1a424dfc4d508ad 0xe744e0c6ad0e3e)) (q (w 0x271623f85a89387 0x27262cb89c788a6 0x1a40f149cb8122 0x49425f8494939b) (w 0x274613881fa939f 0xa424e9c5430a09 0x99c14e49d585a6 0x2766186829693af))))) (q (q (q (q (w 0x276e17d830f03f5 0x131c4b349dd8296 0x4a24eec9dd12cf 0x1e41dd80150b72) (w 0x259e4b389dd00fa 0x27760c78239011e 0xcd24b3c77512cd 0x277e0b381610592)) (q (w 0x236434749e181a6 0x259c0be873693c7 0x1dac1c68763031e 0x259e4d5835d00a2) (w 0x259a302c6070c09 0x1d5a303c5ef1396 0x17bc3b1860702ea 0x141c10989968c0f))) (q (q (w 0x259e0d4850503c6 0x9e42ca82cf0165 0x265e00a845f08ca 0x7ec28381ab0b52) (w 0xd741b9854707a6 0x7ea2a3c051031e 0x6940d585a9132e 0x63c1ae85470a0a)) (q (w 0x1dba4cbc77500a2 0x27964cb89ab8a3a 0x10f42ba89930b8d 0x1a4430586ad0e3a) (w 0x279402a81d5073e 0x1da43bc84a5070a 0xb141a385f293cb 0x117c13c85950596)))) (q (q (q (w 0x6ac2d481fb002a 0x141c4f3c1d3034a 0x27a61b183690ede 0x1440c7835d13ca) (w 0x27a24f2c7690eea 0x1dd4028818f06ba 0x7544cb876e93d3 0x15d42e389930a62)) (q (w 0x182c356871d087a 0xe144f4839d0d22 0x264e3b48779094a 0x10f44cbc57909ed) (w 0x1b9e30586ad0dce 0x6fc20789e51325 0x2443b5850d0b2e 0xcc410a81fa8123))) (q (q (w 0x9bc15b82930522 0x279613a85949327 0x27a60b384650b51 0x272c30380910eb9) (w 0x171c2af85e68123 0x1b4c38d872f09ce 0x1adc35d86150c1a 0x1afa35dc4570c0f)) (q (w 0x27ae33789cb8db6 0x2a408249ed88ae 0x230449d801493df 0x27ce13a81fa93e3) (w 0x16a24fac31b13ad 0x165c1ae839508c6 0x24604883f700a2 0x16524fbc31b1351))))))) (q (q (q (q (q (q (w 0x32c21f49f98b72 0x165c2d249fb894e 0x172a048c09113fb 0xda441b49ff8b5e) (w 0x280e1ae83949403 0x115a502c531103d 0x199c4eb4a07883a 0x168a504c71b0c2a)) (q (w 0x14c44c245a388ea 0xfdc1ca49858a5e 0x27ae4f582a09417 0x283606e826708ba) (w 0x24943ed4a0f89aa 0x284e29c85c89423 0x1fe234bc6db0d2d 0x18b250ac813141a))) (q (q (w 0xc0c480462d8c26 0x110a50bc351069e 0xda421e4a1986d2 0x287605f87809437) (w 0x110c50fc91f0e41 0x141c29783630b8e 0x15d421f4a218a0a 0x184439086b30b96)) (q (w 0x288e32f86630c1a 0xa512ca19103d 0x2342513c5ff0bfa 0x1abc21f4a2985a6) (w 0xa1c390857d0c1a 0xe7a515ca230b96 0x26fa516c4431382 0x28be20e843f1206)))) (q (q (q (w 0x1ab4144857d087d 0x8dc4f44a318cba 0x48c0b149e98472 0x28d649287e49467) (w 0x28aa51bc3691009 0x207a51cc0c505c2 0xf0c2e34a3b86d2 0x1fdc0e187d8947b)) (q (w 0x71c4f982b2947f 0xda43f44a41831e 0x291651d81c31487 0xdfc1d683af1359) (w 0x140c2828031002a 0x291e0188382935b 0x1f62524c26f051d 0xb2c2ca4a4b818a))) (q (q (w 0x7ec5208275149b 0x19c2527c1c7031e 0x6fc0fd46718c26 0x294e19b85f294a3) (w 0x110a52ac9fd0b82 0x1c8430686af1496 0x14c44024a578b8e 0x296e29887e894b3)) (q (w 0x292c5104a5794ae 0x26b42938a4f0432 0x106c52b85a908ca 0x1440c7859706ba) (w 0x10d42d785c10a1a 0x117c4d64a4b8386 0x26b61ae85a908ca 0x1c842e3852f14ae))))) (q (q (q (q (w 0x292c21e86af0c1a 0x1434028818f0b2e 0x70c21a85af0b82 0x119422f8a4e9497) (w 0x141c2d485270432 0x292c1b18a450a06 0x129428685970532 0x292e0918146948b)) (q (w 0xb4c4c8878303f6 0xf6c2be828b02de 0x314128843f07ae 0x149c0c788130fee) (w 0x140c2838219032a 0x24ce062893294af 0x1e0411c812303f5 0x63c0b7816702c6))) (q (q (w 0x29760c785f31202 0x197c3578a571266 0x8642e387210c1a 0x141c293852f032a) (w 0x12942d785c10a06 0xf4c034837e8cbf 0x9640d2850503c6 0x7bc0bc81cd0e7e)) (q (w 0x1fe4405818f14ba 0x10d42e0805106ba 0x184c332480b8cbe 0x65435a89330c27) (w 0x202c0628a210886 0x197c1b184a50b5e 0x1f6c12f80a28ccb 0x1541e483d50e82)))) (q (q (q (w 0xc4516837f02f2 0x1fdc0628a21081e 0x197c1b186651026 0xd742d4846308ca) (w 0x129421a85af070a 0x183439085c68cbf 0x199651286af140a 0x202e1ab83590afd)) (q (w 0x6c011840f1459 0x17fc2fe880b0006 0x147c0c281ed0c9e 0x24cc19080d901aa) (w 0x198c14e82a10b8e 0x184433387070e42 0x1abc35986150c1a 0xb6417282670d56))) (q (q (w 0x129406285af1456 0x17f612f83468047 0xa740bc83130e96 0x135c4d445ff8cd2) (w 0x1a6c0f683a70642 0x182c2ff47078c96 0x17e431f819f1462 0x226c4c881cd0e0e)) (q (w 0xdac1b483650f7a 0x110c21f8353083e 0x1440c783850046 0xb9416981b704ce) (w 0x3142d78a2b05b2 0x26bc0f64023894a 0x36406a819d0bff 0xa7415089330642)))))) (q (q (q (q (q (w 0x185430886670cc6 0x280422186ab0d66 0x20dc3d2882d1076 0x28ac17282d90046) (w 0x6dc062866504ce 0xe72011c4a50b5e 0x1474207860b0d22 0x296451b85c70e3a)) (q (w 0x291432f8023100a 0x16bc2868597070a 0x29544fe8091094a 0xac1e9837e8047) (w 0x6a44b385050a0e 0x7d44d681cc8c23 0x9cc1d685950b7e 0xc400a837f085e))) (q (q (w 0x63c1ae85030a0a 0x3ec0b4465f80a2 0x8dc24685bf0926 0x63c0e681f50472) (w 0x3f452744938b82 0x10bc13985950926 0x141c0d681af002a 0x153a07ec18f0b2e)) (q (w 0xf4c4de81cd03de 0x149c30880fd0a02 0x1434028818f06ba 0x3f601185c1086a) (w 0x6a41bf83af0cbd 0xebe28185050062 0x165c1ae802301fa 0x3f62e084350a1a)))) (q (q (q (w 0x1fd21d7c35d075d 0xd741d785270c22 0x288c14343af8b82 0x31432fc5770927) (w 0x151a332ca3905c2 0x141c1b18a2d00aa 0x17ca2a3c3850a0a 0xb2c1a346b38b82)) (q (w 0x540fd82790b2a 0x6ac0e981a505a6 0x103c22f85470926 0x20ac2d480c504ce) (w 0x6fc35988b91022 0x3f41d787f50386 0x1440c7859706ba 0x170421a80910a1a))) (q (q (w 0x110a07ec9fd094a 0x147420783691386 0x31401181d39146 0x1294048838504fa) (w 0x193c0f642cb81fa 0x151e50f843e875f 0x15cc27b464f8b8e 0x12941c281d28d67)) (q (w 0x1c8452d85c68e0f 0x202e25286af0c1a 0x110a4d6c69f074d 0x16bc252880b1486) (w 0x26be17f89f09017 0xda4512c16f0f19 0x63c2e085f3135e 0x28e617881fa9463))))) (q (q (q (q (w 0x1c842e385311449 0x28c422186af0c1a 0x8c2f9880b135e 0x63c1ae87070b5e) (w 0x12942e0809100a2 0x1a42357c0fd13fa 0xda41ce85c711b6 0x1e3428e840f0a62)) (q (w 0x27a40e64707894a 0xbfc4d7829104de 0x17cc2d484630e0e 0x1440c7838506ba) (w 0x7ea383c5af0b82 0x27c4184c30905ee 0x165c38380229017 0x1abc05f80fd13fa))) (q (q (w 0xc243cb40238122 0xb1431140fd9172 0x27c2311c52d0b1a 0x63c1ae81bf01fa) (w 0x15d42e540fd80a2 0x182c356871d087a 0x1c0638187008e0f 0x204405f80fd0fe9)) (q (w 0x24416586af0046 0xda428e839c8047 0xb2e0bd890881fb 0x1252357c91b0d1d) (w 0xac1b9491b824a 0x141428383d306fe 0x28c6465869093d3 0x1f72038c02900e1)))) (q (q (q (w 0x27f42f78a4382f6 0x8541484a458122 0x2966062828894af 0x277a52ec5ef0b49) (w 0x5bc41e878513ba 0x1c0c34a49dd82f6 0x28760628a1c8d2b 0x882057c0af04f5)) (q (w 0x11944ee4a5f80f6 0x1441ae85a908c6 0x29740df81c3071a 0x270422049dd8b2e) (w 0x27764ee809094c3 0xb42531c0790295 0x290c0484a658246 0x27762cb8a5d13ba))) (q (q (w 0x1102533c5450a09 0x5bc3c24a6986c6 0x15dc2f54a6b82f6 0x17e42fb800294db) (w 0x17e60e187f28bef 0x26bc537c16f0f29 0x4840b149af86ba 0x6ac0d280151202)) (q (w 0x28a41a34a7193d2 0x1abc30583130cba 0x29c445080fd0d22 0x5e43ca875304be) (w 0x26bc407826702de 0x6dc0c7838506ba 0x22d421a850d00a2 0x11942318829081e)))))))) (q (q (q (q (q (q (q (w 0x19763f985970b52 0x1974357c5f30b49 0xcb41a3465d8b2e 0x27742fc865c935f) (w 0x10fa011c0910046 0xa4232ec60b0d5a 0x277613786ad8612 0x116a514c8d50cb5)) (q (w 0x3741338a7193d6 0x29d6069845c94e7 0x29de0c2818914b1 0x29e621a85971389) (w 0x71c4ee40238046 0x202c0e649dd831e 0x70c3fa4a7b831e 0x29fe13a82d094fb))) (q (q (w 0x28fe4088925147d 0x2a063c189250f2d 0x1f92541c41d137d 0x5ec4184a8588ea) (w 0x17bc0118091150f 0x5ec4194a8993fa 0x112a546c4d51517 0x7e41dd4a8f892e)) (q (w 0xf4405584bb04f6 0x11b4226899d0896 0xd741c68475084e 0x2a34286818f0b2e) (w 0x26920fcc4cd0bde 0x13540fc81c3150a 0x7ec2e889e483f3 0x26762f787dc8977)))) (q (q (q (w 0x220a4f2c1c31489 0x20f6412883d124a 0x2a2a522c5ef14d5 0x2914262844b084e) (w 0x5ec50a4a458bde 0x7e40db8385148a 0x27f42f789e51512 0x283c41941f98122)) (q (w 0x11d40bd88130ff2 0x6dc1c289e503f2 0x2a244fe85ef0122 0x2444fe85c10596) (w 0x6fc22289f083f3 0x22e43fa89e5831e 0x26ca50ac35d00a2 0x29160c781cd04de))) (q (q (w 0x27942d484751079 0x7e450a8a430386 0xd744fe85ef1512 0x1440db8597070a) (w 0xac00a41f98122 0x78c2c98273089e 0x27c40d0820f0526 0x69c2158014907b)) (q (w 0x20f44e882930b2a 0xecc1da8a7b0996 0x188c23a83950752 0x70c0df89f10b52) (w 0x63c028850d0b2e 0x5bc3bf483d86ba 0x1440c781cd13ba 0x296c2e449d18fde))))) (q (q (q (q (w 0x1adc0d786150e36 0x1fd44df80150b5e 0xd742ca841b0856 0x1fcc14985bf070a) (w 0x59a3f7c2d30fde 0xecc3f78273020a 0xd741ca83f707f6 0x5e439e41058fca)) (q (w 0x1c400a802d013a 0x414148829704e6 0x7d411b8231038e 0xe541fd83ef13a2) (w 0x14342cb85a908ea 0xd740c780510122 0xa82038c1f9107a 0x141a04ec45b0afa))) (q (q (w 0x1adc04e410586f6 0x6fc405409d8cce 0x5bc3c347ef831e 0xd743f188730fde) (w 0x8c038809100a2 0xd744f389e880e3 0x202e4398051031e 0x20f61698313068d)) (q (w 0x16bc2f9898f053a 0x21dc0e1881904ce 0x15c41228879036e 0x1834333871d0dfe) (w 0x1a4434986150c16 0x21dc43685310d1e 0xf2c0a981468c17 0x1ec0518099082a)))) (q (q (q (w 0x265416983471202 0x97c3c381e3032a 0x21e42d785f312f6 0xe8c02a805d0e8a) (w 0x202c436851d0c16 0x6fc40c8267081e 0x21a41c687e30386 0x21dc3ff89fd1392)) (q (w 0x63c2cb838510e6 0x7e401180910a1a 0x11d42d4402380e2 0x8c306c5970c17) (w 0x221c50788288e3b 0x263e0288a029017 0xa8418980d31335 0x6544c24995853a))) (q (q (w 0x260a4c2c2850b92 0xe8c122805500ba 0x260e298851d0ae2 0x544e4c1210289) (w 0x21f412889b9088e 0x1c6c4c282d31306 0x185432d868f0df6 0x103c2d489950cce)) (q (w 0x263c1d483fb07de 0x283c4bd88830f12 0x63c2cb835d04ce 0x16bc011850d00a2) (w 0x2440fc871d1016 0x282333c385036e 0x1743ed874104be 0xd8c207839f00aa)))))) (q (q (q (q (q (w 0xea41fd83ef04a2 0xe543478825070a 0x244286805106ba 0xfec1ca482583f2) (w 0x230c06983131336 0xd7435b872908ba 0x25ee40d84d5070a 0x1d0412280550141)) (q (w 0x14740bc85710746 0x263c1fd83ef081e 0x1bec412881f140a 0x17cc4bd86150d1e) (w 0x2440fc880b00a2 0x1c743338385036e 0x1c7603d809e8ccf 0x202e4c784751285))) (q (q (w 0xe52412c6671055 0x17ca4a1c35d0c16 0x434144497b83f2 0x14141b18195073e) (w 0x14bc29888a304a2 0x196c347871b0b8e 0x15d4272809d0c2a 0x29cc50680dd081e)) (q (w 0x202c1d4838d1112 0x242445c816f0f2e 0x2094133897b066e 0x14340db83850cce) (w 0x27601181f90122 0x7ec03f825d013d 0x59407c8123002a 0x1d54333c32d1336)))) (q (q (q (w 0x1440c7835d0f2e 0x11744d888c29017 0x1b4c30a86b70e52 0x1d1a30ac4d509ce) (w 0x63c1ae87890cce 0x1fc0a5466780a2 0x5409181fb0606 0xab43bf80f902ca)) (q (w 0x1ca6028818f06ba 0x1ca4412c32d1335 0xe142078615092e 0x5bc0bc880b0cce) (w 0xed41fd83ef07ee 0x11d4028835d072a 0x8c04885970b52 0x1f7404e81c70386))) (q (q (w 0x7e43f9809d0386 0x114230ac09d0386 0x7c42df466786f6 0x1ca62c5852d149e) (w 0x202e3f284d50fe9 0x25ee21582770b29 0x1f620fcc1f914a5 0x7e603881f90c2a)) (q (w 0xc4c0b289ef02cd 0x204426a845d11ce 0x27440087f701ba 0x1441c281f90386) (w 0xfec1fb80710122 0x250c2cb85a5071a 0x8e2cb80510046 0x165c038c47b0b51))))) (q (q (q (q (w 0x28fc3fc40918046 0x6dc40788010bde 0x165c2d48479070a 0x28443fa409d8046) (w 0x71c3ee84790fca 0x6dc2f789e5148a 0x11e41ca83b5070a 0x8c02885970b52)) (q (w 0xbfc4c841f986ba 0x129c3088795039a 0x1b4c07e84e71142 0x2a0c35b872b0d1e) (w 0x63c484884109aa 0x1e52308c40f10ee 0x18443f987ef02ea 0x1434028835d070a))) (q (q (w 0x165407484328c23 0x7ec15f82c5056e 0x71c4de8291042a 0x7e4443861104de) (w 0xe541da83b3013a 0x165c0c785a908f2 0x8c286805106ba 0x2762cb85a50122)) (q (w 0x28ba0fcc0b10865 0x1e540658611894e 0x221c26488bf028a 0x16ec16282cf10ee) (w 0x1fbe34780fc8c2b 0x165c4a1c4790b51 0x26a4c2c0231307 0x10cc25d498f80ce)))) (q (q (q (w 0xc4003850514ce 0x16521bec37d06fe 0x9d400384bb8866 0x17442a281fb0362) (w 0x74a4d8c5030a0e 0x1dfc06584a70c22 0x7ec03f87e503a7 0x44c15585950c2a)) (q (w 0x266a308c18f004e 0x174c2ca82a70556 0x74c0c789db0296 0x1c21986110fca) (w 0xea41be89b107f6 0xe541d983850bf2 0x71c011898500a2 0x143404e827d0386))) (q (q (w 0x174e0c7859706ba 0x74c308c12102c1 0x174c4bb80150fca 0x63c2fc837d1362) (w 0xecc1d481c704fa 0xd741ca83fb07ee 0x70c286898500a2 0x8c2cb8385013a)) (q (w 0x165c2d281c30fc6 0xdf64a1839483a7 0x165c03881d3076a 0x74e011805106ba) (w 0x28404c83cf0829 0x174e51a87da879f 0x277c03688f70135 0x5f454087410137))))))) (q (q (q (q (q (q (w 0x63c0db892502ea 0x17e619b835d070a 0x5f43c4809b0e8d 0x63c2fc833702ea) (w 0xe541fd83ef07ee 0x8c0df805106ba 0x6dc2e9898503a6 0x26e4c281d3070a)) (q (w 0x7ec16681270975 0x15fc2d685df0a8a 0x1a7c38986df09d6 0x128c4ed8145074e) (w 0x20dc3c284970932 0x1c3c07e89fb09ce 0x1b6c34786ab0da6 0x2a0c35b86bf0e56))) (q (q (w 0x6fc2078267083a 0x20ec409883109aa 0x20cc3ee87a5105a 0x26c03885a50bde) (w 0x14341c28597031e 0xed40e9809d0046 0x26141ca83dd0766 0x265204dc05106ba)) (q (w 0x278422d412784ce 0x49c33786db0d7e 0x222420e882b070a 0x6dc0df807110f2) (w 0x74c04e80230b2e 0xfec1fb85ef0fea 0x1694028835d072a 0x26e2cb89850136)))) (q (q (q (w 0x153a093c1250289 0xbc282814b043a 0x1e54128837f0062 0x1aac07e89fb1142) (w 0x132435b872b0d1e 0xecc20e8a83081e 0x11e41ca88870752 0xe1403885a910ee)) (q (w 0x22fc02888b506ba 0x2742cb850d0046 0x32c249409b8136 0x14c42e3409d85ce) (w 0x48415384ba83a7 0x124e1ae81611336 0x70c2d484790fc9 0x165225dc0230b2e))) (q (q (w 0xb2405785bf03f2 0x7e61ae899b02c2 0x13261ca83b307f6 0xd740c784791106) (w 0x10d413e85c100a2 0x135425d85d38b52 0x8c2868597099a 0x282c2e945f98136)) (q (w 0x174e028835d1286 0x12942d786071505 0x181c25d85d28c0f 0x14341c285970bf2) (w 0x20c225dc09b0046 0x124c3c38175104a 0xecc1fb83fb0e52 0x1c42d48479072a))))) (q (q (q (q (w 0x1434028835d0b2e 0x124e04d85c10046 0x16a443984790991 0x1441ae818f00e2) (w 0xd741be44c984fa 0x124c26483f700a2 0x1704011850d0b2e 0x19621bec4bb0136)) (q (w 0xb342ca449384f6 0xb1c52642cf859e 0x10cc24982cf02ca 0x1354303449381ce) (w 0xfec07784928977 0x16a423c83950766 0xd742cb818f0122 0x1704011850d00a2))) (q (q (w 0x2461be827d0136 0x1441ae84671415 0xed4078839488cf 0xd741be84670122) (w 0x1722048c02300a2 0x7e21bec53905ca 0x63c0db8a7101a6 0x22e413e85c1070a)) (q (w 0x99c43c8889083a 0xfdc1fd8a7d1056 0x16a423c83950766 0xd742cb809100e2) (w 0x26c011850d00a2 0x7e603c898e8123 0x1aea188c2c30621 0x107440885af09aa)))) (q (q (q (w 0xe1440087ff094a 0x1c44c280910136 0x732048c5970046 0x8dc196834113e2) (w 0xd06028835d031e 0x4b417f899114f5 0x39c0778433059e 0x17cc1a0816502ce)) (q (w 0xecc1da80710b82 0xd741ca83fb07ee 0xbf451c412d80a2 0x244286812c8683) (w 0x26c4c280230b2e 0x16bc25588de8047 0x1e1c26a840f0a62 0x246434886d10f2))) (q (q (w 0x1412011c02313f9 0x8c44b409b87a6 0x173c50f843c825b 0x12c404e439586d2) (w 0xed607782b2813b 0x172a1fbc57b09f1 0x32c25888ef143e 0xe3423f446785ce)) (q (w 0xd2c12b83408927 0x83414744c9869e 0x83610985db0b1a 0x15ba2e9c4b1087d) (w 0x13b428b45f9926a 0x27041d246078b2e 0x19664be86e88c2b 0x10fa34fc4fd0b92)))))) (q (q (q (q (q (w 0x7ea35bc8c51206 0x110235dc2f30606 0x151c2e546bf9402 0x13c02882b48a8f) (w 0x20960ca82968e53 0xe82439c3f90ab9 0xbfc1a348839462 0x22e646b83a0916b)) (q (w 0x1bfa47bc4ed0a25 0xcac35d46ff8e2a 0x1ba2492c34f06a2 0x253c27b46e98e2a) (w 0x25de29785da9287 0x146a4bec5310b91 0x14c434f4985870a 0x1c0c375469f86d2))) (q (q (w 0x1a4e37f86928dd7 0x240437fc231069d 0x24024c7c2fd0682 0x26561a5835104ba) (w 0x95c4d8c0870485 0xbf41a0898f1202 0x1634148498f932a 0x10f424b89d18bba)) (q (w 0x16344bb84fc93bb 0x25de14b8291032a 0x27860db83850a2d 0x7ea4f2c1c70561) (w 0xa414b49e7864e 0x251e119894693d3 0x15c24f7c0470a2d 0xa3a238c5c708e2)))) (q (q (q (w 0x282e28289f18b22 0xa4a506c4110749 0x18140014a0f8b22 0x11c62d784708c0b) (w 0xac2508c1af0525 0x8dc15a4a158476 0x2792517c26f056e 0x167c15b4a358b3e)) (q (w 0x28fe52b82929473 0x15c2341c6850d05 0x28bc4c946858822 0x291602682b09327) (w 0x293618282f503f5 0x1ada2e9c0cb0ba5 0xac22646b7883a 0xaba527c5850236))) (q (q (w 0x261c4614a57865a 0x296e1b488a0930f 0x85e01682170365 0x233a471c3ff11c5) (w 0x63410b48cf805e 0x9ee0c8827a842f 0x156a296c52d0b7d 0xd741cb455b8a52)) (q (w 0x13be1b084ee872f 0xdfa219c35f0865 0xd6c1c0437f86b6 0xe0e1ad83828703) (w 0x7420e6c18f0399 0x63c0e741d1831e 0x1576294855c839f 0x15322a5c5270a95))))) (q (q (q (q (w 0x149c2a7454d8a4e 0x6ce0c681b28a9f 0x6d20d8c18d0361 0x166c15b41b5831a) (w 0x16fe1ad8a46856f 0x2ba2d1c5990b45 0x166c2d240af859a 0x182e2cc860a859b)) (q (w 0x21ca4a3c18d128d 0x147c2a048738a52 0x6e60c381b88a83 0x155a1c5c3550715) (w 0x148c27545578a42 0x67e0c2819e89d7 0x25e249ec0ff1279 0x166c1da49798fae))) (q (q (w 0x836185820c876b 0xdca185c59f1481 0x136c1f343738a4e 0x149e28e869e87cf) (w 0xa34fc18511c1 0x17ec00146038c06 0xe30080028bf7 0x7b2012c6090049)) (q (w 0x19340f646018c96 0x7b632881ec8c13 0xe9a105c6570415 0x1a741d3464b8d36) (w 0x194635083a68c9b 0xe9a32bc6a3074d 0x1a9c1f643a78d4a 0xfb635483ec8d37)))) (q (q (q (w 0x121a34ec6c3090d 0x1b1424346a18d8e 0x1a8e36f84ea890f 0x13aa352c6e309d5) (w 0x1c242bf44eb8dc2 0x1aa6385857e8d4f 0x15fa361c7110afd 0x1c342bf46c58e1e)) (q (w 0x1a6e395869a8aff 0x9234ec72b0d39 0x1c7c35340258e3e 0x82e381820a8d4f) (w 0x1aa21f6c70307d9 0x1b6c31546a98e2a 0x1a8636d86a08c57 0x1802344c7170d11))) (q (q (w 0x1c5c32546018e2e 0x17ee38c85fa8c97 0x1932304c7190c11 0x1c4c310464d8e32) (w 0x190638986408c43 0x1a32322c7130c89 0x1c4c351468d8e26 0xe37b80028d47)) (q (w 0x19420f6c6f703d9 0x1b4431946518dee 0x18ee368863a8c67 0x180a363c6d10d99) (w 0x1b4432b46038da2 0x192633e86488caf 0x18f230dc67d0c35 0xec400a463d8cfa))))))))) (q (q (q (q (q (q (q (q (w 0xd7e1af80148763 0x521adc35b0029 0x216c00a467d8f56 0xd761ae80148d9b) (w 0x521b0c3610029 0xedc00a43ab8756 0x1b463f08014876f 0x5236dc8530029)) (q (w 0x20bc00a46df908e 0x1b8e43180148dc3 0x5237bc8670029 0x205c00a47039096) (w 0x1c2e42b80148e13 0x52386c7670029 0x1ff400a470f909e 0x4e00983ba802b))) (q (q (w 0xeea388c7af0775 0x3c1dd400b8016 0xeee3e58710801f 0x2ba277c19309dd) (w 0x60c33e40af8322 0x1b363e486cc8cfb 0x1a921b0c19306c1 0x62c27546a58316)) (q (w 0x1a8e0c586a289d7 0x1b6a368c79b0da1 0x1ecc36f46db8f7e 0x1b863d386e08dbf) (w 0x1bda371c7d30dc5 0x1edc38146f78fae 0x1c263d187088e07 0x1c32385c7c30e15)))) (q (q (q (w 0x1eec387470d8eb6 0x563cf80148e1f 0x17fa185c30b055d 0x6ca134c26b04d2) (w 0x17fe1498a3f0052 0x2c007801310bd 0x3a41ad47119162 0x3a442f471381e6)) (q (w 0x167c28b40e981e6 0x19c414f47158386 0xa4a38cc7350e2f 0x1cae0d4871f84e6) (w 0x1a1612785310d09 0x11742128389144d 0xda4451476788b2 0x1ebe0d382928f57))) (q (q (w 0x239c46247b384de 0x95c12e89e68f97 0xd3a3f0c3510696 0x107c34347fd8656) (w 0x2fc22146878842 0x20be20783a4902f 0x1532423c19509f5 0x1334239484b8432)) (q (w 0x245c4b48286909f 0x84c49f48539292 0x28aa42bc5e10bba 0x9c4148465f8cbe) (w 0x97412b81fa90b7 0x219e06a8a2690c7 0xe9a470c4d112c5 0x177a206c409081a))))) (q (q (q (q (w 0x1f414a854d0b1a 0x85e0a5821700f6 0x24fe28f85210ad5 0x16e426f842d139d) (w 0x10bc07d80b292c7 0x273e090827312d3 0x1bce32b86f30a81 0x3544f3c26d053d)) (q (w 0x2906081895e9457 0x1532523c4990879 0xc41c04a7387ae 0x29f634983a494f7) (w 0x2a0627084df0e21 0x262542c52f0ad1 0x1ef2544c08500f6 0x2a360c2818b09f2))) (q (q (w 0x13da433c0d910cd 0xd6442888610a62 0x16bc4be4a9186a6 0xbae33982ea9527) (w 0xaec19281ed0cf5 0x19ce29285c6864b 0x2a5607d810110bd 0x2a5e11382290bd1)) (q (w 0x2a661ab83530879 0x89e11382290bd9 0x13e24d8c3331361 0x8ec2224a9b8a46) (w 0x19ca54ec18f0a52 0x1acc2e346738a3e 0xc0417f8794953f 0x2a8e18089449543)))) (q (q (q (w 0x12e2524c3011491 0x289c36580b9016a 0x179a05ac9ad0ca2 0x113a25cc5250a42) (w 0x147c54d4aa5884e 0x1ace35985c89537 0x1b6a553c03106b5 0x2aa60058013001e)) (q (w 0x171a553c18d154d 0x148c27b4aab89ea 0x16dc2f44aad8a3e 0x11341e884ca955f) (w 0x2ace08086da9563 0x1c4255ac41f0879 0x177a55bc4c7097e 0x196427b4ab98b76))) (q (q (w 0x2af619086529577 0x112c22683d10701 0xe02560c007157f 0x107c5234ac38016) (w 0x109c23a844a948f 0x132411f8340958b 0xa3a264c995131e 0x145a4c7c191031a)) (q (w 0x1b9a563c4730b1e 0xa5a564c4a50a62 0x236414f4acb85fe 0x8ec0e64acd8cfe) (w 0x110a567c5170a22 0x14ac2774ad19232 0x2b4e217835e89df 0x27a56ac07d0295)))))) (q (q (q (q (q (w 0xccc4f24ad7810e 0x2b66042809893cb 0x183a56dc3f30ab9 0xf4c1c04add894a) (w 0xd541a9839c95bf 0xe7402b838a95c3 0x257421e4ae3874a 0xe141ce4ae58dda)) (q (w 0x284013809e95cf 0x2bae0dd82b095d3 0x144a576c0fb0db5 0xb842e4412d825a) (w 0x2bc6056843295df 0x2bce2cc84790b4d 0x23a57ac40f09cd 0x2bde0b18161047a))) (q (q (w 0x1a1257cc6a70e59 0x27ba342c41114fa 0xac36849ef808a 0x2bee2ba845894fb) (w 0xb842988abb0b9d 0x16bc4da872c95fb 0x26d625582e71186 0x14411d850f039d)) (q (w 0x2bfe25386b6839f 0x169a580c08702bd 0x10c08d4b038bde 0x3c408b4b05822e) (w 0x2c265078506960f 0xf942aa85b7126d 0x23c422b85ed0bd6 0x23c0b34b0b91aa)))) (q (q (q (w 0x97612e8346811f 0x139a586c303068d 0x6cc14b4b0f8da6 0x144401185128367) (w 0x240e4818a1a9623 0x140a589c0670225 0x2c5e2978b1589da 0x2c6604382310131)) (q (w 0x1b4250ac23f1429 0x181a58dc0f901fe 0x291415b4b1d8396 0x205a15bc26f0b36) (w 0x218c50b481786d2 0x13b45884a4585e6 0x154c2f34b1f8b2e 0x35c06d86049643))) (q (q (w 0x2c8e4d683a70ece 0x154c1c383e70d35 0x15a21f3c8f111aa 0x23c42f3469b926a) (w 0x29165228994964b 0x262593c863068d 0x2832594c029005a 0x1a3c1d14b2b80ba)) (q (w 0x2cbe4a18440965b 0x265c2204b3186d2 0x2cce06e845a932f 0xd441a582c9128d) (w 0x251e27685948593 0x46a59ac267050d 0x129454c4b3780d6 0xa441398aa69533))))) (q (q (q (q (w 0x239a59cc44f052e 0x219459dc4d50636 0x2ccc06e85ef105a 0x219259ec35506ae) (w 0x2c7a59fc8d5137e 0x17b44288b418aa2 0x1a54399885501fa 0x252e4a582869687)) (q (w 0xa1a5a2c1a9052d 0xb2414b4b478196 0x2d2626285de8593 0xa1a38bc7170d81) (w 0x11e45834b4b8c26 0x2d3e30986ee969b 0x2d462cc847508d9 0x44a5a9c65b050d))) (q (q (w 0xf442264b5580da 0x2ac42254b578896 0x2b862078ae09563 0x2d662d4859710a9) (w 0x21525adc5990b51 0x99c3624b5d93fa 0x2d7e2d7835906ae 0x11aa5b0c6130511)) (q (w 0x16925b1c101071e 0x5ec3b24b658b32 0x21342cc85a908f2 0x2d965b285ef105a) (w 0x11044ae8b5f10c9 0x2d7e1a98357018a 0x141a5b3c10108e5 0x2a425b4c9d306fe)))) (q (q (q (w 0x23342b44b6b8a3a 0x28c454848cd89ee 0xd54428851d073a 0x13544954a9186a6) (w 0x2cfe59f868e96db 0x25025b7c06503c1 0xd1a5b8c42708ee 0x99c3534b739202)) (q (w 0x2dde076811296eb 0x153a5bcc42b0895 0x13b42834b7b843e 0x2dfe4a5844096fb) (w 0x284a5c0c07d028d 0xc6c14f42e385c6 0x2e0e06e8a1384ce 0x2e1612784110add))) (q (q (w 0x21425c3c21d0a9d 0x21542a88b1f16d6 0x272c46587330bce 0xd5c1aa84570d72) (w 0x21942d7884d09aa 0x2dae5ae85ef10c2 0x1af44e5840f1685 0xd5423d8457108a)) (q (w 0x2d645a1c4d506ae 0xc6c2f98b3d0eca 0x20b440a8b5d109a 0xb84142482d96d6) (w 0x20b64168864967b 0x13b402a89670fbd 0x1a5442a87fb073e 0x1d9454886b116be))))))) (q (q (q (q (q (q (w 0x16a442284791532 0xd4c42c83550c16 0x21242cc884d102a 0x213420785c1105a) (w 0x20545b28860902b 0x77a40ac82d1092 0x205442e482d838a 0x21160e181de902b)) (q (w 0x2174548c59b0b51 0x3bc40a4a99902a 0xc2c1898b4296b3 0x141c42688490432) (w 0x2a6442c8479162a 0x2194276881516b2 0x2b8254cc85510ba 0xd5c1aa851d167e))) (q (q (w 0x169a54cca9910a2 0x2d3442e4ae188f6 0x21264268a991092 0x1c254cc1c30569) (w 0x217440a8b3f8b36 0x2d6642287de9687 0x20541c185bf0056 0xe0e5a188551092)) (q (w 0x2054015803116b1 0x9d411f81fa8b7f 0x70c0d282b5055e 0x1f7c40a88590f5a) (w 0x1c4c1bf83d30a0a 0xe0c58f84ed0b7e 0x1eb42cd884d10aa 0x21745a18849102a)))) (q (q (q (w 0x16fe09582d08707 0xa823d6c1a91379 0xe4c569484991d2 0x11ae2ce846b08da) (w 0x11b61c980851259 0xa3a42cc2350ab9 0x24c2496c1a904e2 0x167c158493184a6)) (q (w 0x14542ce8a0295a7 0xc8449b4b438a26 0xc40d84b59863e 0x2d7e186878496bb) (w 0x2ae25b2c4ed0e29 0x181255cc1fb13b6 0x1c1a5b5c0bb019a 0x4c3864707894a))) (q (q (w 0x1dd63ba800b001e 0x236406e88e9053d 0xafc0fd4b8991aa 0x2e3633886b49717) (w 0x2602134c269050d 0x45a4c0c5af05ce 0x96c0ee4b8f88fa 0x173a5c8c0690346)) (q (w 0x25241728285040a 0x13544b74b9391b6 0x1f025cbc31b172b 0x62459e4b998b2e) (w 0x24145874b3d830a 0x103c20e84d5094a 0x11e423d87b50f62 0x2c3e2d7818b0312))))) (q (q (q (q (w 0x39c33e806b0f31 0x2c3c08b811b0086 0x17bc3ea87b90fa2 0x1cec5aa87988cfb) (w 0x1ee433e87a502fa 0x236433f833e9737 0x6240c3898d0636 0x1e945cb87d4973b)) (q (w 0x1cd433789cb0cfa 0x6240c382a10ce2 0x3c43d087b50f72 0x2e6e5cd80d301de) (w 0x26ca5cfc7ad0f31 0x1f1c0c182b10376 0x26ca5d0c59b04de 0x9bc0c187c70666))) (q (q (w 0x60c5d087988307 0x25f432c8a8c8307 0x2e7c3de851d0a62 0x60c3e887d50b5e) (w 0x60e137829105a6 0x11323e3c32b15d5 0x19642e349b388f6 0x19663de8531151a)) (q (w 0x27925cfc36909f5 0x60c3e649e58b3e 0x23de0e388f68307 0x1692491c92308b1) (w 0x3741504ba19732 0x27ae4f584589747 0x11b25d2cba10f99 0x5ec3ac446d80c6)))) (q (q (q (w 0x16a45d4c479174f 0x1cd42f684d50f6a 0x6240c3898d0ce2 0x1e9418d85970f72) (w 0x60c3d08ba50bde 0x195c33b82ee9757 0x19c439a88e102ea 0x6240c3898d173a)) (q (w 0x1f143d481eb03ca 0xc6c3dc85c104fa 0x158429981830f42 0x154c2f787a5151a) (w 0x154458f87bd174a 0x26320f2c7b91756 0x1e940f286ef0ce2 0x1e840c481870bde))) (q (q (w 0x1f043e68ba50306 0x13b40a441e58faa 0x1f045d2851d0f7a 0x17a20f2c79903ca) (w 0xdfa177c31b0cd6 0x2386015867787a6 0x7942cc85f30b4d 0x169e3dc83371752)) (q (w 0x171c169852f1415 0xbfc5a24a0b8b96 0x1ef43cc816f0efa 0x1d643d884a50c1e) (w 0x1e940c2847908ea 0x169e0f287d10b4e 0x16a2307c4971589 0x169e3dc85990b4e)))))) (q (q (q (q (q (w 0x1d625cec5af0fa9 0x10743534ba39746 0x2e8a5d2c18b0312 0x165c56e87b100e2) (w 0x1e840c481870f82 0x1ee42d387b50306 0x14c427c86ef0ce2 0x7943e881850316)) (q (w 0x10f41b18b089747 0x1aac5ce89049613 0x624252841d1612 0x1f442d387b50316) (w 0x1ef40d487b903ca 0x161c1494b099746 0x1f025d5c0711753 0x1cd45d6c5e71682))) (q (q (w 0xa845d7c4d50ce2 0x6240c387d50b5e 0x3743dc81e50fa2 0x60c3d085a70f6a) (w 0x2c243d88bab0eb2 0x2c265d187bd0352 0x2e8e2d784d50bcd 0x1df2584cb090f31)) (q (w 0x1cec255825f116a 0x1e640d481791416 0x19c446d82a50626 0x1ef45d687350e5a) (w 0x2c3c3ac80dd0a3a 0x1e840c481870b52 0x1f442d78b090306 0x169c3da84d503ca)))) (q (q (q (w 0x27dc3d2473b8f72 0x1e840c481870e76 0x7943e885af0306 0x1ee42d387b509aa) (w 0x23ba0c1c7d51732 0xf4c1b941e5894a 0x1f322d3c5050a0e 0xfe450141838306)) (q (w 0x44a3bec5130e77 0x23be07988b580ca 0xa843dc8baf0701 0x2d5c3ea80d30056) (w 0x11ec22681170236 0x27de3e68189030e 0x1f3423d867d1271 0x2cf43d289f70f42))) (q (q (w 0x1a9c20d89490f62 0x6240c581830f3a 0x139c4868bac8317 0x15442b4467d8cb2) (w 0x1f043988b1f0e02 0x19f42e28a8d175a 0x2684084845c921b 0x2eb45b2872f070a)) (q (w 0x14743de87990f82 0x1f5420784d5121a 0x1f5426a890c8f33 0x1e643dc490d881e) (w 0x25240c28289050a 0x6240c1879d1196 0x1e660c587590f9a 0x24363e6890d0f71))))) (q (q (q (q (w 0x1ef43ea84d51759 0x24343e687b90a3a 0xa1415086710e6a 0x1d643cc87a101ba) (w 0x6140c481870316 0x232c4a481830f3a 0x7145014185973a 0x1f345cc80708313)) (q (w 0x374424418b8f62 0xcdc328867b0646 0x230c2a9849b0952 0x13545d1867d0be6) (w 0x7ac0f381870b5e 0x19a42e087c50f52 0x62c3ac872d0d72 0x2e643dc840f0b4a))) (q (q (w 0x61e3ea87cd030a 0x2c7c2a88ba30fa9 0x1cb43dc851d0f7a 0x1f040c387cd030a) (w 0x139c2b18658830b 0x16bc26a8ba3175a 0x614252872d0daa 0x2e920c3c7b90faa)) (q (w 0x1f340c28187173a 0x61e13a82b0830b 0x15320c5c6130509 0x1d620f3c3db043e) (w 0x1e7453b81eb9736 0x11fc54845638306 0x1f442f78ba08cb3 0x162c2274185830a)))) (q (q (q (w 0x6140bd87a48cf7 0x6165d081eb0f72 0x23da0f5c5b50d4d 0x9d4532467d8b3e) (w 0x6160c287cc8f33 0x1ed23d0c3631629 0x197a3d4c1850c16 0x2d6c3da47c5894a)) (q (w 0x2e9c3dc48f7830a 0x6143da88f708f2 0xd8c58a87c091ef 0x11e43ac80c50886) (w 0x14bc29887bd0b52 0x1ee42d784a50b8e 0x2e842f787d50fa2 0x1ec40c287b50b32))) (q (q (w 0x25740c1879d0f52 0x1e9430987270cc6 0x158c3d847a591ee 0x1e722b1c7a50f52) (w 0x1ea43d8818314ee 0x2bcc3da41838f4a 0x60c3ac8563030a 0xc41bf41838f9a)) (q (w 0x158e02a83a4830b 0x2bc092852d0b29 0xe0c3b24759859e 0x13ae1ac84ea8707) (w 0x1a92351c3590d45 0xf6c5bd435986b2 0x1d962138b508d4b 0x251a3cec5971621)))))))) (q (q (q (q (q (q (q (w 0x40423647a58b2e 0x1ea617f814488db 0x1a12379c51f0de5 0x136c1f346858a3a) (w 0x10641d4841687cf 0x14542c18518882f 0x14562158ac08833 0x29221f3c40707cd)) (q (w 0x128c1d345198342 0x79c0a545838932 0xeba3dac5e10f63 0x81c11782bb0d46) (w 0x19cc2e388c30bce 0x272c46d86a70e66 0x9b406f88c50d72 0xeba3dcc183083a))) (q (q (w 0x179c103822f0576 0x1ccc33985c71186 0x116c35c89cb11b6 0x18842fb838901c2) (w 0x60c14c88150c3e 0x81c15d8abc8c43 0x1ccc33985c71186 0x60c35c89cb11b6)) (q (w 0x171c10383ae8f7b 0x2414396871b0972 0xa6c15d83210d4e 0x4c435047c18306) (w 0x19cc14083a7019e 0x1cb439988db0d4e 0xe1c1ac87c10bd6 0x180c30287bd08ae)))) (q (q (q (w 0x205407080dd144e 0xa060c186210532 0x195c24381310239 0x230c2f382bb0aa6) (w 0x236c39986330ce6 0x1ae44e589a10f7a 0x20543dc8281118a 0xdac1b4841d0532)) (q (w 0xd64482413186ca 0xe2406f829b0c0a 0x23c422b84591186 0x60c14c881511aa) (w 0x172c098843e8503 0xdac140871b0d56 0xd62098c41d06d2 0x81c36286550a62))) (q (q (w 0x172c14d82bb0642 0x116446184b90b8e 0x257446a88f10e4a 0x1074098843d0d56) (w 0x67414441318306 0xa6e30a843c8503 0x121e46c88d51091 0x286c2208b6b0b05)) (q (w 0x2d3c27d46158306 0x1941af46218512 0x6342c980290bfe 0x18ce44e8aa88bff) (w 0x77a06bc0d708b1 0x1372350c0650382 0x13da26ec64d0d9e 0x1b162bc83670a66))))) (q (q (q (q (w 0x9b606f826d0541 0x245c2568a3d0879 0x8b42ab46cf91b6 0x17dc30f80ce8f73) (w 0x3ac08b40cf8306 0xd3c45889308f7b 0x1f360b987508f83 0xc0400485f10f81)) (q (w 0x1f4645889008f83 0x1ebc3e882710f81 0x240d3829705fa 0x113a3d7cb3708f6) (w 0xeac1db835b0996 0x132c02681de8997 0xa4c0c8859304e6 0x113a3e0c2ff0602))) (q (q (w 0x39c26547d18702 0x63417f830101da 0x1f563d781110f82 0x1f5421580ed06bd) (w 0x4443d787c1031a 0x17fc26547c18226 0x1f343c945ff831a 0x11ec3e0806d05fe)) (q (w 0x7dc1298b728f83 0x1f0414b81a1131e 0x7dc45881fa83ef 0x6841488271131e) (w 0x7de23d87c1052e 0x224a3e0c1bd03b1 0x17fa0fbc1f708f6 0xc043d781e116de)))) (q (q (q (w 0x46a2ffc1a905fe 0x14542ff41d783ae 0x75e0fb81d70352 0x19449887c103f5) (w 0x9cc55884cb0772 0xbc417f81910b26 0xa5c14982fd0602 0x46a1dcc1f70f5e)) (q (w 0x132e1dc81f703aa 0x9cc2268b0506b5 0x7dc3d782910b26 0x132c0eb83b9031a) (w 0x242c46241d78772 0x33a0fbc4a509ce 0x33e06e80df01c2 0x896112822d0add))) (q (q (w 0x1bca1dcc5751641 0x132e2b4856f0402 0xc6c1338acd067d 0x1bce2f98ae08bff) (w 0x51411e821b1715 0x86e0b181610286 0xa7c14e803d01c9 0x1456395851481cb)) (q (w 0x24da2fcc5f90bd9 0x13ec27c83c30a6a 0x13642f343c38306 0x136c49b47af8b6a) (w 0x113a3e0c18309b2 0x60c2fb47d58b1e 0xe0c180028bef 0x1a1a2fdc1830bf5)))))) (q (q (q (q (q (w 0x60c30246878306 0x21260c18a268c0b 0x194a301c1830c05 0x60c32a46538306) (w 0xebe0c183ae8cab 0x1822300c1830c01 0x60c0f646098306 0x1d9e0c1876683db)) (q (w 0x2d244ec183126d 0x60c19240b58306 0x219e0c18866864b 0x2c8a47bc1831615) (w 0x60c5ac490d8306 0x9a60c18268926f 0x22120c1c18316d5 0x1daa4a3c77708ee))) (q (q (w 0x251e4a3847508f6 0x16a44fbc5971041 0x1b43a64a0b9522 0x11e43b44a278ee2) (w 0x3a415a4a3d90d2 0x180c32381b881d3 0x28f64a38a3c8c8f 0x144a524c8e50569)) (q (w 0x7ea53bc4ed0386 0x16342dd82b50376 0x6c34f4a8d8b02 0x46603681189553) (w 0x17e2558c4db0bd9 0x103c2b74abd881e 0x2b362cb88ac9583 0x4c005800f0e1d)))) (q (q (q (w 0x18141d34ae19122 0x10141c3839c9613 0x2c3e29e889c9617 0x2c460f0802903b5) (w 0x52a590c0bd0f0d 0x2942591c21f043a 0x2cf620c8a51831e 0x12d2441c88309ed)) (q (w 0x1a7a5a8c64b0d92 0x2d661428287003e 0x2dae1c4818306b1 0x145a071c5fb01c5) (w 0x2dee2ce81c50726 0x2e2e26984cf1359 0xabc15981bb13e5 0xb7c5a349f38b36))) (q (q (w 0x2e661b28b08968f 0xb4254cc59f1531 0xa7a168c5890b22 0x14125cdc26701ba) (w 0x167c53b4185830a 0x2e8626a88c2973b 0x2d9a5d2c0471405 0x8b40dc4b678726)) (q (w 0x2eb6501851a974f 0x4c62d784d50261 0x2272316c62d021d 0x37424345398a72) (w 0x2ec606e845c975f 0x29d615c838514e9 0x2d762828b5d0a05 0x1162351c6a30d4d))))) (q (q (q (q (w 0x840674bb381be 0x1e744584bb5887a 0x14a6448852b0a52 0xaba295c0f10225) (w 0xb7432a489181ee 0x241c19f48b185aa 0x14a629488a6920f 0x2d52332c4a50cc9)) (q (w 0x259423948a781ce 0x1441cb49658206 0x2ede23c8a90872f 0x13da5dcc1b713e9) (w 0x13542734bbb8dd6 0xe725dfc40f177b 0x22725e0c4f71462 0x1c625e1c5350a66))) (q (q (w 0x24ac38cc8e711d2 0x286a474c31b01ba 0x2f1e2e38bc5943e 0x2ec25e4c3690881) (w 0xda44294bb189aa 0x127455a4bcb818a 0x18043784ab586d2 0x9dc07c89528de3)) (q (w 0xb642e44bcd8856 0x15541d74bcf8b66 0x24dc433829e97a3 0x2f56304864297a7) (w 0xe725ebc3bd0ae1 0x6e21f1c3e107c6 0xc5c3294bd997aa 0x10743674317863a)))) (q (q (q (w 0x2f6e017814a8d9f 0x21225eec06b0225 0xc3124bdf81c2 0xac1bf400381ca) (w 0x1896103857081cb 0x15ba48ac3691229 0x12da1f0c3e907c2 0xe9a1f4c6510d96)) (q (w 0xe24328c605156a 0x2ad61808b5e8d97 0x43a5afc31b0bd1 0x57a1cdc45b0736) (w 0xe6c2204be18246 0xe24302439b883a 0x7b433a4be3874e 0xe9a33ac2ed03db))) (q (q (w 0x136426d85af0d9e 0xb740cc828c8d9f 0xdac1c38b0897cb 0x2fa60e5851697cf) (w 0xc9c195818f03f5 0x2fae29482b3056a 0x32424f84af1611 0x149429189048193)) (q (w 0xf7c1f28568893f 0xf942da83a687bf 0x24121f2c5ed0bd6 0xd945f38b6b0b6a) (w 0x12be05d841d06d2 0x1946302865106b1 0x1d825f6c08500a5 0x17aa5f7c75f1546))))))) (q (q (q (q (q (q (w 0x192a5f8c5b70576 0xf0425b86c9070e 0xe1c32b84ea896f 0x192e1e2854089d7) (w 0x1b26256849d1359 0x2fce1b2838917cd 0x12141f483c517ad 0x9fc482448587c2)) (q (w 0x6440c782b084ff 0x279e06f89e697af 0x7ea5fac5450361 0x14a448041fb8a52) (w 0x26e629489b89203 0x264a185c5290615 0x14a450b49938a52 0x259e2948966942f))) (q (q (w 0xc224edc52913b5 0x14a412843098a52 0xd06294834084a3 0x249235dc5290d75) (w 0x14a44ca49258a52 0x29362948a4c932b 0x2a222c5290889 0x14a43f0400b8a52)) (q (w 0x215e29488568fc3 0x3a431c52910c5 0x14a4009400f8a52 0x2b0e2948ac28027) (w 0x1322356c5290d59 0x14a459344c98a52 0xb2629482c8964f 0x24c2522c5291489)))) (q (q (q (w 0x14a455c49318a52 0x86e294821a9573 0x27ca5b9c52916e5 0x14a459e49f38a52) (w 0x29462948a50967b 0x1b8a294c5291519 0x3fc1574a8d81ce 0xbae30082ea97ef)) (q (w 0x116a26ec93709b9 0x6ec1a04601870a 0x926124817e97f3 0x24045fdc931068d) (w 0x2ffe498834e97fb 0xd441a583271261 0x293449887fc9803 0x1d823fecc0105ea))) (q (q (w 0xa12601c7f7018a 0x14d42b84c058aee 0x7f419f4c078496 0x194a604c28516b2) (w 0x200a605c2d505ba 0x116a606c76d018a 0xa4a607c0e10712 0x1d7a608c191031a)) (q (w 0x304e50e87570196 0x305640280c50edd 0x177c03d807d0a99 0x243844c178296) (w 0x1fc3844c198022 0x514091812103f6 0x17a384cc190296 0x14c427e4c19849e))))) (q (q (q (q (w 0x30760d48b7c9837 0x1c2260fc0870131 0x7ea384c7a313b6 0x51403d8c218246) (w 0x2e3a611c9db0296 0x2d9441c4c2581de 0xccc19881fa984f 0x2fee0918bfa8663)) (q (w 0x20a614c9c30881 0x68460b85df07b6 0x2d140a582970b1a 0x305e18688c10522) (w 0x1f62586c2591619 0x30ae3ed877f12b2 0x86a616c1b913ad 0xc644eb421b8242))) (q (q (w 0x6022abc5570f72 0xc9c0fd4181970a 0xdc61b88b08864f 0x6e23dcc26f1531) (w 0x9b44f38b098456 0x1d8c5f7877884db 0x30be5fd814497df 0x2e40618c0f0c09)) (q (w 0x2ff60918bfc9863 0x70c38a85910561 0x512619c32d0b3e 0x97c0414c3597fa) (w 0x30d40a0834707b2 0x2f22041cbfd1202 0x1945bb43d9922e 0x86e073821a96ef)))) (q (q (q (w 0xd2c1a882591201 0xc9e195832697fb 0x6e25ccc36b1731 0x3fc3874c358c92) (w 0xd4c5cc4c3781f2 0x30e61de839c86a7 0x86a61dc5550bd1 0xd640f54c3d8022)) (q (w 0x2d944398a7683d7 0x7143844a778b3e 0x63c52b4709837e 0xcc451981fa987f) (w 0x2fee35d8bfa9467 0x15aa620ca97067d 0x29341a5456b8aaa 0x33442486c89887))) (q (q (w 0x3116220843d0176 0xc8a613cc270d7d 0x76a304c6090cf2 0x31265888c47836a) (w 0x67a625c49917e5 0x2e9c2f64c4d8406 0x18140f54ba793ae 0x7ae1b583691732)) (q (w 0x1aea627c1c31149 0x30044928c5184a6 0x6344de879e9803 0x166c077899298a7) (w 0x315662988931006 0x28fc184833115d5 0x2bae137859b0522 0x315e07f80f910bd)))))) (q (q (q (q (q (w 0x50462cc20f03b5 0xcc40a788c700fe 0x3e400a859b0562 0x70c4034c5b81fe) (w 0x317e54c880698bb 0x201c3bec77d0a2d 0x318e439851298c3 0x2fc3bb4c658a2e)) (q (w 0x2fc3c54c678f26 0x224c401876d15d6 0x315626a8c5318aa 0xe1402a85311105) (w 0x144c59e81e109d2 0x8cc3d588a3115a 0xbdc0dd8a150562 0x166c1488a3f0612))) (q (q (w 0xbde13787ad117a 0x22f2441c7290a2d 0x2cf6629881115d6 0x25e43cb80bf0ef5) (w 0x26f40d382991326 0x20444bcc8bd0b36 0x2cf66298c55167a 0x1ecc62b87b91151)) (q (w 0x1ee66298aea8f67 0x27fc25884a50f15 0x1e540ba889495d7 0x1e2c05f876c98ab) (w 0x6ec19982b098d3 0x1ee45758c55088a 0x34c46286b911b6 0x166c148899305a6)))) (q (q (q (w 0x2cf4629826f0f66 0x3bc0bd875e8f73 0x2d540be873e95d7 0x315611f8872967b) (w 0x4244624c6b855e 0x2cf44e341099396 0x166c21a880315d6 0x200a3dcc7b9101a)) (q (w 0x22fa4e3c78102ea 0xd7a17bc95905ee 0x13be2778595015a 0x1ee440882f712f1) (w 0x2fe437042f798a6 0x3fc19880f90562 0x28fc0d3899304de 0x224c2cd89bd0522))) (q (q (w 0x2faa3dcc26f09aa 0x24bc46081a118ae 0x25e613782ff052e 0x2bae50d8a1f03a5) (w 0x2a8c45d87ad113e 0x16bc4bc87930962 0x107441f8aa31176 0x272c39985ea92f3)) (q (w 0x34c15888c50626 0x21044c981bb0b5e 0xa444ac82ff0612 0x2fe41584aa384de) (w 0x230c25883130f0a 0xb4c13785af0b96 0x2fc550878497f3 0x1ccc0778bf917de))))) (q (q (q (q (w 0x231435c89cb11b6 0xa44551899301a6 0x9bc3dc89790b36 0x200a3dccc530532) (w 0x9dc62f497989aa 0x3bc089806b002a 0x81c1754aa191de 0x172c2e382bb045e)) (q (w 0x16bc25288c3123a 0x203c23f8b02840f 0x4243928733040e 0x25e4550875f1006) (w 0x1fe42298435025e 0x5cc39f41098b36 0xb32175c0ef16aa 0xbac4014aa18bde))) (q (q (w 0x203408487811826 0x1f1c1a041098f72 0x166c148884305d7 0x424408826f117a) (w 0x1a12084cc5305ee 0x1bda17bc36900ba 0x28fc198468581fe 0x188c27747b984de)) (q (w 0xadc15881bb0386 0x26f414881a70f72 0x1ecc2cd826f0f5a 0x63c4c942b79822) (w 0x166c13782b7056a 0x9bc17542b78f66 0x135425286b685d7 0x1e7c62d44ef9006)))) (q (q (w 0xadc40682a9055a 0x239411a8b108553 0x7ec07f8015100e 0x9d413b82b70f3e) (w 0xab410a8c58855b 0xadc406859b0562 0x13bc40742a98552 0x42415481bb13b6)) (q (w 0x204406982b70f3e 0x1fc0a042a9856e 0x3e4198814f002a 0xaa415b879f01fe) (w 0x164407f8c60802b 0x166c22980150562 0xadc62e82b7101a 0x2b)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51509329287318229683920247373133037572),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,3712099428657443960138459226218548),(17,1121523314164293729),(18,126033025614159698469126149),(56,136905708183705),(65,58337607546889627984175236),(71,67102983902949884310978694),(72,68916667879346301945258068),(77,1031448573240713380),(78,562996686222671901),(87,100067639189659),(90,168797668150216573936684183442075429158916),(100,2150165700526935801809428260470790),(103,215421516141055859897210675204),(107,12617996332616565071891),(113,19949268380100378662846468),(114,116561924366473),(116,74962477438447873416175748),(126,1477236208819634246),(130,1031448573777313925),(132,453137135405506064517842763797),(140,972870438513459345),(147,120960977436829),(148,9224371956933029240979),(150,75264709141078651300274302),(152,38388006895682650913808439),(164,9482765990501683732649),(192,911210915631804258984602599448),(193,15089819494550180372486),(194,8707894651364618895557),(195,1107989974488637606),(196,8523359645637123842215),(197,1950091627557437476),(207,1315106069726666756),(216,810742502202318980),(217,8412562073858847604868),(218,1026919682631049348),(220,161631296610310),(230,819750800968704134),(231,131404995559591),(232,1035927981531652230),(233,1711436586065633372),(235,959372835650085017),(242,12544348973408069525524),(243,15906668685),(245,567612091668704335176004077678471114014726),(246,1427699359885410348),(251,37782510954693660796125206),(252,7674552683927042113669),(253,102266259734690),(259,520014597561169292389696131424202132979740),(261,128452353101016640017170444),(262,1153060604975915181),(267,626466576767534621641141362833),(269,8191345249716041621651),(274,1657381842846081063),(275,1720444882952527919),(292,10625612843774042669080),(296,1135033015347019972),(302,869299194305028241),(308,51177427936563469212387987540404125700),(310,11438305431822815879174),(317,837769598330101906),(319,124826092322162294972129317),(320,11363649242107861958661),(333,31435465893740974772355080),(343,104465886920854),(347,12282405033),(356,1153027620096876699),(357,9482747919471479627801),(358,17181909175),(359,1108009767241474203),(360,1022421581635739802),(369,1711436586065338413),(373,74356059200793093166407842),(375,11474446838077608960055),(379,4612140928723358785553),(388,851279847053607069),(389,1040435979809554582),(392,9298023808193998979227),(395,14905541226988472623148),(402,38085074315869460290191404),(403,869299743725289634),(408,105015642783906),(416,869298644079460514),(425,32039855016569794759639046),(428,27381235811),(429,887298196832829572),(430,896305396087570564),(431,950348591616016516),(432,124804368744580),(440,17614319690375003757757909580850020358),(441,1135037411916849288),(446,1711436586065240109),(447,116561924366468),(448,125358017388676),(449,548888),(453,1468220762757849094),(458,37782916814591228576940092),(459,126457663250599),(461,846853755896435892686703214612),(467,15053020595190753755202),(469,923326993851793540),(471,1783483730447679532),(472,932334193106534532),(474,1121500773102272665),(475,986377388634980484),(476,1720444882952806479),(477,119860593524899),(481,484579704875981214396874133141171615416356),(487,927838289993515144),(492,1878056575655624724),(495,1657384043480211527),(496,1657381843852976176),(497,1477237858758156356),(498,8276168942867201469388755357417534),(499,227057674674255),(500,2515281263158786803703400460992540),(501,103366241132713),(502,128452427041132916653998094),(507,13134568226422339821604),(518,15053020599039849799746),(523,1712272),(524,130857387475110),(537,981902380739747986),(546,1139514621721690274),(563,4612235505416387600413),(565,69823657410009289765077124),(566,1040449722765156487),(568,38388006945228844220153904),(578,61147003087371706902721048117766389788),(579,15237433991081509568534),(582,138555311251631),(585,8523373159735077953688),(591,227056332455986),(599,4605276764553005239723485886665544237253304326),(603,20605184107796781495978786224519790620),(604,210015244607582),(605,4686035998007800537158),(612,1153027619626958993),(613,61147003097275227364555517762478899266),(622,17614218290707897049534109230584750124),(629,262473515126851682402793218114),(650,972894629648474259),(652,9334921796642577686697),(659,4612235513112969052196),(660,76473819180403598646591638),(661,14429659272),(662,138555311210682),(668,2535571103424878000936832075251758),(672,13429788191944442740780),(675,37783433282889047305846804),(677,138554371768524),(678,130307430383788),(679,138554371571884),(683,906265805156997944005959802933),(685,16040902862),(686,16040706222),(689,1477256001304002628),(693,13577375654783513657391),(703,1909593318791725106),(705,123314344747336099095494722),(721,140754200223957),(723,9298190461720438538376),(735,9224227824150620029075),(745,12544348966810663952413),(748,9482765981703577444516),(763,1751936540138848260),(764,38387453524886736060530736),(765,1769950938648330244),(766,869299194304995473),(767,38385793119740276307787798),(768,1540340479806816278),(769,1823994134176776196),(770,1842008532686258180),(771,1121523316177813670),(772,32038895686787773938122796),(773,16711868629),(774,136904701567189),(775,136903627808861),(776,999885439006564494),(777,3547445),(778,462801633332184016474644802299873380966406),(781,3350793),(784,257522057164172478927826354196),(786,13577272056596035665965),(789,3514649),(790,1950072384023330824),(791,3219739),(793,1026940575633997924),(794,3514653),(797,3318049),(798,3350817),(800,3252517),(802,3252519),(803,2435177404754204606468),(804,3350823),(805,13429788191944442880044),(806,14499618272979467206722),(807,37783433354950489835978772),(808,462804790350091005428110859521585735319556),(809,1819512527466643500),(810,1842030525603495980),(811,14942340130748496445506),(812,1121513969188003992),(814,1878051627853299732),(815,4612100396326377136148),(818,4612122914324849532953),(819,1031445275444158597),(821,3137847),(824,3547447),(825,208915598762076),(826,307041168638452088749129302044),(827,130306356584580),(829,138003474981060),(830,1071983720276615343),(833,3547457),(834,824241754735673470),(835,262468981064678267941168398340),(836,3187015),(838,3252551),(841,3023177),(842,3481929),(843,3514697),(845,1724939137671037008),(846,124826092304153396034289690),(847,30225580658762184805892100),(848,824251651548455047),(849,15386372553602752987186),(850,16913375373),(851,1878068121400131634),(852,1896082519909613618),(854,815249400767201437),(855,138555177222336),(857,940942028867007175288410374204),(859,3468402264857574031380),(861,869298643609600157),(863,102767107247278954608328724),(865,1945622115810689074),(866,1603338648727216205),(867,3318109),(868,119688268305299409180672066),(869,3791296842547986086240167315699566371089301508),(870,80273342496875),(871,8458775002182810373307018299220034),(872,92368775725188),(876,3514721),(877,1026900988382969956),(879,954843394345042004),(880,864771401797632064),(881,1134987379439861884),(883,126034501659974905484714052),(884,3449189),(885,3481957),(888,1643872141999194156),(889,9298280544711055245465),(891,80273342496894),(895,1153027620231045287),(896,3481969),(897,963850593599782998),(899,15385147560759206117436),(900,626467483461872304418121293878),(901,126453636186244),(902,684627416702812184),(903,80273342496864),(904,136354073264332),(905,7268841412844082880644),(906,1040455772025577641),(907,1544768760739938326),(908,115759333124481663594061846),(910,7674638263315883761806),(911,12148048019),(916,1107994922022486151),(917,125906229469331),(925,131406002446470),(940,623996137076612135549507182747),(946,1121518367436087446),(947,119998505593084561080893444),(954,981897982155882520),(958,9076838540038198575238),(972,9224227824150620070045),(974,1121527164602957921),(976,129757876101189),(978,9224493560170953719986),(980,990898033041580186),(981,125352781979717),(982,125906363785385),(983,1720444884026613847),(984,1067478470777864349),(986,9445872501804106219677),(990,118761685459091),(992,2576128491667288936085707345477676),(994,4612122914324513988628),(995,9076667379610442653865),(997,38386863152510234679238678),(998,136349106315293),(1000,8412706206641659936900),(1002,124809335447748),(1008,9445602263833748193425),(1015,1855538577518755910),(1022,9445872482560169549986),(1029,117659019255903),(1034,1491011),(1035,12544240884268098887705),(1042,12617949221),(1046,1040424433662099591),(1047,1477237858892283912),(1054,106114683756605),(1058,1040432130579267720),(1059,13134824931601100324932),(1060,1787965337157812228),(1061,130307430383781),(1063,9076766473646993752159),(1065,15384967400829514850324),(1067,77380587498732848208527522),(1068,16040706225),(1069,12617998517),(1071,136349240836228),(1073,869296994543485073),(1075,14647012062339038109700),(1081,16040648878),(1089,74357461319975881103687815),(1096,968378385771577497),(1102,262470492037476332793191841836),(1107,92919001407633),(1112,15089914069593136472110),(1114,92919001432199),(1116,1544791851490902024),(1120,103366241099909),(1121,1720444885033271358),(1122,1540282755446382614),(1123,95118830051482),(1124,1720444882952806462),(1125,3416421),(1126,33249445004552116728627268),(1127,108313439240333),(1128,11363577188362450542617),(1129,106115020243101),(1130,3383639),(1131,2810185),(1132,3383607),(1133,3416445),(1134,3121505),(1135,37783433354953239219109968),(1136,130306356584585),(1137,131401304367238),(1138,130857387319462),(1139,12655038443398636167190),(1140,38388006882169101775986713),(1141,1396149973036736534),(1142,864796143829500051),(1143,100616656593031),(1144,3383679),(1145,3137917),(1146,84122774044758),(1147,562167573797991605099480959979389916266540),(1148,37783433363966486458892368),(1149,11363464594523139842073),(1150,1157564209166024768),(1151,1157562001754161216),(1152,106115691282594),(1153,1544790203699994706),(1154,1860053722890649650),(1155,1391648023146627120),(1156,1157562001888608320),(1157,2892119),(1158,56826646987983072070380302455355416580),(1159,3121461),(1160,141295700901952),(1161,106115690905654),(1162,13134550210373489418276),(1163,3416405),(1164,2892117),(1165,9224371956933029675165),(1166,1720444885033402462),(1167,3449173),(1168,25692699239112873404039188),(1169,115465033918161135642271766),(1170,9445602261084499361949),(1171,1720444885033402430),(1172,14093884496543291547703),(1173,14093884498192558989367),(1174,1031427681311695017),(1175,16577429685),(1176,869296994543542434),(1177,11363577185613537116185),(1178,3137905),(1179,2576128490155799620174094440783916),(1180,140754200232119),(1181,12617949331),(1182,106115154387079),(1183,202317321011248),(1184,1139529467276443805),(1185,12581165904211053658180),(1186,12617965749),(1187,119311306506264),(1188,3416373),(1189,1535760461839351828),(1190,25692699239113973116993556),(1191,2924885),(1192,257522057164249056065618214932),(1193,945853788819996819),(1194,945856537599066259),(1195,1071983718196240553),(1196,139100503318685),(1197,855784546259771542),(1198,3514709),(1199,1107991623487602838),(1200,11342733448),(1201,139102919516317),(1202,9076798001593164685478),(1203,9298190461721243885704),(1204,118209446625427),(1205,1040428282288341127),(1206,869294245496037512),(1207,115465033918152339079282710),(1208,15237582613719651172374),(1209,869290946692694152),(1210,118208439959606),(1211,881490688558545369535118876740),(1212,810717758291107892),(1213,9224480046622218576019),(1214,1711436586065633340),(1215,1391681012522254396),(1216,14020097521897922011165),(1217,136904701567129),(1218,9076870067985174544455),(1219,38388007008281438160666684),(1220,1715901697953677334),(1221,314474552304843223513463930918),(1222,11437553318590417354790),(1223,12617949347),(1224,106115489980583),(1225,1107986125795115158),(1226,1153027620096721041),(1227,881516070650823149021578166292),(1228,122609909481627),(1229,963879734416162958),(1230,1157564209166614592),(1231,1400688211777126460),(1232,3449175),(1233,3137879),(1234,16711999704),(1235,3449161),(1236,38387896201690914952200230),(1237,125354526973976),(1238,14610298737421724516418),(1239,106115490046128),(1240,8781474434586324025489),(1241,1121513419298078873),(1242,38388006895683748747452445),(1243,1589839396126556220),(1244,9298190461723391656069),(1245,1387141674270367780),(1246,12282405028),(1247,12618144956902162448454),(1248,2793801),(1249,1535784652907266116),(1250,1121531561508503704),(1251,98966516015156),(1252,120958896808083),(1253,3514711),(1254,792726454156796037),(1255,118209647976595),(1256,1153060607593250997),(1257,1139536614974398628),(1258,12148162621),(1259,1396149973036736550),(1260,139100368961693),(1261,1139514621251829917),(1262,841876607301413200737071677508),(1263,8191219159922732351630),(1264,1108012517093335079),(1265,2695479),(1266,127005875388591),(1267,1396163717401862163),(1268,103366240837765),(1269,28412966863738020437475350),(1270,1400671166997872710),(1271,1108012517093875847),(1272,124807187701924),(1273,75262642858011976906588310),(1274,11437553318590417379366),(1275,136905775038518),(1276,9335160511064878760114),(1277,12544222866021097578525),(1278,17181909223),(1279,1711437685778513980),(1280,1026926273861558336),(1281,117661570228358),(1282,1026920778988101686),(1283,1540282755446382662),(1284,1715905546580041766),(1285,16711876662),(1286,1477237856945709064),(1287,15235195044),(1288,125906229543045),(1289,11437553318590417379350),(1290,1108016912255041711),(1291,1153027619291414685),(1292,1531279404817883156),(1293,1531279404817883218),(1294,810733700538114069),(1295,3121493),(1296,567044848352607465658708041748),(1297,11400650838089163833364),(1298,1026906483659120665),(1299,1035920832221872144),(1300,2810165),(1301,1396149973036507155),(1302,27808430157955459302195208),(1303,1107986125795221654),(1304,2924873),(1305,67102135280663800927461526),(1306,1040435979809603759),(1307,1026919676791791668),(1308,1040435979809628310),(1309,1026920776303419446),(1310,1121515609998917656),(1311,12148162733),(1312,1108003718786638002),(1313,105564391350297),(1314,1153027618351849617),(1315,1531277205727518788),(1316,9076870067982288863382),(1317,990895284665163916),(1318,1139516821281816738),(1319,1112507869511753861),(1320,1040433780048076967),(1321,17249042497),(1322,136904700829761),(1323,106115154362518),(1324,11363577184513824161817),(1325,1135032458745126981),(1326,139104933036225),(1327,71333560125763489279221905),(1328,1481731012152557588),(1329,990895282651799685),(1330,9224227824150620029085),(1331,1139536614974136484),(1332,1531332180906229780),(1333,105563586043929),(1334,1720444882952634419),(1335,1134992876326625305),(1336,26297162157928486757777430),(1337,130307430523052),(1338,6937193211099269804917620864696407),(1339,1040457420286312617),(1340,1121523315170803797),(1341,125358017388709),(1342,887301495367737478),(1343,9224227824150620070042),(1344,136354408882380),(1345,12618144956902162473030),(1346,1657454962383061072),(1347,954868680629059609),(1348,6494033123002691944583),(1349,963875879883816985),(1350,9297848146914723266684),(1351,118761551708253),(1352,16711876791),(1353,1711437685778587708),(1354,136353871487108),(1355,1720444884831576111),(1356,1040432131183288470),(1357,1603340298196131876),(1358,1139542110049312935),(1359,940942028867007175288410570820),(1360,139104932602039),(1362,120960709206212),(1363,108312969494662),(1364,30225580658762184805916678),(1365,114852565098902885035974693),(1366,1603340298196131908),(1367,1720444884026376251),(1368,14093884489945752133694),(1369,8412683654554367066212),(1370,1139514621720789020),(1371,1139547059999326365),(1372,76473265944715673285705885),(1373,14056905430107817787460),(1374,38387453524888386267496496),(1375,1026939476592181380),(1376,1657385142991986736),(1377,1026940575633998021),(1378,136903963369685),(1379,74357461301979076122427542),(1380,126035128849273411945013316),(1381,106115020128413),(1382,16712130686),(1383,74357461319984127709347974),(1384,1589821251701473300),(1385,1040435979809603750),(1386,990904630581108881),(1387,936845491261546636),(1388,792713258406576263),(1389,16040730798),(1390,563005485268770852),(1391,130307430326404),(1392,119860593524832),(1393,812187197062818173496804802585),(1394,1607835650211070020),(1395,1477290086164463684),(1396,936845489248256133),(1397,4612235513113439019090),(1398,8412683654553561759844),(1399,14020088513050138124341),(1400,981902380739747991),(1401,140754200223897),(1402,193520556818524),(1403,8191282194922742087814),(1404,1724945734069534770),(1405,1540298698834763798),(1406,309516445619338755318233964597),(1407,29319919505400513654079508),(1408,855780146803818641),(1409,1139547611432943809),(1410,14496768135),(1411,14497276057),(1412,161632437460998),(1413,12101532540046865457220),(1414,869299193298362525),(1415,20771398479259925572409333558976823340),(1416,96768366002309),(1417,84122707042437),(1418,129757876101316),(1419,127008962543725),(1420,788221753742688392),(1421,100616589467780),(1422,9187519006128649724039),(1423,1121527164602982497),(1424,7822122094977765023765),(1425,130306893258909),(1426,1860056473280561246),(1427,7121298999747663904913),(1428,792724253858447493),(1429,1477237856945774609),(1430,1855540226450571272),(1431,267426484283635822124312592404),(1432,32644834507279763442909204),(1433,12617964804669589348377),(1434,1387141674270367764),(1435,118758598451333),(1436,8117526774614171492486),(1437,103670074941846170930438166),(1438,54407897571288439560085556),(1439,136903493345433),(1440,1121523316177100897),(1441,8781690634858308878470),(1442,125906699329705),(1443,11363577191111095369757),(1444,9335178530960543547549),(1445,1950091627557437460),(1446,16711868569),(1447,2924853),(1448,2150173130585465956269840052797468),(1449,1855516035382657044),(1450,92919001432209),(1451,118761551708365),(1452,6247229765882061438279230744051718),(1453,16711876823),(1454,8707894651362471149736),(1455,14093884496544365289527),(1456,1950087779065298964),(1457,999917878962151559),(1458,1040457421293019305),(1459,9076838537839242788999),(1460,9335083949870743322756),(1461,247617931981227830882779701269),(1462,115457101809195093984813111),(1463,792726454291079303),(1464,1139528917520195737),(1465,869298093988085922),(1466,15385134050509878386741),(1467,11342651527),(1468,120960776315027),(1469,1040455773166313607),(1470,127008962543780),(1471,25692699239116721896177684),(1472,8117490733720444027025),(1473,93696436884977388666396697),(1474,1657385142991724561),(1475,138554371571901),(1476,15237433991081979469849),(1477,119687567288493311217205314),(1478,2793783),(1479,1117010369560387734),(1480,779215655408902277),(1481,15385147558008279416877),(1482,115465033918153988346724374),(1483,945889557857517472536567668758),(1484,262470492295739758674184388614),(1485,11437373172956055117849),(1486,1071983720276615337),(1487,13134550210374361849892),(1488,14093884498192760496190),(1489,14093884498193632993367),(1490,117661570228361),(1491,7748648080280028675760707540000774),(1492,16577372324),(1493,1121513417351659673),(1494,609138438938087858917432672390),(1495,15237433991081509568537),(1496,103367843486942513972305945),(1497,12617996332616565317651),(1498,462799306899207946952516221462738133770261),(1499,136903627563161),(1500,11437733496661043765301),(1501,15680218908594258329668),(1502,12987079838376689066064),(1503,1585336894333091927),(1504,32644834507279763107266628),(1505,269902968825080357342314709038),(1506,1715926989540073554),(1507,37783433354955438108090450),(1508,1531279404348096532),(1509,15385039467769401614361),(1510,117110270566547),(1511,1711436585125765173),(1512,14610393324560650289196),(1513,36266966164659857396906763469619957039424327589892),(1514,1328620168083259436),(1515,135252682399907),(1516,3910970977696532979718),(1517,990900232534597765),(1518,92919001432197),(1519,119989097627488584571437060),(1520,855786744074911886),(1521,2150158273491163044394182490865668),(1522,11363649248705133256724),(1523,17614096576441723279861470218716069894),(1524,9076838540037124972679),(1525,9076667379610442629270),(1526,7305658333200229924999),(1528,1720444882952626235),(1529,262470492369558261266127536146),(1530,76473302878739515617616004),(1531,104465886920839),(1533,58337681342873122077122715),(1534,1153027620096778402),(1535,9445602264933461205154),(1536,9445602261084029599901),(1537,6715425574331791884309),(1538,1387176309222187044),(1539,13577272068142182965293),(1540,435612606965043340591911241923478046261254),(1541,14905446628856040955950),(1542,810731502253547541),(1543,1540278906819895303),(1544,1482915),(1546,8412526029114077519893),(1547,1139531664151879837),(1548,79791502391984684257034244),(1549,13134644787616005259300),(1550,1040457421158785193),(1551,792729751416569992),(1552,783720904035377307),(1553,9335043388883439165585),(1554,1117010369560633497),(1555,6896509547532316565719175345471508),(1556,31435207625812043773804564),(1557,1139503068325773340),(1558,93702597984902519279960070),(1559,66498041377804351131893917),(1560,8296352305177677295944628969873429),(1561,1040440378527244457),(1562,224853215207430),(1563,100615448461408),(1564,12101532537847171039300),(1565,1720444884831682607),(1566,999920074092650643),(1567,106115154337942),(1568,945882908765622169971961856047),(1569,9445872482560639352994),(1570,56494725384528362084999568864028565510),(1571,68915413338628502156787844),(1572,8412526042313049579686),(1573,2150175606465433851065698460647442),(1574,1315106070867517444),(1575,100616656707691),(1576,7121294490099581730973),(1578,16040648895),(1579,136351724003460),(1582,824257699198066740),(1585,9076838540037192007846),(1586,1108012517094178982),(1587,1116978479696093205),(1588,702645111196655637),(1589,1076469724630794390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711032,get4 s2711032 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711032 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c52154cba503c1 0x164415788e518aa 0x201c156c59b056a 0x317400a82b7101a) (w 0x5615b89c7056e 0x25744788725040d 0x13be252843f0d56 0x13bc40785ef1801)) (q (w 0x4bc40889791006 0x13be3fc879f083a 0x34c40184d515fd 0x203440381c3055a) (w 0x5427787811022 0x5608482b7101a 0x179c084cb41100d 0x13be0d28a66856f))) (q (q (w 0x1b3c4e58c310881 0x1074334866f122e 0x39c076885e8c47 0x24ac09982068d9f) (w 0x272c46d87330b96 0x129435b88c50d72 0x20a099c5af09aa 0x81e17f88c107d6)) (q (w 0x209c06981331125 0x2e3c3bb43eb802a 0x10d4449813301ba 0xfac00a882708a6) (w 0xfae3e782068267 0x22f23d9c25f0ea1 0x15540dc41338266 0xfa23dcc2a50bd2)))) (q (q (q (w 0x69c367497986de 0xc344e3cb8f052e 0x2bfe032885e9547 0x2a8c5a0c1750f25) (w 0x2312551c453086a 0x22f45f7c4d51676 0x224c551877701ba 0x160a551c8bb104e)) (q (w 0x154c2aa82a5186a 0x1d42152c5ed14da 0xfac3c94bf982f2 0x10d44e343eb894e) (w 0x135445e4c1388a6 0x304e1808c129863 0x1f3c35b820718cd 0x20fc1f58c131862))) (q (q (w 0x1dda1f5c8bb1126 0xc041f580dd138e 0x4cc45d8aa3107e 0x542298827086a) (w 0x18ac4e5839a8267 0x271e334866f122e 0x2cb2544c0631511 0x7ea551c3e7070e)) (q (w 0x299c0fd4b2d8a8a 0x8c4222892d13e2 0x172a496c1df03c6 0x15cc5dd4bc5978a) (w 0x14c450d8aeb0d62 0x2c3a5ddc4b115d7 0x88c2d885b30a7e 0xb4c1848bc5072a))))) (q (q (q (q (w 0x281454f45b3852e 0x2574375872509e2 0x20742528a1b0d62 0x5420e88291476) (w 0xbfc3574a0589e2 0x1abe1498587052e 0x149a098c4a50261 0x2ddc387893b05a6)) (q (w 0x69c0ca85af0262 0x28160998a050d5e 0x1c1c2d986911615 0x10741b48897094a) (w 0x2054608829705a6 0x2b7444b45b3802a 0x16ce50285b3032a 0x28161b48bbb0f15))) (q (q (w 0xda4252841d15d5 0x16ce2d9841d140a 0x281603580650dc5 0x9cc528893103c2) (w 0x27f42f988d304e2 0x1f4c35781a11156 0xc2442d81fa8d5f 0x234e2538bbe90b7)) (q (w 0x242442084c90ea5 0x1b54469817502e6 0x1e542538a1b122e 0x16cc3e988950d5e) (w 0x1b6a2d9c133083a 0xf4c2a746af81ce 0x283c2838505043a 0x207c469c1a9168a)))) (q (q (q (w 0x222c09888a2961f 0x14125e2c8d31777 0x2f1458746778cee 0xa5a587c0150b66) (w 0x234c4504bc58612 0x20e22d9c5b3161e 0x234e446878f02ea 0x1e0c40e81751025)) (q (w 0x77c032877c961f 0x161c4698c13837e 0x283c14984450602 0x27642298c11052e) (w 0x20b64168898986b 0x1df4629c23516dd 0xa440df85910a26 0x2c3c62ac30d10b6))) (q (q (w 0x114c41085a50bde 0x25dc4a789dc961f 0x25de0be874c929f 0x6f403281e104aa) (w 0x216c14882730e16 0x223441c88d3061a 0x216e0d381a1031a 0x216c18085ef129d)) (q (w 0x16cc099841d06d2 0x253e57284fa90b7 0x216e2d9885b1869 0x27760d0818d18a9) (w 0x23541f38c0f0191 0x2944a884fb0dca 0x114c3be870f09d2 0x1d22064c369083a)))))) (q (q (q (q (q (w 0x1940f0825502e2 0x154428940c98192 0x13a44788ae58bd2 0x286c4a786ab0ae6) (w 0xbe42228a510192 0x6840ca818d083a 0x27743c58369034e 0x20d444b831b08a6)) (q (w 0x2392064c5a50bde 0x7ec528870f18a6 0x324148827104e6 0x3260d381a1031a) (w 0x232c47b86fd180d 0x1a3c573494f8dca 0x14d427488f70a2e 0xc6c4a784fd09f6))) (q (q (w 0x129c2518499156a 0x103c26a8369083a 0x253e48c8bbe91ef 0x107447b8ab59436) (w 0x24440ba879691ef 0xbe452888f695cf 0x145a17cc1a1032a 0x294411a85590552)) (q (w 0x1644138879d03f6 0x32457382f90522 0x16940d0818d0b82 0x2c3c42d845313ba) (w 0x30d40d0818d102a 0x32600a81330b66 0xc04099859711a5 0x3242d9892f061a)))) (q (q (q (w 0x114c4ee88988193 0x2efc48589be85f3 0x17bc0ba883690b7 0xbe43c648f78b4a) (w 0x226217cc88b11ee 0x30d406482f90b2e 0x1412064c5b30266 0x23de14b8a0f0bae)) (q (w 0x242e0d489611259 0x2da2496c9d306fd 0x242c035806506c2 0x10d406481a90e56) (w 0x9540ed40c98b66 0x2b9e5e285b3837e 0x2712587c1b703bd 0x4cc5b4c453086a))) (q (q (w 0x15aa603cba90192 0x15c45c4c35952e 0x88c3238c0f0712 0xa7c13282910612) (w 0x37420e86230546 0xa8e31686c084cb 0x20e418d826511d1 0x30c497878f05fe)) (q (w 0x1ee2132c0bf0172 0x14f41d389370c92 0x13f41c384d90a7e 0x1bac6078b33118a) (w 0x15ec33888d511e2 0x254435a86ab0d62 0x2b342d782650882 0x1074410877101ba))))) (q (q (q (q (w 0x165c0ca818d102a 0x16a42cb88ab06d2 0x11fc6038133002a 0x996064843508a6) (w 0x99440f8bbb1141 0x27f44104265802a 0x10d423f8a0a8a7b 0xe2405a453f88a6)) (q (w 0xe7458584a30186 0x1a5450d8a470882 0x231435c86bd122e 0x22b406e84d5081e) (w 0xda420e888d0ee2 0x10d429f847f134a 0x4cc00a881508a6 0x2d613285c10192))) (q (q (w 0x2d423f89a51131 0x3240998453086a 0x259c4708504816b 0x9960d484ed183a) (w 0x2d40d48ba91389 0x3240998453086a 0x2a7411a81da816b 0x283c14b879d088a)) (q (w 0x9c40d081fa8193 0xc24099c291052e 0x1c3c01986028c47 0x192612d8a888c5b) (w 0x14e23dcc0dd17dd 0x27bc3be45398a6e 0x27160ca8b0e91c3 0x291e40181311021)))) (q (q (q (w 0x280c0df855d0a21 0x201a544c5970efa 0x291c3fb4a9d93fa 0x291e05a880f002a) (w 0xa924a1c9430879 0x103c18d80fd0712 0x201c4fe85ef0ff2 0x245c34a87331436)) (q (w 0x1ae435e89cb0ce2 0x205420e88c50d82 0x203452380150fee 0x2d440184d5100a) (w 0xa940698b3c854b 0x2c2a152c0b51006 0x1fe2587c3e70d1e 0x201c4fe85ef054a))) (q (q (w 0x2d43af880d148e 0x132a152c0b51022 0x128c24c8b1f0aa2 0x1c043698bbf100e) (w 0x13c440686bd11aa 0x277a265cb0f081e 0x1574599c3fd07fe 0x2c7c4fe81bf0bde)) (q (w 0xe1440380d30c0e 0x13544068a83118a 0x15445424b3d9022 0x201c542cb1f162a) (w 0x1af4265870106c6 0x170440a8811167a 0x54152880d081e 0xa9605a8803148e))))))) (q (q (q (q (q (q (w 0x1fdc06e8bef0ff1 0x132c2f78a9c8997 0x291c40182a51022 0x5600a80b5101a) (w 0x191a152c22d0bd1 0xda45754a47844a 0x303c1c488b8953b 0x2cf601b86469173)) (q (w 0x16925ddc37f04a1 0x144a603c1a91752 0xda44a141898312 0x9a418e8c409287) (w 0x184c1468be5033a 0x214c340872d0d6a 0x2ec32842698882 0x110427b83df0712))) (q (q (w 0x247c374870108b6 0x1c6c390872311aa 0xda4293897d033a 0x10742988395095a) (w 0x116c1ef86ca863b 0x232c46a895d0dfa 0x2ec06686e50dda 0xc742b98b2f09ee)) (q (w 0x10741b48395095a 0x91c2b5431d8a62 0x149e02b810e872b 0x10622b5c0ed1519) (w 0x70c15646518aa2 0x254413f86aa8d97 0x1584577427f8882 0x1a0c3098c08923f)))) (q (q (q (w 0x281c12583e092a3 0x184c46a870516b2 0xe7434c868f0d2e 0x10ec1d38407070e) (w 0xf8600a82670306 0x2354315895d0735 0x23441cdc65b0cc6 0x2a360e1877c8e0b)) (q (w 0x13c577c59b09da 0x2f963658770965f 0x22b2620c33113e5 0x3743824c538d96) (w 0x1b2c4554705818a 0x316634880fc98ab 0x29c2394c72906b9 0x316e1c488b9006e))) (q (q (w 0x2e2c58588d71189 0x3340c188490b06 0xdca46bc4a30176 0x14141ad83d300d6) (w 0x1a842c882770a0e 0x317611881d08d43 0x1e2a62fc1e303be 0x9641a386bb08ce)) (q (w 0x1eec1968c4112b6 0x3bc41a88970b5e 0x512630c0151126 0x125c1698c2f029e) (w 0x10741b48aeb063a 0x169a18ec0d3002a 0x222c0d585a789da 0x119c3c5888d063a))))) (q (q (q (q (w 0x16bc3dd81070706 0x3b4073870f00d6 0x545298835112e 0x28344e08c44863b) (w 0x2a2245cc41d1172 0x222c27682510752 0x2a8c45c836306d2 0x2ddc02a87490822)) (q (w 0xe0c229811316aa 0x5444b888d020e 0x3184449831d103a 0x2714499431d94a6) (w 0x3144e3839b0542 0x2694446439b84ce 0x22e6229843508fe 0x20e218ec31d1126))) (q (q (w 0x2c3462049c18d96 0x23fc45d49c7865a 0xc9218eca53063a 0x103c0fb43258456) (w 0x6ac2d38c5e941b 0x2e644e18c448b4f 0x107426984cf08aa 0x1dec26a8a0c9387)) (q (w 0x2262586c0d301de 0x129420e8a9d0d42 0xacc12c8347042a 0xcb461f81c313e6) (w 0x193a350c59b14ae 0x10742d78ba30abe 0x1a842f949f3894a 0x2c345f2831d0be2)))) (q (q (q (w 0x2baa350c31d0be2 0x1ac2d388a30f56 0x135407680e70dee 0x34c50684a5083a) (w 0x5fc31d8652941b 0xc7c35c84131726 0x1f2c46281f70642 0x1dec13384d5013a)) (q (w 0x294c0698a0d0ec2 0x5418e86a1094a 0x238c30886f683ef 0x2d545bb879700d6) (w 0xa2a308c0cb0226 0x13ac0ca89050b86 0x15a429785370a0a 0x184c46a870108b6))) (q (q (w 0x10fc35a86ab0d62 0x2c7c27685510c22 0x103c54e88a3115a 0x13ae2528015083a) (w 0x13ac06f80e11385 0x133c4158267081e 0x13ae00a84cd09aa 0x2c7c47885511745)) (q (w 0x2efc410881f0da6 0x129420e8131153a 0x1b544f984e68b87 0x10fc355891711e2) (w 0x2c5a308c4a5083a 0x154421e856906c6 0x1b5c58f89170e02 0x139c45188ad0daa)))))) (q (q (q (q (q (w 0x13ac2e1840f153a 0xc7425285f1083a 0x1d84098877a89d7 0xc7435081f709d6) (w 0xe430a41f78706 0x2284587882f073a 0x1ae448b841d14b6 0x13ae20786bd0d2a)) (q (w 0x39c50285a70dc5 0x3bc00a84eb01da 0x1de41c180d3118a 0x294c0fb891109aa) (w 0x16dc37845a7863a 0x179c10082270a82 0x15442518ac10ad2 0x1ccc2788b1f177e))) (q (q (w 0x272c27587010da6 0x103c26a86bd11aa 0x1640bf42019156 0x11043588695105e) (w 0x2f9c31e81830c0a 0x129c25184990b06 0x89e1c38383083a 0x1b5448b81eb0879)) (q (w 0x37c1c3822709ce 0x8044628457181e 0x13541c1841d081e 0x169c62a882904ce) (w 0x294c00a81f71222 0x18420fbc5f1063a 0x20f446844eb89aa 0x97c32c882b1736)))) (q (q (q (w 0x184c27581790eaa 0x129421f86b50ce2 0x41c20e8453086a 0x80446245a7818a) (w 0x135443080d30403 0x17cc0fb85a71222 0xc7452980150be2 0x5bc3ca87d3138e)) (q (w 0x17c42f981f70b4e 0x8022e1c015063a 0x13542e1882901ba 0x7dc2d388611222) (w 0xc7452980150be6 0xd0c0c341f78be2 0x4c445e41879262 0x10d45c780ef104e))) (q (q (w 0x2db2100c77708a6 0x224a18ec9ff11e6 0x224a100c8bb0402 0x20fc10085a78cca) (w 0x1e4a100c8bb002a 0x4c423388271802 0x139a233c7cf0b5e 0x22f22e1c43f1232)) (q (w 0x22ec100889308ce 0x2a32100c01503ee 0x184607f84678b36 0x22aa31dc1250285) (w 0x7dc10086a193fa 0x2ff46288a168de3 0x21864fe888c907b 0x6d2471c20103ee))))) (q (q (q (q (w 0x165c3be48f39622 0x14f6166853c8efb 0x238c10081f70262 0x246656685a491c7) (w 0x1bc4471820103ee 0x8061c2865083ef 0x17dc2aa86370301 0x27d44f38c0f0c8e)) (q (w 0xb7c33888d50e02 0x67435a86ab0d62 0x10744a6844116fe 0x18de18d826706d2) (w 0x20ba328cb370d9d 0x19445c746f194c2 0x238e22984350ca3 0x1a5434f801b0741))) (q (q (w 0x11045bf86b105ba 0x2e9a1d0c267129a 0x236434fc8f10c86 0xa241b5865b0bf6) (w 0x270e18d8267129a 0x238a4f9c0370745 0x114c3bb843508fa 0x60c20583a691c7)) (q (w 0x1c042aa8180941b 0x24a44d487310c8e 0x60642486390636 0x18e6334872d174d) (w 0x192c1de85e30ad1 0xe9c21e82dd0d4e 0x2fcc6048b6b0dea 0x19fc607845b0306)))) (q (q (q (w 0x19bc46c87011396 0x170420e829f0cda 0x136c18d826703ee 0x2ec48b894909b2) (w 0x1a4c2b4464b802a 0xf141de85e3073a 0xd641d3843d0d4e 0x38422a81831732)) (q (w 0x136c133841d0c96 0x5405d891709b2 0x10fc1b283e886b3 0x107448b83590882) (w 0x136426d81f70b82 0xe7450683a086b3 0x279c60784551732 0x19a434886b9053e))) (q (q (w 0x107426d84d906b2 0xd6618d801504ce 0x191c39887010449 0x190c18d89f5174e) (w 0x30642b843a18bf6 0x19b434a8701074a 0x10f41e283bd0742 0x245c13381eb074e)) (q (w 0x3342fb86170306 0xe1c4f683a087d3 0x38420e83e9080e 0x33418d87cb01be) (w 0x190c2da8639002a 0x99c06685fb0302 0x1f2c06f80e1002a 0x235c21e41818636)))))))) (q (q (q (q (q (q (q (w 0x133c269841d1732 0x1a544f943e98176 0x303c1c486bd14e2 0x1c042ab8b848bc7) (w 0x1ad4358805f0ce2 0xfa437c86170536 0x60c2fb8b9911ae 0x103c133841d0bc6)) (q (w 0x33405d84cf09a6 0x2e6461443e9802a 0x115607080df08aa 0xce4251849907c1) (w 0x19c4369829f09ce 0x23142f186c111aa 0x2ec2078267083a 0xce414343e1802a))) (q (q (w 0x1b043388613053e 0x67a31cc267118a 0x67e143828905ba 0x25745038c4b087d) (w 0x67c32d866311aa 0x10fa325c5f70c7e 0x245c5a3844112f2 0xdbc1b846a79292)) (q (w 0x10fc25b845a86e3 0x245c4e58b470882 0xa7c334866f1292 0x15a222dc267083a) (w 0x1b9c33486fd0aae 0x10341d3853306de 0x15c21b7c6f90b06 0x14ec12586b10e02)))) (q (q (q (w 0x10341d383af087a 0x2ec0c188490b06 0xce414f44b7819a 0x11045bf86b50ce2) (w 0xb5425b453b84ce 0x99c14e8951044a 0x1c0435a8671081a 0x60c2c1843d0d62)) (q (w 0xc5418c84b68aaf 0x21c0fd43158aae 0x96c12a81fa8633 0x2a0c25183e4896f) (w 0x245c4e58735087a 0x1074334866f0ce2 0x155e38b88c487cb 0x67433885fb0d3d))) (q (q (w 0x11044a686b50d56 0x37c070831b083a 0x1354449469f97de 0x1be62e089110dcf) (w 0x15ec2bb827f04d1 0xe52134c26b06e2 0x21241d383af0a66 0xb5430982810c0a)) (q (w 0x11045bf86b505ba 0x30c4449426b86e2 0x25241b5819e84ff 0x9aa1b8c9170882) (w 0x9ae13486a70dfa 0x24c45fd852914fd 0xcb41a3895b04b2 0x1d4412f89ae872b))))) (q (q (q (q (w 0xc840f6452982f2 0x24cc5f8820305da 0x14a4413870511ce 0x1b044e586130e66) (w 0x20fc4888307118a 0x5bc3c985c102f6 0x20fc183839483db 0x34c06e882702f6)) (q (w 0x224c0b7879303da 0x7dc00a88e304fe 0xda429d42ed8f9e 0x540658180872b) (w 0x114c21a8c248303 0x1b043388a13104e 0x14ce00a88bd118a 0x235c1d280390739))) (q (q (w 0x1e4c1838bfc8af7 0x231435c891713f6 0x14cc41f87cf083a 0x1ddc17681f7002a) (w 0x2e3a13fc89304fe 0xe82299c453086a 0x10342a98ab10cd6 0xc6c00a84990b06)) (q (w 0x34c299440d8c0a 0xbd44808bfe8a67 0x9fa182cbfd060a 0x116a13fc7770a66) (w 0x224a22dc4d90636 0x1a9e13f853382f6 0xce4360861311a1 0x37413388c50aae)))) (q (q (q (w 0x80e10186748673 0x1f3c3fe42bb8576 0xc4c3d9834c8ceb 0xc1c618855702f2) (w 0x99c06e816f0f26 0x20fc4498675104e 0x54176827f0d4e 0x1b2c446427f83ee)) (q (w 0xbb613f88b901de 0xef4127805f0749 0xe9c30b8a1b090a 0x17dc48b86950e02) (w 0x316c334866d0306 0x7dc2e0841d1426 0x2ec13384d909b6 0x32c1ac8369019a))) (q (q (w 0x125c14d424f802a 0x1543a4821b0822 0x2f740898b550e1e 0xd641b4824f01a6) (w 0x1074065878b16ee 0x225c266884d0f76 0x170447f82ed103a 0x9fc0fb876d002a)) (q (w 0x9ac09783588437 0x136c22d80df01c2 0x207410d889709b2 0x9fc42688ff05da) (w 0x107400a81f70b82 0xb7c5cc8b7e849f 0x38406f824f0f16 0x213420e821b08b6)))))) (q (q (q (q (q (w 0x5413384d909b6 0x170447f82ed103a 0x86e13f81f7112e 0x86c06280dd08b5) (w 0x23fc00a82ed103a 0x7dc44b884d0b82 0x21340c0421b84fe 0x24b20c0c0150672)) (q (w 0x6544458b7d09da 0x2f7444689c30c6e 0x34c426841d086a 0x1db43e580df01c2) (w 0x170447f831b0672 0xbb440e8181112e 0x5447f88970436 0x6060fb827f0b82))) (q (q (w 0x1dec10dc0ef18a5 0xb2a127c4d51056 0x13540fb824f0b82 0xc52127c27f0302) (w 0x3840c18b9906de 0x133c26980bb07d2 0x1704484824f10ca 0x60426a841d002a)) (q (w 0xe54135c27f03ee 0x135412785c11212 0x5413f81f70302 0xdc433442cb883a) (w 0x1814320864504da 0xd942f18b8b074e 0x14ec133840f06d6 0x134c2e08909099e)))) (q (q (q (w 0x60426a8865049e 0x107400a827f03ee 0x103c22a826b0596 0x219426784d304d6) (w 0x60426a841d049e 0x170426a890902f6 0x93e0c0827f03ee 0x3bc5aa86cb0e99)) (q (w 0x9b61c4839c84d7 0x103c5df843b0af5 0x1af446a86950da6 0xe0c1278181118a) (w 0x5f413542cb802a 0xb7c5aa874085bf 0x300a16fc17d01a6 0x9f416f87710d96))) (q (q (w 0x34c00a818104fe 0x270440942df8596 0xb2c06982df05db 0xb7e0fb827f0bde) (w 0xc5623f89a50ee1 0x10d4135835988a6 0x103c542882084d7 0x9fc0be826b1476)) (q (w 0xd8c35e87010302 0x231435c89170882 0x9ae16f841d049e 0x20e46138b2f0d95) (w 0x245c13588130d7e 0x107422988c50d72 0x93c0fb827f0bde 0x2d544bb426b85be))))) (q (q (q (q (w 0xb7e13f86cb0302 0xd621b7c121028d 0xb7e13f843505be 0x34c5aa817d0e81) (w 0x34c16f87610302 0x9ac06982ed04d6 0x9ae0fb827f0bde 0x1dec415821b04fd)) (q (w 0x3b4370421b84d6 0x2a1441c426b81ce 0x11041b186bf081e 0x245c3808a130596) (w 0x1b0435c86bd0ce2 0x9fc2f7841d118a 0x86c127818103ee 0x7ac1f242cb802a))) (q (q (w 0x103c55183a10cd2 0x17c0c18267083a 0xe0c06f85f70c2e 0x93c0be82cb01c2) (w 0x33410d831b0302 0xb7455441eb802a 0x99c34f8b7f0de2 0x93c06f81811386)) (q (w 0x86c16580e103d6 0xb7e20e80150706 0xe84206865d0cd1 0x107420782df06d6) (w 0x3841c1824f0302 0x5410d82cb01be 0x2ee40ef41eb83d6 0x253435a81950ce2)))) (q (q (q (w 0x12bc36942df8882 0x160c5df885b0536 0x104c08980551546 0x10740c18b550e86) (w 0x5413383830302 0x7ac3b180e101a6 0x7dc2f7821b0596 0x89c5df429b84fe)) (q (w 0x245c46a86d5140e 0x1bec2b442278d56 0x154429783e705db 0x126458f8b151732) (w 0x110421f86bf06c6 0x10742078839044e 0x37c0f5829b0706 0x17bc00a82cb01c2))) (q (q (w 0x93c0c081f704fe 0x235c48141eb8436 0xe0c12788c507c2 0x86c0c085c11212) (w 0x9fc0fb841d002a 0x5f43aa422783d6 0x1dec11380d316aa 0x170413f81eb1212)) (q (w 0x1df2113c18103ee 0x13b45be811303aa 0xda41f088ad01a6 0x93c22983630f56) (w 0x24243bd8b770706 0x7ac10d81810b82 0x316a14dc27f03ee 0x99c14d822701c2))))))) (q (q (q (q (q (q (w 0x89e20e80150436 0x1814585858309cd 0x245c00d86950daa 0x11044a686f10d62) (w 0x18e406f80e1083a 0xda4325429b881e 0x38406f829b06d6 0x7ac48482270c72)) (q (w 0x10741c1821b04ce 0x9fc0fb85c1002a 0x5ec0f5c24f0302 0x269445641818302) (w 0x89e1b18b7c8437 0x10d423f89a51071 0x17bc0f5810708a6 0x60613f818103ee))) (q (q (w 0x7ae0c0886104fd 0x245c34a826d0c29 0xda420e86b90d7a 0x9fc0c0853c83ef) (w 0x34c5aa874c849f 0x7ac1278bef02fa 0x7ae13f818113fa 0x7ac229847f0b55)) (q (w 0x24640c0827f086a 0x1e5a0f5c27f0302 0x1f0c182424f8196 0x9b60c089fd1072) (w 0x1faa14dc23310ad 0x312c22042cb93fa 0x23544ae89bf087e 0xdc620e865b0cc6)))) (q (q (q (w 0x58a165c26d0595 0x12c50143959202 0xe862ac8b328097 0x8fc120899b0c0d) (w 0x2efa1dec55d0476 0x60c48b85830daa 0x7dc4df83890c2a 0xda420e840f161e)) (q (w 0x10744a7843e8307 0x2ad21f2c4a707c3 0x163c4a943e9883a 0xef2206c3610b22) (w 0x2a9c28143a18742 0x28cc090854514ce 0x15641ff83fd02c2 0x181a1dec0ef09da))) (q (q (w 0x104e2ae8a030476 0x104a1f2c0cb07c9 0x31ac58e43bd877a 0xef607783bd0396) (w 0x9b6136899d0595 0x6e60dc819917a9 0x218a151c2a31189 0xcb43f0834f05ea)) (q (w 0x11565eb8c428597 0x10f2257c121118d 0x134e24b85d50f42 0x15ee1368a5d1075) (w 0x9b42bd85971149 0xffc0fc826284db 0x104c0f18c1307e6 0x44413580ed0356))))) (q (q (q (q (w 0x1e1422982990742 0x119a135cb1f09da 0x9ac40986cb01e6 0x147441b84ed09de) (w 0x114c3ee89a507ca 0x29743b1883904da 0x20e40d480c884d7 0x1e9c28e87dd106e)) (q (w 0x9ac48485a48827 0x9b42e084130ff2 0x41c5b4426b94ba 0x23f42d2426b84d6) (w 0xc143f5426b84d6 0x9ac2f785970f86 0x9ae13585971072 0x9b62818bf50a0d))) (q (q (w 0x10d423e86510fe1 0xc16135877708a6 0x782209c51d113d 0x139a233c9611262) (w 0x1541cd457b8daa 0x31406e86e70546 0x170406e83ea8547 0x14641938ad28737)) (q (w 0x209a1f5c26f0386 0x313446845198cea 0x9ac15145ab9266 0x20343f88519060a) (w 0x14a441342a384d6 0xc1c3f881ed01ba 0x1be444983e50f26 0xc1413588af101a)))) (q (q (q (w 0xe6c18241ed8546 0xa8e13587f103da 0x22a415183eb104d 0x9ac3e781ed0fe2) (w 0x7b413588bc83db 0x29220f6c26b107e 0x1e640fd426b8b3e 0xc160b6878a8547)) (q (w 0x2c921cdc1b70401 0x6dc20c43e58aa2 0x17b41c2898d0aa2 0x235447889bf14da) (w 0x135435a86ab0ce2 0x87c0a043eb8636 0x1466198830a843f 0xa8a294c5bb1659))) (q (q (w 0xa8e2ef85450662 0x178e2a88b1f0ee1 0x208230ac3a1163d 0x178231bc551163e) (w 0x14a64ed85dd0a52 0x14136c37f04d9 0x101c1f387ee8bc3 0xa0402f4639870e)) (q (w 0x1ad430d82690c26 0x5f42c188c5006a 0x18e40fb86f10882 0x135420e851d06d2) (w 0xd61f08499081e 0x2fba0c1c51d0305 0x9d41da41f781a6 0x1852134c33103f6)))))) (q (q (q (q (q (w 0x114c1de87db03ee 0x1fd43cd81ed066e 0x1fac3f38b1f0efe 0x1d7401a81f78fd2) (w 0x5d43ef87ed02f6 0xd63f387f503da 0x3140c181f70eb9 0x1fd43f38175006a)) (q (w 0x1f640f687ed0fbe 0x10ca0c1c7f1006b 0xa1a058c0b10922 0x1a04478894914da) (w 0xa1a0fbc33f0cfe 0xef6133831b120e 0x23404582411759 0x23628e86c48117))) (q (q (w 0x2b1a219c3570d0d 0x16844b244918b3a 0x38e1c180e28c37 0x4ca311cc110c45) (w 0x30444c94133931e 0x14e628f85388c73 0x22a325c51f1785 0x101c551408b8472)) (q (w 0x19760e187088473 0xf0a242c93f0909 0xc3449d43c39536 0x2ce40028ade8ceb) (w 0x177c2c9844f0a02 0xa5c26282910b1a 0x276c1514501861a 0x16d43258b308547)))) (q (q (q (w 0x17b42f585550ae6 0x16dc5e486ab11e2 0x23c422b85eb070e 0x10745e486ab11aa) (w 0x1f9c0ba8c2a8cff 0x19fa343c27d03da 0x34c30a87e90a3a 0x114c3f384d517de)) (q (w 0xc6c14c87df066e 0x1fd43f581ed0d0e 0x5ec0f6467f806a 0x13bc0fd4687912e) (w 0xa8e15185890b76 0x19c429285230d85 0x99c19c8b9b08b6 0xa6440a831b083a))) (q (q (w 0x7aa19cc0dd17de 0x14740f5445b955a 0x1afe0f688b70d3f 0x3ce36580f315dd) (w 0x20ac451877b115a 0x19fa361c6bf08a6 0x89c29d46c58d7e 0x3b407386f70356)) (q (w 0x22b444b861501a6 0x114c40888a30ef6 0xa640f68337083a 0x1b1433f86870d86) (w 0x14ee083853e844f 0xa6419c84cb1005 0x7b419b85c10a76 0x226407786ca8673))))) (q (q (q (q (w 0x7bc151453b903e 0x1e3c24b80ef1882 0x1f0c0f6817507c2 0x3cc446845301e6) (w 0x114c505847f0a76 0x1852151c4350a3a 0x23541f0c8c501a6 0x135419b84530d56)) (q (w 0xcec2f64687903a 0x272c38087330ada 0x2c54541852f0d7a 0x1a1c22083630732) (w 0x18dc26a840f1042 0x11fc29d82a3103a 0x282c20e8453086a 0x2292151c51d03da))) (q (q (w 0x208c598889b01e6 0x7ac28f85230ee6 0x7b420e84530546 0x147422d42a38672) (w 0xda45e486b10dd6 0x1b6a19dc1ed083a 0x229c0368195105a 0x37c3a58bdd1386)) (q (w 0x155c0be80d301c2 0xc6c20e880504ce 0x29a45be445b89aa 0x67a1f5c41d07d6) (w 0xb7c1b585f70c7e 0xfac4528a2706e2 0x38406f89c3032a 0x1074133855702fa)))) (q (q (q (w 0x67e26a831b0706 0x17b439789a107c1 0x201c1f0cb1f0aa2 0x114c26a845b033e) (w 0xc6c14c8383066e 0xdfc01582de833f 0x10d45be89d306c6 0x13641a942df89da)) (q (w 0xf9c4f38c0f140e 0xe6432d88d911aa 0xb7c0ca894d0512 0x223c401888d04ce) (w 0x10d418a819f1116 0xc6c19c841d08a6 0x89c19d81ed0546 0x1cb425c419f8cfe))) (q (q (w 0x20244478b7509aa 0x67c0f585250a46 0x89c15181ed083a 0x23dc603419f8cfe) (w 0x1afc45142278352 0x282c29d847e8547 0xbe406442df88a6 0xbe63df88990b2e)) (q (w 0xcec445817b062a 0x7b421a8453044e 0x144a0cfc67f033e 0x27d406981b70742) (w 0x13b42cb83371426 0x1ddc29981ec862b 0x14743534339833e 0x13b427785188677))))))))) (q (q (q (q (q (q (q (q (w 0x3bc28e889f1152 0x60c35383390f9e 0xce60cf88af03da 0x7b4457833b0305) (w 0xfac4544183833e 0x37c1b88289032a 0x99c457885d17de 0x22f40cf889f03da)) (q (w 0x209c40688930306 0x1fc20c1c19f0672 0x9f4457851d002a 0x242c4e980e48673) (w 0x6a445484ed183a 0xce444f87f101cb 0x60e0cf8183086a 0x39628e80e5113d))) (q (q (w 0x67e0ba817b0ead 0x33c5f7433998d2 0xdc65f787f48677 0x20543c1833b0f2d) (w 0xdc205fc0bf0186 0x1d740f687db01ba 0x7b44ac83388677 0x60c01a87e70676)) (q (w 0xd407786388673 0x85a19cc3390b36 0x125c3bf873d061a 0x1fa41f4817502fa) (w 0x18543f5421783da 0x85c3ed8bef01a6 0x7b419b84530fea 0x1fc401a83390fce)))) (q (q (q (w 0x1fdc0658782806b 0x93e1278810842f 0xce640380cb0f1d 0x5219dc0c50995) (w 0xd440483718a3a 0x3143b9869e8733 0xd40c18c150732 0xcec408439983da)) (q (w 0x18543b8433b818a 0xcec3bd8bef01a6 0xe6423f8a911806 0x7b419b843508a6) (w 0x1b0a19dc183181a 0x98c0f14399820e 0x15641f981ab03f2 0x2a2427783ff0dee))) (q (q (w 0x2c7c4d2811101ce 0x22b430a8b7709da 0xa6444b824f0546 0xcec0c184530732) (w 0x93e0f68337006a 0x2f745bb89530e15 0x223419c8bef01a6 0x14f42d285870b0a)) (q (w 0xd419d818313fa 0x1df2131c24f03da 0x1a1c269865d16ee 0x114c07984ed042e) (w 0x7b401a833b083a 0x85e131824f0306 0x31045ee840d09dd 0x20843e180ef11de))))) (q (q (q (q (w 0xcec0c182170672 0x10d428e82df006a 0x1a6c25c4217806a 0x148444784d5081e) (w 0xd410b81eb0a3e 0x1d2a10bc24f03da 0x44c0368a270c2a 0x114c5f7817d01a6)) (q (w 0xa8e14c8337020e 0x276c09184d30289 0x19a40df8a51122e 0xc545bb84ef0efa) (w 0x22343c5888b09da 0x114c28e82a30f76 0x7b414c80cb083a 0x17a2151c183006a))) (q (q (w 0x1494290852315f2 0xb7c15181ea85bf 0x98c10b82670636 0xcec01a841d049e) (w 0x3cc402421783da 0x2012079c51d100e 0xc6c28e880707c2 0x204426a80f30fee)) (q (w 0x85c4018809002a 0xcdc01a833b08a6 0x2fc1ac40f383da 0x16a4497830d18d2) (w 0x11fc0f6827d0306 0xa640798453086a 0x277406440bf8a7e 0x2d445287910b2e)))) (q (q (q (w 0x9f417c851d02ea 0x2fc22982271822 0x2d601a80f303da 0x2d444783711115) (w 0xd4079827d044e 0x92c1238654816b 0x3262228132817f 0x238a079c47d0ca1)) (q (w 0xd40c1880d018a 0x9fc21a80e5016a 0xd605a88af006a 0x17b205ac8cf0295) (w 0x16442a882b90626 0xe1406985170832 0x235447889bf08b2 0x38a072c4d50b3e))) (q (q (w 0x29da071c459007e 0x36c22c4183847e 0x85e0bd87e683db 0x10ac4a042278eba) (w 0x5e4165873c849f 0x1f6c3ee85ef0fce 0x89e3ae82270f36 0x98e1a6825710ad)) (q (w 0xad2113c2270fe1 0x14640c8c191031e 0xfc4050427f8b3e 0xd42151c08902ce) (w 0x21d214dc34b0536 0xb2e01a84530cb2 0x20fa16fc4c514d5 0xc5616682f982f6)))))) (q (q (q (q (q (w 0x76c58882190369 0xce410983308673 0x64c27685df0562 0x1b2c30885890b22) (w 0xce60e1859f08a6 0x22f219dc5f50629 0xce419d4351972a 0xb2e11382cb05be)) (q (w 0xafc16fc23303f5 0x83c2c8819315a6 0x70c36581db0c22 0xa340ca82f90673) (w 0x89c22982cb05a6 0x135446480e48597 0x5ec15889110626 0x114c36586110b22))) (q (q (w 0xbe447881c30b3e 0x1704165865b062a 0x2e4419842cb844e 0x5dc3a487bb186e) (w 0xab430885910562 0x114c1658893106a 0xab611381c30b3e 0xb2e3fc817b1005)) (q (w 0x2e4437042ad855a 0x1d0c07f80f90662 0x18442c882b102f2 0x114c41f87a70d96) (w 0x204a18ac1c30b3e 0xab440e833b82f6 0xac55381d8855b 0x9d44988481089a)))) (q (q (q (w 0xac407c8c570b26 0x167c49e832d14ae 0x21d422987cf0386 0xd6601a8aa103b3) (w 0x209c1b8c5ef13f9 0xab611382ad06b2 0xd6627681ab0209 0x154420c88e514e9)) (q (w 0x15d446485e70626 0x23542cf84d501ca 0xd7438a40e591e2 0x68c422439986c2) (w 0x3fc07c83990662 0x60e0c18b9c8743 0x1d9c211808d1359 0x164456943e188b2))) (q (q (w 0xe142a883130a36 0x116422e89231192 0xfa62cf88d511e2 0x23242a8898508ad) (w 0x1a438643eb8bda 0xe8407f80f90e6e 0x1d8c2c882b102fa 0x2a84365876d0c22)) (q (w 0x1d6c2cf81c30eee 0x114c11382ad0ec2 0xab62128646844f 0x121c1cdc39b1245) (w 0x2e042a6440d9762 0x9540fd8ab90246 0x318c303445b84b6 0x77412a845b09da))))) (q (q (q (q (w 0x1c3c22dc1c50b2e 0xb4c0ca8a631392 0x13143dd82870512 0x224c3a4878b1292) (w 0x284c0bd816d0cd2 0x374087805504ce 0x272422d86e088fb 0xa24169819514c6)) (q (w 0x116e26287a7050e 0x121c22c83210559 0xa6440a88d51712 0x196c22d42ad81ba) (w 0x1d0c26a8a6b055a 0x99c23e883f106a 0x116e06e810f00aa 0x116c23eca8710d5))) (q (q (w 0x43c02b805b00ba 0x248a22dc0dd006a 0x20d426a8bb10402 0x23c41508a13036e) (w 0x116c31388d911aa 0x116e113826701ba 0x116c25cc17b112d 0x103222dc45b1086)) (q (w 0x135406e88d511e2 0x19c439a85ea881b 0x90c61081648997 0x1054269c3f307e2) (w 0x240404c80a100fa 0x217c0e28649010a 0x131453189c904be 0x5e43c98751060e)))) (q (q (q (w 0x374087805502de 0x224c01a88750f9e 0x148e20686268a33 0xdc445e88930a32) (w 0xb2a22dc22708b6 0xb2e22d880d06e2 0x85e16587dd042e 0x2e6a22dc2cb0fe1)) (q (w 0x98c2d683130996 0x1dfc18384c50bba 0x43c02e816f0e7a 0xd43f1879b01ba) (w 0x1fd42f7852309aa 0x85c11382cb0fce 0x85e16587d908b6 0x98e16e824b0779))) (q (q (w 0x1dda165c04108b9 0x28a44df42dd842e 0x106432383850502 0x279c07081b7045a) (w 0xa6440a8a1313ea 0x8b62a8831b04ce 0x2e5c07080df0c05 0x19bc4a489cb0502)) (q (w 0x194c3b7822d0cd2 0x16dc2aa85e304c6 0x205449488c90bda 0x135413387730532) (w 0x1474523422d8636 0x103c30a876f0502 0x34c070876d102a 0x1c0450989f513ce))))))) (q (q (q (q (q (q (w 0x1cd439886710c26 0x99c14c8453045a 0x1d7c3b1831b0eda 0xdc410b822705ba) (w 0x85e10b877b05ba 0x16042c485ad15c9 0x3c009835a844f 0x8b61bd83750776)) (q (w 0x2b0c009835f089d 0x98e1dd800f0016 0x224a072c1c301c9 0x120422542dd85f2) (w 0x116e1b187d48777 0xe941d1836717c5 0x148e07c83988a33 0xd561aa835708ad))) (q (q (w 0x20da1abc04f055d 0xd40ec453b87c2 0x76616e88270fe2 0x272c39a8b971125) (w 0x20fc509866f0ce2 0x3745cb453f81ba 0x76429f880c8a9b 0xab40208bb08a7f)) (q (w 0x135406e88d5090e 0x19c439a83508083 0x135406e8b9b11ce 0x217c5318bf886a3) (w 0xeea2abc6470066 0x27242ab89eb0836 0x37422983510642 0x13541338299102a)))) (q (q (q (w 0x21d426283071126 0x76429f8793006a 0x85c05b80c1017a 0x121c16582ac83b3) (w 0x2032156c8d501ba 0xac1d041d983b2 0x1df42c887d515a6 0x1b2c0e18c3701fe)) (q (w 0xb2e229881d0f76 0xdc416580e50675 0x65419c8b488597 0x147427b84fb0a5e) (w 0x13b43ea888b06c6 0x1b2c308858909d2 0xc5219cc81d0f16 0xcec0ec837102f6))) (q (q (w 0x114c16586e50672 0x7641b88217017a 0x1314535878a8597 0xdc410b80bd0596) (w 0xdc401a847d03b2 0xc563f382cb83b2 0xdc418a82cb1485 0xe1430342cb83b2)) (q (w 0x223c28c83a31116 0x181c2ba8600862b 0x14742b2888b0bd2 0x159c557889c8673) (w 0x92c19c83150816 0xc5626d84d9111e 0x302c53189c90c59 0xc5219cc88f05a6))))) (q (q (q (q (w 0x6fc19c85ff021a 0x5dc3a48c230446 0xa6440a80b70182 0x2f43c584c50f76) (w 0x1cd44b7866d0d2a 0x284c33789cb0ce2 0x3741b888350636 0x85c0ec82cb0fce)) (q (w 0xe1c303853a862b 0x205406e8bb1070a 0xce641d84d50532 0xe243be845b073d) (w 0x19c415086470066 0x88c0df83390d82 0x5ec3d387431846 0x2efc24b810d14d6))) (q (q (w 0x205406e8453081e 0x1b9434783710532 0x30402086d302f2 0x25ba019c267016e) (w 0xc6c5098b3b0cd6 0x3743ee804189aa 0x1e6c294410d8066 0x1ed458f822d0ab2)) (q (w 0x17742c585b9089e 0x2f43bf84c5060e 0xc5408685ef0066 0xce165821703b2) (w 0x436019803510d5 0x43402083711061 0xcc16580dd03b2 0x1b2c3ec4033806a)))) (q (q (q (w 0xc1c14d410d81a6 0x5ec3fc85ef0537 0x200c3cf8781098a 0x200c0b780350ffe) (w 0x22f4019c03303b2 0xb2e4f28c2283b3 0x7641b884b91085 0x7663bb80338066)) (q (w 0x136418ac42308b1 0x17dc30f80d08673 0x10945d940d18706 0x1d5c24b82ca86a3) (w 0x5f40ba8bbf0e6e 0x1d8c30886d30b22 0x114c1b886cb01ca 0x1dec3ae876d0eb6))) (q (q (w 0x26fa072c03303b2 0x23242f681b70402 0x236446a88f1131a 0xe92100c31b09aa) (w 0x8400c86151356 0x804347817501a2 0x10406980e1014e 0x1dec22983710ec6)) (q (w 0x99c01a876d081e 0x1d7c10b80e50ec2 0x2bfa00cc1d90066 0x26640b340e580d6) (w 0x76604382a302be 0x2c0a100c1a1051d 0x166c4fb421788f6 0x163442585da8597)))))) (q (q (q (q (q (w 0x27442608291052e 0xe4428d439f8602 0x1dc20e4c5590392 0x57a1ddc78f02de) (w 0x3bc52b42c38586 0x13143d88b4888b7 0x13061388b2688fb 0xf8227dc0ef16a9)) (q (w 0x13ec39c43e1870e 0x37c5ef44fb8f06 0x147c290856881bf 0x1e5c10388108a33) (w 0x1a1228dc7d71086 0x244c2fe453b81f2 0xf24281453f8eaa 0x35a1e4c415079a))) (q (q (w 0xf8422e40d7884a 0x29e05380d087c3 0x1ce22abc23503b9 0x2b4a2b3c17502fa) (w 0x2d5c53d45818626 0x67a226c593089a 0x1fac00c85878a02 0x46c5828a7c8b17)) (q (w 0x1314127845188a2 0x162c23d81750efe 0x1fc22c5c7f10fce 0x1f722dcc58b133a) (w 0x16e42c58019073e 0x85c3ee439f8fd6 0x1fac3f88597073e 0x16401242178b16)))) (q (q (q (w 0x6741b680c700e6 0x16dc18f85ea804b 0x14741b48ac880b3 0x31e207851880e7) (w 0xe7e4118bb7115d 0x14662d08c4f0569 0x14642c887151149 0x2ba228cc7ed0206)) (q (w 0x1b3443183fb07de 0x9d40118051072e 0xcb44af82af04ee 0x5ec3a7883b0206) (w 0x16843e4851902f2 0xe7c3b9888f115e 0x257a1cfc8231102 0x247c2f445198b36))) (q (q (w 0x196c30988f10e4e 0x16bc1338287077a 0x1de1e380768b17 0x144c28880510399) (w 0xa1c48785cc80a3 0x73617380cb0962 0xf1e065894b0ba5 0xcd22dcc2370dfd)) (q (w 0xd440045cd847e 0x1bc0f045d38ffe 0xd43f245e39622 0xd444245eb8fc6) (w 0x135c2a985ec8bef 0x66e0cd84f88c03 0x6ac283802b03b9 0x165c276851083bb))))) (q (q (q (q (w 0x16ec17a85be8c2b 0xd741af846885eb 0x206c01a88188c3f 0x195437a85408c5b) (w 0xc2c11f826a8a83 0x1f8a31bc1ef038e 0x18fe43780ef0d96 0x4ca1b9c02b06e5)) (q (w 0x343be41338682 0x2d343e18193031e 0x30e2328c75b0f9e 0x2d5c1c043c18782) (w 0x2ec06680028cab 0x108421f400384ce 0x197623c885e8cb3 0x15ea33fc38708b9))) (q (q (w 0x1a1620784a500e6 0xa02343cad109cd 0x6744a488cb07ee 0x64c0c78c648503) (w 0x44385859703e6 0x7b20c7c00d0012 0x12d4301842309b2 0x30406280bd016e)) (q (w 0x63c42f41938d8e 0x260088009001a 0xd7c1ae865d08dd 0x166442f400d8012) (w 0x1dd447a800d031f 0xec41db8ae102f6 0x3622980090756 0x2e605c80c30c05)))) (q (q (q (w 0x1572061c6890715 0x7b628b85110476 0xec41b0818f06ba 0x1aea0c7c70b0012) (w 0x66460241f3810e 0x7b21d5c37d05ca 0xec41ae83610b2e 0x31621dbc70b0012)) (q (w 0x1aca1fbc40f00e6 0x236c5e484fd0506 0xa0e1b489171196 0x11be2cb80710031) (w 0x217a25acc351139 0x15cc4a1465d876e 0x1a7e2e386898aea 0xa2c2bb857d0a8d))) (q (q (w 0xb9c1e345479446 0x232c48a843c878f 0x19544d94577922e 0x11ec10d465588f6) (w 0x2272353c8790437 0xb6c17484a10966 0x5ec0b7851a85b7 0x1286031896a85d3)) (q (w 0x1a9c3bd82e9112d 0x262259c7f5117a 0x1aea28dc0a307ea 0x86c45e46a784ae) (w 0xd3c10a89008437 0x2ca210ac99504be 0x271c35d853b010e 0x97c3eb882b0a7e)))))))) (q (q (q (q (q (q (w 0x1aec2fe453b8eaa 0x68c04c8901010e 0xb612f8029005a 0x14fe32484af0ded) (w 0xff424687a50ab5 0x4840af81650156 0x90c03186f70856 0x236415081b708ce)) (q (w 0x21c444865b01ba 0xbcc35d860b1376 0x24040da85fd05a6 0x14ec133802d0a7e) (w 0x5e43cb875504be 0x210c2f7889702de 0x1dec13e81950fae 0x22f43fa821b1232))) (q (q (w 0x123425c877a891b 0x86e43c84b30436 0x12365f5827503f5 0x167428883fd08d1) (w 0x12f428d800a8967 0x12f400544b98986 0x2a40a0453b8986 0x2f4173828c8153)) (q (w 0x50c188814a8a7f 0x7641188bec8623 0x2e1a0ecc0851336 0x4b430a46bf8602) (w 0x25ca096c4ed159a 0x17cc2ae8023174a 0x18561fe859703da 0x23545d789e108b9)))) (q (q (q (w 0x1a245e346c381ba 0x174c23788068d13 0x462237c80f08a6 0x1d7c39f847901e2) (w 0x9aa08cc17b02fa 0x174e232863710e6 0x11ac08080fb0c3d 0xdc408c87f888d7)) (q (w 0x11bc4008807101e 0x6d208cc8030fb2 0x97c4e6446f84b2 0x141c1e983728c3f) (w 0x201a1b9c1ab0a0a 0x163c217835f16f6 0x3ec0b146c58f3e 0x1b4c47882b68d8f))) (q (q (w 0x129434284e7100a 0x1b3620781190b5e 0x23c40e982b71009 0xade36a86d311b6) (w 0x1b8608c85af177e 0x16cc1c084ff0ef9 0xbcc35d807d14a2 0x272422781430606)) (q (w 0x12841db842b0242 0x1e040bc873f04be 0x1d7c37084970956 0x1ffc30580711002) (w 0x1e7c40385970d9a 0x16bc15b44ff8232 0x135435b42b78232 0x1bc64db84e68dcf))))) (q (q (q (q (w 0x166c52046f5894a 0x1b3636687fe8df3 0x201a37fc1ef1891 0x1c264068705934a) (w 0x17a238bc7191185 0x42608c85af0212 0x1f6427f802d0c3d 0x12ac0bc87810e7e)) (q (w 0x20043af84d50dc2 0x1c243cf847508f6 0xb6408880d0232 0x1b140c787590d8d) (w 0x5bc1b98b7b0f02 0x1f64403880509da 0x166423c851d0ebe 0x13342f2880111f2))) (q (q (w 0x1ffc36684a50262 0x16bc2e0840f005a 0x14e418982990e12 0x203408c83210ff6) (w 0x2bd2016c811063e 0x46424d84d1056e 0xe1c5d8418f901a 0x11ec400875f056f)) (q (w 0x139c25287ff08ea 0x1cbc39989a10db2 0x154c20484d7123a 0xb2204c80d0232) (w 0x20443848409031e 0x135406e8716805b 0x11ec400875f031f 0x2012204c11908ea)))) (q (q (q (w 0x23c4392810903a6 0x4642d786ab12ba 0x14e62bc8aba89ff 0x14c428e8a1b03a6) (w 0x8822f2c805146e 0x97c480807b034a 0x5bc39f85fd0f02 0x172c0bc852f05a6)) (q (w 0x42439688db0b8e 0x11e43af87d90bca 0x16bc3cf81311002 0x10243ff84a509fe) (w 0x204401681190e12 0x30cc3ec402d901a 0x43422e83850213 0x230c403872f1342))) (q (q (w 0x203408c880109aa 0x436408802d0fee 0x8c1cb83fb02cd 0x40c2c982af08e6) (w 0x1b3426686f9065a 0x166c384881108ea 0xe5e406802d0fee 0x3fc39d410d821a)) (q (w 0x8c15882af11ca 0x43418981090b36 0xe5c403802d0fee 0x154448e4023901a) (w 0x249435387e0805b 0x8e01188028213 0x502058c0b10eb1 0x9e4059410d8246)))))) (q (q (q (q (w 0x40c2d08472872f 0xd1c0f981648813 0x11d4213846883e7 0x15d45af44ff8b32) (w 0x164c15584728bcb 0x97612e830a8d4f 0x101626b840509cd 0x11be0f0846f03bd)) (q (w 0x168a362c4ed16f5 0x4ac4b446c78be6 0x1b8625e891a8257 0x292a31dc4bd0c75) (w 0x1c2612b88630d76 0x112a38cc37b1549 0x236c3594733928e 0x8fc2ae47399196))) (q (q (w 0x13be27684ee8e77 0x1cfe01783d506fd 0x245c1b48531132d 0xf1432b47819196) (w 0x17242e584db062e 0x1c9c3d7891d0bd2 0x16bc32d861311e2 0xafc10782de862f)) (q (w 0x218c1948be085bf 0x18862bc8620878b 0x71c33e823f0571 0xafc14842b98b3e) (w 0x2b451c465784de 0xb144a240ad8cae 0x13b42cf80ad0b2a 0x87414a40ad84de)))) (q (w 0xae20d6c1ad0a0a 0x2b40d681fb01f2 0x4613784ed0022 0x13b42cf81cb1105) (w 0xad84de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51509329334361160360861263421866418182),(4,163),(5,119860593524869),(6,968354193227153473),(7,119860593524871),(8,1040457420286369939),(9,119860593524883),(10,6235476935654773530676),(12,1139537711398584407),(17,12953485364),(18,15385039450175134900229),(22,1720506457818898526),(25,9335092931777203462169),(26,16979255381),(32,38386973832963681350492182),(37,117661570228367),(40,74357719596934550942761128),(44,1720444882952609847),(56,136905708183705),(57,1878069770869022805),(59,9887945740058032709636),(65,58337607546889627984175236),(69,9076838540038198648975),(70,195719848419405),(71,67102983902949884310978694),(72,68916667879346301945258068),(77,1031448573240713380),(78,562996686222671901),(83,25388475337674377253666820),(84,846763051743076492),(86,1040457420286369927),(87,100067639189659),(88,5111776354931754323483242393739419),(90,8117454704924431720592),(92,14942245541958624911366),(95,1842030526073356337),(97,1751947539282190342),(99,202317321011297),(100,1139510223205376162),(103,215421516141055859897210675204),(104,25388475337673277540712452),(107,1540282755445891091),(111,14647106643980540108804),(113,6936816843473419098913175859511300),(114,1116985626589282441),(116,74962477438447873416175748),(121,1117010369560518809),(126,1477236208819634246),(130,1031448573777313925),(132,9445602261083559796881),(134,103366643654796),(140,136901278269492),(147,120960977436829),(148,9224371956933029240979),(149,118210050801811),(150,1121527164602982526),(152,4686035998007800537143),(153,869294245563146402),(164,9482765990501683732649),(192,9482387620504831451221),(193,1040457420823257257),(194,8707894651364618895557),(195,636375536251859229494211821730),(196,609138438938087858917432942761),(197,1950091627557437476),(199,38388006895679900456771609),(200,135252212474006),(201,551314261484843848226273820464185927213077),(205,107598382910851810972770309),(207,85772108308545),(216,810742502202318980),(217,8412562073858847604868),(218,1026919682631049348),(220,262473815845506916287219277830),(228,9076838540037728886919),(230,37783433354946639397535773),(231,131404995559591),(232,1035927981531652230),(233,1711436586065633372),(235,959372835650085017),(236,64684541900343078370214023),(238,8449626696043126374533),(242,12544348973408069525524),(243,15906668685),(245,6235476935654773530689),(246,1108012517094441158),(249,549703715124060718527916753041),(251,314465182133603519358027825172),(252,7674552683927042113669),(253,102266259734690),(256,846776247694762153),(257,307041168638452088749129244700),(259,869294245227544733),(261,128452353101016640017170444),(262,1153060604975915181),(266,9445602253387179770001),(267,1139536064345866327),(269,11073994836),(271,1067456477390938266),(274,1657381842846081063),(275,14094443002825301549118),(278,1031444175731146949),(284,572014333119815688),(292,10625612843774042669080),(295,1139529467276009619),(296,1135033015347019972),(302,69822587381744582301761681),(305,8412706209390640349388),(306,9298199470571846541481),(308,9187302803108221173913),(309,1071983717189468310),(310,626466879220458553219195666564),(317,837769598330101906),(319,127005875339414),(320,126034501659974902866935813),(321,1032479775680835256241130979381),(333,9445872497404247556253),(337,7637807827212045525128),(338,14093884496541143916583),(340,7896134314484145922214),(342,124826276771591381934350340),(343,104465886920854),(347,103367843486942514576285721),(349,307041168638461097597651427356),(353,855787845599805582),(356,1153027620096876699),(357,16712130614),(358,17181909175),(359,1108009767241474203),(360,1022421581635739802),(365,309517049787010571166800003101),(366,16644571161),(367,105016045478050),(369,1711436586065338413),(372,761177612768149529),(373,74356059200793093166407842),(374,1855543526864781392),(375,11474446838077608960055),(378,9334921800491271078035),(379,4612140928723358785553),(380,136352327540761),(386,85768349949977),(388,851279847053607069),(389,1040435979809554582),(392,76170444067904166254846092),(394,1540282755714834454),(395,51344007512730298545539453113579569196),(396,837764099563724943),(398,314474552489432276284576596023),(402,38085074315869460290175015),(403,869299743725289634),(408,105015642783906),(412,1540300897656692758),(413,864791190523265049),(416,869298644079460514),(424,1540282755446136851),(425,32039855016569794759639046),(426,188022797295683),(427,896320791733649543),(428,1040457422299537541),(429,887298196832829572),(430,896305396087570564),(431,950348591616016516),(432,124804368744580),(439,990895282651816076),(440,139104932913345),(441,1135033015346733189),(446,1711436586065240109),(447,116561924366468),(448,125358017388676),(449,548888),(453,1468220762757849094),(458,8191223658023996309654),(459,945858736420995219),(460,69822218352273219801628804),(461,7748727289401961281181636551303190),(463,7181353014),(464,69822513563232643302219912),(467,15053020595190753755202),(469,14020912673430744506413),(471,1783483730447679532),(472,932334193106534532),(474,1121500773102272665),(475,136898996650116),(476,1720444882952806479),(477,126454307422305),(478,38385793119740276307787796),(480,1477237858623922246),(481,59152755433121046056936128967443071012),(482,58337201673477412225163406),(483,4612068869479248314397),(484,125909249695950),(487,927838289993515144),(492,1878056575655624724),(495,1657384043480211527),(496,7221384601927126756510013075931140),(497,1477237858758156356),(498,1860118046267359326),(499,227057674674255),(500,1022608294668062850242652594198),(501,63477573991950504935607605853692813374),(502,128452427041132916653998094),(507,563005485268770886),(514,1585336894333091919),(516,999917328870719671),(518,124830113842983000930181145),(521,16644866153),(523,1712272),(524,130857387475110),(537,32039670540121858879045636),(546,1139514621721690274),(550,1026939476591927461),(552,8117540287060978638994),(554,77380587615829188171718830),(557,106115154362521),(563,869296994006646920),(565,74357461301979627019059332),(566,1040449722765156487),(567,68915892971987167645597828),(568,38388006945228844220153904),(574,9335178526562497036445),(578,7464233774709171003056370552799260),(579,15237433991081509568534),(582,74356059173766546995822742),(584,8523395679381877997718),(585,8523373159735077953688),(591,227056332455986),(592,1040428282288414855),(599,95118830051475),(601,69823804983961882663182534),(602,34897455101275552120306189277820489666574837825580),(603,837766848812695697),(604,547233879157993619320214716549),(605,4686035998007800537158),(608,58337681405930115070967953),(612,1153027619626958993),(613,1400689311288639550),(617,4239536171769933726358021562671246),(622,17614218290707897049534109230584750124),(629,4686035998007800537108),(631,1139537714687090857),(637,6235702142571961876496),(639,1121518367436087494),(640,139102516584605),(650,972894629648474259),(652,1121502422369714326),(653,932341889620869256),(657,69822218352273220137173124),(659,1261021641035644935),(660,77380587539282836839481501),(661,14429659272),(662,138555311210682),(665,16643530777),(668,14056905430107817664580),(669,995412629462950021),(670,17181909046),(671,11363757328497979400217),(672,307042076882518952194490089516),(675,37782326446705681499455508),(677,138554371768524),(678,945889557857517472536567668761),(679,138554371571884),(683,8818331890087829471368),(685,16040902862),(686,16040706222),(689,1477256001304002628),(691,85771571437633),(693,1134991228871409788),(699,126034354072506568653963300),(701,1873550777609060432),(703,1909593318791725106),(704,1040432131183263807),(705,123314344747336099095494722),(707,9335011867533666689089),(709,314474551308705532734266056724),(721,140754200223957),(723,9150148057246965604377),(725,762659319474357768217977626628),(729,1040427732532756625),(732,140750441799847),(735,9224227824150620029075),(737,29319919527918515348176916),(742,1076465876877131958),(745,8523373161383808393382),(748,9482765981703577444516),(752,626466879220458553219195666567),(753,6494015113552454615174),(754,14093884489945483583543),(757,139102583947432),(763,139104865665109),(764,38387453524886736060530736),(765,1769950938648330244),(766,869299194304995473),(767,38385793119740276307787798),(768,1720444883154100286),(769,1823994134176776196),(770,1842008532686258180),(771,1121523316177813670),(772,32038895686787773938122796),(773,16711868629),(774,136904701567189),(775,136903627808861),(776,75264155684703895750516887),(777,3547445),(778,42706561148376924043236685691290460257),(781,999917328065290406),(783,869287647822094469),(784,257522056610770156716539805716),(785,99517480640669),(786,13577272056596035665965),(789,3514649),(790,1139528367697477686),(791,3219739),(793,1026940575633997924),(794,3514653),(795,127005875363990),(796,135252212621462),(797,120410818715788),(798,3350817),(799,1121512867729973332),(800,3252517),(802,3252519),(803,2435177404754204606468),(804,779215654804922503),(805,32946955232168386186657838),(806,14499618272979467206722),(807,37783433354950489835978772),(808,1335320),(809,1819512527466643500),(810,9187505486534479650948),(812,1531274456545263635),(814,9798992004),(815,4612100396326377136148),(818,4612122914324849532953),(819,1031445275444158597),(821,3137847),(824,3547447),(825,208915598762076),(826,139100368904339),(827,8449626715836214706308),(829,138003474981060),(831,1540282755446333462),(833,3547457),(834,563005485268844629),(835,29319919527918515213860884),(836,37782916828106975731163218),(838,3252551),(841,3023177),(842,3481929),(843,3514697),(845,1724939137671037008),(846,124826092304153396034289690),(847,114852565035854140124397653),(848,140754401828988),(849,15386372553602752987186),(850,16913375373),(851,74357129229051205103542439),(852,1896082519909613618),(854,815249400767201437),(855,8412404431376664789092),(857,940942028867007175288410374204),(859,3468402264857574031380),(861,869298643609600157),(863,1067465274826399925),(865,1022612829911044034013405044761),(866,1040457422433755271),(867,1135044009725173952),(868,119688268305299409180672066),(869,1121523313090568342),(870,75263454501215677400727604),(871,136349710737540),(872,92368775725188),(876,3514721),(877,1026900988382969956),(879,954843394345042004),(880,9224371956382871208093),(881,1134987379439861884),(883,38386973855493776128262164),(884,3449189),(885,3481957),(888,37783433305411993916276796),(889,9298280544711055245465),(890,37783433305411993446514748),(891,80273342496894),(892,1121514517668749490),(895,8412526042313250906278),(896,3481969),(897,963850593599782998),(898,136903694647348),(899,15385147560759206117436),(900,66498041319243261519470732),(901,126453636186244),(902,684627416702812184),(903,80273342496864),(904,136354073264332),(905,7268841412844082880644),(906,1040455772025577641),(907,38388006882169101574660118),(908,1031445275377049733),(910,7674638263315883761806),(911,12148048019),(916,74356280534697629862477956),(917,125906229469331),(921,990909030103433240),(924,126035128867289459990233148),(925,16040706239),(927,14228693133),(940,623996137076612135549507182747),(946,1121518367436087446),(947,119998505593084561080893444),(954,981897982155882520),(958,9187519004480455884934),(960,15385147564608570695700),(974,1121527164602957921),(978,9224493560170953719986),(980,990898033041580186),(982,125906363785385),(986,9445872501804106219677),(988,38386973832974677137874969),(990,118761685459091),(992,2576128491667288936085707345477676),(994,4612122914324513988628),(995,9076667379610442653865),(998,136349106315293),(1000,8412706206641659936900),(1029,117659019255903),(1034,1491011),(1035,12544240884268098887705),(1042,12617949221),(1047,1477237858892283912),(1054,1153027618821652637),(1059,13134824931601100324932),(1060,1787965337157812228),(1063,9076766473646993752159),(1065,15384967400829514850324),(1068,16040706225),(1071,136349240836228),(1072,17181909088),(1073,869296994543485073),(1075,14647012062339038109700),(1081,16040648878),(1096,968378385771577497),(1102,262470492037476332793191841836),(1107,92919001407633),(1112,15089914069593136472110),(1114,92919001432199),(1120,103366241099909),(1121,1720444885033271358),(1122,1540282755446382614),(1123,95118830051482),(1124,1720444882952806462),(1125,3416421),(1126,33249445004552116728627268),(1128,11363577188362450542617),(1129,15436611740),(1130,3383639),(1132,3383607),(1133,3416445),(1134,3121505),(1135,37783433354953239219109968),(1136,9076838540038198575241),(1138,130857387319462),(1139,12655038443398636167190),(1140,38388006882169101775986713),(1141,1396149973036736534),(1142,864796143829500051),(1144,3383679),(1145,68915413338628502156787877),(1146,84122774044758),(1149,11363464594523139842073),(1151,1157562001754161216),(1152,106115691282594),(1154,1860053722890649650),(1158,56826646987983072070380302455355416580),(1160,141295700901952),(1163,3416405),(1166,1720444885033402462),(1168,25692699239112873404039188),(1169,115465033918161135642271766),(1170,9445602261084499361949),(1171,1720444885033402430),(1173,14093884498192558989367),(1176,869296994543542434),(1177,11363577185613537116185),(1178,3137905),(1179,2576128490155799620174094440783916),(1180,140754200232119),(1181,12617949331),(1186,12617965749),(1187,119311306506264),(1188,3416373),(1194,945856537599066259),(1195,1071983718196240553),(1198,3514709),(1201,139102919516317),(1203,9298190461721243885704),(1204,118209446625427),(1206,869294245496037512),(1208,15237582613719651172374),(1210,118208439959606),(1213,9224480046622218576019),(1214,1711436586065633340),(1215,1391681012522254396),(1216,14020097521897922011165),(1217,136904701567129),(1219,38388007008281438160666684),(1220,1715901697953677334),(1221,314474552304843223513463930918),(1222,11437553318590417354790),(1224,106115489980583),(1229,963879734416162958),(1231,1400688211777126460),(1232,3449175),(1233,3137879),(1234,16711999704),(1235,3449161),(1236,38387896201690914952200230),(1238,14610298737421724516418),(1240,8781474434586324025489),(1242,38388006895683748747452445),(1244,9298190461723391656069),(1245,1387141674270367780),(1246,12282405028),(1250,92917859672101),(1252,120958896808083),(1253,3514711),(1255,118209647976595),(1257,1139536614974398628),(1258,12148162621),(1259,1396149973036736550),(1260,139100368961693),(1261,1139514621251829917),(1263,8191219159922732351630),(1265,2695479),(1268,103366240837765),(1269,28412966863738020437475350),(1271,1108012517093875847),(1272,124807187701924),(1274,11437553318590417379366),(1276,9335160511064878760114),(1277,12544222866021097578525),(1278,17181909223),(1279,1711437685778513980),(1280,1026926273861558336),(1281,117661570228358),(1282,9297920205609078169724),(1284,1715905546580041766),(1285,16711876662),(1287,15235195044),(1288,125906229543045),(1289,11437553318590417379350),(1290,1108016912255041711),(1291,1153027619291414685),(1292,1531279404817883156),(1293,1531279404817883218),(1294,810733700538114069),(1295,3121493),(1296,567044848352607465658708041748),(1298,1026906483659120665),(1301,1396149973036507155),(1302,27808430157955459302195208),(1303,1107986125795221654),(1304,2924873),(1306,1040435979809603759),(1310,1121515609998917656),(1311,12148162733),(1314,1153027618351849617),(1315,911155303937126173494917251076),(1317,990895284665163916),(1318,1139516821281816738),(1319,1112507869511753861),(1320,1040433780048076967),(1322,136904700829761),(1324,11363577184513824161817),(1325,1135032458745126981),(1326,139104933036225),(1327,71333560125763489279221905),(1329,990895282651799685),(1330,9224227824150620029085),(1331,1139536614974136484),(1333,105563586043929),(1335,1134992876326625305),(1337,130307430523052),(1339,1040457420286312617),(1340,1121523315170803797),(1344,136354408882380),(1347,954868680629059609),(1349,963875879883816985),(1351,118761551708253),(1352,16711876791),(1353,1711437685778587708),(1354,136353871487108),(1355,1720444884831576111),(1356,1040432131183288470),(1359,940942028867007175288410570820),(1362,120960709206212),(1363,108312969494662),(1365,114852565098902885035974693),(1369,8412683654554367066212),(1371,1139547059999326365),(1374,38387453524888386267496496),(1375,1026939476592181380),(1378,136903963369685),(1381,106115020128413),(1383,74357461319984127709347974),(1385,1040435979809603750),(1386,990904630581108881),(1387,936845491261546636),(1388,792713258406576263),(1389,16040730798),(1390,563005485268770852),(1393,812187197062818173496804802585),(1395,69822144565298025548980369),(1396,936845489248256133),(1398,8412683654553561759844),(1400,981902380739747991),(1401,140754200223897),(1402,193520556818524),(1403,8191282194922742087814),(1405,1540298698834763798),(1406,309516445619338755318233964597),(1408,855780146803818641),(1409,1139547611432943809),(1410,14496768135),(1411,14497276057),(1412,161632437460998),(1416,96768366002309),(1417,84122707042437),(1418,129757876101316),(1420,788221753742688392),(1421,100616589467780),(1422,9187519006128649724039),(1423,1121527164602982497),(1424,7822122094977765023765),(1425,130306893258909),(1427,7121298999747663904913),(1429,1477237856945774609),(1434,1387141674270367764),(1435,118758598451333),(1437,103670074941846170930438166),(1438,2435177404754204631044),(1439,136903493345433),(1440,136349911621697),(1441,8781690634858308878470),(1442,125906699329705),(1445,1950091627557437460),(1446,16711868569),(1447,2924853),(1448,2150173130585465956269840052797468),(1449,1855516035382657044),(1450,92919001432209),(1452,6247229765882061438279230744051718),(1453,16711876823),(1454,8707894651362471149736),(1455,14093884496544365289527),(1456,1950087779065298964),(1457,999917878962151559),(1458,1040457421293019305),(1459,9076838537839242788999),(1462,115457101809195093984813111),(1463,792726454291079303),(1464,1139528917520195737),(1465,869298093988085922),(1466,15385134050509878386741),(1467,11342651527),(1468,120960776315027),(1469,1040455773166313607),(1470,127008962543780),(1473,93696436884977388666396697),(1475,138554371571901),(1478,2793783),(1479,1117010369560387734),(1481,15385147558008279416877),(1483,945889557857517472536567668758),(1485,11437373172956055117849),(1487,13134550210374361849892),(1488,14093884498192760496190),(1489,14093884498193632993367),(1490,117661570228361),(1492,16577372324),(1493,1121513417351659673),(1495,15237433991081509568537),(1498,462799306899207946952516221462738133770261),(1499,136903627563161),(1501,9298190461723324547204),(1502,12987079838376689066064),(1503,1585336894333091927),(1504,32644834507279763107266628),(1506,815247201072857245),(1507,37783433354955438108090450),(1508,1531279404348096532),(1509,15385039467769401614361),(1510,117110270566547),(1511,1711436585125765173),(1512,14610393324560650289196),(1513,36266966164659857396906763469619957039424327589892),(1516,3910970977696532979718),(1517,990900232534597765),(1518,92919001432197),(1524,9076838540037124972679),(1526,7305658333200229924999),(1527,38386973832974677137874966),(1531,104465886920839),(1532,136349106315289),(1533,58337681342873122077122715),(1534,1153027620096778402),(1537,6715425574331791884309),(1546,8412526029114077519893),(1547,1139531664151879837),(1549,13134644787616005259300),(1550,1040457421158785193),(1551,792729751416569992),(1553,9335043388883439165585),(1558,93702597984902519279960070),(1560,136345952182359),(1562,115465993148859566548385839),(1563,100615448461408),(1565,1720444884831682607),(1566,999920074092650643),(1571,68915413338628502156787844),(1582,1035927981732978822),(1586,1108012517094178982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711032 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4405683990da1 0x46004826f1422 0x2b62cf839317d1 0xd720d6c42d13f1) (w 0xecc2ae429581f2 0x8b428142b98a5a 0x221c04e878886bb 0x21d204ec8691002)) (q (w 0xf5458a43998bee 0x7d429643d587b6 0x24ec36f43db90e6 0xa822fbc8c116ee) (w 0x247232bc29f1612 0x592117c8c3045e 0x17bc579467d8246 0x1de10480768da3))) (q (q (w 0x802095c2790255 0xca417a420185fa 0xbd621486e08413 0x8522a0c51f0a81) (w 0xe342594215831a 0x11ae2ce846a8967 0x1d9a2bbc3690aed 0xfd426946e186aa)) (q (w 0xd561aa83e087eb 0xc42001c3830005 0x19721c1c6a51646 0x6a433b43e18016) (w 0x13e2269c4ed183a 0x1c84374857103fa 0x7f62bc87230e02 0x23ea33bc5af03a5)))) (q (q (q (w 0x269445546a585ce 0x1e6650181ec8ecf 0x1e6e0f0896d14a1 0x2e921dac2770769) (w 0x1c5423383f90ba6 0x164413a88e51522 0x1474450479f8386 0x22ac3cf87c714ee)) (q (w 0x13c4cd47a18b36 0xfe4045823f1406 0x145dd408b90e6 0x13b40f68acf0752) (w 0x1cfc0d2831087f3 0x13b41c18b150a0a 0x8545df89108623 0x1b54036825f03c6))) (q (q (w 0x5cc42089170ea6 0x1074253817513f6 0x85644a87f30ef2 0x2c42b583ff02c1) (w 0xdcc30a808b03da 0x22842cb8b1f09da 0x6043d0851d1156 0x114c3e988b3107a)) (q (w 0x1fcc45d8895086a 0x2c42f986a08163 0x1e5413e88bb0ef2 0x11fc3b340b1842a) (w 0x41c45d843508a6 0x41c23f40b18162 0x22ac13288a0842b 0x22ec08c84350a3a))))) (q (q (q (q (w 0x22cc3f980b1002a 0x3d407586e2802b 0x46c28a8a048163 0x11ec45d40eb8fe6) (w 0x2cdc05840eb81d6 0x221c45d8479022e 0x1fcc0758877002a 0x3ae26a88e88163)) (q (w 0x1bca08cca1f0ced 0x135436643838b2e 0x11e4400847b1006 0x1fe228ac8110e0a) (w 0x1b2a011c02302f6 0x8c3af456b8c22 0x171a011c5151006 0xefe25484e7077e))) (q (q (w 0x203228ac0d90a4d 0x18461a080238046 0x12a180c3010045 0x129c43b404b87f6) (w 0x1a862c2863887f7 0x1b2e35d8709183d 0x1b6a076c0ed0d5d 0x48c09081fb03b2)) (q (w 0x1ec07687bf02be 0x207c5b688a28d5f 0x1efc4808331106e 0x10a416080b28d9b) (w 0x21431981fb0db6 0x1efc0af8089010e 0xbd416281fa8583 0x2240ad80870c66)))) (q (q (q (w 0x56e03e807b0f7e 0xb165e680ff0db5 0x218c12181b7175d 0x153441b86bb05e6) (w 0x227217ac7bf11aa 0x17241df8423040a 0xa142d789eb00b2 0x8c45081b704ce)) (q (w 0xbcc43182230486 0x226c35d82ff060e 0x1c6c16988510f7e 0x81617a86d30cb6) (w 0x81441b8b3b172d 0x116420d87d0840b 0xff410242f39342 0x1f44214863307ba))) (q (q (w 0x34c09f82f30e5e 0xb1440f80ed0ede 0x56c0b288a3099a 0x4ec03d80790582) (w 0x404576415b80fa 0x222c0ad887d040b 0x1e403e807b0582 0x137c319415b8276)) (q (w 0x72444c42c189c2 0x10a4215835f0c66 0x1efc3e885850b1e 0x240419882bf066a) (w 0x1ec3df813f02b6 0x10020adc07900fa 0x8fc0298097812e 0x3c0b3838f046e)))))) (q (q (q (q (q (w 0x51436d81250202 0x21c0ad80791392 0x5820e4c07d0582 0xb040e4813d040a) (w 0x726043807900fa 0x1dbc102c0eb103d 0x3b416288a3057f 0x4f4450888b02c2)) (q (w 0x5ec445413d898a 0x1e4179c0ed0ede 0x25e023809685eb 0x25c02983ef0141) (w 0x59c11b823f0466 0x1b6c092800f05ea 0x1f409e89c9028a 0x21f4043815b00f2))) (q (q (w 0x5ec3b7413d8392 0x21c03c82330d5e 0x12f409342f59116 0x2540228242824f) (w 0x21c0ab815103b2 0x1dbc4d8820482a3 0x2560308095008a 0x228404a82f50141)) (q (w 0x21c0a88145098a 0x222c45181c910fa 0x49c31983f107fa 0x25609e807d02b6) (w 0x227c07586550edd 0x10ac40f84c51142 0x25436d8bcd1392 0x72443e88a31116)))) (q (q (q (w 0x2aca04ac15b00f2 0x1dbc075887d0256 0x58419880ed103e 0x4ae09187bf0cfa) (w 0x18455f842b0db5 0x227c3b7847b022a 0xcc40ae881f01d6 0xb1415f40eb8f7e)) (q (w 0x21f4075815f01da 0x222c451812b0582 0x48c0a284c51142 0x1ec3df809503f6) (w 0x49c319808900f2 0x1fa204ac07d02b6 0x24040ad834704be 0x1efc03d8095106e))) (q (q (w 0x1341fa80a0812b 0x1fa2075c6db0086 0x30540bd8837040e 0x12943df80dd0d6e) (w 0x45608380351142 0x305417f82070365 0x24c1e241278f7e 0x4ec58086ba8127)) (q (w 0x1adc0698093068e 0x1ec3df8331099a 0x222c01a88a1094a 0xb0443e809510da) (w 0x207c083812700fa 0x222c160887d022a 0x25443684cd00fa 0x20da049c07b00f2))))) (q (q (q (q (w 0x222c049811582f6 0x1b6c02286ae8127 0x9a41da8087055e 0x1ec3df8331113e) (w 0x1dbc076807d0582 0x1b6a093c0790126 0x57c357812100c2 0x1dbc076807d0582)) (q (w 0xe5a095c0790126 0x18cc0fd86db0916 0x224043808502aa 0x3b403e807b0f7e) (w 0x24e03c80930ede 0x172c46282e1019d 0x4bc4288127103e 0x236c45185af099a))) (q (q (w 0x10f4010872f1342 0x1b343968917087e 0x129403d80930256 0x222c20e80351142) (w 0xb0443e809510da 0x240441b402180fa 0x1efc049812b0042 0x3ac319402180f6)) (q (w 0x59c092812110c6 0x1e403e81650cfa 0x1efc03d89010042 0x16f413c8a648127) (w 0x18cc0fd86bb0db6 0x24c0448087010a 0x1f403d87bf1202 0x4fc532409380f2)))) (q (q (q (w 0x1b6c2de812904f2 0x21c042863303f6 0x1f403d87bf0112 0x228a067c02100f2) (w 0x207c43e888b17de 0x34c36d80ff0202 0x33c0b281670242 0x8404a886d00f2)) (q (w 0x21f2067c093106e 0x3b4080876f0f72 0xfbc02980eb9116 0x8dc11980970142) (w 0x207c41b81fb0b9a 0x14e3df88a30662 0x277a04bc7b91115 0x20dc02981f501d6))) (q (q (w 0x1efc4518331103e 0x25e04b883680a7 0x207c04a886d0126 0x1ec06788a30662) (w 0x4043b7887d0f7e 0x18cc092816101da 0x21b403c807d00a6 0x33c0498021012a)) (q (w 0x25c3b7405380f6 0x3ec43e88a3103e 0x1b6c090816101da 0x1e404a886d00a6) (w 0x33c19880930042 0x2ca010c7bf00f6 0x7ec36d8431058e 0x21c04281530c66))))))) (q (q (q (q (q (q (w 0x33c01081590112 0x1efc03d807d00f2 0x23c45d0887c8043 0x27fc476871b12d2) (w 0x229c3f440538626 0x228a042c6650ede 0x125c450888b00a6 0x50c16986bb13b6)) (q (w 0x843df80870282 0xfc431940538242 0xb7c244809f0796 0x5843df81410286) (w 0x14e090802100a6 0x454049c32f0d75 0x3b4054876f1116 0x14e01087bf00a6))) (q (q (w 0x130c43680851115 0x2240b184890c66 0x276c45083090046 0x1efc090815f010e) (w 0x48401082f30286 0xf2c319408580a6 0x27c1f881430912 0x1aec043825702ca)) (q (w 0x843df8085106e 0x24da029c0530242 0x502042c8c90772 0x86010812100a6) (w 0x193c48b855f0af5 0x2b4a029c4a5087e 0x197204ac1c30306 0x5443b409781ce)))) (q (q (q (w 0x130414840a9910e 0x16bc4c340b385fe 0x3ae06287c4819f 0x1b9c150849f0649) (w 0x2cd406e8b9b05ca 0x19c420e84a504ce 0x79435586b50c26 0x17ac05440ed818a)) (q (w 0x49e11b81d0822b 0x2c82094cb050cb9 0xaba095c023143a 0x2272022c0450086) (w 0x2c43bc413d979e 0x12942558786827f 0x14141ba854e8287 0x6c40a8c4ed16fa))) (q (q (w 0x15741ff871c82a7 0x87a0aac1ef15b6 0x55e4638505043a 0x269423d817b0ec1) (w 0x56452e881282b3 0x9ec0d641598b2e 0x15740f78b5c82b7 0x1d841b8833a82bb)) (q (w 0x564316847902c3 0xc420acc81d134a 0x60e269837f07a2 0x2c5412883d70621) (w 0x5d43c181838306 0x5641b9881d09a6 0x300a0d9c81309da 0x1545d28a2d08f2))))) (q (q (q (q (w 0x7d40df838508ce 0x12942cb855d03da 0xdfc1d48363081e 0x20a440e879d09a6) (w 0x56440c89a506e6 0x11940b341c989da 0x133426a82411036 0x237c2ae81ed0e76)) (q (w 0x9442d7852f0752 0x6cc0e4882b162a 0x165c40c84a5081e 0x1e740ac8829134a) (w 0x1aea0d9c4ed103a 0x554041877d0476 0x1d043c1825f0942 0x1e743d1817902de))) (q (q (w 0x1d841ac84ed103a 0x26940d9847508f6 0x6cc0ac85f28367 0xea42ae415993fa) (w 0x2d7401881ef06fe 0x5643ed40318a06 0x72c1ab8b1c82b3 0x72631f87688367)) (q (w 0x26e41bd83d71629 0x2d620e5c4ed0cce 0x27f205bc287016e 0x76619b81d18be6) (w 0x13b42cb82b912f5 0x440a981f103de 0x8162a78b5c82a7 0x2a445b285d30ad5)))) (q (q (q (w 0x174a10ec4ed0386 0x118413f41cf839e 0x299c10fc5d10f4a 0x2b44fe8aa70a0a) (w 0x9b400389a508fe 0x13b40ec821d0022 0x2c542a2821e8467 0xea41fe86a70466)) (q (w 0x11fc0e7851703da 0x1e742cb89a513fa 0x56410e81d909da 0x11e410e85ea843f) (w 0x5640ec821f1522 0x8ce10e87e4843f 0x17544bd86670cb9 0x15740f78b5d0ba2))) (q (q (w 0x168c05684270966 0x13b4008821d08ea 0x6411940ad8b2e 0x2cfc056801103b2) (w 0x764276879d043e 0x3140f240ad82b2 0x56410e87dc843f 0x54c1d840ad815a)) (q (w 0x21cc1d48b1d1372 0x17bc00484ed0aba 0x6cc501415393fa 0x71c2ac823f0c0e) (w 0x54e4d2847502a6 0x2520d9c8f11745 0x2bc428c40958f3e 0x7c415c85950df2)))))) (q (q (q (q (q (w 0x15741d483b3040a 0x54c0088597142a 0x17bc276879d012a 0x143cc41c793fa) (w 0x94410c81b10752 0x13b42cb8b1516fa 0xaac15381668363 0x21cc1fe83ff0a2e)) (q (w 0xde410281ef0aba 0x13b43ce80110b2e 0x7c604a89fd0bde 0x1c4c1d486370ab9) (w 0x11fc0d881f11776 0x54c4d280090022 0x17bc276879d012a 0x1a9a008c1c713fa))) (q (q (w 0x73c28b81ed07fa 0x269404a81c70022 0x13b42cb879d015a 0xde4005401182b2) (w 0x4600887e68017 0x21ec04ac0190be5 0x54e01a887a815b 0x460ac821d0021)) (q (w 0x164438a84650ad5 0x70c2cb82b1055e 0x70c30d41599522 0x8fc439873b07fa) (w 0x5ec3b541b182b2 0x17cc05680191066 0x61c00485f30192 0xb340e180090b2e)))) (q (q (q (w 0x3260d88159047e 0x2c440f080430a45 0x2a640e180090192 0x8fc43987150b22) (w 0x164454c80ef02b2 0x56411f88730e2a 0x1e140b587428087 0x159c05640c98ec6)) (q (w 0x9c51f81410192 0xe84198872900d2 0x61c16f80f9029e 0x3bc16681c30012) (w 0x165c548815908ca 0x2b45888294815b 0x239402781c30012 0x70c021895704d6))) (q (q (w 0x9142b181e28087 0x1cc23881950d22 0x103c56e8369094a 0x14c423a88190a3a) (w 0x12ac103878280e7 0x206c26a840f11be 0x20ac2f985af00e6 0x14c400485970b4a)) (q (w 0x20744148011103e 0x272432e40738086 0x23cc2d940ad94c6 0x2b418186bb037e) (w 0x242f9825f0942 0x5e43a089fd0193 0x103c3c188df092e 0x165c038876102de))))) (q (q (q (q (w 0x1cc008881f0a62 0x207426a88290b5e 0x20620a7c0431056 0x207c26a814f0d0a) (w 0x20ac414881d0022 0x46450c414f8086 0x11e440c8c03094a 0x20ac0a7881b08ea)) (q (w 0x20a440e8011103e 0x1a7a039c0730086 0x53e50c8119943e 0x566298851d0d11) (w 0x1a444174187883a 0x16c1b680c10502 0x7ac40d41b18a3a 0x208c03884791032))) (q (q (w 0x61e2528186838f 0x19d418688c10019 0x2dec2c88290801b 0x5820e7c30d001a) (w 0xdc4409851d038e 0x207c2cb881d00e6 0x10e50580430022 0xe14266841b08d1)) (q (w 0x12941fb868502b2 0x586252815880e7 0x1f6a0e3c69b1745 0x46440b41eb8086) (w 0x1e2208cc5310962 0x28d20f8c787006a 0x106c20442058656 0xfdc0b084cd070a)))) (q (q (q (w 0x1d9210ec7e90d0a 0x125c46f84cd0206 0x1fd420785af0896 0x8743f18475084e) (w 0x8763f487f30a62 0x1f742f7832d08a9 0x40c13f81ef02f6 0x1d7210ec597043a)) (q (w 0x10c008821d176e 0xda429c421d83d6 0x14c4252869f02c2 0x8141a042338ede) (w 0x722102c26f128a 0x2fda11bc035042e 0x8441304269865a 0x1aec1a38a630296))) (q (q (w 0x14c0d942118012 0x107410f80c50d56 0x17aa029c5af09aa 0x11420d9c7e5042e) (w 0x16bc46f849716f2 0x14c423d880b0fea 0xf9c4864217881e 0x1c6c254849b11aa)) (q (w 0x1fd42d78a9311be 0x14c43ef87ed1016 0x87e3ae87e5081e 0x237c58d84970421) (w 0x2c9c2d7825d03ea 0x1cf440587f5065a 0x1dfc3ae800902f2 0x1f7410f82d305ce)))))))) (q (q (q (q (q (q (q (w 0x85c3ae81b102f6 0x1fcc29881eb081e 0x443f4821d0366 0x61c3f141b18086) (w 0x1f940d987f30362 0x87402180110fd2 0x2b741c181c8830f 0x8143f989bd032a)) (q (w 0x1fa40048107046e 0x6ce0bd875c8363 0x6c40d982050fb9 0x61c01180090fca) (w 0x7ac0218011043a 0x1bda008c0430fce 0x1994076404393de 0x7b2076c035002a))) (q (q (w 0xdcc5dd83a90116 0x228c276812d030f 0x10d42cb889702c2 0x222401a8015083a) (w 0x1c0ad41b18fea 0x2b3c1d485e082b7 0x6ce27688730aba 0xea439d8859068d)) (q (w 0x4b41b981c99776 0x1dea096c43509da 0x225c0d8898302f6 0x1474298814e83d7) (w 0x3ac169812d1146 0x129423c877b018a 0xdc445f8897134a 0x1fd40d881eb1086)))) (q (q (q (w 0x53e4c181b0825b 0x2b745bd819513e1 0x230449d88a3076e 0x210c48882ff168a) (w 0x8c2d288970362 0x7ae3fa8597025a 0x16940d881cf0be5 0x1fd42cb812d0046)) (q (w 0x259a096c1eb066e 0x134c60e81490056 0x52627685970b4a 0x1dec096816f0f2d) (w 0x252096c897029e 0xac021409584fa 0x78c1078a508087 0x9c4139804303be))) (q (q (w 0x8c5078293052e 0x165c038821b012a 0x1fd42d2812d10f2 0x21e456288890b2e) (w 0x133c18a4043825a 0x14145918150829f 0x1d520a8c37109da 0x1c43bd81790192)) (q (w 0x225c09688790b2e 0x5bc3cb81510363 0x1dec4fe889706e2 0x1c413e821b0086) (w 0x54609688790b2e 0x73e0df825303b5 0x1fd40a880230266 0x10c096821b0fae))))) (q (q (q (q (w 0xe3427084fe8087 0x232c46d8a9e82a3 0x111c4d241eb8a62 0x10e09688790086) (w 0x81621384750891 0x21e2108cacb0045 0x17ca10bc12d0c1a 0xcdc04a80230bb2)) (q (w 0x11ec4fe821b0086 0x22240968879134a 0x9f41744095842e 0x152c52f8082842f) (w 0x16cc12f84c30d76 0x1e5c3aa81b10c3e 0x1f5c10b816f02f2 0x1fd423d877b0bde))) (q (q (w 0x210c43c89a5112e 0x10c5be89fd012a 0xa5a021c12d0436 0x2df41ba8095970e) (w 0x23ca096c4ed0a0a 0x7bc0df85b304aa 0x1b0c2a882ec8363 0x85e00885970f3a)) (q (w 0x2cd210dc67f1219 0x6a4096421d85c2 0x87e1158b3c825b 0x8ae070838908b9) (w 0x8de24d85b10de1 0x1cd212ec5c103a1 0x15440ca85e70316 0x1dbc2768b1f0a0a)))) (q (q (q (w 0x99c2d7852f0a62 0x82a0c5c4d50022 0x5fc0cb8075049a 0xe9c49b863d0c0a) (w 0x23541f3822b06a2 0x1c6c39184ab0952 0x62c06785c911be 0x4414c8815046e)) (q (w 0x103c2d784d50ee6 0xd1c122856c80eb 0x24dc1f385530df6 0x1dcc14c88150626) (w 0xd1c39d8b1e82ff 0x15b428e82450ede 0x10c1ee85530ad2 0x9242b6418b881e))) (q (q (w 0xe9c44e863d0aaa 0x230c39887010316 0x237c24d84a902fe 0x1dcc0088299102a) (w 0x103c02185af09aa 0xf94369417f866e 0x17143b784e7163e 0xb64173817f0a62)) (q (w 0x135403a82d305ca 0xcdc20780430b5e 0x12ac103875680eb 0x16bc207853111be) (w 0xdc4021813f09aa 0x1db4305876b0eb6 0x9742c3813e82ff 0x1da40bf87630eda)))))) (q (q (q (q (q (w 0x14142eb8b8682ff 0x30740d48b4506ea 0x27f40bf876f09da 0x1d412e417f8ed2) (w 0x1da43b6860b0ed6 0x5fc01180190ef2 0x1d63b4860b0ed6 0x23c4289855116bd)) (q (w 0x27fc4c5871b036e 0x1c403a417f8b5e 0x17da0c5c59700eb 0x2c7c0da420b861a) (w 0x19240ef839110b2 0x1b7c0e28bed0942 0x8c02080d317ba 0x1d14105806d114e))) (q (q (w 0x28f40ba817d03e2 0x26944c1804310d6 0x29540c5876910ee 0x61c58f418b8022) (w 0x4f20c3c59709da 0x7f4042413d86fa 0x4f438d88f1120a 0x15542a9879d09d2)) (q (w 0x126c25481c70aa2 0x2054207851d11be 0x16bc00882670532 0x21b4042c53109aa) (w 0x10c0118871030e 0xdc443b886b10d2 0x21209ec18b1062 0x21ac1b8887710e2)))) (q (q (q (w 0x7f602180231062 0x6fc1298b6f0dbd 0xbfc311893b1182 0x20c43b48983027a) (w 0x994048413d8316 0x82e435837110ee 0x154458f81fd10d9 0x260438d88f11746)) (q (w 0x21a4021820b0046 0xdc443b813d0f0e 0x260c0c5883110d6 0x1d62cb80750ed2) (w 0x4f600881310085 0x147429c418b80ea 0x5841b485310cee 0x1294021818710fa))) (q (q (w 0x62c21a83710152 0x1d421a83710152 0x12c441e878a82c3 0x107428e8bc70302) (w 0x222c298888f0b5e 0x60602180750012 0xea40f6808b0311 0x60427683731776)) (q (w 0x10d41b880a90b2e 0x5860b0887b00ea 0x54c44a418184ba 0x62c0a9c0750302) (w 0x21f427683728303 0x60a0c3c5c102b2 0x5640c3887d09da 0x170421a8267013a))))) (q (q (q (q (w 0x27625280230022 0x184c15089c51375 0x172c38387270cd2 0x197c13385750872) (w 0x44c069809d094a 0xb840be874700da 0x27641980110046 0x6543c48ae70e8d)) (q (w 0x21f456e817502fa 0x2742e0843504ca 0x194403a81811066 0xa04ec15302c2) (w 0x27d41448003807a 0xc6c33886131426 0x1e447a403d84ce 0x48c0a0c1130282))) (q (q (w 0x1b40f084b705f6 0x12dc04c4181806a 0x2f740a08123029a 0x7144ed870300f2) (w 0x1b44538181037e 0x5d40f8817d0e8e 0xd40b088330ca2 0x10d404e80a902a6)) (q (w 0x2ed40f2409980ea 0x1cb4170891717de 0xa6440a8b6d063a 0x1d204ec4a5083a) (w 0x8ca04cc09914f2 0x1dbc3b680a98a3a 0x2645a684350292 0x340cf414180ea)))) (q (q (q (w 0x1de40be873708da 0x2645a6876d0282 0xc3c11a8c468283 0x233429785df13b6) (w 0x10642c484e90aa2 0x141c981c516f6 0x6c42f1415389e2 0x17b20b0c1bf046a)) (q (w 0x1a3c478818189ca 0x10640c1c385073a 0x4418d81bf02c2 0x10dc5ba868082c3) (w 0x22741de833f0b6e 0xc6c0b085530ac2 0xb4c4ed80430446 0xa6440a85890bbe))) (q (q (w 0x128c24b80110046 0x586297840f0932 0x276c0df81830a2d 0x3f401f8a468307) (w 0x284c4fa819d0842 0xf45ba89a70e02 0x1cb439787310ce2 0x177c2d68b5f0e6a)) (q (w 0xa6440a831b0306 0x103c1b484970ca2 0x15440c141878a3a 0x4418d85970f3a) (w 0x58627481608307 0x2d7c0c4c03d0e69 0x177c0c385ad09e6 0x5843ce81830aa2))))))) (q (q (q (q (q (q (w 0x165c29785350086 0x13c43b9801108a6 0xda4207851d02a6 0x12943bc84a70eae) (w 0x50403a8023092e 0x2d7a0a9c0990ca2 0x15a42b986fb11e2 0xfc5094161919a)) (q (w 0x2f04377838b0ce2 0x1934274868b09ee 0x5842a885530f3a 0x103c0088299102a) (w 0x114c1b481530a3a 0x128c3b981410046 0x26403a80430932 0x54e4b18774807f))) (q (q (w 0x1c3407d812102bd 0x8d411f824103ba 0x13b432889db037e 0x62411341618d8a) (w 0x150c4e985df032a 0x6fc0a984ed0636 0x54e0b084530aba 0x27d433887350301)) (q (w 0x54c1c68607036e 0xfc3b78b1f0aa2 0x1de43ab80430636 0x26403a84a5094e) (w 0x125c00881410046 0x159457e403f8eda 0x23c421c833f16be 0x1c84354876f0d06)))) (q (q (q (w 0x13a427687270e36 0x16bc18d817f13fe 0x197c13385970086 0x50401182e100ea) (w 0xa720a9c03f0022 0xe133829f0006 0x9e43d241618ce2 0x179421e417f8b76)) (q (w 0x154401e86b50e6a 0x10bc0bf8a510a26 0x2c540ca8363154e 0x442cb854313a6) (w 0x1d40a0802308a6 0x26436284ed007e 0x54c3bc804309de 0x2ac26681688303))) (q (q (w 0x1cd40d685ed015e 0x15642a8803d0eea 0x7ec289823f0482 0x1c34217817f14a2) (w 0xa642cb81950356 0x13b4011845300ea 0xc6c27780990d8a 0xf600886510086)) (q (w 0x144a003c00706fd 0x60e52881fb0aae 0x2d7c2a88b1f0ed9 0x245c39a843d0aea) (w 0x6dc4fa86690ce2 0xac0c181f518ca 0x2df41b180070e1a 0x13bc0218181007a))))) (q (q (q (q (w 0x10d42cb84ed0d8a 0x8c03a86510132 0x1de401f80110282 0xc50c400782a6) (w 0x1a643488671122e 0x1b72015c40f01fa 0xda4273868702c2 0x34c0db8490807b)) (q (w 0x10ca0a9ca1313ea 0x2340ce882f0072 0x232c2bb86951436 0x54c334866d122e) (w 0xe1401e84cd09ae 0xda428e840f0056 0x1dbc021831b08a6 0x5040118075000e))) (q (q (w 0x1db401f87730022 0x143c37f40078132 0x1a015c87310b2 0x1dba003c0991306) (w 0xdc43bc80750152 0xf600387630eda 0x1194231824102cd 0xea40f6855d0e76)) (q (w 0x13b458f83731776 0x1db421a8597007a 0x1c3b1837100ea 0x7b2003c099134a) (w 0x10dc141402b8056 0x147429881eb0f02 0x2644c18006807b 0x1d7201fc7e7000f)))) (q (q (q (w 0x15740284075800e 0x14c41b487388133 0x13dc2bc81588153 0x1f720a0c7210dd2) (w 0x27a40944153800e 0x4a608d82ff0f7a 0x1c2cb8b030fe5 0x11ec3f1415382a6)) (q (w 0x4520a9c00702a6 0x2d340038153086a 0x2d3400387e482a7 0x1f8c09e803e82b3) (w 0x54c23d8159000e 0x15640d9403f934a 0x4f600882990b2e 0x764003803f0eb9))) (q (q (w 0x26e04d8b7c807f 0x8a01fc5c1007d 0x2d343ae41538522 0xfc08a4159800e) (w 0x165c0ac8071000e 0x4840b4400780ea 0x1574120809e807f 0x484535407590b2)) (q (w 0x4c00783e0813f 0x14c40a08676801f 0x13dc375857e8027 0x101c1ef839c822b) (w 0x1420a0c6fd0d22 0x1e941ed852d03ea 0x19745dd8273075a 0x4414c83f909da)))))) (q (q (q (q (q (w 0x14743f440518b2e 0x26e276809a82b3 0x5864d28215000d 0x60601181490fcd) (w 0x26a20c1c00d0609 0x11b40c14187909e 0x13a442389f08307 0xc14186800d16f6)) (q (w 0x1c1b486911196 0x1d22006c0230a3a 0x1f9c0068b2b0306 0x20d401180070a3a) (w 0x604445886b06d2 0x188c0d385b2801b 0x60e4e7846d0cba 0x1c17b87490046))) (q (q (w 0x147408c878b0fce 0x20d4445800d112a 0x5840c0800710d6 0x306c1698824801b) (w 0x14741b488cb0152 0x8c28083048153 0x744003800d106a 0x2410387e6801b)) (q (w 0x144a0b0c023001a 0x8a045c5170116 0x24099412d825a 0x19da0c4c1cf0303) (w 0x62e2d7897d05b6 0x1ba427c84e911c1 0x15411c818b0e42 0x88c0df82530f36)))) (q (q (q (w 0x6240ca818103ea 0x4b4445851d0a62 0xdc447f80430fce 0x165c0b0878b0b4a) (w 0xcdc0088299102a 0x114c011800d111e 0x1c083845308fe 0x188c3f34161934a)) (q (w 0x11c32e41818046 0x8fc0508ae90832 0x26441a38403047a 0x1d24346825715c6) (w 0x1a440a08b2b0d92 0x10c29880a90026 0x24ec2d2818111fe 0xa6440a859705fe))) (q (q (w 0x223c19b80070022 0x147423a886b06d2 0x344d2816110f6 0x46447f40478046) (w 0x11c3c589fd0a3a 0x21ac0068337000e 0x26940b0887b08ea 0x26c04a8504808f)) (q (w 0x117c1c98051035e 0x5242f7805187f2 0x11c445886109da 0x165c0b0887b08ea) (w 0x344d280110532 0x14423f400d8046 0x41c00882990b2e 0x17bc27689a5000e))))) (q (q (q (q (w 0x4a023c02313fa 0x17bc02187f3094a 0xda400685970b4a 0x11c3f187e902b2) (w 0x11e4d287e508ea 0x4e1b4851d0025 0x60c3a24051894a 0x2560b781790f0e)) (q (w 0x29bc02180510019 0x28941b8800d000e 0x41c23f8265012a 0x8c4d2800d06e2) (w 0x29944984095800e 0x804054c901068e 0x19745bd85890b22 0x25417f893b1182))) (q (q (w 0x2694003810708fe 0x1e6a04ac0230012 0x7d4129859113de 0x24ec09982910cba) (w 0x6240d3800905fe 0x5bc3c441198b2e 0x11c04a84750232 0x8c00689a5000e)) (q (w 0x13e420686e4808f 0x71c2a8879d09d2 0x1c207851d0a62 0x654021800d0022) (w 0x289401180470312 0xdc4096811914de 0x11c229847f0046 0x344d28007020e)))) (q (q (q (w 0x1dfc059873c812b 0x1c5c189817902de 0xdc402187f309aa 0x11c06e80230012) (w 0x440038095001a 0x2560bd8006808f 0x2ce02387dd001a 0x197208cc30d0be5)) (q (w 0x2e942f983930cea 0x1564588851703c2 0x4b631181bf046a 0x4662c881190521) (w 0x8c2d28047025a 0x1e72059c0b30b2e 0x11c00680b30232 0x29ac2cb80230b4a))) (q (q (w 0x360068007008e 0x2a2a023c15b04d9 0x3413e803306e2 0xcc43d8007020e) (w 0x34003810704fa 0x13b40c28b148067 0x4662ea89fc8167 0x21640f6823b0551)) (q (w 0x118c0b4412d8aba 0x157439d81ed0482 0x165c057827b0156 0x44006827d0532) (w 0x2ae58f84ed0066 0x118c32e809f02d1 0xdc4362824108ca 0x2c2ae873b03da))))))))) (q (q (q (q (q (q (q (q (w 0x3c2a18b1502ba 0x1c2cb80ab035a 0x13b458f800d04fa 0x131c007400b8066) (w 0xfc3c5409f897e 0x1194231816d0cba 0x1cec0f6824103ba 0x20d40fd8b4310b2)) (q (w 0xdc427786c514a2 0x2427680070b2e 0x3a005c0330016 0x7bc04c403f808e) (w 0x2c01f854316ba 0x9f400882990b2e 0x13b40198475001a 0xa642cb80988017))) (q (q (w 0xfe0fa84ed0022 0x125441a809f0609 0x7b42ae8463163e 0x1c2cb842d059e) (w 0xdc42dd81f509da 0x5fa023c0330016 0x2c540d5835b085e 0x11c00785430136)) (q (w 0xcc005803f0d8a 0x2e34220400b8012 0x21ac41a80c513ea 0x2df41b1817b007f) (w 0x1b14217865d0356 0x10c30381b70836 0x144409e83710022 0x165c00381070926)))) (q (q (q (w 0x9f4019847509da 0x292a023c00b001a 0x11c0b7878513b6 0x1514004823b03f6) (w 0xfc39f83a90166 0x19740d58b7d06c6 0x6dc20d86c5085e 0xdc400880430c0e)) (q (w 0x41c2498511027a 0x11d42768597000e 0x2c006827d0066 0x11d41d480b30232) (w 0x59201fc0330016 0xfc16787a5058e 0xff41ff81fb0b76 0x181c28885450476))) (q (q (w 0x2c1d484930166 0x41c2cb84ed0012 0x2e0198475000e 0x21ac0038371150d) (w 0x19a2019c03308ea 0x212432b842107b2 0xa6440a864510ce 0x11e3108920807f)) (q (w 0x219c01f86290a4d 0xc8410183af1796 0x99c14c8815063e 0xe9204cc199018a) (w 0x36402b88eb13c6 0x18040468432813f 0x245c46587351792 0x892046c6690ce2))))) (q (q (q (q (w 0x42c32383a50d26 0x234515829f13ae 0xa6440a8099013e 0x1474023840f02de) (w 0x11c0ce8267018a 0x20dc500808d8a3a 0x5ec06282671076 0x1704005803306e2)) (q (w 0x2660088007001a 0x15d424289351875 0x14741b48bc90886 0x16d420589ac813f) (w 0x30ec1f1822510ce 0x1a54380898d1426 0x1aac358867111e2 0xa6440a809f0d6a))) (q (q (w 0x14741b48047033a 0xc6c0b68267018a 0x19bc315810e813f 0x219c01f8a1300ae) (w 0x3141338299102a 0x245c20f8bc8807f 0x102c203872d135a 0x155404f85f90bda)) (q (w 0x205416a833d075e 0x11c0cc831b0532 0xda428e8267018a 0x28ac06c864680af) (w 0x19a4123898d1426 0xfc02b8bcb077a 0xdc40ce88350636 0x223c1b4851d008e)))) (q (q (q (w 0xcc06280991116 0x341338299102a 0x2c2e080070022 0x57a005c9a50086) (w 0xbbc50940338482 0x5bc003403f8b5e 0x7a415e8c2c80af 0x190c03b8139023e)) (q (w 0x219c2fd861d0c62 0x15d420f81cd06d6 0x21ac25883c70886 0x5ac08780d501b2) (w 0xb9c05e8299102a 0x18d4315865b11b2 0x2254352866312ba 0x34133800b00ae))) (q (q (w 0x23aa03bc0070022 0x7408582a1043e 0x12c41e384430842 0x236405e8299102a) (w 0x1a94331895d0cb6 0x1c008800d04ce 0x15c44a807710d6 0x125c102401d8016)) (q (w 0x14742e786b306c6 0x198437582e70a62 0x225435286130e4e 0x4400682670016) (w 0x137c1ae4077800e 0x13b40e5852f08d6 0xb9c03b888b0b92 0x16bc3dd86130e4e)))))) (q (q (q (q (q (w 0x2254352804302a2 0x3400882670016 0x1de00e887b000e 0x7403b847510f5) (w 0x11d455f401d80ae 0x2544204057884e 0x23402140778016 0x228452d8077066e)) (q (w 0x314459801104ce 0x34003800b10ee 0x1cec01940778c1a 0x48407d83a90aba) (w 0x1b141b986e31776 0x58a019c4ed0016 0x1194231873b0eb2 0x13b41fc849308be))) (q (q (w 0x4414c85970066 0x3413e8007020e 0x2c7c30689a50016 0xce005879500ee) (w 0x24da03bc00b03a1 0x2e4c221867306ca 0xa6440a80c5094a 0x23646d891704ce)) (q (w 0x2663c38bfb02c9 0x247418984d1011a 0x19a433887350bd2 0x2fec0b4408d8b5e) (w 0x147c1d7409f8f0e 0x1294075864f05ca 0x5c433809f018a 0x11cc20d842f0cba)))) (q (q (q (w 0x34c1898321063e 0x6dc04682a113ae 0xff41ff85590a2e 0x2dec01583dd0926) (w 0x9f40838299102a 0x154400485af04ce 0x24cc5558442802f 0x252448b88db0b56)) (q (w 0x401b810f0c52 0x3141d78bd90c82 0x4009889a8003 0x16bc25280eb05ca) (w 0xc4c190831f0132 0x234069829f0542 0xff41ff85590922 0x1544004826707ba))) (q (q (w 0xae47981ce8003 0x42ae885903de 0x165c00b85090a16 0x3413e80070022) (w 0x10c4d2860d0066 0x6fc129802a8003 0x28c427c401783de 0x14c4207851d0746)) (q (w 0x10141a9402b90da 0x43c221867301b2 0x257436c8727083e 0x198c30989050c56) (w 0x3142528a590cb6 0x97c0ed81950056 0x197402a806f014a 0x99c13e810708de))))) (q (q (q (q (w 0xd0c047402b8b5e 0xe4c0158b1104be 0x10641c2846508c6 0x2c8a015c27d002e) (w 0x1fc110854b07ae 0x133457b406f8346 0x8409089a901f6 0xd1c189806f0db6)) (q (w 0x243c680a904b2 0xb4c02885910b12 0x862d7826701d6 0x197418980fb030d) (w 0x2a412c806f068e 0x71401087870d76 0x99c01581b70a1a 0x9f400b80090b5e))) (q (q (w 0x13a42c785910b12 0x88435d812a8043 0x78c02a8027021e 0x2cd2013c0090346) (w 0x9f416986bb0256 0x18ac0138901068e 0x1974334866f1292 0x11cc06980fb0542)) (q (w 0x24133827d09c2 0x9e0e281b70b1e 0x105c168814d0801 0x97c1a18931068a) (w 0x1064270802708e6 0x841d484930a96 0x165c000879d0b1e 0x5c00489a5020e)))) (q (q (q (w 0xcc008800d04fa 0x2c30680070086 0x1443f4400193fa 0xcc02180010fc6) (w 0xc428240018c1a 0x86276800d04fa 0x171c0ca8b610e4d 0x842d7852f1442)) (q (w 0x13b400882670086 0x3400380c5163e 0xb4c0e44021894a 0x2c01080eb06e6) (w 0x1c306800d0066 0x860008b1f09da 0x7b403a846315ed 0xf5407d81210792))) (q (q (w 0xdcc32e8bbb0752 0x1e1c3f186c5134a 0x183400585970042 0x1dc0008b1f09da) (w 0x2f4c4d64001803a 0x19a40a08199033a 0xf402384ad093a 0x10c28e85310026)) (q (w 0x441338299102a 0x34062800b112a 0x222c1b4888f000e 0x118c09083948043) (w 0x26c0f681a508ca 0xdcc3878bbb0752 0x1b1400489a50f16 0x13b421a800b0b2e))))))) (q (q (q (q (q (q (w 0x21aa010c7e70042 0x162a010c0210c1a 0x9e18d82e1018a 0x10c013860b10d5) (w 0x22540038011106a 0x4010800d0016 0x25443d4001803a 0x43f240218002)) (q (w 0x1c0c22389c8804f 0x15640e282510d76 0x4b423f808b0752 0x41c2cb89a506e6) (w 0x13b43db800b000e 0x743c4887b163e 0x9c00080211066 0xc4c50485c68043))) (q (q (w 0x1aec06485fd092e 0x9f43f289fd002e 0x20cc2d785310f6e 0x3400e878902f6) (w 0x2c44380430022 0x5e43a3802110fa 0x9e000800710f6 0x76c1b084af0369)) (q (w 0x97c04584a11622 0x5ec419827d0b2e 0x84006801d0f12 0x1c43d81790e8e) (w 0x1f9401381b70002 0x8a432940018002 0xeac5e785690ae2 0x19b44a488db0e02)))) (q (q (q (w 0x10a00ec5310cd2 0x860008521038e 0x55452883ff0cf9 0x22c09683130c2a) (w 0x1d3c0c785a504be 0x2c7c02187911076 0x223c0b7817b02f2 0x165c44d87ed09da)) (q (w 0x114c00580070022 0x268415b40278002 0x1cbc1be849b113a 0x1b4c27383bf063e) (w 0x63c1908ba30e36 0x20542d7840d09aa 0x1544021840f0532 0x440068027163e))) (q (q (w 0x17f2013c0070002 0x5c0c786bb0626 0x1e3441b874b0086 0x5ec0bc80270fd2) (w 0x44006827d02de 0x9e00380010012 0x2e0c01f8561133d 0x16bc06e82e10bfe)) (q (w 0xc6013888a8057 0x1aec3ac81570105 0x10ac4a486a50f16 0x6fc150865d0cd2) (w 0x11fc04581b7038a 0xa642cb89a506e6 0x34133827d020e 0x406e84530016))))) (q (q (q (q (w 0x13b40048011000e 0xac02140338fce 0xc4019802b906a 0x40068011004e) (w 0x6dc4c44027800e 0x5c0218c651526 0x9f42cb8a55106a 0x406e800d04ce)) (q (w 0x9c2788011000e 0x741b381928063 0x1742088b2b021e 0x19dc24b80c90e92) (w 0x236c34a862b1396 0xa84334866d0cde 0x5c0218c65036e 0xb9c41a878b13fa))) (q (q (w 0x165c447803105c2 0x99c13e8299102a 0x4406e800b001a 0x147427880070002) (w 0x2140214017804e 0x342078021003b 0x8628e85310002 0x85a00bc027002e)) (q (w 0x5c3f3840f1016 0x14c40008453000e 0x3200bc0270a3a 0x1fb40138001003a) (w 0xe241e0401d8fce 0x19dc1908bd9113a 0x2e6c15083ab179e 0x184c1f386970e46)))) (q (q (q (w 0x1bb437584230ce2 0x13dc08a86ef0dca 0x3741338299102a 0xc62d7851d0a62) (w 0x1f0438087351869 0x2e6c38b866d0ce2 0x2a412c83470626 0xb9c17282d90f16)) (q (w 0x37414c881505a6 0xce2d7888f0012 0x26ec211819909b9 0xf9c48282ad1736) (w 0x1c9c38d86710c26 0xd9c1b680331526 0x205402185af0062 0x3400882670532))) (q (q (w 0x147429880070002 0x5c27485910b12 0x9c00e8021111e 0x1c00880210056) (w 0x5e013800d0002 0x15640e286bb0159 0x22c3ca8753092e 0x5bc0bc8bbd025a)) (q (w 0x10420688410da6 0x13b458f87f30086 0x4406e800d0b2e 0x1c00084530012) (w 0x2c00b8895081e 0x1d4c24b80c8803b 0x5bc0bc8bbd0f2a 0x10c20686d313fa)))))) (q (q (q (q (q (w 0x1c008800d04fa 0x2c00b8895081e 0x5c3f9801d0002 0xbfc01140018016) (w 0x2e00087ea800f 0xbfc138832914c9 0x16c060810e801b 0xddc31d82628023)) (q (w 0x14ec03c8aa50e32 0x761398022802f 0x862aa8a970add 0x8a013c1a10045) (w 0xa4c011402b851e 0xce17880228063 0x8a01ec2fd0045 0x69c011403f852e))) (q (q (w 0x11e13780228087 0x8a02ac2710045 0xc34011405b8352 0x1be31c802280bb) (w 0x8a03ac3090045 0x28fc0114077841a 0x20e222802280ff 0x8a042ca2f0045)) (q (w 0x283c011408b93e2 0x23e4e78022811b 0x8a04ac9450045 0x132401140998d5a) (w 0x27e16480228137 0x8a052c7a90045 0x1cac01140a98f5a 0x2be5d580228157)))) (q (q (q (w 0x8a059c1d70045 0x24ec01140bd85d6 0x35660b80228193 0x8a06ccbc50045) (w 0x276401140eb9752 0x42e280802281f7 0x8a08ac6750045 0x9f400c411993aa)) (q (w 0x47e35f80228033 0x8a058c0b10045 0x1a84011412b827e 0x4a60948022825b) (w 0x8a099c71f0045 0x4437400d801a 0xd443f402390ea 0x23428341398046))) (q (q (w 0x121c1cd845c827b 0x5209fc8f111aa 0x9d41594015806a 0x443f403583f6) (w 0x248a0a4c8850283 0xfa0a6c8d511e2 0x13544914151970e 0xdf20aac8f111aa)) (q (w 0x16bc30983170e4e 0x18407a811282af 0xe062800280c3 0x3204ec09d0029) (w 0x5f402f400d8b76 0xe405d85fb0c32 0x566207882f073a 0x94c005c00b0fe1))))) (q (q (q (q (w 0x576021803e82b7 0x4e20b0c0191151 0xfc40fc41398002 0x49409084e310be) (w 0x2a092c15f02ce 0x29cc2ee416596aa 0x79c0a341698bb6 0x23c415289d6828f)) (q (w 0x520b5c32111b2 0x2a4005417f8262 0x6060d2800a8153 0x2a0c1ca8f0b95) (w 0xfec3ca41858386 0x1b400541438286 0x61e180815280db 0x2a0c4c1e30015))) (q (q (w 0x11e4449418b82ba 0x2a0c9c149160e 0x19400541a1804e 0x6960e2800a80cb) (w 0x61a0d3c05b0015 0x27c05241a9803a 0x125c2f88143000e 0x197407a88b4813f)) (q (w 0x2960d4830102ba 0x2cc44c807310dd 0x1ce2cc84790002 0x21d445e8013113d) (w 0x5240c980b300e6 0x2ff42dc861080e7 0x2d342f880e503be 0x170403980ab00b6)))) (q (q (q (w 0x2c202dc1490012 0x16e0a4805b014a 0x21d425380d50f25 0x1ce24b80b30da2) (w 0x27c0a184790251 0x2cc0a4805b00e6 0x2a02dc00b0326 0x16340a94073837e)) (q (w 0x24c400e85be813f 0x2ddc4808b730cba 0x63404f802702ba 0x2a00ec00b007e) (w 0xf4480834f1262 0x9e00e80090066 0x2ddc08b8b37012d 0x197402181e28067))) (q (q (w 0x24201ec0e70222 0x103c32e86f50156 0xcc01e811300d6 0x135400580b316ee) (w 0xb4c02d84530b5e 0xd1418080b1000e 0x22b200ec01d004e 0x2cc07940278002)) (q (w 0x2c013805b08a6 0x4446401d803a 0x74449801d0067 0xf605e800a803b) (w 0x2ef436988d501c5 0x2ec06684bb081e 0x107408384d509d6 0x400e88ad094a)))))))) (q (q (q (q (q (w 0x4c445640438066 0x10e01980430002 0x10c02dcb4d0291 0x10c00a805a8087) (w 0x16e00088aa8087 0x1c2021c0430045 0x45c073870b149e 0x1c623d8001160a)) (q (w 0x77c00540438086 0x23c030885e8123 0x29a030c0f11626 0x132c4754097803e) (w 0x11403f8330814b 0x5c43c54045808e 0x21406c85670e92 0x44c033802901d6))) (q (q (w 0x19e07781070ca2 0x4b402289550e1d 0x21608386510226 0x1d22037c59b00dd) (w 0x2143c5817102ca 0x2a033c0ef00ce 0x5f40ba829909f6 0x21c092408580ce)) (q (w 0x2643a880450666 0x41c328804708ee 0x1bc08b811302fa 0x11604280ef00ce) (w 0x1143a88061171d 0x19c0be806f010a 0x5ec3a4404581de 0x5f43b640618e6e)))) (q (q (q (w 0x1bc449406782ee 0x5ec0378776810b 0xac2037c045010a 0xcc403a80291632) (w 0x1fc0a9803100f2 0x1ddc38680298b36 0x30da018c0470ca2 0x5ec3dd88930052)) (q (w 0x1bc07f80f90062 0x114023806700c2 0xc60e0800a8053 0x1be3c9816d0eed) (w 0x1bc03fc0010ee1 0x1e3a042c0450052 0x1bc000808502da 0x822014c0450052))) (q (q (w 0x13845b1404584f2 0x186033806080df 0x1232029c0530029 0xb8408c40678322) (w 0x29e03c84b8810b 0x2a055c2590015 0x68c00540b384b6 0x2f612f800a8177)) (q (w 0x2a06ac2550015 0x1a4005406b80d6 0x18e031800a80d3 0x2a06cc1bb0015) (w 0x6ac00540e3837a 0x39e0ea800a81cb 0x145a005c1db0015 0x1aea079c59f030a))))) (q (q (q (q (w 0x25d4157834701b2 0x3d614c8103065a 0x304087801b0511 0x2e432c86028037) (w 0x1dc402188388173 0xc1c41f40c18002 0x3e60b9817d0f26 0xc9c501804f0615)) (q (w 0x35456b404f81e6 0x3fe2d7818281e7 0xad4189859107d5 0x6141f480d3055e) (w 0x43e47888d50b3e 0x39627680e50209 0x242057c1a7015d 0x116a082c18918ba))) (q (q (w 0xcc4494111830a 0x4660318ad8822f 0x60403d80b30441 0x15140c08504824b) (w 0x194035865c8253 0x84c10c8188825b 0x2fe05f83a68263 0x18920a1c43b02b1)) (q (w 0x1b408d415983fe 0x5c6096811282bb 0x1a432e417781ee 0x4962a281248307) (w 0x10520c6c0bd068d 0x28c28d8221079a 0xf4c0a8407b80f6 0x13b40d385050a0e)))) (q (q (w 0xae02a802a8147 0x141c1e9811f007d 0x47e27681a70a0a 0x694031810117d9) (w 0x18c0c141518726 0x197403e81188307 0x2b200bc017001e 0x8b4552411982a2)) (w 0x64e2a482208323 0x1684159827702ed 0x14845af839e82ef 0x1a38a4a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,93694924242954495960981525),(3,106115556941876),(4,163),(5,11812520100),(6,1139516821147459636),(7,14631420108),(8,1261037034399776773),(9,572025878931538005),(10,8322211925),(11,539806844750470899865226461329),(12,1139537709519003701),(13,93097618525725993520513029),(14,12953264180),(16,115465993148859566279753775),(17,1736788),(18,15385039450175134900229),(19,2039934),(20,12281454644),(21,103366643712052),(22,1720506457818898526),(24,12282290311),(25,2039904),(26,74355948493302104738513046),(30,9076667382909312974900),(31,12617809972),(32,38386973832963681350492182),(33,16711688345),(34,139101174456467),(35,12282388532),(37,14362927247),(39,571996610354788224737847115938),(40,572025878931578965),(41,4685909891720541544473),(42,12550823988),(43,1121521665970970756),(44,1720444882952609847),(45,16913473660),(46,139100905775156),(48,10201727041),(49,9731907719),(50,10268778631),(51,9076667379610174193814),(52,9731907717),(53,10268778629),(54,10268844169),(55,118761685901447),(56,16711852185),(57,15503581351),(58,851275997957562420),(59,1153060604707446836),(61,56826007555014422999212168),(63,16711352344),(65,1139514621251829812),(66,97864924012605),(69,124807187562548),(70,15235055668),(71,118208037281844),(72,11141415048),(73,869299744127860893),(74,12617965620),(75,25388807397082652425232390),(76,801736402056486964),(77,1153027618351751220),(78,38386973832974677137874972),(79,16845865012),(81,138553969123380),(82,38387896201690914952224790),(83,66801010639403517983391877),(84,15369429044),(85,12953460909),(86,990895282651799686),(87,1121522215592075316),(88,138548733771828),(89,11879686289),(90,8117454704924431720592),(91,6247229765882061438279230744109062),(92,1002834193910409017964586123268),(93,11611185285),(94,12953460881),(95,262470492037476332793661702193),(96,16710631448),(97,1751947539282190342),(99,202317321011297),(100,12617670708),(103,4686036004055584063548),(104,25388475337673277540712452),(106,11879702673),(107,1540282755445891091),(108,12282355879),(111,14647106643980540108804),(113,11745419399),(114,127008962683013),(115,11208532105),(116,74962477438447873416175748),(117,16577232948),(118,3579060210200169848857),(121,114360954527884),(122,968380035039101085),(124,1139547057850949649),(125,139099228053556),(126,1477236208819634246),(127,114855922816211791998066748),(130,1035927980860309638),(132,9445602261083559796881),(133,139102516387892),(134,103366643654796),(135,15238051037011849756759),(136,127006546518169),(138,139098758209588),(139,96),(140,8523386672181952094353),(143,127008962519092),(146,9335083928977405091985),(147,1035932929870848134),(148,139103590695085),(149,138546787024920),(150,10268852361),(152,15906218120),(153,11007057972),(156,139104932774100),(158,125907236061236),(159,124830113842981351662739478),(160,16711860310),(161,446467747331840482063923276087992221081604),(163,8744783632612264747162),(164,1753174),(166,15237582622516214161430),(167,1540284404982276118),(168,127008022601863),(169,12617924660),(170,15237582622516415488022),(171,51344007512730298545539453113579569205),(172,1657381842846195757),(173,12953460911),(174,14496768145),(176,1139547055367839797),(178,10268885137),(180,9445872513899270996140),(181,15237582629110666403887),(184,10268885138),(187,968378385771470998),(191,572010484829167671),(192,15369347237),(193,9799082121),(194,15503646887),(195,139101174382644),(196,11812503688),(197,12617556020),(198,106115624304785),(199,38388006895679900456771609),(200,8449599697538193727694),(201,76472122102469014796402828),(205,107598382910851810972770309),(207,85772108308545),(208,11611185204),(209,1720444883825246273),(210,15503515783),(211,15369281588),(220,262473815845506916287219277830),(233,1711436586065633372),(249,549703715124060718527916753041),(251,314465182133603519358027825172),(253,102266259734690),(264,106113879220276),(266,119311374647321),(269,56826646987983072070371289755791048708),(270,11363757335096324431892),(279,1720444885033271343),(283,4612122919274396909628),(295,1139529467276009619),(308,106115154362503),(333,9445872497404247556253),(337,7637807827212045525128),(349,307041168638461097597651427356),(353,855787845599805582),(357,16712130614),(366,16644571161),(367,105016045478050),(369,1711436586065338413),(380,136352327540761),(384,139101174472756),(396,837764099563724943),(403,869299743725289634),(408,105015642783906),(412,1540300897656692758),(424,1540282755446136851),(426,881516675039932465394288345092),(430,8707894651365021622478),(439,990895282651816076),(448,125358017388676),(460,139104865665236),(471,1783483730447679532),(477,126454307422305),(481,59152755433121046056936128967443071012),(487,927838289993515144),(499,227057674674255),(502,128452427041132916653998094),(514,1585336894333091919),(521,16644866153),(524,130857387475110),(550,1026939476591927461),(565,8523395679932774629508),(574,9335178526562497036445),(579,15237433991081509568534),(602,34897455101275552120306189277820489666574837825580),(650,1261038133911388167),(653,932341889620869256),(660,77380587539282836839481501),(661,14429659272),(665,16643530777),(670,17181909046),(671,11363757328497979400217),(672,37480722248663321169739820),(675,37782326446705681499455508),(685,16040902862),(704,1040432131183263807),(705,123314344747336099095494722),(723,9150148057246965604377),(725,762659319474357768217977626628),(737,29319919527918515348176916),(765,1769950938648330244),(768,1720444883154100286),(772,32038895686787773938122796),(775,136903627808861),(777,3547445),(789,3514649),(791,3219739),(800,3252517),(803,2435177404754204606468),(805,32946955232168386186657838),(809,1819512527466643500),(814,9798992004),(821,3137847),(824,3547447),(827,1711437685778587740),(829,138003474981060),(842,3481929),(846,124826092304153396034289690),(849,15386372553602752987186),(861,869298643609600157),(867,1135044009725173952),(869,544751954929962656136533475464),(871,136349710737540),(876,3514721),(880,14648255077280829849604),(885,3481957),(896,3481969),(904,136354073264332),(907,38388006882169101574660118),(908,1031445275377049733),(921,990909030103433240),(986,9445872501804106219677),(992,2576128491667288936085707345477676),(998,136349106315293),(1034,1491011),(1047,1477237858892283912),(1065,15384967400829514850324),(1068,16040706225),(1096,968378385771577497),(1112,15089914069593136472110),(1121,1720444885033271358),(1124,1720444882952806462),(1125,3416421),(1128,11363577188362450542617),(1129,15436611740),(1130,3383639),(1133,3416445),(1134,3121505),(1139,12655038443398636167190),(1144,3383679),(1152,106115691282594),(1163,3416405),(1166,1720444885033402462),(1170,9445602261084499361949),(1171,1720444885033402430),(1173,14093884498192558989367),(1177,11363577185613537116185),(1178,3137905),(1179,2576128490155799620174094440783916),(1180,140754200232119),(1187,119311306506264),(1188,3416373),(1198,3514709),(1201,139102919516317),(1208,15237582613719651172374),(1214,1711436586065633340),(1215,1391681012522254396),(1216,14020097521897922011165),(1229,963879734416162958),(1232,3449175),(1233,3137879),(1242,38388006895683748747452445),(1245,1387141674270367780),(1252,120958896808083),(1253,3514711),(1261,1139514621251829917),(1269,28412966863738020437475350),(1291,1153027619291414685),(1292,1531279404817883156),(1314,1153027618351849617),(1318,1139516821281816738),(1326,139104933036225),(1329,990895282651799685),(1331,1139536614974136484),(1344,136354408882380),(1352,16711876791),(1353,1711437685778587708),(1354,136353871487108),(1362,120960709206212),(1371,1139547059999326365),(1374,38387453524888386267496496),(1378,136903963369685),(1386,990904630581108881),(1402,193520556818524),(1405,1540298698834763798),(1409,1139547611432943809),(1411,14497276057),(1434,1387141674270367764),(1440,136349911621697),(1445,1950091627557437460),(1446,16711868569),(1447,2924853),(1448,2150173130585465956269840052797468),(1449,1855516035382657044),(1453,16711876823),(1459,9076838537839242788999),(1462,115457101809195093984813111),(1464,1139528917520195737),(1465,869298093988085922),(1475,138554371571901),(1485,11437373172956055117849),(1487,13134550210374361849892),(1503,1585336894333091927),(1510,117110270566547),(1512,14610393324560650289196),(1516,3910970977696532979718),(1517,990900232534597765),(1526,7305658333200229924999),(1532,136349106315289),(1551,792729751416569992),(1553,9335043388883439165585),(1560,136345952182359),(1566,999920074092650643),(1586,1108012517094178982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2711032 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x14ac0a281210259 0x56c08180668353 0x36452640678156 0x241968891068e) (w 0xa1c15d82888357 0x6be01388bc835b 0x214c14684f50a81 0xcf412582470ad2)) (q (w 0x1cc455e86130e02 0x18042a987350e5a 0x155445841b1881e 0x160c05f8abd03ee) (w 0x139425184990362 0x1d3423c815c817f 0x5f40aec0010ee2 0x276c29487b48363))) (q (q (w 0x1ddc2fa81770666 0x125c0bd81030362 0x68a081c009066e 0x1d82063c0c7126a) (w 0x2d2c39a4177969a 0x99c05f805905aa 0x1a540a140bf89ca 0x2fc00180cd0cda)) (q (w 0x2fe0bb88268007 0x114c0bd88150006 0xc18d80be8007 0x114c0d780c702f6) (w 0x14a2001c1030b82 0xf3a05fc0090bea 0x9043a8877700da 0x5f40bd838d046a)))) (q (q (q (w 0x2fc03985170a26 0x104c45484ed0b3a 0xe0018337092e 0x57205fcb4d0ee1) (w 0xe001817d02f6 0x21d45b8817b0eed 0xc01140c78006 0xe24b80c7158a)) (q (w 0x129c3c740c79682 0x31c00180230002 0xe24b80c7158a 0x5ec21384530e65) (w 0x125c45d84a510ea 0xcdc36340c78006 0x3342528022819b 0x31c02d8003018e))) (q (q (w 0xcc401a40038006 0xc01940358012 0x3361878124818f 0x40e00481ef1845) (w 0xe00180c71125 0x2c0c063c0011071 0x4962cc800308ea 0xa6a0a1c0d5183d)) (q (w 0x8c253878f0012 0x31c2f78001092e 0x44468003024a 0x22ac252886e818f) (w 0x6240318126824b 0xb4c0ca818d0016 0x2e05e88d11266 0x183c44680010249))))) (q (q (q (q (w 0x1972031c001018e 0xa8c00b40c78e32 0x2f40c181031202 0x2418389c912c6) (w 0x224c24b810117f2 0x19745ed8aa4802f 0x125c18389c9002e 0x224a00bc003107e)) (q (w 0x49e3c9810182de 0x5c0aec16f0f25 0x5e03188930eee 0x1d4406680bd16e5) (w 0xc41f830702f2 0x21d425387930eee 0x240318893002e 0x48c0a385de819b))) (q (q (w 0x1f41b741478b76 0x15641e787110306 0x21c45480730486 0x40c480814703f6) (w 0x129c3c98307092e 0x20fc3a880bd1126 0x1e4c4b181790012 0x21d44498003094e)) (q (w 0x18c00b8777019a 0x27240498162802f 0x3940638a950242 0x24213859d16ce) (w 0x138426f819080fb 0x20fc24b88a900fa 0x1e4c25288750006 0x23c4016407d8956)))) (q (q (q (w 0x21c039871b0486 0xb4c35d80931526 0x2405e8151015a 0x1d4403e889f1152) (w 0xc41f849702f2 0x22ec27284ab0f26 0x18c44980170eee 0x1e403486ca802f)) (q (w 0x22f2016c00914c6 0x16aa00bc063002e 0x2ac19340638c82 0x1cca03ec009124a) (w 0x41c2298875084e 0x1e4c18381a88127 0x224c24b8093094e 0x22ec00b8003107e))) (q (q (w 0x251c58380168127 0x224c04984a510ea 0x30400b810708a6 0xe0018017020e) (w 0x1d4200bc1270eed 0xc1c45481790232 0x146a049c893098a 0x2a54056c07900d2)) (q (w 0x22605e808902ce 0x1a41e781230631 0x2f42358089028a 0x2322034c0091202) (w 0x5ac30988f1035a 0x139c2ba86dd0da6 0x1a2044c2670b86 0x120c0bc87510206)))))) (q (q (q (q (q (w 0x22426688a9060e 0x24c43a80c5081e 0x5c09785c10eee 0xc4578893066e) (w 0x1d4405e80ac80d3 0x1a42358ab702f2 0x103c04484cd0906 0x4bc19b88af0006)) (q (w 0x21d406288930b82 0x22a43bb80170126 0xd2034c8bd0012 0x3d201ac0ab02b6) (w 0x209c033c5a100ce 0x1d42034c01700d2 0x5c2f88179148a 0x243bb889300d2))) (q (q (w 0x1a64bf8b34802f 0x22616c82e5075d 0x5e00b82dd0eed 0x110c044836b00c5) (w 0x189c4a4891702d6 0x16bc06280690c52 0x110c1b580b880c7 0x198c0b5895d0ca6)) (q (w 0x7ea049c0c50cb6 0x2448040ad8012 0x31e0048a168173 0x1d2066c00913b5) (w 0x2435d40758012 0x40e0048a4c81eb 0x262041c0090105 0x245b940998012)))) (q (q (q (w 0x4860048c228233 0x7ca084c0090211 0x2416f41238012 0x26e004809a824f) (w 0xf2027c009009d 0x251c58340098012 0x41c2298875007b 0x6040c44145802e)) (q (w 0xa8c1e741478232 0x51c081832f010e 0x1d4403680bd01e2 0x224c3c9801702e6) (w 0x3dc01a81aa828f 0x20fa01ac0170b42 0x30c30b40f7828e 0xe601c819d00be))) (q (q (w 0x15cc16b80210c95 0xe45cf828b09fa 0x139c0b9840509a2 0x5c083885d08a6) (w 0x23c435a861304ce 0x1b5438086eb0d56 0x20bc20780fd122e 0xc50c86b10d2a)) (q (w 0x227c1b484130196 0xd441380f7117a 0x224c41f8793028a 0x41c229803c8043) (w 0x62201cc017006b 0xc1738547032a 0x2f400b806d0196 0x224c45d81730ea2))))) (q (q (q (q (w 0x1e4c41f803910ea 0x864498b410042 0x3d401cc0b90695 0xf6063815b0156) (w 0x4b4295405f8be2 0x1c441c68473085e 0x5c454859d1502 0x30c26381a88187)) (q (w 0x8441f830712c6 0x8441f805f002e 0x2b2010c01701e2 0x17e0a180cd021a) (w 0x33405980bb00f5 0x17e03c814300be 0x5c036817d0ea1 0x1e4089801680f3))) (q (q (w 0x5c07888930042 0x20e42cc8a5c802f 0x2ac01c40218002 0x20e418385ef018e) (w 0x40bd87708073 0x4446801700f3 0x8600b8021002e 0x5c03dc0010775)) (q (w 0xb6417280928167 0x18c03485150016 0x5e43a680671042 0x229445580510b5e) (w 0x1dc406280011072 0x423a886f10aa 0x1e400b80030166 0x44468021002e)))) (q (q (q (w 0x5c00088ad002e 0x5c5a6801716b6 0x60c21580fe8007 0x15640a683cf0e36) (w 0x1cc04382430aa2 0x2f41a682d301ea 0x1c5c18981790ea2 0x14c43a84d501ba)) (q (w 0x2e00188851152 0x209c00bc10917f1 0x17c425587930016 0x120445480191176) (w 0x1ddc0018885117a 0x6609d81228017 0x144c0f78559009d 0x13b42cf818518ca))) (q (q (w 0x20fc00588928043 0x2e6c33589268017 0x22140b088ba809f 0x5b45a840538006) (w 0x12a4449406382f6 0x18c24d889280cf 0x1ddc457885d00ce 0x1ddc2d3800b00a6)) (q (w 0x2da031c00b00a6 0x117422b803b0afa 0x21741c3840707da 0xb8c4be8003110a) (w 0x1cbc39888db1342 0x136c0ab891d0e5a 0xb842d780630aa6 0x22bc42e800b00a6))))))) (q (q (q (q (q (q (w 0xc44288bd0eee 0xee01088268017 0x8441380dd027d 0x224a031c8bd110a) (w 0x19e39286d9177e 0x22f402985af0b96 0x1a600188850016 0x1f0449b8555009d)) (q (w 0x13e17282d909b6 0x22437089a31239 0x24dc19080110aa6 0x13c03180a50c4e) (w 0x2174010882701ba 0x22f42d78885115e 0xb9400188a9107e 0x1a40298777113e))) (q (q (w 0xf9c38084b48023 0x74c38d872311e2 0x2174008851d0a62 0x16bc0058885115e) (w 0xb9416c8003117a 0x171a008c05300d2 0x22f42d7853700ce 0x14c0058003110a)) (q (w 0x65c29f40118022 0x19e431785fb023a 0x37406d83230c12 0x35c461822f057a) (w 0x2354478869d0672 0x2174393871b0c26 0x108c26c85af115e 0x222027c003110a)))) (q (q (q (w 0xce419086b90d46 0x16bc13380dd014a 0x227c01d842309b2 0x22bc02786770b96) (w 0x14c2d7800b0eee 0x4445e88a9107e 0x1dda005c003110a 0x2e00580118a66)) (q (w 0x18ac4e5801b0435 0x6e334866f1292 0x197201dc0f5068d 0x1cc0d280ad008a) (w 0x394276841914ce 0x227c0ce8354808b 0x22144578195008a 0x44a027c0030732))) (q (q (w 0x11420c86cf01ce 0x104c1e1404581ca 0x4fc5a94053913e 0x221445e88a904ce) (w 0x3e405a40638006 0x10ac3a8844f0f26 0x4b40368497026a 0x4a43698113177e)) (q (w 0x394276813f0d9e 0x22a445d83990016 0x26ea033c003110a 0x2f640ce819b169e) (w 0x155432585790c8e 0xce422c835100b2 0x2354478814d090e 0xc7c5ec89ea80d3))))) (q (q (q (q (w 0x34447384250642 0x7c0cc813506aa 0x1b4c3728285177e 0x227c20980690cb6) (w 0xe1c1c4806300ce 0x5408388af10ba 0x221445e800b1862 0x6e200fc2670006)) (q (w 0x104c1d18285006e 0xa841438067113e 0x184c34a8321063e 0x1b0435e88e70ce2) (w 0x22bc133801f08ba 0x221445e8c31081e 0x444413401f8006 0x7e454800b003e))) (q (q (w 0x20fa01bc04b1335 0x237457a401f803e 0x1e4a025c4ab1302 0x13542f8804b007a) (w 0xf600188850b82 0x22f2025c0ab0159 0x20fc00f803d807a 0x235457d85ca803f)) (q (w 0x2bd436a86d311b6 0xd3c0ad810280c7 0x123c1ae40678696 0x9042ac816702be) (w 0x1a627681030bae 0x21641ff83fd02cd 0x1140338069068e 0x13b409480b9006e)))) (q (q (q (w 0x2f43e640378732 0x1e4c0b287cc80cf 0x5c2034c00b01a6 0x1a418384c51392) (w 0x22ec1cc80d30016 0xf400f883f0006 0x19ec23e401f907e 0xbe0a580e5005e)) (q (w 0x2c4e486cf02e1 0x4dc3c98069805e 0x21d400f82d3092e 0xc44288a902fe) (w 0x1140294079917a 0x15442bc8385009e 0x53c22c845d0642 0x2c42e897102aa))) (q (q (w 0xf9c454817f10ea 0x221447884d500b2 0x2f42022c8d50006 0xc4c01285ed01be) (w 0x19c0b283470ea2 0xb4c457885d0f26 0x56444f84d500b2 0x11406980370826)) (q (w 0x1b4c47886d51196 0x103c005883f1152 0x2efc36b8701003e 0xc44288bd00f2) (w 0x942628068804b 0x5fc43a801f05a6 0x22f400188851152 0x9401e88ba804b)))))) (q (q (q (q (q (w 0x16340744025907e 0x6141cc847d005e 0x1f41a5402f8b3e 0x4dc3c9802f0be2) (w 0x43c3698bbf092e 0x135416988a90042 0x944138885117a 0xc00f883f0016)) (q (w 0x2fb461e865c803f 0x2841e783ef07e2 0x1b402f80d500e6 0x1e4c2628121010e) (w 0x22a4069875102ea 0x22f4005804102fa 0xc44288bb0732 0x38404b4021803e))) (q (q (w 0x184c020821d050a 0x2db44da8735013a 0x99c18d802105c2 0x135400f800b020e) (w 0x860018885117a 0x1d4403680ef0225 0x209c00f800b02fa 0xcc005c8930042)) (q (w 0x45c03d800a803f 0x8402188d28043 0x21fa010c00b0002 0x9600580010006) (w 0x8400080391155 0x4b408d402f8016 0x5ec3b8847b049e 0x84000888d1156)))) (q (q (q (w 0x21da017c02f0016 0xce0a080150272 0xbe01780030016 0xfcc1fe801901e5) (w 0xa840db82430ab6 0x8dc03184a90036 0x63401d82d3010e 0x5e4189874d017a)) (q (w 0x215413380dd031e 0x6620784d5114a 0x2f3432e803104d1 0xb40c180a68037) (w 0x5e43a6402d817a 0x20845e6801b005a 0x444688390032 0xbc01280210016))) (q (q (w 0x7c0bd800b004e 0x403887708033 0x6600c800b0037 0x21bc0768a911041) (w 0x11fc0058001111a 0x9400c8003020e 0x14f200fc00b0182 0x22b419b809d0be6)) (q (w 0x4bc005800110de 0x7c00c85c10042 0xc0a48117005e 0x2e0ad804a8007) (w 0x2d0200cc003015d 0x224c00181a701f6 0x30441f40198032 0x41c00e80b10032))))) (q (q (q (q (w 0x20fc00880198006 0x7e0d3803e8023 0x22ec00880030602 0x1fa010c05b0023) (w 0x1e3a00cc0110032 0x42c446802582de 0x8400880190002 0x22c28240118006)) (q (w 0x8600182108033 0x2342828375170d 0xc00885c1027a 0x4600181a7007e) (w 0x9e32e806b0209 0x38c041802b0159 0x1940c4809100ee 0x1cc041402b8006))) (q (q (w 0x9c035818b0122 0xc099802b0cba 0xcdc2fa81a70256 0x28c454402b8006) (w 0x1ddc001802b0b82 0x1ddc00e883e8057 0x62015c0030056 0x69c0c4820f0262)) (q (w 0xc00640198006 0xae17c802a801b 0xac001811f1151 0xb6001803e8057) (w 0x2b200fc003003d 0x8c4024804d0586 0x62400c8091024e 0x7c099802700ca)))) (q (q (q (w 0xc0158001034e 0x23c0c181888033 0x16a403a847f01aa 0x440d3801f01d6) (w 0x640cf80610006 0xac06080118056 0x20e400380248033 0xac0088001003e)) (q (w 0x54a008c0030032 0xc02340198006 0x960018054803f 0x172013c0030601) (w 0xc04a402b8006 0xc60018098805f 0x3ea01bc0030191 0xc08a40398006))) (q (q (w 0xf6001810a8077 0x26a01fc0030255 0xc00340418006 0x76001801c800f) (w 0x27a021c003030d 0xc01440458006 0x11e00181a08053 0x62a024c0030151)) (q (w 0xc004404b8006 0x2600380188007 0x460248011022d 0x21d40bd80350eed) (w 0xd641f8893110a 0xe4022804702d1 0xfc5a080110056 0x227c01a80510bea)))))))) (q (q (q (q (q (w 0x224c0bd80111126 0x1c08c402b907e 0x94056815b006b 0x8400380470032) (w 0x116025865c8073 0x2fe2012c0250085 0x743bb85f10082 0x64a020c02b1126)) (q (w 0x3c01a8081008e 0x344b1806f0016 0x11401e801d0906 0xac44280270076) (w 0x4043bb400d8082 0x343c9802b003a 0x3e0bd8838801b 0x340a08001017d))) (q (q (w 0x34000883902f6 0xae0068001111a 0x22aa01ac01100ad 0x8c09288990026) (w 0xdc0228005006a 0x340158001000e 0x7403d40058022 0x2234002800d0056)) (q (w 0xb2002c00d0002 0x2c1a480b9008e 0x142f78027004a 0x340a0802b001a) (w 0x1e008889e800b 0x30400080291041 0x3600e87768017 0x44010844d0011)))) (q (q (q (w 0xfc01e8b408013 0x21d441f817b107e 0xe02009c005002a 0x125c3a8844f15aa) (w 0x19dc0be804b0b26 0x1e4c46d82d3010a 0xc6c0ba872d019e 0x1c298883f1256)) (q (w 0x4c002801109aa 0x33c2c088a88023 0xc406c801905a6 0x209c0ba801f0f26) (w 0x440038531107e 0x1e009800509aa 0x209a008c17f10e9 0x1c008883f0052))) (q (q (w 0x3c00d8007800a 0x2082007c0070002 0x1a009c0011272 0x3c00284530066) (w 0x140bf80228033 0x854005401b801e 0x14229801b0026 0x17042f9800f000e)) (q (w 0x240ae40078032 0x3400e84530902 0x1e3a004c005000e 0x304000816f0072) (w 0x260038009066e 0x2400280150045 0xcdc06087768017 0x5c3c9400d803a))))) (q (q (w 0x17c4008816f104e 0x24005800d0b82 0x21ba005c005000e 0xc017400d82fe) (w 0x400682cb1042 0x1400380090016 0x1af022e 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h16 h20 h28 h36 h44 h51 h56 h58 h59 h64 h74 h79 h92 h100 h112 h116 h120 h122 h127 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2711032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4040,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1080 21),Z2009,Z3323⟩,⟨⟨Z293,Z4127,Z293,Z293⟩,Z1294,(R (R Z2274 u100 100) u112 112),Z3615⟩,⟨(R u79 Z556 79),Z1539,Z2586,Z3829⟩,⟨(R u16 (R Z799 u15 15) 16),(R Z1761 u100 100),(R u121 Z2935 121),Z3944⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4058 u51 51),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1128,(R u57 Z2074 57),Z3415⟩,⟨⟨(R Z404 u80 80),Z4146,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1365 u28 28) u59 59),Z2339,Z3666⟩,⟨(R u79 Z645 79),Z1571,(R u37 (R u21 Z2716 21) 37),Z3876⟩,⟨Z920,(R (R u36 Z1842 36) u44 44),(R u121 Z3041 121),Z3985⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4077,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),(R (R Z2141 u44 44) u58 58),Z3491⟩,⟨Z473,(R u85 Z1478 85),Z2372,Z3724⟩,⟨(R (R Z718 u74 74) u80 80),Z1636,Z2778,Z3902⟩,⟨Z970,(R u37 Z1910 37),Z3158,(R Z4003 u51 51)⟩⟩,⟨⟨⟨Z172,Z4099,Z172,Z172⟩,(R Z1231 u120 120),Z2200,Z3568⟩,⟨Z532,Z1513,(R u79 Z2426 79),Z3773⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 (R u65 Z1704 65) 101),(R u56 Z2863 56),Z3924⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1960 37),(R Z3210 u122 122),(R Z4021 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4044,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1086 21),(R u56 Z2019 56),Z3330⟩,⟨⟨(R u79 Z335 79),(R Z4132 u127 127),(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2304 101),Z3642⟩,⟨(R u16 Z566 16),Z1543,Z2632,Z3835⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1774 36),(R u121 Z2939 121),Z3951⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4063,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1133 21),(R u121 Z2096 121),Z3433⟩,⟨⟨(R u65 Z443 65),(R (R Z4151 u51 51) u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1379,Z2343,Z3684⟩,⟨Z651,(R u79 Z1582 79),(R u101 (R u85 Z2742 85) 101),Z3880⟩,⟨Z924,(R u101 Z1889 101),(R (R (R Z3102 u92 92) u116 116) u122 122),Z3989⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4083,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 Z1192 56),(R Z2164 u122 122),Z3506⟩,⟨Z477,(R u85 Z1487 85),(R Z2376 u112 112),Z3742⟩,⟨(R Z722 u74 74),(R Z1654 u92 92),Z2799,(R Z3909 u112 112)⟩,⟨Z981,(R u101 Z1932 101),(R (R Z3180 u58 58) u64 64),Z4007⟩⟩,⟨⟨⟨Z179,Z4114,Z179,Z179⟩,(R u57 Z1242 57),Z2217,Z3574⟩,⟨Z541,Z1520,Z2488,Z3778⟩,⟨(R u79 Z776 79),(R u36 Z1726 36),(R (R u56 Z2880 56) u64 64),Z3929⟩,⟨(R u21 Z1050 21),(R u37 Z1972 37),(R (R Z3233 u59 59) u64 64),(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4049 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1105 85),(R u56 (R u36 Z2030 36) 56),Z3337⟩,⟨⟨(R u16 Z370 16),(R Z4136 u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u101 Z2320 101),Z3653⟩,⟨Z600,Z1548,(R Z2641 u116 116),Z3841⟩,⟨(R u85 (R u65 Z873 65) 85),Z1810,(R u121 Z2943 121),Z3955⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),(R u121 Z2109 121),Z3445⟩,⟨⟨(R u65 Z450 65),(R Z4157 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1389 u92 92),Z2348,Z3712⟩,⟨Z677,(R u79 Z1591 79),(R u56 Z2764 56),Z3884⟩,⟨Z930,(R u101 Z1894 101),(R u57 Z3111 57),Z3995⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4087,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1203 u20 20),(R (R Z2169 u74 74) u122 122),Z3522⟩,⟨Z481,Z1496,Z2385,Z3756⟩,⟨(R u79 Z763 79),(R (R Z1658 u80 80) u92 92),Z2806,(R Z3915 u60 60)⟩,⟨Z988,(R u101 Z1936 101),Z3186,Z4013⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4118,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u121 Z1268 121),Z2221,Z3579⟩,⟨(R u79 Z545 79),Z1527,Z2541,Z3810⟩,⟨(R u16 Z791 16),Z1732,(R (R u56 Z2885 56) u64 64),(R Z3933 u51 51)⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),(R (R (R Z3311 u112 112) u120 120) u127 127),(R (R Z4031 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4054,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1109 85),(R (R (R Z2063 u100 100) u112 112) u120 120),Z3352⟩,⟨⟨(R Z400 u80 80),(R Z4141 u51 51),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1341,Z2330,Z3660⟩,⟨(R (R Z616 u80 80) u92 92),Z1558,(R Z2645 u116 116),Z3868⟩,⟨Z901,(R u36 Z1821 36),(R u121 Z3028 121),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4072 u51 51),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),Z2126,Z3471⟩,⟨⟨Z463,(R Z4161 u127 127),Z463,Z463⟩,Z1393,Z2354,Z3718⟩,⟨Z696,(R u16 Z1609 16),(R u56 Z2768 56),Z3896⟩,⟨(R (R Z959 u20 20) u51 51),(R u101 Z1901 101),(R u121 Z3137 121),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4092,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1219,(R (R Z2193 u44 44) u59 59),Z3545⟩,⟨Z520,Z1507,Z2394,Z3762⟩,⟨(R u79 Z767 79),(R u37 (R u1 Z1678 1) 37),Z2851,Z3920⟩,⟨(R Z1036 u92 92),(R u101 Z1940 101),Z3200,(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z284,(R Z4123 u127 127),Z284,Z284⟩,(R u121 Z1280 121),Z2259,Z3608⟩,⟨(R u79 Z550 79),Z1533,(R Z2563 u58 58),Z3825⟩,⟨(R u16 Z795 16),Z1757,(R u57 Z2926 57),Z3938⟩,⟨(R u85 Z1073 85),(R u101 Z1996 101),Z3318,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4041 u112 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1081 21),Z2011,Z3325⟩,⟨⟨(R Z296 u69 69),Z4128,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1305,(R (R Z2275 u100 100) u112 112),Z3619⟩,⟨(R u79 Z557 79),Z1540,(R (R Z2588 u116 116) u122 122),Z3830⟩,⟨Z830,(R Z1762 u100 100),(R u121 Z2936 121),Z3945⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4059,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,(R u57 Z2076 57),Z3424⟩,⟨⟨(R Z405 u80 80),(R Z4147 u127 127),(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1366 u28 28) u59 59),Z2340,Z3668⟩,⟨(R u79 Z647 79),(R Z1574 u15 15),(R u37 (R u21 Z2719 21) 37),Z3877⟩,⟨Z921,(R (R u36 Z1843 36) u44 44),(R (R Z3099 u116 116) u122 122),Z3986⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4078 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1180,(R (R Z2143 u44 44) u58 58),Z3500⟩,⟨Z474,(R u85 Z1481 85),Z2373,Z3733⟩,⟨(R (R Z719 u74 74) u80 80),Z1641,Z2796,Z3903⟩,⟨Z971,(R u37 Z1911 37),Z3167,(R Z4004 u51 51)⟩⟩,⟨⟨⟨Z173,Z4100,Z173,Z173⟩,(R Z1232 u120 120),Z2201,Z3569⟩,⟨(R Z533 u15 15),Z1515,(R (R Z2429 u112 112) u127 127),Z3774⟩,⟨(R (R u79 Z773 79) u80 80),Z1712,(R u56 Z2865 56),Z3925⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1969 37),Z3225,(R Z4023 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4045,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1102,(R u56 (R u36 Z2023 36) 56),Z3331⟩,⟨⟨(R u79 Z343 79),(R Z4133 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1313 u58 58),(R u101 Z2313 101),Z3644⟩,⟨(R u16 Z570 16),Z1544,Z2633,Z3837⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1791 u51 51),(R u121 Z2940 121),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4064 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1140 21),(R u121 Z2100 121),Z3437⟩,⟨⟨(R u65 Z446 65),(R Z4152 u51 51),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1381,Z2345,Z3707⟩,⟨(R u79 Z656 79),Z1584,(R u101 (R u85 Z2745 85) 101),Z3881⟩,⟨Z925,(R u101 Z1890 101),(R (R (R Z3104 u92 92) u116 116) u122 122),Z3990⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4084,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u56 Z1197 56),(R (R Z2166 u74 74) u122 122),Z3517⟩,⟨Z478,(R u85 Z1488 85),(R Z2379 u112 112),Z3746⟩,⟨(R (R Z723 u74 74) u80 80),(R (R Z1655 u80 80) u92 92),(R Z2800 u120 120),Z3910⟩,⟨Z982,(R u101 Z1933 101),(R (R Z3181 u58 58) u64 64),Z4008⟩⟩,⟨⟨⟨Z181,(R Z4115 u112 112),Z181,Z181⟩,(R u57 Z1245 57),Z2218,Z3575⟩,⟨Z542,Z1521,(R Z2511 u51 51),Z3780⟩,⟨(R u16 Z788 16),(R u36 Z1727 36),(R (R u56 Z2881 56) u64 64),Z3930⟩,⟨(R u21 Z1053 21),(R u37 Z1974 37),(R (R Z3234 u59 59) u64 64),(R (R Z4027 u20 20) u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4050,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1106 85),(R u56 Z2031 56),Z3339⟩,⟨⟨Z382,(R (R Z4138 u60 60) u112 112),Z382,Z382⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u101 Z2322 101),Z3654⟩,⟨(R (R (R Z612 u74 74) u80 80) u92 92),Z1553,(R Z2642 u116 116),Z3854⟩,⟨(R u85 (R u65 Z875 65) 85),Z1811,(R u121 Z2944 121),(R Z3958 u60 60)⟩⟩,⟨⟨⟨Z88,Z4069,Z88,Z88⟩,(R u85 Z1157 85),Z2112,Z3447⟩,⟨⟨(R Z455 u74 74),Z4158,(R Z455 u74 74),(R Z455 u74 74)⟩,(R Z1390 u92 92),Z2349,Z3713⟩,⟨(R u16 Z683 16),(R u79 Z1596 79),(R u56 Z2765 56),Z3885⟩,⟨Z932,(R u101 Z1895 101),(R u57 Z3112 57),Z3996⟩⟩,⟨⟨⟨Z139,Z4088,Z139,Z139⟩,Z1213,Z2170,Z3524⟩,⟨Z512,Z1500,Z2387,Z3758⟩,⟨(R u79 Z764 79),(R u37 (R u1 Z1666 1) 37),(R u56 Z2814 56),Z3916⟩,⟨Z1016,(R u101 Z1937 101),Z3187,Z4014⟩⟩,⟨⟨⟨Z258,Z4119,Z258,Z258⟩,(R u121 Z1271 121),Z2222,Z3598⟩,⟨Z546,Z1529,Z2548,Z3816⟩,⟨(R u16 Z792 16),Z1737,(R u57 Z2923 57),Z3934⟩,⟨(R u85 Z1065 85),(R u101 Z1987 101),(R (R (R Z3314 u112 112) u120 120) u127 127),(R Z4032 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4055,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1110 85),Z2064,Z3359⟩,⟨⟨(R Z401 u80 80),Z4142,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1353,Z2332,Z3661⟩,⟨(R (R (R Z617 u74 74) u80 80) u92 92),Z1560,Z2646,Z3873⟩,⟨Z902,(R u36 Z1822 36),(R u121 Z3029 121),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4073,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1168 85),Z2135,Z3473⟩,⟨⟨Z469,(R Z4165 u60 60),Z469,Z469⟩,(R u21 Z1449 21),Z2361,Z3719⟩,⟨Z705,(R u16 Z1614 16),(R u56 Z2769 56),Z3898⟩,⟨Z967,(R u101 (R Z1904 u69 69) 101),(R u121 Z3138 121),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4093,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1220,(R (R Z2194 u44 44) u59 59),Z3563⟩,⟨Z521,Z1510,Z2399,Z3763⟩,⟨(R u79 Z768 79),(R u101 (R u65 Z1692 65) 101),(R (R Z2853 u120 120) u127 127),Z3921⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1941 101),(R Z3206 u122 122),(R Z4018 u20 20)⟩⟩,⟨⟨⟨Z287,(R Z4124 u112 112),Z287,Z287⟩,Z1282,Z2265,Z3610⟩,⟨(R u79 Z551 79),Z1536,(R Z2565 u58 58),Z3826⟩,⟨(R u16 Z796 16),Z1758,(R u57 Z2927 57),(R Z3939 u127 127)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),Z3319,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4042,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),(R u36 Z2016 36),Z3327⟩,⟨⟨(R u79 Z331 79),(R Z4130 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2278 37),Z3620⟩,⟨Z562,Z1541,(R (R Z2589 u116 116) u122 122),Z3831⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,(R u121 Z2937 121),Z3946⟩⟩,⟨⟨⟨Z61,Z4060,Z61,Z61⟩,(R u21 Z1130 21),(R u57 Z2080 57),Z3427⟩,⟨⟨Z406,(R Z4148 u51 51),Z406,Z406⟩,(R Z1367 u59 59),Z2341,Z3670⟩,⟨(R u79 Z648 79),(R Z1577 u15 15),(R u37 (R u21 Z2720 21) 37),Z3878⟩,⟨Z922,(R (R u36 Z1844 36) u44 44),(R (R (R Z3100 u92 92) u116 116) u122 122),Z3987⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4081,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,Z2145,Z3501⟩,⟨Z475,(R u85 Z1482 85),Z2374,Z3737⟩,⟨(R (R Z720 u74 74) u80 80),Z1647,Z2797,Z3907⟩,⟨Z972,(R u37 Z1913 37),Z3178,Z4005⟩⟩,⟨⟨⟨Z175,(R Z4101 u127 127),Z175,Z175⟩,Z1235,Z2205,Z3570⟩,⟨(R Z534 u15 15),Z1518,(R u16 Z2439 16),Z3775⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z1723 36),(R u56 Z2866 56),Z3926⟩,⟨(R u21 Z1045 21),(R u37 Z1970 37),Z3231,(R Z4024 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4047 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1103 85),(R u56 Z2025 56),Z3333⟩,⟨⟨(R u79 Z346 79),(R (R Z4134 u51 51) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2316 101),Z3645⟩,⟨(R u16 Z576 16),Z1545,Z2636,Z3839⟩,⟨(R u85 (R u65 Z862 65) 85),Z1808,(R u121 Z2941 121),Z3953⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4065,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1142 21),(R u121 Z2102 121),Z3439⟩,⟨⟨(R u65 Z447 65),(R (R Z4153 u51 51) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1384,Z2346,Z3708⟩,⟨(R Z669 u69 69),(R u79 Z1585 79),(R u101 (R u85 Z2746 85) 101),Z3882⟩,⟨Z927,(R u101 Z1891 101),Z3105,Z3991⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4085 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u56 Z1198 56),(R (R Z2167 u74 74) u122 122),Z3519⟩,⟨Z479,(R u85 Z1490 85),Z2382,Z3747⟩,⟨(R u79 Z761 79),(R Z1656 u80 80),(R Z2802 u120 120),(R Z3911 u51 51)⟩,⟨Z983,(R u101 Z1934 101),(R Z3183 u58 58),(R Z4011 u60 60)⟩⟩,⟨⟨⟨Z184,Z4116,Z184,Z184⟩,(R u57 Z1251 57),Z2219,Z3577⟩,⟨(R u79 Z543 79),Z1524,(R u121 Z2516 121),Z3782⟩,⟨(R u16 Z789 16),(R u36 Z1728 36),(R (R u56 Z2883 56) u64 64),(R Z3931 u112 112)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1983,(R (R Z3236 u59 59) u64 64),(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4051,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1107 85),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3341⟩,⟨⟨Z391,(R Z4139 u112 112),Z391,Z391⟩,(R (R Z1339 u74 74) u122 122),Z2325,Z3656⟩,⟨(R (R Z613 u74 74) u80 80),Z1554,(R Z2643 u116 116),Z3861⟩,⟨Z883,(R Z1813 u100 100),(R (R u121 Z2945 121) u122 122),Z3959⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4070 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1159 85),Z2117,Z3456⟩,⟨⟨Z460,Z4159,Z460,Z460⟩,(R Z1391 u92 92),Z2351,Z3715⟩,⟨(R u16 Z684 16),(R Z1601 u127 127),(R u56 Z2766 56),Z3886⟩,⟨Z934,(R u101 Z1896 101),(R u57 Z3117 57),Z3997⟩⟩,⟨⟨⟨Z141,(R Z4089 u51 51),Z141,Z141⟩,Z1214,Z2188,Z3525⟩,⟨Z515,Z1501,Z2388,Z3759⟩,⟨(R u79 Z765 79),(R u37 (R u1 Z1672 1) 37),(R u56 Z2815 56),(R Z3917 u127 127)⟩,⟨Z1018,(R u101 Z1938 101),Z3198,(R Z4015 u127 127)⟩⟩,⟨⟨⟨Z259,(R Z4121 u60 60),Z259,Z259⟩,(R u121 Z1274 121),Z2252,Z3602⟩,⟨Z547,Z1530,Z2560,Z3817⟩,⟨(R u16 Z793 16),Z1755,(R u57 Z2924 57),Z3935⟩,⟨(R u85 Z1066 85),(R u101 Z1988 101),(R (R (R Z3315 u112 112) u120 120) u127 127),(R (R Z4033 u20 20) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4056 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1111 85),(R u57 Z2067 57),Z3375⟩,⟨⟨Z402,Z4143,Z402,Z402⟩,(R (R Z1363 u28 28) u59 59),Z2335,Z3663⟩,⟨(R (R Z639 u5 5) u15 15),Z1562,(R u56 (R u36 Z2659 36) 56),Z3874⟩,⟨Z903,(R (R u36 Z1839 36) u44 44),(R u121 Z3039 121),Z3983⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4074,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1169 85),(R (R Z2138 u44 44) u58 58),Z3475⟩,⟨⟨Z471,(R (R Z4166 u60 60) u127 127),Z471,Z471⟩,(R u21 Z1461 21),Z2362,Z3721⟩,⟨Z706,(R u16 Z1620 16),Z2770,(R Z3900 u20 20)⟩,⟨Z968,(R u37 Z1907 37),(R u121 Z3150 121),Z4001⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4097 u60 60),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1222,(R (R Z2195 u44 44) u59 59),Z3564⟩,⟨Z522,Z1511,(R Z2406 u15 15),Z3764⟩,⟨(R u79 Z769 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2856 u120 120) u127 127),(R Z3922 u20 20)⟩,⟨(R Z1038 u116 116),Z1958,(R Z3207 u122 122),(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z288,Z4125,Z288,Z288⟩,Z1288,(R (R Z2270 u100 100) u112 112),Z3613⟩,⟨Z554,Z1537,(R Z2567 u58 58),Z3827⟩,⟨(R u16 Z797 16),(R Z1759 u100 100),(R u57 Z2928 57),Z3941⟩,⟨(R u21 Z1077 21),(R u101 Z1998 101),Z3321,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4043 u51 51),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1085 21),(R u56 (R u36 Z2017 36) 56),Z3328⟩,⟨⟨(R u79 Z334 79),Z4131,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1311 u28 28) u58 58),Z2299,Z3632⟩,⟨Z565,Z1542,(R (R Z2591 u116 116) u122 122),Z3833⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1770 36),(R u121 Z2938 121),Z3950⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4062 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),(R u121 Z2093 121),Z3432⟩,⟨⟨(R u1 Z408 1),(R Z4149 u51 51),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1378,Z2342,Z3680⟩,⟨Z650,Z1580,(R u101 (R u85 Z2736 85) 101),Z3879⟩,⟨Z923,(R u37 (R Z1888 u5 5) 37),(R (R Z3101 u92 92) u122 122),Z3988⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4082,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 Z1191 56),Z2154,Z3505⟩,⟨Z476,(R u85 Z1484 85),Z2375,Z3739⟩,⟨(R Z721 u80 80),(R (R Z1653 u80 80) u92 92),Z2798,Z3908⟩,⟨Z980,(R u37 Z1915 37),(R (R Z3179 u58 58) u64 64),Z4006⟩⟩,⟨⟨⟨Z178,(R Z4102 u127 127),Z178,Z178⟩,(R u57 Z1239 57),Z2214,Z3572⟩,⟨(R u79 Z539 79),Z1519,(R (R Z2456 u44 44) u64 64),Z3776⟩,⟨(R (R u79 Z775 79) u80 80),(R u36 Z1724 36),(R u56 Z2869 56),Z3927⟩,⟨(R u21 Z1049 21),(R u37 Z1971 37),(R (R Z3232 u59 59) u64 64),(R (R Z4025 u20 20) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4048,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),(R u56 (R u36 Z2028 36) 56),Z3335⟩,⟨⟨(R Z349 u69 69),(R Z4135 u112 112),(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2317 101),Z3652⟩,⟨(R (R Z589 u28 28) u44 44),Z1546,Z2639,Z3840⟩,⟨(R u85 (R u65 Z868 65) 85),Z1809,(R u121 Z2942 121),(R Z3954 u51 51)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4066,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),(R u121 Z2106 121),Z3443⟩,⟨⟨(R u65 Z449 65),(R Z4156 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1388 u92 92),Z2347,Z3710⟩,⟨Z671,(R u79 Z1587 79),Z2753,Z3883⟩,⟨Z929,(R u101 Z1892 101),(R u57 Z3106 57),Z3992⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4086 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u56 Z1202 56),(R (R Z2168 u74 74) u122 122),Z3521⟩,⟨Z480,(R u85 Z1493 85),Z2383,Z3752⟩,⟨(R u79 Z762 79),(R (R Z1657 u80 80) u92 92),(R Z2803 u120 120),Z3912⟩,⟨Z985,(R u101 Z1935 101),(R (R Z3184 u58 58) u64 64),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4117 u51 51),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u121 Z1265 121),Z2220,Z3578⟩,⟨(R u79 Z544 79),Z1525,Z2537,Z3783⟩,⟨(R u16 Z790 16),Z1729,(R (R u56 Z2884 56) u64 64),Z3932⟩,⟨(R u85 Z1060 85),(R u101 Z1985 101),Z3303,(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4052,Z35,Z35⟩,(R u85 Z1108 85),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3351⟩,⟨⟨Z392,(R (R Z4140 u112 112) u127 127),Z392,Z392⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2329,Z3658⟩,⟨(R (R (R Z614 u74 74) u80 80) u92 92),Z1557,(R Z2644 u116 116),Z3866⟩,⟨Z900,(R Z1814 u100 100),(R u121 Z3027 121),(R Z3960 u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4071,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1166 85),Z2124,Z3469⟩,⟨⟨Z462,(R Z4160 u127 127),Z462,Z462⟩,(R Z1392 u92 92),Z2353,Z3716⟩,⟨(R u16 Z687 16),Z1606,(R u56 Z2767 56),Z3895⟩,⟨Z936,(R u101 Z1898 101),(R u57 Z3118 57),Z3998⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4090 u51 51),(R u36 Z150 36),(R u36 Z150 36)⟩,Z1216,(R (R Z2191 u44 44) u59 59),Z3531⟩,⟨Z516,Z1506,Z2390,Z3761⟩,⟨(R u79 Z766 79),(R u37 (R u1 Z1677 1) 37),(R Z2832 u51 51),Z3918⟩,⟨Z1027,(R u101 Z1939 101),Z3199,(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4122,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1277 121),Z2253,Z3603⟩,⟨Z548,Z1532,(R Z2562 u58 58),Z3823⟩,⟨(R u16 Z794 16),Z1756,(R u57 Z2925 57),(R Z3937 u60 60)⟩,⟨(R u85 Z1068 85),(R u101 Z1995 101),Z3317,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4057,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),(R u57 Z2070 57),Z3412⟩,⟨⟨(R Z403 u80 80),(R Z4145 u60 60),(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1364 u28 28) u59 59),Z2336,Z3665⟩,⟨(R (R Z644 u5 5) u15 15),Z1566,(R u37 (R u21 Z2710 21) 37),Z3875⟩,⟨(R Z906 u20 20),(R (R u36 Z1840 36) u44 44),(R u121 Z3040 121),Z3984⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4076 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),(R (R Z2140 u44 44) u58 58),Z3488⟩,⟨⟨Z472,(R Z4167 u127 127),Z472,Z472⟩,(R u85 Z1475 85),Z2365,Z3722⟩,⟨Z717,(R (R Z1628 u28 28) u64 64),Z2771,Z3901⟩,⟨Z969,(R u37 Z1908 37),(R Z3155 u127 127),Z4002⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4098 u60 60),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1225,Z2198,Z3566⟩,⟨Z528,Z1512,(R u79 Z2421 79),Z3769⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 (R u65 Z1703 65) 101),(R u56 Z2862 56),Z3923⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1959 37),(R Z3209 u122 122),(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z290,(R Z4126 u51 51),Z290,Z290⟩,Z1293,(R (R Z2271 u100 100) u112 112),Z3614⟩,⟨(R u79 Z555 79),Z1538,Z2577,Z3828⟩,⟨(R u16 (R Z798 u15 15) 16),(R Z1760 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3943 u20 20)⟩,⟨(R u21 Z1078 21),(R u101 Z2000 101),Z3322,Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
