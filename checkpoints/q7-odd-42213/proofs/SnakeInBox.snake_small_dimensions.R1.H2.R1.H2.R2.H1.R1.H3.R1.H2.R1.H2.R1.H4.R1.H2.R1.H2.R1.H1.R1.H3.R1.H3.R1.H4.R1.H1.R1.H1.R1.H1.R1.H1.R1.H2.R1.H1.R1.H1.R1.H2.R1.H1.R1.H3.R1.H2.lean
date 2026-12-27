import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2733141 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 17046683715) (lf 155655) (lf 155655)) (lf 1433773) (lf 123709085573265) (lf 17249050873)) (node (lf 110511187370117) (lf 1482805) (lf 15101305051) (lf 3391797)) (node (lf 118207768879251) (lf 2089151) (lf 129757741613220) (lf 3342701)) (node (lf 123705863938193) (lf 936859236700815496) (lf 1007699) (lf 16644276252))) (node (node (node (lf 2483134469) (lf 138552827412566) (lf 2483134469) (lf 2483134469)) (lf 15906250925) (lf 1794259) (lf 3449251)) (node (lf 112710479126669) (lf 104465954128038) (lf 69825498701915) (lf 3293509)) (node (lf 1261021641035644936) (lf 55530505183301) (lf 909419) (lf 3441021)) (node (lf 55528894308389) (lf 1679437) (lf 2039992) (lf 1335403))) (node (node (node (lf 11208302727) (lf 15772467302) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 1540282755446259734) (lf 3227927)) (node (lf 10035389090457605750796) (lf 4228341787) (lf 17114587355) (lf 3178833)) (node (lf 981886983818403986) (lf 56630687899719) (lf 16980484301) (lf 125353990062096)) (node (lf 1368103) (lf 8707854109071898083468) (lf 1711436586065690716) (lf 15771959336))) (node (node (lf 40134925950981) (lf 97318524493969) (lf 14832853147) (lf 3326247)) (node (lf 945853788618670227) (lf 139100905971869) (lf 1153045214564843680) (lf 3490145)) (node (lf 14966595735) (lf 127007486173319) (lf 16040714415) (lf 126454038577176)) (node (lf 1333088032240467976) (lf 16040845519) (lf 1720444884832075838) (lf 13422362691)))) (node (node (node (node (lf 1335429) (lf 125357748158536) (lf 1335429) (lf 1335429)) (lf 1925295) (lf 114912724066449) (lf 1157564759124410592)) (node (lf 110512261177481) (lf 1387137825643986964) (lf 14832853149) (lf 3522869)) (node (lf 118207768879239) (lf 21475344432) (lf 1612349146651181126) (lf 3309935)) (node (lf 319523) (lf 114362699776136) (lf 679987) (lf 11275624488))) (node (node (node (lf 11074084997) (lf 15033262176) (lf 11074084997) (lf 11074084997)) (lf 12684992653) (lf 14698569875) (lf 3383707)) (node (lf 1171471) (lf 104465551376534) (lf 69825364451415) (lf 3375433)) (node (lf 87971199107208) (lf 11953940561512599404548) (lf 1958123) (lf 3383707)) (node (lf 88255274378863047984037892) (lf 5436448781) (lf 8389615707) (lf 16912769148))) (node (node (node (lf 11208417415) (lf 2031723) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 122060220711062) (lf 3408153)) (node (lf 97317584773261) (lf 12685107355) (lf 9371954918371161194702) (lf 3424599)) (node (lf 1279072873654468620) (lf 47834057990151) (lf 139104127590573) (lf 139647641436176)) (node (lf 10847144907794593103878) (lf 7449747535) (lf 1711436586065690716) (lf 12080144436))) (node (node (lf 40134926082057) (lf 11879686313) (lf 14698569883) (lf 3457321)) (node (lf 15944596496389) (lf 1135011022429913244) (lf 15504023779) (lf 3391845)) (node (lf 999887088542466190) (lf 8486430125394151096454) (lf 9372022478413690945710) (lf 138548666662936)) (node (lf 101716705222823) (lf 53331750412361) (lf 141304358985919) (lf 15033172035)))) (node (node (node (node (lf 1597575) (lf 138551887888456) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 123709085524113) (lf 3227907)) (node (lf 7379454317793767399556) (lf 103366442524850) (lf 139103322218701) (lf 3375425)) (node (lf 14429642899) (lf 581699) (lf 131407143297191) (lf 3391859)) (node (lf 1368227) (lf 1695949) (lf 2056371) (lf 1597603))) (node (node (node (lf 13221798021) (lf 139653010145376) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 1720516) (lf 3211535)) (node (lf 11745239183) (lf 12416524441) (lf 15101321435) (lf 3490121)) (node (lf 1270046982634954770) (lf 13490495621) (lf 68726792429645) (lf 3539327)) (node (lf 99517145063557) (lf 7315496973) (lf 17114833147) (lf 11274838056))) (node (node (node (lf 1122313) (lf 17046683755) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 6241869907) (lf 3522841)) (node (lf 7674638256168252850316) (lf 12550824091) (lf 193520556818524) (lf 3359067)) (node (lf 121506572230797) (lf 118211393167559) (lf 69826438291503) (lf 92369177608216)) (node (lf 127004935774343) (lf 7449731087) (lf 139104127525053) (lf 123157382692916))) (node (node (lf 110510650499207) (lf 1466419) (lf 53332555816989) (lf 3195179)) (node (lf 10182728842672787832836) (lf 8523341883) (lf 1603340847750594628) (lf 3539301)) (node (lf 999903581216882830) (lf 44535120453701) (lf 17248919729) (lf 98966515908636)) (node (lf 828759099802173604) (lf 53331750395921) (lf 1153061708313116862) (lf 15435874371)))) (node (node (node (node (lf 1089541) (lf 126458199326806) (lf 1089541) (lf 1089541)) (lf 7315234829) (lf 1728595) (lf 3318163)) (node (lf 86321394720901) (lf 12416606375) (lf 16980353181) (lf 3506497)) (node (lf 14429642887) (lf 1630403) (lf 130857387475110) (lf 3219847)) (node (lf 29140078370853) (lf 1794255) (lf 137454121795762) (lf 15033720928))) (node (node (node (lf 2617434119) (lf 16644866148) (lf 2617434119) (lf 2617434119)) (lf 4228243495) (lf 52232641470487) (lf 3178773)) (node (lf 13892968591) (lf 136901614280873) (lf 15101321423) (lf 3244363)) (node (lf 14698127515) (lf 15369543813) (lf 13429788191944845393964) (lf 92368640737296)) (node (lf 125906229436549) (lf 15906480325) (lf 17114816699) (lf 123156577386536))) (node (node (node (lf 40134925950983) (lf 139654889193596) (lf 40134925950983) (lf 40134925950983)) (lf 3288703017) (lf 104576584825608357357961242) (lf 3326245)) (node (lf 1543675923) (lf 139100906021045) (lf 1153045214564942032) (lf 3318163)) (node (lf 990895282853224588) (lf 118210990497927) (lf 16040911055) (lf 109961363914776)) (node (lf 8486285992611741450374) (lf 14027448463) (lf 1139548160517701820) (lf 15772057652))) (node (node (lf 84122371432581) (lf 12550840499) (lf 68725987057693) (lf 3326251)) (node (lf 47830433718279) (lf 17114325179) (lf 129757741859012) (lf 3457383)) (node (lf 10805780625) (lf 1477224663142137864) (lf 1153052362329948336) (lf 117658213859356)) (node (lf 828759099802157192) (lf 123709085573321) (lf 141304359002337) (lf 2031683))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17047249022) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532077) (lf 14027448465) (lf 141304224751841)) (node (lf 110512261111941) (lf 29140480991253) (lf 139103322218715) (lf 3424565)) (node (lf 10268893319) (lf 17114325167) (lf 1892455) (lf 3211631)) (node (lf 123705863905425) (lf 936859236700815496) (lf 1007667) (lf 138548935098396))) (node (node (node (lf 4630683653) (lf 139652339056726) (lf 4630683653) (lf 4630683653)) (lf 12684992677) (lf 1728659) (lf 3482023)) (node (lf 112711552868493) (lf 104465954128022) (lf 53332690001999) (lf 3342661)) (node (lf 153933305790472) (lf 55530236715013) (lf 876643) (lf 3506557)) (node (lf 55528088969221) (lf 5436448837) (lf 17181909176) (lf 1925283))) (node (node (node (lf 13355786375) (lf 16644882534) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 122060220809414) (lf 3277079)) (node (lf 10035389090457605750792) (lf 11585104751532957909018) (lf 14967038159) (lf 3342673)) (node (lf 1286173) (lf 47833655336967) (lf 16980484269) (lf 126453501706256)) (node (lf 56628003282983) (lf 1695823) (lf 208915598884972) (lf 16644374568))) (node (node (lf 22541666230281) (lf 11879702697) (lf 14967070931) (lf 3375401)) (node (lf 15944596496403) (lf 139100905906333) (lf 1153045214430625952) (lf 3514795)) (node (lf 12819112079) (lf 127008023044231) (lf 140203773452495) (lf 10201423896)) (node (lf 1333091880732508168) (lf 14966972559) (lf 1720444884831944766) (lf 13423370312)))) (node (node (node (node (lf 1597573) (lf 126457259802696) (lf 1597573) (lf 1597573)) (lf 1532067) (lf 15101206733) (lf 3162371)) (node (lf 110512261243017) (lf 169328347742228) (lf 15101305037) (lf 3522875)) (node (lf 14429659287) (lf 2621488) (lf 1612349146651181094) (lf 3342703)) (node (lf 417827) (lf 647235) (lf 1666398938913718322) (lf 12080021539))) (node (node (node (lf 13221568645) (lf 15772418144) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 14832787653) (lf 3178761)) (node (lf 1216014783430647814) (lf 12416622761) (lf 69825364418639) (lf 3408201)) (node (lf 101165808427158) (lf 13758963909) (lf 1925347) (lf 3408255)) (node (lf 99517413531813) (lf 6241755205) (lf 8389615675) (lf 17046683683))) (node (node (node (lf 13355901063) (lf 2031851) (lf 13355901063) (lf 13355901063)) (lf 12819226767) (lf 999917328870719638) (lf 3424537)) (node (lf 6493974569610265067656) (lf 16845873339) (lf 1843297) (lf 3473751)) (node (lf 1279072873654419468) (lf 56630687883271) (lf 9298226494919463764140) (lf 85772107743256)) (node (lf 11745435815) (lf 6375989319) (lf 208915598770268) (lf 13087703092))) (node (node (lf 79791760605869319544422404) (lf 11879686289) (lf 9224371956933029675162) (lf 3506473)) (node (lf 29139004497941) (lf 1135011022429847708) (lf 8634112179769926238370) (lf 3424613)) (node (lf 999903581619568790) (lf 8486466154191170060422) (lf 17248936173) (lf 139648178307096)) (node (lf 97318121808009) (lf 53331750412305) (lf 1153061709118554334) (lf 15033983072)))) (node (node (node (node (lf 1335443) (lf 139651399532616) (lf 1335443) (lf 1335443)) (lf 3288702989) (lf 14027399313) (lf 3252619)) (node (lf 1155085) (lf 101167217918116) (lf 123709890863261) (lf 3408193)) (node (lf 1237127) (lf 680003) (lf 130857387704518) (lf 3252619)) (node (lf 1466531) (lf 1679555) (lf 1859795) (lf 13422362659))) (node (node (node (lf 1105927) (lf 126459138850916) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 14765670596) (lf 3293455)) (node (lf 13892722831) (lf 16711622825) (lf 123710025162959) (lf 3539273)) (node (lf 1270064576834265106) (lf 125907571875973) (lf 68726792429613) (lf 83572547584016)) (node (lf 125906229469349) (lf 14027432133) (lf 16980599003) (lf 13087604776))) (node (node (node (lf 13745036271623) (lf 17047576702) (lf 13745036271623) (lf 13745036271623)) (lf 1450033) (lf 8255152219) (lf 3293467)) (node (lf 7674638256168252850312) (lf 16845856923) (lf 1585320401457348688) (lf 3178845)) (node (lf 990879889489084556) (lf 127007486189767) (lf 13503516619794991923246) (lf 98966247473176)) (node (lf 11745419399) (lf 14027448519) (lf 1153060609606910172) (lf 125356405981236))) (node (node (lf 92919001325703) (lf 3959857203) (lf 68725718605853) (lf 3244331)) (node (lf 10182836931262867980292) (lf 8523341871) (lf 1603340847750594596) (lf 3359079)) (node (lf 10805813401) (lf 44535120453641) (lf 140753462198480) (lf 10469531676)) (node (lf 792726454291169416) (lf 53331750363153) (lf 1148555359906676926) (lf 15436636262)))) (node (node (node (node (lf 872488965) (lf 14362173526) (lf 872488965) (lf 872488965)) (lf 11879686309) (lf 6107619411) (lf 3326211)) (node (lf 95117487743109) (lf 12819308711) (lf 9298167940976811278492) (lf 3522881)) (node (lf 1253401) (lf 1728707) (lf 1071983720075411622) (lf 3375485)) (node (lf 24741763391493) (lf 1925327) (lf 2097401) (lf 15301640227))) (node (node (node (lf 4764917767) (lf 138553766936676) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 1540282755446358086) (lf 3277077)) (node (lf 927837190414786694) (lf 136901614280857) (lf 17114603743) (lf 3260747)) (node (lf 12550627475) (lf 8412634141899923931268) (lf 16980484325) (lf 98965710602256)) (node (lf 6641602578041397330052) (lf 13758931085) (lf 16846119099) (lf 125355600674856))) (node (node (lf 13745036271621) (lf 3288702993) (lf 14967087323) (lf 3211559)) (node (lf 3422724115) (lf 139100906021021) (lf 1013431976714698912) (lf 3375457)) (node (lf 10805797015) (lf 127007083520135) (lf 16040911023) (lf 117657945423896)) (node (lf 1384489) (lf 14966972615) (lf 1153060608667254972) (lf 16644472884))) (node (node (lf 92918464454789) (lf 12148170899) (lf 68725718491165) (lf 3178801)) (node (lf 1252013892092182534) (lf 17114325179) (lf 129757741858980) (lf 3539303)) (node (lf 15100813465) (lf 110514274869385) (lf 140753461969072) (lf 123155772080156)) (node (lf 483373) (lf 14027448521) (lf 17249067257) (lf 2031811))))) (node (node (node (node (node (lf 1106053) (lf 117661166649416) (lf 1106053) (lf 1106053)) (lf 1925293) (lf 123709085556937) (lf 17249050849)) (node (lf 92919001391241) (lf 169328347856932) (lf 123709890977949) (lf 3473717)) (node (lf 1253527) (lf 21475344432) (lf 61029808365607) (lf 3244399)) (node (lf 1008894837687255184) (lf 110514207752328) (lf 811091) (lf 139648446742556))) (node (node (node (lf 4630814725) (lf 125359358771296) (lf 4630814725) (lf 4630814725)) (lf 11611185293) (lf 14698602707) (lf 3514795)) (node (lf 112711552966797) (lf 101167016493206) (lf 69825498701911) (lf 3227975)) (node (lf 153933305774088) (lf 11953832472922519257092) (lf 1007723) (lf 3539325)) (node (lf 55528894341157) (lf 6241787981) (lf 2056315) (lf 2031651))) (node (node (node (lf 11208351879) (lf 138553901154406) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 122060220809366) (lf 3293463)) (node (lf 10035389090457605734408) (lf 12819341499) (lf 17114587351) (lf 3359063)) (node (lf 1279038238836817932) (lf 56629748359175) (lf 15906480301) (lf 16644177936)) (node (lf 56627600613383) (lf 5436465223) (lf 208915598884956) (lf 138549740404776))) (node (node (lf 40133852274697) (lf 11879702673) (lf 16846151899) (lf 3408169)) (node (lf 29138736029715) (lf 851282596235411612) (lf 1859683) (lf 3539297)) (node (lf 14966546583) (lf 8486466157489772093634) (lf 140203773452463) (lf 15771828248)) (node (lf 1333091880732491784) (lf 8781650092566125265038) (lf 1720444884026638398) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 13422649416) (lf 1204359) (lf 1204359)) (lf 1053944579064430754) (lf 14027432081) (lf 3187075)) (node (lf 7379454317793297612932) (lf 103915996995749) (lf 16980386013) (lf 3277119)) (node (lf 1237139) (lf 1597507) (lf 1612345298024710182) (lf 3482023)) (node (lf 811043) (lf 745551) (lf 2056419) (lf 12080930868))) (node (node (node (lf 11074117765) (lf 16644833376) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 14765670596) (lf 3178765)) (node (lf 9731956871) (lf 12416622745) (lf 123710025195735) (lf 3424585)) (node (lf 101165338640520) (lf 125907840344261) (lf 2056427) (lf 3441023)) (node (lf 95119098552453) (lf 7315497029) (lf 8523833435) (lf 17046986878))) (node (node (node (lf 13356032135) (lf 16912449643) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 1794139) (lf 3473689)) (node (lf 7674566190327676371080) (lf 12819325083) (lf 53332690051153) (lf 3490135)) (node (lf 121506840682651) (lf 98530627489893313900199942) (lf 1957999) (lf 10200834072)) (node (lf 11342766215) (lf 7449731143) (lf 141304224768221) (lf 109963242962996))) (node (node (lf 84122371432583) (lf 11879653521) (lf 1810525) (lf 3522857)) (node (lf 29138736029701) (lf 1135011022027194524) (lf 1876069) (lf 3457381)) (node (lf 999903581619568782) (lf 8486466157489704943750) (lf 17248936145) (lf 10940022812)) (node (lf 101716168319113) (lf 53331750395977) (lf 1153061709118554302) (lf 15301640259)))) (node (node (node (node (lf 1597587) (lf 123159664394326) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 15101206673) (lf 3260675)) (node (lf 42333143965709) (lf 103366241173668) (lf 16980353229) (lf 3440961)) (node (lf 14429642887) (lf 811075) (lf 130857387704486) (lf 3449251)) (node (lf 1859747) (lf 1794253) (lf 1859763) (lf 13423108168))) (node (node (node (lf 1543577607) (lf 15301697636) (lf 1543577607) (lf 1543577607)) (lf 4228259887) (lf 1802436) (lf 3457297)) (node (lf 11745222791) (lf 16711622809) (lf 15101321431) (lf 3162443)) (node (lf 10537361555) (lf 15369609413) (lf 68726792233005) (lf 85771570872336)) (node (lf 99517413499013) (lf 14832771277) (lf 16980598971) (lf 109962437656616))) (node (node (node (lf 22541666164743) (lf 16913465468) (lf 22541666164743) (lf 22541666164743)) (lf 3288719401) (lf 6376087635) (lf 3391773)) (node (lf 7674638256168252833928) (lf 9224227824150620029082) (lf 193520556818512) (lf 3277149)) (node (lf 990895282853224602) (lf 113812943986823) (lf 13503584176538449985582) (lf 10201096216)) (node (lf 15503581351) (lf 14966989007) (lf 1153060609606910140) (lf 126455917625396))) (node (node (lf 110511187370119) (lf 3557187603) (lf 68725987057741) (lf 3260715)) (node (lf 1237015) (lf 1432213954964701230) (lf 1603336999258325028) (lf 3408231)) (node (lf 10805813393) (lf 1477220814650114056) (lf 140753462198448) (lf 13087506460)) (node (lf 828755251310133384) (lf 12396576851988690042896) (lf 141304359002361) (lf 1925187)))) (node (node (node (node (lf 1409359877) (lf 15772336214) (lf 1409359877) (lf 1409359877)) (lf 12685025453) (lf 5839151123) (lf 3350935)) (node (lf 112709673787525) (lf 12416508055) (lf 1826911) (lf 3547567)) (node (lf 13745439023113) (lf 1859779) (lf 1925227) (lf 3391869)) (node (lf 55528357437477) (lf 1794243) (lf 17181909176) (lf 15302156388))) (node (node (node (lf 4765048839) (lf 139653278580836) (lf 4765048839) (lf 4765048839)) (lf 4228243471) (lf 1540282755446358038) (lf 3326229)) (node (lf 44533509398537) (lf 136901614182553) (lf 140202699612375) (lf 3293515)) (node (lf 14698111123) (lf 1630279) (lf 15906676941) (lf 117657408552976)) (node (lf 8412490009117514285188) (lf 15906611405) (lf 9372081034554964132026) (lf 126455112319016))) (node (node (lf 22541666164741) (lf 3288670225) (lf 14832853203) (lf 3227943)) (node (lf 12013723795) (lf 103915996946589) (lf 1153045214564941984) (lf 3408225)) (node (lf 12819112091) (lf 127008023109831) (lf 17114718415) (lf 123155503644696)) (node (lf 10920688686960707141640) (lf 16040714439) (lf 2089087) (lf 138550545711156))) (node (node (lf 110510650499205) (lf 1532083) (lf 12839366271999406604316) (lf 3211569)) (node (lf 1252047976952643590) (lf 1564847) (lf 125909249589412) (lf 3178861)) (node (lf 15100813457) (lf 114912455614601) (lf 140753327751344) (lf 125354795368476)) (node (lf 876591) (lf 114912858284177) (lf 141304358969569) (lf 16912449603))))) (node (node (node (node (node (lf 1204357) (lf 123158724870216) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 14027432137) (lf 17249018081)) (node (lf 110511187435657) (lf 169328347856916) (lf 16980353243) (lf 3506485)) (node (lf 10268893319) (lf 2621502) (lf 61029808136231) (lf 3285391)) (node (lf 303139) (lf 114362699792520) (lf 811059) (lf 11274616867))) (node (node (node (lf 9463472261) (lf 126458870415456) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 14430134419) (lf 3547567)) (node (lf 918828892453707908) (lf 104465954029718) (lf 69825498701903) (lf 3293511)) (node (lf 828750302635278472) (lf 11953940559313576148996) (lf 1941739) (lf 3359103)) (node (lf 55528894275589) (lf 7315529805) (lf 8523849851) (lf 2031779))) (node (node (node (lf 13355835527) (lf 139653412798566) (lf 13355835527) (lf 13355835527)) (lf 11745419407) (lf 118211594469526) (lf 3375385)) (node (lf 114909770817679) (lf 12685107379) (lf 17114587343) (lf 3408215)) (node (lf 1279072873654468628) (lf 56630687948871) (lf 139104127590605) (lf 138548129792016)) (node (lf 10846892702916925472774) (lf 6376005711) (lf 1711436586065690716) (lf 139649252048936))) (node (node (lf 40134926016521) (lf 97318390276241) (lf 14967070875) (lf 3424553)) (node (lf 29139004465171) (lf 1135011022429913260) (lf 6913040483) (lf 3375461)) (node (lf 855771900466610318) (lf 7896134315035445444742) (lf 140203773255855) (lf 16644243480)) (node (lf 101716168335525) (lf 1712209) (lf 141304358985951) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 16644636744) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 15101206729) (lf 3195139)) (node (lf 7379454317793767399558) (lf 846777897163571364) (lf 15101304989) (lf 3350935)) (node (lf 14429642899) (lf 565315) (lf 127008828350631) (lf 3359091)) (node (lf 1351843) (lf 12175328519692063703106) (lf 2056403) (lf 1335363))) (node (node (node (lf 13221601413) (lf 138553498501216) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 1802450) (lf 3244301)) (node (lf 96216999387271) (lf 16711622837) (lf 140202833862875) (lf 3457353)) (node (lf 1269787) (lf 15369576645) (lf 1941613) (lf 3506559)) (node (lf 125905692598437) (lf 7315628109) (lf 8523833403) (lf 98967321215016))) (node (node (node (lf 7305658333200028598407) (lf 16913358972) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452239) (lf 6376104027) (lf 3490073)) (node (lf 7674638247921714299016) (lf 16845889723) (lf 1585320401457348688) (lf 3539287)) (node (lf 103914386186381) (lf 98531217785703672605851654) (lf 69826438291535) (lf 10939990040)) (node (lf 15503532199) (lf 7449862223) (lf 141304224522429) (lf 117659824472116))) (node (node (lf 92918464454791) (lf 797232803100295312) (lf 68725987057755) (lf 3162411)) (node (lf 29139004465157) (lf 1564735) (lf 55531981545509) (lf 3506533)) (node (lf 999903581619536014) (lf 1646665) (lf 17248936113) (lf 92369446043676)) (node (lf 6789194545579406164104) (lf 44535388905489) (lf 1153061709118423230) (lf 15302418532)))) (node (node (node (node (lf 873787397950718084) (lf 125358687682646) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234853) (lf 8265082710607389065360) (lf 3293443)) (node (lf 9887797121270329483268) (lf 103366442524836) (lf 14832738461) (lf 3473729)) (node (lf 1761431) (lf 1614019) (lf 127008761233574) (lf 3187075)) (node (lf 1351717) (lf 1695939) (lf 1728691) (lf 14362632278))) (node (node (node (lf 4764803079) (lf 15772450916) (lf 4764803079) (lf 4764803079)) (lf 7449485359) (lf 1761367) (lf 3522833)) (node (lf 13892706439) (lf 101716973658265) (lf 140202833862863) (lf 3195211)) (node (lf 12550643867) (lf 13758931077) (lf 13429720636300764741676) (lf 9663963152)) (node (lf 125906229502117) (lf 14832738501) (lf 17114816731) (lf 117659019165736))) (node (node (node (lf 40133852209159) (lf 17047683198) (lf 40133852209159) (lf 40133852209159)) (lf 3288719377) (lf 6376087579) (lf 3490077)) (node (lf 1204243) (lf 103916399665309) (lf 193520556802128) (lf 3342685)) (node (lf 990895282651873420) (lf 127008023060679) (lf 17114718439) (lf 13087473688)) (node (lf 15503515783) (lf 16040730831) (lf 1153060609606779068) (lf 12080472116))) (node (node (lf 110512261111943) (lf 1482931) (lf 53332555702301) (lf 3309867)) (node (lf 47830433718291) (lf 1564859) (lf 130307497435301) (lf 3424615)) (node (lf 15100813469) (lf 1477224663142154248) (lf 130857723101360) (lf 109961632350236)) (node (lf 828759099802173576) (lf 12396644407632502292496) (lf 17249067261) (lf 1597547)))) (node (node (node (node (lf 2483101701) (lf 16644751446) (lf 2483101701) (lf 2483101701)) (lf 11879686285) (lf 1761491) (lf 3416479)) (node (lf 95118293082253) (lf 12819161239) (lf 53332690034775) (lf 3178821)) (node (lf 153933305790484) (lf 1613893) (lf 893035) (lf 3416479)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 17181909176) (lf 15436374118))) (node (node (node (lf 10134560903) (lf 15435915366) (lf 10134560903) (lf 10134560903)) (lf 7449600047) (lf 1540278906820018198) (lf 3211543)) (node (lf 10035244958226898321416) (lf 1116994424494424216) (lf 14967070935) (lf 3342667)) (node (lf 14698373275) (lf 47834058006599) (lf 15906676909) (lf 123154966773776)) (node (lf 8412526037914533249156) (lf 15906480269) (lf 2072701) (lf 11275165736))) (node (node (lf 40133852209157) (lf 11215841098488869093392) (lf 16846135515) (lf 3309863)) (node (lf 14161207443) (lf 139100905971885) (lf 9445746397716005126304) (lf 3440993)) (node (lf 12819112087) (lf 118211393151111) (lf 17114718383) (lf 125354526933016)) (node (lf 1333091880732508196) (lf 13893165199) (lf 1720444884832075870) (lf 139650057355316))) (node (node (lf 92919001325701) (lf 1466515) (lf 12839492372788972978204) (lf 3375413)) (node (lf 10268893331) (lf 17114325167) (lf 1062975421309026468) (lf 3309933)) (node (lf 123705863938201) (lf 114362699792580) (lf 1007715) (lf 126454307012636)) (node (lf 10994736881380318609442) (lf 15101206735) (lf 17249067233) (lf 16913031292))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10ea42dc3410875 0x1b7a42ec3470946 0x2186325885f8e2a 0x9dc151486389a2) (w 0x219e2d385e290cb 0x1ba2434c5810bc5 0x1b14220486b8e3e 0x21b609186470c52)) (q (w 0x1aa4437c7290d89 0xd041ba844110e3 0x21d638f871c90e7 0x13442e088778dba) (w 0x21ee298847510f3 0x21f602a805d0005 0x17aa43fc5950a29 0x108421748818b1e))) (q (q (w 0x10f443786469107 0x221e2c4843c910b 0x174c444c58f085d 0x22362d885d29117) (w 0x10c2447c7290e4d 0x3ac14348918662 0x142244ac5891127 0x1c7c32a489789ce)) (q (w 0x1a4a44cc6dd0cab 0x1c6435b489b8e3e 0x227e2d885d6913b 0x1c9c450c7290db5) (w 0x1c3c2c548a389aa 0xaec3e1470f8c52 0xc0c10642b7856e 0x229e2fa859a914b)))) (q (q (q (w 0x1b2a454c7150d05 0xa9a455c6f90e1a 0x161427a48ad8602 0x22c618082a2915f) (w 0x10ec450c8a10d89 0x22d637186e09167 0x226c34048b78d32 0x22ee1ab84469173)) (q (w 0x1cba45ec5810bbd 0x1c7c36e48bf8c4a 0x230e195842c9183 0xadc3d782bd0fb5) (w 0x23162d885d4856f 0x3ea463c7290d21 0x5cc0b348c98c7e 0x233619584349197))) (q (q (w 0x138a467c17302d1 0x14ec2ed48d1881e 0x186630c864491a7 0x1af2312c6250cad) (w 0x7fc1c786770db2 0x235613d82908c8b 0x19e60ff861d0cf1 0x13d246bc41f085d)) (q (w 0xb842eb48d98b0e 0x23760b9812891b7 0x10ba320c7130c81 0x125c1cf48df8932) (w 0x86c10648e18912 0x239638f868091c7 0x1fee3d387fb002d 0x10d2473c359088d))))) (q (q (q (q (w 0x832474c32b092e 0x231c39342f985f2 0x23ae45c830a918f 0x1bca476c17f0251) (w 0x23c637388ef8e52 0x15ca479c5ad0bc5 0x165c15248f58a76 0x19de33b81fe91ef)) (q (w 0x23e60bd84bb09c1 0x23ee22d83b7073d 0x23f62a182690af9 0xa9247fc4790295) (w 0x2012480c1910326 0x1c82481c35d06a6 0x171414388a99152 0x10ba482c0eb08f2))) (q (q (w 0x1c5439048e191c2 0x242645485c4920f 0x1712485c3b70861 0x2084486c5a708f2) (w 0x1c842fd86011046 0x68414586830c42 0xe7a487c1cf0f6e 0x10c421a8421077a)) (q (w 0x243c40b832f09f2 0x166c40e87cf01d6 0x244622f8598921f 0x238421088e9073d) (w 0xe241da84349227 0x21c09449158656 0x246620f8444922f 0x23ee21888fb085d)))) (q (q (q (w 0x17ec3b5491b888a 0xad41578752923b 0x1d9414e891a923f 0xc1a48dc41f056a) (w 0x226c38e49218d22 0x1a52491c3071137 0xc2c492c6670e2a 0x24a623384c8924f)) (q (w 0x24ae0b7816707b6 0x1d7c496c32f09f9 0x1c92497c1970342 0xa12498c5c50c4e) (w 0x24ce23c89099212 0x24bc49985a71239 0x1daa48ec6010ed2 0x10ec24e84a50be6))) (q (q (w 0x171438d86290d8a 0x1da423c891d0b06 0xacc14d87510c02 0x24be2cd85a10ea6) (w 0x24ba499c2af0b41 0x24742c484310b1e 0x166c15987510656 0x247619e87530b42)) (q (w 0x1084497c45f085d 0x24de14c8598926b 0x24741cf8421126a 0x1684489874b1266) (w 0xc641ab83530eb6 0x24763b2850f0a22 0x1da249ac49b085d 0x1b6c26884790c02)))))) (q (q (q (q (q (w 0x129421d86c50c52 0x106414d85f30ed6 0x166c2d0833d126e 0x24ee300859a9273) (w 0xf6c49c858f126a 0xc6421b83670732 0x24d60a1804d0996 0x24dc49cc41f125d)) (q (w 0x1d6c1ae841f073e 0x143c2888319126a 0x24d62d0891d0eca 0xd9c1c8891b0b41) (w 0x13418c89350722 0xb4c0b8491b923a 0xa7414d85fb0b7a 0xe641ef83db0932))) (q (q (w 0xc642c788e1085e 0x1d2c2cd85a10eca 0x2274381491b9236 0xbcc44ec553071e) (w 0x177c23a846f126b 0x1c6c39685c510ce 0x1b1436486290c42 0x1dac25285a70876)) (q (w 0xd9c1e183db0be6 0x166420c841f0eb6 0xcf418c829b0532 0x1da43aa8763009a) (w 0xd9c20f88e0926f 0x24da470c04d0632 0x143c28885030c02 0x247448d859b0b42)))) (q (q (q (w 0x24762fd859a9237 0x1ab2364c7150d91 0x24de36f86ad8e2a 0x24fe26a893d86ee) (w 0x18424a0c5b10bd5 0xc33989438e26 0x251e16f820c928b 0x251a4a4c7150ccd)) (q (w 0x250c35c42d985b2 0x177c17985529287 0x170a4a3c5a710ce 0xb4c2de494b8a5e) (w 0x253e2c885f2929b 0x135c4a8c8770b89 0x250e4a1838e92a7 0xa4a4aac57f09e5))) (q (q (w 0x129421d495784ee 0x151e2a384f892b3 0xb6e16d82e30419 0x186a4adc1a109e9) (w 0x9ec070461b8c3a 0xbdc111820c8c3b 0x9dc43282930522 0x257e13e859892bb)) (q (w 0xe224b0c6e30d99 0x6840ef496380fa 0x259e13e820c92cb 0x1a024b4c5a70b89) (w 0x21dc26b48c19182 0x134445b830690ef 0x22ce45984d092d7 0xa1c45cc8b9060d))))) (q (q (q (q (w 0xf4c2a2839e92db 0x25be18c857b0aea 0x15ca4a8c95109a1 0x1342110c57b0442) (w 0x8842a549719142 0x16e410642218ae6 0x25d644d85c292e7 0x25342cc49778616)) (q (w 0x172c43a8648929b 0x1b8c3584979824a 0x19424bdc66b0d63 0x184400146518c4e) (w 0x492309c61312fb 0x4dc0b5486390c6 0x2606031812292ff 0x1c2a4c1c06906e9))) (q (q (w 0x14bc2bb49858cf2 0x47a4c4c3e7130f 0xeb42e0498b81ea 0x263e1f38576931b) (w 0x26463b780690eed 0x6440ea89670545 0xa3e13b828e92cf 0x166242fc85f0ccd)) (q (w 0x8344b3827d059e 0x19b24c9c1d50322 0x189c344466d8c4e 0x1a264a281fe8c4f) (w 0x135a4a2c2af12ad 0x19cc0ff4995926e 0x265e2bf84f08ce7 0x8324ccc6b9071d)))) (q (q (q (w 0x172a16bc2dd05ae 0x17ec429499b9136 0x17ec3008858933b 0x268609c846a933f) (w 0x19224d1c5b70982 0x19924d2c6810e3e 0xa404649a790d6 0x26ae11182909353)) (q (w 0x1934357c70d0d5d 0xa3e157828e935b 0x1ce24d7c6950611 0x135a4d8c06900ca) (w 0x21924d9c12510c2 0x160c2f149b5855e 0x18343058002936f 0x183638686688c17))) (q (q (w 0x13f441d49b98c9a 0x11024ddc1970342 0x14b44b949bd81ea 0x16dc26085f292e7) (w 0x270638a864a937f 0x25c44ac49c38d2a 0x16c42f64971894a 0x154c1788984938b)) (q (w 0x26162ef85e3047e 0x271e09289a50511 0x10ba4e4c05f0249 0xce427e49cb88da) (w 0xc2c4e18122939b 0x274649281dc939f 0x1a6a4e9c0690245 0xc042f949319262))))))) (q (q (q (q (q (q (w 0x275e076812493ab 0x13542e182531311 0x1a4436d871b0616 0x27660d081e09313) (w 0x13418c891306cd 0x276e04f80d09227 0xa1c4eec5830b89 0x187c340871d13bf)) (q (w 0x25b24f1c6dd13c3 0x16642f9827105de 0x23824f2c4210b6e 0x261a470c91306ae) (w 0x17ec3c2491384a6 0x110445084d4930f 0x26b64d6812293cf 0x11e4482858912e1))) (q (q (w 0x9ac06849058b4e 0x27ae19c843493d3 0x18a433189d91076 0x25c400b86c508da) (w 0xc6420c842312b2 0x5c44a68069067a 0x3d42d0829b0532 0x17ec4cf84a510da)) (q (w 0xd4c1ed881100d2 0x64419e839907be 0x246c287804d0382 0x20840e787c5109e) (w 0x22544ac494d9276 0x18a430f86c50d02 0x25624f6c6470c92 0x188c36286ed115e)))) (q (q (q (w 0xa2c33f86850c52 0xc7c197883b0342 0x18c3a384130712 0x267c4f6812500a2) (w 0x23841b3878301d6 0xcf418c8821129a 0x1f14427891b009a 0x20ea457c93b039e)) (q (w 0xa2c4ec89bb066a 0x187c31186810cd2 0x24e4324864d073e 0xa640758599024a) (w 0x23842d080690f06 0xd5c1ae841f1022 0xc6442787c5115e 0x73c49d850f0382))) (q (q (w 0x14b447d46239236 0xa7414c84450b32 0xc641ae841f0b42 0x119426446698a1e) (w 0x10c22f3c3db0bce 0xe7a457c58f0656 0xc641b388af125e 0x22be2c7852d009a)) (q (w 0xa8c10185e90b79 0x16442c7852d1326 0xc2c129857691f7 0x24be32586210d2a) (w 0x55249cc0690edd 0x9bc4c881570192 0x16f410182d30596 0x24bc09185fb0aee))))) (q (q (q (q (w 0x17142e1846d0a5e 0x32607a85a50a5a 0x15dc2de82030a95 0xce4497c52d0bf6) (w 0x162421f873c929b 0x65c0168285019e 0x135c05e892f09fa 0x5c4a6843308da)) (q (w 0xc2c0288253021a 0x1a4c36e86830246 0x187c31086c50c92 0x1c6c38e87210c52) (w 0xcf418c80f50192 0x5340b740c98b1e 0x10bc24d814d82e2 0xd4c06488fb0536))) (q (q (w 0xe441cc83df07a6 0x132c2c785e7115e 0x143c288804d0322 0x246c0ea81cf1276) (w 0x20f2064c6690c46 0x65c0d0829b89fa 0x160c2d382850f8e 0x94c2bb852f0b86)) (q (w 0x19fc348871b0616 0x5bc0ba87488bcf 0xc1c18582ef04ba 0x27640cb829a8c53) (w 0x18843408667050a 0x18a434986950c3e 0x16042c1843f01ea 0x20f43c284f91296)))) (q (q (q (w 0x199c09289d901d6 0x1c7c38a871d0c96 0xa6e03486930d2a 0x3440698027002d) (w 0x94c3148175021a 0x187e185825d0e92 0x1e14075847912f1 0x94c2bb852f0c3e)) (q (w 0x208c034829b0616 0x6440e087c71026 0xa6e2f387290d8a 0x241409280691009) (w 0x3d40b7461f81d6 0x1de403481750246 0x10ca310c8050e7a 0x134420c862988da))) (q (q (w 0x1c7c36e84a512b2 0x187c310464b8e3a 0xf7c1ed833d04ba 0x192448d835306ba) (w 0x14bc2e1871d0e3e 0x14441e982530aee 0x192c3db86230b4e 0x94c2bb852f0b86)) (q (w 0x1b14183830b05de 0xa6c2d385e70e52 0xf4c1ef835d06a6 0x143c288891b07b6) (w 0x188c19e8319009a 0x129429989848c3f 0x169c3c387b70f76 0x106421946218a3e)))))) (q (q (q (q (q (w 0x205c03489d88c97 0x18843258959100a 0x1714297846d09f2 0x1c5438e86670b86) (w 0x187c34986950e3e 0x1b14393829b0b4e 0x140c0e085e70e52 0x143c0268319067a)) (q (w 0xf4c1ed83c30a22 0x246c1a9835d07be 0x1f1a14dc5fb0c46 0x204a2f3c7b7094a) (w 0x187e1a98903094a 0x13442fd85e71306 0xd7419e86ab0dba 0x188614d831f1236))) (q (q (w 0x13ec3e3895b1079 0x14bc14281970bf6 0x172c2c1857f0b4e 0x1a04374871d0b8a) (w 0x188c28786210e3e 0x1662310c29b063e 0x2762325c42304fe 0x199e034898312f6)) (q (w 0x1c4c07b80f912f9 0xe3c25286b910da 0x1e6c3f68835102e 0x199e0348667107a) (w 0x1ca43818727128d 0x169c35b89890e32 0x204c30f8681871e 0xf0c28187e1101a)))) (q (q (q (w 0x179c340461f86a6 0x199c3d887bf0f8e 0x5c19c80190c3e 0x11bc06485fb0c96) (w 0xc7c310847908ea 0x6440e086230536 0x13418c833d0a06 0xd741e185110a1e)) (q (w 0x106c4b8429b9236 0x169c4a8461f88de 0x4d40704621894a 0x108c340c27f0ccf) (w 0xc00c80170d07 0xe3c35c87130c22 0x188423c84750ee2 0x3d407b80f90c3e))) (q (q (w 0x17ec3ef84a510da 0x1f5c3e687af00d2 0x1f3c3ee878b0f92 0xc6419e81910536) (w 0x24cc49d891b009a 0xa6e1a9835d0786 0x1f7a308c2fb0be5 0x73c14d461f8bf6)) (q (w 0x19a41b3429b8b36 0x19a6026829b0632 0x171a30fc4a50c3d 0x15dc3ef852f0b4e) (w 0x97439d84130bf6 0x1a64391830b04a6 0x187c26886e10dc6 0x1ebc470877108f2))))) (q (q (q (q (w 0x24cc28887cf0fb2 0xacc1ab829b0b36 0x277a2e3c6690b42 0x21f230fc7230d0e) (w 0x21443d588011286 0xcac1cf89e50bce 0xf9c24e84a30712 0x14407b84570752)) (q (w 0x51c0a584d709a2 0x195c3708125023e 0x241430f86e30c9e 0xcf40758479121e) (w 0x24cc288850f0632 0xa6c48d82b306ae 0x115e2e386690b42 0x10d232bc971130d))) (q (q (w 0xcc432b86b988da 0x192c2cc80170832 0x238422b80c90ef2 0x143c18c833d0322) (w 0xa6c2cd829906ae 0x171c33485a1009a 0x1ae44b8899c8193 0x166400b84190662)) (q (w 0x324296881d0c96 0x143c18c833d0322 0xa641ab804d0b36 0x1f72064c6690b42) (w 0x24cc2cd80c90c46 0x22dc26b40c99276 0x115e15a85a08537 0x1ca433140c98192)))) (q (q (q (w 0xaf615e85a08a1f 0x166a2e3c42311bd 0x4e40aa4623933e 0x19a645c82848caf) (w 0xb4616982d10b31 0x1842164c2c905cd 0x91c05d42d38b72 0x184612e830a8177)) (q (w 0x247a362c2bb0b41 0x88c17546e18236 0xba410182ec8dd3 0xbb6157859c85d3) (w 0x10d238ec4b51231 0x181c41847ab863e 0x166c2fd859b0192 0x22be20f843090fb))) (q (q (w 0x5c245cc7290dcd 0x238617b810d0276 0x23ee15a81050545 0x78a482c58709e5) (w 0x2c4069490f80d2 0x1c9e45c87269237 0x219a45cc7150e59 0x13a428b48bf917e)) (q (w 0x1bae48386ea925f 0x109c22349078b86 0x107c22349438222 0x252e25d85ee928f) (w 0x2536025804d0549 0x19124bcc22502b1 0x14324bec54f0aa2 0x21c41ba49878b0a)))))))) (q (q (q (q (q (q (q (w 0x264627485149313 0x13ca202c40509c5 0x14cc0ce85c90dd6 0x22e645c86f68b93) (w 0x138237cc70d0df1 0x143c379499387fe 0x153419e851a8a1f 0x70407a82a48a37)) (q (w 0x1bb638686ec8de7 0xa4c14882c50dd1 0x267605882508dd3 0xb524ddc1d50541) (w 0xc7c27a49df826e 0x27b629d85d493cb 0x145a471c24311c5 0x165414949ef8086))) (q (q (w 0x186e30d800293e3 0x34a4f9c0b102dd 0xbfc17c49f5815a 0x27de10382ea85f3) (w 0xa824fcc1b90525 0x91415249fb8492 0x142a4fec27710ca 0x26ac14949ff89ce)) (q (w 0x1a6e34e869a9357 0x352432c2f910c9 0xb40ac4a01882a 0xd04273850c9407) (w 0x25764fe895c940b 0xf924fec25d0e89 0x22fc3664a078166 0x12602482a08d9b)))) (q (q (q (w 0x10ba37bc7150ded 0xcb427c4715891a 0x13a428948bf8a7a 0x282e082812a9413) (w 0x25ca506c5a70bc1 0x283e2f885ef0abe 0x22962ab82d3114a 0x17ba508c58d09fd)) (q (w 0x284e4b9820d05f6 0x285601682250379 0x285205dc0450175 0x14b42de4a15831e) (w 0x15a629485688b7b 0xd921b6c31906d9 0xc641b443658632 0x13ae18e84ea86d3))) (q (q (w 0xcea1b3c31906cd 0x6440ec433b862e 0xdae18c836a83b3 0x6f22a5c5270a95) (w 0x63c0dd41bd831e 0x6fe0c781be8377 0x14e2471c18f11c5 0x147c29b45398a3e)) (q (w 0x71e0c481c68a6f 0xc9a0e4c1890391 0xc3c1944327861e 0xd36188834c8653) (w 0x15521a7c311069d 0xc3c19245558a42 0x154e2908552864b 0x16820d4c1870351))))) (q (q (q (q (w 0x180c2cf4a178566 0x25be102896e9433 0xa4bec52112f9 0x183c00146178c2e) (w 0xe30a80028c1f 0x7fa30ac66f03fd 0x19d40ff466f8ce2 0xb0e34582c283ff)) (q (w 0xe3a338c6b5071d 0x1aec1c746758d6e 0x1ad635e838e8d17 0x11621c7c6bf071d) (w 0x1c442c544598da2 0x116639484588b17 0x18d22c5c71f0b15 0x1b8c32746358e1a))) (q (q (w 0x18de34e86368c9f 0x1852161c69d0585 0x1c5c33846158e2e 0x183e38c860e8ce3) (w 0x19d2337c7190cdd 0x1c4c32e46758e32 0x1a7638986a48cbb 0x7fa001c7070005)) (q (w 0x1c1c34541ff8e0e 0x18ce36c86328d17 0x1a82329c6d90ca5 0x1b6435346a18db2) (w 0x185e36c86168d4b 0x1962353c6d90d69 0x1a3c33046598d1e 0x18f6347863c8cc3)))) (q (q (q (w 0x5a1cbc397002d 0xc5c00b431b8636 0x1a3e3fb8016862f 0x5a186c30d002d) (w 0xc7400b43198632 0xe4e1c98016863b 0x5a1cec39d002d 0x1fbc00b46b58f66)) (q (w 0x1aee3f180168d6f 0x5a35ec7ff002d 0x1f9c00b46bf9006 0x1b663f980168da3) (w 0x5a371c757002d 0x1f2c00b47078fd6 0x5e3ba80168e1b 0xe7a00ac015073d))) (q (q (w 0x2c1cf47118f22 0x46008839e8017 0x13aa1cfc7a30e21 0x1e8434744eb832a) (w 0xc363c7830c8d1f 0x1ad218ec1950639 0x1e7435b46b58f12 0x1aee3ca86ba8d6f)) (q (w 0x1afa35ec7a90d79 0x1e5c36846bf8f5a 0x1b663cf86d88da3 0x1c1a371c74f0dc5) (w 0x1e3438647078f32 0x5e3b680168e1b 0xa12388c967054d 0x1a22389c1a111b2)))))) (q (q (q (q (q (w 0x67c38bc27504e6 0xe2238cc28b050e 0x1ca6207871f865e 0xa4c4d580290379) (w 0x239443587128eaf 0x4400a87fa8e27 0xc5a3b6c84b0016 0x1fea3bac10701fe)) (q (w 0xa1207fc10701fe 0x9a4172478f920a 0x176c2e9857d0b6a 0x8ac2eb47918a76) (w 0x26ac17582908f2b 0xa8a2dcc5910b72 0xeb4322479f85f2 0x13cc27a851f042a))) (q (q (w 0x1f341a087d4875b 0x10741a186128f43 0xc5a3d1c43d0882 0x1ece21a842f0846) (w 0x1f2e2ab81cf0a29 0x1f8e34286ed09e5 0xa123f3c4990bb5 0xc7c21947eb91d6)) (q (w 0x1fce50a81588fdf 0x1a223fbc99506f1 0x17ba344c1c3038a 0x128447947ff8b62) (w 0x236607481249007 0x77a13cc27913bd 0x382475c189030e 0x4d413d8427021e)))) (q (q (q (w 0x3f4001864291e7 0x1342482c03901fb 0x12f43b649678942 0x26564e287ff07c2) (w 0x175a50dc1970529 0xc31d4a1d8b6a 0x259e23889668007 0x241250fc3bb014d)) (q (w 0x48c0f180e301d2 0x24163368651024a 0xc2a510c41f11bd 0xedc3b64a238d36) (w 0x107c46f8780944b 0x26541de85d6944f 0x230a4cac5b1118a 0x12fc3b648c3892a))) (q (q (w 0x38c30b4a298986 0x2c00886be9457 0x1f406a4a2d90a6 0x1c44fa4a2f8132) (w 0x14942e1884c93eb 0xbc19d4a318a3e 0x28ce0ac84330776 0x239a51ac5250b81)) (q (w 0x16ac2e248e7822a 0x28bc4fa87fa946f 0x28e623688d693eb 0x28ee08781150ff5) (w 0x28f611a82370bc1 0x78251fc2770529 0x194402a81230072 0x1bf429c4a418cda))))) (q (q (q (q (w 0x290e10a851f0ce2 0xfd4360c6710d81 0x14e610a8538948b 0x8c192861b0d45) (w 0xbf44ce4a47861e 0x292618087fe933b 0x260a525c1171231 0x13ca526c311061e)) (q (w 0x147c51a4a4f8a46 0xe00180f2946b 0x27fa079c03b0a19 0x142211bc2370466) (w 0x3ca1e5c3cb079e 0x8c27a40f38072 0xc961d1832493ff 0x782528c4e709e1))) (q (q (w 0xfa44cc4a5380d2 0x1b54071847e94ab 0x295e4cc868b0c26 0x1c0252cc1170551) (w 0x14e628f85390cf2 0x296e29285210bbd 0x297617885af0bc5 0x3ca52fc3af09e1)) (q (w 0x107c2194a6189ce 0xc1a532c31f14c7 0x14bc2e94a6785de 0x13541e485de94d3) (w 0x147c5274a6b894e 0x29b629985c2949f 0x170a537c2f1060d 0xfa41bb4997932e)))) (q (q (q (w 0xe06c800294e3 0x492539c031062d 0x25545364a7580d2 0x286c5204a778a66) (w 0x29e610a85ca9437 0x79253dc5570be5 0x22ea53ec1a300ba 0xe400148bb883e)) (q (w 0x23ac0f18123024a 0x4944dc81e494ff 0x2a062ab85189373 0x28fa2bfc57f14d5) (w 0x63c53947f38fe6 0x29ce3828552947f 0x126a541c5af0bc1 0x2312542c431076e))) (q (q (w 0x2a2616f8a878a86 0x2a2e059840301a1 0x100c2ac835d07c9 0x227a546c4c30166) (w 0x704154489f8bee 0x5418c4a8f81ea 0x1a9c37f85369523 0x2a4e38585528dff)) (q (w 0xc30d8967071d 0x157c16c4a9581b2 0x95412c8676952f 0x156c0ea85149533) (w 0x2a762fb8a889537 0x5400580110da1 0x5d43a24a9f903a 0x135449b83789543))))))) (q (q (q (q (q (q (w 0x2a8e34d8a6e926f 0x2a96348888f0bc5 0x27d2553ca39103d 0x292c40f49f582ea) (w 0x1a3417a4aa9893a 0x1db4206857685eb 0x13ac2ab85f3097a 0x19141e1841f0b32)) (q (w 0x16a4177852f0a62 0x254418385cb0b4a 0x215c13b87f91096 0x1d1412986e50d36) (w 0x21d451b825504ba 0x212441c84d10dba 0x2aa440f82590f4a 0x1344372869b0616))) (q (q (w 0x24940f144bd9552 0x241453f468d8612 0x1b9419186510cda 0x1fde03484d70fee) (w 0x12f42d38aa912a1 0x16342f944bd954e 0x29fe51d8444920b 0x10c423383511449)) (q (w 0x4440708943085e 0x9dc53f88e70ff6 0x17ba233c41f1122 0x16c42fb8a8905f2) (w 0x250e34d830691cf 0xddc3228aa30d65 0x112c3c0833d08ee 0x21243d2841f1442)))) (q (q (q (w 0x1a412a82590ff2 0x107c2254a25901e 0x1acc1bb833d14ff 0x1a42668a251446) (w 0x1284253849d101e 0x24f649e84d6944b 0x186c27381c50a19 0x1db41ae884301d2)) (q (w 0xc7c5318495090e 0x48c092837501b2 0x1a5447789c10d5a 0x28843c083070d22) (w 0xfb41c7864505e2 0x107c225833d127a 0x20e43fc88490f4a 0x288612c825500d2))) (q (q (w 0x4940f180391529 0x1a544e089490246 0x1b941ba83230616 0x288c19e83ed0d66) (w 0x107c510844b0fee 0x129c2508117144a 0xa0424e88e710ae 0x212c42487a50f4e)) (q (w 0x20e425e88550ff2 0x1fde40f880f00d2 0xbe44e28a971329 0x212c3d385f71512) (w 0x2a9418348e790aa 0xbc42d7c5af132b 0x7040f04a218c8a 0x2a263368a258552))))) (q (q (q (q (w 0x288454ac471144d 0x24da510c3a507d2 0x21243d28a2114ca 0x96423688550ff2) (w 0x1a4473885704aa 0xe452b48e7901e 0x48c0928a7d03c6 0xc2c34a89c11292)) (q (w 0x21243d28a9500d2 0xfa441c88550ff2 0x288c37284d5074a 0x1912473c80f11ce) (w 0x14344214a2194ba 0xb641ba81d509de 0x7045208a1b0076 0x1e9c17782a901fa))) (q (q (w 0x9dc3fc884b0f4a 0x48c09280d901ea 0x3a418380690ca2 0x194409288ef0d36) (w 0x1b7c3568a2700d2 0x239c26886e50db6 0x12f442a881f0fee 0xc1a25ec80f1072)) (q (w 0x492277c9c10d2a 0x16d42ec47f79386 0x12f4233881e91cf 0x1934357837888cf) (w 0x1db225ec12307e6 0x16cc3b64a1b892a 0xfec203876c944f 0x10c41db833a9483)))) (q (q (q (w 0x5d40664a57885e 0xe6405984030936 0x248e491896894bb 0x28fa233c93308cd) (w 0x11e44a84a658022 0x2a5e005833a952b 0xede2178431076e 0x2a962f5858d0a25)) (q (w 0x1a9a4bac975060d 0x1cc2553c4a70942 0x240c28c49439286 0x269c27a49038ab2) (w 0x214c00a8a2c934f 0x2aa645b84d0945b 0x17ca555c46d09a1 0xfc426b4aad87ba))) (q (q (w 0x2ac623c84d0955f 0x494430c86109a9 0xd441ac8a909567 0x2a4613280d086b3) (w 0xc2a4cdc99b0615 0x130c221489b9136 0x2ade0388386956b 0xe1a4d7c9c1135d)) (q (w 0x13aa55cc0710826 0x22d426844eb8a56 0x117e22f85bc9577 0x177a55ec4270635) (w 0x15741104abf8b4e 0x2b0605081588443 0x2b0e2a084951119 0x2b1613280b101a1)))))) (q (q (q (q (q (w 0x2b1e2af83030bd9 0xa424ddc2fd1375 0x165c14a4ac985ae 0x8dc1844a15942a) (w 0xc8429884f0846f 0x2b2e1dc833a89e3 0x14221e5c3cb09a9 0xf41a64acd8aaa)) (q (w 0xf241e28508869b 0x1c0c2aa43cb8796 0x34c01380d0959f 0x2b4e12d830a95a3) (w 0x145256ac5570a25 0x21f62ee851310fa 0x17a62f482cf0b79 0x1352321c64301f5))) (q (q (w 0x9c0534ad787e6 0x174a013c0d101a6 0x123421a4ad98c0a 0x2b7629d85d295b7) (w 0x24fa4f7c04113dd 0x1040964adf8682 0x228421e4ae1854a 0x17ec2d148a189a2)) (q (w 0x2b8e03a831a8b47 0x2282572c46d1141 0x172a573c9510b02 0x27c06a487790ee) (w 0x2bae210843295d3 0x13ea4c3c98710b5 0x1452576c53f036e 0x13ea577c5130192)))) (q (q (q (w 0x13a427c4af189d2 0x27ee12689fa95e7 0x2bd608681130d69 0x26d2497c1d7125d) (w 0x1102024c2770092 0x70415349b58682 0x2be62748aee95ef 0x1e8c07b80f90c35)) (q (w 0x142257dc999071e 0x143257ec4411156 0xd5c1bf4aff9156 0x2c0e12081d89603) (w 0x13ca4a3c119128d 0x5940a94b0589ce 0x106c450416582c2 0xc2a583c46f093e))) (q (q (w 0x103c2704a7994f2 0x2c26274859889c3 0xa5c148827b147d 0x1184234842e84f7) (w 0x2c2e2af85f088d3 0x10d2586c40f09b1 0x5f426d4b0f8662 0x2c4e20a84de9623)) (q (w 0xd4c2894b158c0a 0x5ba58cc563162f 0x155c2f540b98172 0x157425b85f08bd7) (w 0x23e62ff88f89637 0x2c7618a830f12b5 0x10ca58fc2270375 0xcbc2184b218672))))) (q (q (q (q (w 0x2e625c80b89647 0x2c962ae84c70be1 0x2b1a593c4990bb1 0xf6c2234b298b62) (w 0x5e448b4b2b888a 0x1ffe2fa87fe922f 0x10ba596c66503c9 0x2a14217490b9216)) (q (w 0x1a1437684f4950b 0x2cc64358b1c965f 0xdd2599c54d0a11 0x181c2cd4b358d5e) (w 0x2ce62458434966f 0x110a2fec5fd0b35 0x12c2224b3b883e 0x13ea59ec41f0886))) (q (q (w 0x189c1424b3f8a76 0x2d0e25c84d89683 0x1fa25a2c0650245 0xd7c2254b47966e) (w 0x2d261fd838886bf 0x10d25a5c48f09bd 0x108c2174b4d865e 0x2d462118b22969f)) (q (w 0x174a5a9c4b909b5 0x167a5aac42d0b1e 0x21bc21d4b578576 0x2d6e20f8b2296b3) (w 0x2d7620680a101a9 0xdfa594c5f71651 0xda42214b5f865e 0x2d8e212844496c3)))) (q (q (q (w 0x13e25b2c10b1231 0x2c7c27c4b678b26 0xe2258fc59309fa 0xad43fc4b69881e) (w 0x41e0838ae096d7 0x234a570c3010551 0x17dc2e948d38c0a 0xa825b6c5b10a76)) (q (w 0x16843fc4b6f8602 0x12342164b6b96d6 0x2dce0e782a496e3 0x7225bac17b0255) (w 0x253c5704b778cba 0x143428481c10a9a 0xe0603e8380929f 0x17fc1c883ff0441))) (q (q (w 0x9e617d82788443 0x994106897305ae 0xd8c55e4b7984d6 0xe3a224c449088a) (w 0x6ea55ec3af089e 0x13e41118b7b8062 0x143411d81c696fb 0xff450341c78a12)) (q (w 0x83416d88e687fb 0x4400a86e291cf 0x1872503c7650016 0xb340a04b7f8846) (w 0x2e0e17c89c49703 0x8ac5c2c2c50419 0xa1a5c3c5d70ba6 0x40c46e47178e2e))))))))) (q (q (q (q (q (q (q (q (w 0x2e065c0816891bb 0xa125c4c3c5069d 0x1a1a0c5c1870316 0x22ac2204abb9576) (w 0x219a5c5c341140a 0x13bc08f49439286 0x61c0c48a5289df 0x2e3649987a494a7)) (q (w 0x10ca5c7c2fd054d 0x7544c849e593ca 0x2e4629784f29323 0x2e4e20a818301a5) (w 0x1e6a45ec8bd0879 0xe2418f832f09ea 0x4920c6c18d030e 0x164c496479b80c6))) (q (q (w 0x2e5e2ab89c4972b 0x2e662d384a50bbd 0x24fa5cdc47909ad 0xfcc26b4b9d87e6) (w 0x14541ee8366973f 0x1e2c472818a9743 0x104c0c64ba3971a 0x9743c980510e6e)) (q (w 0x6244758a5303c2 0x1a143768665030e 0x2e8c5c6878b0316 0x61e3d282b30f0e) (w 0x61c3a682b50f49 0x21f20c3c7a50b42 0x180c2cd41898aae 0x636130891a8317)))) (q (q (q (w 0x11fa130c3d509c5 0x16044ac4737874a 0x277a3a6ca6b078a 0x146c45e478784fa) (w 0x102c2be451b8882 0x107c38a478b8a82 0x1e962a6898e8f27 0x1223aacb6b0ea9)) (q (w 0x17dc5cb4049855e 0x23ae526875490fb 0x220a4c7c51f1579 0x16c42dc49df890e) (w 0x8861cd82208b73 0x29721cdc21114ed 0x140484a4d8722 0x2243a2408f811e))) (q (q (w 0x139c4ad40898f86 0x61c0748a2a8123 0x28ae00a8a6492b7 0x236e24c888911b5) (w 0x294e0e2805503c1 0x167252ec5ff1625 0x3dc21f4a658566 0xa2253bc341083a)) (q (w 0xd042844abd965e 0x176a597c4e71627 0x291a5b5c54305be 0x61c092812301b2) (w 0x2e5e07b843c971b 0x2e2a5d1c341087d 0x13043b64ba581ea 0xd940274ba7898e))))) (q (q (q (q (w 0x942127c24f0ac2 0x98426e4ba98a9a 0x2eae2fa894084c3 0x124e205849309bd) (w 0x55412582291709 0x233e0b588cf02a6 0x177a1c0c3310701 0x19125c2c5ad0952)) (q (w 0x2eb60c384a90956 0x10ca2fcc5f91491 0xe942684baf8b26 0x61c4c24bb189aa) (w 0x25f60c3897c930b 0x1a2238cc1870e31 0x61c1d64689830e 0x182e0c3860a875b))) (q (q (w 0x186a307c1870c1d 0x61c309461b830e 0x185e0c386168c27 0x19e233bc1870ced) (w 0x61c3394679830e 0x18560c386148ce7 0x7fa337c1870cdd 0x61c3d141ff830e)) (q (w 0x3f60c380fc8f47 0x1912510c1871441 0x61c54c4645830e 0x291e0c38a469533) (w 0x14e2001c1870005 0x61c57d4539830e 0x61e0c3871695f7 0xe3a38bc3e90c89)))) (q (q (q (w 0x1a2c36a4bb39762 0x1c1239bc7370dab 0xf341a185530c26 0x1912382c85b12b2) (w 0x14625daca4504b6 0x2ede45d8357053a 0x2ee640b81a10f6d 0x15da5dbcbb70b41)) (q (w 0x86c2bb4bbb8ad2 0x443834bbd844e 0x2efe41580150016 0x281a5e0c61b071d) (w 0x16442e94bc3890e 0x8b41158158978b 0x19c4369847c978f 0x232630788c88da7))) (q (q (w 0x26620ffc1ff05e9 0x27e217ac4a3093e 0x6840f249f9855a 0x266434e834e9793) (w 0x2cf420f8b60869f 0xaa419e89bc8d3b 0x13ec5bd84f896c3 0x14ac293820516f7)) (q (w 0x162e20e858a9797 0x20ac30384150ae5 0x14ac293852915de 0x2f3e24784da979b) (w 0x8141378bcd1095 0xab414942058412 0x7a42d0420984ee 0x14ac294884b0a2a)))))) (q (q (q (q (q (w 0x262c15441e9840a 0x9be48e884a840b 0x21bc447886910b5 0x2f3650b884a9317) (w 0x2f4613982750d11 0x25241428a7d03be 0x1a4c34a853311ca 0x169c0d0830b12ee)) (q (w 0x18045e5884f106e 0x210412987f50a3a 0x166c3ec87c103d2 0x168415a82af0eca) (w 0x261a0efc84b179a 0x9bc42941e98682 0xc044a541df83be 0x147649381e484df))) (q (q (w 0x7a23b2c06903c9 0x167a0f4c86f11de 0x21bc5d1459f856a 0x71c30b865e924f) (w 0xe6c4be8b989297 0x21d44478a6f0616 0x1b6c237869b10d6 0x21ec4a886e50dba)) (q (w 0x169c3fa84a509aa 0x214c2958aef1082 0x77c48e857707ce 0x24ec42785270a52) (w 0x261e237897c8737 0x13cc2698a6d0a62 0x1bb445a87250a12 0x1a1c31382f111de)))) (q (q (q (w 0xa14334867f0d0a 0x111c0d0849d067a 0xacc08b87c11232 0x207420f859904e2) (w 0x139c49987d90736 0x169c2d087f50a5a 0x14ac5778841109e 0x24ec2bb83e710a6)) (q (w 0x149c29481df123a 0x24cc1598bca83bf 0x77e2d081df106e 0x166c0ef86071055) (w 0xe6e2cb842e83bf 0x134e42d85851625 0x2e6439686c90dee 0x2aa41854527894a))) (q (q (w 0x14ae3fb830a8a53 0xda2296c1a10509 0x3945e047c1808e 0x1fd613982848fb3) (w 0x2076253854f0bbd 0x10ea415c0230005 0x20de1a0841b0952 0x143237ec6150df9)) (q (w 0x185c54c46898d12 0x67412c81e49083 0xfde36083f6909f 0x108c13f810d0ccd) (w 0xde41d584d68ccf 0x297c26b46c187da 0x2a0a429c3ed0642 0x17430b4a5f85e2))))) (q (q (q (q (w 0x1a41bc4a83824a 0x2aa620e861286f3 0x2f2e07b80f90c35 0x1c725e6c5ab0b85) (w 0xd0c309471d822e 0xbcc178867697a7 0x77e0ef884a97ab 0x172a3abc757024d)) (q (w 0x11d4557484b874e 0x182c31c80f0955f 0x8e411f850a8c73 0x15407c81208473) (w 0x17e625d85f897af 0x2f2c30d834b087d 0x114e229870e97b3 0x12ac21d83cd157d))) (q (q (w 0x297625d8a5c8e1f 0x12ec18085ff0be1 0x8cc0e44bdb8aae 0x7825eec1e103ca) (w 0x684145403d807a 0x2f860d2828a97bf 0xaa25bbcb770ce5 0x75c28b4be38b2a)) (q (w 0x2f9e32d8bdc97cb 0xe3a5f4c1990515 0x8540f24beb8b5a 0x2fbe056804e97db) (w 0x7225f8c5571411 0xcfc1a0838f0cc2 0x19862e884fe8393 0xf2055c23d0155)))) (q (q (q (w 0xd40f0403d806e 0xf601e843f0072 0x8f627485570a29 0x2fce1a1805906e9) (w 0x8325fac58d09f1 0x77c388420d83be 0x25760ef895c8e23 0xb5a16dc1df05b5)) (q (w 0x77c45242d783be 0x238e0ef88e2914b 0xb6217cc1df05f1 0x77c50942d983be) (w 0x21960ef88649427 0x2a3cfc1df0f3d 0x77c008400b83be 0x560ef80148023))) (q (q (w 0x2a5a1dbc1df076d 0x77c5644a9783be 0xd660ef83589593 0x2e0a5c3c1df170d) (w 0x77c5bc4b8383be 0x239e0ef88e696f3 0x28aa467c1df119d 0x36446441df83be)) (q (w 0x2bdc0f04a2b8eaa 0x2fe6005870c97ef 0x26725fdc113054d 0x2ff60ea82650ab6) (w 0x2fe25ffc0150d79 0x1ad25fcc0150022 0x2c2a600c00b002a 0x301616c8c038606))))))) (q (q (q (q (q (q (w 0x40c05b8b8102dd 0x71e07981c68207 0xa1201bc037087d 0x445ff4b818b06) (w 0x2e042e24bff8016 0x301e2af82d89703 0xa4a604c343087d 0x13d2605c193031e)) (q (w 0x5e439a4c0d89ce 0x301444f473582e6 0x2c40654c058bee 0x30460298122981f) (w 0x55404f81370419 0x832609c2db02b2 0x5a60ac2fd05ee 0x5e00580150022))) (q (q (w 0x15d260bc1a50509 0x300260cc55704d2 0x44c3834c018022 0x85c1424c1b821a) (w 0x18141ff84de983b 0x30544bf820c983f 0xc1651e83049843 0x26261a089890875)) (q (w 0x28f656e853b17e9 0x1fea5bac10516e9 0x145a5fac113021a 0x3fc4324ba19742) (w 0x308e2ad851490cb 0x9e6106897304f1 0x307a612c4b90ed9 0x181456e4c1f8972)))) (q (q (q (w 0x262624e8988984f 0x2cba614c61305e9 0x26bc09148ab9156 0x159e2b385f2935f) (w 0x1db2615c6af06ed 0xc12616c4af096e 0xf4c1b6430585e6 0x47a617c3850712)) (q (w 0x22ac42d4c31934a 0x25364a683189157 0x25fa37ec6fd0a6d 0xffc3b6497f85f6) (w 0x30d617e82a89867 0xc1a61bc40b09c5 0x4e40a947f78fee 0x23ee18088fa9873))) (q (q (w 0x30ee1a583471781 0x34a61ec01f06e9 0xdc0904c3f8166 0xde07c86490d8e) (w 0x120e24184910ed9 0x27162b283031389 0x3106613858d167d 0x165413e8c230419)) (q (w 0x77a621cc150552 0x28f42d983ff0816 0x77e6138c410f22 0x12742528a4910ad) (w 0x217e42f81e48f23 0x1c62023c04706cd 0x156428c471997d2 0x310605a820c947b))))) (q (q (q (q (w 0x1fea622c45b0ed9 0x6e427e407580ea 0x269414543338666 0x28f61a98a3c988f) (w 0x151a60cc5431831 0x150c1064547865a 0x16d454d85db1893 0x832625c5d70b1a)) (q (w 0x8742ba4c4d85f6 0x99448d4c4f8a86 0x310c08983669237 0x5dc0ea8c1f0a32) (w 0x20403a4c1f85b6 0x2c5e2ac8b1680eb 0xb6c171855f1705 0x314e2b0857298a3))) (q (q (w 0x17ba4dbc8c7136d 0x2e0c17c855d188a 0x23142eb85430a82 0x23162fb85b10f4e) (w 0x13ea622cba71491 0x1a2210dcb7b0436 0x25f2344c27504e6 0x31562f185df05e2)) (q (w 0xb6c171855b183d 0x315e60a816e983f 0x1f8e29787e30509 0x1352388cc150e21) (w 0x1c9c5274c5987d6 0x18c4dc472794b6 0x282e15a8a0a98b7 0x317633286c70079)))) (q (q (q (w 0x48a62fc6a717a9 0x1a45594c6180aa 0x175c4e282da98c7 0x31961398644938b) (w 0x14aa61ac1d51869 0x15944c8452b80d2 0x319e0cc82848acb 0x1fea4b6c9b712d9)) (q (w 0xbc50f49b780da 0x27e613b89f8943f 0x29723c5c6050f15 0x85429c4a5d82fa) (w 0x23263aa88c88a73 0x314213cc2d704f1 0x302c4ae4c518bee 0xd3e188834e98d3))) (q (q (w 0x30ea081c00d0205 0x5cc4674c3b8622 0x93e2ad824e919f 0x26120e4c3430391) (w 0xe64081498594b6 0x93e124824e8207 0x144a0e4c3110391 0x16d46244c6b87a6)) (q (w 0x176e16d85d70bb6 0xaa2624c09917e9 0x12c46124c6d8b22 0x31be60185da984b) (w 0x308253aca750f85 0x2e0a4f9cc1513e6 0x17dc3d388c5180e 0x158c1fe48c5953a)))))) (q (q (q (q (q (w 0x4e40b543fd898e 0x25b64b683069707 0x19924d7c063135d 0x26045504c078e26) (w 0x1b3c236865102b2 0x284a550c43d1142 0x25042ae855f073e 0xc0c2b3455f8bea)) (q (w 0x26ac4324303898e 0x1e9c156827713f2 0x100620084de8acf 0xab413b81050ead) (w 0x120c61289928beb 0x102c61244838922 0x5ec24184e309ba 0x5dc61284de8907))) (q (q (w 0x150c62785d48923 0x17dc43e855705f2 0xfe45a944df8b62 0x13a45be8af087f3) (w 0x21f460c82f88eaf 0x6543e548658bee 0xf141a747cb90ca 0xaa417785e4869f)) (q (w 0x145c28c85950a9a 0x256421e833d01ea 0x2196252886f111e 0x832509c1130d7d) (w 0xc7250ec2d9143a 0x2d4e00880150016 0x215a5bec58d0bad 0x24ec41646238c46)))) (q (q (q (w 0x1a945c484d49833 0x83c3438bd5116a 0x684388896d0516 0xafc3ed87c31072) (w 0x13525c4c5031092 0x29ac3cd8bb1148a 0x1a1c447864f116a 0x684627c2890cfe)) (q (w 0x21243ed87c31072 0x31ce49d87a698e3 0x2e2263ac93b0ecd 0x317421e895901ea) (w 0xa2c33f88e510de 0x1f6c3e188390342 0x12941b7859b1713 0x16fc63984df0c46))) (q (q (w 0x106c2cd8c7098bb 0x31742c485810626 0x188c1b78c75094a 0x31762df8c7309be) (w 0x5f409280630e89 0x234414586870c9e 0x1f0c41c848d0342 0x317460c818b0fb6)) (q (w 0x18045c44c5d98ea 0x181460c84a506de 0x31cc26f862318ba 0x106c6384b898b7e) (w 0x12945c485890b02 0x180430287f91832 0x137c63a862318ba 0x188e2df836f18e6))))) (q (q (q (q (w 0x4925c4c8e50515 0x1a40d08c19988e 0x1f1c41e87df188f 0x219433f4c5d9026) (w 0x12642ed81d50516 0x13544b3834e98e3 0x22d401b89591762 0x19fc34388e510de)) (q (w 0x140c63887770516 0x313a01bc80d094a 0xdc2c485810836 0x1ed4404880d0342) (w 0xde25287cd0fc2 0x219417786470409 0x2a6c0ea896d0b2a 0x81624c84a50bb6))) (q (q (w 0xaa419e886f1379 0x165428c82ef0cfe 0x156c0ea896d050e 0xd3e24c85db1536) (w 0x189c09288951271 0x29ac49a47778ca2 0x2ec452d88690bbe 0x49249ac6e50e62)) (q (w 0x75403488650c8e 0x126410285db0f5e 0x25641b984d4840b 0x19fc343886f116a) (w 0x185c4b68bd517c2 0x17c3d887bf0f76 0x49407b80f900d2 0x261249cc4a5023e)))) (q (q (q (w 0xa2c18585830422 0x1a644ac833f050e 0x193c472886f111e 0x140c49c86490c8e) (w 0x9545104939894a 0x70442781e312ce 0x223c432860d0dca 0xfb4323864d0ca2)) (q (w 0x1a4631812507d2 0x1f5c3e987c90ee2 0x129410289390f5e 0x15ec132873a83c7) (w 0x156c63183e707e6 0x12641a785db0f5e 0x160449a4205894a 0x1a43d7434f8626))) (q (q (w 0xd3c3288777024a 0x78c2c4841b040a 0x31742528503006e 0x160c4c2403789be) (w 0x964472888f0512 0xfa44dc86490c8e 0x1a463181a1024a 0x1f6c3e18839101e)) (q (w 0x317425280370c02 0x203a01bc4df0a06 0x6845c441e38b36 0x29d43e188390c92) (w 0x166c3ed42058b36 0x2672102c2050eef 0x6844e3493584ca 0x81610281e29273)))))))) (q (q (q (q (q (q (q (w 0x18044dec6051059 0x31cc3118037040a 0x221408f403798ea 0xa22311c0f5040b) (w 0xa2613a80f71862 0x812442ca6b1309 0x61a102c41d01ee 0x271e5f0828b034e)) (q (w 0x317a53acbd5060d 0x318c2f28bb107d2 0x191c44784a5170a 0x1a409286510dca) (w 0xcbc29d84f88bcb 0x1e946314b8989d2 0x86c42b84a50bca 0x2124274853b09be))) (q (q (w 0x23945f487a70ff2 0x203c03481250c92 0x1d5c469421b9712 0x86c416848d0a76) (w 0x1f0a01bc0371276 0x1f6a01bc0371276 0xde63a80371276 0x2fba10dc5b30c95)) (q (w 0x75c1ad811300e2 0x17963728aaa89bf 0x1d5e2d887951119 0x17ca3cac41b12b1) (w 0x150c2ec45f38ac6 0x13523d2c71105b6 0xc4c4ac474d8e9a 0x2404388488d8622)))) (q (q (q (w 0x234e059816e8e23 0xf540694aab8972 0x1e425c4c0b302de 0x299c2f94c3194ca) (w 0x25b442b45f390ae 0x2dcc17782b3189f 0x16440e780f518da 0x223c28d4b738b62)) (q (w 0x215c08f864710de 0x30c42d88b7314ca 0x146e0e78b7d0bae 0x286a5b9c41b069d) (w 0xbbc6274a1b890e 0x162431182a915c2 0x832311c28704e2 0x1f2c42b42438486))) (q (q (w 0x285c0e78623094a 0x5d40c64623806e 0x2f14115820d05ca 0xbbc3a282a904fa) (w 0x146c1858307017a 0x14407a846d07ce 0x49408f84d109aa 0x73c6188a650f4e)) (q (w 0x127425285f2831b 0x11b42e68a1b09a2 0x215c5b9886485cb 0x146e3e581cf0a06) (w 0x129442b839b15c1 0x47c07a82e50a36 0x22d4349818d142e 0x1a1c47286270c9e))))) (q (q (q (q (w 0xdc0e786230cfe 0x63450b882c831b 0x285c3ed418d806e 0x2aea0c6c037031a) (w 0x2dcc21e42e588da 0x221c143439b894a 0x192432388e510de 0x180c532451b823e)) (q (w 0x1e2c1ff8a268b9b 0x8ac13488fd0ba6 0x1e9c0e78c4b1886 0x3d424685f38b9a) (w 0x23440b08b0c8c47 0x271c44a8c0882c3 0xbcc41c88e510de 0x77c3c086490c8e))) (q (q (w 0x203c60f811f09de 0x10dc62585f302c2 0x12343d387f91092 0x17e442b86230fb6) (w 0x30ac32641618b9a 0x634302816083bf 0x125400b4161806e 0x63624c8017890e)) (q (w 0x153428c887f16c1 0x160443485df05de 0x223c43784a510ca 0x17361d9833a89df) (w 0x1504461858f15b1 0x188e13982868be7 0xdc0b08a170ecd 0xa2c108830a806f)))) (q (q (q (w 0x1f2e24c89c482c3 0x176c54d8593085d 0x5f458a48658932 0x1e3e0d0878e910f) (w 0xe7c0088015062d 0xa9a461c339066a 0xc6c21948d183ae 0x440058a97002a)) (q (w 0x7542ed48fd873e 0x1e9c4328780938b 0x2712432c03701d6 0xc4c21d49c58322) (w 0xf345394a278622 0x1e8e22088bd0f46 0x29ce02b834310d9 0x219254bc1a117b9))) (q (q (w 0x15ac2ec49bd937a 0x164c611851505b6 0x1e0424c88df0b1e 0x2aee07581cf0f4e) (w 0x2e1440182f30e09 0x1c161f48afb0836 0x3d45fa802f1541 0x1e9c4dd87a505b6)) (q (w 0x10bc2c785970832 0x1e043e18499086a 0x1e9655d84a501d6 0x1e92382c4a50e09) (w 0x21944de8abb057e 0x183c5f347a5806e 0x26f63d5893690cb 0x29ca550c0f918c1)))))) (q (q (q (q (q (w 0x8fc4344a7381f2 0x1e8e3d188bd087a 0x26823d2c7a50fb5 0x2aee24c85b30842) (w 0x135257dcc330921 0x1ac445a86c10e0a 0xc6258ac4a514b6 0xcac2118421073e)) (q (w 0x10bc1a9835b0662 0xc6a5b0c3870712 0x108c28b89ef0322 0x10d4015837b0b26) (w 0x1e921bdcb61085e 0x223c3d147a59276 0xc7c4c147a390de 0x1e8c323812296c3))) (q (q (w 0xc1c1788a9896e7 0x10844614b7d8616 0x17dc2d887ca97cf 0x1e943d388570f02) (w 0xde49d803701d6 0x2eaa3e5c8610245 0x12545fc4861898e 0x2b1c5c384c1098e)) (q (w 0x1e342fb887d0bd6 0x1e9401b87df0b62 0x1e9620d843c806f 0x304a31cc7550c71) (w 0x259c52a4ac782ea 0x1d9a52acbb109aa 0x107421e4037806e 0xda5d5c6391456)))) (q (q (q (w 0x2b406640379276 0xc6c18b8b709813 0x440058015073e 0x138c13089df0816) (w 0x5ec130c605091a 0x1c4a5b8c03709c7 0x1eac3894c138fde 0x2a4e33c8a92983f)) (q (w 0x20b2611c53b15e1 0xaa25b8c93b16e2 0x2d9c5914c2b84fe 0x2baa5b3c53b065e) (w 0x239438c4c31890e 0x3ac03481250c92 0x313e075851a9897 0x279620c858513c9))) (q (q (w 0x2e240b3892902dd 0xbec59249298162 0x1d14032880e85f7 0x286c17d820c98bb) (w 0x2a745d38c051806 0x166217dc7a71586 0x64c0ca839f0842 0xc6c1638598953b)) (q (w 0x540058011041a 0x2c9426084eb073e 0x2ca42d887ff10fa 0xe64263855e858f) (w 0x175c1638b87153a 0x2b0c2d88b6d0eae 0x157443042c79652 0x1d5e2c489588abf))))) (q (q (q (q (w 0x1b9c313886f0a5a 0x7045d247ff8de2 0x492430c2a10546 0x9544dc41df83be) (w 0x3e40d080eb1896 0x2a76034834110da 0xaa413887e31789 0x281428789d88fc7)) (q (w 0x176c17e87e28a1f 0x2a7407a87850932 0x1eb427381a110da 0x7041a0880110a2) (w 0x306254ec0690a1e 0x26b41bb4b2981d6 0xb1c2af8bc2935b 0x2d5c3b58b571586))) (q (q (w 0x2f0e5b58c14974b 0x163c2c38b9115b1 0x21ac2468c130a5a 0xf842bc4ad98342) (w 0x2e4625785ea87c3 0x300a56cc8e515b1 0xc8c27a4bc5898e 0x1bcc5024c038346)) (q (w 0xd0443788ef0882 0x222c2a088fc8de7 0x106c5e0488b93be 0x277e0d08b2891fb) (w 0xffc18f898909b1 0x1c544458adb0832 0xffc5a144d9891a 0xc6a445c48d1116)))) (q (q (q (w 0x2dac50e439f873e 0x2c945e28c4c9313 0x13441f682f4943b 0x2dae3538a989687) (w 0x2f061008265004d 0x30161f6847709ad 0x17d2184c2550611 0x108c57145f582f2)) (q (w 0x312e587842f0252 0x131c626ca490f09 0x5e24c80170f0a 0x312a62fc4e70795) (w 0x8145414c4b82e6 0xbcc1844a8392b6 0x34411480268613 0x346132820c804f))) (q (q (w 0x230c00a831d0cc1 0x125424380110016 0x1e3c2c78a688cc3 0x25723c7c86b1826) (w 0x5624aec2ad020a 0x11fa50aca33142a 0x1745e5447f8daa 0x236602e88d88dab)) (q (w 0x1d32519c05d13ad 0x2f023a6c88f10de 0xb843f94a698162 0x1b244ac47f38932) (w 0x135453583c50e5a 0x9641854a6b894a 0xcee04c833a9783 0x304e2ef823f0aa5))))))) (q (q (q (q (q (q (w 0x1a7a434c58110d2 0x1fbc1ba4c618c16 0x1fbe42d83410832 0xd042c281c70881) (w 0x9944944c7190b6 0x197440e89989253 0x216c63885810836 0x223c52d88ef10de)) (q (w 0x161c4ff8a2a98e3 0xec60b8be1034a 0x16b421e843b130a 0x1dd4096403b8836) (w 0x2cbc41f4775886a 0x8ec56749ff8a42 0x27fc5978a050cea 0x3b4072861a8477))) (q (q (w 0x2b3e2fb8c6e93ff 0x185a60bc32f0705 0x4345094c6f93ae 0x31d62438bf89427) (w 0x31de0c781951259 0x1fca63cc3411305 0xd045b047f382ea 0x17ce24685f296c3)) (q (w 0xdfa4d1c4211345 0xaa263dc3890086 0x101c0054c7d8226 0xd2c2204c7f87f6) (w 0x10745cb4c8181f2 0xd0453b894a972f 0x22e645c8b129297 0x27264ad89c90c2d)))) (q (q (q (w 0xa52589c1d718f9 0x2b0c62244f789ee 0x1ffe1a087fe988b 0x14a417882f30a71) (w 0x14bc5aa846d12d6 0x13d4582831f0642 0x1e4462288570ffe 0x210c0d084e70b7e)) (q (w 0x2bdc0f445398f86 0x153c5218a2295ef 0x256445584710d9e 0x22ae252834112e2) (w 0x106414282e50859 0x46c3aa88ab0b12 0x18e2172c4a50342 0xa2c5028275038a))) (q (q (w 0x1b2c31386f90a5a 0x12644f289590d9e 0xc7c19082e50f02 0x1ffc27a8c03160a) (w 0xd0429c85f710ae 0x210c3ed84e70342 0x20b440788390f86 0xb9649d811b0b7e)) (q (w 0xf0c294841b1485 0x23bc4a545399156 0x15c02f86db10de 0x18e61a0893f09aa) (w 0x19ea455c59b1889 0xbc4179825f0c2a 0x13cc183830b034a 0x11b444485d30a5e))))) (q (q (q (q (w 0x1a4436d86e709a2 0x18e41f683f318e2 0x1d442f387c709ce 0x1ef43df87bb0f62) (w 0x14e450345d3886e 0x126424384950e96 0xc7c1908b5508da 0x1ffc58284f50a5e)) (q (w 0x1dac27381a1094a 0x14e62df87550ebe 0x23f233dc98b1241 0x11b424c89710ee6) (w 0x1c9c33d82ef0fc6 0xfa41f680f5153a 0x139c1a0893f10da 0x3b407289df0342))) (q (q (w 0x143c0e281c1188e 0x3d44d646e780d2 0xbf44cc87e307da 0x214400b85db0c26) (w 0x127c62687ad1002 0x1b9c24e84a50946 0x39407681c1038a 0x68462389df0a1e)) (q (w 0x5e034834109ce 0x262c19486a906e9 0x2f2c30b8bd50d46 0x1a41a0819f0332) (w 0x175a373c0f701f2 0x2340a781d318da 0x246c5688ac502ce 0x176c17e80b104ca)))) (q (q (q (w 0x1df42ebc49902ea 0x3d43a086e71652 0x21b41f383ed07e6 0x20d441e84a5127e) (w 0x1a400b87ed0f3a 0x1e3a00bc3410a72 0x197c54b866511ca 0x2dcc24c80f90c2e)) (q (w 0x2ca407280ed0efe 0x68462384a500d2 0x1fc441988470ec2 0x2e8a00bc5d3002e) (w 0x191c435886f13ca 0x1f8c07a81230c92 0x139c3cc85db05fa 0x126428781c10342))) (q (q (w 0x1d7403489df0ef6 0x5c41388250f72 0x1d9a00bc2e51156 0x23dc46f45398c02) (w 0x21b43c081c101ea 0x1a42528b290a1e 0x1f0c42b82bf0342 0xd0430085f71072)) (q (w 0x14e600b82e50a72 0x5c29c86011085 0x14e4300882c8a73 0x18040f18017802e) (w 0x31d200bc017101e 0x180456182c70abe 0x106c23888b283c7 0x3a60748bcb071e)))))) (q (q (q (q (q (w 0xbc4427896712f9 0x262c30686e5165e 0x191c326865111de 0x175c3b880e9024a) (w 0xfb41f980f50e76 0x24fc43683e707d2 0x18040f187df094a 0x1f243c687d70fb6)) (q (w 0x1d4c3e687af00d2 0x1f543e987d10f42 0x2cb200bc2e5002e 0x68456c825d00ce) (w 0x1d9a0f1c8390e8a 0x5c30284e30b36 0x18142cd87c2858f 0x94c2a6899c85cb))) (q (q (w 0x7040f28b2f0bb6 0x78c33286f50f02 0x68456c89df0a1e 0x1a40c587a71072) (w 0x5c246860505ca 0x62c42141e3858e 0x203a0f1c01703c6 0x62e00b81e30316)) (q (w 0x286448f806909b1 0x1f543e687af0c06 0x5e00b818b0fb6 0x218437982ef1241) (w 0x129415682770317 0x20e43b382fb10ae 0x2f0a0f1c017105a 0x1bcc36d84d108da)))) (q (q (q (w 0x129448f827710c2 0x1d743af874f174a 0x5c14081e316ae 0x223c601870483c7) (w 0x1924323886b10de 0x21b407b80e9024a 0x215c49f83e907da 0x139c03488c50f22)) (q (w 0x212441c87c30f02 0x236c1a0882d0ff2 0x78e49d81e3002e 0x9dc41c82ad0315) (w 0x21bc35787ee8317 0x19442f286470c9a 0x1fcc3c080e9024a 0xfa41f683f30e8a))) (q (q (w 0x1d9c034886d127e 0x1f0c42b84a50316 0x17dc41687f91092 0x78c1a080170c02) (w 0x3a649d8842802f 0x3a20c5c3e91441 0xbc43224017802e 0x5c49d880e81d3)) (q (w 0x5c302888b002f 0x19c42f84d4802f 0x17ac5618ba683c7 0x189c3c742c78b62) (w 0x136637286dd05cb 0xd0c1b88c0717b9 0xb9436344e38342 0x2d041a742e58d9e))))) (q (q (q (q (w 0xdcc271434f8b12 0x1974172834f12b2 0x13644b384d514aa 0x2882172c4a50342) (w 0x21bc44783210076 0x1b6c313886b0e26 0x95412c86e50dba 0x286c29484d10786)) (q (w 0x21243fc82e508da 0x24d43a2403b894a 0x156c26c84d507e6 0x1e0424c89c50bb6) (w 0x46c3d385030076 0x20e401b87db094a 0x5c1638857101e 0x1e9c4ae403b8f86))) (q (q (w 0x1944437839a858f 0x25aa172c1230c8e 0x19b4541884f17aa 0x11b426886e50ca2) (w 0x3d407c8c351312 0xb1c3b3806905ca 0xbec42b84a504ee 0x1e9c42487f90a06)) (q (w 0x236c3c087c31072 0x20b440780170076 0xb1e5fe8ac68077 0x78e12e83f303c5) (w 0x1643d18a2b0515 0x1b6c0d084a500c2 0x26121b9c6e50c4e 0xc8419f81c90b5a)))) (q (q (q (w 0xdcc49b893f13b2 0x12941848a2304b2 0x223c372866d0d36 0x72625284d50db6) (w 0xdce4c285ad1441 0x288c447830904b2 0xe6e37286db0d36 0x134423687a7058d)) (q (w 0x7241f483ed0736 0x140c3fc88490236 0x12940d081e30e8a 0xa0401b880f1072) (w 0x2f541398668858f 0x256226cc2591532 0x1a4c367871306e2 0x1a9c26c830b1446))) (q (q (w 0xb1c3c08967069e 0x7241f483ed0736 0x46c42487f90a06 0x12940d08281006e) (w 0x1f0c00b880f1072 0xfcc03389bc8393 0xb8450a81750e8a 0x129440787c30932)) (q (w 0x223c1848372858f 0xc8419f834f8d36 0x6741b9c6e50db6 0x78c26a8937127e) (w 0x67625283f300ce 0x135449b8373127d 0xd3c36d4373894a 0x17d43a2434f8dca)))))))))) (q (q (q (q (w 0x212441c87c3033a 0x9540c5419d8ff2 0x213c60284d512ce 0x223c4a488b503ca) (w 0x62e34886950d32 0xd3c4b386a714e9 0x12941b983e907da 0x140c0ce434f9782)) (q (w 0x68c58a419d90ae 0x1a640c5886f111e 0xd3c03484a50d22 0x1d9c03482e501ee) (w 0x140c1638781033a 0x203c42487f9002e 0x1f6c42b87c31072 0xec2fb88570392))) (q (q (w 0x4aa01dc93b105a 0x221c4fe412b856a 0x2dcc34c849d0616 0x2fd409180190c9e) (w 0x140c13b8c3501ea 0x26243e180690ff2 0x215c3b3848d0f4e 0x203c241803705f6)) (q (w 0x181401d893b002e 0x241c52740178076 0xee292851f0342 0x170a0c5c0810259) (w 0x726292819d8a3e 0x15e2163c8c70bc1 0x156450442e593f6 0x12d4525881a85f7)))) (q (q (q (w 0x1274525434f9036 0x147c51c887886e7 0x24ec426439b8a4a 0xdce42483730736) (w 0x68444b88f1149d 0xdcc414439b8a42 0x126a1a7c81b069e 0x164c21084f90a7a)) (q (w 0x181c1978b23086a 0x120e303882e86e7 0x12d6258848109b5 0x8321d8c3b1012d) (w 0x5a45c982cd04d6 0xffc48d8aab0166 0x6542cc42cd8306 0x13415441938326))) (q (q (w 0x276411981e489c7 0x15e2119c1a100d2 0x12244d1452587ba 0x46408883168a73) (w 0x48c00e811e8ab7 0x147612c851c8b5b 0x174e53c8a370ce5 0x1365f8804d0479)) (w 0xbaa11ec5971215 0x11bc1c742eb8276 0x179612b8a448baf 0x110e18c831b0885)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611138482535448580),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1139536063473451095),(19,515044718533180521813973803150),(27,1139537711398584407),(29,563008784071827497),(30,103374078441400680801665031),(35,963883583378350223),(36,136901949825159),(38,140203236565127),(58,1117003218775326857),(68,1117003217700716560),(71,900812294652559497),(72,13134545706772720951337),(85,1216014784571498502),(92,8301967182757513920662),(93,113260906021007),(100,1121523314164293729),(104,837766849014022289),(116,2576128490155799620174094440710188),(121,1612345298024325127),(126,3173137230899041058820),(127,136349710737540),(129,8191286701821307068551),(131,101167016386695),(149,136899936329878),(166,8191349768708831756430),(176,1441321209106374676),(178,1004423673720004748),(195,6247244621162274576897000062631940),(196,140204444541154),(197,905324690440110213),(198,139103053660188),(201,16778936483),(206,208915598884971),(212,10773348923201055662084),(221,810742502202318980),(222,1026915284316102788),(223,1026919682362613892),(227,108209708004949294739423255),(228,25502392427),(236,1035923583082487942),(239,2951807853050911162376),(241,3579091728799552012305),(244,15237474527328594370598),(255,4649056922773817245740),(258,423386195406520339),(260,12148048025),(262,102266259734690),(269,139103389311123),(272,1148556458747240655),(281,89464237222577361268318233),(283,13209309965288424849455),(284,1612345298024652847),(285,487322567291501352247799435107966036549698),(286,1679539),(289,860289795288826018),(295,72241213829253783685759111),(304,16980385952),(311,140754603163873),(316,9408654724793481052317),(317,887312493034512518),(324,3209972179398599802899),(327,136901815607460),(333,176478126571600),(347,101715093651496),(350,16711491737),(353,15975429841075831193626),(355,1445725307562475582),(356,1135011022027194523),(358,557140120699091449401897525384),(360,124258908332187),(361,140203706269883),(363,851279847053607069),(364,1139514621721690274),(365,1139514621251829917),(370,77379960255388947599196335),(372,138551150149788),(373,9298010288047657279635),(374,17181909173),(378,119687567288493311217205314),(380,140200551743650),(381,127008962633926),(385,140204511453359),(386,1720550988039798831),(388,175930383654953),(390,80273342496835),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(402,1459210814321369092),(403,1459221259681832964),(404,1459221259950268420),(409,1031448572972146821),(413,68916298890444174362026125),(422,12027664488512367419431),(423,876630),(428,65894390187793823386845316),(431,8191322758109539254407),(434,1035945575865450695),(435,963883583378350214),(436,1035941177416278150),(437,1035945575462789254),(438,1035945575865442438),(441,9482761497897374130332),(444,12101424440460393652249),(445,127008358662345),(448,936859236700397701),(455,15053020595190753755202),(457,923326993851793540),(459,932334193106534532),(461,3948067158065498464297),(462,986377388634980484),(463,65894242622850078675615876),(470,59152694578462176571797440854736879652),(472,9887945740058032709636),(475,1026940575902449864),(485,13209454080476299665487),(496,9445795937860856701104),(507,262472305868950137102397882384),(508,1013430876330598560),(510,9408879922918737887377),(512,77379554490089513927573649),(514,9445746396615486808224),(545,8191322731717166416004),(548,8523395679379461947524),(553,15237452008780970213426),(555,2039961),(556,124826092304153396034289690),(559,1144052860663341242),(563,8412530502476195242009),(564,1794203),(575,307041169708493860410606764060),(577,1157563659410440288),(584,77380403053827703516528797),(585,9445746397714998100125),(602,123709756670112),(606,29319144656548039114235912),(617,108211478923908318638039113),(620,122106193731482969719513124),(623,127007083077767),(624,1153045214564786336),(625,896320791397974151),(629,15436906723),(631,15238051027666000945239),(632,13134644785966536564809),(635,8744788123567508594866),(647,255046176679795866753950859272),(653,3468379728163712974868),(654,24741763383304),(658,9445795929614452318384),(659,38388006954235494054682697),(660,53332622934064),(661,328789163828781076),(662,1387164214124494889),(667,1639370194458083372),(668,17114554525),(675,1139536614974398665),(677,1135037413527748780),(681,1648378493358686254),(682,1648386740299874350),(685,968382232652865668),(687,140204713124047),(690,140203236565167),(691,1148554259790733465),(692,1144045712428351662),(703,14094897809208564785231),(709,15385134050510213890067),(719,17181909145),(721,17114800312),(726,153933305790469),(727,69825297104955),(732,1148555906038276252),(734,1144052860663316666),(739,16979828883),(740,37783433323428591448727593),(742,1026935627428962436),(745,119697677108564914904727598),(747,1010196854899879905402200621122),(749,9445872497402972487837),(754,2150158271677774314972788484874287),(755,9371909852130196578344),(756,1157563659545428159),(761,139103322087625),(764,17114833121),(766,17114800353),(773,1751936540138848260),(774,3481897),(775,1769950938648330244),(776,21475172369),(777,1787965337157812228),(778,1751958533056086060),(779,1823994134176776196),(780,3318039),(781,1842008532686258180),(782,945855437886111891),(783,1927609366165757972),(784,572025878663102551),(785,169328750534676),(786,3514653),(787,3547445),(788,14094467165),(793,3318031),(794,3481873),(795,3547409),(796,17115798362060730315556576780026707993),(798,3350805),(800,3252503),(801,1801453046631383046),(802,262470492037476332793191841836),(805,16779067539),(807,3514649),(808,3547417),(809,3318043),(810,3416349),(811,990912327162527901),(812,3350821),(814,3252519),(816,9335083947121561804964),(819,1286291),(822,3547433),(823,1769972931565568044),(824,14352044320389790793794),(825,1783483730447679532),(826,14499618272979467206722),(827,1819512527466643500),(828,1842030525603495980),(829,4685936917166730846270),(832,115459258237075),(833,10537320595),(836,487301963791058876397327453678848872620036),(837,14794766178158820032578),(838,279249567927812104),(839,80273342496875),(845,3547457),(846,1035949974515990728),(848,3318085),(850,3318087),(851,14942340130748496445506),(854,3449161),(855,3481929),(856,3514697),(858,756685010740740136),(859,1026900988382969956),(860,1605725),(861,900800198816596040),(862,1134987379439861884),(863,1143994578694602878),(864,12987985061900783788040),(866,16711590041),(868,3449175),(870,1544804499565822014),(872,963850593599782998),(873,262472305979671133941301526556),(874,123615875086324775648419849),(876,1035908187637710950),(880,136901614051380),(881,684627416702812184),(884,9298019301845659697308),(885,3121509),(886,3481957),(891,3449191),(892,3481959),(894,32947139744644019507281964),(895,269902968788186869195566759980),(899,1008886589873487968),(902,810728206269186100),(903,115465033918169381509677135),(904,127005942448278),(905,1878056574514536489),(906,16980386002),(907,17614238560735380151456110419145769004),(908,762603103169222970812420751366),(910,1843415),(911,125908041670792),(916,125909182521480),(922,88520953921552),(923,2515281262251981717995589676318748),(934,124834577955048839111696463),(938,548888),(939,12618144956902162350131),(946,10920801280799883427865),(950,136354073264332),(954,8117396143834349502596),(955,17181343796),(963,1126004373065261213),(965,139103322087600),(969,16980386007),(970,12618144956902430924870),(973,1261030437329993745),(975,9408668237791386419350),(976,8486403092793753395252),(977,8376949633909195151592244694401028),(978,1540282755714834454),(981,1802309),(985,120957151789188),(992,1035941177416278159),(997,3579091732646768853000),(1004,17614096554156082120614521895129235460),(1011,1153060608666992797),(1013,29140413972516),(1018,169328750534692),(1019,34086538346504),(1021,136349240836228),(1025,1720444883154198590),(1038,14093884496543895789647),(1045,20856405592772658254225414),(1051,12618144960200965808201),(1056,262463237744567271133242507268),(1061,1711436584052203597),(1063,1333121018059104264),(1065,107607384908447333017559113),(1069,12618036868861838114889),(1070,12618036870511105556559),(1072,470472832083651593937569374281),(1073,3579091739243838603272),(1074,6003845802397697481859374094794756),(1075,1720444885033271358),(1076,115465919361872275654205518),(1077,3416421),(1078,3468379737509561810952),(1079,3383639),(1080,2810185),(1081,31133308234815862963617800),(1082,3416445),(1083,563009333559525456),(1085,4612235513113774637133),(1086,140204712976574),(1087,130857387319462),(1088,1153061708313116883),(1089,1802459),(1090,945892580172179107348673708076),(1091,1139534415682830481),(1092,2056412),(1094,1540300898059345987),(1095,3383679),(1096,14094508165),(1097,1387137825643929625),(1098,1387154318519672857),(1099,1612349146651205702),(1100,2892061),(1101,3121200),(1102,274854729019115366590001463342),(1103,140204712886460),(1104,3579091739247999860758),(1105,210562987049040),(1106,9445881510652762488994),(1107,17114833145),(1108,3121461),(1110,140200081932438),(1111,1761476),(1112,140200082030742),(1113,3579091739247999860806),(1114,3514721),(1115,2892097),(1116,14130701413051953504329),(1117,127008023060630),(1118,115465033918161135642271766),(1119,125909249663177),(1120,2892085),(1121,125908712800453),(1123,3137857),(1124,108099036648620036),(1125,7010469897823791005838),(1126,14765629641),(1127,67103500285673813031723158),(1128,1040435979876483207),(1129,8191286718314249896081),(1130,103366442524819),(1131,1802455),(1132,1261030437598470149),(1133,140754468380829),(1134,86321931550855),(1135,16980263069),(1136,122058341245070),(1137,105015844151461),(1138,3416373),(1139,76473265944715673285705885),(1140,13758963869),(1141,180324806451241),(1142,1013396238090027144),(1143,3383655),(1145,118209647976595),(1146,1153060608801546448),(1148,140202833739929),(1149,140204444106905),(1151,10478313637148706897932),(1152,12349366422),(1153,1040445324516835400),(1154,1148548762098712766),(1155,196271215165548),(1156,4612235508163019161636),(1157,1720525),(1158,1711437685778554909),(1159,10920801280799883444249),(1160,1017935026519163058),(1161,130855843242033),(1162,13758963848),(1163,110511187476625),(1164,14899929238),(1165,936844940499099784),(1166,2089209),(1169,69827377725502),(1170,2629929),(1171,15237474523479968129046),(1172,5152286701149666038394332898271368),(1173,628941247698974383220416757902),(1174,125909249630372),(1175,127008962560135),(1176,176480005865564),(1177,2039989),(1180,30527332525343722908581896),(1181,2072825),(1182,3579082725450735730696),(1183,3579091732649990471688),(1184,1153061709319880926),(1185,69827377741886),(1186,16711590052),(1187,14430027911),(1188,3449129),(1190,7342632901535245418628),(1191,886442145340542844564186873926),(1192,563017030140936284),(1193,563017030140919888),(1194,1603349094557589540),(1195,12349513892),(1196,12618144956902162448454),(1197,14942159953224739758086),(1198,12148031641),(1199,137454121795771),(1200,3514711),(1201,936859236566179973),(1202,10920927384338698674214),(1203,1585336894333083677),(1204,208915733127260),(1205,53332622934078),(1206,572008833883742228),(1207,9445804942310728138925),(1208,4685909894469455069254),(1209,1148555905367113890),(1210,68727664902206),(1211,68727664902192),(1212,8117414164280978440349),(1213,2695465),(1214,314470321470415540720478142508),(1215,9408839379524223475862),(1216,1261030437330010129),(1217,12101392913613734617113),(1218,115457101795687044351639596),(1219,21104030009139818081447655068085469228),(1220,9445872497403442348194),(1221,124826276812127629019258942),(1222,14020088513049064480837),(1223,15053034108739421585474),(1224,130857387729071),(1225,1153045214564835488),(1226,69827176415294),(1227,14021128846213328445508),(1228,14610298737421724516418),(1229,68726725247024),(1230,1071953480082833553),(1231,141303955308668),(1232,9224371956933029675165),(1234,2531609),(1235,1337624621243465764),(1236,7379454324941129851014),(1237,101167217918125),(1238,2951807853050911178760),(1239,2287612460463764455441),(1240,756683907134595081),(1241,3579082725447514095624),(1242,12618036868861838041110),(1243,9150274191577006022788),(1244,1771072098453726330888),(1245,127005942497455),(1247,140203706245310),(1248,3449113),(1249,2629913),(1251,762603104460553606615871422470),(1252,1002816059322052934992117514246),(1253,1720413),(1254,125909249327237),(1255,26389956968456),(1256,11843025890646184722440),(1257,1261048030589820950),(1258,140204511707358),(1259,1261037034399662085),(1260,10920927384338228887560),(1261,62870636653085369849487502),(1262,208915598639155),(1263,3726481016211514793992),(1264,1878069770264682516),(1265,1589839394112970772),(1267,3579091736498750930966),(1268,7674624745369370738828),(1269,15369732229),(1270,1153060609606852796),(1271,127008760733831),(1272,124806919266468),(1273,67101729398244386383511697),(1274,74961075566961964667256977),(1275,1135011021691650204),(1276,125906229338245),(1279,15089733919008555704326),(1280,8301827554674377588872),(1281,8117414159882596360325),(1282,13208332683068834390054),(1285,16711418009),(1286,1720444885033402430),(1287,9445881505702812680354),(1288,1130533264211607716),(1289,139648111247486),(1291,2039977),(1293,139104865722574),(1294,1153061706232332450),(1295,108313439338637),(1296,63473212927221098099327446318045315116),(1298,89467521215953768353660936),(1299,188022797295683),(1300,136354408882380),(1301,108099036849946628),(1302,1144034165945630846),(1303,62871559003799854209179781),(1304,25503432811),(1305,1261037035473543173),(1306,208915598762076),(1307,208915598639163),(1309,136353871487108),(1310,127007486189734),(1311,108312969494662),(1312,136354073288905),(1314,262470492148165809933201719312),(1315,2804229396311583113222),(1316,140754603188446),(1317,1818839),(1318,76170591772475986719899784),(1320,1603340847884836932),(1321,10920936384940078211079),(1322,8032705751221024315005589015511069),(1323,125358420066436),(1324,118210252128422),(1325,210015244607582),(1326,140202833838225),(1327,210015244632123),(1328,1612345298225651719),(1329,14765711556),(1330,17181909161),(1331,2621631),(1332,7674764365205163180177),(1333,106390158148574576292544591),(1334,1711436586065633325),(1335,21475876923),(1336,12101501004952929615880),(1337,423386198627786759),(1338,1819630179841818668),(1339,12618036865012607426579),(1340,1711543788650594349),(1341,1148555359436914878),(1342,10920927381589449711621),(1343,122060220711062),(1344,140203236311206),(1346,1135030266031128732),(1347,1153061709319471277),(1348,130873230537754817587347464),(1349,932341890627543180),(1350,127008023109777),(1351,104465550336023),(1352,7674633752568625479820),(1353,33551602663459632861003820),(1354,563017030140936221),(1356,1819512527466668073),(1357,15503999151),(1359,981902380337037398),(1360,1261055727171215367),(1361,29059178555),(1362,9445881514501657575622),(1363,122408425186410819356295234),(1364,14647106653327127003140),(1365,8301967182756507205777),(1366,9408965499558397796542),(1367,1585335794821341201),(1368,1585335794821480477),(1369,3579091732646768836616),(1370,118211594543302),(1371,936859236700397703),(1372,110514207334535),(1373,139103120875677),(1374,30528992813381748808515604),(1375,1720444885033402462),(1376,8117490733720645378193),(1377,140754603188429),(1378,936844940499099788),(1379,9335043388883439165585),(1380,6789217068525882196125),(1381,1067478469435760772),(1382,906280312266797301755026128942),(1383,9408979010358152020125),(1384,7674638256168252850309),(1385,21475205137),(1386,140203236540614),(1387,1585320401457192977),(1389,16980385988),(1390,1153060609606852828),(1391,31133418946813199999639560),(1392,140199679279254),(1393,63778253305456582278062212),(1394,8153897781426362400790),(1395,4612122919274464075798),(1396,62870636653085369849487496),(1397,14765744324),(1398,125909249466541),(1399,1121527164602957921),(1400,129757876101284),(1401,129757876101316),(1402,92369111253032),(1403,1022595903215233217652853497929),(1404,1121527164602982497),(1405,77380403053827704187617437),(1406,33249260510085932839911446),(1407,1544791303614152742),(1408,1040449725382860996),(1409,1035925232349929606),(1410,1603340847884836900),(1411,563003285842878486),(1412,1126026915805282482),(1413,1153061707239112879),(1414,1153045214564942025),(1415,14765596805),(1416,1013431976714698897),(1417,127006345150599),(1419,127008761307337),(1420,1148544913740783817),(1421,1153061707440578750),(1422,1603336997177827369),(1423,8449559153044570308740),(1424,125908847050885),(1425,15369650377),(1426,140754602811582),(1427,1139548160517439645),(1428,238710573406298120),(1429,118211594543254),(1431,13208364209366677250121),(1432,1878056574447427625),(1433,1612420065151172678),(1434,1914069978505052168),(1435,2040033),(1436,15101173956),(1437,14899929286),(1438,14899929223),(1439,139103590695076),(1441,8032705744873831698113613185753154),(1442,1261048029516054545),(1443,16710893635),(1444,113812943962248),(1445,9445746397715199426717),(1446,15369732297),(1447,1802387),(1448,15369576595),(1449,124809201172684),(1451,140754199945369),(1452,1860038328989663302),(1453,15369691337),(1454,7563957791726800871560),(1455,125908041670854),(1456,99139185689483229163495449),(1457,122060489285782),(1458,14899929241),(1459,16980418761),(1460,123708548612232),(1461,262470492037476332793191866409),(1462,140204712960220),(1463,140200082030758),(1464,1139537711398125655),(1466,15101001881),(1467,32040297616812779986280454),(1468,9408654726442077364369),(1469,8707894651362471149736),(1470,1819630179841818665),(1471,99516138307731),(1472,14020912673430140526628),(1473,8191340761509778399382),(1474,1720444884026613847),(1475,77380587633858430155210914),(1476,62568921720526574835605640),(1477,31133566520765789206003734),(1478,84627611602420354080899078),(1479,101166815166614),(1480,9445881521098727366875),(1482,125908242997412),(1483,1540282755445891091),(1484,14093884498193632993367),(1485,1585335794821365789),(1486,3579091728801498013704),(1487,1585320401322975249),(1488,8523413693230765883526),(1489,12618036865013211799574),(1491,140204377366732),(1492,7010555477762455486575),(1493,846779399837820634627183788036),(1494,2576128491667288936085707345477676),(1495,15235514564),(1496,193520556818509),(1497,1010265461440143036158426333250),(1498,17614096561584327188257083268694155310),(1499,1121527164602867913),(1500,8412679160296561352741),(1501,76775497444674020832575662),(1502,130855843766437),(1503,1008926177124515936),(1504,21475205161),(1506,140754602811567),(1507,1067474069577007261),(1508,10920927384338698674184),(1509,15089828501747556081668),(1510,208915598770235),(1511,1013431975908999325),(1512,2150190453584401461496005454520324),(1513,119989097659022580941733892),(1514,1819524075560099884),(1515,10330568516986596392967),(1516,8296352310013454361379438493581316),(1517,17114652897),(1518,89471357796387604540751878),(1519,1387164214124421140),(1520,1387164214124453908),(1521,124807321796758),(1522,127008761233543),(1523,125908243038405),(1524,1387137825308483604),(1525,123315119627687931564097602),(1526,10920963408737201324040),(1527,7305658333200229924999),(1528,140203236565190),(1529,12101455965657785245703),(1530,16644235396),(1531,89467521242975366117883912),(1532,981897982156111924),(1533,104465954029703),(1535,1135026966690889852),(1536,981897982156013608),(1538,1585320400316342301),(1540,7674566190327542120583),(1541,12349513891),(1542,1603338098971279396),(1543,6494042131851214160008),(1544,1261021641035620359),(1545,945896811412547758550583722047),(1546,12819202210),(1547,1031438677367636104),(1548,238710573137821704),(1549,123155436830816),(1550,1387168612171005997),(1551,1878121997670981673),(1552,67101803230257777208434838),(1553,139103724937380),(1554,136354543165644),(1555,1139548160047980764),(1556,2150175607069896720337864199553028),(1557,104464745939091),(1558,1148554259522642124),(1559,8486466154740724072582),(1560,16980336836),(1561,1117016417277452492),(1562,127005539819670),(1563,1153045214430601376),(1564,990912325283455116),(1565,262474421489161483201370275844),(1566,12101392913613734584325),(1567,7674777876553801015432),(1568,837764099563708551),(1569,1040426083063971990),(1570,140754603188472),(1571,3726571094801937276948),(1572,1116979029385289869),(1573,8117472705028283375766),(1575,3468379728163981434902),(1576,1148557005885292701),(1577,1153051260939264175),(1578,7748194942240954539450896461873196),(1579,8191129076934129139854),(1580,1585320401457242129),(1581,1771072098453726330897),(1582,1117002668414541833),(1583,13209454080476500992079),(1584,1463706163987136516),(1585,29319919473868719998050324),(1586,2150158270771006118239079124811820),(1587,1387137825644060713),(1588,12349513878),(1589,1071983720075501775),(1590,138001461330070),(1591,1002816059063739968965534875654),(1593,2072739),(1595,15369576611),(1596,99135717629532080812924953),(1597,114362699776135),(1598,104465551376519),(1599,119860794826885),(1600,12618036868861837647879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733141,get4 s2733141 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733141 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c45d184550475 0xf1c435886f11de 0x48c4d686490c8e 0xd04273850310da) (w 0x17ae24e8abe88ab 0xece1c883b31775 0x239443788951745 0x3ac08f86490c8e)) (q (w 0x180e23387b68beb 0xd5c0c881950a2d 0x24ec3d4465f8f2e 0xad408289008cd3) (w 0x2e82373c74f0f4e 0x1bce0ca8191001e 0x13ea382c3af0da5 0x27b20cac195031e))) (q (q (w 0x2432393c5b10bee 0xf4c1b4474f9152 0x101624584048ee7 0xd36285834d0a11) (w 0x1e32285c48f0869 0x120426e478d9816 0x1e3e08b8ae089bb 0x25e23c8c11713e5)) (q (w 0x13fe5e384ff0446 0x10e62c284390c71 0x40e25c817b0205 0x4923cbc581087d) (w 0x183a3cec1231056 0x8e411b460f81ca 0x1c4604423789ce 0x21d44ee852c8473)))) (q (q (q (w 0x21d45c047e391ca 0x68414447ef91ca 0x11ec32247f381ca 0x128c19f886c8fff) (w 0xfb423a84d69057 0x1f2e03487ca905f 0x1f7a42fc35d05f5 0x21e642b85a1055e)) (q (w 0x6fa445cb371061 0x22ae21a8b4d0062 0x18b40df80190761 0x954160861506e6) (w 0xc2c5e083070b7e 0x166c4cf85cb0c22 0x1a4c3e3828110a2 0x51c313872511ca))) (q (q (w 0xa2c34386250296 0x1dac3c280eb032e 0x5bc5178a1286e7 0x134424e81750166) (w 0xbbc3a482530826 0x1b7418386110616 0x216451687ef0d26 0xdcc24c8489092e)) (q (w 0x2cdc41887c7032e 0xf6c516437388da 0x122424b84471232 0x2ca4091878501ea) (w 0x18560348649083e 0x1e1424c87ef10b1 0x65c30a862d9652 0x204c3e3806908da))))) (q (q (q (q (w 0x185642b876b06e6 0x1a40cb846d0c59 0x1dac1b988130f8e 0x2d0c26b462d90ae) (w 0x275c07280f90c26 0x192436e81250246 0x214430a88230c5a 0x1f1c034846d1002)) (q (w 0x20c43b583731026 0x10d21b9c857166e 0xcbc58f46158062 0x9740e089d08c5b) (w 0x56c3a482a90c22 0x55c0ac817502ba 0x1f1c2cb8b290f0a 0x204c034842f0ed6))) (q (q (w 0x6ec4558223044a 0xa040cb83730c2a 0x1b720abc76b0f8e 0x14f427c415b8fde) (w 0xdce3168b228447 0x2d8a30ac1790251 0xa6c308462d897e 0x31fc1c4429b87e6)) (q (w 0x215c22b8156918b 0x128c1f489e682af 0x107c018843091e3 0x21e450b815691ef) (w 0x272c3f7415790ae 0x15c01c812290f3 0x125c244800a91fb 0x24362458c369203)))) (q (q (q (w 0x10c248fc0eb0515 0x304412f49218846 0x19bc30b867d01f2 0xc2c18382350cee) (w 0xc1c11a81fe8cdf 0xf1c1fa49358616 0x5621fac4d709a2 0xca2164c1530592)) (q (w 0x12b45b149378746 0x25e625f88c29297 0x13f24d1c489085d 0x26f61978b230b26) (w 0xe661c883990935 0xd461ac83510015 0x116c1ea83b517f1 0x271619a8b3886b3))) (q (q (w 0x265e4358875132d 0x1f72377c8b50ddd 0x43c22147dd9276 0x2fe2221c449022a) (w 0x25da224c3ff0816 0x14f457949778b4e 0x112a4e8c8c31397 0x15c30949dd822e)) (q (w 0x1341b349e580be 0x12245fc49ed97e2 0x112424087d093f7 0x45c5b144498fa2) (w 0x2a843ce837893fb 0x14fc579479d80d2 0x282642e8644940f 0x1a6c20986110e75)))))) (q (q (q (q (q (w 0xf9c23684d70dca 0x1f6c50b87af0892 0xf640a683989427 0x5c4063816a829b) (w 0x5345fc841708c2 0x1f7c252886705de 0xd644e980f50bf6 0x1ddc26585bf076a)) (q (w 0x1b6c44786e50ca2 0x11241f3846d09ae 0x31e3e687db0fba 0x31c0a6ca170f5d) (w 0x1d4a063c7db1426 0x1f6c06383d988ae 0x105e1e98b3a818f 0xed420b89fd17f1))) (q (q (w 0x31e1ac80c70f9e 0xd6625f84c317f1 0x178a040c08115c5 0x17dc56144179826) (w 0x11860ba87908893 0x1d4e13f81110549 0x1dde03b8355182d 0x153c42d8aa91331)) (q (w 0xd645254791894a 0x26821acc41f1216 0x122461c49a18912 0x2e1c126894093fb) (w 0x16c62fb85b10bde 0x1f7a08ac11506bd 0x169c54a435f923a 0xcc42ad88ba9283)))) (q (q (q (w 0x2f541d786a69177 0x17842e185c50956 0x223c3928b85157e 0x284e2d3867f0c4e) (w 0x1d32307c0ed0c1d 0x874121474d894a 0x140c11d421d858a 0x106c53087908477)) (q (w 0x13d442d84410646 0x21ac36486f709e2 0x139c252872b0e5a 0x30f2121c5270682) (w 0xe420d87910646 0x216c597844109e2 0x12941a08243140a 0x1ab4364872b10d6))) (q (q (w 0x90e273872d0dee 0x110421d8585038d 0x2ab20e3c8ef10de 0xf02162c36707b6) (w 0x2f9227ac337013a 0x10a4488458586b6 0xa4414e861c8853 0x934154461d84ee)) (q (w 0xd9a126c1d51322 0xf740888015117e 0x3428b85150552 0x108c2cc82cf0b76) (w 0xb2c30e84e904ee 0x13a4211859905a2 0x8ac14a42d184ee 0x834115c1b709f6))))) (q (q (q (q (w 0x4c13b84e903aa 0x16cc00a41d585a2 0x117c21745478a8e 0xd9c2cc85470c3b) (w 0x1594126811101be 0x14541ee822b041a 0x4c16881d50a2e 0x37e13b84e9001a)) (q (w 0x420eacc770de5 0x166421088c30446 0xd9c02582a9059e 0x2bb410682770a22) (w 0x15640ea84e91536 0x75c0dc87fa8457 0x13f44e68316849b 0x15ac176824c859f))) (q (q (w 0x8ac28b81d7059e 0x13e40ea84e901be 0x145c0eb82cf147e 0x75406f84e90456) (w 0xc640dc82ce8457 0x13a428a851303ae 0x1fea0eac1d501be 0x13e4126c56b05da)) (q (w 0x8ac2c28333065e 0x75606f84e903aa 0xc6427c824d0a25 0x37c16781b9147e) (w 0xbb43d340df89d2 0x6440ca85150ad6 0x2f9206fc4e901be 0x75406f819586c6)))) (q (q (q (w 0x24943b240df89d2 0x6dc16f829483ab 0x93612a81fe8457 0x10c2167c8c309f1) (w 0x9f447142d18842 0x2bbc2c9843086c7 0x281a288c37f0ada 0xe9c3224547865e)) (q (w 0xc2c18385cb046a 0x4922b2ca79146e 0xe5426446f381d6 0x2a8430948e38722) (w 0x11bc38b491191b2 0x1c5e5d884d109aa 0x8fe433823f157d 0x1206240848b0ed9))) (q (q (w 0x2aaa10cc2190761 0x17dc54343b182fa 0x268621089a0940b 0x27ca503c5211525) (w 0xee41d949f382ea 0xee619f88f08767 0x26ba478c25d18b5 0x39414449af84ba)) (q (w 0xe961d287368513 0x1792166c4b90599 0x174a0fecbb503fa 0xc4c21c45d3946a) (w 0x10e651a85648627 0x2e42196c32d1395 0x283a2b2c5ff0b6e 0x7241c745e585f2))))))) (q (q (q (q (q (q (w 0xffc1f241c99796 0xe3c25484168e6f 0x27da4e5cbeb0e16 0x113c2e249f78402) (w 0x15141e0444f8b52 0x105454840a5814a 0xddc49b83748783 0x13040b98b8286ef)) (q (w 0x137625884dc926f 0x22c2507c4830b35 0xdda50ac26f0b22 0xabc6344a1998c2) (w 0x4e4242846a9447 0x1944372874c88d7 0x97434644858c8e 0x16dc26085ee8d1b))) (q (q (w 0x23bc42e823a8983 0x108458445b790de 0x8345ff827d0b76 0x13a43d48a9b162e) (w 0x21522a3c32d0a8e 0x168442a42bb8576 0x126453142bb8576 0x218e03488628f53)) (q (w 0x1b5608f86d50249 0x266a51ac91d0fb5 0x1f7a4cdc2590a66 0x103c47c4a35946a) (w 0x8b41df854a9473 0xefe252823e845b 0x190a2a5c5a513a9 0x17fc58646438d16)))) (q (q (q (w 0x292e1ad8ab69487 0x10d2527c33f14e1 0x9ac0684337866e 0x29c620f8a5681a3) (w 0xd643e7897106bd 0x2a621afcb370fa2 0x28dc18580e31392 0x21d4356879d024a)) (q (w 0x1b7436f869b0ca2 0xd0c1b884d70dca 0x1f443ee87c90fae 0x10c21b8c069166e) (w 0xc7c1b8835f0832 0xc7c35c83590f9e 0xdc623687aa86bf 0xf4c2048aeb17f1))) (q (q (w 0xe241c2873b018e 0x2e52204c05100c6 0x24b235cc42d1156 0x1b7e2c98b1f0052) (w 0x2f2c43d86a3064d 0x4940918b8d0046 0x134437286511542 0x24743ef85a7094a)) (q (w 0xd7c3e683710812 0x2cdc3e887dd0f92 0x53418f83590f9e 0xc9e23a86a6829b) (w 0xc24536870f1441 0x1a6c43a886f111e 0x169c37286dd0db6 0x1914551873086bf))))) (q (q (q (q (w 0x226c53643719442 0x231c184470f84b2 0x2f541b888670e77 0x11bc1af8a6b0d4e) (w 0x21ec3e487d70c42 0x1f442d3870f094a 0xefa3cec7dd166e 0x1d323d5c309118e)) (q (w 0x226e3488699116a 0xf0c217890b13f5 0x106420d87ab06e2 0x2a543b8870f0f3a) (w 0x1f5c2d384a510f6 0x285c3d787cf0f92 0x1f7459b87d106b2 0x66c28e4771946a))) (q (q (w 0x24fc1f686450f22 0x256420d84a51902 0x66c59187cc8337 0x1f243eb89590832) (w 0x219c178886f0f56 0x153457c87d5103a 0x169c3e784a5157e 0x1f4c48e87df111e)) (q (w 0xd6450b87af0ee2 0x66e59b87d10fba 0x2d7c19780c70d71 0x2be40cd833d0f42) (w 0x12944478abf0a9a 0x1dc43e9891d0fbe 0x2cdc3e887dd142e 0x2be2063c3590f9e)))) (q (q (q (w 0x4463c87d50ab2 0xcd438684210f9a 0x645a7842f065e 0x2ac4001846d086a) (w 0x2a84091812509a2 0x31c32386a90db6 0x1f7c252814d0f92 0x1ebc3b887d3123a)) (q (w 0x2cdc3e887dd142e 0x1022063c3590f9e 0x31c03487cd065e 0x285c3d787710fa6) (w 0xadc2d040c787b2 0x4140b9812a829b 0xfa419f893e8257 0x22ca1acc3710337))) (q (q (w 0x26b21b8c49f0836 0x279453983d9899a 0x2942204cbcb0c36 0x14cc53686b98dd6) (w 0x169c252824318aa 0x1bae04f89e88487 0x135a386c3e909a9 0x24d23b8c4790872)) (q (w 0x30ea3c8ca3714f2 0x17022d6c4410b5a 0xe9e23a84cf074e 0x2272267c4750ce9) (w 0x5dc5e745c188de 0x94c568479d8976 0x31c3ed47a18616 0x1ebe1ef87c0818f)))))) (q (q (q (q (q (w 0x2a7a3e0c60511e9 0xeac4c647c987a6 0x5b40a78ac48757 0x31a20a7c0b102ea) (w 0x122432b416d855a 0x17841e786fe8caf 0x18dc35945e190ce 0x16e62dc80c68c6f)) (q (w 0x1bca3e6cb57018d 0x281a3e7c893134a 0x1d3c48f47d192fa 0x11ae258846a8e9f) (w 0xdfa3e9c48b1199 0x9ec45747d586aa 0x7645818c0e84f7 0xe3c17a8c588faf))) (q (q (w 0x5ac1f181668fb7 0x162e13a858a87c7 0x1f76020803f054d 0x9423efc95d018d) (w 0xa2a057c1d3015e 0x44c1f148ab842e 0x34c5688151011a 0x54620180b31516)) (q (w 0x11fa466c2bb0ed1 0x11d44c348f59762 0x10bc21082ce925b 0x3b43ec493588da) (w 0x1b243ab82848fb3 0x2e64398872d0c4e 0x297c18486788eaf 0x223c34c89cb17d2)))) (q (q (q (w 0x193c24283ed11ca 0x49463186490c8e 0x268a4aec4a500d2 0x1e0c16789718842) (w 0x65c2ac80691652 0x15ac27d85471022 0x31c2748aef0b36 0x1da450b87c501be)) (q (w 0x17ac221454788ae 0x1fbc3958b990eb6 0x37c063876b126a 0x13ec0188197031e) (w 0xf1437f444389d2 0x22d451885c309aa 0xc44237847510ea 0x1d5c310872b0e5e))) (q (q (w 0xf162d38b99094a 0x1a459489a30ef1 0xcbc16788050842 0x17ae27d81970f6e) (w 0x2c2422284650b79 0x156c51f827f084e 0x55c1e285eb032a 0xc4101820f0886)) (q (w 0x13ec5bd818f032e 0x115c2cd856b09f2 0x6242ac8547142e 0x153406f80c709da) (w 0x1da20abc4e915de 0x56c268418f88ae 0x55e49d815682b7 0x170a0cac29d088d))))) (q (q (q (q (w 0x22a42e143c58b06 0x16ec22e8b08884f 0x118c4f982e88887 0x4fc2dd895f05aa) (w 0x1c1a16ac27d182a 0xf6c1ef88e113d6 0x184439f82d5177e 0x2c4c392829d0d36)) (q (w 0x9f42e185150a26 0x3054297853d0ad6 0x13a454d8b7b041a 0xb5606f87b90f32) (w 0x24bc1b088830021 0xc419a8b4f0e0e 0xb5429f84f909f6 0x20c42d3859b0b42))) (q (q (w 0x24ec50784e90312 0x10ac2cc42d5966e 0x13ec0cb828504e2 0x80c29f845f09f2) (w 0x11b44b487250c4e 0x5421b0ca0f1062 0x2efc24d835302ea 0x15c413e85130886)) (q (w 0x83460a853d0ad6 0x184439f836116f6 0x11b44b487250d36 0x1e643dc883105aa) (w 0x283c22b859b166e 0x13a40c48a9b1276 0x285c0ab80df018e 0x3945e9840882a3)))) (q (q (q (w 0x2e5c488415781da 0xb561e282868313 0xd8660f846d0fc5 0x1eac43d846f06b1) (w 0xd6625285a70c42 0x26641c781570da9 0x13545d8846f07d2 0x1b044eb8c2909a2)) (q (w 0x192435586dd1542 0x684144806906c2 0x1d942c383ac82af 0x14b42378a4f0466) (w 0x1f8c35689490fea 0x1a4c34a88e510d6 0x26621d6c0690342 0x39408e89e50772))) (q (q (w 0x11b41f3837a823b 0x31a1e2c4d109aa 0x2a341db43db88ce 0x184439f81170c5a) (w 0x107c1b783610d26 0x209449d859b0906 0x15b4580440982a2 0x102440388bb176e)) (q (w 0x1a4a204c7990b36 0x1084241830b10f2 0x2efc12e859b1276 0xfec20984070e7e) (w 0x1534489442b900e 0x284c221c30b0b86 0x189c38786930e4a 0x169c0758bdf11ca)))))))) (q (q (q (q (q (q (q (w 0x1c1c1988962888b 0x11b41bd445d9496 0x1cfc30886930fde 0x11143bd866708ba) (w 0x24743ae84831062 0x10ac22b859b1276 0x68441487e9100e 0x102440a8151104a)) (q (w 0x183434b861086f7 0x68412e806703ca 0x183c55e442b904a 0x145c32d827309ca) (w 0x2fcc19e8bdd16ee 0x70411985031306 0x11160d0806903c2 0x4845eb80f710c9))) (q (q (w 0x24045d785168243 0x1c1c04c8a8b06ce 0x48407288650066 0x199c222831f0646) (w 0x213c12981c102ea 0x1994355876503c2 0x20a43f485030c92 0x1a440a836f0342)) (q (w 0x9ac05989da8243 0x26427a82c9177e 0x87c069436782ea 0x2b44f78c091886) (w 0xd9c3838c1b03ae 0x108c210852f02ea 0x160c5d784330b86 0x1c4c296846d063e)))) (q (q (q (w 0x48447288750fde 0x1cfc0d082810f32 0x283c22b875d0856 0x102440a8825002e) (w 0x76c1bd836f02a2 0xc7c5758bbe86cf 0x1c4c201840d08da 0x1dec09083670fde)) (q (w 0x1d7450780691652 0x10ac39f8457002e 0x102440a837b06de 0x54441281a103b6) (w 0x48450b87b88243 0xd9e49980c68243 0xeda090cb370242 0xd7c535437b9656))) (q (q (w 0x271c460871686bf 0x10264b682f305e2 0xe3c5ea889b060d 0x3b4072861b0c2e) (w 0x29cc2d3887b0812 0x1026310846f094a 0x1d34268887b0b81 0x169c2528b99077e)) (q (w 0x1c8c45a871b111e 0x2a9a204c40914da 0xc24215c7170d82 0x1116034851d16fa) (w 0x65609080c90329 0x22d430d88531395 0x19ac076886b111e 0x1d944dc86650cc6))))) (q (q (q (q (w 0x66c53981a10512 0x7fa22ec069094a 0x1fd41198307088a 0x183435786990dca) (w 0x1934327865111ca 0x8ce034851d0c92 0x1a44ec88fd10c9 0x1b74395888488bf)) (q (w 0x3b41a4861688c7 0xa2c0ce86770c8a 0x118c47288750fea 0x1c3c3d5887b08de) (w 0x12942d387f312a2 0x67618880c70342 0x281c2c4838b06bd 0x118c47287f50a5a))) (q (q (w 0x1d5c387887b0a42 0x11bc3d581a1033a 0x129406385a712a2 0x2df44638b98833b) (w 0xc463d586a7113a 0x318c06c8c6f16f9 0xfa4415889b090a 0x20d423a846f0622)) (q (w 0x6744a88a730fda 0x1a425285a7018e 0xd2647287f48623 0x14621afc901085d) (w 0x24021aec55906ba 0x22445878593162e 0x45c31683b68717 0x107c2d081951206)))) (q (q (q (w 0x117a1dbc151100a 0x192433286ab11d6 0x1a5c22244638342 0x19ac30686b1116a) (w 0x1fd458e823308be 0x3b423188e510d6 0x1a40d08c1901ca 0x45c316837a88bf)) (q (w 0xf6a1bdc151083e 0x205c3ad87b708be 0x4840a8850306f6 0x285c22b83b7069e) (w 0xd741af8a56869f 0x1e0c2d0841f032a 0x119c03480c713be 0x115c3b481511076))) (q (q (w 0x166c30088111042 0x285c3e241958242 0x166c300834f032a 0x24e41398a06832b) (w 0x1294034819b12ba 0x1c4a12ac25504b2 0x3b42188463063e 0x164c272845d04aa)) (q (w 0x2df212ac1a10512 0x3b430b8865124a 0x954577854d12ba 0xabc06381a10512) (w 0x1f140348a730b42 0x2134408818f142e 0x544281883b0ffa 0x654252859b0c02)))))) (q (q (q (q (q (w 0x10243dd42558242 0x285c3d885a70f7e 0x9540a885030622 0xc4609081950502) (w 0x2eaa1a7c4570ea1 0xa2c1918589007a 0x189c38986c90a5a 0x1cc4395872d0cda)) (q (w 0x1724503403d8342 0x10bc1af846d0786 0x164c2728b130dc6 0xbc42a68aef0b2a) (w 0x219c5cc83bf05de 0x1d7c3a58667007a 0x2a540a8850308ae 0x169c0908195094a))) (q (q (w 0xc4450b834f04aa 0xf422b8758807b 0x285c0ce87b48623 0xa0401e88090622) (w 0x65409081510a06 0x250a01ec36704aa 0x115c3ad4195894a 0x197c45d8510833b)) (q (w 0x166c090843706ae 0x1534163861084ab 0xd6c55c85190e7a 0x16142ca8b1305de) (w 0x199c1c586d103ae 0x2ee42d3874f0ef2 0x544410819d0f6e 0x31c2cd86010242)))) (q (q (q (w 0x9542d082b31266 0x1b6c1e2419d807a 0xf40eb82c789de 0xc46090819d094a) (w 0x67425282c70079 0x199c542419d8242 0x108c26580e108d2 0xc442888331062e)) (q (w 0x6442d0829d0532 0x674064859b0c02 0x29c201ec03d0242 0x30aa0cec15104aa) (w 0x1afc17780f50192 0x292c183811f070e 0x1d2434986490826 0x3064028806306c2))) (q (q (w 0x1f1c0ab88130342 0x31c428899f142e 0x67441185a1055e 0x54441e81211002) (w 0x32601e859b0bf6 0x75c14e86810d7d 0x242c2448a2d147a 0x17ec01e85a1085e)) (q (w 0x161435f42558b36 0x1e1412a85930846 0x55c40980c901d6 0x16843e382af018e) (w 0x54441e899f142e 0x208c09088511002 0x166c2fd803d033a 0x1a4c39287908193))))) (q (q (q (q (w 0x11e448f87e30c4e 0x364231419d8342 0x8cc0918c1906c2 0x1e141c5881300d2) (w 0x643e381a1033a 0x48428180c9142e 0x21444008151107a 0xf44cf8933018e)) (q (w 0x1daa064c59b0bf6 0xf4064812188ae 0x273a01ec59b0bf6 0x1912064c06304ba) (w 0xbd455841518582 0x127c3d2419d980a 0x2c480833684ab 0x21d434c8a788533))) (q (q (w 0x31a160c6490c9e 0x9ec06342c78d8a 0xc461a983fc84f7 0x31a19bc56f01a9) (w 0x25542e1434f96fe 0x2c2414685d886af 0xa362d984870842 0x2c8a1aec93b0ed1)) (q (w 0x2c1cf435f8842 0xe2e2c9889086f7 0x10d21cfc59709ed 0x87c05343b79186) (w 0x2052066c0d3019a 0x441bd421f8c06 0xf1634d8a6686f7 0x189c376872506ad)))) (q (q (q (w 0x48a1abc2850d0a 0x30742e143fd93ca 0x117659b88288813 0xdca15cc2b9018d) (w 0x2043628c2f000a 0x2d44197803d0862 0x2643eb82a088bf 0x44c57a8c151352)) (q (w 0x1e244a28c691356 0x118e0ba8277007a 0x12f2232c0d115a1 0x179a233c7391362) (w 0x1f1c2d3895111ae 0xb2e16585bc88d3 0x298a0d3c1a71579 0xa4406344839186))) (q (q (w 0x12f626388d28523 0x1dca27ac58f0861 0x27c4ed80cb0086 0x113c21c44f78f5e) (w 0x113e20f890a8873 0x1ce4231c2af08c5 0x1dbc47487b515ae 0x144608d80c71562)) (q (w 0x16b2289c0f51445 0x1b6c328886f172e 0x2c1c3df85110dca 0x1ef406383a10a26) (w 0x179a288c7b7007a 0x113c3e285110b46 0x1d42288c0c7055e 0x144606385110d8a))))))) (q (q (q (q (q (q (w 0x26642e289e507b1 0x1ec41dc84410f2e 0x29dc1a083a10f7e 0x19340128b3487b3) (w 0x279407689d71832 0x1ec41c789991796 0xc4a28bc3a10f7e 0xf6428b885d07d2)) (q (w 0x23a43da8a770682 0xdc2189c03d0f7a 0x27944eb437188de 0xf661c789991796) (w 0xff228ec4a30e19 0x22d428e899907b2 0xc4c39287230ca2 0xe843df87b114ee))) (q (q (w 0x23a43da834106e2 0x48a189c03d0f7a 0x145a1ecc11f023a 0x1b6c28e83d901ee) (w 0xc4c367886f0ca2 0x23a43da834106e2 0x1ef41d087bf0f62 0x6c3094313807a)) (q (w 0x23fc07c80f705ea 0x189408f81251562 0x278430f86490dba 0x72200dc47901d6) (w 0x11bc2c4801f10ba 0x21d44f082870516 0x1a44349886f11ca 0x9cc11a8a08803f)))) (q (q (q (w 0x11bc183830b0b12 0x21bc34c828702c2 0x191c32788e513c2 0xc4c3b741c98c92) (w 0xe843df87b10036 0x128c10981508037 0x23fc0a38235093e 0x1894183830b1562)) (q (w 0x278430f86930dba 0x237435a414788f2 0x125c14c8b4f02a3 0x1efc3d881470ede) (w 0x1d441ca83a10722 0xa640a842138036 0x242c21183950722 0xd0403541518ea2))) (q (q (w 0x182c17a862b1166 0x1b6c3b8406b8c26 0x1b1c437869b10ea 0x22cc21f84a30d9e) (w 0x1ac1a5803506e2 0x5443b7847901ce 0x84c00e890b0832 0xe843df87b100a2)) (q (w 0x7600d803d0f7a 0x11e431088fb0f8d 0xdd42db86a8806b 0xd043dd83710486) (w 0x10d43da831f066a 0xd43b7849711d2 0x1ec411e890b0832 0xf43de83a10f7e))))) (q (q (q (q (w 0x1edc00e801b0ea2 0x6e22787c50a22 0x19240e4847513c1 0x8542138160803b) (w 0x116c2618c0080d7 0x235c00d8b6502a3 0xbc52684668427 0x3d408786b50056)) (q (w 0x54448c8b3d0d3a 0xf43da82130ea2 0x22bc18f801b0996 0x374214402b91ae) (w 0x2cf459d86b506a2 0x13ac0a887891232 0x235c0158b5b0662 0xae00d803d115e))) (q (q (w 0x1f1426386210f8d 0x3004236802b0f6e 0x21b2017c01b08b6 0x49206ec51b023a) (w 0x1ac185410f8392 0x2f2c076810f003e 0x11bc23a8645071e 0x169c0ca82f105e6)) (q (w 0x1ec426387c708d2 0xf0c01e87bd0f7e 0xcc58786b4803f 0xe3c06e861b0f6a) (w 0x39407684751876 0x7c583851b1142 0xf43de87bf0f62 0x162a00fc3c3093a)))) (q (q (q (w 0x19140d485ab09ce 0x3c413a82850422 0x1ae1c7863d0cb2 0x6435a82b5020d) (w 0x1efc3d8806b01bb 0x1ae3a8803d0f7a 0x41e0b08c65050d 0xc1c185823500d6)) (q (w 0x1b3c363869b0c4e 0x228421e847908ea 0x1ae3df87b1160e 0xc1c1858235020d) (w 0x216c62587b4820f 0x1ec4083867f10de 0xf43de87890f7e 0x10bc20c849d0f6e))) (q (q (w 0x20415a8774823b 0x21bc42d87b5161e 0xf43de87890d22 0x54621784230832) (w 0x6a62d4846f12a1 0x51c3b781510239 0x6a43db87bf0f62 0x278c5d8411d893a)) (q (w 0x47624e811d08ea 0x51e310891d0f8d 0x374078415188ea 0x5441c780350c7a) (w 0x3d40d4811d01b2 0x12743df87b100d6 0x7c3a883c30b2e 0x1edc21784190846)))))) (q (q (q (q (q (w 0xd9c21784211802 0xac00d87c5005e 0x157418085f0803f 0x1dbc29c8c010bf6) (w 0x1624204402f88f2 0x21bc472887510b6 0x2bd201ac6910d26 0x2cc20189f315a2)) (q (w 0x94c12d873902ea 0x2f5410780350616 0x1efc3d883c30d4e 0x1dbc23a846f0f12) (w 0x1ef433d85a708f2 0x25c46004035807a 0xbc3e385e7006a 0x1edc3da84790ede))) (q (q (w 0x21b423189b0805f 0x1ef43da83410bce 0xd63a887b7007a 0xf9c0ba8b79187d) (w 0x21b44f380511362 0x2bd2035c3410f12 0x94c25e80cb0132 0x1a6c183830b05de)) (q (w 0x1444f28a770d9e 0x2cc01e87bd0f62 0x1ef43da8341135a 0x26c44d640cb807a) (w 0xf43de87b50682 0x32a06cc02b0f6e 0x1ac26680d902ea 0x266401a85391802)))) (q (q (q (w 0x5343a885130772 0x1ec43da802f018e 0x6c01e87bd0f7e 0x11bc01587b7003e) (w 0x1f1423c876f08ea 0x1a6c53382a8805f 0xfc0208b990e62 0x1f1c1f283870a9a)) (q (w 0x2dc1aa891d07f6 0x2d3c35a85971802 0xbc587842f12e2 0xac3db801f0036) (w 0x1f1423c876f08da 0x14c41f888768037 0xbe2fd8b24803f 0xac00d81470f6d))) (q (q (w 0xc04260401b8f8a 0xd607581608057 0x31a020c2dd018d 0x6ac063406b836a) (w 0x36614980c68197 0x31a06ec2af018d 0xa5c063411d852a 0x5360d880c6828f)) (q (w 0x31a0a8c2ab018d 0x9dc06341ab855a 0x6ce0d980c68363 0x31a0dac1b7018d) (w 0xa0415f41b78372 0x6ee14081ba8373 0xba20dfc281037d 0xa0417341c98502))))) (q (q (q (q (w 0x84e17080c68423 0x31a121c2df018d 0x31a40634277851e 0xa3e16b80c6850b) (w 0x31a149c945018d 0x26ac063429585da 0xaae37480c6852f 0x31a156c2d9018d)) (q (w 0x23cc06342af93e2 0xafe56480c6856b 0x2c7a024c049018d 0x255c06342d78502) (w 0xb765bc80c685b3 0x31a16fc8db018d 0x9e406342e193f2 0xb9e2b380c684f3))) (q (q (w 0x2dc2174c333018d 0x262406342ed8502 0xde14080368627 0x31a164c2810591) (w 0x37c063433391aa 0x8ae11580c681bf 0x1b7a15dc2bb018d 0x82406343518502)) (q (w 0xe1e46680c68413 0xdca0b6c16d018d 0xa3406342818502 0xdce1cf80c6851b) (w 0x1bca063c21f018d 0x27040c4406580ca 0x626348869510de 0x1294353899916fa)))) (q (q (q (w 0x81210fc47708e2 0x19cc550861312b6 0xc2446c82f117aa 0x226c24283071782) (w 0x288210fc4a5043e 0x223c37289671762 0x2f043238651090a 0x38c10243958612)) (q (w 0x317c43e8842873f 0x18441838a4505de 0x2db441c801706de 0x11c40ed87f91092) (w 0x134426a8bb108da 0x1b9442b8ab110aa 0x191c328839511de 0x1fe442481891222))) (q (q (w 0x160454a4189873e 0x239443a82d4872b 0xf660bb849285ab 0x207423a846f0dfd) (w 0xfc62d385c50b86 0x3b43098bb11331 0x109e0cc8bec87fb 0x26f40028029185d)) (q (w 0x10a6197803d0502 0x441fd835516bd 0x6dc27c86d1077a 0x26f421a85930842) (w 0xef619789211646 0xe1416883b50f91 0x10a42d081ed0712 0xef419789bd086a))))))))) (q (q (q (q (q (q (q (q (w 0x1d6c30380c6870b 0x16842cd82b9058e 0x15dc1168238818f 0xd34517854d0da2) (w 0x1cf4352841302ea 0x18445be881d04a6 0x1bd439586670616 0x1d3c1b087790d26)) (q (w 0x180441188210b4e 0xdbc40d875b123a 0xf440c8bb909ce 0x31c3db8607102a) (w 0x31e2cd8385102e 0x1aac36e8a6f0889 0x31c1b088050d26 0x206c0d084570eb6))) (q (q (w 0x247441187b70fca 0x18044108607102a 0x25ec1bb40c78b36 0x1a8430b834514a6) (w 0x13640ea422d80d2 0x3b4072822d16fa 0xfc20eac0691832 0x1a44349888f10ea)) (q (w 0x170c1d78536845b 0x22d421542398b8a 0x8e439087230d5a 0x2df453786790e02) (w 0x7540cc822d0612 0x20120eac5a700d2 0x115c3ad81d50852 0x208440a80c7102e)))) (q (q (q (w 0x247430086071046 0xf440c87e51036 0x31e40f87b70b36 0x295a116c2bd103d) (w 0x18043e642398846 0xd3648e88228573 0x3a2063c22d018d 0x3a618383091782)) (q (w 0x31e06382c7103d 0x2d4463b80810e3d 0x108415e8a408103 0x117c520422d8102) (w 0x107c2108c770102 0x11e44f04081845a 0x2060408b22845b 0x126c5a9853b059d))) (q (q (w 0xfec163c35f057b 0xcbc1bf83b5081e 0x20c1a88b22870b 0xcb41b64351865e) (w 0x14bc2e5432d8722 0x7ac31385770e4a 0xf745de81bb123e 0x30bc1b6837d06a2)) (q (w 0x2d6c1c2846d065e 0x65c3c080810ece 0x120416341eb90aa 0xe1419681eb06a6) (w 0x7ae4de8b6716b6 0xe6429d86010ae5 0xdb41be83dd166e 0x2d6c0f5803d185e))))) (q (q (q (q (w 0x126a0f5c32f070a 0x164c03b88bf0e52 0xb445918b670502 0x10d419781eb000a) (w 0x2d240084005865e 0xb5c18d88bf00ee 0x27ac5a785930842 0x7ae1978c77085a)) (q (w 0xb5c18d83fb0eed 0xcbc63b842306f6 0x441fd87d48503 0x12241408b22858f) (w 0xa0600281eb092e 0x122414083511189 0x16197800503d6 0xdec16382e9072d))) (q (q (w 0x23a459189710b26 0xcbc002892118ee 0x10b420782bc83d7 0xe4c1cb831b06fe) (w 0xcbc4908c770632 0x101c63d41eb83d6 0xe2c1744281858e 0xcbc14081ea857b)) (q (w 0x161af8005057a 0x7ae211842106f5 0x2412025c04b09c5 0x314c1564281898e) (w 0x7f418542bd8b9e 0x244407186d4858f 0x27fa16bc9c105a3 0x2542174c6d51542)))) (q (q (q (w 0xc6623785a9093e 0xcb623785a90b89 0xa2a197c8950875 0x195447281450042) (w 0x21bc25288bc8043 0x17fc58d4145911e 0x104035811c86a3 0xd4e0da811c80d7)) (q (w 0x1f0a1afc4971581 0x24ec00d436d966e 0x6e3e1836d0f72 0x1bfc37e83cf14bd) (w 0x2de05b804e86db 0xc2a1bdc3c70871 0x18bc10c40bd817a 0xdf625c84008433))) (q (q (w 0xdfe40789b5103d 0x15e21c2c3d718d5 0x21c00b43898a82 0x185c5be4017810a) (w 0x1bc3fd438b9466 0x1b4a1dac01b00f6 0x29b42a78c55094a 0x31521dec5a7165e)) (q (w 0x9cc161436d86da 0xf1e033868c8587 0x180427d858d0ba9 0x17460c43cf8a76) (w 0x294c1c543d781da 0xf7634d86510cda 0x6a1f8c17911a5 0x6cc00d41f983f2)))))) (q (q (q (q (q (w 0xfee2cb82908367 0x40608081090ff5 0x4b402183fb088d 0x2ba413c40438212) (w 0x6a084c91b05ba 0x14fc2bc407380e6 0x7d60fa801a85bb 0xc2c17882590cf1)) (q (w 0x5921fdc309060e 0x2fda0b2c4c71202 0xb6414b8197182a 0x28460444018362) (w 0x30544f987dd184a 0x10543d380ad0dd6 0xf040508c248853 0x59a0a7c14f0162))) (q (q (w 0x2cdc3d343c1815a 0x247430e442b862e 0xc5c20f81930416 0xc5c36887a70b7e) (w 0x64e18b87a70cd2 0x1bc2105c6e7062d 0x68404887f307ba 0x247436c86bf06ce)) (q (w 0xc3434787a7007a 0x82c35b8317063e 0x24743d641938326 0xc7e50b801a8417) (w 0x64e18b87a70326 0x2994159857103e1 0x64c27d83170322 0x82a0c8ca3f063a)))) (q (q (q (w 0x1c1c186868f03aa 0x1b6437384ed0856 0xc7459f86bd007a 0xc5c63b86bb147e) (w 0x6460c8801b0326 0xc5c0c880dd0f19 0x31cc35e41918ff6 0xe5c49d876c8327)) (q (w 0x1af40c98393073a 0x7c61c889d08327 0x1192105c17d06f9 0x147c37e43178012) (w 0xe4e290889c86fb 0x66a1cbc51f0dfd 0x3bc010419b8946 0xc162d383048043))) (q (q (w 0x6a15ec5d10579 0x9a400d426784ce 0x6b60d6801a84d3 0x6a065c0cb0035) (w 0x9b400d42b38566 0x98e131801a84db 0x6a042c0850035 0x1fc00d408b8116)) (q (w 0x1ee03d801a80ff 0x6a037c06f0035 0x53400d407780ee 0xac6158801a829b) (w 0x6a0a8c1510035 0x74400d41cb8396 0x73e0e7801a83a3 0x6a0d7c1af0035))))) (q (q (q (q (w 0x79c00d40838106 0x7b60f6801a83cf 0x6a0e6c1cd0035 0x7dc00d41ef83de) (w 0x6e0f9801a83ef 0x6f20ecc1db03b1 0x76c0dd41bd83b6 0x6fe0ed81be8377)) (q (w 0x232047c1db011d 0x76c0dc408d83b6 0x76e28f85e08373 0x22ba0f9c4c514fd) (w 0x89c0dd442b8322 0x1682113c4f909fa 0x21020f3c7fb03ce 0x6ac148442d80b2))) (q (q (w 0x644218442f8362 0x10c608d86e70636 0xe2a21ccad314e9 0x1afc34986491542) (w 0x684144891d06c2 0xc3418f82270d6e 0x1b4418e81910d1e 0x64c21886e30856)) (q (w 0x97c23a87da844f 0x184c30d867d0ba6 0x271c07680e50c1e 0x97e1838235065a) (w 0xa54113c2270ff5 0x9dc0ec81e6852b 0x16f416582a1040e 0xc6c1ce85990bd2)))) (q (q (q (w 0x37414a85fb0f1a 0x64c2df831d0362 0x64e11387fb007a 0x26413681811401) (w 0x9de0e6819283cf 0x832035c59100d5 0x259214ac26904c6 0x64a165c9d9085a)) (q (w 0x2e00a80110016 0x4629e83350a01 0x286200ac0ad03b1 0x243c0f281c5004a) (w 0xd04364894914ee 0x7963568c7900d2 0x253a186c901161d 0x20b218dc5050a0e))) (q (q (w 0xcd421a431d923a 0x74428c432d892e 0xce445741d186b6 0x25344a3819286b7) (w 0x10ae47b8292873b 0x762216cc1f0cc9 0x4443a982a3048a 0xd8c0fb424584fe)) (q (w 0x8321b1c2a7054a 0x9f415384318396 0x7e221fc79f05f2 0x9fc13b41f984d2) (w 0x64a13bc8b1115a 0x5bc09a81371882 0x6cc16c444582d6 0x111e22b882c85b3))))))) (q (q (q (q (q (q (w 0x7d21d7c3af06f9 0x154450641f586c6 0x3940c3436385e6 0x1a4c1c540018002) (w 0x2cc1868192830f 0x694279430d815a 0x69629989070a66 0xb3a227c4a51901)) (q (w 0x308c274885f051a 0xf4c292428d8a76 0xf4e1f0844a859f 0x74200dc1ad0035) (w 0x125c53141d18aae 0xb3c1e943e19186 0x112e01881ba87a7 0x116e29f82690af9))) (q (q (w 0x2a00ac0b10029 0x2a22fc4dd0972 0x101427084b7095e 0x15240d784fa880b) (w 0x1cc03f8226835f 0x51a231c27f00e7 0x90e0a882430196 0x2a228c45108a5)) (q (w 0x114e2ff83510982 0x64a232c0b30015 0x260098009001e 0x2a007c1cd18d9) (w 0x4e0bc8937097a 0x7be14f821d03dd 0x35210ec4470eb9 0x99e0ba809f04ce)))) (q (q (q (w 0x2294552829512dd 0x15942ab84bb05a6 0x91c0ec429f8bfe 0x119e501811c848f) (w 0x91a020c04106a5 0x1c40c94045808a 0x4e0828012848f 0x235c2e7804304f5)) (q (w 0x9ee243800a8087 0x1ec0a98135044d 0x2d7424b80a100de 0x340a0406f84da) (w 0xe5c5e6407b82e2 0x13dc4ee413583f6 0x2d7423280d282a7 0x7ee136817182ea))) (q (q (w 0x2d740b884030015 0x130c62b422784da 0x45c20180b30dd6 0x3a21a9c00902ea) (w 0xf8a232c4a107da 0x14b41be4469826e 0x9f4218447198ce 0x10c615182a7041e)) (q (w 0x11de34d862702c1 0x41a113c175044d 0x192432788e50d32 0x1cc42bf83ca820f) (w 0x6ba243c6e50df6 0x14ec2ec88e70b1a 0x6be00482db1072 0x290404481fb0e89))))) (q (q (q (q (w 0xbbc2188bd48113 0x9f415141fb8012 0xa8e0048c15041a 0x3f41ee86fb01e5) (w 0x30641eb89d301ca 0x25e2218c4e70466 0x242d844938986 0x1a6c328838a8937)) (q (w 0x2cfc22584f88943 0x180429d8add0b1a 0x12be59b88268897 0x1e6c25bc9c30c21) (w 0xf400682448983 0x12fc0a98460801b 0x54e0048175084a 0x9161f488a31039))) (q (q (w 0x203c3a28c5d1739 0x12b42598482884b 0x4060808b2a88c3 0x120e24b84890015) (w 0x1db200dc0830035 0xdec26b44899516 0x21d434c86e509a2 0xdee324864f0ca2)) (q (w 0x1c941f4869b08c9 0x169c4b4895312a2 0xf861f0800a892f 0x27742cb80450551) (w 0x2410640458f5e 0x12b60048972841b 0xa3a16dc00905b5 0x2417c428f8012)))) (q (q (q (w 0xab600482ac85f3 0x233a15fc009057d 0x2460a44c38012 0x9e60048278898b) (w 0x310a26bc0091841 0x242ed44d98012 0x138e00489f289c3 0x2b1a279c00918a1)) (q (w 0x2418944f78012 0xb3600482cc8627 0x179227cc0090fbd 0x2406844fb8012) (w 0x13f600487b281a3 0x2b3a15ec0090579 0x2408445018012 0x14160048a1c8213))) (q (q (w 0x1112200c0090801 0x241ce44458012 0x7be00481ee873b 0x10fa14ac0090529) (w 0x2414f443f8012 0xa7e235800a8013 0x11ae08b804502dd 0x492232c9c308c9)) (q (w 0x242c005450786f6 0x1184245800a8a23 0xc8c0d344618966 0x211c24b8844834f) (w 0x1194092448b8fe2 0x26cc1f4806910c6 0x2cac288446580d2 0x125e20f81170c5a)))))) (q (q (q (q (q (w 0x12fc0a9826b09c5 0x6e134801a82a7 0x5614e801502dd 0x2f3a134c1370419) (w 0x12944168177081e 0x2c42259c49d053b 0x27fc28d44bf984a 0x144653983b9071e)) (q (w 0x43a289c01d023d 0xbd41c789e513fe 0x145e1a083710946 0x9a2141c2831819) (w 0x2fd43fd83e3015e 0x100c05986eb15a2 0xe441ff849084d3 0x66447786888723))) (q (q (w 0x30643238587033e 0x3ac03480650f9e 0x146620989f487c7 0x2c14488821911fd) (w 0x1bb4327862500c6 0x1a143438c1907ae 0x68414480eb123e 0x146628c87448433)) (q (w 0x223c0a283bf0725 0x216a0a2c647090a 0x191c472886f112a 0x2f544c543938c92) (w 0x295437286db08ee 0xe4c09289c913ca 0x3dc07c80eb094a 0x17dc62243938bea)))) (q (q (q (w 0xe4c28fc857077f 0x1d9c40788490ff2 0x6721c9c497103e 0x8b409286dd13ca) (w 0x3dc1c98855003a 0x21243fc80eb0bea 0x1d9c24b880f103e 0x7b45f18b3e833b)) (q (w 0x2d412882a7049e 0x2fd40c982fd0396 0x171c27689eb035e 0xcec61841af8932) (w 0xed40b880d516ba 0x109431c817507ce 0x1fe40d7883909ce 0x171c40f880f0682))) (q (q (w 0x16d417b8786835f 0x6bc131829505b6 0x14020d7c81f094a 0x215c0f6c449174e) (w 0x215424c81af045b 0x17c00e89d6835f 0xe3c2888bcb13fe 0x18841228a7308ea)) (q (w 0x3a00ec5a7094a 0x13d419c819117ea 0xcb43b6855d13aa 0x3e33383010a72) (w 0x93e028822718b9 0x21b441c849d001d 0x207c1a087f908aa 0x215c29c824f101e))))) (q (q (q (q (w 0x6743c08497035e 0x152a007c767105a 0xfb43b689530aba 0x127428b83a108ea) (w 0x203c40f88490ff2 0x1e043b38539092e 0xed4113424f833a 0x3dc127842504a3)) (q (w 0x14e4333800f01f2 0x6bc1b8801d10ae 0x21243fc819d0f02 0x210c1a08767105a) (w 0x3e4078497103e 0x1b6c26c820f0e2d 0x73c28884ef01ea 0xbcc17881a908ea))) (q (q (w 0x1fe425286211286 0x21543b3880f1092 0x6be24b881f006e 0x73c18089050a29) (w 0xb1214ac557093a 0x145443f804b0b1a 0x155c0e783011502 0x3c24b81af10ae)) (q (w 0x27fc431400f905a 0x6be1f683a5071e 0x6bc41b84a10d9d 0x29cc436893f01ee) (w 0x1a40cd8341094a 0xbde279889e85b7 0x1e0424c82db0459 0x215401b8843033a)))) (q (q (q (w 0x203c40f88490ff2 0x3c4168767092e 0x26b4266837a833b 0x93a19dc06913a6) (w 0xd0419d80f901ee 0x21240ab81d510ae 0x67424b881f105a 0x1fe4407800f0ece)) (q (w 0xfb43ec810e849f 0x66c1278a73127e 0x1fe4421834106e2 0x1a424b881f1092) (w 0x6743b3880f001e 0x11e4283410f905a 0x2ef44e6424f81d6 0x2644333820d0ff6))) (q (q (w 0x1344f682d3070a 0x127425288570aae 0x55c41c810f09d2 0x93c3c0881f1092) (w 0x203c0078069033a 0x1fe43b38497105a 0x2fd4468819285a7 0x250c23682ef13d6)) (q (w 0x199c24b881f0c42 0xe4e19c84f4870b 0x13418087fb058a 0x199c1c2885717e2) (w 0x55c41c81b905a6 0x1e04087881f1092 0x3c034819d049e 0x1d9c24b882d101e)))))))) (q (q (q (q (q (q (w 0x4cc010400f8ff2 0x12a417886530c2e 0x17e401a885717aa 0x192432788e50d32) (w 0x1943fb80f901ee 0x21243fc80eb0bea 0x207c01b8843101e 0x1274443874518ba)) (q (w 0x1d9c0078497091a 0x2aec1ec8afa809b 0x1814246804d0f02 0x13642a849d001e) (w 0x191c472886f065d 0xe24612410f8c92 0x9b4443891b0ad2 0x1440be84150416))) (q (q (w 0x43c03281250e8a 0x1d9c3c080eb0bf2 0xd040078605091a 0x207c42a80371086) (w 0x4ce026880f092e 0x55e6128abb0ed9 0x13841c882630f16 0x3c302848d0266)) (q (w 0x43c092413390aa 0x125c40f878101d6 0x24340ab410f8ece 0x181424681770722) (w 0x1340998069021e 0x215401b88430682 0x1d9c24b880f103e 0xd43ff404d801e)))) (q (q (q (w 0x12a42558969060a 0x1a64323888f10ea 0x239407586230c9e 0x2cbc41c40358c92) (w 0x17c4205854d08b6 0x13ec180884308a6 0xd442b80090bfe 0x21243fc864711de)) (q (w 0x1e0424e800f101e 0x1343b38497103e 0x187c312814a8013 0x12a4255899908f6) (w 0xc0405184528267 0x4cc42b85ff09f6 0x9b44f280d50126 0x3dc028817d082a))) (q (q (w 0x19408f81250e8a 0x203c42487f90012 0x1e04075849d001e 0x1343b38497103e) (w 0x263c10a86788013 0xd8c53780658616 0x223c34c89690b86 0x1924323864f10ea)) (q (w 0x8a4108414b8b4e 0x26844fe86570b76 0x67617e80b882af 0x2f54491898f12e9) (w 0x1db40ce84d7041e 0x185c1c783a102ae 0x39407a80f91796 0x1fe4092812313ae))))) (q (q (q (q (w 0x5dc2df87671092 0x1342d3849d001e 0x125c40f84ab0952 0x29bc18280648417) (w 0x223c34c89690b86 0x1924323864f10ea 0x1fe42d384ab0416 0x13424b881f1092)) (q (w 0xc041ec845280cb 0x2fd426b420b8bfe 0x79c20a82671236 0x215c032805118ba) (w 0x5dc24e87670416 0x942004c00f0012 0x4920abc66702ae 0x1fe43c080eb006a))) (q (q (w 0x13424b881f1092 0x1d9c407800900d2 0x25a438285c28423 0x19410842158b4e) (w 0x243b3880f00d2 0x210c5b08a1080cb 0x2f6c13786af0a7e 0x20e40cb864d09f6)) (q (w 0x3ac4ef8b29024a 0x127424b881f0f02 0x1d9c407800900d2 0x3c03288570bfe) (w 0x3c03288570416 0x83c4c24009893a 0x2f6c19f84d910ae 0x160c421810f039e)))) (q (q (q (w 0x223c44a889310b6 0x192432388e510de 0x3ac28d812501ea 0x125c407881f0f02) (w 0x196004800f0ece 0x1a640b089c7075d 0x193c47289e105aa 0x2aa087c1250c92)) (q (w 0x2afc05f80c50792 0x1a4434b888f0c6a 0xbcc33b843904b6 0x2fe2d3899505e2) (w 0x1d140ab806f1849 0x83c1648093017e 0x185c318848f0cee 0x43c07680e50c1e))) (q (q (w 0x29cc4ca82f305e2 0x16fc40788490ff2 0x169c007806502ee 0x207c3b3804d0012) (w 0xed40f3406f892e 0x82a049c10d17ea 0x1bc42b80bf8976 0x2102032c065001e)) (q (w 0x14ac0cf806f85e2 0x2ca41cf8a73132a 0x21243fc878101d6 0x1940048767101e) (w 0x1342d38497103e 0x31e41c68552821b 0xca43f7847d157e 0x66429a888f0d5a)))))) (q (q (q (q (q (w 0x1a4434986950e1e 0x2a645be8bd512ee 0x185c38186a30dae 0x3b4072860f13fe) (w 0x265417982f1021e 0x50c0abc5a714e6 0x207c42487f9021a 0x132c3b38497101e)) (q (w 0x194004804d001e 0x146c07a8a14821b 0x125c40f878101d6 0x1940dc80090ece) (w 0x3c08688570bfe 0x215c05f800e80cb 0x15da032c065021a 0x170c55f852f0a9a))) (q (q (w 0x2f5423b87250e62 0x3ac1cf89950c2e 0x2442487f90f02 0x3c20a805f00ae) (w 0x1940348c5d04da 0x125c40f8767101e 0x138a026c04d0b4e 0x99c04980578962)) (q (w 0x1a4028804d044e 0x19462e8415101e 0x1202026c00f0ece 0x5f452e8301097a) (w 0x1e04075851b01ea 0x31740048497103e 0x13442b876700ca 0x30b45a54009801e)))) (q (q (q (w 0x17fc004818116ba 0x1054136804d10ae 0x1940288c5d00d2 0x263b3880f001e) (w 0x3e24686051619 0x184c1c780950265 0x12ac254805b1796 0x3e40758035024a)) (q (w 0x2cc240404d81ee 0x1d140be84bf019a 0x2da448a8331009a 0x494028840f023e) (w 0x20b40078855006a 0x2124004849d094a 0x1d9c3c080eb0ff2 0x136201ac497103e))) (q (q (w 0x17dc524404d839e 0x17e01a8857093a 0x2e6c05e83a91489 0x189445a869311fe) (w 0x11e4127861f13c2 0x196075849f0946 0x1452182210901 0x19441680938012)) (q (w 0xd442b805f10aa 0x207c42487f90f02 0x241b78767092e 0x140442b4035893a) (w 0x207c42a84990966 0xa7440f405f893a 0x125c0048035093a 0xdec23a810680cb))))) (q (q (q (q (w 0x11d44f18aae819b 0x41e02d861305ea 0x5d44fa897f01a1 0x3e407b81070e8a) (w 0x334092811f01ea 0x127442487f90cce 0x14e452084a3093e 0x19442b876700be)) (q (w 0x2424b881f006a 0x95c3848acc820f 0x11d418586a71876 0x193c1bd88ef0d32) (w 0x7a086c4e70c8e 0x2f2c099c38f08ea 0xa54421810d0246 0x127c42487f90112))) (q (q (w 0x19442b85390946 0x17c0028839103e 0x3b40048497006a 0x5863b3810701ca) (w 0x11d43fa8b6b0615 0x193c1bd88e50d32 0x15744ea41818c92 0x22c41d085910eda)) (q (w 0x48c17480f5071e 0x5840dc81a10302 0x127c24e88490ff2 0x19442b85390946) (w 0x17c0028839103e 0x243b38497006a 0x14c4ff813282c3 0x1a4c23a87ee8267)))) (q (q (q (w 0x94c4ff830b071e 0x2240b880550342 0x58402881330e8a 0x14e441c8a41020e) (w 0x1fe424f84a3000a 0x17c3b3881f1092 0x215c24b8009006a 0x123c521405580ca)) (q (w 0x215c02a882d00bf 0x2424e803500ca 0x1d344b382c6806b 0x22d434984d51762) (w 0x271c33f868711ca 0x147c4b682f305e2 0x21243fc80051072 0x3e4075800906de))) (w 0x207c3c08035189e 0x2ac767092e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6247244621162274576897000398282756),(1,19949194611138482535448580),(2,1876169),(4,136352864862261),(5,14631420108),(6,1121514517064474665),(7,139103322226889),(8,15369609380),(9,9408758316379996889233),(10,569519520464859544133446017065),(11,9335079406134445023319),(13,905318643998433320),(14,172884213733461341704850207277022378893337),(15,4612140935322240917521),(16,1878030183618002949),(19,515044718533180521813973803150),(21,17181958363),(23,140204444344510),(26,136349643169845),(27,1139537709519003701),(29,563008784071827497),(30,2040039),(32,1031422182813835316),(33,9482765982802283536436),(34,569519521387264314457046769705),(35,963883583378350223),(36,136901949448244),(37,109414159106183),(38,127005136961576),(42,9335169479776729309237),(43,8302021216056229675153),(47,1148541614937415837),(53,1130498624762978356),(55,2576128482901691178553171251347460),(57,689131016530862120),(58,1117003218775326857),(59,110510113611816),(61,549711270910478342657527627911),(63,84121834528808),(64,15369576601),(65,110510113595432),(66,84122371432488),(68,9150566955790159380496),(69,110511187370024),(70,7379382251952721133609),(71,900803498022608937),(72,13134545706772720951337),(73,77078319276462177046954037),(82,8117504253867792375965),(85,1216014784571498502),(87,8781505959783715446919),(91,7637843850511506276487),(92,8301967182757513920662),(93,113260906021007),(94,175927296401417),(95,17114603677),(99,14362550358),(100,22541666271249),(101,95118829191208),(102,5699666615676054027702727021600788),(104,12483698833),(108,101167016476724),(110,16711622708),(111,15504023604),(116,792320012448531250890679009321),(121,1612345298024325127),(126,3173137230899041058820),(127,136349710737540),(128,9150553449942435963012),(129,1013423726082072711),(132,77076695566629534834950196),(134,210280674285406517255879031813437918946014722976260100),(135,20771337532982914156803583276543442950),(138,999917328870793351),(142,103366039732276),(144,139654687866904),(149,16711393433),(153,1393940871415209487623391530375617689224880137),(154,940872212478506147679471943739),(162,46691709527480674806709028161969471510),(163,103366442385460),(165,695760690085319935588718723138),(166,90718635196456),(167,5030594717594445920247897218326673),(168,12415565864),(169,69521315270129343913967761),(171,11602063187184626294377348216447309143814460088328),(173,4612122919274463797284),(178,9408843866630572310661),(182,10268885044),(195,69125535169973456806631980914022957062),(196,982999348172499781774869766169),(197,905324690440110213),(198,139103053660188),(199,138555176222744),(200,108311694327940),(201,9798992004),(202,572025878663061566),(205,436896997912944648),(206,1013423727357198486),(210,4612235513113841410093),(211,30528992835899746945236997),(212,68725987065947),(213,12416393268),(214,95118829854760),(215,92797499480925784956904158197163502211151017717997574),(216,1466420),(217,125905154768936),(218,125905692565556),(219,125905155432500),(220,1116994422614433833),(221,774709854475821097),(222,1026915284114505769),(223,1026911433608568873),(227,124832438024648248009474088),(228,138551149953077),(229,11745419304),(230,11208286248),(231,15503515688),(232,1148544912062472232),(234,172884213733461342611802763350782247247897),(236,1035923583015108649),(237,519972560685230348484481522552444830597164),(239,2951807853050911162376),(241,3579091728799552012305),(242,8539149489011801589452036743962649),(244,15237474527328594370598),(245,14161658060),(246,1148557009845190813),(247,57733181584610906826932264),(248,127008962724045),(249,140202162569366),(250,828753600968720424),(251,828759099600601128),(252,828757450198941736),(253,122108296858506441968312360),(254,2150158271677774314972788484948017),(255,4649056922773817245740),(258,423386195406520339),(260,11007107124),(262,12483674284),(265,139100905775156),(266,7707630123940456252785615486599196),(268,20771276772421694232978857711550832665),(269,139103389311123),(270,15033171992),(271,2576128492271973256361501207535641),(272,1148556458747240655),(273,125909249663172),(277,1139536611752910900),(278,1139547059931816062),(281,382498151756754483437504540048796906979353),(283,1612464595372122159),(284,125357748543620),(285,59485508650031222213458178638443257922),(286,1679539),(287,1720444885033271343),(289,139099831173160),(290,38387896242242555669504073),(291,905303799182205060),(294,38085074311363111078428713),(295,37782510828574175773532168),(298,1540284404982276118),(303,19084547268777612254327993814042157657671331695553347957497862),(304,16980385952),(305,11879702568),(307,7674624743720103247912),(308,5030626903733235826676345607438481),(310,11879456808),(311,140754603163873),(315,1148519070116642856),(316,1148513574035103796),(317,139103053660364),(320,1148548762098589886),(321,107598198429882130033434645),(322,12349259828),(324,391842307055493139),(326,1139537714687434804),(327,103915527053364),(328,103366442500148),(329,16711450676),(331,101167016550452),(332,119860593139845),(333,436899746289098769),(335,9224385462233481183389),(337,101166748106902),(341,9298019301845458190388),(342,139100905914420),(343,124806919127092),(344,12416393256),(345,16711622696),(346,118208037281844),(347,101715093651496),(348,139104932274228),(349,138548733771828),(350,9335047911177784369204),(351,828760199649271860),(352,154489773064237),(353,15975429841075831218202),(356,76170443977821177584386101),(357,402911936754039420039921973648824408883204),(358,8301967162414870962312),(359,1153051260872089776),(360,1012754948353606347544638758937),(363,1042469140390452431277776936985),(364,125906429837352),(365,1416266117775047627491371833609860220050440217),(366,9445804948358646071469),(367,140754468184116),(368,125904350126132),(370,77379960255388947599196335),(371,1148554259790503988),(372,123622995624126565484666905),(373,9298010288047657279635),(374,1139537705760907317),(378,119687567288493311217205314),(379,140204712886429),(380,17114325164),(381,127008962633926),(385,140204511453359),(386,1720550988039823407),(388,175930383654953),(390,905309846563332239),(392,1148544912465666193),(393,1153060607593136180),(395,7674683292164526555269),(396,68725987041367),(397,886442145340542844564723785767),(398,17114595424),(399,2039848),(402,1459210814321369092),(403,1002769214664167623753611198530),(406,15369609373),(409,103366442246196),(411,77682302390743850795761800),(413,2535541389538761922537201885978646),(420,229252134248484),(422,136903559987286),(423,84672462872628),(424,140202833731774),(425,118211392807057),(427,4612172462716038299684),(428,172884213733456389944582322237235974709256),(429,15369691269),(430,136899399221272),(431,923341288442667153),(432,1878069770868662313),(433,1720444885033345071),(434,1035945575865450695),(435,2039860),(436,1035941177416278150),(437,1035945575462789254),(438,4259615216634682837613948536345555779667214380),(440,563003285842878534),(441,8744788131264694026292),(443,99143871148959455724503044),(444,12101424440460393652249),(446,4021840609816753848364),(447,103372308125991632708026390),(448,936859236700397701),(451,138546787024920),(453,53174799220554466331786296190658822150),(455,15053020595190753755202),(457,16846200965),(458,563003286044172317),(459,32946918338680239438708780),(460,1135030266232430748),(461,3948067158065498464297),(462,968375086900985988),(463,423386195674996755),(467,114860939934234693262360653),(469,1711436586065436741),(470,53337808882163413455902989872970145817),(472,1013423728363749521),(473,9371981930071911170222),(475,125908847116494),(476,436896997912944662),(478,2341937568904152678801177276535324404637974842568505573404),(479,17114833144),(480,7010483408622471749767),(482,3547327),(483,328796860410282001),(485,13209454080476299665487),(487,1139547610291863716),(489,633896634670517785849616531606),(491,238713322655129605),(493,8412152194057900466201),(494,71947041400352655986627024470765936658),(496,1031444175865364637),(497,17614360213099715810746817313272700945),(504,8191286718313780134033),(506,106397868775004646683508752),(507,262472305868950137102397882384),(508,1013430876330598560),(509,1842148177978671145),(510,3925075450783760369066426662858031348259635206),(512,10921301236434352807944),(514,1153061707440529568),(516,114859316620756203868667949),(523,115465919361883271307444302),(530,74960780162308171616534553),(531,10920963413135516311560),(532,614086268352024420628267409543),(533,136903627153460),(534,1337690042386522153),(535,12617719860),(536,95044101629425987673090375462508357763815804785336328),(540,1819630179841818641),(543,1148519071593185320),(545,14020966762257616683119),(546,67102393526067036201074820),(547,15033639008),(548,17114833101),(549,76473745600619275146928169),(551,103367843513969610435272711),(552,1860040528415645746),(553,140202833707198),(554,20937876489859058136833828505528745992),(555,2039961),(556,124826092304153396034289690),(558,16710983776),(559,1153045214631919776),(560,1031448024693031127),(561,806228455133192232),(562,2576128492271936299822959005212692),(563,66497856856305024539598900),(564,7637807833260030664854),(565,69521425950593788385951785),(568,762604010232545085105524555817),(575,307041169708493860410606764060),(576,136354543149262),(577,14832746653),(578,1265581320789745743),(579,1945624864925425743),(580,74961444515354237941719180),(581,5152356030624469916346449436155945),(584,77380403053827703516528797),(585,125909048418501),(587,215),(589,140204712902876),(598,140204578291884),(599,136904633532512),(602,123709756670112),(603,18857926673),(606,9408771827179080302737),(607,9150598491436335333521),(608,22541666254865),(609,8191345246967061225622),(610,1564844),(615,973058653721318497156032217154),(617,108211478923908318638039113),(622,140752589643936),(623,127007083077767),(624,1153060607593136285),(625,999893685813559441),(629,15436906723),(631,15238051027666000945239),(632,13134644785966536564809),(635,1139531663682019473),(636,1253428),(637,140754602934444),(638,14765047940),(639,69219342092158518741434525),(642,140754602811564),(645,15101100189),(647,255046176679795866753950859272),(648,144295842370696158860698991028647724523542),(649,20771337624602265345131650651827388436),(652,9150490380852599603216),(653,3468379728163712974868),(654,1585320400987480137),(655,16980574334),(659,38388006954235494054682697),(660,53332622934064),(661,328789163828781076),(662,1387164214124494889),(668,17114554525),(682,1648386740299874350),(687,140204713124047),(692,1144045712428351662),(719,17181909145),(727,69825297104955),(732,1148555906038071348),(742,1026935627428962436),(747,1010196854899879905402200621122),(761,139103322087625),(764,17114833121),(766,17114800353),(774,3481897),(775,14499438108649850052614),(776,21475172369),(777,1787965337157812228),(778,84122707042440),(779,1823994134176776196),(780,3318039),(781,1842008532686258180),(784,572025878663102551),(785,169328750534676),(787,3547445),(788,14094467165),(793,3318031),(794,3481873),(795,2695441),(800,3252503),(801,2150158270771006118223134326931462),(802,262470492037476332793191841836),(805,16779067539),(807,3514649),(808,3547417),(809,3318043),(811,120409141018781),(814,3252519),(816,9335083947121561804964),(819,1286291),(822,3547433),(823,435607954788804544791999896000321412022276),(824,14352044320389790793794),(825,1783483730447679532),(826,14499618272979467206722),(827,1819512527466643500),(828,1842030525603495980),(829,4685936917166730846270),(833,10537320595),(837,14794766178158820032578),(845,3547457),(851,14942340130748496445506),(855,3481929),(860,1715930838569099332),(868,3449175),(870,1544804499565822014),(880,136901614051380),(885,7674624745370176069774),(887,2924897),(891,3449191),(892,3481959),(903,563017030408970281),(904,127005942448278),(906,16980386002),(908,762603103169222970812420751366),(910,1843415),(915,140204712960188),(922,88520953921552),(923,8781663611061588770958),(925,210564999929897),(934,15238595941778422685775),(935,38388006895661207014055961),(938,548888),(939,314474552969070140199497277476),(950,136354073264332),(953,1035942826683719814),(965,139103322087600),(967,140202162405542),(969,16980386007),(970,12618144956902430924870),(973,1261030437329993745),(974,140202833739933),(976,11806853043867268268165),(977,8376949633909195151592244694401028),(980,139102650925213),(992,1139541562978214096),(997,29319919473868719998050326),(998,140754199715892),(1000,2576140869556192473976843096408108),(1001,15101173961),(1009,15385147562958699012137),(1011,1153060608666992797),(1013,29140413972516),(1015,1878069770264682532),(1018,169328750534692),(1019,34086538346504),(1021,136349240836228),(1025,1720444883154198590),(1038,14093884496543895789647),(1047,1585335794821341257),(1051,12618144960200965808201),(1061,1711436584052203597),(1063,1333121018059104264),(1069,12618036868861838114889),(1072,470472832083651593937569374281),(1073,29319919527911915526496276),(1074,6003845802397697481859374094794756),(1075,1720444885033271358),(1076,115465919361872275654205518),(1077,3416421),(1078,3468379737509561810952),(1079,3383639),(1080,2810185),(1081,31133308234815862963617800),(1082,3416445),(1083,563009333559525456),(1085,4612235513113774637133),(1088,1153061708313116883),(1092,2056412),(1093,139654687866976),(1094,1540300898059345987),(1095,3383679),(1096,14094508165),(1099,1612349146651205702),(1100,2892061),(1101,1445725305884565583),(1107,17114833145),(1109,1387168612170965012),(1112,140200082030742),(1113,3579091739247999860806),(1114,3514721),(1115,2892097),(1116,14130701413051953504329),(1121,125908712800453),(1124,108099036648620036),(1125,7010469897823791005838),(1131,1802455),(1132,1261030437598470149),(1135,16980263069),(1137,1144037465621446861),(1138,3416373),(1142,1013396238090027144),(1143,3383655),(1144,184667377609375761),(1146,58488547095799759462933123253595029532),(1148,140202833739929),(1154,1148548762098712766),(1156,4612235508163019161636),(1158,140752589529248),(1160,983009019209995691254937231378),(1162,13758963848),(1163,110511187476625),(1164,14899929238),(1165,936844940499099784),(1166,2089209),(1169,69827377725502),(1170,2629929),(1171,15237474523479968129046),(1172,5152286701149666038394332898271368),(1173,628941247698974383220416757902),(1174,2576175538225075449395465035399212),(1176,176480005865564),(1181,2072825),(1182,3579082725450735730696),(1184,572025878663118877),(1185,69827377741886),(1188,3449129),(1189,123709756727446),(1196,12618144956902162448454),(1197,14942159953224739758086),(1200,3514711),(1203,1585336894333083677),(1204,208915733127260),(1205,53332622934078),(1206,572008833883742228),(1208,1794205),(1210,68727664902206),(1211,69827377856560),(1214,314470321470415540720478142508),(1216,1261030437330010129),(1218,115457101795687044351639596),(1221,124826276812127629019258942),(1223,15053034108739421585474),(1225,1153045214564835488),(1226,69827176415294),(1227,1878069771338817604),(1228,14610298737421724516418),(1229,563005484932898857),(1230,1071953480082833553),(1235,1337624621243465764),(1238,2951807853050911178760),(1239,279245718563242001),(1243,9150274191577006022788),(1245,127005942497455),(1247,140203706245310),(1248,3449113),(1250,15369773261),(1251,762603104460553606615871422470),(1252,1002816059322052934992117514246),(1257,1261048030589820950),(1258,140204511707358),(1260,10920927384338228887560),(1262,122060220809414),(1263,3726481016211514793992),(1264,1878069770264682516),(1265,1589839394112970772),(1267,3579091736498750930966),(1269,15369732229),(1270,9408879935014238273736),(1274,74961075566961964667256977),(1275,138551150108828),(1278,120407261945996),(1279,15089733919008555704326),(1282,140204712624301),(1283,4095636594410358423596),(1285,16711418009),(1286,1720444885033402430),(1287,138555176222816),(1288,1130533264211607716),(1293,139104865722574),(1295,108313439338637),(1296,63473212927221098099327446318045315116),(1298,89467521215953768353660936),(1299,188022797295683),(1300,136354408882380),(1301,108099036849946628),(1303,62871559003799854209179781),(1304,25503432811),(1307,208915598639163),(1308,140202833682585),(1309,136353871487108),(1312,136354073288905),(1313,1148541614937571529),(1314,262470492148165809933201719312),(1315,2804229396311583113222),(1318,76170591772475986719899784),(1319,12101501009351378804744),(1322,8032705751221024315005589015511069),(1324,118210252128422),(1325,210015244607582),(1326,140202833838225),(1328,1612345298225651719),(1329,14765711556),(1332,7674764365205163180177),(1334,1711436586065633325),(1337,423386198627786759),(1339,12618036865012607426579),(1341,1148555359436914878),(1342,10920927381589449711621),(1344,140203236311206),(1346,1135030266031128732),(1348,130873230537754817587347464),(1351,104465550336023),(1354,563017030140936221),(1356,1819512527466668073),(1357,15503999151),(1360,1261055727171215367),(1368,1585335794821480477),(1369,3579091732646768836616),(1370,118211594543302),(1372,110514207334535),(1375,1720444885033402462),(1378,936844940499099788),(1381,1067478469435760772),(1382,906280312266797301755026128942),(1386,140203236540614),(1387,1585320401457192977),(1389,16980385988),(1391,31133418946813199999639560),(1392,140199679279254),(1394,8153897781426362400790),(1395,4612122919274464075798),(1397,14765744324),(1400,129757876101284),(1401,129757876101316),(1403,1022595903215233217652853497929),(1406,33249260510085932839911446),(1407,1544791303614152742),(1413,1153061707239112879),(1415,14765596805),(1417,127006345150599),(1420,1148544913740783817),(1424,125908847050885),(1426,140754602811582),(1427,1139548160517439645),(1428,238710573406298120),(1432,1878056574447427625),(1433,1612420065151172678),(1435,2040033),(1439,139103590695076),(1442,1261048029516054545),(1443,16710893635),(1447,1802387),(1452,1860038328989663302),(1454,7563957791726800871560),(1462,140204712960220),(1463,140200082030758),(1466,15101001881),(1470,1819630179841818665),(1476,62568921720526574835605640),(1477,31133566520765789206003734),(1479,101166815166614),(1483,1540282755445891091),(1484,14093884498193632993367),(1487,1585320401322975249),(1491,140204377366732),(1492,7010555477762455486575),(1494,2576128491667288936085707345477676),(1495,15235514564),(1496,193520556818509),(1497,1010265461440143036158426333250),(1504,21475205161),(1506,140754602811567),(1508,10920927384338698674184),(1509,15089828501747556081668),(1511,1013431975908999325),(1512,2150190453584401461496005454520324),(1514,1819524075560099884),(1516,8296352310013454361379438493581316),(1517,17114652897),(1518,89471357796387604540751878),(1520,1387164214124453908),(1523,125908243038405),(1524,1387137825308483604),(1527,7305658333200229924999),(1530,16644235396),(1533,104465954029703),(1538,1585320400316342301),(1542,1603338098971279396),(1544,1261021641035620359),(1551,1878121997670981673),(1554,136354543165644),(1555,1139548160047980764),(1558,1148554259522642124),(1561,1117016417277452492),(1562,127005539819670),(1565,262474421489161483201370275844),(1571,3726571094801937276948),(1572,1116979029385289869),(1575,3468379728163981434902),(1583,13209454080476500992079),(1590,138001461330070),(1596,99135717629532080812924953),(1598,104465551376519),(1600,12618036868861837647879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733141 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215423c89e31561 0x1e04075803500aa 0x17cc61240558ece 0x20b4004800f801e) (w 0x110c55f406580aa 0x189c44786930e4a 0x20e44e3867f11ca 0x169c4b682f3000a)) (q (w 0x103c42487f910ae 0x21540048055105a 0x3ac28d80f900ca 0x125c40f8781006a) (w 0x12ec04941078ece 0x19402a882d020e 0x11fc226808880ab 0x13443a6838b017a))) (q (q (w 0x1a4c09284d51762 0x1a1c472864f116a 0x3e417989c70cfe 0x21243fc851b12da) (w 0x1441c80550286 0x207c3b382050012 0x27d2032c035092e 0x8b2049c41304da)) (q (w 0x15442a849900ca 0x18142f9849080cb 0x1264032882d081e 0x19602a800910aa) (w 0x2afc3a68a6d0fa1 0x189c44788b50e4a 0x21ec4e3867f0d0e 0x250c2d382f305e2)))) (q (q (q (w 0x6a442487f910ae 0x207c01a851b01f2 0x1940028839092e 0x332083c0090ece) (w 0x6a4559812507d6 0x2f8412f830a819b 0x239443a86990dca 0x586324864f0ca2)) (q (w 0x21ec3488c3b16b1 0x188c2c185890cde 0x58407b81a9050e 0x13520b0c51b01f2) (w 0x239445a8693017a 0x58442141718d0e 0x3340b88be100b6 0x14e404487f91092))) (q (q (w 0x125c40f8055020e 0x1940028839006a 0x2b820b0c0090ece 0xa1c0b08271039e) (w 0x1fe404480cd02e2 0x14e407a80091092 0xd428d8055020e 0x1d9c24b881f00ca)) (q (w 0x9f406889f4819b 0x6e426088b10e8a 0x41c29c8a41019a 0x207c28d80f50cce) (w 0xd40048767092e 0x239445540cd80aa 0x10e412d869312ee 0x16c30986170ce6))))) (q (q (q (q (w 0x224133805680b7 0x1c4202bc745081e 0x184c0ec8673041e 0x6e402e82a70852) (w 0x16c3a2891b00ae 0x3d407c810f00a2 0x21243fc851b040a 0x125c40f8009081e)) (q (w 0x334416805502ee 0x25b417882f305de 0x215c01a80650ece 0x24207879c80af) (w 0x15c066882d00aa 0x27fc12a8bb280af 0x12141a5886f0dca 0x48c43686470ca2))) (q (q (w 0x1b3c34d80bc80b7 0x106419e843d13ce 0x17602884330706 0x1db2032c355016d) (w 0x2fd40e6806512e2 0x199c19583310322 0x290402e808880cb 0x14403284330842)) (q (w 0xd442487f900b6 0x210c02a80570932 0x215c24b881f006e 0x114202ec0090ece) (w 0x13441fe83250506 0x226c43588b509aa 0x39434886930d32 0x2f2c35180f909ce)))) (q (q (q (w 0x94c28c406581da 0x185c032830b0872 0x21243fc805d01f2 0x394076803506de) (w 0x199c00480051072 0x207c01b884300aa 0x1d9c02b8857092e 0x2ec4523809080bb)) (q (w 0x1b3c37286f1089e 0x19607281a107ba 0x1fe401b884300ba 0x20e401a836f1092) (w 0x215c0048057000a 0xde3b38497103e 0x13bc30b86910871 0x210c0a281cf1822))) (q (q (w 0x4ca02ec8490ff2 0x30ec02d89e707d6 0x3b442487f900ba 0x169c43d81a901ca) (w 0xd424b881f10ae 0x1d9c02b80051072 0x16e004803710aa 0x185c1c7889b0871)) (q (w 0x1d1402d80f91796 0x3b442487f90126 0x169c43d81a901ca 0x240028839006a) (w 0xdc42a80550cce 0x15c24b881f10ae 0x1214550405b8ece 0x1c3c5ea86450c2e)))))) (q (q (q (q (q (w 0x21ec17982f100b6 0x21542d389430352 0xd442487f9006e 0x1441c80e501da) (w 0x215c004876700ae 0x2f3a01bc497103e 0x103c3e98177184a 0x1540048037105a)) (q (w 0x15424c81ec806f 0x2b54421405b806e 0xcac19e8347175e 0xf0c1f5876d13ce) (w 0x210c0e78a8080bb 0x48c436810d067a 0x2b9c236805d0266 0x39407688490ff2))) (q (q (w 0x207c01a81a90bba 0x21540028839092e 0x14e4004808900b6 0x15401b876700ae) (w 0x73c00d87fa80bb 0x21ea00dc1d1009a 0x15741c789d50b4a 0x1fe45d3876d0786)) (q (w 0x71c36d404d9092 0xe3c61d83eb09aa 0x6c421804d0742 0x2f2c30786670cb6) (w 0x22402e80f501f2 0x39407688490ff2 0x125c40f80350352 0x215400480051072)))) (q (q (q (w 0x1d9c02b853900b6 0xb2200dc03700aa 0x99413582a31892 0x29040ba866713ea) (w 0x6e401b80550a72 0x6c0d0815b08da 0xd400480051072 0x22c201ac05b10aa)) (q (w 0x3243f580f504e2 0x68401a874504ba 0x1441c801b0372 0x6e3b380370012) (w 0x20b43e98c2d00bd 0x2402a80370036 0x24ac1ef80468013 0x170c1d384708037))) (q (q (w 0xd638d867f0db6 0x19ea01bc073024d 0x118c0fa4047894a 0x13615881cf054a) (w 0x1d140bc8085024d 0x262c02ac6db15ae 0x15e4078857094a 0x15408282b115ed)) (q (w 0x134421805705de 0x203c42b84a5020a 0x241588497103e 0x5cc3338036809b) (w 0x2b7a01bc2b1020a 0x1faa02ac06707e6 0x232430c819f1532 0x7142c4841d01f6))))) (q (q (q (q (w 0x21bc0f4837f10b6 0x1294004811b1092 0x203c026804705e2 0x15e42b8497103e) (w 0x30144b3851d071d 0x16e34886db07f6 0x17656b88b70c21 0xd0c14380e701f5)) (q (w 0x23944ac843d0b06 0x1c0c3498869082e 0x147433a864101d2 0x12946028a5512ce) (w 0x17e02d888f10de 0x20e2039ca2b0e31 0x10ec4ec84191642 0x1cc1a180590072))) (q (q (w 0x189c33680190f46 0x2e2450d886f0612 0x94c082830705de 0x17c372869b0616) (w 0x212408d805b00ae 0x1743a281790ff2 0x2154004880f009a 0x207c42b84a51282)) (q (w 0x75c5f74039892e 0x230c165883880e7 0x4bc09e81c10042 0x9fc07084330552) (w 0x1cc0c980d70846 0x21545c48a1b0072 0x19b436e88431282 0x6c185825305e2)))) (q (q (q (w 0x1b9434d830705de 0x46c02d805700be 0x5e408287f91092 0x203c026805d0e8a) (w 0x2442b881f094a 0x64a010c4970996 0x13a417d88c30436 0x1e4036853b15e6)) (q (w 0xbbc00d8021002e 0x17c372869b060e 0x210c02e874502f2 0x2154082805b00ae) (w 0x46c42487f91282 0x203c42b84a50012 0x1342658497103e 0x6e03c89b6802f))) (q (q (w 0x1222010ca4d0905 0x27f4164826b16ba 0x15e17e89288073 0xe202fc49909ed) (w 0x232a010c4cb0042 0x131410680ad026e 0x8404c809f0ff6 0x199c00d805700be)) (q (w 0x1743a28735020a 0x203c42b84a50012 0x1342658497103e 0x4b200bc0170f02) (w 0x41400b808b0562 0x11b460f40398012 0x97430885290d26 0x245c3a2404d894a))))))) (q (q (q (q (q (q (w 0x215c0028839009a 0xe400b8497103e 0x4a200bc009020a 0x5cc082866700ea) (w 0x2c941e286e48073 0x126c2368a1b173e 0x9c502404d8bee 0x2c409f820c80bf)) (q (w 0xfc40b7816b0eda 0x22640a4406d82f2 0x25ac1778b2480e7 0x2e9c24d846d1436) (w 0x17a03ac5f70892 0x141420180b304d6 0x126c3a28a1b02f2 0x1362fb8449009a))) (q (q (w 0x41415881f9087d 0x9dc21f807f035a 0x275202fc1050562 0x12b404e840d066e) (w 0x5bc05884fb00da 0x1e4180810502f2 0xac2b689be80db 0x26c0a080d500ff)) (q (w 0x1e4036820304d6 0x4140bc816b000e 0x6fc11740078602 0x54051854513da) (w 0x2b8410680d10eda 0x9fc09d813d1162 0x2c405680070326 0x5e425e816f02d6)))) (q (q (q (w 0x72423c829b0e8a 0xc040a1804d10aa 0x2400b805f020a 0x7fa003c497101e) (w 0x14a42d5823504b2 0x215423c8a9512d6 0x17c003849d00ea 0x5c2ee80091092)) (q (w 0x11e41ca88b2800f 0x13624c82f6802b 0x2400380370f01 0x18d405480c2806f) (w 0x184424e869702de 0x19c1f9825d00ba 0x6c050802080bb 0x199c02e87450026))) (q (q (w 0x240b98301020a 0x1c3c0804d101e 0x9da003c037002e 0x5c08282b10316) (w 0x1852009c0070012 0x18443a28087020a 0x1e0423c87ef0d26 0x20e400981a10012)) (q (w 0xefc42a8007000a 0x1c0048039002e 0x243426e8c32800f 0x4e0bd85ff11f2) (w 0x2dd200bc1390985 0x24003882d0562 0x20b40bd80088043 0x5c3b64037800e))))) (q (q (q (q (w 0x11ec1b64017984a 0xd8c4b4842708e6 0x223c43a83611292 0x25dc34886930d2a) (w 0x21542d3825d0c22 0x20b442487f904c2 0x215c4218037000e 0x203c01080670f02)) (q (w 0x4ec06840398e8a 0x2b141d9842301c2 0x4a411e83bb0036 0xe420a84bf086a) (w 0x24003882d006e 0xf942a68a0c80bb 0x1c6c1b582ef111e 0x40c25c83b10166))) (q (q (w 0x174236848112d2 0x125c1308855020a 0xe420a8857006e 0xde0048007105a) (w 0x83c1be82f303b5 0x2bc40cb81bb0fea 0x11b4239847b13d6 0x21d41b089691072)) (q (w 0x1a4c297888f11ca 0x97430889770d22 0x169c01087f90e8a 0x207c00382ed10aa) (w 0x289201cc857092e 0xbbc094823d00a2 0xd84332872b0bc6 0x7c424e88390342)))) (q (q (q (w 0x4142d384bf09b6 0x215442b8415096a 0x125c40f802105da 0x1e0401b80390306) (w 0x1760048007105a 0x4bc18282c3140d 0x1a6c4478a0d041e 0x1c6c17784c502d2)) (q (w 0x12e41d880b30e4a 0x11b424089690786 0xe40c1810500ba 0x140c17688550b4e) (w 0x125c40f8857006e 0x1e04003882d0012 0xe62168bc8806f 0x20b401b80130011))) (q (q (w 0xffc26d4013800e 0x41419a8c25002e 0x123c28580391072 0x974407806702fe) (w 0x1c41680130042 0x6c47640178012 0x2400981050cce 0x5c3a28007105a)) (q (w 0x11b449886108027 0x309200bc40f09b6 0x21542d380170fa6 0x4c010817b04c2) (w 0x215c003882d0012 0xb3424040178e8a 0x5c0098087020a 0x6e0048007105a)))))) (q (q (q (q (q (w 0x104400d8915097d 0x20b400b8013010e 0x4c51c8009000e 0x1e003882d0012) (w 0x1ba004c19f07ad 0x4e4b5852901f2 0x208200bc0c70eb5 0x21bc12a401b9276)) (q (w 0xde47a84d08043 0xe604180770325 0x24f202ec1130325 0x85202fc47507da) (w 0x79434a406790ea 0x912036c25d0c22 0xc7c0034075894e 0x1e659b881480ef))) (q (q (w 0x205c0ea80051009 0xf440c881b0fca 0x125c003801b00ee 0x201403484308107) (w 0x2160d0881b0fca 0x5d4517824701a5 0x1cf41298413061a 0xd8434986110616)) (q (w 0x1d3c3bc8667010a 0xf440c80830342 0x125c003801b00ee 0xc0401783b68037) (w 0xd32041c5fb0056 0x1e424b80070036 0x167200dc497000e 0xdc400e40798566)))) (q (q (q (w 0x20740fe401d8682 0x258434d872f0616 0x30ec4f384410d9e 0x169c28980ed01ca) (w 0xbc431084750352 0x2034042c4a51286 0x640c940878fc2 0x117c4c9800a8113)) (q (w 0x88a045c90d09ba 0x20f2048c00b1186 0x6ba049c813000a 0x274c3e586470042) (w 0x865398c4f0772 0x26e075821f08c9 0x158418b80af0325 0x238c09c800b07aa))) (q (q (w 0x99405884e302ce 0x6840f1874302ea 0x112c26286671066 0x138407a8201040e) (w 0x16fc30084990042 0x129426585dd092e 0x1fc441f809b0efe 0x1c01e801b00ee)) (q (w 0x185c44d8b7c8043 0x2f2c07b809d871e 0x11d423780090a22 0x29cc01088450916) (w 0x1fc42ee8077094a 0x6c003803d107e 0x2860bb808a8043 0x1c01e8021095d))))) (q (q (q (q (w 0x185c01981928043 0x199c2368bd5161e 0x56c4ca870f0efe 0x12943a782890012) (w 0x181c0d085a7104e 0x24ec2cd8833108a 0x20fc010880b000a 0x1c03b803d0fe2)) (q (w 0xb8c22540218036 0x1c30084990fce 0x70457f40a38a76 0x161c2c482a912b2) (w 0x26c16d40a984e2 0x22344388c788137 0x22e452d40af861e 0x26a05bc5210a46))) (q (q (w 0x129405780b7003a 0x2df41d186a6803b 0x193c357869918f2 0x1a44d681230c9a) (w 0x26e25584a90682 0x14ac004806f0fed 0x1a037c06901d6 0x103400540af9276)) (q (w 0x22e0458824817b 0xe2c03780670d25 0x26c0a580f701f2 0x19e00e84a90956) (w 0x21b40ab80f700dd 0xd04034806714e6 0xbc41be4067803a 0xeac1828867084e)))) (q (q (q (w 0x19b443a872f0b86 0x1b3c36389610d36 0x169c1a088730882 0x2bc0338a0e80df) (w 0x1dc010801d000e 0x2d1c00340678036 0x26c22e80668137 0x6c0038077003a)) (q (w 0x2ae40c9401d8042 0x4a033c4130702 0x313c1cf821f0012 0x153c3ab4013894a) (w 0x19dc61d838f0332 0xbc423a8bcb0c2e 0x2407b80f905e6 0x21c4a186210352))) (q (q (w 0x272043c4a51022 0x3dc07c84751796 0x21431081a90012 0x1e545224085894a) (w 0x19c26a8bb1067a 0x1d1c36786e5090e 0x19414488f107ba 0x1441d86670342)) (q (w 0x21405780870f06 0x7401080770026 0x1fb2009c01b094a 0x223400286c71662) (w 0x21d451840658fc2 0x4c52d893b0e56 0x6c03b84a500ca 0x61a009c007003a)))))))) (q (q (q (q (q (q (q (w 0x47c23d80f713c2 0x2032caa101d6 0xc24185838b04b2 0x854392869b0c4e) (w 0x2a84174838f00ca 0x2425484ab0296 0x1459b88068003 0x19459b882480cb)) (q (w 0x1b3c640861680cb 0xa244ca83dd17aa 0x6c2d380090002 0x139c03b81a50342) (w 0x169c010801d00ca 0x1c00980af141e 0x283c0328b470076 0x1dc00e8013015e))) (q (q (w 0x106c5ec4001800e 0xddc34f86a30ce2 0xfa443786af14ee 0x77c323864d07da) (w 0x3ac6238009024a 0x2eba009c34100d2 0x2114127877f0906 0x2c04888c30892)) (q (w 0x1fc4180802f0056 0x20cc00088470bf6 0x1dc0348007007a 0x19941a48a98803b) (w 0x2a84432830b0c2e 0x21141198009075a 0x277c144877f009a 0x20fc423801d0342)))) (q (q (q (w 0x6c003803d0fe2 0x7603b80690002 0x86034833b10d9 0x845e5805f071d) (w 0x28c42c83710012 0x20f40cd80130f0a 0x1dc034800110a2 0xee00d801d0682)) (q (w 0xf3c5b6855f0cc1 0x4c4268197106a 0x74034824f1652 0xec003801b00ee) (w 0x2db42af818c8027 0x120c04140658f06 0x1c0328301005e 0x20ec026877c80cb))) (q (q (w 0x28c41c7404d80ca 0xddc355805f10ea 0x240cd8bcb0d46 0x1a42df83710042) (w 0x84009804c8043 0x6c03b801d0682 0x2f4429640138076 0x863368627109e)) (q (w 0x1acc37d8a4f1599 0x3b430d870b0042 0x311c14481c3038a 0x684273850f0736) (w 0x1dc03480010026 0x4e00d801d0682 0x143407a849d0635 0x23bc4e98a270a12))))) (q (q (q (q (w 0x1acc354865110de 0xc544008c790602 0x741a08013061e 0x4e00080770036) (w 0xf442385fd104d 0x760098001000e 0x142407a8a890df5 0x65c24e854d15fa)) (q (w 0x139400885ef0bda 0x244005858d0b2a 0x17ec180802b005e 0x1df41f187408023) (w 0x209404580bf02fa 0x222c2fd8011106a 0x1a400e83410002 0x1c009801b00ee))) (q (q (w 0x1e1430380a08023 0x2ccc2f6403b9062 0x3d40108c6d0df6 0xe6c27384550012) (w 0x1a428781c10682 0xbc0058449141e 0xec2fd83010056 0x4c00e801113be)) (q (w 0x6c03b800100d2 0x26009809b000e 0x4601e891d108d 0x225c009c33d00cd) (w 0x1d2438585550cce 0x8dc30882e90796 0x1a4c32486dd0dea 0x216410c83610f0a)))) (q (q (q (w 0x204c049893b09ce 0x2400880771002 0x247400d80070002 0x24740034009800e) (w 0x2400380011116 0xf422b87608003 0x1a004c0070002 0x40c7401180f2)) (q (w 0x22200dc0070c02 0xa2c13a80f10226 0x85c204863b03f6 0x4d4322868b0d4e) (w 0x2074182886708de 0x1cbc4b485c3074e 0x1a6c31388750db6 0x1b3c363886f12c2))) (q (q (w 0x129400382b30eaa 0x169c24b8001002e 0x1d419381fa803b 0x110407a867b0c42) (w 0x169c2528341106e 0xe9c23783bc8043 0x1be436d872f12d2 0x21bc4b0801d10ea)) (q (w 0x199c01086c70d96 0x12942d380150e96 0x115c15987630ed6 0x1c3aa80110036) (w 0x400b80090682 0x9f40684009892e 0x3d42a682a90aea 0x7a422084d30382)))))) (q (q (q (q (q (w 0x16c177886f11de 0x28c29d874b008e 0x1ccc1a087630eaa 0xf43b084a500aa) (w 0x18040008497002e 0x3bc0d34011800e 0x29842c4841d1192 0x21bc47789590882)) (q (w 0x1d8c252875500b6 0x139c24b80170682 0x4003803d0ec2 0x2bf40e08ba88037) (w 0x7627383411716 0x143c2b081c11339 0x238c02881390016 0x3d4271805702ce))) (q (q (w 0xbf413280b1003a 0x12640ba84e10402 0x443af801b0e96 0x15439984cb0c02) (w 0x1294003803d0ec2 0x460008497002e 0x19fc237888f1441 0xd5c29689090a62)) (q (w 0x400b84a50eaa 0x6e0d085a7092e 0x256449687e30d8d 0x69400d858904e6) (w 0x400b875509ce 0x153c2a885a7092e 0xd406d8be88037 0x266409a83970c26)))) (q (q (q (w 0x17142e183a708de 0x21bc31388750db6 0x16403086cf0d8e 0x12943aa806f0882) (w 0x6c2a785510b4e 0x400b83410a4e 0x133c484401d892e 0x232407d819f0c7e)) (q (w 0xe9c09a40218eaa 0x7a438d86db006a 0x256420e8021038a 0x169c2528755106e) (w 0x149c00d854f0aa2 0x125c00080170682 0xbc44334021803a 0x21bc4b080350e5e))) (q (q (w 0x15442d384a50042 0x125c00080170a4e 0x256417786cc8043 0x3d401085890152) (w 0xd040088769003a 0x1c01e87610ec6 0x400b84a50012 0x18042cf4011892e)) (q (w 0xd60038011005f 0x21144a0812b0efd 0x5c252803d006a 0x1c00884970002) (w 0x1d1c0bc8a0a806b 0x154003859f0c02 0x125c0008017094a 0x3cc23786428077))))) (q (q (q (q (w 0x1be436d8969074e 0x1b1c365886f10ea 0x162413a854f12b2 0x7401085270b0e) (w 0xd0405b803b0b4e 0x12940048755006a 0x4424b8001002e 0x2600080070242)) (q (w 0x22008c2390325 0x1d7a004c007123a 0xd7200ec759000a 0x1c22b80070002) (w 0x1ccc009801a8043 0x1cac3338611157e 0x2a541b0874b0d26 0x1dac00e84a50b4e))) (q (q (w 0xf43b087630eb2 0x1c0008497002e 0x24003802108ae 0x26003891d00ee) (w 0x1c0008b370439 0x72c15040018012 0x261678ab4800f 0xa02009c49504f5)) (q (w 0x296200bcb190ac6 0x14e4005401b898a 0x11d42eb401d802e 0x11645cb81308043) (w 0x21bc24f841b0b52 0x22240f5829e806b 0x5dc24787d307f2 0x13607b86128077)))) (q (q (q (w 0x15e56d8be70e29 0x1bac26284690419 0x2a02cc0b30806 0x64a02dc65706be) (w 0x27c04c84c50782 0x196333813913fa 0x230c2718baf09fd 0x19624180650992)) (q (w 0x6cc15b82af167d 0x42c0b640678002 0x1f34370804280df 0xd6c00981010002) (w 0x415d841f11ae 0xab45e280128087 0x1d62fb872716da 0x1de0008213164d))) (q (q (w 0x403b821306e5 0xae440740798206 0x14420040838002 0x5e40f481270cc6) (w 0x11c17782a70382 0x1d1417080ff0356 0x129406f884300aa 0x20c01780478002)) (q (w 0x215a033c0670102 0x4033802f00ea 0x1e427e402f818e 0x2b6c38a888913d6) (w 0xbc223848d00ae 0xbe00082bb0086 0x37c1a9815307c1 0xb62021c001022e))))))) (q (q (q (q (q (q (w 0x47202bc00102a2 0x410988df0b2e 0x1d6000828c80cf 0x90450f80cf0309) (w 0x64c04681d9056a 0x11ac022804b0ee6 0x107c19c849313ba 0x6c400d84c5022e)) (q (w 0x222403b40798002 0x341ce40778932 0xc7c0d880dd0856 0x20b2040c00110aa) (w 0x10403c40838f26 0x1d4265802f0f52 0x6c402b80050102 0x99406740858002))) (q (q (w 0x1dcc04681d9030a 0x2ad408a846b008a 0x12540098a29014e 0x1e400d84c50866) (w 0x47411581b71476 0x1402b841f005e 0x6c404080750996 0x3a2022c001010a)) (q (w 0x1b942438967180a 0x21632786510d32 0x90400985cf0011 0xab403c801b0866) (w 0x1d40d8822b008a 0x20420f802f0a76 0x400284cb00ae 0x20449d80810106)))) (q (q (q (w 0x19cc5ea85ae8013 0x19445e083091392 0xe7c52a86e50d36 0x21242528a730312) (w 0x1e0428f80458ff2 0x14407853b00ee 0x2440f802f0ece 0x1f02004c05710aa)) (q (w 0x10cc46183ff0ac2 0x309c189858f0b66 0x24416848d0c0a 0x41b3800110aa) (w 0x24644a584608013 0x1be000806e805f 0xd6c08881190325 0x74c63e402f805e))) (q (q (w 0x13a03ac0010362 0x2d41b2805b011e 0x4dc106819d03a6 0x44c0bb848f02aa) (w 0x14023880e809f 0x207c42b81ab05b2 0x11e00082e700de 0x6ac0238b750439)) (q (w 0xa6a023c0010ece 0x10c03c87450c52 0x107c02b811b101e 0xbc4168005008e) (w 0x40d8804101be 0xf4c2b4405b8f02 0x6c29f826b05ba 0x40d880df03b2))))) (q (q (q (q (w 0x6c124857a8103 0xf9c040820104ca 0x3d40198345127a 0x274c3a280e301fa) (w 0x21414d812511b2 0x1774304805b08f2 0x6c43fc88490b7e 0x210c407805700d2)) (q (w 0x14023841f01be 0x2440f802f105a 0xfcc49e401b8002 0x1e43a2833d0c52) (w 0x10408b804303e6 0x15c034811b0362 0x11c20f80df101e 0x4017882d000a))) (q (q (w 0x80403c8a628067 0x12c1b481d90732 0x45c180878f03e6 0x37c00280090b7e) (w 0xbc023811b0362 0x6c42b80330002 0x9a200dc81f00ae 0x194262805904ca)) (q (w 0x3d40ba80410d06 0x21b4212854d0f02 0x17742528527008a 0x2426584370362) (w 0x6c06f88430682 0x14407805700d2 0x1fea017c001008e 0x1db403a83030726)))) (q (q (q (w 0xcb44b8866704f2 0x418081b10082 0x21d41cb85ca8067 0x11e416886490582) (w 0xbc42b80330f02 0xdc41c7899909da 0x21243fc834100be 0x37c42180090336)) (q (w 0x6c023805700d2 0xbe0008005101e 0x6c402784670ff5 0x40bb8667091e) (w 0x11140f58b208067 0x27140bb848f0172 0x191c20c89268087 0x2fd409183390866))) (q (q (w 0xcc147804301ea 0x123c4e284c5184a 0x37c42181b10082 0x203c02b80690236) (w 0x11c002801b086e 0xce000802f105a 0x5ac1d8813f0ed9 0x212a020cc2502fa)) (q (w 0x12a41fb887508f6 0x21b44d686490956 0x10410640438246 0x2c840464041898a) (w 0x2cc06a848103d6 0x4740138229015a 0x29a402081b504d6 0x46c0d88005138a)))))) (q (q (q (q (q (w 0x40be8415008e 0x1b43a2804301ea 0x2427680330f02 0x15c03487f91092) (w 0x203c00d8341008e 0x20b406f8843000a 0x114a002c001005e 0x9bc1808a11066a)) (q (w 0x17fc27d81b50a7e 0x20b400288570976 0xdd2002c001005e 0x198c03081e1004a) (w 0xd9c00240098d52 0x5d408440058002 0x1f40c9401b8002 0x406c402580e2))) (q (q (w 0xbe0008290804f 0x51a019c0010239 0x40d840418002 0x11600082848087) (w 0xa4a023c001051d 0x414b404b8002 0x15e00082aa809f 0x16e202cc0010559)) (q (w 0x4001405b8002 0x17e00083da8007 0x122030c001057d 0x41a740498002) (w 0x1b600082de80cb 0xc4a038c00104f1 0x419940758002 0x1f600084f880f3)))) (q (q (q (w 0xd9a040c0010411 0x41c340838002 0x21e00081aa810b 0xaf2044c00101b9) (w 0x40a6408b8002 0x23e0008150811b 0x10ba048c0010195 0x412140938002)) (q (w 0x26e000842a8133 0x119a035c00100d5 0x283c42a40018002 0x33c20180bc813b) (w 0xc0403f8a40813f 0x2864fb81d880ff 0x9a045c4030115 0x28ec02240a3811a))) (q (q (w 0x1d9c02f808f0146 0x1be002804300de 0xa9c0e58059005d 0x23c0218099098a) (w 0x20b4037881e8133 0x30402980aa80df 0x2340204053818a 0x6f203cc0790326)) (q (w 0x1bbc417408d8062 0xc7c03740a789e2 0x3404d839c8153 0x1bc05480430112) (w 0x31c02f875a801b 0x1400688150152 0x1be1aa8192801b 0x26e04781cb171d))))) (q (q (q (q (w 0x2a604781cd17f5 0xe60fb8b4f0071 0x10c0518bf50131 0x2ae42a808f0133) (w 0x98c0e5808f0071 0x1734172403988da 0x11b401c84351596 0x28c03082630c42)) (q (w 0x140478043001a 0x169c3048a950f02 0x12942ee80ab0b7e 0x23201cc31f001a) (w 0x1dc03384350a86 0x2b92033c0050932 0x62c587841901ea 0x92c43040779122))) (q (q (w 0x21c0218aeb013e 0x22c009408d84ca 0x20e402a8745011a 0x14407809300b2) (w 0x4c4dd88428027 0xc4016802900ee 0x2040278059037a 0x1d9c02180870126)) (q (w 0x3401c84a5010a 0x24444cc4013800a 0x14a2014cbb1006e 0xc62528259043e) (w 0xde17982f10ce5 0x270445a88030051 0x1a5434c889b111e 0x16bc33983090d22)))) (q (q (q (w 0xdc01884a5073e 0x1fe425281890062 0x19c3c040299092 0x4c00688550052) (w 0x1f43b340138072 0x134401a86da8053 0xc6252897d125a 0x2a844f380190099)) (q (w 0x12141e683c90326 0xc442189851626 0x1c3c43d87f91732 0x129441c8a950086) (w 0x210a018c0050b4e 0x317c3a2819309be 0x185c01083eb0032 0x2a845cb84d109aa))) (q (q (w 0x194436486f7116a 0xc4398872d0e5e 0x19cc33c86530cce 0x65417782f117aa) (w 0x1e0438788490ff2 0x169c2528839152a 0x1cec11f4019800a 0x203c03483588043)) (q (w 0x20e438780210032 0x169c25287f91092 0xe40148005001a 0x13c0de400d8026) (w 0x36041800c8027 0x3600680831059 0x140068b371071 0x199c02e809a8033))))))))) (q (q (q (q (q (q (w 0x8602180a300c2 0x1b2018cb370019 0x1c7400640358c0a 0xdc018881e806f) (w 0x132c04c809c8063 0xbac0324037801a 0x28c03c8193009e 0xe402b80a88073)) (q (w 0x10c051802117ea 0x8604780370b7e 0x6f201bc08716e9 0x5640008033044a) (w 0xdc0064001800a 0x4c01340338ece 0xf440614013800a 0xe3c5d685df0792))) (q (q (w 0x18d42e2847308f6 0x1a4c34b888f10ea 0x18c12e86110d22 0x12fa013c6790b4e) (w 0x1a6c3d040378fa6 0x2cc1d8872517ea 0xdc236848112d2 0xbc4013874502fa)) (q (w 0x2662013c2ef05e6 0x14c434a898f05ae 0x248c18384ab0952 0x169c018899512ea) (w 0x1c3c01380378032 0x3c3c088550b4e 0xc400c840f0076 0xcc3fc88490042)))) (q (q (q (w 0x2a3c4d7400f801a 0x9e17e8043078e 0x5f4132878b14d1 0x23c201cc035082a) (w 0x2f54309895b0346 0x2f0201dc2f10ce6 0xea026c84f124a 0x64018839f14e6)) (q (w 0xde431b80528077 0x2eb41f78321012a 0x2f54319803b0956 0x97401382f1009a) (w 0x8c43c080390e8a 0x18142468075006a 0x343fc88490062 0x3c40780690032))) (q (q (w 0xa013c0210066 0x270453e8b451542 0x184426086951292 0x10540a7403584ba) (w 0x11c17e80350e8a 0x1e040bb848f0002 0x2f72000c0430ff2 0xc8c435860d181a)) (q (w 0x184c324864d0346 0x1a41cf8a731222 0x3dc48840358cba 0xc844cb86490246) (w 0x19cc01a8bad0a62 0x401b82f305e2 0x9c42a85a70e1e 0x64007880f00d2))))) (q (q (q (q (w 0x1fe442480210062 0x3459b800d0066 0xa84050802e8003 0x224021803d0092) (w 0x128c1a38014801b 0x172c1d186b8801f 0x192a00cc53110ee 0x1a010c19300b6)) (q (w 0x1e047804305fe 0xbe404881ef0081 0x73415282a1007e 0x10c05180610042) (w 0x13ac42b8007011e 0x1e00280010a06 0x215c42181cf16dd 0x40038043011e))) (q (q (w 0x9400d4007863e 0x20c014401b8826 0x404188568043 0xcac20380a4804f) (w 0x5c00e80710906 0x5e1808043186a 0x7648e83bf10a9 0x210c0ee84e7134d)) (q (w 0x5c0d180230382 0x1e6c07a800315c2 0x20e40218aa11302 0x1d1403181430ff2) (w 0x1c48e86670036 0x1d1412e84b7000a 0x8402f86670036 0x140038027123a)))) (q (q (q (w 0x7c17a85288007 0x266200bc00704ba 0xc6423c800f0032 0xe0c19e8014801f) (w 0x2c1d0832b05ea 0x562ab8311137e 0xfd404b812f00e5 0x2c01283a100ca)) (q (w 0x155c1888015137e 0x5c3a2800f1086 0x2f2c48886c30c5e 0x1fe442480f501ee) (w 0x17c41c84791336 0x1400388d9123a 0x5400788428017 0x1d1407180511222))) (q (q (w 0x2c064811f0246 0x17c41c87f91092 0x2e0028007123a 0x28dc185824d060d) (w 0x192432788750d32 0x266c180807f0016 0x20e4001878108f2 0x74010891d1092)) (q (w 0x140008007004e 0x2e180800c8007 0xe01380030639 0xbfc585802d02c9) (w 0x12c0308013008a 0x1c04480430bf6 0x203c453800b001f 0xe00380270006)))))) (q (q (q (q (w 0x1cdc032889100dd 0x57c0b1815d1102 0x290c24083510aba 0x17fc202891d0976) (w 0x203a005c003004e 0x2c00180270bfa 0x2e45383be8007 0x23bc30981c10011)) (q (w 0x3e411d899915c2 0x29c1b880f501ee 0x210c273834108aa 0x66c3fc88490086) (w 0x400380691072 0x2a6c2564009800a 0x131c4ea890500d6 0x155c29c80110532))) (q (q (w 0x1418080431626 0x256c2d58a988023 0x29cc54a88630a52 0x11e42c78a7b093a) (w 0x444df8781150a 0x1fe442a80090aae 0xc04005836f1092 0x26002800700be)) (q (w 0x24006c00f0019 0x2600383010016 0xc04004800d1059 0x9c00180210016) (w 0x1ec0ec4009800e 0xc040158ae10176 0x29741008203017e 0x12ec07a848109f6)))) (q (w 0x1a442184550442 0x17e404e80430bfe 0x17f441c87f90996 0x2f6c0008005000e) (w 0x842fe871d103e 0x480270006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  intro h16 h28 h30 h32 h44 h52 h58 h59 h64 h74 h79 h91 h96 h106 h108 h116 h120 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733141 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4101,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1060 85),Z2046,(R u120 Z3301 120)⟩,⟨Z182,Z1288,(R u106 Z2356 106),Z3564⟩,⟨Z542,(R u91 (R u79 Z1598 79) 91),(R (R Z2593 u116 116) u122 122),Z3817⟩,⟨Z818,(R Z1866 u108 108),(R u57 Z2924 57),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4131,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1106 85),(R u121 (R u106 Z2096 106) 121),Z3333⟩,⟨Z288,(R (R u91 Z1389 91) u123 123),Z2385,Z3639⟩,⟨(R (R Z589 u28 28) u44 44),Z1724,(R u37 (R u21 Z2716 21) 37),Z3876⟩,⟨Z898,Z1905,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z4007⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4149,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),(R (R Z2195 u44 44) u59 59),Z3425⟩,⟨(R Z377 u16 16),(R u21 Z1461 21),(R u79 Z2424 79),Z3689⟩,⟨(R Z669 u69 69),Z1773,(R u120 Z2793 120),Z3910⟩,⟨Z936,Z1957,(R (R Z3179 u58 58) u64 64),Z4029⟩⟩,⟨⟨Z157,Z1214,(R u101 Z2311 101),Z3506⟩,⟨(R Z455 u74 74),Z1545,(R Z2486 u108 108),Z3762⟩,⟨(R u79 Z757 79),Z1810,(R u120 Z2842 120),Z3933⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1998 101),(R (R Z3233 u59 59) u64 64),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4106,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1068 85),Z2050,(R Z3313 u96 96)⟩,⟨Z186,(R (R Z1312 u28 28) u58 58),(R u106 Z2362 106),Z3570⟩,⟨Z547,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2615 u52 52) u59 59),Z3824⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1870 u108 108) u116 116),(R u57 Z2928 57),Z3982⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4135,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1110 85),(R u121 Z2109 121),Z3341⟩,⟨Z300,(R (R u91 Z1393 91) u123 123),Z2394,Z3652⟩,⟨(R (R Z613 u74 74) u108 108),(R Z1737 u42 42),(R u101 (R u85 Z2742 85) 101),Z3881⟩,⟨Z906,(R u37 Z1909 37),(R u57 Z3111 57),Z4014⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4156 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),(R (R Z2221 u108 108) u123 123),Z3433⟩,⟨Z393,(R u85 Z1481 85),Z2429,Z3719⟩,⟨(R (R Z695 u16 16) u30 30),Z1783,Z2797,Z3917⟩,⟨(R Z962 u27 27),(R u37 Z1961 37),(R (R Z3183 u30 30) u58 58),Z4036⟩⟩,⟨⟨Z161,(R u120 Z1221 120),(R u101 Z2320 101),Z3512⟩,⟨Z470,(R Z1549 u96 96),(R u121 Z2516 121),Z3776⟩,⟨(R u79 Z772 79),Z1814,Z2858,Z3938⟩,⟨Z1020,Z2016,Z3241,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4112,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1077 21),Z2055,Z3321⟩,⟨Z193,(R (R Z1337 u74 74) u122 122),Z2369,Z3614⟩,⟨(R u91 Z554 91),(R u37 (R u1 Z1672 1) 37),Z2639,Z3835⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),(R u121 Z2941 121),Z3992⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4140,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3384⟩,⟨(R u79 Z334 79),(R u91 Z1428 91),(R u79 Z2412 79),Z3658⟩,⟨(R (R Z639 u5 5) u15 15),(R u106 Z1753 106),Z2770,Z3886⟩,⟨Z923,(R u37 Z1915 37),(R u121 Z3132 121),Z4020⟩⟩,⟨⟨⟨Z141,Z4160,Z141,Z141⟩,Z1180,(R u37 Z2281 37),Z3439⟩,⟨Z403,(R u85 Z1490 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3733⟩,⟨Z706,Z1796,Z2824,Z3922⟩,⟨Z972,(R u37 Z1974 37),Z3204,Z4041⟩⟩,⟨⟨Z174,Z1235,Z2333,Z3519⟩,⟨(R Z481 u42 42),(R u32 Z1557 32),(R (R Z2562 u52 52) u58 58),Z3783⟩,⟨(R u79 Z776 79),Z1819,(R u120 Z2900 120),Z3944⟩,⟨(R Z1037 u116 116),Z2026,(R Z3262 u123 123),Z4089⟩⟩⟩,⟨⟨⟨⟨Z35,Z4126,Z35,Z35⟩,(R u21 Z1086 21),Z2064,Z3326⟩,⟨Z284,(R u91 Z1369 91),(R u106 Z2374 106),Z3618⟩,⟨(R u91 Z558 91),(R u101 (R u65 Z1698 65) 101),(R (R Z2645 u116 116) u123 123),Z3868⟩,⟨Z894,(R u101 Z1895 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4000⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4145 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1140 21),Z2183,Z3412⟩,⟨(R u79 Z346 79),Z1435,(R u79 Z2417 79),Z3665⟩,⟨(R u79 Z648 79),(R u106 Z1758 106),(R Z2777 u56 56),Z3900⟩,⟨Z929,(R u101 Z1937 101),(R u121 Z3144 121),Z4025⟩⟩,⟨⟨⟨Z151,Z4167,Z151,Z151⟩,(R u32 Z1193 32),Z2299,Z3496⟩,⟨(R u1 Z408 1),Z1533,(R Z2482 u108 108),Z3756⟩,⟨(R Z723 u74 74),Z1800,(R u120 Z2838 120),Z3928⟩,⟨Z985,(R u101 Z1988 101),(R Z3209 u122 122),Z4045⟩⟩,⟨⟨Z178,(R u121 Z1268 121),Z2345,Z3525⟩,⟨Z521,(R u91 Z1592 91),(R (R Z2588 u116 116) u122 122),Z3789⟩,⟨(R u79 Z808 79),(R (R Z1844 u44 44) u52 52),(R u120 Z2909 120),Z3951⟩,⟨(R Z1041 u116 116),Z2042,Z3293,(R Z4097 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4102,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1062 85),(R u120 Z2047 120),Z3302⟩,⟨Z183,Z1296,Z2358,Z3566⟩,⟨(R u79 Z543 79),(R u79 Z1599 79),Z2594,Z3820⟩,⟨Z821,(R Z1867 u116 116),(R u57 Z2925 57),Z3959⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4132,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1107 85),(R u121 (R u106 Z2100 106) 121),Z3335⟩,⟨Z289,(R (R u91 Z1390 91) u123 123),Z2387,Z3641⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1728,(R u37 (R u21 Z2719 21) 37),Z3878⟩,⟨Z899,(R u37 Z1906 37),(R (R (R Z3104 u108 108) u116 116) u122 122),Z4008⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4151 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),(R (R Z2217 u108 108) u123 123),Z3427⟩,⟨(R Z378 u16 16),(R Z1470 u30 30),(R u79 Z2426 79),Z3696⟩,⟨Z671,Z1774,(R u120 Z2794 120),Z3911⟩,⟨Z943,Z1958,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4031 u60 60)⟩⟩,⟨⟨Z158,(R u120 Z1215 120),(R u101 Z2313 101),Z3508⟩,⟨Z460,Z1546,(R Z2487 u108 108),Z3763⟩,⟨(R u79 Z758 79),Z1811,Z2849,Z3934⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1999 101),(R (R Z3234 u59 59) u64 64),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4107,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1069 85),(R u120 Z2051 120),Z3317⟩,⟨Z187,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u106 Z2366 106),Z3596⟩,⟨(R u91 Z548 91),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R (R Z2616 u52 52) u59 59),Z3825⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1878 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3983⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4136,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),(R u106 Z2148 106),Z3351⟩,⟨(R (R Z326 u5 5) u15 15),(R u91 Z1422 91),Z2399,Z3653⟩,⟨(R (R Z614 u74 74) u108 108),(R u106 Z1749 106),(R u101 (R u85 Z2745 85) 101),Z3882⟩,⟨Z920,(R u37 Z1910 37),(R u57 Z3112 57),Z4015⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4157 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1169 85),(R Z2222 u123 123),Z3434⟩,⟨Z400,(R u85 Z1482 85),Z2435,Z3721⟩,⟨(R (R Z697 u16 16) u30 30),Z1785,Z2804,Z3918⟩,⟨(R u91 Z967 91),(R u37 Z1969 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4037⟩⟩,⟨⟨Z165,(R u120 Z1224 120),Z2325,Z3514⟩,⟨Z471,(R Z1550 u96 96),Z2537,Z3778⟩,⟨(R u79 Z773 79),Z1815,(R u120 Z2887 120),Z3939⟩,⟨Z1027,Z2020,(R Z3258 u123 123),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4113,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1079 21),(R u120 Z2056 120),Z3322⟩,⟨Z247,(R (R Z1338 u74 74) u122 122),Z2370,Z3615⟩,⟨(R u91 (R u79 Z555 79) 91),(R u37 (R u1 Z1677 1) 37),(R (R Z2641 u116 116) u123 123),Z3854⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1890 101),(R u121 Z2942 121),Z3993⟩⟩,⟨⟨⟨Z88,Z4141,Z88,Z88⟩,(R u21 Z1130 21),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3388⟩,⟨(R u79 Z335 79),(R u91 Z1429 91),Z2413,Z3660⟩,⟨(R (R Z644 u5 5) u15 15),Z1754,Z2771,Z3895⟩,⟨Z924,(R u101 Z1932 101),(R u121 Z3137 121),Z4021⟩⟩,⟨⟨⟨Z146,Z4161,Z146,Z146⟩,Z1182,(R u37 Z2284 37),Z3447⟩,⟨Z404,(R u85 Z1493 85),(R (R Z2459 u16 16) u64 64),Z3742⟩,⟨(R Z719 u74 74),Z1797,(R Z2829 u56 56),Z3923⟩,⟨(R u91 Z979 91),(R u101 Z1985 101),(R Z3205 u122 122),Z4042⟩⟩,⟨⟨Z175,(R u57 Z1242 57),Z2339,Z3521⟩,⟨(R Z484 u42 42),(R u32 Z1562 32),(R (R Z2563 u52 52) u58 58),Z3784⟩,⟨(R u79 Z804 79),Z1825,(R u120 (R Z2906 u116 116) 120),Z3947⟩,⟨(R Z1038 u116 116),Z2029,(R Z3263 u123 123),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4127,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1103 85),(R u57 Z2076 57),Z3327⟩,⟨Z285,(R u91 Z1372 91),Z2379,Z3619⟩,⟨Z565,(R u101 (R u65 Z1703 65) 101),(R Z2646 u123 123),Z3873⟩,⟨Z895,(R u101 Z1896 101),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4001⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4146,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),(R (R Z2191 u44 44) u59 59),Z3417⟩,⟨(R Z349 u69 69),Z1436,(R u79 Z2418 79),Z3666⟩,⟨(R u79 Z656 79),Z1761,(R u120 Z2790 120),Z3901⟩,⟨Z930,(R u101 Z1938 101),(R u121 Z3150 121),Z4026⟩⟩,⟨⟨Z152,(R u32 Z1196 32),(R u101 Z2304 101),Z3500⟩,⟨(R u1 Z414 1),Z1536,(R Z2483 u108 108),Z3758⟩,⟨(R u79 Z751 79),Z1801,(R u120 Z2839 120),Z3930⟩,⟨Z989,(R u101 Z1995 101),(R Z3210 u122 122),(R Z4047 u60 60)⟩⟩,⟨⟨Z179,(R u121 Z1271 121),Z2349,Z3545⟩,⟨(R (R Z533 u15 15) u27 27),(R u79 Z1595 79),(R (R Z2589 u116 116) u122 122),Z3792⟩,⟨(R u79 Z810 79),Z1848,(R u120 (R Z2910 u116 116) 120),Z3952⟩,⟨(R u21 Z1046 21),(R u120 Z2043 120),(R u120 Z3295 120),(R Z4098 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4104,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1064 85),Z2048,(R u120 Z3304 120)⟩,⟨Z184,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2359,Z3568⟩,⟨(R u91 (R u79 Z544 79) 91),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2607,Z3821⟩,⟨(R Z829 u96 96),(R (R Z1868 u108 108) u116 116),(R u57 Z2926 57),Z3960⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4133,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1108 85),(R u121 Z2102 121),Z3337⟩,⟨Z293,(R (R u91 Z1391 91) u123 123),Z2388,Z3645⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z1734 u42 42),(R u37 (R u21 Z2720 21) 37),Z3879⟩,⟨Z901,(R u37 Z1907 37),Z3105,(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4152,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),(R (R Z2219 u108 108) u123 123),Z3428⟩,⟨(R Z379 u16 16),(R u85 Z1475 85),(R u79 Z2427 79),Z3716⟩,⟨(R (R Z692 u16 16) u30 30),Z1775,(R u120 Z2795 120),(R Z3915 u60 60)⟩,⟨Z946,(R u37 Z1959 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4032⟩⟩,⟨⟨Z159,(R u120 Z1218 120),(R u101 Z2316 101),Z3509⟩,⟨Z462,(R Z1547 u96 96),Z2488,Z3764⟩,⟨(R u79 Z763 79),Z1812,Z2850,Z3935⟩,⟨(R (R Z1015 u28 28) u52 52),Z2009,(R (R Z3236 u59 59) u64 64),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4108,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u120 Z2053 120),Z3318⟩,⟨Z191,Z1319,(R u106 Z2367 106),Z3610⟩,⟨(R u91 (R u79 Z550 79) 91),Z1659,(R (R Z2618 u52 52) u59 59),Z3830⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1879 37),(R u121 Z2939 121),Z3984⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4138 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3372⟩,⟨(R u79 Z331 79),(R u91 Z1423 91),Z2409,Z3654⟩,⟨(R (R Z615 u74 74) u108 108),Z1750,(R u101 (R u85 Z2746 85) 101),Z3883⟩,⟨Z921,(R u37 Z1911 37),(R u57 Z3117 57),Z4016⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),Z2276,Z3436⟩,⟨Z401,(R u85 Z1487 85),Z2437,Z3722⟩,⟨Z701,Z1787,Z2806,Z3920⟩,⟨(R u91 Z970 91),(R u37 Z1970 37),Z3187,Z4038⟩⟩,⟨⟨Z172,(R u120 Z1227 120),Z2329,Z3515⟩,⟨Z473,(R Z1552 u96 96),Z2541,Z3780⟩,⟨(R u79 Z774 79),Z1817,(R u120 Z2893 120),Z3942⟩,⟨Z1029,Z2022,(R Z3259 u123 123),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4124,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1080 21),(R u120 Z2057 120),Z3323⟩,⟨Z262,(R (R Z1339 u74 74) u122 122),(R u106 Z2372 106),Z3616⟩,⟨(R u79 Z556 79),(R u37 (R u1 Z1678 1) 37),(R (R Z2642 u116 116) u123 123),Z3861⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1891 101),(R u121 Z2943 121),Z3994⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4142,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1131 21),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3395⟩,⟨(R u79 Z343 79),(R u91 Z1430 91),(R u79 Z2415 79),Z3661⟩,⟨(R u79 Z645 79),(R u106 Z1755 106),Z2773,Z3896⟩,⟨Z926,(R u101 Z1933 101),(R u121 Z3138 121),Z4022⟩⟩,⟨⟨⟨Z149,(R Z4165 u60 60),Z149,Z149⟩,(R u32 Z1187 32),(R u37 Z2287 37),Z3452⟩,⟨Z405,Z1496,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3746⟩,⟨(R Z720 u74 74),Z1798,(R Z2830 u56 56),Z3926⟩,⟨(R u91 Z980 91),(R u101 Z1986 101),(R Z3206 u122 122),Z4043⟩⟩,⟨⟨Z176,(R u57 Z1245 57),Z2343,Z3522⟩,⟨Z512,(R (R Z1579 u15 15) u27 27),(R (R Z2565 u52 52) u58 58),Z3786⟩,⟨(R u79 Z805 79),(R (R Z1842 u44 44) u52 52),(R u120 (R Z2907 u116 116) 120),Z3948⟩,⟨(R Z1039 u116 116),(R Z2034 u56 56),Z3291,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4128,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1104 85),(R u57 Z2080 57),Z3328⟩,⟨Z286,(R u91 Z1375 91),Z2382,Z3620⟩,⟨Z567,(R u101 (R u65 Z1704 65) 101),Z2700,Z3874⟩,⟨Z896,(R u101 Z1898 101),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4002⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4147,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1143 21),(R (R Z2193 u44 44) u59 59),Z3420⟩,⟨Z372,Z1440,Z2420,Z3668⟩,⟨(R u79 Z657 79),Z1765,(R u120 Z2791 120),Z3908⟩,⟨Z932,(R u101 Z1939 101),Z3155,Z4027⟩⟩,⟨⟨Z155,(R u32 Z1199 32),(R u101 Z2307 101),Z3501⟩,⟨(R u65 Z446 65),Z1543,(R Z2484 u108 108),Z3759⟩,⟨(R u79 Z753 79),Z1808,(R u120 Z2840 120),Z3931⟩,⟨(R Z1010 u28 28),(R u101 Z1996 101),Z3211,Z4048⟩⟩,⟨⟨Z180,(R u121 (R u91 Z1274 91) 121),(R Z2351 u42 42),Z3546⟩,⟨(R (R Z538 u15 15) u27 27),(R u91 (R u79 Z1596 79) 91),(R (R Z2591 u116 116) u122 122),Z3810⟩,⟨(R u79 Z812 79),Z1851,(R u120 (R Z2911 u116 116) 120),Z3953⟩,⟨(R u21 Z1052 21),Z2044,Z3296,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4105,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u120 Z2049 120),(R u120 Z3307 120)⟩,⟨Z185,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u106 Z2361 106),Z3569⟩,⟨(R u91 Z546 91),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2613,Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1869 u108 108) u116 116),(R u57 Z2927 57),Z3981⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4134,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),(R u121 Z2106 121),Z3339⟩,⟨(R Z298 u69 69),(R (R u91 Z1392 91) u123 123),Z2390,Z3649⟩,⟨(R Z612 u74 74),(R Z1736 u42 42),(R u101 (R u85 Z2736 85) 101),Z3880⟩,⟨Z903,(R u37 Z1908 37),(R u57 Z3106 57),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4153,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1167 85),(R (R Z2220 u108 108) u123 123),Z3432⟩,⟨Z388,(R u85 Z1478 85),(R u79 Z2428 79),Z3718⟩,⟨(R (R Z694 u16 16) u30 30),Z1782,Z2796,Z3916⟩,⟨(R Z957 u27 27),(R u37 Z1960 37),(R (R Z3182 u30 30) u64 64),Z4033⟩⟩,⟨⟨Z160,Z1220,(R u101 Z2317 101),Z3510⟩,⟨Z465,(R Z1548 u96 96),(R u57 Z2490 57),Z3775⟩,⟨(R u79 Z771 79),Z1813,Z2852,(R Z3937 u60 60)⟩,⟨Z1017,Z2011,Z3240,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4111 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R u120 Z2054 120),Z3319⟩,⟨Z192,(R Z1336 u122 122),(R u106 Z2368 106),Z3613⟩,⟨(R u79 Z551 79),(R u37 (R u1 Z1666 1) 37),Z2636,Z3833⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121),Z3991⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4139,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3375⟩,⟨Z332,(R u91 Z1424 91),Z2411,Z3656⟩,⟨Z618,(R u106 Z1752 106),Z2753,Z3885⟩,⟨Z922,(R u37 Z1913 37),(R u57 Z3118 57),Z4017⟩⟩,⟨⟨⟨Z139,Z4159,Z139,Z139⟩,(R u85 Z1171 85),(R u37 Z2278 37),Z3437⟩,⟨Z402,(R u85 Z1488 85),(R (R Z2456 u44 44) u64 64),Z3724⟩,⟨Z705,Z1788,Z2823,Z3921⟩,⟨(R u91 Z971 91),(R u37 Z1972 37),Z3200,Z4040⟩⟩,⟨⟨Z173,(R Z1229 u96 96),Z2332,Z3517⟩,⟨Z476,Z1553,Z2551,Z3782⟩,⟨(R u79 Z775 79),Z1818,(R u120 Z2894 120),Z3943⟩,⟨Z1036,Z2024,(R Z3260 u123 123),Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4125,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1083 21),Z2059,Z3325⟩,⟨(R Z270 u5 5),(R (R Z1340 u74 74) u122 122),(R u106 Z2373 106),Z3617⟩,⟨(R u91 (R u79 Z557 79) 91),(R u101 (R u65 Z1692 65) 101),(R (R Z2644 u116 116) u123 123),Z3866⟩,⟨Z883,(R u101 Z1894 101),(R u121 Z2944 121),Z3998⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4143,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1133 21),Z2170,Z3399⟩,⟨(R u79 Z344 79),Z1434,Z2416,Z3663⟩,⟨(R u79 Z647 79),(R u106 Z1756 106),(R Z2776 u56 56),Z3898⟩,⟨Z927,(R u101 Z1936 101),(R u121 Z3143 121),Z4024⟩⟩,⟨⟨⟨Z150,(R Z4166 u60 60),Z150,Z150⟩,(R u32 Z1190 32),(R u37 Z2291 37),Z3456⟩,⟨Z406,Z1532,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3749⟩,⟨(R Z722 u74 74),Z1799,(R u120 Z2837 120),Z3927⟩,⟨(R u91 Z982 91),(R u101 Z1987 101),(R Z3207 u122 122),Z4044⟩⟩,⟨⟨Z177,(R u121 (R u91 Z1265 91) 121),Z2344,Z3524⟩,⟨Z516,(R u91 (R u79 Z1591 79) 91),Z2586,Z3787⟩,⟨(R u79 Z807 79),(R (R Z1843 u44 44) u52 52),(R u120 (R Z2908 u116 116) 120),Z3949⟩,⟨(R Z1040 u116 116),(R Z2035 u56 56),(R u120 Z3292 120),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4130 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1105 85),(R u121 (R u106 Z2093 106) 121),Z3331⟩,⟨Z287,(R u91 Z1384 91),Z2383,Z3632⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1712,(R u37 (R u21 Z2710 21) 37),Z3875⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4004⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4148,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1144 21),(R (R Z2194 u44 44) u59 59),Z3424⟩,⟨(R Z374 u16 16),(R Z1446 u96 96),(R u79 Z2421 79),Z3670⟩,⟨(R u79 Z660 79),Z1770,(R u120 Z2792 120),Z3909⟩,⟨Z933,(R u101 Z1941 101),Z3158,Z4028⟩⟩,⟨⟨Z156,(R Z1205 u56 56),(R u101 Z2310 101),Z3505⟩,⟨(R u65 Z447 65),Z1544,Z2485,Z3760⟩,⟨(R u79 Z756 79),Z1809,(R u120 Z2841 120),Z3932⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1997 101),(R (R Z3232 u59 59) u64 64),Z4049⟩⟩,⟨⟨Z181,(R u121 (R u91 Z1277 91) 121),(R Z2354 u42 42),Z3563⟩,⟨(R u91 Z541 91),(R u91 Z1597 91),(R Z2592 u122 122),Z3816⟩,⟨Z816,(R (R Z1865 u108 108) u116 116),(R u57 Z2923 57),Z3954⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2045 120),(R u120 Z3298 120),Z4100⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
