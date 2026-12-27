import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (lf 57349) (lf 1433647) (lf 68725718605909) (lf 3457353)) (node (lf 756683911430455428) (lf 4228309039) (lf 1892455) (lf 3359091)) (node (lf 87421443301523) (lf 1794255) (lf 811059) (lf 14362591318)) (node (lf 29140078370853) (lf 14295916691) (lf 3211543) (lf 117659958689846))) (node (node (lf 2483200005) (lf 12819226767) (lf 6510338139) (lf 3490133)) (node (lf 927837190414786694) (lf 1630403) (lf 136904835916005) (lf 3383707)) (node (lf 6715326495144419672198) (lf 14832738501) (lf 16577781943) (lf 1335363)) (node (lf 30239321546759) (lf 990909030104334484) (lf 3178789) (lf 15435874371))) (node (node (lf 4764917767) (lf 3959857203) (lf 1004422578034032798) (lf 3375457)) (node (lf 12013707411) (lf 125908377182341) (lf 1941613) (lf 123154966773776)) (node (lf 972861642219094152) (lf 14966989007) (lf 16846242010) (lf 2031651)) (node (lf 6715398561535624495238) (lf 8191327264458147414166) (lf 3260715) (lf 14228095060))) (node (node (lf 2751537159) (lf 1396149973036711958) (lf 1859683) (lf 3359079)) (node (lf 14295408787) (lf 963883583311200390) (lf 909359) (lf 117657945423896)) (node (lf 999903581552459926) (lf 794705) (lf 3162371) (lf 11275305000)) (node (lf 1044931881915957412) (lf 1117012018962530456) (lf 3473719) (lf 15772450916)))) (node (node (node (lf 1204357) (lf 4228243495) (lf 68725718556749) (lf 3195211)) (node (lf 24740152582149) (lf 12819226783) (lf 1612345298024710182) (lf 3252619)) (node (lf 100615985504407) (lf 1053962173398220994) (lf 2023651) (lf 1294443)) (node (lf 55528088969221) (lf 1744981) (lf 3424537) (lf 12214689846))) (node (node (lf 11074084997) (lf 1450033) (lf 6376087639) (lf 3424599)) (node (lf 26940249612297) (lf 5704884293) (lf 128108541542568) (lf 3506559)) (node (lf 18143619768341) (lf 15906480269) (lf 141303956185305) (lf 14362001443)) (node (lf 56628540137479) (lf 47834326425623) (lf 3211559) (lf 1925315))) (node (node (lf 11208302727) (lf 12282388627) (lf 1585320401457348688) (lf 3490145)) (node (lf 14161240211) (lf 5839118407) (lf 8389501005) (lf 15771762704)) (node (lf 155037179535378) (lf 16040714439) (lf 208915598884956) (lf 11274715176)) (node (lf 1384489) (lf 9076798001593970114710) (lf 3457327) (lf 14362173526))) (node (node (lf 2751537157) (lf 105015642841239) (lf 1876069) (lf 3506535)) (node (lf 14295408773) (lf 5436383241) (lf 131407344877774) (lf 10201423896)) (node (lf 158331889188880) (lf 123709085573265) (lf 3252619) (lf 14227767348)) (node (lf 385059) (lf 6241869907) (lf 3211583) (lf 15772467302)))) (node (node (node (lf 1335431) (lf 7449600047) (lf 14832853205) (lf 3342667)) (node (lf 112159850864772) (lf 2105521) (lf 127008828350631) (lf 3375485)) (node (lf 118209782161559) (lf 7315529805) (lf 1859795) (lf 11274616867)) (node (lf 88255274378863047984037892) (lf 1531274456545656852) (lf 3195163) (lf 14227767363))) (node (node (lf 13221601413) (lf 3288670225) (lf 123710025195679) (lf 3359067)) (node (lf 936845489248256140) (lf 5704818693) (lf 893035) (lf 9663963152)) (node (lf 1261021641035644936) (lf 6376005711) (lf 136905708339416) (lf 15301640227)) (node (lf 100617059377319) (lf 1540278906820018198) (lf 3408169) (lf 1597564))) (node (node (lf 11208417415) (lf 169328347856916) (lf 123710025179345) (lf 3309923)) (node (lf 46730922074131) (lf 6912794631) (lf 68726792429613) (lf 10200834072)) (node (lf 119857371898002) (lf 8781650092566125265038) (lf 7449862207) (lf 116559507521576)) (node (lf 26940786647049) (lf 136904298930391) (lf 3391797) (lf 125359358771296))) (node (node (lf 2751668233) (lf 1107989974220161174) (lf 1603340847750348836) (lf 3342701)) (node (lf 30238247673863) (lf 180325276237832) (lf 202317522370640) (lf 1294371)) (node (lf 319523) (lf 1728595) (lf 3350935) (lf 15435874356)) (node (lf 1433763) (lf 14967087323) (lf 3178821) (lf 2031851)))) (node (node (node (lf 873787397950718084) (lf 16040468655) (lf 14832804045) (lf 3375445)) (node (lf 113810124972175) (lf 581699) (lf 8781695141208057757862) (lf 3473789)) (node (lf 100615985488007) (lf 100344827939109294114897932) (lf 16712130791) (lf 12214255651)) (node (lf 1368103) (lf 119311307415701) (lf 3211553) (lf 15033172035))) (node (node (lf 7231862348606289805445) (lf 11879702673) (lf 122610245099679) (lf 3293533)) (node (lf 1812127763) (lf 97926681115943859833552900) (lf 1941739) (lf 100065222246416)) (node (lf 119307280490633) (lf 7449862223) (lf 8389615707) (lf 876579)) (node (lf 127004935774343) (lf 122610110881991) (lf 3522857) (lf 126458065109076))) (node (node (lf 1122313) (lf 1499191) (lf 1153045214564942040) (lf 3424613)) (node (lf 46732801155093) (lf 127008023109831) (lf 909415) (lf 100065759117336)) (node (lf 120956615032972) (lf 6510223439) (lf 210014103650366) (lf 126455112319016)) (node (lf 1333091880732508168) (lf 123709622493337) (lf 3522869) (lf 16644833376))) (node (node (lf 84122371432581) (lf 4228341787) (lf 1062977070778040484) (lf 3441009)) (node (lf 47832446984199) (lf 1679555) (lf 1007715) (lf 12215107638)) (node (lf 1368227) (lf 6107619411) (lf 3514795) (lf 1015860)) (node (lf 3288702989) (lf 9224371956933029675162) (lf 3211591) (lf 3288702989))))) (node (node (node (node (lf 155655) (lf 3288719399) (lf 53332555767885) (lf 3490121)) (node (lf 756688309476966532) (lf 1432179320012849198) (lf 1612349146651181126) (lf 3391859)) (node (lf 100615582834835) (lf 1925327) (lf 679987) (lf 15033679968)) (node (lf 55528357437477) (lf 14698602707) (lf 3277079) (lf 123157516910646))) (node (node (lf 4630683653) (lf 16040583343) (lf 53332690001999) (lf 3539285)) (node (lf 927837191354310790) (lf 1728707) (lf 128108608659625) (lf 3408255)) (node (lf 7895918115861830975622) (lf 15906480325) (lf 16577650871) (lf 1597603)) (node (lf 56628540153895) (lf 990910679573102740) (lf 3195173) (lf 15436636262))) (node (node (lf 4765048839) (lf 3557187603) (lf 1843297) (lf 3408225)) (node (lf 10403111059) (lf 954875284410613892) (lf 8389501029) (lf 125353990062096)) (node (lf 118757524684936) (lf 16040730831) (lf 68727732019293) (lf 2031779)) (node (lf 8486322024707362447522) (lf 9076798002144061571222) (lf 3309867) (lf 123159664394326))) (node (node (lf 1140924421) (lf 1396146124410372118) (lf 6913040483) (lf 3408231)) (node (lf 10268876933) (lf 1035941177349128326) (lf 7449927759) (lf 123155503644696)) (node (lf 999903581552459918) (lf 6510223377) (lf 3187075) (lf 12214255668)) (node (lf 1044928033423917192) (lf 1117015867454570648) (lf 3506487) (lf 16644866148)))) (node (node (node (lf 1335429) (lf 3154436111) (lf 12839366271999406669900) (lf 3244363)) (node (lf 9731940485) (lf 105015642808479) (lf 1612349146650951718) (lf 3449251)) (node (lf 118208171548823) (lf 1679437) (lf 2023635) (lf 1925278)) (node (lf 29140078338053) (lf 1531274456545771588) (lf 3473689) (lf 15772074038))) (node (node (lf 13221568645) (lf 3288719401) (lf 6376054863) (lf 3473751)) (node (lf 792713258540826760) (lf 6778626117) (lf 136355080093864) (lf 3539327)) (node (lf 18143619768329) (lf 8707854109071898083468) (lf 1153058410315186392) (lf 14362632278)) (node (lf 88858040197222780681601030) (lf 52232641372183) (lf 3227943) (lf 2031683))) (node (node (lf 13355786375) (lf 100067571941522) (lf 1585320401457348640) (lf 3514795)) (node (lf 7748434236364146507923) (lf 6912860231) (lf 8389500973) (lf 16644177936)) (node (lf 155037179789339) (lf 13893165199) (lf 1711436586065690716) (lf 100066832859176)) (node (lf 26940786663461) (lf 123709622509781) (lf 3178801) (lf 15772336214))) (node (node (lf 22541666230281) (lf 100617327796375) (lf 1603340847750594628) (lf 3539303)) (node (lf 1237015) (lf 180325276237892) (lf 131407344681134) (lf 15771828248)) (node (lf 158336117121040) (lf 123709085556881) (lf 3260675) (lf 14362001460)) (node (lf 876591) (lf 6376087635) (lf 3277119) (lf 16644882534)))) (node (node (node (lf 1597575) (lf 91277957943850287122137102) (lf 123709890928845) (lf 3490125)) (node (lf 87420906365063) (lf 17181425840) (lf 131407143297191) (lf 3391869)) (node (lf 100615985488019) (lf 6241755205) (lf 1859763) (lf 11275624488)) (node (lf 125905424130181) (lf 119311307530437) (lf 3293467) (lf 14228676692))) (node (node (lf 11074183301) (lf 11215841098488869093392) (lf 123710025162959) (lf 3178845)) (node (lf 936845489248256136) (lf 6778560517) (lf 909419) (lf 10939924496)) (node (lf 1261025489527685128) (lf 6375989319) (lf 140754200363224) (lf 15302156388)) (node (lf 127005338443943) (lf 1540282755446259734) (lf 3424553) (lf 117661971955796))) (node (node (lf 13355901063) (lf 1387137825643986964) (lf 141302345490649) (lf 3342691)) (node (lf 46732801122323) (lf 56630687948871) (lf 110016824868412175078228012) (lf 10939990040)) (node (lf 1269909) (lf 1712209) (lf 210014909087838) (lf 117659019165736)) (node (lf 10920688686960707141640) (lf 123709622509721) (lf 3424565) (lf 126458870415456))) (node (node (lf 84122371432583) (lf 1107986125593821334) (lf 125909316706469) (lf 3285391)) (node (lf 47830433718279) (lf 180325276221448) (lf 202317522370608) (lf 1335454)) (node (lf 417827) (lf 5839167571) (lf 3416479) (lf 876596)) (node (lf 1925295) (lf 16846135515) (lf 3227973) (lf 1015915)))) (node (node (node (lf 1089541) (lf 12819226791) (lf 1008927827197329612) (lf 3391829)) (node (lf 96217938911367) (lf 680003) (lf 9076843046387410583718) (lf 3506557)) (node (lf 118208171532423) (lf 14027432133) (lf 16712130775) (lf 12215148598)) (node (lf 30239724216359) (lf 990910679573217476) (lf 3277089) (lf 15033983072))) (node (node (lf 1105927) (lf 11879653521) (lf 122609976598687) (lf 3211615)) (node (lf 82814444134824463330082835) (lf 125908377247941) (lf 1958123) (lf 13087408144)) (node (lf 84122707067016) (lf 7449731087) (lf 8389615675) (lf 1925155)) (node (lf 127005875364007) (lf 119311441649815) (lf 3162411) (lf 14227955796))) (node (node (lf 1140924423) (lf 34638307680279) (lf 1153045214564942032) (lf 3457381)) (node (lf 46732801122309) (lf 118211393151111) (lf 7449927759) (lf 10201096216)) (node (lf 87421577519247) (lf 6510223437) (lf 1720442135247568958) (lf 11275165736)) (node (lf 1333091880732491784) (lf 136903762026649) (lf 3359031) (lf 15033401440))) (node (node (lf 92918464454789) (lf 11585104751532957909018) (lf 1044961022799544484) (lf 3457393)) (node (lf 10256632912558071889926) (lf 1794253) (lf 1007699) (lf 1294403)) (node (lf 1466531) (lf 5839151123) (lf 3547567) (lf 12214362166)) (node (lf 7315267629) (lf 1810525) (lf 3375433) (lf 7315267629))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228259887) (lf 68725987057749) (lf 3539273)) (node (lf 756688309946753158) (lf 12819292335) (lf 1612349146651181094) (lf 3473779)) (node (lf 118207768879251) (lf 1794243) (lf 1666398938913718322) (lf 15302115428)) (node (lf 29139809902597) (lf 14430134419) (lf 3375385) (lf 125356540198966))) (node (node (lf 4630814725) (lf 16040452239) (lf 6510338135) (lf 3359063)) (node (lf 1187857) (lf 1859779) (lf 136904835915945) (lf 3441023)) (node (lf 7896026202252887867526) (lf 13758931085) (lf 141303956300009) (lf 14227767331)) (node (lf 56627600613383) (lf 1761367) (lf 3227941) (lf 1925187))) (node (node (lf 9597689991) (lf 3959873587) (lf 53332690051153) (lf 3440993)) (node (lf 12013723795) (lf 1026932878448541828) (lf 7315693645) (lf 126453501706256)) (node (lf 118757524668552) (lf 14027448463) (lf 1711436586065690716) (lf 1015843)) (node (lf 8486285992611741450374) (lf 9076770979996205891734) (lf 3326251) (lf 125358687682646))) (node (node (lf 22541666164741) (lf 1396149973036613654) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 14295441557) (lf 5436399685) (lf 7449927727) (lf 125354526933016)) (node (lf 999903581552427150) (lf 663569) (lf 3195139) (lf 548916)) (node (lf 1044931881915957384) (lf 1794139) (lf 3522871) (lf 15301836900)))) (node (node (node (lf 1597573) (lf 7449468967) (lf 123709890978005) (lf 3260747)) (node (lf 13758505101) (lf 1564849) (lf 13208364209366475784230) (lf 3187075)) (node (lf 100615582834823) (lf 5436448837) (lf 2023603) (lf 2031774)) (node (lf 55528894341157) (lf 1531274456545771540) (lf 3490073) (lf 16644489270))) (node (node (lf 10000375941) (lf 3288703017) (lf 12913153249393756520526) (lf 3490135)) (node (lf 936828446616682632) (lf 5167947781) (lf 136355080077480) (lf 83572547584016)) (node (lf 18143619751945) (lf 1695823) (lf 140754200477928) (lf 15033172003)) (node (lf 88859811084653856798556166) (lf 1540282755446358086) (lf 3309863) (lf 2031811))) (node (node (lf 11208351879) (lf 29140480991253) (lf 1585320401457250336) (lf 3539297)) (node (lf 1220629) (lf 6912925767) (lf 7315497005) (lf 9664692240)) (node (lf 10671579283) (lf 16040845519) (lf 208915598770268) (lf 11274838056)) (node (lf 22542605918217) (lf 136903762043093) (lf 3211569) (lf 16644751446))) (node (node (lf 1677860873) (lf 855784546461073558) (lf 1603340847750594596) (lf 3178861)) (node (lf 30238247673875) (lf 1477224662940811272) (lf 7449976913) (lf 16644243480)) (node (lf 1335331) (lf 123159329751244) (lf 3293443) (lf 15033172020)) (node (lf 483363) (lf 6376087579) (lf 3350935) (lf 15436054630)))) (node (node (node (lf 1335443) (lf 11879702695) (lf 15101305045) (lf 3359055)) (node (lf 113809185431687) (lf 1597507) (lf 9076870068535266394310) (lf 3416479)) (node (lf 118208171532435) (lf 7315497029) (lf 1728691) (lf 426019)) (node (lf 92370051022980) (lf 117112149942421) (lf 3326235) (lf 14362001475))) (node (node (lf 13221666949) (lf 11879702697) (lf 123710025162911) (lf 3244381)) (node (lf 936845489248239752) (lf 55531042086981) (lf 876643) (lf 92368640737296)) (node (lf 1261025489527668744) (lf 7449731143) (lf 2056315) (lf 15435874339)) (node (lf 100616656707719) (lf 12617996332616565440534) (lf 3457321) (lf 123159530176596))) (node (node (lf 13356032135) (lf 1387137825643986964) (lf 141302345441489) (lf 3375461)) (node (lf 29138736029701) (lf 56630687883271) (lf 15906717900) (lf 92369177608216)) (node (lf 1269901) (lf 6510223439) (lf 210014909087806) (lf 123156577386536)) (node (lf 1333091880732508196) (lf 136903762043033) (lf 3473717) (lf 15033262176))) (node (node (lf 92918464454791) (lf 1107989974220062870) (lf 130307766132901) (lf 3375473)) (node (lf 47832447000599) (lf 12175328519692063703106) (lf 202317522141232) (lf 11275583528)) (node (lf 811043) (lf 6107603027) (lf 3449251) (lf 1925172)) (node (lf 15704899746) (lf 16846151899) (lf 3342661) (lf 1925244)))) (node (node (node (lf 2483101701) (lf 11745419407) (lf 1826911) (lf 3424597)) (node (lf 113810124955783) (lf 811075) (lf 9076870068535266164902) (lf 3539325)) (node (lf 118209782210711) (lf 14832771277) (lf 16712130743) (lf 548899)) (node (lf 25841275035655) (lf 990910679573217428) (lf 3293473) (lf 15301640259))) (node (node (lf 4764803079) (lf 1466419) (lf 1008928926708973774) (lf 3277151)) (node (lf 10134659219) (lf 117111747289221) (lf 1925347) (lf 116557896908816)) (node (lf 972861642219094152) (lf 100949364644900102929432590) (lf 1007707) (lf 1335403)) (node (lf 127005338427527) (lf 118211661586583) (lf 3195179) (lf 15772319828))) (node (node (lf 22541666164743) (lf 34638307581975) (lf 1153045214564909264) (lf 3506533)) (node (lf 10268876947) (lf 127007486173319) (lf 7449927727) (lf 13087473688)) (node (lf 855771350710796430) (lf 663629) (lf 17249018081) (lf 15771959336)) (node (lf 128104984289445) (lf 136904298930329) (lf 3408183) (lf 126459138850916))) (node (node (lf 92919001325701) (lf 1564735) (lf 1062975421309026468) (lf 3482023)) (node (lf 10256777027746147745798) (lf 1925325) (lf 1007667) (lf 1597598)) (node (lf 1859747) (lf 14430150867) (lf 3383707) (lf 13087719478)) (node (lf 7315234853) (lf 53332555817045) (lf 3408201) (lf 7315234853))))) (node (node (node (node (lf 1106053) (lf 7449485359) (lf 68725987057741) (lf 3162443)) (node (lf 756688309946753156) (lf 12819292319) (lf 13208364209366475784230) (lf 3506547)) (node (lf 87421443301511) (lf 1925339) (lf 2056439) (lf 15436333158)) (node (lf 55528894308389) (lf 8043744303020015894674) (lf 3408153) (lf 126456051843126))) (node (node (lf 10000343173) (lf 8781505959783715618958) (lf 6510338127) (lf 3408215)) (node (lf 26939175854089) (lf 1613893) (lf 136904835899561) (lf 3473791)) (node (lf 1253401) (lf 15906611405) (lf 141303956299993) (lf 14228414548)) (node (lf 56628540203047) (lf 52232641470535) (lf 3309861) (lf 1597547))) (node (node (lf 10134560903) (lf 3691405331) (lf 53332690051105) (lf 3473761)) (node (lf 12013756563) (lf 1630279) (lf 7315693613) (lf 9664552976)) (node (lf 155035032051730) (lf 14966972615) (lf 208915598884972) (lf 1335420)) (node (lf 8486322024707295297670) (lf 9076798002144061472918) (lf 3457325) (lf 126458199326806))) (node (node (lf 1677795333) (lf 105015642841255) (lf 15504023779) (lf 3457383)) (node (lf 117108257235077) (lf 4765294601) (lf 131407143362735) (lf 126454038577176)) (node (lf 53328528744465) (lf 6510223377) (lf 3227907) (lf 1597492)) (node (lf 1044931881915941000) (lf 6376104027) (lf 3391803) (lf 15435915366)))) (node (node (node (lf 1204359) (lf 4228243471) (lf 15101305051) (lf 3293515)) (node (lf 13758472325) (lf 2105535) (lf 128108608413863) (lf 3219847)) (node (lf 118207768879239) (lf 6241787981) (lf 2056403) (lf 1294460)) (node (lf 55528894275589) (lf 1531270608053633044) (lf 3522841) (lf 12214829110))) (node (node (lf 11074117765) (lf 3288702993) (lf 123710025195735) (lf 3539287)) (node (lf 7674638247921714299016) (lf 6778691653) (lf 1925227) (lf 10604380176)) (node (lf 1261025489527685140) (lf 5436465223) (lf 140754200477912) (lf 15033720928)) (node (lf 88859811120685952352403462) (lf 1540282755446358038) (lf 3375401) (lf 1015875))) (node (node (lf 13355835527) (lf 169328347856932) (lf 1585320401323032608) (lf 3228003)) (node (lf 29138736029715) (lf 5839052807) (lf 68726792429645) (lf 10604445720)) (node (lf 14698143899) (lf 16040714383) (lf 8255168575) (lf 13087604776)) (node (lf 26940786663433) (lf 119311441764505) (lf 3375413) (lf 14362312790))) (node (node (lf 2751602697) (lf 1107989974220161190) (lf 1603336999258325028) (lf 3309933)) (node (lf 47830433718291) (lf 180324605132808) (lf 7315529777) (lf 10201563160)) (node (lf 303139) (lf 114912791199888) (lf 3326211) (lf 15301640244)) (node (lf 10994736881380318609442) (lf 104576584825608357357961242) (lf 3547567) (lf 2031723)))) (node (node (node (lf 1597587) (lf 11879702671) (lf 15101305037) (lf 3457359)) (node (lf 96217938927759) (lf 565315) (lf 9076870068535266394278) (lf 3441021)) (node (lf 118209782145171) (lf 7315628109) (lf 1126035161941164210) (lf 1335348)) (node (lf 125355399856260) (lf 121510599237829) (lf 3178785) (lf 14362894422))) (node (node (lf 13221798021) (lf 97318524493969) (lf 123710025097375) (lf 3277149)) (node (lf 1543675923) (lf 55531042021381) (lf 1007723) (lf 9664102416)) (node (lf 119307280507029) (lf 5302181903) (lf 1024123) (lf 15436374118)) (node (lf 127005875314855) (lf 119311441748167) (lf 3506473) (lf 125358553464916))) (node (node (lf 7305658333200028598407) (lf 169328347742228) (lf 1013431976714764496) (lf 3391845)) (node (lf 46730922074117) (lf 98531217821735768159698950) (lf 1957999) (lf 10200973336)) (node (lf 14832328845) (lf 663631) (lf 210014908956734) (lf 125355600674856)) (node (lf 1333088032240467976) (lf 136904298930389) (lf 3506485) (lf 15772418144))) (node (node (lf 92919001325703) (lf 9076653868811560468630) (lf 1062977070778040516) (lf 3408241)) (node (lf 47832446984211) (lf 1695949) (lf 202317387923504) (lf 1294388)) (node (lf 1351843) (lf 5704933395) (lf 3482023) (lf 2031668)) (node (lf 3288703013) (lf 14967070875) (lf 3162439) (lf 2031740)))) (node (node (node (lf 4630585349) (lf 16040452263) (lf 53332690034775) (lf 3473749)) (node (lf 113811198828687) (lf 1614019) (lf 9076870067985174806694) (lf 3359103)) (node (lf 118209782145159) (lf 15906513101) (lf 16577781975) (lf 1597475)) (node (lf 56628003282983) (lf 972894631594852500) (lf 3326241) (lf 15302418532))) (node (node (lf 2617434119) (lf 3691421747) (lf 1008928926708908190) (lf 3318163)) (node (lf 10403094675) (lf 125907840311429) (lf 2056427) (lf 117657408552976)) (node (lf 118757524684948) (lf 14027448519) (lf 1007675) (lf 1925283)) (node (lf 127005875298439) (lf 9076798002144061571270) (lf 3244331) (lf 16644735060))) (node (node (lf 1677795335) (lf 1396149973036711974) (lf 1153045214430691536) (lf 3539301)) (node (lf 117108257235091) (lf 127008023044231) (lf 909391) (lf 116558433779736)) (node (lf 999886538786652302) (lf 6510223437) (lf 17249009888) (lf 16644374568)) (node (lf 792726454291169416) (lf 1008925627905638552) (lf 3424567) (lf 15301697636))) (node (node (lf 92919001391241) (lf 4228341815) (lf 1062977070777794724) (lf 3539313)) (node (lf 10256777044238822162438) (lf 1695939) (lf 811091) (lf 14228373588)) (node (lf 1351717) (lf 14698586323) (lf 3358995) (lf 116560447045686)) (node (lf 11068532859376786243596) (lf 68725987057755) (lf 3424585) (lf 11068532859376786243596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9d23fcc2cd0759 0x1912136c26d0a1a 0x155a13ac5890d16 0xdcc1d747fb8a6e) (w 0x151427d838a8ffb 0x15dc34b861f0fff 0x11c432c865b0aea 0x155a2bbc4c3055e)) (q (w 0x1a5432b480189f6 0x242402c6771007 0x3641284091864a 0x1892404c23f100f) (w 0x20362fd880b8d42 0x1a842ed480f8766 0x4bc13085851023 0x1a4a409c0d9047e))) (q (q (w 0x205e32188158d2a 0x66c12f48198a8a 0x16fc0c881ef0502 0x159c2b185690b42) (w 0x2822d0c0050ac2 0x144c24b481b844a 0x3d4097481d8a1a 0x208626c8554903f)) (q (w 0x16120a8c15102b1 0x13f413048239016 0x15e435285e30aae 0x2096314862d0aea) (w 0x982413c503075d 0xdcc1c64829847e 0x20b6350869e9057 0x41c00c482f8d22)))) (q (q (q (w 0x142c1e348318202 0x205433b43c18782 0x20ce2788545078f 0x1f6a2adc4f90ab5) (w 0xa240fa48358aba 0x20de23184828513 0x189441cc6a10c31 0x156e2ad84829077)) (q (w 0x190241ec68f0c11 0x210634f883f8d42 0x1a042824843889a 0x1a2c2e946818afa) (w 0x211e320844c908b 0x2126333867d0c55 0x186a425c4ff08dd 0x213e321884d8d2a))) (q (q (w 0x192241fc83f0c49 0x174412946498c96 0x14dc2a948518ae6 0x2156345861c90a7) (w 0x18842bc85d704a5 0x216627d855290af 0x190c227485b875a 0x155242ec61b0ae6)) (q (w 0x1a3c2c8485f8a6e 0x3ee2c080fa8b23 0x82e107820b04bd 0x19d2107c23f04a5) (w 0x1a5433b45818d42 0x170c31f860e90c3 0x14ba431c1ef05ea 0x147429748658a36))))) (q (q (q (q (w 0xcdc19d885a90cf 0x7bc2b885c4866f 0xa1c0da826c8677 0x216e16383ac8b8b) (w 0x1562434c0e50ed1 0x1a542e8486b89b2 0x1d0c3d6801890db 0x215e42b838e8f5b)) (q (w 0x196c437c67d0c3d 0x21ce237838f10e3 0x1b9243ac1b104d9 0x21741c848778986) (w 0x21e6325862090bb 0x78a43dc4050ddd 0xf0243ec17702f2 0x1a84330487f886a))) (q (q (w 0x220e29e85569103 0x2216285851504e5 0x7ba443c503071d 0x160434f45c38b86) (w 0x1564444c4f50b03 0x22360dc81e49117 0x1bf637986fd0031 0x223e085810f020a)) (q (w 0x1cac3cb88310e01 0x148c1394831911e 0x22460bc817b0e36 0x1a5a422c8450d2d) (w 0x21142a448938d16 0x1f1244bc257112b 0x1640a2489988f2 0x227641785469137)))) (q (q (q (w 0x227e2e886950b61 0x10f2450c0e30289 0x5940ae834707ee 0x10f621283ac87ef) (w 0x1b3a451c50304a1 0x146429848a582ca 0xfec1cd48a7891e 0x22ae34586289153)) (q (w 0x17fa456c3ad0d4a 0x22c632288af8d16 0x22d622688b385e2 0x177e352868b0bbd) (w 0xbc245bc55704be 0x1ab245cc5750bfe 0x1a242b348bb80de 0x22fe00285bf117b))) (q (q (w 0x229243bc47710ed 0xecc2ab80eb04fa 0x1b92452c6250d3e 0x109445248c188ee) (w 0x130c2a348a58a6e 0x158c2f882b91187 0x101c1ff82f50c0e 0xbc41758449003e)) (q (w 0x15f42fd86410d22 0x109436d86e9114a 0x11da452c53706c2 0x150428b48c589aa) (w 0xe2445286ee918f 0xb841a58347065a 0x1b8416380550542 0x16ca452c8a7079a)))))) (q (q (q (q (q (w 0x229e33c85b38d16 0x232e27b88c983aa 0x182a466c3fb0741 0x22f617a8005117a) (w 0x1122467c249118d 0x234620388199032 0x205c2a448d38992 0x231246bc44f11ab)) (q (w 0x8fc12748d98582 0x2376344860a91b7 0x230246fc4f908d9 0x151415382af0982) (w 0x15f430c86910716 0x109429b83ad0c4a 0x17f2460c40506e6 0x1bba470c61b0d2a))) (q (q (w 0x123c16386df1182 0x79a460c8a50922 0x140412f48e380f6 0x239e11f825e91cb) (w 0x17ea474c18708dd 0x15c42b748eb9022 0x15c60bc81f48adf 0x195c1c584ff08d5)) (q (w 0x14c232bc5730c36 0x1122476c1650776 0x1b3a477c6a90c92 0x146410e821b11da) (w 0x230646086e1091e 0x1b3a478c6eb03e9 0xa9c23b48f3850e 0x5e446088f091eb)))) (q (q (q (w 0x151427685529183 0x190434886a50892 0x1894314857d0aea 0x21de26088768c53) (w 0x178c316c64b0c59 0x30e061812491e3 0x1512092c18703a9 0xa9c43b88f78a6e)) (q (w 0x123c16386ef05d6 0x190c2b986930922 0x112432285750bfe 0x21ec460841d06c2) (w 0x11c243bc8a50dbe 0x146429648a5830e 0x23e640b844e9183 0x113a47dc4c30f09))) (q (q (w 0x130c44c48fd86c2 0x23c413148998982 0x8fc47fc3b311e3 0x180a480c42501ea) (w 0x24162db89038c96 0xbc22c7c57b0b1d 0xa24149490780e2 0x242e1b3844c9213)) (q (w 0xe2a486c2af0721 0x215434b490f855e 0xa9c2a283911223 0x244e23c847b0982) (w 0x18842a484fb0719 0x175c2ba85790d2e 0x159c00249158ba6 0x18741c645678ad2))))) (q (q (q (q (w 0x94434b85030aea 0xbb22b4c9150a92 0x4ca176c39111c2 0x1094380491780d6) (w 0x246e03882ee9233 0x4ba48ec2af0edd 0xc542a2491f81d6 0x5e40dd81f4862b)) (q (w 0xbec17e88ce9243 0x11e401b80190586 0x17fc17548cf88ee 0x16e2491c6450aea) (w 0x15ec2f245b98af6 0x24960d981f48bcb 0xe4406c846b0edd 0x1a5c2ba861d0cb2))) (q (q (w 0x130c3b749278a8a 0x130c48d87569253 0x186c2b985fd1257 0x249c49480d90722) (w 0x24b625c8920924f 0xdc427f8927119e 0x5e428c82c70542 0x14dc248848f00aa)) (q (w 0x233a493c1b70712 0x233e1508531076e 0x24aa497c4c30ead 0x1a5c2a284c1119e) (w 0x18742b985750bfa 0xb1c493838b0c36 0x123c02a81790a32 0x6dc1c485370922)))) (q (q (q (w 0x24ae1b082f0924f 0x3642b4493180e2 0x24ce2028537123a 0xa9c499892d08ed) (w 0x1014248848f124e 0xe342818254924f 0x11ec0bf876301b2 0x83e06c820e925b)) (q (w 0x5e40b2821d03e9 0x1bdc499c1790512 0x174c30e892d041e 0x5fc2a286970aea) (w 0x11dc23d84b90982 0x24ca2bac4050a6e 0x17622e9c6f70eea 0x188c107857b8af6))) (q (q (w 0x244c1c8817f0c3b 0x101429b85d301b2 0x2d22e9c575054e 0xc9435c874b0476) (w 0x59c02c80710636 0xdc42e82ed0586 0x1d8c06c891306c2 0xeec2ba82a70ba6)) (q (w 0xb1c15085310772 0x15d620283890a6e 0x3642b4c5370ad1 0x7ba496c4050ba7) (w 0x17f417548bf917e 0x151434983610ae6 0x15d44968929123a 0x123c28c82c7124e))))))) (q (q (q (q (q (q (w 0x21dc20285370922 0x249e458844e8aeb 0x7ba494c36105d5 0x24441c645bf8b7e) (w 0x13ec2a249338a8a 0x24d630c8691071a 0xbd249bc4f908d5 0x13ec2a4460b8c16)) (q (w 0x15cc30d86930716 0x19ee33e867a9273 0xabc175493b8c8e 0x174434a8586927b) (w 0x250640185fc927f 0x186c4a1c88704a5 0x20a4a2c5730ba2 0x25142fe49478052))) (q (q (w 0x252606c8252928b 0x162c4a5c67d0c01 0x31e063824a929b 0x1bda4a7c8e1071d) (w 0x1b435a495182ca 0x9d4227495380e2 0x6142d04955826a 0x2566426858692af)) (q (w 0x15862b185610009 0x1c3a2b1c07103ad 0x70410e821b11da 0x6cc3fa857091db) (w 0x146429883b911da 0x23b6247805502f2 0x23b24abc18712ad 0x15d62ba87f51242)))) (q (q (q (w 0x161c2b9861b0719 0x256e40585ce91db 0x162c2dac67d0b69 0x257e038813492bb) (w 0xec24b0c9010f1d 0x3d440f89639046 0xdcc21e481f86e6 0x259e1ef853092cb)) (q (w 0x123c4b4c4430a32 0xec22bac5750712 0x15ec4a4496b91e2 0x5bc0b9894892db) (w 0x25c62f4828292df 0xb822c4c68b0b11 0x24fc12949738542 0x9fc116895692eb))) (q (q (w 0x7640eb80ed01e2 0x176c2db826304be 0x17ec301857d0af2 0x255e11f80711256) (w 0xe724bbc23f04c5 0x11324bcc0cd07f6 0xfda491c3611246 0x20044bdc0eb04fa)) (q (w 0x1a7c21e83b30df2 0x1134320857d0c4a 0x110c163878106c2 0x25fe160847a92fb) (w 0x4ca4c0c5030761 0xe944b4498380e2 0x35409a4969891e 0x233c2608546930b))))) (q (q (q (q (w 0x16dc0eb81870f6e 0x15cc2bc877f0d26 0x17f4301853712ae 0x1e4439282c71256) (w 0x15e603887c10f76 0x15e2467c18703ad 0x1540cc81790a32 0x1da443b8491091e)) (q (w 0x15e62ba89690f66 0x98a4abc7bd0ae1 0x255a4b4c57d0bb6 0x15d42bc87510366) (w 0x15e61e685308aeb 0x255e2ba848f0a32 0x25ca4b0c9610f9d 0x25ec131498780aa))) (q (q (w 0x5fc44c497b84be 0x173c348824f0a8e 0xd2c4bd85db0afa 0x8fc4808701130e) (w 0x14dc248848f0886 0x66443b895712c2 0xa9c4944899858e 0x1e2c16382f7118a)) (q (w 0x15415082e10bf6 0xb82480c491091e 0x3ac13e83f70696 0x1a7c1d987fb0df2) (w 0x110c16382a10c4a 0x2ca4bdc781084a 0x1ae4114898980b2 0xd840b384f705e2)))) (q (q (q (w 0x261c1a5833f12fa 0x17ec33a890111f6 0x258402a897b0afa 0x1094163819910ee) (w 0x15f64ab88990f02 0x1a4c12884fd0a91 0x11322b9c5730ba2 0x24822e8c3b3107e)) (q (w 0x15415082e10606 0x23ee4a681329133 0x146429883cd1131 0x15d62be8575091e) (w 0x248244cc2c10745 0x3341d04901897e 0x1c4467494d84a2 0x25ee212875292c3))) (q (q (w 0x25f61c082490a2d 0x32e070814d0195 0x25424c5c3810492 0x155c1d9827d01d6) (w 0x1a2c33e86a50c56 0x109449885ff0c02 0x1dac3bc87490a6e 0xd1c43b82c70aea)) (q (w 0x5922bac2d90696 0x9f437b81630186 0x3d421283b3104a 0x6dc2be876b0ec6) (w 0x21dc02a82c70aea 0x30e16c834b068e 0x30c150895705c1 0x2341b640c380aa)))))) (q (q (q (q (q (w 0xe1a2bac0ab0166 0x33444d40c98192 0x192c32e84708afb 0x25461c3851690ef) (w 0x14c24abc3db0a61 0x1a842d7498d87aa 0x11e22edc5db131f 0x2314161803709aa)) (q (w 0x1a842fd893d0fca 0xbdc4b283610c4a 0x1f041ea82e10f9e 0xa8416389570a62) (w 0x123c28c80550fea 0x9524c8c0c30922 0x130c2a24993922a 0x5341338950932b))) (q (q (w 0x2404150815f07ee 0xb8418089018696 0x146429883d50e02 0x124424780550542) (w 0x25461c480c30886 0x31c2a080c90a2d 0xc041a582a102be 0xf543e580c985c2)) (q (w 0xe2402a82a102f2 0x263438049978a62 0x10742128951132e 0x30c248848f0a32) (w 0x265c1a382e09333 0x154150898d0e02 0x14dc3148964932f 0xf541704629880a)))) (q (q (q (w 0x265c4a88531068e 0xb1c28c89990c52 0x124424780550542 0x24024a8c9910186) (w 0xf541708301068e 0x14644ab85310dfe 0x124424780550542 0x322480c0c30886)) (q (w 0x14c43de86ff07aa 0x154150817912ae 0xa844c682e08193 0x2404064834700aa) (w 0x30c248848f0a32 0xdf41e140c992a2 0x1ef43e583db1203 0x231e12588c692a3))) (q (q (w 0x1ecc11f842511fd 0x1bfc084810b0efe 0x23fe07582c70332 0x30c247851912ad) (w 0x4041c388c692cb 0x18a62128628870f 0x18a43808109070d 0x14c41ea82e10602)) (q (w 0x14640bc896511fe 0x123c02a82a1058e 0x3244c880c30922 0x1c2c08582e0870f) (w 0xa8406483870606 0x151a064c0c300aa 0x20fc22442e18996 0xbd441e863a870f))))) (q (q (q (q (w 0x18ee10e80a08923 0x30c24785191319 0x231e34d8994907b 0xb1c3b586290ed1) (w 0x255c41e80c91322 0x30e28c848f0186 0x3262a9858109e5 0x11e241ec1090dfd)) (q (w 0x259623d88ff8646 0xabc2a689110715 0x265e45381d89323 0x19524ccc37d073d) (w 0x424138499b8d42 0x267e280846c933b 0x176432c89a184a6 0x1a7434b85ef0d16))) (q (q (w 0x17be48885488bb3 0x7624d1c2d907bd 0xefc3b549a580e2 0x540088122934f) (w 0xec427f84828247 0x21961e888649353 0xe324d5c36505e1 0x13642a949ad8bde)) (q (w 0x22264448552935f 0x14ba4d8c68b0d49 0x26d62ae89b387ae 0x146425084670935) (w 0x26e647082f2936f 0x19624ddc55d10c9 0x11c42a388939126 0x26fe21983be937b)))) (q (q (q (w 0x27061c1842f077d 0x1eb24e1c3850789 0x263c31249c5822e 0x1ff441d838c938f) (w 0x272e32586689393 0x122a4e6c2a708f9 0x21241d849cf89b2 0x272c30149d18916)) (q (w 0x274e34a86629397 0xbba4eac34909d5 0x139443149d79282 0x203417749d989c6) (w 0x2776233849693b7 0x13cc4efc68b0cf1 0x86c0e249e18cca 0x278e28a888504e2))) (q (q (w 0x9fc140842910c5 0x154c19883110996 0x1a9427a84f30aaa 0x1994350868b0cea) (w 0x14dc0d1848b0cc2 0x19d427a49e589b2 0x130c4f0848493cf 0x120a4f0c46309b2)) (q (w 0xa140fa49e989b2 0x136427949eb8526 0x27be27c848293db 0x11aa32cc68b0cb1) (w 0x26c433249f190e2 0x1a7e41c869e9363 0xeb241cc5371111 0x19f433348898c56)))))))) (q (q (q (q (q (q (q (w 0x186e4e9861a8ccf 0x11624e9c43508b9 0x27d621789f3881e 0x127a330c98f0cc1) (w 0x130c4de498f858e 0x21dc31049bd855e 0x123c13946218986 0x19f432d4877878a)) (q (w 0x50c013813e8cb7 0x27e61fd83a293ef 0x27ee28c84a10a61 0x13dc2ffc9df0bfd) (w 0x277e037836505e6 0x89a4fec2150525 0xb1c24d49ff812e 0xf2c4804a018332))) (q (q (w 0x280e26c87b89203 0x1892502c4d90909 0xabc1d8846f1336 0x126a312c463059a) (w 0x180c178499b8096 0xf1c27b46038c96 0xbca504c545140f 0xd941794a0b854e)) (q (w 0x15be2b78004941b 0xe2a507c5371411 0xbca300c60110de 0x27f4137486f80de) (w 0x42438749fd850a 0x284e166848a9423 0x2ca50ac09702c9 0x87c1374a178126)))) (q (q (q (w 0x286e2ff82f09433 0x28761b284d909ea 0x9b250fc94f05dd 0x13ca510c19904fa) (w 0x592349c69310c2 0x2186145826d043a 0x1222511c21504d9 0x1c32512c2cd08c6)) (q (w 0x8c43564a278212 0x136416689d09453 0x28ae2ae886693a3 0x1af2516c2310d99) (w 0x8c43614a2f8462 0x28ce4d885589463 0x1992310c621071d 0xd9435646658d16))) (q (q (w 0xa1451182928d17 0x27261b989c88d5b 0x514511c02b073d 0x142c51bc0e7146b) (w 0x8c41b288389473 0x28f6143826c9477 0x1fea51fc5371379 0x42409f489d913a)) (q (w 0xbd446e85f29483 0x290e15787e491bb 0x2421a7c34f1035 0x13431d40918062) (w 0x70e0bc81c28c77 0x1502125c17b0495 0x12ec2744541897e 0xb8e15082e289d3))))) (q (q (q (q (w 0xb12161c29f0585 0x5e40e042c5853e 0x71e0bc81c68383 0x13aa0e2c1790389) (w 0x12e426a44eb8976 0x6560bb819489ab 0x14b20cbc177032d 0x146c2bc481b8a3a)) (q (w 0x275625d89d48af3 0x6aa269c4b109a5 0x5c40d741ab82e2 0x6b60b881ac835f) (w 0xb5a15cc2970571 0x12d423242d78532 0x6460b7819088cb 0x26722e2c1190b89))) (q (q (w 0x142c4f1499d8a3a 0xcde215833693c7 0x27624efc23113bd 0x5bc2d049d98966) (w 0x15b62b680048b43 0x122b2c5650009 0x15fc05d40058ad6 0x15ae2dd81ee8177)) (q (w 0x7ba2bfc5bd03dd 0x171c0ff41ef8b82 0x84e2e4821283ff 0xbd213dc5e704f5) (w 0x182417a45bb8c0e 0x170630682f48b7b 0xbd22e3c60f05e9 0x184c18c42f58c22)))) (q (q (q (w 0x172630a833c8633 0xfba19ec6170679 0x193c23243ef8c62 0x181e32984648bcf) (w 0x1412232c65108c9 0x1a1c28246098d06 0x141634285048c1b 0x172205dc6a10175)) (q (w 0x1a841f745c98d42 0x9ee34a827a87df 0x7fa304c6950c11 0x19f410941ff8cfa) (w 0xcf633e833c8427 0xc622c6c64b0b19 0x1a342fb43198c96 0x15ae346856a8bef))) (q (q (w 0x168a2ddc68d0b75 0x1a3c2b245a38d1e 0x15fe347857e8acb 0x16922dec68f0b79) (w 0x1a242d545a58d12 0x17ce34485f28b57 0x122f3c6890bcd 0x19cc0f740058ce6)) (q (w 0x170633985c083df 0x16722c9c63f0b25 0x18fc31c459d8c7e 0x15b631f856c8c1f) (w 0x16522e3c63f0b8d 0x17b42cf45958bda 0x17b63d480188b3f 0x6217fc2ff0031)))))) (q (q (q (q (q (w 0xa7c00c42a38546 0x184638f8018853f 0x62309c7a70031 0xa8400c4295852a) (w 0xa9615280188543 0x6217cc2f90031 0x1d3c00c4305860a 0x185e3cf80188c2b)) (q (w 0x62318c7930031 0x1e5c00c46398f62 0x192e3be80188c7f 0x62327c7a30031) (w 0x1e6c00c46518dba 0x19ce3b380188ca7 0xc2200cc6bb0031 0x1c8c1844017802e))) (q (q (w 0x3600683088cfb 0x19f2009c0130611 0x1cfc2f643098e7e 0x31e0bd80c68bdb) (w 0x184a308c16d0c21 0x1c8414a46138e7a 0xa960be82a4852b 0x1192303c1750c0d)) (q (w 0x5d42f3446582ea 0x185638986148bcf 0x18c230bc7330c2d 0x1d1c31c46318e4e) (w 0x18fe395863e8c73 0x193a325c71b0c95 0x1b4c328464f8e6e 0x194e39786528ca3)))) (q (q (q (w 0x62339c7170ce5 0x248413640198d66 0x1a0e0c389a08cfb 0x22fa342c4c108f9) (w 0x614343c2430482 0x1eb2344c25704a2 0x1fc40068013002e 0x434081829e8d1b)) (q (w 0x19644cf824e8d1f 0x151c34e86970af6 0x126a34ac1870986 0x982350c1b70a42) (w 0x1dc2359c6ab0bca 0xb3c2b346bb859a 0x1b761d783b306f6 0xa7a38fc4d90ee1))) (q (q (w 0x40c33947238702 0x229c27b473f821a 0x175432d846c8e9f 0x1a5412784f90ecf) (w 0x1a5427e84c3030e 0x1df626b85548d2b 0x24c23c9c0eb0789 0xdd445e4797858e)) (q (w 0xd84179479b86ee 0x1e8e4ac83908f3f 0x249c17947a7826a 0x1ec620e83c88f53) (w 0x21b4426888704a1 0x146c1e6852e910f 0x67c0d288be917b 0x248611c81f4917f))))) (q (q (q (q (w 0x220a493c0ed0acd 0xd7c17a48838842 0x2e40a4495986b2 0x52626284f08173) (w 0x26860b8816f03a9 0x1b2a522c58f0cfd 0x291e3a187f11242 0x3fe07f80050b05)) (q (w 0x19be2e3866f09a5 0x3b4524c24704c1 0x293614382709497 0x10842254a4f823a) (w 0x68c2444a5187fa 0x295603881da94a7 0x295e21d84390d19 0xbca52cc46313d1))) (q (q (w 0x98a52dc071055e 0xd7c2274a5d8342 0x5d4236873094bf 0x3c44934a6182de) (w 0x233606688cc924f 0x1ebc531c4c308d5 0x299614b829d0f3a 0x12c425b85470fe5)) (q (w 0x29a629b88c294cf 0x1522535c4b70a89 0x130c47b4a6d8a76 0x29c6416885294df) (w 0x29ce08a811b0f59 0x15524e2c11f1389 0x156253ac205040e 0x27fa53bc205040e)))) (q (q (q (w 0x140424449ff8516 0x29ae2588a6a94f3 0x29ee0b8816f03ad 0xad626782b50cad) (w 0x154a53ec46308d5 0x29ea53fc4b70966 0x14fc2ab4a7b80e2 0x2a0e1be83a09503)) (q (w 0x151a542c4d10a8d 0xd541784937926e 0x134446f8a84950f 0x5c009861689a3) (w 0x163409748df801a 0x2a2607583c0950b 0x3ac163841d0781 0x12c425a846a9517))) (q (q (w 0x2a3e29f8554951b 0x18fa0abc1570161 0x1f2c00b800d0026 0x2a4e45882f29523) (w 0x27141e14a95889a 0x22cc22749c58a46 0x2a5e1ba838a9167 0x295e5398a570781)) (q (w 0x2a662c5894b05e5 0x11aa54dc2b305dd 0x22c0584a9d9126 0xe7c19082c4953f) (w 0xa9c1774321873a 0x212e425838a9543 0x171a551c00d0589 0x182a552c4270842))))))) (q (q (q (q (q (q (w 0xe72553c4270842 0x1e4a554c37d079a 0x25740994793858e 0xcfc1b6495d83b2) (w 0x2ab613a844c9557 0x10143c74aaf826a 0x2a4e54984489563 0x195e20284c30cad)) (q (w 0x1512559c80308d5 0x87c0e04ab58a72 0xe4255bc49b092a 0x22444f14ab9909e) (w 0xe321dec259077a 0xa8a4f1c44b109e 0x21042a94abb870a 0x25c0584abd8896))) (q (q (w 0x2b0604980aa957f 0x15da561c8410ff5 0x17c0994ac5880a 0xaac267846a958f) (w 0x2b2616383be899f 0x15b449381a904c5 0xbaa565c5c30b7e 0x9ba566c299052e)) (q (w 0xf542974acf8362 0x59c4854ad18a36 0x2b56075826c95a7 0x2b5e26c85371065) (w 0x5840af82210141 0x136429b80c88143 0x40408386148193 0x2b6e354855895b3)))) (q (q (q (w 0x13d2503ca070a8d 0x44409f4add8cf6 0x2b861668a1c95bf 0x266a571c04b05c5) (w 0xac30a499b8092 0x190440583ae95cb 0x2ba627d83ae95cf 0x712575c1110785)) (q (w 0x124e02a821f0926 0x2bb607180790289 0x2bbe08888850789 0x2bc61e1834705c5) (w 0x2bce28d8385078a 0x1cc57ac1070285 0x136c165848295ef 0x13d449d844e89b7))) (q (q (w 0x4fc023814495f3 0x2bf6015814495f7 0x112247cc8f90a99 0xdc43d84aff8c82) (w 0x125406184968f63 0x13643168ada9603 0x13e42444adb8ff2 0x18ac40a86670a92)) (q (w 0x10141b987f90c4e 0x119c23b4b03859a 0x2c1e2608b058942 0xf1250cc2231431) (w 0x6fc4db4b0986fa 0x2c3616683b29617 0x2422587c0510389 0x119c5804b119242))))) (q (q (q (q (w 0x14b2589c5190942 0x2c5e28c8b158942 0x15ba58cc4df0aa5 0xbd436e80ef01e6) (w 0xcdc2e44b1b8c16 0x20b440584df0592 0x17264248482866f 0x118c5314b1d8766)) (q (w 0x2c7e424848894c7 0x26bc2c0c58109e1 0xabc4394b2189b2 0x130c4194b2388c6) (w 0x2c9e0368ae0964b 0x26a2594c06d1419 0xbc24d4c80b1102 0x22bc3524b2b8bf6))) (q (q (w 0x2cbe4d88554965b 0x2742598c9f1071d 0x47c5844b3386e6 0x2cde231846c966b) (w 0x132447e88170a99 0xfac1c64b39880e 0x5cc12f43eb87ce 0x3d41d84b3b82e2)) (q (w 0x2cfe11f8250967b 0x2a161288a850bad 0xe725a0c55d08b1 0x12225a1c39b006a) (w 0x4ba5a2c5e10cce 0x1f445047a38f46 0xa5c14c8928968f 0x2c4a5a5c94b1693)))) (q (q (q (w 0xf745a04b4d89ae 0x2d460478150969f 0xa525a9c05905dd 0x5925aac017001a) (w 0x1a025abc45d068a 0x147c1e24b598a6e 0xa7414c8a5296b7 0x2d761b4845c94a7)) (q (w 0xf125afc57b0cbd 0x4fa5b0c3c3068e 0xf341e14b6387ba 0x2acc3134b658a36) (w 0x1a042e7825096cf 0x1fe03f813a96d3 0x76a5b5c5190a55 0x294c3a64b6d8b62))) (q (q (w 0x14dc2a44a538f42 0x2dc62ae852e96df 0x240c5664b7387ba 0x14ca5bac4830cd2) (w 0x120a5bbc3dd0aba 0x9f41494b799362 0x26ba5bec22916f7 0xa7414c84d916f2)) (q (w 0x240c48d4b798a6e 0x8fc3044b7f8cd2 0x2e0e316860c9703 0x18325b5c4a116d5) (w 0x14dc14e829b047e 0x2e1620983a28c1b 0xf0a5c3c57b04a5 0x50a5c4c3bf00a6)))))) (q (q (q (q (q (w 0xb6c1e04b8b8096 0x2e3628d852c85b7 0x146c1be83cd1711 0x2e462028b6e971f) (w 0x18325c9c8790d36 0xa6c06c838f10f2 0x146c4c6460d852e 0x2e5628d8530931b)) (q (w 0xf125cbc11b0791 0x20142784b9980a2 0x2d2c444480588d6 0x2226212829b0532) (w 0x2036177880d1679 0xe3a5a5c5190a5d 0x2e6e14b829b01b2 0x1e745a4894111d1))) (q (q (w 0xa5c25284a10e9a 0x250453248e9853a 0x2d2614b829905d6 0x27a614e829913d1) (w 0x1eba5cec06d0265 0x2e7e21289af0a6e 0x2e225d0c07703c9 0x5825d1c5070a1e)) (q (w 0x2e6c3b24ba581d6 0xe041ce4b9b8f22 0x2d560098b54974f 0x2ea60f0821b0525) (w 0x2d525d5c4370df5 0x43c16d4b558f4a 0x2eb621886fa85b7 0x1eac20b855d08bd)))) (q (q (q (w 0x2eb45d58b54975f 0xfe25aacbaf08ba 0x15745aa43f9881e 0x12942984b558f56) (w 0xa7414c8b749757 0x2eb63d08b7589b2 0xd4c3d5852f0a32 0x2d563d5855d16aa)) (q (w 0x2cf4313884d1735 0xf443ca82990536 0xf5c1ee86db0ef6 0x29925aac7ab16aa) (w 0x154c3d084d71626 0x18b440186a9173e 0xa6c14c83ad0c4e 0x14dc5aa8799084a))) (q (q (w 0x12845294b9b8f5e 0x200c4408a65094e 0x294e56685fd0bf6 0xf5436d860d0ec9) (w 0x294c2bc85310f22 0x2e6c3ca851b0ef6 0x1ebc5aa879906c2 0x1dee42185588c1b)) (q (w 0x2c4a529c0e51551 0xac162477d8efa 0x2d5617183be959b 0x1eaa5cdc1b903c5) (w 0xe0c1e1460d8c1a 0x2ebe0db81e2973f 0xb8a5d8c51d0a61 0xf141e183471716))))) (q (q (q (q (w 0x33409d4b8b8222 0x2ed629182769767 0x18225dbc3db0a5d 0x154171424d849a) (w 0xf141a3848f1773 0x9c428a85310786 0x1e841b08b749777 0x148c298876511d2)) (q (w 0x1e543d583d50c1a 0xf7451548899112 0x1834444879911d3 0x145413848898f56) (w 0x2ef60db827296eb 0x50601580350281 0x148c024804b15dd 0x2efe17d843e95df))) (q (q (w 0x2aea5e0c82704c5 0x147c1e083c305be 0x37407186309577 0x105c04681589787) (w 0x86610c84ea978b 0x9ba5e3c23503e9 0xa044314bc98a42 0xf5c2954bcb84fe)) (q (w 0x2f3e01b8194979b 0x120c244820d0355 0x2f4e23386a097a3 0x2f56178812b0899) (w 0x2f5e06980db0add 0x19425ecc4051271 0x1bac0068013002e 0x3d4413826097b7)))) (q (q (q (w 0x9425eec80b1022 0x128c5e946878d0e 0x3e452e819097a7 0x170c2df856d0b4a) (w 0x93c0fe854c8b4b 0x18422a6c81510da 0x2f7e09f89f701ba 0x2f7c0808aed0c21)) (q (w 0x1a0457f4af795ee 0xd841b98425080a 0xf541ed87290e4a 0x2bfe29b817502e6) (w 0x1c442da823103a5 0x1844131807d0bc2 0x42408086b10e32 0x16402386f115ee))) (q (q (w 0x5c409f814501d6 0x1d1457f816f02e6 0xbca0e9c55d0e5a 0x3340e946b1920a) (w 0x18961b9862495ef 0x2b3a57fc5770e61 0xb342444acf850a 0x11b25efc17502e2)) (q (w 0x224c2a24be18986 0x224e39884c314c2 0x1cd25f1c1110789 0x4243784be5940a) (w 0x27760dd89dc8de3 0x4d242cc859075d 0x2bbc0a14be780d6 0x2fae075814297d3))))))))) (q (q (q (q (q (q (q (q (w 0x1c42478c8f1075d 0x28cc2424bed94f6 0x229e45384f49467 0x26825f7c5df0aa9) (w 0x129c57f4bf18b62 0x182257fc40502de 0x2fce0ba817306e6 0x50a5fac5b514f5)) (q (w 0x9f407582930a52 0x5cc0b88b3b04c6 0x19a4481892a9677 0x1cd25fbcbdf059a) (w 0x2fe62a989af169a 0x28160ba81711409 0x2fee29b84250aa5 0x2fca5fec07d0289))) (q (q (w 0xc8c26a4bf38a6e 0x2982191c47908f6 0x25ca530c7310986 0x300624b8bff8692) (w 0x300e08680770275 0x9cc03e82490c21 0x14840db8c030276 0x11244208bf88c23)) (q (w 0x135c2784c059126 0x21b40b7824e980f 0x2982604c1730e2a 0x8a44d04c0b894e) (w 0x303626b8bfa9343 0x1cd2607c31f08ed 0xe72502c519140a 0x1a041fd8c1186e2)))) (q (q (q (w 0x195407285371126 0x2f7c39a84a114c2 0x5d40b98a0512ae 0x1d041ed8c090cc6) (w 0x3d45e04c138e4a 0x101c2e085eb0506 0x30143fd84df07fe 0x5c429b842517f6)) (q (w 0x1ce438e81ed03d2 0x1b4435186270bba 0xf5c39683611826 0x30243318a050a62) (w 0x2fb20f4c7250e82 0x7a45ef8735094a 0x198c2d88c130da2 0x224a0f4c7411812))) (q (q (w 0x1a8c29b842517f2 0x1cb40f6c1e9080a 0x1c760f48bf316ee 0x2faa39ccbf303d1) (w 0x1c440eb826300b2 0x198c5ef8735094a 0x5cc0b887390b62 0x1ce61ee871d02de)) (q (w 0x1642dc89a11675 0x1cd45ef8bf70cd6 0x2bfc39887110942 0x1c7439c872d158a) (w 0x1c763a081e902de 0x7a438e8bf30bb9 0x5bc0b989928e3b 0x1bc438c47398e2a))))) (q (q (q (q (w 0x109458146f18e3a 0x18445b187350e5a 0x5c439c80cd0de2 0x7a438e87190e82) (w 0x129c51f87308c23 0x1844202872d16ee 0x18460f4874102de 0x5cc29b860903d9)) (q (w 0x7a43a0837302ea 0x8a43048bf083db 0x1cb42ae89eb0a6e 0x1cec0b6817303da) (w 0x1d040f4837302ea 0x1844388871d0e32 0x7b61ee853282db 0x2d6438a85cf12dd))) (q (q (w 0x1b441b9817502e6 0x93a0b6c1e902da 0x128c60041e98af6 0x6dc2908bd308ce) (w 0x1bc62018a5e8c23 0x175238cc4250891 0x2bdc368471d97ea 0x5bc0b9896f04a6)) (q (w 0x143c1d047398e2a 0x5b60b687448a1f 0x182239dc34108bd 0x14844ee48938a7a) (w 0x268653d86d09327 0x27760b68b8d0e51 0x29ea4b7c96f0e29 0x1cb41b080710d62)))) (q (q (q (w 0xe7c1ce82a7082a 0x1ca41e6837d019a 0x5bc0b9825302da 0x1ca20b7c71d0e2a) (w 0x1d120b9c16d0af2 0x198c40186b19816 0x129439a84d9090a 0x5c40b7871102e6)) (q (w 0x12845f2416f82ea 0x1754440865b14c2 0x5ce0ba81710b9e 0x1ca456880e503a5) (w 0x5be0b786d102da 0x2f920e9c4050ad1 0x3641c882a7160a 0x1cc429883d50da2))) (q (q (w 0x10142a284c10986 0x15743a2872d0a6e 0x5d40b886b113ba 0x1c940b687290a36) (w 0x173c440871502de 0x175c43c85d50cb6 0x26820b8c57b0d3a 0x16d40b6872907aa)) (q (w 0x5c60b887110baa 0x5c40b68b950e51 0x5c40b9874482e3 0x5bc39c872482e3) (w 0x2b44394417382e2 0x1b420b6c17302da 0x5bc392816d12de 0xdc161416d82e2)))))) (q (q (q (q (q (w 0x5c62a0851682df 0x26ba063c0c7029e 0xfec5a141739362 0x5b60b6874082eb) (w 0x1192358c8890db5 0xa742f34465853a 0x181e14e86068bcf 0x2d92368c32909a9)) (q (w 0x146458046db86fa 0x1c562918b348e23 0x2bca15ac4090569 0x12c4337400f801e) (w 0xd601a8afc8cdf 0x21da38ec2351751 0x7dc26847258a42 0xcde215833689a3))) (q (q (w 0x2160428007010d 0x21e24c85090939 0xcda24cc42515b5 0x2f44e1433786ae) (w 0xff420182f4893b 0x1cb603888ba8e53 0x7a2126c24d071d 0xb9c2374731847e)) (q (w 0x12240eb87310cbe 0x1a0239ac4630346 0x96c2b787398c0e 0x1fec16782cd01ee) (w 0x202c41683ad075e 0x96e0b682590c1a 0xac412d86910a91 0xe2a12dc373055e)))) (q (q (q (w 0x96e1b9825b0bde 0xe2a2f7c18f04a5 0x1d061b982af1372 0x1d160d2805d03ad) (w 0x21de408880b1781 0x243c1c78bd70e51 0x3bc1d8488982da 0x11ba45dc2cd06f6)) (q (w 0x1ff24b7c25316be 0x7824d0c12f1046 0x239424249c3894e 0x2776103820511cb) (w 0x23e61b084c311f1 0x120a502c0770545 0x297e2318a3f859a 0x237a530c0f50261))) (q (q (w 0x3bc1d748df8fc2 0x2b6e16683b094f7 0x13fc15584c508d5 0x3dc123826295e7) (w 0x102418a838a95ef 0x6257ec815109a 0x1b24009800d002e 0x1cee39d845895ff)) (q (w 0x1014224883f0ff9 0x80c10684f4907f 0x2c0627d8b18841b 0x19ba581c8030d05) (w 0x2c6627884f503f6 0x7d2421c843135d 0x57e0b0815f0442 0x98412f803f01f9))))) (q (q (q (q (w 0x11c02583c081fb 0x14f421485528443 0x10a42158862966b 0x9044034b3b82da) (w 0xdac1b4800c96b3 0x2e3628883a096cb 0x2e56226830f0895 0x27624f2c16d13c9)) (q (w 0x5b434449d982da 0x22fe0b688be8d13 0x122b0c16d0ac1 0x5b42b2400582da) (w 0x1e6e0b6879a8acb 0x159a2b7c16d0add 0x5b42b6456782da 0x170e0b685c28adb))) (q (q (w 0x16fa19dc16d0675 0x5b42b545bf82da 0x15fe0b6857e8ad7 0x1b720f7c16d03dd) (w 0x5b407f46dd82da 0x218e0b6886281ff 0x2b2a493c16d124d 0x5b458d4acb82da)) (q (w 0x2ea60b68bca9637 0x2f5a343c16d0d0d 0x5b42d24bc182da 0x16962538bb082db) (w 0x2f2e37683cf0f99 0x2f2c1e683db0dc1 0x2f5e06e87ac9797 0x2f7e25284a70fb9)))) (q (q (q (w 0x2ec429885190f0d 0x1ecc1ea86de97cb 0x37407187ac97d7 0x15b42d681ac97db) (w 0x2fce168848897e3 0x9ca5f5cbcb17d5 0x61c3a94bf5903a 0x16ac0d54bf78f8a)) (q (w 0x2fe61b084f48357 0x194a4d0c0f51341 0x1f5c00b800d0026 0x302640a8548980b) (w 0x14dc5fd8c0b8d46 0x30562b782f49827 0x305e1aa82c905d5 0x13941408bef11cd))) (q (q (w 0x61c1294bef834e 0x79401481e09833 0x24960bc89249837 0x4f24ebc9d708d5) (w 0x102a60ec10f0442 0x3ea60fc5bb0c66 0xb7c24d40fb8aca 0x7d2610c51f0372)) (q (w 0x3052611c26d0362 0xd41614c258552 0x2ef62908bbc806b 0x263a562c1871589) (w 0x3d41304c278332 0xa1c3854c29847e 0x1794614878b1857 0x1f82616c27d0c46))))))) (q (q (q (q (q (q (w 0xe3c15382af160a 0xf745ed80d9185a 0x12e4183830305fa 0x5bc23c4c2d86e6) (w 0x12f425c82fd08ee 0x30be20a845882df 0x76a618c04b12e5 0x15424a4c33830e)) (q (w 0x30d625e84bb092e 0x127a5cbc2df172d 0x18943de4c3792e6 0x109412d4c3987b6) (w 0x2f40a24c3b8a6e 0x176c0ec4c3d8286 0x40c08685ec8bb7 0x31060d188e6987f))) (q (q (w 0x30143e583730931 0xf6c1ee83d50f7a 0x9f4183830305fa 0x311626c8bf89887) (w 0x20b4410c5371041 0x312608e870a988f 0x3640984c4b9522 0x30fc1258516989b)) (q (w 0x50c01a80e7072a 0x14943758145187a 0x11f43f889a50a52 0x7640bf805908f2) (w 0x12e417e84bf03aa 0x30fa1cac75d097a 0x1bac0a2803501ce 0xbf425580710a52)))) (q (q (q (w 0x2f6a01ac0590eba 0x11e401b8c3f00e2 0xc1c18182fd006a 0x9b424084bd0972) (w 0x6643ae81a30f16 0x5140198c3e806b 0x12ac03885290dd6 0x16401a847708fa)) (q (w 0x9b424084bd0972 0x6643ae81a30f16 0x20e42128c4a806b 0x1fd4602836109b2) (w 0xbf411484ab0aba 0x30fe24083070606 0x11e2625c58f0261 0xd40ed817f187e))) (q (q (w 0x6640d1878b04da 0x12f425c8229072a 0xd63ae87e1051a 0x1fc42ae8c451809) (w 0x8a401a85b90cfe 0xd6183830305fa 0x2d521cac57902dd 0x2d5628d8b8f06fa)) (q (w 0x1f2c21283611071 0x19da61fc229117a 0x1ef42028bf91812 0x302629b8229187e) (w 0x302261fc4cb10c5 0x302626c87f1006a 0x136424586611349 0x16146268774988b))))) (q (q (q (q (w 0x66413680eb1352 0x1ef45ed8071188a 0x147429789b307ba 0x1f2c16689e50f16) (w 0x8a460487d710ca 0x12bc183830305fa 0xd43ae828d0f4a 0xd63fa84d90fe2)) (q (w 0x236a604c2c714b1 0x31160c385b110da 0x2c3e1378b0f04e1 0x31143c5824f047a) (w 0xa340f985b110da 0xc1c548851b0902 0x61c3f882fd0606 0x9b2627c0350eba))) (q (q (w 0x6640d1878b1892 0x8a40c38c4f03aa 0x2a443ae8035051a 0x1dd417e8303060e) (w 0x130c21280c89893 0xc0c17e855d180a 0x313e29787f5060e 0x31462ea85b514a9)) (q (w 0x3ac61c8bdb049e 0x61c183830305fa 0x6644f087f49873 0x8f46278c3904da) (w 0x8a43f8851d161e 0x3124240828d03e6 0xa3601a875d0eea 0x1e2c0d18c4503a9)))) (q (q (q (w 0x8a43ba8187051a 0xbaa01ac75d006a 0xa9c3e581d5859a 0x12e42538477072a) (w 0x29a446f428d897a 0x19e440a88af051a 0xbf41b284f50cee 0x2bfc26c83070606)) (q (w 0x1fc417e83070606 0x1fd401a823b0452 0x76c0c38774806b 0x16c440a8a6893c3) (w 0x237c11489e10fea 0xc0c17e83070942 0x1fa4252875d00e2 0x227c12749e1806a))) (q (q (w 0x2bfe0c3823f03b6 0x1f5c2ae83d10a65 0x125461a871112e6 0x12f418184bb13c2) (w 0x278601a87e90a32 0xeca587c0f510ed 0x27843f84c3581ea 0xbf4181830717b6)) (q (w 0x30e60bf847893c3 0x31265bb87111809 0x512627c3dd0a5d 0xf6c07283a3159a) (w 0x20641fd84050f7a 0xc1c46f84c30a6e 0x1fd4566c30305fa 0x2dcc6028361084a)))))) (q (q (q (q (q (w 0x1fc428c8c490942 0xc1c18182fd0976 0x278401a87e9097a 0x1c2c085895098a7) (w 0x2b34504841d080a 0x130c29b8c0506c2 0x128446f87f516e6 0x12f425d82291892)) (q (w 0xc1c548851f13c2 0xd43f482fd0606 0x11da01acc530fe2 0x12e44a8c479179e) (w 0xdec30444b9897a 0x2826071813a93c3 0x3052566c0f7075d 0x2dc18783e70662))) (q (q (w 0xe2c1d683b105d6 0x12bc1b982af071e 0xf444b940b78f4a 0x221644283c296e7) (w 0x1fd25e7c11d04d9 0x29e412f4c53880a 0x1aaa53cc5e51102 0x9f456a41e983d2)) (q (w 0x70c02a871495ab 0x1545cc41c3838a 0x70e1e681c29733 0x1dd425c86950fc1) (w 0x310c14944b98eba 0xc0c17e8c490fd2 0x12ec01a84bd060e 0x22ac5864c498a66)))) (q (q (q (w 0x109407a8bfb0d4a 0x14b428d87cb09b2 0x12ec25e87110fd2 0x2c3662486eb0fea) (w 0xabc4d4865508d5 0xb3426c84c308c6 0x23040b787e90fc2 0xf5c3de83d10f96)) (q (w 0xf443e580f50a66 0x1bac3fa8b0d0fae 0x1e2a0b7c5331892 0x304a0b7c16f1036) (w 0x12ec38887e909b2 0x15743eb8405097a 0xa32586c16f0fea 0xbf45a382c506c2))) (q (q (w 0x142c072839f0972 0x1ef4457895707b6 0x1f2c5fd8b0d0d4a 0x1fa426c87f5131a) (w 0x12ec2ae87d70e22 0xa36375816f097a 0xeca17ec3611065 0x19241b082cd17aa)) (q (w 0x1a9445588af0d52 0x10943fa84d917f6 0x12ec38887e9051a 0x5bc2ae87d7097a) (w 0xd8459287e0851b 0x1fa426c8537072a 0x101425e84bb0e22 0x15743eb85790f7a))))) (q (q (q (q (w 0xa343e5816f0fea 0x13e44408a3e82df 0xd8422688430c82 0x16b2146c42509b2) (w 0x12e65e883958ada 0x12943ae86950ee9 0xe6a25dc7f502de 0xd84590498d858a)) (q (w 0x2c3629b84250986 0x130c592c36115ad 0xf343de8c5317a3 0x1fd42978b0d0f96) (w 0x12125eac4bb0fd2 0x200c3328b370396 0x10745aa87bc8397 0xd845e88b21080a))) (q (q (w 0x130c29b87e90606 0x2f542948b0d0f96 0x1fd40b784bb0fd2 0xa4c61687748977) (w 0x14bc43287cb006a 0x2c362ae89b30f7a 0x202c4818879016d 0x195432e806700be)) (q (w 0xb34261846b13ae 0xabc58687e908c6 0x14bc3e583dd0dd6 0x26cc3de87f510ca) (w 0x2de25d87d70aba 0xa4a25dc2cd14b1 0xd5c5d44b0d806a 0x13cc4108b3503ee)))) (q (q (q (w 0x1a9c2678b3709e2 0x220433388030cea 0x130c26c8a5f0cc6 0x1fa43c587cb08c6) (w 0x2dc28c851d0a36 0x2de3fa87a5095e 0x22bc62189310dd5 0x13645fd86a50526)) (q (w 0x129c3ae8035059a 0x1f8429784a10fd2 0x12be3fa816f016e 0x314c3bac5d30ee9) (w 0x2b441e686eb0f7a 0x14bc3fa84af0f96 0x68c07a8b32895f 0x1e2c6158b0c8f4b))) (q (q (w 0x1ef43e586eb0f4a 0x1f5c4d9886507ba 0x129c3ae852f095e 0x2dc3f084a10fd2) (w 0x2dec41044af82de 0x122c3d2c6670d4e 0x1f2c26c81a3059a 0x12bc28e851b0f16)) (q (w 0x129c3ae87f5006a 0x2dc3f084a10fd2 0x13fc51f403582de 0x1a9445586650ff2) (w 0x98a257c42517f6 0x1e4e0d1848b0f26 0x1e4c3c58287179d 0x1aac35285e50cca)))))))) (q (q (q (q (q (q (q (w 0x107421f823d135e 0xdf40e18b550a2e 0xc1c18181f3097e 0x1494253875d097a) (w 0x12bc3e585370a52 0xd42ae87d709b2 0x2dc3f084a10fd2 0x20e20e1c16f0fea)) (q (w 0x884364841d0462 0x3c4fb85ed00e6 0x129c3ae810b0286 0x12bc3e583610a52) (w 0xd42ae87d709b2 0x2dc3f084a10fd2 0x1baa05bc16f0fea 0x101438580b70eea))) (q (q (w 0x15743eb81c30f7a 0x1c6201ac7f5006a 0x39409f40b786c2 0x209441386b282df) (w 0x1514488890e8387 0xc0e45689ae83e7 0xc1e08589f71575 0x1a9427f8665147d)) (q (w 0xb3426c89af0606 0x12fe0398142897b 0x93a2f6c2a713f1 0x13c17146b3830e) (w 0x118c0c38be08d93 0x1c2e157838e8dd7 0x30d23aec9270b7d 0x3b40974775884a)))) (q (q (q (w 0x1e4e0678c148f17 0x154a3dec241049d 0x221a3e5c42709c6 0x115a3ebc0d9055e) (w 0x2a5a3f0c4350796 0xeb23f4c2af0802 0x1fd616683790852 0x32a336c56b0cd9)) (q (w 0x32e1c082490226 0xd6c1798313089d 0x209e0cc826e904b 0x26922b1c1a30ac5) (w 0x137c27a48878412 0x1c417943318662 0x27e61b08448915b 0x2a5e2df81a10acd))) (q (q (w 0x112c22683ff12b1 0x3bc079856e961b 0x2cde03285669667 0x218c5bdc53b0a8d) (w 0x2f5627085be979f 0x13c25f0c537135d 0x982615c4f503f6 0x16a2616cba9124e)) (q (w 0xc3c2784c358afe 0xd43f84c438a8a 0x1fc661a81ac806b 0xe8a57ec37315f9) (w 0x3a444c4c358056 0x314e27c84849893 0x282262ac4d9135e 0x3e42b34a0980fa))))) (q (q (q (q (w 0x824108848498af 0x3f4002858298b3 0x3f61e7816e800b 0x4c22c1c0db0acd) (w 0x1c2a62dc05d01e6 0x1fa417a4c5d86e6 0x31861678c5f8ade 0x6ba631c84d0e15)) (q (w 0x31960eb81db0406 0x4c2633c06b03b5 0xdcc1c783b105ce 0xbd4167856e85cf) (w 0x14dc57e82f498d3 0x3052635c4290856 0x21aa636c2b10592 0x15c2510cc551442))) (q (q (w 0xd41388273050a 0x12dc25a86808ae3 0xcbc19a84f098df 0xcd429e82f498e3) (w 0x3ea19ac5590aae 0x2a02020c0410d62 0x6042d040fb84fe 0x181a2d0c187047e)) (q (w 0x15a540c56f18be 0x171c2324c5f8126 0x31d616482cd18e7 0x31de116822b0b7d) (w 0x31e620484010c15 0x71263dc4fd0a89 0xbc0ca4c7d809a 0x5ec0bc826e98ff)))) (q (q (q (w 0x68c2a787389903 0x122a2a7c26304c2 0x3dc52447398346 0x7d601a81f49493) (w 0x2362144c0350511 0xd433e48d9806a 0x242601a89088cfb 0x27aa462c0351189)) (q (w 0xd400649eb806a 0x248601a8920801b 0x5a009c0350025 0xd45514017806a) (w 0x2c4601a8b109547 0x2d925e3c035178d 0xd40af4b65806a 0x308e01a8c2282bf))) (q (q (w 0xbaa01ac0351249 0x9143404925861e 0x3e416783b09907 0x321e0808638990b) (w 0x9b2641c53b1905 0xabc5464c898232 0x323600b86389917 0x3400b80130c9d)) (q (w 0x20ee41d8ada991f 0x185202dc05b05e1 0x1b62648c00d002e 0x93a649c76301b2) (w 0x4c6464c9589fa 0x3643b64c8d801a 0x32542a44c978dc6 0x5400586fc9933)))))) (q (q (q (q (q (w 0x327626184709937 0x48e0bc812304e5 0x194a64fc0970155 0x7d2650c0dd01c6) (w 0x5340af428b8516 0x32460098c909947 0x6b2652c4dd09e9 0x2bdc52481ad8412)) (q (w 0x2ccc19782f49493 0x35c2268a51172a 0xcbe14c84250252 0x9ba528c1b71791) (w 0x14840db86a10a26 0x41c09d4af7850e 0x4046514b9580ee 0x32a614281f4994f))) (q (q (w 0x15ba612c2b11849 0x1552068c0d101ae 0x5465340d789c2 0x224e30388929957) (w 0x13ca0fec1fd049d 0x159c63c4cad89c2 0xe2c657c0d301b6 0x28f464d4cb1871e)) (q (w 0x224a64dc01102f2 0xac41578c250ade 0x32ce5e389ea9127 0x32d608c81130f59) (w 0x212656d88491449 0x1294600cc010935 0x32e64ea8496996f 0x1cfe1ee8b470e7d)))) (q (q (q (w 0x130c2318b6715b5 0x11fc368803896cf 0x32f608486f69977 0x19243fe832f0759) (w 0xa4a197c3730c5a 0x1bdc2ae8287178e 0x2d8a65fc4250eda 0x9f424c473f8e7e)) (q (w 0x9245de82710ee2 0x32f409d807d0ce6 0xdcc601873f0eda 0x157465944998a3a) (w 0x1a6c5c887788e7f 0x1b5c39f876d065e 0x1ddc0668cbf0932 0x26c4245432f8e2e))) (q (q (w 0x2e4626c88210933 0x27525decc3103c9 0x129440e86a10446 0x1474139851304da) (w 0x186e30d8a589807 0x1de42028b930719 0x1c5c1b9873f0eda 0x2302197c32f0eee)) (q (w 0x2d343b84b93894a 0x230a5a6c9af0aa6 0x1b43654cbd878e 0x40408387ac997f) (w 0xda41b5868c9983 0x2d4e4a58b529987 0x1a3258fcb1f1679 0x20ec4874cc5886e))))) (q (q (q (q (w 0x18b4173483b86e6 0x178c426858d198f 0x1f43d64cc98bba 0x2caa665cb950276) (w 0x27ba666c3370592 0x40432549ef89b2 0x2bd603b8af4999f 0x18e261dc4051875)) (q (w 0x1c12668c07d00ee 0x1a42669c6170202 0x186c1c74c47988e 0x13b4175461b859a) (w 0x335e427890e99ab 0x18b429b8b3d0ddd 0x296433186690c12 0xabc30d4cd988c6))) (q (q (w 0x8dc0f0461b86e6 0x6640f14cdb8366 0x12942ae88c099bb 0x1e1c26c84ae99bf) (w 0x32b2670c78f0f06 0x34417a4cad94ea 0x312e625862e99c7 0x12125d5c5191755)) (q (w 0x30fa672c4dd034e 0x15f45984c3f8992 0x1dc435d846313ae 0xf7448e876f06e6) (w 0x404339457d8eee 0xf745a38b63172a 0x5fc03b8b9a99cf 0x33406e86210ce6)))) (q (q (q (w 0x129437b8b4719ce 0x1db41ee84c30afa 0x24743b7877706e6 0xcbc3b186d71876) (w 0x12945b387708afb 0x1aec4ed8ada96cf 0x5fc66e4b9b8ee2 0x21261b986251092)) (q (w 0x33762078417002d 0x2d9c4248cdf0ee1 0x1de4197876301ea 0x2e6a424c3730eee) (w 0x1db4424805919be 0xcbc3b1857d01ea 0x1ddc3bc876f123a 0xcbc3b18c3b06e6))) (q (q (w 0x129c5bb457d8ef2 0x2d9e61d876c9093 0xcbc3b186d71092 0x15f63bb857d0ef2) (w 0x25cc0d984eb0929 0x2c9a424c519196e 0x242435b8b9b8452 0x15745c987711622)) (q (w 0x15f43bb87170dee 0x1de4197876316ce 0x15f64f8838a865f 0x15f443c84f9118d) (w 0x305a463c4c30716 0x1ada4f8c3370bf6 0xb3c4ed4b679622 0x2a6409949db990a))))))) (q (q (q (q (q (q (w 0x305e16188c49533 0x156a673c94b05e1 0x18ac31686670d52 0xb4c21584e3075a) (w 0x15f6157857c8ab7 0x1894313884d0499 0x118c157837315b6 0xb3c0698a80849b)) (q (w 0xec41c7846b18e2 0x202c42a86590cf6 0x63c34886970d32 0xabc4de88c3049a) (w 0xdcc26189910812 0xec46388c608c4b 0x200c40588790cee 0x34c06d86550cba))) (q (q (w 0x189427c8b3108d6 0xdcc15789910812 0x17c09846258986 0x26f60838c869323) (w 0x300a540c4d7010d 0xb4c58e4c03836e 0x33246144c618856 0x114c6534c8781ea)) (q (w 0x329e3a1813f1996 0x332e06680d90dda 0x202c2c6887905cd 0x2024173c5cf0bae) (w 0x33ae0db8cb699d3 0x11ea611c28b1845 0x41c6674ced8a12 0x33be2fe893c999f)))) (q (q (q (w 0x71a678c0591765 0x71e0f381e3042a 0x329a0f1c19904c5 0x1c3450485c517ae) (w 0x1c0a10ac7d9144e 0x308a2e2c1090aba 0x17142ae87030e5e 0x2ea42aa4215842a)) (q (w 0x1a4457e86a905c2 0x189c316842b0852 0x2b6c25e82cd1352 0x171629b837309b2) (w 0x6cc3f1819303bd 0x1fac14881f50c4a 0x49c358832f0b8a 0x330403e80eb0e86))) (q (q (w 0x9742aa4a278e1a 0x1864440882d0916 0x10a407b8c25071e 0x12f416685c50856) (w 0x2f5e29b837309b2 0x128c3f182af0c41 0xa440ef8ba102fe 0x1dc5eb87eb0372)) (q (w 0x329c06e87ad0076 0x1c345138a091996 0xcbc1b987d90f1a 0x188610a81270d62) (w 0x28260758625065d 0x64c513c4670645 0x1f4c2948a090fa2 0x49c35885c5168e))))) (q (q (q (q (w 0x41c080865301d6 0x18842ae87830e06 0x2d4c30f4ba1842a 0x30945eb8cb11766) (w 0x10ac21480f701f2 0xdcc25e82cd0b8a 0x2d4e29b81270d62 0x276c50688e11961)) (q (w 0xbdc42449db86e6 0xabc3e88467118a 0xd9466689db054e 0x1fc5ca80590d82) (w 0x49c35883a50276 0xcbc5a987d30e06 0x21265e381e480ff 0x1fc65081390372))) (q (q (w 0x2d4c3e9872f0a52 0x18845d0855d0f06 0x328203fc32f042a 0x1fc0a1813f00ee) (w 0x1fe3108ba10aba 0x27440cc829103bd 0x2eba09cc0eb06e6 0x64c09c87eb0946)) (q (w 0x32d43d58a090fc6 0xb344d48b2a8273 0x18443f5421589b2 0x1ec3658365042a) (w 0x282409c87e300b2 0x3ac1d28119196a 0x33a43c641398f56 0x1bb406c80eb0272)))) (q (q (q (w 0x4e603f870d065e 0x1846204840110c5 0x33a209cc55d0271 0x276e197862181b2) (w 0x2cc43e9846119d5 0xe9426182af049a 0x2cae3ec851d06e6 0x1f445cac4a70a61)) (q (w 0x3ac08c851d1656 0x27ec3e94b2b8fb2 0x28242e28ba18fa2 0xe241ef8b2b0f06) (w 0x14dc3ec8c97074a 0xcbc07587990e06 0x1c3209cc07f0272 0x276a504c7431846))) (q (q (w 0x1bb4504878d01ea 0xf7c5d049db8aba 0xe941c485c50c4a 0x1b8c07a87990fb2) (w 0x1cbc3818c230f06 0xcbc03f813913b6 0x1fc41a87f680ff 0x4e6221855e80ff)) (q (w 0x1fa463c2af118d 0x289c0e341398272 0xe1c3fc49db8326 0xd8441f438786c2) (w 0x308a41fc0eb084a 0x300c3834a099936 0xe1e2028373070e 0x14dc5fd84ed1265)))))) (q (q (q (q (q (w 0x190c224840506e6 0xe3430c884d105a 0x4e4504838689db 0x1fc41f842500fe) (w 0x20fe25389da870f 0x1904589882d1819 0x231c05b8ce10f0a 0x101422183731876)) (q (w 0x10141b984ec9267 0x13c41538b0689db 0x1fc499813893b7 0xf44444387870e) (w 0x1f944f8879f05d6 0x189c42683731486 0x22261b0862b1296 0x404668883f0c71))) (q (q (w 0xcbc444870f020e 0x1ac407587fd1422 0xe1c21286ef0272 0x13e42e4483f80fe) (w 0x172625e82cd0ff2 0x1fb4499c4d9084a 0x14fc3364a099806 0x154c0fd8a7709a6)) (q (w 0x135c2018bf909e2 0x1aa42348b13016e 0x18b4444867b0c82 0xd84212862b1016) (w 0x19b61b989330fda 0x1e7c226806302d1 0x187c426894b0c86 0x167c5e0856f071e)))) (q (q (q (w 0x100c1fe872918da 0xb241b086b106e6 0x2134449838a80c7 0xb2403184490c86) (w 0x1ff41d68c8501ee 0xdcc1b089330cda 0x1e3c11f84250d62 0xe1c41f8a0900c7)) (q (w 0x4e403f832f06e6 0xe2e21284ec870f 0x13b60b38367089d 0x1ff241fc0d90715) (w 0x1ebc075866d8cda 0x4e41c3883f084a 0x1c3a444c07f065e 0x20fc3a388891846))) (q (q (w 0x2226197807f070e 0x22243c780f50cd9 0xe1c41f87af084a 0x1fe09c807f065e) (w 0x93441d854308d5 0x189c4018463055e 0x1c3209cc37315b6 0x2f1c3a1824d9212)) (q (w 0x11221c3c07f0e86 0x33aa2a1c38d109e 0x3d4310466d8a3a 0x20ee253881a8c43) (w 0x275a427c4a50a65 0x562444cb3119e2 0x33545984893829e 0x1fb423182cd14be))))) (q (q (q (q (w 0x187c440894b1726 0x1f94521838f0c32 0x14b2504c3731076 0x10944e44a27894e) (w 0x1cdc39f49c981ea 0x2c1e28e8c4e94ef 0x2cae58386d30e7d 0x2cae595872f1965)) (q (w 0x1c1c5d0cbc71211 0x2ece5c98737175f 0x50c0668059143d 0x336250fc3dd16c6) (w 0x1b6411f82cd06e6 0xabc5958373143e 0x2ecc09c80eb059a 0x130c15788889657))) (q (q (w 0x4e40758b2b0dc6 0x2ecc2318373059a 0x4e61c3807f065e 0x4e4444c405118d) (w 0x2e4c53b413986e6 0x1e1c07a862494ef 0x4e43e987a114ee 0xe1c252832f00fe)) (q (w 0x118c2618b308c4b 0x29de06c8373055e 0x1c740cbcc1b032d 0x2f1c0fa82930436) (w 0x1c7628c8cb68437 0x440bc817d0e6e 0xe9453b86250436 0x4e4234838700fe)))) (q (q (q (w 0xcbc09c883f065e 0x86e399873e8273 0x2d4a312c83b0fa2 0x1b9453bc5c501d6) (w 0xcbc2538bdf0f0a 0x29dc3e94b2b8d62 0x13d253bcb7719c2 0x8a43458c6b0cee)) (q (w 0x24245888bd71782 0x1b3c25e85c501f2 0x1b4c36c86e709b2 0x1ac45958b9314ee) (w 0x1fc1c381390c4a 0x14ca2e2c537065e 0x1ccc6594625894e 0x2e4c6704a778f0a))) (q (q (w 0x110c61d8a771076 0x171409c838700fe 0x86c31087848b8b 0x2e6c35c421b8fa2) (w 0x1e1c37c8b111212 0x20ec5c986210e36 0x4e41c3807f0436 0x171441f832f0b8a)) (q (w 0x18b456d4139865e 0x12ec50f866901d6 0x1fb43f28a43059a 0xdcc5bb84a5094e) (w 0x18c3a38cb28437 0xcbc377821b0fb6 0x18e09c838700fe 0x15ec50488090f1d)))))))))) (q (q (q (q (q (w 0x252210dc0d90c46 0x8fc07a817f05ce 0x20ec296878f19da 0xe3c1538a43094e) (w 0xe1c03f83730436 0xcbc03180d90272 0x1fe1638a8080c7 0x4e6214853d0979)) (q (w 0x155a10dc5ff09e1 0xb544b543878d46 0x2754589453d8352 0x17161ee845c8aaf) (w 0x24ca2e4c4d90b91 0x220439a483b86e6 0x311412985cf1267 0x1682504c23f030e))) (q (q (w 0x3e429e45a1830a 0x61c15788568a7b 0x29de2bd8250943f 0x2a060d082cf12d5) (w 0x14b4460851d0f0d 0x230666b84488a5b 0x197c32a85b91265 0x24ce231818708da)) (q (w 0x2ada595c06f1255 0x59c48b4b3197fe 0x9d40b38be6922f 0x21ca5a9c1671216) (w 0x61c50f8b9b8a02 0x2f5e06c8c869767 0x8fc06c8373143d 0x161419d854e943f)))) (q (q (q (w 0x1c410781310302 0x163c0e681308a9f 0xb9c478862f041e 0xdcc07a823f0ffa) (w 0x312c3fe41cd81b2 0x1ff6405885a841f 0xb9c13f82810a9d 0x3d411f8bd71992)) (q (w 0x7360e680d906e6 0x732173c2971849 0x196c34141cd943e 0x153e311861f0af6) (w 0x3642128071041d 0x1a0e49f8130841f 0x23c242dc09b03e9 0x23d250fc0f90342))) (q (q (w 0x14424d48f58982 0x212643e884880a3 0x315243ec6430891 0x20b462a4bdf8d56) (w 0x4243564be79102 0x306e65c849a981b 0x3202612cb810ee5 0x24fc12b4c45850e)) (q (w 0x2d5e21b8b569897 0x51a5fac52117e9 0x66403f41478b22 0x1646145867c80ff) (w 0x4ca627c1090285 0x1c5984c5580ba 0x6be1ca81ae98d7 0x52a1cacb65153d))))) (q (q (q (q (w 0x184495414b87da 0xcdc26f89e687db 0x24143cf49e786ae 0x31b6046832a920b) (w 0x1eb2640c181049d 0x3e45404c8780e6 0x26c1128c369503 0x3945e1409f813e)) (q (w 0x30de0848cce9787 0x2d523cdc29b0f35 0x148c4424b55879a 0x48e0bd8122910b) (w 0x31d2183c435060d 0x12c461f429d853a 0x27e10e809e987f 0x277212dc53704b5))) (q (q (w 0xc52449dd834e 0x29261ab8ccc8007 0xcd239ac1870e69 0xf4c18343358532) (w 0xa7625a829c860f 0x298219aca7f0669 0xcfc24a4a6180e2 0xd740348c1494ff)) (q (w 0x326e21482e698eb 0x1cd644085b50e69 0x7d2650c4311989 0x1862145c28b142a) (w 0xbba50ac62314f2 0x161253cc2eb18ea 0x6141294c7592d2 0x54e0a9815c994f)))) (w 0x3d458f850112d5 0xb340d189ce963f 0x139f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,51509329287318229683920247373133037572),(6,119860593524869),(7,9187514495383337353363),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(26,15503532199),(32,2619680866042317520900),(40,74357498236005667501695111),(45,1477224662940393479),(49,92915846799445),(63,1044962114592628775),(66,92369178460297),(67,1071984270166769830),(72,13221625997),(79,74357461319992923332534415),(80,67102983763327300746215558),(91,193520556802135),(92,155037179535383),(93,124824616366432827151122451),(97,1121523314164293729),(99,9076816013241821159579),(100,563009333962194992),(101,117110270582931),(104,15089819494548301324294),(107,210014908694575),(125,210013029621815),(126,118211795427478),(127,25994340335139282386731012),(145,9076761955201610662040),(146,10920927384338698674214),(156,6912958551),(160,972885831676248197),(163,216057927393298),(164,1657385142790520909),(165,155037515333659),(168,8117549264022321381516),(169,855771350442352782),(171,8154397726069541183630),(175,999888188389671062),(182,28317776298909169624835092882556359134184931999748),(183,118761551241366),(184,1108009767778533554),(185,197370525311070),(186,972894631594336349),(200,10773348923201055662084),(202,11275640964),(203,8560316167684638425253),(213,14646958014196714102790),(214,10847144917140509089798),(215,252559717282696764445979361284),(224,819750800968704134),(225,14130629346659406372886),(226,1035923583082487942),(227,70126183859670450447646854),(229,8539926918379562255679575762018345),(230,32039744336092707045056537),(233,563003285439946772),(234,1477237308465479748),(241,1396207697397170198),(244,210560033898532),(246,1153058409375604889),(247,1806001728584532012),(249,37783433354955438108090450),(250,1425570),(254,1387168612171005997),(255,15680218877804174147596),(261,1396146124410445839),(262,202315508604967),(263,29319661241958691084902422),(265,128452426897000134244352014),(266,463918595743858696),(268,16040706225),(269,180877045629008),(272,999917878961578119),(293,12215279762),(294,140754132795554),(301,4612109407375734775863),(310,104465886920854),(314,2892057),(317,15385134030717125541914),(324,12819120287),(325,8191178616529963106449),(326,56631359103008),(330,80273342496835),(334,3689794720588882346055),(335,887298196832829572),(336,896305396087570564),(337,950348591616016516),(338,124804368744580),(346,1878069770868924493),(348,11953940565911115702276),(353,116561924366468),(354,125358017388676),(363,12027736550504854511622),(365,8191327264457945718919),(368,208915598884909),(369,126457663250566),(371,32039855016569794759639046),(374,27808430157955459302195208),(378,15053020595190753755202),(380,923326993851793540),(382,4612235518062315184220),(383,932334193106534532),(385,4501469476429635403846),(386,986377388634980484),(387,8523409190178344132761),(388,119860593524899),(394,14020088513049064480837),(396,129661279064764051601522700),(400,8412688192243149996164),(401,127558718603428),(407,761166616981053492),(408,202316515500080),(410,15054263590886797008958),(411,27716673615),(413,1842030525603495980),(414,128452427041132916653998094),(423,131401304367238),(451,228706606628926),(453,563003285574426644),(458,8302016714654820188293),(478,69521167678161807717236870),(480,999917878962077846),(483,3121521),(501,1531276106215890964),(502,1477234008789426183),(503,124826092304153396034289690),(507,67707742001203571594543246),(508,9224385468831423414426),(542,1540284404713799750),(562,222108194734179),(584,12950091770787864870978),(585,131404995559591),(588,1724939137335214118),(590,9076770979995400183955),(599,563010433473847383),(604,59485042142221567771490256506192969732),(605,196819494412375),(606,67077122277463),(607,972861642219069575),(615,1603350193599430733),(616,14021128846212858257453),(617,13429788191944442740780),(618,1941708),(621,196819494387791),(628,16040902862),(629,16040706222),(630,1585320401322582033),(642,1909593318791725106),(647,1130524467044843668),(662,1153058409374597174),(670,3800421137435417001991),(672,2056410),(673,29319919527918515348176916),(678,15385147558008279416877),(679,12581165902558564524052),(683,9187519006128716759137),(685,463918595878543422),(688,1751936540138848260),(689,10920936392636995239961),(690,1769950938648330244),(691,1787965337157812228),(692,563000536660877332),(693,1751958533056086060),(694,1823994134176776196),(695,1842008532686258180),(696,135252212596886),(697,1878069770264682516),(698,8265069183311872639112),(699,563005484933226532),(700,136904768676053),(701,3547445),(702,3984951637365872042066),(703,1769972931565568044),(704,210563859578960),(705,119989023840511190087385094),(708,3449113),(710,3514649),(711,3547417),(712,1040432130109464726),(713,3318043),(714,3350811),(718,3318049),(719,3350817),(720,51509734935509093791522631834990166022),(721,3219749),(722,1121522215793647785),(725,3252519),(729,3449129),(730,3481897),(732,3547433),(733,14352044320389790793794),(734,14499618272979467206722),(735,1783483730447679532),(736,14794766178158820032578),(737,1819512527466643500),(738,9445854485756463677593),(739,14942340130748496445506),(740,56631157776466),(744,29319919505397767626555414),(745,563000536660877337),(748,14056905428455328612372),(749,1400645875143065608),(751,3137847),(754,3547447),(755,218259904036963),(758,972894627433259077),(759,11363649242107861958661),(761,3252549),(763,3187015),(767,3023177),(768,1481734860644696132),(769,235850613440520),(771,224307217989731),(772,1878068121400131634),(773,14610298737421724516418),(774,1491011),(775,3318109),(776,2535563671855448907461402672087084),(777,80273342496875),(778,756685010740740136),(779,1026900988382969956),(781,463926292795531284),(782,12581062294478367522841),(784,391859900516835353),(786,1153058409174204585),(788,563003285574426694),(790,3514711),(792,954843394345042004),(796,80273342496892),(797,113260906021007),(799,963850593599782998),(804,3514721),(805,819735405523927094),(807,1035908187637710950),(808,684627416702812184),(809,1008886589873487968),(811,15385147562959034818628),(812,3449189),(813,3481957),(816,2941225),(818,3449191),(819,3481959),(822,75264155684703895750516870),(823,307042076661112988414421516332),(825,80273342496820),(829,3481969),(830,127006345191574),(832,1860053722890649650),(833,1391626030229389320),(834,1031448572636463213),(835,6247244621162274576897000062631940),(836,6247244621162274576897001472032774),(837,83572548050968),(838,136354073264332),(839,7268841412844082880644),(841,209464347951152),(842,68726255165481),(847,3137877),(848,8560329705973257527465),(854,140749770711190),(856,548888),(857,1387164214124494889),(861,126449676247092),(868,126457663250575),(872,1941645),(877,1121518367436087446),(878,119998505593084561080893444),(885,13134644787066249322537),(888,1585320400853245984),(894,86871217586308),(901,1531279404348096532),(904,9187550532977523703905),(906,7969961830873688367239),(908,1585320401323090000),(910,75264155684703894810968198),(911,15435948084),(913,7859263343234412232836),(914,576949881743031782161245421718),(916,123314344747336099095494722),(918,83572547723273),(920,238047958835236),(922,128463605808585524549951529),(924,13208364209364596613161),(925,1153045214430691535),(927,1121520014555685026),(928,3726656681889508229128),(930,10920936384940078211079),(935,163284725137456),(942,2150098843603716468584700197396484),(947,1391671665264181284),(954,12618009843414642122777),(957,4058720597062372016160),(958,115461603292203209733185598),(965,10330424396850718212115),(969,17614096554156082120614521895129235460),(971,1477290085694382105),(973,32039670540121858879045636),(975,180326417072136),(977,27808430103891370167156756),(978,1616933015526547559),(979,27808430103891370167140360),(980,3579082725450399875080),(982,136349240836228),(984,9076766467046702309459),(990,169328750534692),(997,1720442134777831503),(1003,1878056575655387161),(1008,8302025743299115614367),(1012,1531292599561445461),(1016,262474118076930293647676858374),(1018,188023401308247),(1020,1540287703718486098),(1021,210015110283326),(1022,1860096053819924562),(1023,114860497212369227316109380),(1024,210013029818430),(1025,3416421),(1026,4058770140507771895876),(1027,1387155418031472665),(1028,1387155418165714969),(1029,3383639),(1030,26297162157935633918795784),(1031,1481735960290443286),(1032,3383607),(1033,25691961310803128658108438),(1034,3416445),(1035,3121505),(1036,37783433354953239219109968),(1037,140754200363191),(1038,1071984270166614182),(1039,26297272838392927807021076),(1040,210015110357054),(1041,2810137),(1042,12987985061900783452168),(1043,1107989974220161063),(1044,1396149973036736534),(1045,1531274456680013844),(1046,3383679),(1047,3137917),(1048,84122774044758),(1049,4612235518062315143248),(1050,141303955292256),(1051,1612349146651205702),(1052,563010432869728304),(1053,56631359103061),(1054,954863736585379924),(1055,4612122915425703338009),(1056,3137889),(1057,4501469478079372591136),(1058,3121461),(1059,1855536379099480096),(1060,127554691580040),(1061,107606942186586264648056868),(1062,3416405),(1063,1153058409308422313),(1064,1878030185027371028),(1065,210015110414430),(1066,3449173),(1067,25692699239112873404039188),(1068,14094852763866106617878),(1069,89071113330823),(1070,29319845709414273399390228),(1071,210015110414398),(1072,999899734335545494),(1073,262470492037476332793191841836),(1074,140754200305879),(1075,140754200232119),(1076,84122639433780),(1077,210013633888318),(1078,3416373),(1079,1477224662806372369),(1080,2924885),(1081,30528992889958886600376340),(1082,855784546259771542),(1083,15237433991081509568534),(1084,3514709),(1085,684600475916083224),(1086,1873550777609060432),(1087,8302007728899599098006),(1088,3383655),(1089,210013231210558),(1090,8191327264456335212694),(1091,10920756244804012417049),(1092,563005485268770898),(1093,495447641426477104),(1094,8560329678483520290951),(1095,118207768879236),(1096,118208439959606),(1097,990912325216272524),(1098,169882936098908),(1099,4612235508163019046932),(1100,8449599696438547349637),(1101,118757524668425),(1102,563017030879133758),(1103,2531625),(1104,118757524570245),(1105,169330361147412),(1106,13134568224770857803817),(1107,163284859355184),(1108,972894631594852445),(1109,3449175),(1110,1477224662806372377),(1111,3449161),(1112,2892105),(1113,3579082725450534092808),(1114,3579091732649788833800),(1115,4501428926438655279142),(1116,231452566929416),(1117,1540287703248216083),(1118,140754200223957),(1119,2150190453584585897409895756611588),(1120,30528956037008634526974032),(1121,208915598884965),(1122,1044961022799610052),(1123,563005484933226578),(1124,1661854653530554404),(1125,3984857034282483630116),(1126,959382182504931349),(1127,10920927384338228887560),(1128,37783433354953239219011661),(1129,4612235510914549940301),(1130,194072191909980),(1131,4612235510914415722528),(1132,8560320698775009591429),(1133,169328482099236),(1134,11990861078954968186946),(1135,1026940575633997924),(1136,2793801),(1137,8560081976655388745861),(1138,108210298332287599078989862),(1139,1396149973036736550),(1140,136904298651801),(1141,2695479),(1142,1265562078530912276),(1143,1724931989905834064),(1144,28412966863738020437475350),(1145,105015642619928),(1146,1044961022798831685),(1147,208915598770268),(1148,563005485268828192),(1149,1481701871268839432),(1150,193520556802080),(1151,8560320698774472663204),(1152,9076811516241478590614),(1153,3514697),(1154,163283986841608),(1155,1477224662940590105),(1156,140749300842655),(1157,1585320401456857105),(1158,1531279404817883156),(1159,1531279404817883218),(1160,3121493),(1161,4706086072895540145821421006397460),(1162,1391681010508931092),(1163,10330613552982870114321),(1164,117658348167263),(1165,1477219165248233497),(1166,125350030385204),(1167,1261090910939324436),(1168,11879596177),(1169,436900845599621152),(1170,1477231810236170308),(1171,14647012062339038109700),(1172,180326417088580),(1173,180326417088520),(1174,563003285439946777),(1175,1026913082406707240),(1176,1477234008789426201),(1177,3984960646211910934569),(1178,15200680126069894455316),(1179,14021128846213328445508),(1180,1878069770264944708),(1181,3023201),(1182,1477236208819634246),(1183,2531609),(1184,2924873),(1185,102770058244436240212721684),(1186,12138340443856163864596),(1187,756695457309204614),(1188,11363577184513824161817),(1189,3481929),(1190,93095405637101061159690290),(1191,1481731012152557588),(1192,1062977070778040488),(1193,92368640614409),(1194,29319845686869884097691656),(1195,1121531562716471449),(1196,15053020599039849799746),(1197,2810165),(1198,14508622639543973983731720),(1199,1261030437799796756),(1200,10920927384338228887577),(1201,1265559329550417942),(1202,1044961022799618212),(1203,75264709114053204440154264),(1204,1860016886029533206),(1205,26297162157928486757777430),(1206,15975263202941212065817),(1207,30528992813381748808515604),(1208,1765445692438265902),(1209,117661570228358),(1210,1265540635704983572),(1211,1396146124611698710),(1212,972894631594008597),(1213,963862685744357416),(1214,9224480046622218576019),(1215,8560320698775009263749),(1216,1540278906014556182),(1217,1261030437799796758),(1218,10330415389651463372805),(1219,117661570228391),(1220,936845489248256009),(1221,959367336615395475),(1222,68916889258320926755881092),(1223,9076870067985174544455),(1224,1261021641035644935),(1225,8781695141208258961583),(1226,1711436586065633372),(1227,1661854653530554376),(1228,972895731307806868),(1229,9076843046387410083975),(1230,9187334333253817720985),(1231,1603340847750209572),(1232,28412966877248818111520788),(1233,69823731201487537983512728),(1234,1333091880732508185),(1235,74357129233561402806550580),(1236,15237506057473788264470),(1237,180324604715016),(1238,4612235508165166907412),(1239,210014909030494),(1240,3137895),(1241,1153058410315129045),(1242,136905708282069),(1243,1121523316177813670),(1244,187472101801992),(1245,16711950551),(1246,716156463525953660),(1247,74357239914028594649227462),(1248,9076811514592278274246),(1249,9187509969790390550692),(1250,74961592143371466979074180),(1251,2810153),(1252,29319845718424220560728084),(1253,2941257),(1254,1062975421308764229),(1255,1612345297286389801),(1256,463918595878207510),(1257,9445746394417134698655),(1258,16040648878),(1259,3984951637364395507720),(1260,33551491928950896100589612),(1261,111230362923552006816268357),(1262,13209264929289064030255),(1263,59378191638545),(1264,15385134050510213890067),(1265,29319919527918515347783700),(1266,2535563674877837207445473226784809),(1267,5839118384),(1268,24025817155),(1269,140749770719394),(1270,202317388111920),(1271,196820836606022),(1272,53332153065540),(1273,1153045214564933848),(1274,1153045214363582679),(1275,118757524684933),(1276,193520556818524),(1277,136904701681880),(1278,1153056756819443887),(1279,71937838568131166416920721),(1280,9076843046387409543207),(1281,126458065182804),(1282,63777072713835864866758788),(1283,563017030879019056),(1284,3800484172986658922516),(1285,180333128056840),(1286,180324470497288),(1287,563009333223882800),(1288,100615582834812),(1289,1612349146651090982),(1290,12581143367518601535526),(1291,7674638255618496987271),(1292,1108016912255041711),(1293,202865264607240),(1294,463909247747497992),(1295,28412966863738020437499911),(1296,14094924861596077187166),(1297,7969952822021810364549),(1298,1612345298226176038),(1299,1153058410315161769),(1300,684626311486185496),(1301,136904298922167),(1302,79173159100457),(1303,954842291477291049),(1304,1026899886588960809),(1305,4058747620860099018790),(1306,7969952822022145998981),(1307,972894631594500229),(1308,1112507869511753861),(1309,563010432869408785),(1310,100616455315606),(1311,1612349146651181143),(1312,972878135497531540),(1313,125352647761989),(1314,3023129),(1315,16644448272),(1316,5839118344),(1317,1396149973036507155),(1318,1107986125593763990),(1319,1108003718115508383),(1320,1040435979809603753),(1321,1121517267924459673),(1322,1333091880732491801),(1323,74961370777932934717628548),(1324,196819494412358),(1325,12101519022650443505689),(1326,11437229051169969717255),(1327,1612349146651205719),(1328,10330568524684251570196),(1329,1603350193733673028),(1330,23892623427),(1331,3113067),(1332,25502392421),(1333,208915598762076),(1334,208915598639163),(1335,208915598712924),(1336,227057540644958),(1337,1117010915759415428),(1338,210014908588079),(1339,238047824592916),(1340,54500497985452321573822414011513323526),(1341,12617996332616565071891),(1342,1603340847884836932),(1343,74357719601440902302277839),(1344,3210102794234831904775),(1345,990910129817288852),(1346,1955580069388444942356),(1347,1477234009393643528),(1348,999917878962077719),(1349,972895723387936791),(1350,195720251220036),(1351,210014103388219),(1352,981902380337037398),(1353,3579091739247529984008),(1354,3579091732649654616072),(1355,17613609726801645310645872814238875652),(1356,2951785314162053398536),(1357,1477236207812411397),(1358,1715930838434857028),(1359,936845489248256133),(1360,180333127974920),(1361,1026940575633998021),(1362,14942340134597927993410),(1363,14610298741271156064322),(1364,1121517267924459668),(1365,123159329734855),(1366,1265564827913945120),(1367,29319919473846178935898120),(1368,819708464737198134),(1369,1878060425020194884),(1370,1711436585126035547),(1371,609136625549358428175966994566),(1372,1589821251701473300),(1373,69823657410009289765077124),(1374,4501501003276764282912),(1375,7674638264415529607308),(1376,6493970066010503446663),(1377,194072191680574),(1378,4612140935321770958889),(1379,1261025489527685127),(1380,9076798002144061571143),(1381,3456759802610970293228846808983953707041439748),(1382,12617996332616565317651),(1383,1107986125593895081),(1384,140754200223897),(1385,1585320401456799761),(1386,100616454529047),(1387,563009333962178640),(1388,6198822165229935296552),(1389,1540287703248683030),(1390,233653603532848),(1391,972895729294188692),(1392,463918593596334088),(1393,126457663250569),(1394,7268773850052505419816),(1395,1589822351347433494),(1396,1540298698834763798),(1397,74357129233564152391721113),(1398,118757524643973),(1399,7969961814377993674887),(1400,609136020532996765652402487430),(1401,195719848419405),(1402,972870438916137095),(1403,8560329690579087990943),(1404,4058720595962860273696),(1405,118757524668551),(1406,15385147574503235821645),(1407,3726490030009114501128),(1408,210013029818447),(1409,126041880375618785197236244),(1410,1121526065091354820),(1411,1153058408905498777),(1412,9076770979996407218326),(1413,9187519006128649724039),(1414,1010265462141159845005571407904),(1415,15237433991081509568537),(1416,140748361293969),(1417,1121527164602982497),(1418,1153058410315178213),(1419,140754200355045),(1420,7464233776522707283905759834374210),(1421,56826646987983072070380302455355416580),(1422,33249260510085932839911446),(1423,31133049957879182753316889),(1424,549498535080083536),(1425,3800484189481279455252),(1426,563009333962219612),(1427,463918593596399633),(1428,180324470562833),(1429,1477234008789426193),(1430,3137865),(1431,197370525368382),(1432,4990064567963310287404147288637574),(1433,15089828501747556081668),(1434,210014103625815),(1435,119988322751631005075972102),(1436,68725986926624),(1437,262472003526792244406432153644),(1438,12617964804669589348377),(1439,169328482099220),(1440,1121520017173348568),(1441,990910679573217413),(1442,1400676115538296870),(1443,118758598451333),(1444,15301476419),(1445,140754200355032),(1446,115461603283137184928612404),(1447,1121520017173348505),(1448,66498963782545536936198277),(1449,3579091711206292094993),(1450,9187514498681872752846),(1451,77379554463060768196911254),(1452,1387155418434150425),(1453,8523368657784919343254),(1454,9445746397715736682641),(1455,2924853),(1456,9076770979996205965462),(1457,1121520012542263444),(1458,1013429776952729733),(1459,1153010575719432208),(1460,4501446951832146821140),(1461,1153058409308528856),(1462,1873523836016951304),(1463,25502392412),(1464,136905708282072),(1465,9187491977934352736390),(1466,1108001519562055830),(1467,136904768757913),(1468,68726389719107),(1469,208915598770235),(1470,17180385329),(1471,1616830753696718873),(1472,15385134050509878386741),(1473,1544801748974714930),(1474,8302007727800557535380),(1475,1950087779065298964),(1476,9076798002144061571207),(1477,74357424381469331744546969),(1478,1022438075987951764),(1479,1121518367436087431),(1480,563006582968270886),(1481,140754200354985),(1482,1121531562515169449),(1483,74357461301979076927676551),(1484,9076770979996205637767),(1485,30528513261094473547677716),(1486,1261025489527685137),(1487,9076798003793396162710),(1488,140748831080607),(1489,1130525566757953671),(1490,999903581552459799),(1491,990910679572709523),(1492,262470492037476332793527459884),(1493,136904701575337),(1494,15435694147),(1495,1153047959786766438),(1496,136904768684215),(1497,30528513261094473681936404),(1498,7932955736241568268438),(1499,1153058410315030681),(1500,126457663250599),(1501,616568496471987494822306177174),(1502,70125593671962976278880422),(1503,1008928925903593630),(1504,15089819494550180372486),(1505,84122639843412),(1506,1013422626436186257),(1507,11879653538),(1508,1040435979809603750),(1509,119311306506264),(1510,9445854497302006997205),(1511,63140865368411048762361011645593272364),(1512,563006585048932444),(1513,1040457421293019305),(1514,1783486482448072748),(1515,3210116308882340356121),(1516,1878069770600489028),(1517,981897982155882520),(1518,15237433991081979469849),(1519,1945751858518409254),(1520,210015110357086),(1521,74356907868128918665355417),(1522,1121523865060425782),(1523,227056064118822),(1524,7969961814377993781383),(1525,1121515609998917656),(1526,136349710721158),(1527,549495783079452719),(1528,252559716987521837668862312452),(1529,1612345298024448007),(1530,8781695141205171814550),(1531,8412679160296561352741),(1532,202317522280496),(1533,1720443784515035223),(1534,972870438513442949),(1535,131406002446470),(1536,74357498236005668575559814),(1537,1121523313090568342),(1538,1008926177124515936),(1539,202326179414096),(1540,196825936879717),(1541,210564866326620),(1542,1153022121666142361),(1543,8560320698774741164228),(1544,990910679572709459),(1545,563010433071153239),(1546,262470492037476332790507159556),(1547,8560320698774942482564),(1548,11363649242107862130708),(1549,9076843046387410387110),(1550,8191327264454321799303),(1551,262472305979671137239970709570),(1552,8560329705974398263431),(1553,824251651414286486),(1554,15385134055458754674743),(1555,9076870067985173766183),(1556,11437373172956055117849),(1557,202317522141229),(1558,4427119889657407211445616782257457991342301188),(1559,1153045214564909269),(1560,117661570228361),(1561,10920927384338698674184),(1562,8117540287059636330629),(1563,716156463525953590),(1564,1062977070778040357),(1565,563003285574426679),(1566,118757524660360),(1567,37782953658532082238308398),(1568,11437445230550093045801),(1569,114861530230045052840542285),(1570,135252212474015),(1571,209465354543166),(1572,1031445275444158597),(1573,154484940767252),(1574,10330559516384411435016),(1575,972878135497531528),(1576,1391638675888308249),(1577,1612356293946564646),(1578,10330361346455935041543),(1579,119989097627488584571437060),(1580,1612345298024652847),(1581,10330568516986596392967),(1582,1531279404482338836),(1583,59847953106111429574983815),(1584,4058747620859629395990),(1585,1878056575655624724),(1586,732949363068065805943653335046),(1587,10920688686960572833809),(1588,2150158273491163044394182490865668),(1589,4990064567963310287404147288637573),(1590,8707854109071898083473),(1591,227056332455986),(1592,202317387915335),(1593,262474119626695511910847709250),(1594,1265541735216627734),(1595,1783483730447704105),(1596,119688268305299409180672066),(1597,1711436585126035507),(1598,1035923583082487951),(1599,11275640973),(1600,1387137825644060713),(1601,15237573608719084118071),(1602,1540278906819895303),(1603,9150274191577006022788),(1604,855784545655709831),(1605,195720251220053),(1606,119860593524860),(1607,1035947774888738918),(1608,981897982156013608),(1609,819738700769837077),(1610,169333045501988),(1611,1008889885857849365),(1612,14020912673430140526628),(1613,262472003526832783400886222854),(1614,1603350193599184932),(1615,6494042131301458346120),(1616,1117016417612955807),(1617,999888188389638291),(1618,1657381293090275375),(1619,11363433067675876753413),(1620,12819292322),(1621,122056462246035),(1622,1720577375983206447),(1623,2535563671855448907461402336337926),(1625,140749770662050),(1626,1116993323573371012),(1629,70126147029229947958919301),(1630,202868284932197),(1631,136349105725449),(1632,1116980129031184516),(1633,1117016417277452433),(1635,1062255322732092060519150829588),(1636,11474266673745844420628),(1641,8412404431376664789092),(1645,8560329677933764706449),(1646,123709890871443),(1647,136904701649065),(1649,2150158272886700134584116373004294),(1650,1612345298024587311),(1651,233651590184968),(1655,1873552976028237894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f2482c90503b5 0xb9c53c413d80f2 0x32de1b4845a9963 0x178265ccca108b5) (w 0x144c1384cc58cf6 0x1041d74ccb8a12 0x333607983ae8083 0x2a82581c86d1605)) (q (w 0xda422b4aa1858e 0x334613a812e999f 0x2abe0388361155d 0xb044bf80330745) (w 0x5ec0bc827299ab 0x33660dd81f499af 0x16462908cd70b21 0x53c0ad8b650159))) (q (q (w 0x10dc04c816482b7 0x19b402986a096cb 0xd74278466d894a 0x3386673858a99af) (w 0x339e233819312fd 0x9420adc08b02b5 0xd7418c4ce98486 0x335a18cc4c50556)) (q (w 0x33ae59a82f5098a 0x1b741bc8af30c15 0x109419b8ced875e 0xc6c1624cf19016) (w 0x48e622812299e7 0x2f22622c24104a1 0x135c13e849f0a26 0xecc42c8801058e)))) (q (q (q (w 0x1484405882d075e 0x135c4c783ac99eb 0x2fc267bc5591002 0x1fc42c4cf986f6) (w 0x33ee3ba887700ff 0x21dc1d7828119f1 0x964306880b17ba 0x20b467d4bdd81ea)) (q (w 0x33e621280f51016 0xeca67dc675180d 0x5c14f4cfd8086 0xb0415d83090026) (w 0x5c15183a099ff 0xc24009800d1546 0xbc41558c688613 0xa6c1d64aa385e6))) (q (q (w 0x14c13642998532 0x31a62f882b88537 0x5b262ac0f318a9 0x2f720b6c1870302) (w 0x202c07a887719fa 0x183411f816c97bb 0xd9402d416d84b2 0x33f61bc83ae80b7)) (q (w 0x13345ea4d018852 0x31dc1ae84f709ea 0xdec56644cd8c16 0xa040cd88e6959b) (w 0x37c073865297ab 0x341604980ac9a07 0x4a683c5511599 0x2972684c31b0686))))) (q (q (q (q (w 0x32a433e4a5d81f2 0x76c44f82569a17 0x273626089cc913f 0x2cfa686c23f0d65) (w 0x34460978d0f927e 0x344e285851504dd 0x10f260ac2b31829 0x338409a443d8a06)) (q (w 0x312e625813499c3 0x2d1247dc8fb05e1 0x2d164b5826309fe 0x2d120f1c1e30935) (w 0x289258fcb1f0a06 0xacc2374a258346 0x3d458f41898312 0x11ba58fc1a308df))) (q (q (w 0xe8268ac1a3059a 0x25d45304d178a16 0x34665d4826092eb 0x2db268dc3db0a65) (w 0x4c25b6c23100d6 0x13ec2e44d1d819a 0x68c5f344bd897a 0x347e0cc8be68b93)) (q (w 0x348603482b30f3d 0x2612691c0651665 0x119c2554d2580ca 0x13040bf847d08fe) (w 0x21bc27b81db054e 0x77a437c23100de 0xb246764d278476 0x34a600d867299db)))) (q (q (q (w 0x13c262bc0f718ad 0xae2695c4b10966 0x7e17882eb003e 0x78e16383ab03c5) (w 0x34b606a80cf0add 0xc6e18f831b08ed 0xb3448d4d2f86da 0x34c620e84bc9237)) (q (w 0x9da699c0cd1831 0x19c54d4d358232 0x29ee1bd8a7a9537 0x12e616688bb0971) (w 0x22044d4825d0915 0x319e1188c6684bb 0x261e24a8987092d 0x34d2676cced0765))) (q (q (w 0x109425e4d35837e 0x34e62b585ca9a6f 0x2b9269dc8690289 0x195a572c14515f6) (w 0xd846954657855e 0x25bc28188729a7b 0x9b2439c187055e 0x21c453e4d3f9772)) (q (w 0x1eea438c2af0e16 0x35061fd840514a6 0x50c06e8aef0c25 0xf4c088813f13ee) (w 0x2dd65ba83c295df 0x350e5dc834b02c9 0x221413e841d0ab1 0x148c5dd4d4584da)))))) (q (q (q (q (q (w 0x1eea5ddc3d50222 0x1f7c1be8a8d055e 0x28cc3f389fb0e4a 0x15643518803096a) (w 0xf540888bb10966 0x2eec133827d0332 0x1f9c597848684cf 0xf041638bb1091e)) (q (w 0x12cc25b8267083a 0x6641ea8111096a 0x1f52133cbbb04fa 0x20542a28aef1a82) (w 0x1fcc1338d450d46 0x12cc25b84b107aa 0x99e3c487ef0222 0x1c22243c0eb0261))) (q (q (w 0x148c5b84a33823a 0x1e243e487ef07a2 0x2bbe1fd8b40951b 0xdf41e68a330789) (w 0x74c3f94a338a46 0x28cc3dd877301b2 0xd844214a338fde 0x30c24687e6965f)) (q (w 0x2204143826d0332 0x12cc2588405126a 0x123606c82c7096a 0x1fca451c8a30719) (w 0x47436d87bb091a 0x12363b9841d0e12 0xd84226893b1a79 0xcfc54f448d891a)))) (q (q (q (w 0x2ee430989210696 0x9b412480c300aa 0x1b1c08e8287149a 0x28cc24681670e12) (w 0x12363f785230e7a 0x1f5249ac0d9025d 0x99c3748a8d091a 0x1dc2133c7890f92)) (q (w 0x66c54b448d8efa 0x10c420684568efb 0x28ce21b8cce9277 0xf0c1e2843b05c5) (w 0x1df44938262951b 0x2a5e11f80cf01aa 0x7960f285290525 0x125c24a80550381))) (q (q (w 0x163443c8cc69777 0x6141588856998f 0x350603786bc999f 0x35160bd817d0a2d) (w 0x1c4467820303b5 0xabc4eb4d47830e 0x29f61578a7c93af 0x1c323b3c7671831)) (q (w 0x5e466c4d49886a 0x2f8a6a5c467093e 0x4c1714be38a46 0x10cc5ae4d4d867e) (w 0x109c26f855896bb 0x6a416a846e8ab3 0x1a8c0e586a488df 0x118c5f084d90192))))) (q (q (q (q (w 0x104c1cd41cb8986 0xa8c1df4d4f99fe 0x15ec3024d518542 0x21be1b2886e9aa7) (w 0x134e19d867109a5 0x11ea0a4c35f0291 0x1c9c685435f8942 0x88c5fa4671907a)) (q (w 0x18c26aac1bb0cfa 0x9244fb826d0092 0x147452682870286 0x34dc3da4d578dfe) (w 0x355c1ee8beb1ab3 0x20f433887b9024e 0x20f62158cea8ce3 0x33ae43984ff0e15))) (q (q (w 0x26da6abc4a70e65 0x7c60f881790aae 0x155e16683610ba1 0x5f40bc80111801) (w 0x356e20a839a9803 0x10b2492c3131249 0x36c00244918922 0x160a002c23f01a6)) (q (w 0xb44245458381a6 0xd2c1714d5d8352 0xf4c21a81650782 0x3342b44d5f8022) (w 0x10146b0c6d3027e 0x1cbc3a183d50e8e 0x1bcc240827d1abe 0x20c400880150c7e)))) (q (q (q (w 0x1cba379c6d30016 0x1d1c0e98d5f9376 0x2c00880150c7e 0x2c00a80110f5a) (w 0x358e1ea87ac83a7 0x239c0d4800503a5 0x9420e9c7210de6 0x1b4c1ea813f019a)) (q (w 0x74c2ee886d0e86 0x4400a863f047e 0x74e369800b1062 0x74c31880fd0da5) (w 0x2c00a863f1062 0x2f0a07ec6d30022 0xf6c0b741d38022 0xf6c0e9813e8de7))) (q (q (w 0x2f0e1c486d30e86 0x35965bb8d370e5d 0x129c0e9850b0641 0x68c2ae8713176e) (w 0xb3469b8b450e5e 0xf6c1c4823f0016 0x2c00a87ad0da6 0x3f45e180eb0022)) (q (w 0x74c6b2874283a7 0x25aa0e9c0fd0da6 0x68c1b9823f059a 0x159c63c8d6092d7) (w 0x2d8c1ee80cd199e 0x14f43a3873d0e42 0x3ac07b8373047e 0x74c393861512d6))))))) (q (q (q (q (q (q (w 0x54008800b0da6 0x30ec397453d81fa 0x74c39387470a7a 0x1cf4031453d81fa) (w 0x74c39380fd0a7a 0x107456440fd8e86 0x14f619f82e283a7 0x15c44b5cc370df9)) (q (w 0x2c325817b0a3a 0x15c636980150022 0x13644108ad51351 0xa1c37e4ac9905a) (w 0x44005801515ab 0x2f0c4b5826c9787 0x2c00a80fd0c96 0x1c5c36981790022))) (q (q (w 0x11e42608b2081fb 0x1c4c39984f9094e 0x5dc39c88370906 0x1a9c429496b82fa) (w 0x15c44b587470cce 0xb2c27184270e86 0x2f824b5c0fd06aa 0x2f0e3a386670d4e)) (q (w 0x1ce441b8d570e25 0x18fc41883c09aaf 0x2c00a841d0856 0x2f0c6ab4d618022) (w 0x358427182cb16ee 0x1204008832d05c6 0x3f44b5872f07ba 0x543d685710da6)))) (q (q (q (w 0x259207ec0110016 0x11e426a817d02ee 0x259608e86fc8ae3 0x2c0bd8015176a) (w 0x193a4b5c1790022 0x5ec00a8bc91a6e 0x1cac0bc80110016 0xb241d9417b92d6)) (q (w 0x192c56a817a92d7 0x5ee008800b002a 0x5e428c8c07093d 0x1eb456ac36102fa) (w 0x19dc3058737098a 0xde416382cd0592 0xebc1d986dd1006 0x44005801519da))) (q (q (w 0x2622262c73d0e42 0x25cc19f892b0696 0x8c456a8019058e 0x1d1c26184f70452) (w 0x2c00a871d0c2a 0xd840be81790022 0x18ac33d894b074a 0x16469349898e86)) (q (w 0x59c17887130032 0x193c07e82cd144a 0x2c00a844d1312 0xd840bc81770022) (w 0x190431586671296 0x2b524c4c17b1016 0x11ac3a188030cee 0xacc39b87470986))))) (q (q (q (q (w 0x131427f82c7059a 0x13164c483af0766 0x64389823b1385 0xb342ab8167163e) (w 0x540f8864f01fa 0x5e40bb80110016 0x1316262873302f6 0x155e0be81770ae1)) (q (w 0x2c00a84c50f59 0x195c43e44c58022 0x1bcc3938571880a 0x2c00a81f10c2e) (w 0x1b4c07583610022 0x3d407e87370e8e 0x543d6817b098a 0x2a0a262c0110016))) (q (q (w 0x1bce066812d1416 0x193a399cd390465 0x1d1c2ab84a117c2 0x20b4008800b002a) (w 0x1d0c1b084490c82 0x9446a9879e90fb 0x1c41cd80cd054e 0x18541e6837d1552)) (q (w 0x155c20284a70c62 0x2c262863f0e8e 0x1d0c11f8011002a 0x21f41fd871702f6) (w 0xf544fd873690fb 0x1d0c43e86d301fa 0x5400584c50c7e 0x101448a487d8022)))) (q (q (q (w 0x262606c88090e8e 0x11222b8c3610ae1 0x262439349c39572 0x15020bdc71702f6) (w 0x2c1cd82c505f6 0x146c1be8d45079a 0x20544ca87469313 0x26241fd84490c86)) (q (w 0x5ec1be8d450a6a 0x18fc3a1851b06c2 0x5443e8617098a 0x26320bdc0110016) (w 0x35142a082fb07e6 0x15c4318837d0a6b 0x5ec36983d50e8e 0x1d0c28d887d0c2e))) (q (q (w 0x2c00a84c50c7e 0x146c29a417b8022 0x54212863f06fa 0x13160bd80110016) (w 0x13141e684250e55 0x2c00a87ad02f6 0xc042a044c58022 0xdf428d8b551a8a)) (q (w 0x4400580150f5a 0x14d40f887ac8a6b 0x5426284250c7e 0x5ec20e80110016) (w 0x14d613f8a8e898b 0x1cda2a0c0d919d5 0x2b5c49e84d7131e 0x130c29b85fd1066)))))) (q (q (q (q (q (w 0x146c3a384050cae 0x5f40bc84250c7e 0x5430b817b06c2 0x131439380110016) (w 0x4400580150f5a 0x21f61408c3e82f7 0x1ffe15484c90ffd 0x4400580150f59)) (q (w 0x129c0388614927b 0x7c4327855701fa 0x440058015127a 0x130456b41f182f6) (w 0x2c00a864f0e8e 0x24e42fe49898022 0x262423e82a70f3e 0x1d1c2ab84050942))) (q (q (w 0x1c9c0bd81f1127a 0xd840be8177098a 0x5ee1ff8ab482ef 0x21b4401899f0bdd) (w 0x1cd42ea41f1831e 0x256c59e44c58b9e 0x1c9c16689d68e6b 0x14cc1e883d70e56)) (q (w 0x3f423184a900e2 0x2c00a86170902 0x338a49cc1c90022 0x213415a81310fd2) (w 0x1c8430285fd0b1e 0x229438b42b58e7a 0xabc487861f0cb6 0x19cc2a7870a8fd3)))) (q (q (q (w 0x1fa420082f501a2 0xb3c15a88ad06ba 0x192c07a880d0592 0x1cac091807106e6) (w 0x1c841ee83d10ca2 0xabc3a384c30e7a 0x1cbc2ae89b30e4e 0x54008800b02ee)) (q (w 0x24e439b85190a5e 0x1cbc3a384c30aba 0x2c00a861702ee 0x20542a342b58022) (w 0x12ec29b86630a9f 0x22f428c872b0c9e 0x4400580151366 0x5dc39787470986))) (q (q (w 0x364438864e8e43 0xe941b9832f0e3a 0x2c39e817d02f2 0x18fa0bec0150022) (w 0x1d1c261817d10ca 0x1cbc2ae87210e4e 0x54008800b02ee 0x2ddc252873682fb)) (q (w 0x1c4c0be86d301fa 0x185c0bb872f056a 0x5f6008800b002a 0xad60c3861d0a81) (w 0x357a30ec4150745 0x1474091472182ee 0x1c843958d150c96 0x49c2ab84a70c2a))))) (q (q (q (q (w 0x2c0be864f01fa 0x2dca091c0150022 0x26dc5b58c0105b2 0x5f409185190942) (w 0x1cbc0bc80110aba 0xc7422c412382ee 0x14dc65e84f282ef 0x29f20bcc4c309b2)) (q (w 0x11620bec6970cb2 0x10a466644f3881a 0x33c205856d06f2 0x155e30780d501b2) (w 0x5400581230f59 0xa1c13b400b8022 0xa2a008c523023a 0xf441df4015823a))) (q (q (w 0x42c43f41238a36 0xb94235428b87a6 0x183e20487fe85cb 0x1c8620e89650791) (w 0xa8c15088310791 0x136c4314727874a 0x1fa628d87ac8e7b 0x2c15182a1078a)) (q (w 0x1eb23ffcd63111e 0x87c27548718942 0x34ca43fc49b092a 0x16c41e6839f10da) (w 0x1c415a88cf0c62 0x1eb4325823f0c2a 0xa7c0dd81b30ce6 0x185c3ff86510546)))) (q (q (q (w 0xbfc3f4887f10e2 0x664152800b0542 0x70425287ac917b 0xa8417f87e910fe) (w 0x70645e82a50016 0x90463b805d166d 0x306409281d70486 0x21c4256405d830e)) (q (w 0xa8417f87e910fe 0x7040db82a50016 0x12b61e6839e83af 0x12b431880d90ce5) (w 0x22f6151829f019a 0x2c0c49cc4c30c71 0x22f433988cf0b62 0x6dc30a81d700e2))) (q (q (w 0x1ffc32881990382 0x1fa443f88710c2e 0xa9400582a105fe 0x75e4b2826c8383) (w 0x5c20e0c1c104fa 0xa8c18281c10496 0x5c600582a50fd2 0x18e20e0c40517a1)) (q (w 0x193c20e824b97c2 0x2312438c82d02e2 0x52c4e148bd894e 0x164c39483770176) (w 0x170c19d85bf0ace 0x136c4b7818d031e 0x22f430b8463055e 0x6a41b080d90c2a)))))))) (q (q (q (q (q (q (q (w 0x301413186310346 0x354409180eb079a 0x204444088710792 0xa7c14a8613054a) (w 0x193c3f482a30542 0xc1417f868d02e2 0xa0413f800b05f2 0x1944339864b047e)) (q (w 0x24e427848718ffe 0x301449cc67506c2 0xa9445e89bb0c2e 0x5c432784d9053e) (w 0xbe418282ff0d1a 0x2f7a49ec8710016 0x256e2f085e50cce 0x16841e689490c61))) (q (q (w 0x3ac07880ed078a 0x8fc14a861304c6 0x26260388c4c9293 0x354407583cd0c62) (w 0x263e15182a10792 0x25244c7841d12b5 0x173c49e86150346 0x192c13f88710b0a)) (q (w 0x1ffc32882a30542 0x19cc0b8864f0fd2 0xbe418282ff0d1a 0x1a1446f48718016) (w 0xd8452d819509e2 0x4741e283cd0c62 0x17ec33a898f087e 0xa8414f82a50b0a)))) (q (q (q (w 0xbfc4dd8c050546 0x724005830505f2 0x6640eb493d8ce6 0x194413e893d17ce) (w 0x193c26c87e90ffe 0xbfc346887102e2 0x75e005830505f2 0x185c49c882d0495)) (q (w 0xa940eb8615117a 0x5c432784d9053e 0xbfc34689bb180a 0x1c84005830505f2) (w 0xa8c15087e910e2 0x25c0fa41718016 0x6449080b303af 0x308c30a808316a6))) (q (q (w 0xdb4318867301b2 0xf3420e843f0ca2 0x25941e283c907aa 0x146c15182a10886) (w 0x2c17c830505fe 0x92c4dd8c048497 0x2c17c830505fe 0xf1456881208497)) (q (w 0x48c2ae83d1086a 0x146c00582a30542 0x1fec31c41238496 0x17944148672887f) (w 0xf14075843f0d56 0x146c0b882a30542 0x10fe005824b0c96 0x237a390c57b1011))))) (q (q (q (q (w 0x193c385887f0942 0x188c355886b1002 0x18c433980d90e42 0x10fc1ea83cd0ca2) (w 0x146c0b882a1054a 0xbe417f824b0c96 0xb9a21fc00b060a 0xe44098837700be)) (q (w 0x111c426858d071a 0x20a440985dd0bc6 0x1944318867301b2 0x354439380eb079a) (w 0x107421084270792 0x192c0918c05087e 0xa84309851b0496 0xbe418282ff0546))) (q (q (w 0xe6a091c1710016 0x48c3d641718796 0x92e20284488247 0x265463d84f90ecd) (w 0x10fe26181870bb2 0x1766170818d1929 0x1464328c4a510fd 0x130c58288de8e4f)) (q (w 0x180453c47678982 0xdcc07c80f705ce 0x48c2148a908c03 0x2c17c82ff060a) (w 0x48c2158a908fd3 0x2c17c82ff060a 0x184c3f486008fff 0x2a443ff82cd052a)))) (q (q (q (w 0xc1417f82f90246 0xf7420e8aef0016 0x2a4407a8bdb180a 0xc1417f82f90246) (w 0x48c54884bd0016 0x2c18282f905fe 0xa540318614852b 0xbfc0918a910c26)) (q (w 0xa56005830505f2 0x1bf2300c00b0e7d 0x157435681c5147a 0x135423e46138902) (w 0x180430946fd832a 0xbfc60282950c96 0x3ac005830505f2 0x48c41d8a90852b))) (q (q (w 0x2c18282f905fe 0x195c6774295852a 0x205449b460186c2 0x1fa615786139006) (w 0x33406c8b6317b5 0x1ffc43c870a8fff 0x2b144528c050cba 0x194430a47ff855e)) (q (w 0xa8415287ff0ca3 0x146407583730ce6 0x18e414a864f0ece 0xbfc17c81231522) (w 0x1d9e0058305053e 0x1d9c46f84a11189 0xa7c15282950c9e 0x2c18282f905fe)))))) (q (q (q (q (q (w 0x231425386fc852b 0x2c17c829f054a 0x2d0458884408dfb 0x2f6c2ae83dd07f6) (w 0x262460285770032 0xa54562818713be 0x130c3f48587055e 0x48c31c86fd0c2e)) (q (w 0x2c18282f905fe 0x193c28c86510ce6 0x130c3f4862715b6 0x18e414a86fd0c2e) (w 0x2a4415082a506e6 0xc1417c82ff0246 0x1c9c32740198016 0x11061eb8d5a852b))) (q (q (w 0xa7c26c84af180a 0xbfc0918a910546 0x18c4005830505f2 0xa9414a86390032) (w 0xa5600582ff0542 0x2c151829f0881 0x18e200cc0190c62 0x21fc25086170d2a)) (q (w 0xa9469b864f0a32 0xa5430a86730542 0x6460281231522 0x2c18282f905fe) (w 0x48e26c8a3e8033 0x1eb214ac3d90c39 0x10bc5c442a58032 0xc1660788c485f3)))) (q (q (q (w 0x15f22bbc3791905 0x15f62a284fb09f2 0x40e081810d0c7d 0x185603c80730c7d) (w 0x185e03b807d0c7d 0x202230ec0cf0ac9 0x26b2318c3730e6a 0x245412a84fd0a06)) (q (w 0x21b440a8c988ca3 0x2134401884a8dfb 0x1cd603a888c8e4f 0x25da3b3c407089d) (w 0x20ee07a87ff8346 0x2aa425c23f12e9 0x4ca438c0b5068a 0x223607a88db127e))) (q (q (w 0x22f60d182cd1689 0x174621183550ba1 0x17c0d48c750265 0xbc0eb80aa922b) (w 0x12b2055c23b0052 0xd1c67f44ad86fa 0xdf455d83c507e2 0xd341df43478a3e)) (q (w 0x4ca1f8c51f092a 0x2ada49bc05f007e 0x1044006405180a2 0xb644df49398832) (w 0x118c4b7493d8a3e 0x25960198bfc9293 0x2522186c30d0571 0x10bc5cf4949830e))))) (q (q (q (q (w 0xd7e233835e92eb 0x1aca4bbc43919fd 0xa52262c23f098a 0x7dc12b429581ca) (w 0x76433087388d67 0xe7401587228cc3 0x105414a8afb028a 0xf743a380e5052b)) (q (w 0x113413a89828e47 0x2c3c50083b2931f 0xe724cfc0f51016 0x21a61c483fb10d2) (w 0x151a4d6c2bb1709 0x8a4149827d188e 0x5e629b84c302f2 0x279439c82290f49))) (q (q (w 0x26fe1a98a0e8f4b 0x1e920f6c4a703d9 0x2b443b5871f0d76 0x2dac3b887730eca) (w 0x1d241ee88670ec6 0x42c37b41ed83da 0x15740f687788d77 0xbec20b8b5083db)) (q (w 0x15741ee8b4a8f4b 0x275c0bc877093af 0x1de40f6855d0ede 0x28062ae817883db) (w 0x196423584ff03e5 0x14dc0f9c9950d2e 0x289619787689417 0x1bda51ec4df0c21)))) (q (q (q (w 0x13e45594a5b886a 0x130c27888330cee 0x107435d86da94f3 0x29f61ea8baa8d77) (w 0xeec6aa89d517e9 0x2a4608e86f6951f 0x2aec08d81151aa1 0x179433288e49567)) (q (w 0x1aac35281a311cb 0x9f414385550ec6 0x118c5bf8488956b 0x2ae61a9845c8913) (w 0xa4c1148b2716cd 0x1c5c3a486f7156a 0x7b436b85370aba 0x1dc44dd876b0e3e))) (q (q (w 0x5e43b74ab58ef2 0x1de43b88ab5094e 0xf5c5124ab58aba 0x1dac2ae87730a66) (w 0x1d8a512cab51376 0x28943a48d151036 0x1b5c4dd876b156a 0x7b63b881ed0aba)) (q (w 0x289624581991591 0x2406291811d1201 0x12421a5c34b0d91 0xb9441b46c98666) (w 0x1a4434b88810cb2 0x8ec47142e588c6 0xc8e0c98322906f 0x15e422484050ed1))))))) (q (q (q (q (q (q (w 0x34dc354876b0c92 0xd843bc8537135e 0x19044168b4c91c7 0x10142b884490ede) (w 0x2ad61b087790a6e 0x20b44ca8b4d0edd 0x2b263218641102a 0x2b563bc8537016e)) (q (w 0xacc577c06705e5 0x22bc5a68b1b0ede 0x1914405882d066e 0x14dc3b987650c82) (w 0x2b541ff840706c2 0x11cc38e46458ef2 0x23401a8cdb058a 0x5341d0815903ea))) (q (q (w 0x1cd400c838101c2 0x2b4c35b86f70476 0x1b5c56a83fb0c8a 0x1da42bc89570ed6) (w 0x238c3b88519156a 0x272c24540198e2e 0x27fa471c93108e7 0x135c49081f50376)) (q (w 0x348467649cb97f6 0x1a9440188ab115e 0x1d943b789cb0d46 0x34dc3b887170ee6) (w 0x272e37b87630ef2 0x27fe3bc85371591 0x101446ac8d50891 0x245c1b38aac9593)))) (q (q (q (w 0x9143be491782ce 0x27fe4ff89f8955b 0x33fc16384890edd 0x10ec08d8439078a) (w 0xa9c1be81a30dee 0xf1408d86f68913 0x2e3c244877105be 0xe6c5a180e10ce6)) (q (w 0x10143b4837d1552 0x122628d877907f6 0x2c3e41984c112a1 0x155435588e50d49) (w 0x109c61f8b2491cb 0xa0413f87650842 0x27fc3bc853711ca 0x294c36b4b1f8346))) (q (q (w 0xfec20284890ed2 0x1daa529c779163e 0x1de45298b1f895e 0x6243cd4a538eee) (w 0x120438f8a528313 0xdf4454899494a7 0x10942ee876b102a 0x218c12288b704be)) (q (w 0x24740c187691752 0x130c235846d054e 0x133c29b87730eca 0x230a454c76f0ef2) (w 0x14dc454865b0d32 0x22a626f87790ede 0x60e0c1822d1195 0x14dc2a888d11751))))) (q (q (q (q (w 0x23461be8b429197 0x2acc4ca876907f6 0x17743b588150cae 0x22dc12f841d084a) (w 0x22a428086f71196 0x14dc38b87730eca 0x138426f87710a32 0x1dbc26183610306)) (q (w 0x108440c41838ef2 0x130c29b818307fe 0x27ec1b087790ede 0x60e3bb8a530ee2) (w 0x283c34b81cf1171 0x1daa32bc5370a8a 0x3ac20e84250db6 0x179441682610ff6))) (q (q (w 0x232c30285fb048a 0x73c11682f110c6 0x138426f87730eca 0xd8432b83ff080e) (w 0x16469d41cf8ef2 0x22bc498892b0dae 0x1da40e784f70cf2 0x27ec3b784c30c02)) (q (w 0x1dc41b081830ef2 0x73e163877714a6 0x195e20e8425134d 0xa9c23589411159) (w 0xfec434839b0dae 0x21a42b8876890d3 0x144423086571032 0xd840cc81cf093e)))) (q (q (q (w 0x14dc26b84c30306 0x1dc44fd876f0a32 0x60e3bb877914a6 0x27ec3b784c30ef1) (w 0x19ec1b084f0839f 0x195e3bb81cf0d4e 0x12243b486bb0dad 0x1dac17e8779080a)) (q (w 0x73c32b8bfb10a6 0x14dc52987710306 0x2dd20c1c7770ef2 0x107437b8287023a) (w 0xbf628e8a4e839f 0x2f82244cab50ed1 0x123c3b8871f0932 0x66429883c5058e))) (q (q (w 0xa1c526826d0a2a 0x1de40e78a910dee 0x1ddc0c187630a3a 0x1dc438f84ae839f) (w 0x5d4244448f8ef2 0x123c0df867315aa 0x293413685150492 0x1dac21287770a3a)) (q (w 0x60c3b18287039e 0x123c4fd89ca82eb 0x109407589170d6e 0x1b5c3bb81cf0ed6) (w 0x1d8c37b81750212 0xb9441941758306 0x130c29b8405132a 0x2d0c08a82fe8307)))))) (q (q (q (q (q (w 0x2e3c1e18b550dee 0x10741fd851b06fa 0x12bc59088330ed6 0x1c7c0c1876906c2) (w 0x1dbc2618bab0ee2 0x1ddc3bc85370e2e 0x2c7a0c1c1750e92 0x14c43b8871f0a36)) (q (w 0x1de40c184a713f6 0x5d60ba87490eee 0x1fea0bec17d0af9 0x208424641838386) (w 0x13da0e1c7790a6e 0x2ac41b41cf845a 0x19d40e787490032 0x1adc588852919f2))) (q (q (w 0x101c3b88ad31752 0x109456a8d370c8a 0xf341ed876b0dae 0x1bdc0ba87170ee6) (w 0x1de41408765187e 0x661b0827f0eee 0x122420285511065 0x14dc1b080190ed2)) (q (w 0x1de41408765187e 0x27fa00cc27f0eee 0x1ddc3bc83ff0842 0xbfe16487748157) (w 0xf341ed876b0dae 0x192422484050ed2 0x214c35286a91156 0x1de426f8359084e)))) (q (q (q (w 0x2ac00c43598eee 0x60a00cc17506b2 0x1b5c055c42501ea 0x1de41e683db0ed6) (w 0x70c4ca876e86b3 0x186443c882d0d36 0x2a72246c7790a6e 0x243c4ca848f89fe)) (q (w 0x12663b7891d0986 0x14dc24c8c0b0385 0xd643b48405091a 0x1ddc00c877902ea) (w 0x2c6c0df8d288033 0x3ac164826d1316 0x1dcc3b283af075a 0x300c49887488387))) (q (q (w 0xd663b580eb0752 0x19445680230261 0xb2457b8b1b0e92 0x70c1ac83b3058e) (w 0x1bdc1438b110a52 0x1adc2c788ab115e 0xffc3b886ab0d4a 0x19143fd8ad3080e)) (q (w 0xf7c2128ad51a6e 0x1c5c3b987650ed6 0x1d8c3bb87790886 0x49c0ba83610032) (w 0xf240618d428047 0xa1c08e851504da 0x122420e86f705fa 0x1d8c28e8175079a))))) (q (q (q (q (w 0x12220e1c7770032 0x8c21286d707b6 0x5d43bb81c30ed6 0x207408c8bfe8047) (w 0x1474061826f04da 0xbf617b887e8187 0x272c339846711b2 0x147407581190226)) (q (w 0x9f40618af70e92 0x1dc400c87630046 0x1bdc58885291a6e 0x1b5c3228ad30d6e) (w 0x5d438b848907b6 0x1ddc0e1876b084a 0x1dac69b87711a16 0x643b187170386))) (q (q (w 0x8e26b88528033 0x2422061c92113d5 0x2d041fd8a0f0452 0x130c52d8ab90dee) (w 0x1c5c1e88b6b0ede 0x1db40f6855d0ef2 0x2d9a0bac7770032 0x1bdc38b82af13be)) (q (w 0x130c28c89b30ed2 0x15740f68b170ede 0x1ddc3bc80190eda 0x70c19787488387) (w 0x15743b989b30ed2 0x643b681ed0a32 0x660ba876b0eee 0x3041e183f50a2d)))) (q (q (q (w 0x31428b40c1817a 0xe741cf83f3068e 0x119c28f837d0182 0x316668844e8183) (w 0xf220bac0e10741 0x159a0e1c11d0a46 0x2baa0f6c06700be 0x4740b043478a46)) (q (w 0x75e0eb816286b3 0x146c1ea810b173d 0xf341be83be875b 0xc0420d83f38a36) (w 0xf221fac31d1556 0x2efa20dc51504d6 0x23c195448985ee 0xbcc01e82d6811f))) (q (q (w 0xd54224403d85d6 0x2f9c32042d7884e 0x119c2518c20891b 0x145e16f8b5a8933) (w 0x148c124811704e5 0x5d61c081748c8b 0x30d232bc0e71445 0x107445a467381ce)) (q (w 0x1ade1e283c3058e 0x2e3c36d80bd0541 0x104444946bb87e6 0x1bde0b38b9c8daf) (w 0x2a0a38bc0930161 0x1aec554471f8582 0x1d261be83cd1686 0x13aa3b1cbcb0739))))))))) (q (q (q (q (q (q (q (q (w 0x35430e47658446 0x1da608581428c3b 0x1dbe5b08ae30789 0x25ba3b8c9530261) (w 0x94632477389fe 0x16a42f882b90002 0x34d2000c5bd0b76 0x47437a47758a42)) (q (w 0x20de67f84768eef 0x21a61bf84110735 0x224e19483251609 0x6b613081ad04c5) (w 0x8463fd821110a5 0x339a454c9210169 0x44408148b78946 0x22e621a89008207))) (q (q (w 0x21d21d6c4390759 0x14745264285850a 0xbe61c182f890eb 0x352a269c4b109a5) (w 0x243d248cb8a42 0xfc616c83f08f4b 0x2fa2480c51f1565 0xa1c1ac4917821a)) (q (w 0xd061a083f486b3 0x17421fac4e318c1 0xabc39344e38592 0x1b7614c86dc8ba3) (w 0x2452393c0db199d 0xa64676491581e2 0x1635880048533 0x28a437c1c910dd)))) (q (q (q (w 0x28e05a80ad042e 0x1e2210bc3331751 0x12d625b84b5184a 0xa9248ecca914a1) (w 0x53c0a6892b801a 0x31bc63986089283 0xa8c5f1864a9317 0xf9c2a449958542)) (q (w 0x3c406849a78a72 0x1e2a4e5c1350266 0x19c02f856f01a2 0x7dc23640d19396) (w 0x19ec34b865909ee 0x194a0fbc4ff0d32 0x2e9a3c5c105021e 0x85c1d749cb81c2))) (q (q (w 0x20444058b3d1852 0x5dc4e9421781ea 0x134c27849ff886a 0xfae1f5849089a7) (w 0xbba511cb8d08f5 0x13ca177c2f1061a 0x105c646430d8862 0x2c8c281896e89e7)) (q (w 0x1c3a526c0d908c6 0x78c59e4a4f90ea 0x206a528c80b133e 0x1bbc07a878f106a) (w 0x206e3e7844316ee 0x63c31386630971 0x3d40798a4d0fae 0xcbc23187af0dde))))) (q (q (q (q (w 0x186a197c7610fe6 0x290c1978b63019a 0x2ccc41e432f8fca 0x19d43538a9b097a) (w 0x19a444086671206 0x1c8c37784bb09b2 0x1ebc3f9832f0f82 0x129c3f682cd0fca)) (q (w 0x1f3c3b0881b094a 0x12e63f98062865f 0x12ee3e787c10ec2 0x2bcc17a846f0add) (w 0x10a43168adb1176 0x2a6c1fa8b1d0cd2 0x1e3c3f2846314be 0x1fcc2998867094e))) (q (q (w 0x26a432a85fb0f5e 0x1fb426c87cf059a 0x782237c8351756 0x1bba30dc17f0452) (w 0x12ec1eb872308de 0xcbe19787610886 0x1f3c39184b90f81 0x7b4551446f8ec2)) (q (w 0x117457983530c16 0x10a43168adb1176 0x2c743348a9b083a 0x297c2fd865507ea) (w 0x13643f289a908c6 0x12ec1eb8533094e 0x1fb4166846f0dde 0x1d843d787f31726)))) (q (q (q (w 0xcbe19780eb0f9e 0xcbe19784431069 0x110c197883510c9 0xfd621889f2865f) (w 0x27fc4e9833f1919 0xeb61ee828b075a 0x68c3fc89c703b1 0x11bc5a587ec88df)) (q (w 0x1bc20e8b070f1e 0xc7451686cd08b2 0xdcc1ee832f06d6 0xeb43e787230f82) (w 0x13641668660863b 0x2c1c3f6878f0346 0x1bc3a087e516d6 0x1cec51686cd07f6))) (q (q (w 0x1f0418e8c8d06d2 0x1f3c1ee832f0e46 0xf741fa8353075a 0x10c421b84f2863b) (w 0xf7418e845f0b8a 0xc7622188350e1e 0x1bbc68a89bb0f9d 0x14ba1d6c32f063a)) (q (w 0x1fb428c8443106a 0x119c52843f5875a 0x1f9466485850942 0x8fc15a80d91312) (w 0x1de41b980f50a32 0xf441eb87cf0f82 0xcbc1d687ed07ea 0x262215ac31d0dde)))))) (q (q (q (q (q (w 0xeb61b98adb1046 0xfd61b9894f1235 0x1fe41f3842b05cd 0x17ec426880b1056) (w 0xb9a22cc3730bfa 0x116448383570272 0x1bbc1fa87f3059a 0x3bc079832f063a)) (q (w 0x1f3c19787ed075a 0xc7437780d907a2 0x14b209cc3d70f82 0x4e424084a1106a) (w 0x4e63bc82b50886 0x4e43f28a431765 0x1f041b9877901b2 0xcbc1e883d70f9e))) (q (q (w 0x25b209cc31d0dde 0x150443986230a02 0x1e3a18ec0d9030e 0x4e609c82b51456) (w 0x215a15ac97310fd 0x3ac527432f9736 0xfe60a783f888b3 0x2672237c1670d99)) (q (w 0x4e43fb44b98492 0x25cc02983f68977 0x27541a4809f0446 0xbdc0038c1687ef) (w 0x13ce233887f156e 0x1284589846707ee 0x146412c8389074a 0x12ec3ed870f0fee)))) (q (q (q (w 0x23044f887288a5b 0x290c1b088571782 0x10941b987af0fe6 0x61c3f284bb0fb6) (w 0x287c3f6852d0fca 0xdcc25d87db084a 0x14b63bc823f0ec2 0x14b22a0c973156d)) (q (w 0x14b625d87db1a6e 0x1f6c3b0820f0ef1 0x2f9c3f6420f8976 0x66412885910b9e) (w 0x3ac22c826d047a 0x1fdc3878287041e 0x12ec3ed842501b2 0x83e296878f0ef2))) (q (q (w 0x1d1c69b8d0b0fd9 0x14b43c784bb0fb6 0x1bbc296878f1422 0x6142b7420f841e) (w 0x207c0f189a088b3 0x18c10744bb9992 0x1cc31c420f8fe6 0x41431c452d80f2)) (q (w 0xddc1734661821e 0x1d061c8838d06ea 0xe4438583170f35 0x17f45064747855e) (w 0x13fc26781888ef3 0x133e18e876a8313 0x1dae0978d230269 0x107c17a89590ecd))))) (q (q (q (q (w 0x8423b3cb0d0846 0x5fc4e647f9884a 0x2cec429481b89ee 0x13740cf8484903f) (w 0x208e1648a8689bb 0x2044405898104c1 0x219615e83a2907b 0x5fc4db8aa106bd)) (q (w 0x16cc0ec8a550332 0x29ba45dc071115e 0x22ec33c48c19222 0xd5416488b49177) (w 0x1124188854486ab 0x132c0e74311880e 0x24461148a9e839f 0x13c427a81fb0e65))) (q (q (w 0xc56189831483f7 0x1eca48dc407141d 0x9fc13d44cf899e 0xa62122c53f048a) (w 0x327a13dc8031016 0x237a29fc1f51242 0x2ea24a7c43b0872 0x2b22400c8011602)) (q (w 0x22c057496d86c2 0x267628b82a49303 0xa924d0c9ef135d 0x43c28b49c781be) (w 0x91e1238aac939b 0x27be3e7820f0f81 0x27c607480e10549 0x272244ec5371139)))) (q (q (q (w 0x32024e4c0d9080a 0x10c41fc49f3912a 0x69c4ee821287f3 0x69e140820b09ca) (w 0x2782105c6ad03e9 0x45c15242138486 0x11c1364117823e 0x15fc4b840498092)) (q (w 0x11e415d84d489cb 0x654250846706be 0xb7c02885168d5b 0x25c62ae878280a3) (w 0xbdc4eec4d512a1 0x12540de897313c3 0x6f62338bbb092e 0x894508c05302c9))) (q (q (w 0x275437c876516e6 0x2c5c22984f30692 0xf442508519037a 0x287e4fd878307ae) (w 0x287c28c8971144d 0xbb41ea8c9292e3 0xb1c42480591862 0x1464275887f0366)) (q (w 0xbdc1538361080a 0x1e3c4b887110586 0x119c3bf89fb0646 0xeec0b242c38942) (w 0x109411286f90f02 0x13ac43f8765083a 0x14dc26082f71032 0xd841618b05118a))))))) (q (q (q (q (q (q (w 0x27ec28c877f080a 0x119c4b887110f1e 0x87c0fa42c38942 0x1ae411d87350e3a) (w 0x1094354864915a6 0x135c3c7871b17f6 0x128423389710e22 0xf343c083db0db2)) (q (w 0x1e4a161c9fb0586 0x10f412742ed81aa 0x1aac352857b1156 0x23841c8424f97f6) (w 0x8940b286f8887b 0xee41dd89d50eca 0x110c28c84f31346 0x128423389710e22))) (q (q (w 0xb0c4fd83d5079a 0x1c6c60987808e37 0x25c438884d70f1e 0x1e7a38dc4a108ce) (w 0x1c4426b836113b6 0x22bc33d84a108ce 0x2fec39ac6a50d4e 0xf3436c878100e2)) (q (w 0x1c6c202877f07b6 0x1c4426b878f13f6 0x1d2c250846712e2 0xa6c58542c38586) (w 0x19c436f429b837e 0xb041938b048e37 0x12842338cd511b2 0x19b63368c02864f)))) (q (q (q (w 0x250a1b6c34306d9 0x19fc33b857b109a 0x2f4c547866c8f27 0x128423381b70b4a) (w 0x124e2498a8e9093 0x13ac17b88d90d59 0x25ca46cc4a108ce 0x88c4db829b8536)) (q (w 0xf3446c81bb09ce 0x278427548d993f6 0x1c4442485191432 0xad2470c4a108ce) (w 0x23140ca82f7000e 0x1284233851906be 0x119c15f89dc856b 0x13aa4a1c8490942))) (q (q (w 0x305c34782f71aaa 0x110c1ef82b51286 0x212446c89fb0016 0x1a3e25084670e22) (w 0x126c43f834d0835 0x2124470868f0926 0x119c28c871113f6 0x7d2249c2c30942)) (q (w 0xa6c43f468f89ce 0x119c28c868f0eca 0x7d214dc00b0942 0x1b8c1ea829b1326) (w 0x15744fd800b0942 0xf7c4fd429b962e 0x2c5c2ae829b024e 0xad415d89dc8537))))) (q (q (q (q (w 0xa6e25084670536 0x27ec0058cd9151d 0x1a3c43f42b58942 0x119c28c82b5092a) (w 0xa6e250829b0016 0x1f6a15ac2bf0019 0xa6c16142bf8272 0xa6e16188490926)) (q (w 0x144c35083bb0cd9 0x6dc28c826f04da 0x7d2137c4a51762 0x9bc11182c38016) (w 0x2074005891c8447 0x88e25281b70446 0xb845bd87f90b85 0x190c3208815105a))) (q (q (w 0x14dc271844d0b8e 0x336a137c361084a 0x8ec0fa81b3032e 0x1ae4249c4a50016) (w 0xffc203826f02ce 0x255c36c83611032 0x1e2430684a50a32 0x14dc14d87850986)) (q (w 0x88c3c184250f1e 0x9bc2b8877e84df 0x1e0c14d8785084a 0x2432137c2230f1e) (w 0x1dfc64984051182 0x9bc3c083cd07aa 0x1e3c3c1829b0f0a 0x17f43cf426f8446)))) (q (q (q (w 0x19c15980d503e2 0x10141b988c683e3 0xf543bf8781092b 0x305454a44e392ae) (w 0x1ae403681671492 0x20641ff84070926 0x3bc0798537084a 0x9bc26187890c1a)) (q (w 0x12943c784e30db2 0xd8414d87850a32 0x1ec2271c2230f06 0x18042b888c7058e) (w 0x1e041e6877f080a 0xa6c3c2851909c6 0x3ac11187830f1e 0x18c3c0426f84de))) (q (q (w 0x9bc1eb83d10efe 0x2f92111c2230f12 0x88e11184a50902 0xb1c20e8371077d) (w 0x10143008571118e 0x138e2c7891e84df 0x19b6118874f18cd 0x62350c36b08bd)) (q (w 0x88c3c2874b063a 0x1254107474f8536 0x2dc23d8c29b0f0a 0x275c3c147f98a32) (w 0x1ec63a786d90f62 0x1b6400583070df1 0x20763d887810e9e 0x20743c1826f0f1d)))))) (q (q (q (q (q (w 0x1b643d8878107aa 0xa6c3c285190e9e 0x41451b89948e9f 0xdf41ed800b021e) (w 0x26523d8c74f0efe 0x20761be832101be 0x20740a080e70959 0xdf41ed829b0a2e)) (q (w 0x1d3c3bf800b0f62 0x1ec651a83208283 0xa8a40ec0e50efd 0x51457d86b900f2) (w 0xfec1d182a713be 0xd8421285371032 0x20743d8838107b6 0x5043c0878f0986))) (q (q (w 0xa6c3c2800b07b6 0x1dfc3c182230e96 0x184c2fe41418e9e 0x6240ec8ad0f63) (w 0x2c6c06686271606 0xa9c15983a31093 0xfec1ff8407103a 0x109429b8a491032)) (q (w 0x1e24306878f0986 0x1c41b0877f0f0a 0x1e5c1f948c18e96 0x206434b841d115e) (w 0x14dc261836114de 0x145e08d85168f2f 0xb144e584890c96 0xfec3a48b430736)))) (q (q (q (w 0x1d2c3c2800b0f2e 0x1b64460878106fa 0xa6c11187830282 0x192e3c7874f0efe) (w 0xa9c15988490741 0x20741fd83ff080e 0x109429b8a491032 0x1c41b087890c1a)) (q (w 0x1e5e3c284c30e96 0xb24320880b1635 0x1c41b088b5089a 0x21262c08bfa903b) (w 0x130c294871109ae 0x1be2294c29b0f0a 0x23060b386b91622 0x190c40e881502f5))) (q (q (w 0x2a5422682b30556 0x144421285291182 0x1e043c784c30f2e 0x1b64038864b079a) (w 0x2c3c183610282 0x88c3a587890c1a 0x1d3c3bf829b0f0a 0x14643a7877f136a)) (q (w 0x5ee28c89b48283 0x16e43968a291865 0x229432f855d0186 0x130c36a800b0032) (w 0xf7438d86e5055e 0x88c14d87f907ae 0x27f40fa45298282 0x31e42f38b69047a))))) (q (q (q (q (w 0x1f7c3ce837313ce 0x1f12325c5690a6e 0x1edc240864b1376 0x36428c855d1366) (w 0x30c4d98a310f6e 0x2c28c87570aba 0xabc4a987788c97 0x157406186b50fae)) (q (w 0x504325800b0d2a 0x1d3e294829b0446 0x26cc35e83650cd9 0x14640c3855d0186) (w 0x14a432584c30016 0x1d3c14d82230282 0x14a44da87508a53 0x6411185190e9e))) (q (q (w 0x192e1eb8a2a8a53 0x267209cc5290271 0x9243924529822e 0x23ea392c1170a52) (w 0x1adc075898f03a6 0x70c37a41d380e2 0x222420e82c706e2 0x18063ab85710c02)) (q (w 0x206420e87770db5 0xd8429b8b4307f6 0xf341be85790e4a 0x1d8426186010ea2) (w 0x504111829b0eae 0x2224157848e8c03 0x1ade26184050afa 0x2c68547258dca)))) (q (q (q (w 0x1c3a3bbc1410e9f 0x47400c87798d2a 0x1c1430081410eee 0x50414d8777023a) (w 0x6ee0dd8cf48c03 0xffc00085af03ea 0x17ea000c4250902 0x445681f50376)) (q (w 0x29242128361080e 0x205c5b7400180e2 0x101400041bb8e32 0x1f7c3ce800b0376) (w 0x18043e283610fca 0x342a000c1410536 0x504005800101d6 0x33c02181ae8003))) (q (q (w 0x351c4678d211262 0x163c2dc89030262 0x6be038865f0cba 0x16a46328cf10b5d) (w 0x61c49882cf0c3a 0x3540d787f300e2 0x6ec67885fa8377 0x6be0d787f301aa)) (q (w 0x94c02e823d104d 0x161c2c5886d0b6a 0x1c3c14381af0262 0x61c2408b490fe6) (w 0x14643e7807106c2 0x180400086950282 0x3ac3a740018536 0xcba000c1410002)))))))) (q (q (q (q (q (q (w 0x27ba02ec87309fe 0xa920d7c389158a 0x12e44fb826d037e 0x1a5437783db0212) (w 0x6bc38d8779050e 0x6ee1438c88835f 0x5043008001035d 0x1c140848d0a835f)) (q (w 0x10944b6432f8dca 0xcba25cc5370f8a 0x2c14d8001035e 0x2b941d140018282) (w 0x20641fd80e51396 0x130c1ed897b0a6e 0xcdc58d414186c2 0x1a4420383ff1016))) (q (q (w 0x25ec29b8a691032 0xd84261874d0eb6 0x1b540f886d50ea6 0x18043b084c30282) (w 0x88c14d80010eae 0x50424a87508283 0x43ab87530ec2 0x6430082230536)) (q (w 0x6434a87548003 0x43e882230283 0x43ed81390536 0xc7437040018272) (w 0xc7437a41398f8a 0xbcc0308188835f 0x626157894b0cb6 0x172111c0e10541)))) (q (q (q (w 0x2d0a02ec2af030e 0x1574427429b9272 0x33f2197c3d10543 0x8d40f04601883e) (w 0x2d7c64e41e18366 0xe6a38dc1871832 0x33ea3a6c37d079a 0x428c8711133e)) (q (w 0x19dc13d86748e9f 0x1dde4b58b1a84f7 0x20542688b7b0e65 0x81c3bb86271006) (w 0x7c413d84f709e2 0x24e443244d18986 0xb3c1d9400d801a 0x14e446a473381f2))) (q (q (w 0x7a42a9477987fe 0x2c4c23c84d702fe 0x130426186e508ce 0x1094000823f0a6e) (w 0x22411781fe83d3 0x167c2b781690316 0x2b3417a8ba9089a 0x202c19b86490e66)) (q (w 0x1a4434c869b080e 0x7a444e85471032 0x412c860d0ef2 0xd8429b84250dd2) (w 0x1b8c25285790dc2 0x1bbc36f8bab07ae 0xbf460b40898032 0x119c589832307ee))))) (q (q (q (q (w 0x2f3a0c5c4a50a32 0x7dc40041e985c2 0x7a4348882d0d02 0x138426f871108c2) (w 0xffc203884909ae 0x96430683611032 0x109429b8001047e 0x62c3db81f78986)) (q (w 0x1ed43d980190f76 0x1f0436f84a516ee 0x7fe36f8a7d0dfe 0x14640ff89570111) (w 0x30ec0004089894a 0x123c53741ff8112 0x1f1444482af0986 0x101422187010316))) (q (q (w 0x27bc0ff838913de 0x1f0a0c5c0890712 0x1b3a0ffc6e116ee 0x2c371855d1742) (w 0x123e3ea806285fb 0x129417e8b770112 0x62e252818b03fe 0x98412f803f0009)) (q (w 0x1c940444005847e 0x62c19786e30dde 0xee41128164807f 0x13ac3b286cf0776) (w 0xc8c60b82f710fe 0x146401f84671626 0xcbc3718389094a 0xfe0c58bab0112)))) (q (q (q (w 0xfa044c4c30fd1 0xa9201fc18b14fa 0x1e4360418b821e 0x4fc0a289df0f16) (w 0x130c11f871b019a 0x1f443aa876d055e 0xfc00089fb1376 0x1842c18c7684bf)) (q (w 0x1ef43be88cf024a 0x197c2dc857b1902 0x1c6c23880d301b6 0x8fc12c860d0986) (w 0x1b8a030c187055e 0x1b8a092c25f1376 0x49609283d507a2 0x1f5400080610ed9))) (q (q (w 0x1c0a12fc03f0eaa 0x12840de84f307ee 0x146412f87d108ce 0xe2401f800104b2) (w 0x97e3fc8125824a 0x1b5437480610031 0x494000825f07ba 0x2c54372425f807e)) (q (w 0xbf62ae851907ba 0x179c5e08c790e81 0x18344268b810c0e 0xeac3fd447184b2) (w 0xbf4297455385e2 0x97c092855d0a32 0x2ddc5e686de824b 0x255c3da425f8aba)))))) (q (q (q (q (q (w 0x1b7a12fc25f0dc6 0x1f420bdc9d702f6 0x97c250817b0282 0xafc01f8519024a) (w 0x9841238264824b 0x17120a0c2590c1a 0x2aea0bbc3dd02ee 0x130c0f9417b8316)) (q (w 0xa7a0c5c537055e 0x1d345a180df139a 0x2aea0f9c37d1552 0x620bdc17b020a) (w 0x97e37a82478d2a 0x9442bd869d14d1 0x4fc0668019047e 0xfc000825f0216))) (q (q (w 0x3ac0b7425f87aa 0x1904416880084cb 0x112418583750996 0x10744a785431032) (w 0x27dc09f817b019a 0x183420287050216 0x1f7c29b800b04b2 0x271c09f417b86c2)) (q (w 0xdf4085851713ee 0x97c0bd87b70e0a 0x41ea89fb024a 0x97e08589f682f7) (w 0x24140a2852d1459 0x33409f889b020a 0x7cc3e0805d1486 0x1f940c3800b07f6)))) (q (q (q (w 0x7ce00c83d513f6 0x17f4066889b0f3d 0x61c52185d100ba 0x195c330405d8fca) (w 0xdf40b780e5028a 0x640f9805d0f82 0xf544fd817b0ec2 0x1f0202ec125007e)) (q (w 0x2b9c05b417b87b6 0x19cc32b83fb06e2 0x109438789bd03e7 0x5bc07280eb028a) (w 0x4940bd89ef0f9e 0xe244f7417b80ba 0x1a620bdc05d02f6 0x29e42be83390312))) (q (q (w 0x130c15785711112 0x1c020c4c361080a 0x128458984f307ee 0x14640c487c508ce) (w 0x1d4c221800104b2 0x1743d987c9007e 0x1d4217ec12507b6 0x5ec01f852d8d2a)) (q (w 0xf6c17e8125092a 0x1eda24ac01902f6 0x17409284950972 0x350224ac17b07b6) (w 0x1cd410c8d2f015e 0xd2402788930ea2 0x13cc60b8c3b17f6 0x135c59880071336))))) (q (q (w 0x125423384a11626 0x412c851905fa 0x1740928443007e 0x1f12057c3db02f6) (w 0x30ec3a987c90312 0x174092803f0002 0x8bc0b4418993f6 0x1fec27b844d1752)) (q (w 0x1a6c416867b0c92 0x14dc0f486910d32 0x16f42cc84e1084a 0x183442484b309be) (w 0x20641ff840704b2 0xd8429b8001084a 0x8be0bd84c3024a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16711999542),(1,93702598165064096694992915),(2,767548819398283230912360677397),(5,163),(6,8043753310768690528389),(7,9187514495383337353363),(8,968374537145335967),(9,119860593524871),(10,8191322743263112454289),(11,119860593524883),(12,52),(15,99143871148965503710101574),(17,210022760947806),(26,15503532199),(30,99143944944950097314693188),(31,136904701190168),(32,6936816843473419098913175859511300),(36,104465886683271),(40,40878466961410820707946165641032302727),(45,180324604715015),(46,1121523315237920792),(48,37782843027611083434532905),(49,92915846799445),(63,7748727289708029658852625431715862),(66,92369178460297),(67,1071984270166769830),(68,229256563826773),(71,8707854109071898083461),(72,13221625997),(79,74357461319992923332534415),(80,67102983763327300746215558),(81,62871743390167550533894278),(85,4612122915424159850521),(87,1121523315372138520),(91,193520556802135),(92,155037179535383),(93,124824616366432827151122451),(96,4685803661178187157829537433280644),(97,140749770604689),(98,29319845686869884097708052),(99,9076816013241821159579),(100,563009333962194992),(101,117110270582931),(104,123622995615119366364069913),(107,210014908694575),(125,210013029621815),(126,10939588632),(127,25994340335139282386731012),(129,824242854582845526),(139,118209782145156),(145,196819494387799),(146,136904700592152),(156,68916667609091838711341097),(158,7969682573058819367045),(160,767554863178799545422083964932),(163,216057927393298),(164,1657385142790660173),(165,155037515333659),(168,8117549264022321381516),(169,855771350442352782),(171,8154397726069541183630),(173,68007944116079295816859781),(175,999888188389671062),(182,421967749017621098016838501415330152333316),(183,118761551241366),(184,8302025743299115630788),(185,197370525311070),(186,120960574849171),(187,9445854485756463653017),(188,140745877807205),(189,1121523311076933656),(190,4612172463818771497045),(193,4612109404625277739030),(196,75264155639634360479162392),(197,68726255485013),(200,10773348923201055662084),(202,11275640964),(203,8560316167684638425253),(211,128461577598983638876569647),(213,14646958014196714102790),(214,767611684168060962188527058950),(215,6198817633038575771673),(221,100616455315591),(222,609138438975003873309862838440),(224,563006585048932437),(225,8191322758108935544991),(226,1035923583082487942),(227,70126183859670450447646854),(229,563006585048907817),(230,32039744336092707045056537),(231,1657393387718156329),(233,4990007617582793082260203461935129),(234,1477237308465479748),(235,8191210141727354732689),(240,1044962118888399012),(241,51512574883901990418802218112551149618),(242,75263639013719353637257352),(244,63140865403073974915611321311773081646),(246,1787965337627672585),(247,1806001728584532012),(248,3984951636813498490885),(249,4381527883091963990737558717521942),(250,1425570),(251,5050894465307572598210773339791413),(253,911157118285149348113598971920),(254,1387168612171005997),(255,9187523501475093987352),(261,140749770604694),(262,202315508604967),(263,8322211925),(264,210015110283311),(265,15385134050510213914643),(266,463918595743858696),(267,562164084249966782458080325710832329916441),(268,16040706225),(269,180877045629008),(272,999917878961578119),(273,7859209280796557885572),(279,9187518964340697522200),(290,229252134264858),(291,8389435433),(293,12987070831177568526416),(294,140754132795554),(295,37782990583550375119724580),(301,4612109407375734775863),(302,124825649622825273462874167),(303,972895727683575941),(306,118761551241239),(307,7181353014),(310,104465886920854),(311,74356907868082182910910549),(314,2892057),(317,111527318024108413041164292),(322,100617059377302),(324,12819120287),(325,1013428126947205273),(326,56631359103008),(330,8302007727797671501972),(332,881516675039932465394288345092),(333,972894631594934405),(334,3689794720588882346055),(335,887298196832829572),(336,1121523315909525673),(337,950348591616016516),(338,9798992004),(346,1031444175261311109),(348,11953940565911115702276),(351,16711123040),(353,174),(354,125358017388676),(363,193520556802127),(365,8191327264457945718919),(368,208915598884909),(369,126457663250566),(370,14056914439506230026321),(371,32039855016569794759639046),(374,2150158270771006118239077379776518),(375,99143871148965503038455812),(378,15053020595190753755202),(380,9076811514592278274183),(383,12618009843415246102553),(385,4501469476429635403846),(386,1044961022799651012),(387,8523409190178344132761),(388,68916889267328125742186644),(390,9445746396066469290143),(392,114860939934234693262360653),(394,1711436586065436741),(396,1932099771653791756),(397,1044961022799651021),(398,454910295165706265),(400,8412688192243149996164),(401,1044961022799323269),(403,9187519006129857929349),(407,1121523315909517481),(408,202316515500080),(410,15054263590886797008958),(411,27716673615),(413,1842030525603495980),(414,128452427041132916653998094),(416,9187487476534352683215),(419,8191327264458147291289),(421,15436669071),(423,131401304367238),(426,3579091736498683510792),(428,999917327058460826),(431,1121523316177797284),(438,131406673617100),(451,228706606628926),(453,563003285574426644),(458,8302016714654820188293),(470,31133049971380634846961686),(478,69521167678161807717236870),(480,999917878962077846),(483,3121521),(501,56494339993990114379708428226505752596),(502,1477234008789426183),(503,124826092304153396034289690),(504,70126220951342823417462991),(505,1121518367436087494),(506,31133049971388881184170004),(507,609138741169542768072821629087),(508,1126023616599310495),(525,74357129229051205103542439),(542,1481734860644581396),(543,4612140932570844307476),(544,1121520016569286852),(556,123615100264526885496700934),(562,222108194734179),(567,648586522572103705),(568,4649875535349972517949877382022667729516273670),(569,1481744757457207334),(579,1261090910469521416),(580,123160269267102),(582,194070715285542),(583,1008899231706701909),(584,262472306053458114634320543810),(585,1121523316110467217),(588,1040457422433755271),(590,9076770979995400183955),(598,1121514519011033236),(599,563010433473847383),(602,229260389081170),(605,2743307479841811695590117005474710476214681620),(606,6912983127),(607,972861642219069575),(610,463926290647785513),(614,980559736200540834082450784297),(615,7896161282199799537689),(616,766327098276616451696929212334692220584961894597752176656),(617,7464233776522707238867563194990636),(618,1941708),(621,196819494387791),(622,1612345298024521769),(625,1950141653927010324),(626,3910993502292410744876),(628,16040902862),(629,16040706222),(630,1585320401322582033),(633,609136625549371946672504357032),(642,1909593318791725106),(647,1130524467044843668),(651,8523368657784919023751),(660,69823436044574058253271172),(662,7822176160716503547957),(666,210014103363639),(670,126457864577158),(671,729670560540360840),(672,4990047236500344315688310736748678),(673,29319919527918515348176916),(678,15385147558008279416877),(679,229256563998828),(681,945885326543316805194851999752),(683,67299104108408413215215053980158861333),(684,210013231112254),(685,463918595878543422),(688,1751936540138848260),(689,10920936392636995239961),(690,1769950938648330244),(691,1787965337157812228),(692,563000536660877332),(693,1751958533056086060),(694,1823994134176776196),(695,1842008532686258180),(697,1878069770264682516),(698,8265069183311872639112),(699,124826203002631686776643639),(701,3547445),(703,1769972931565568044),(704,210563859578960),(705,14647097636781151133702),(708,3449113),(710,3514649),(711,3547417),(712,127005875232918),(713,3318043),(714,3350811),(718,3318049),(719,3350817),(720,51509734935509093791522631834990166022),(721,3219749),(722,1121522215793647785),(725,3252519),(729,3449129),(730,3481897),(732,3547433),(733,14352044320389790793794),(734,14499618272979467206722),(735,1783483730447679532),(736,14794766178158820032578),(737,1819512527466643500),(738,9445854485756463677593),(739,14942340130748496445506),(740,1860043277261529129),(745,563000536660877337),(748,14020912673430744506413),(749,1400645875143065608),(751,3137847),(754,3547447),(758,972894627433259077),(759,11363649242107861958661),(761,3252549),(763,3187015),(767,3023177),(768,1540284404982276118),(769,235850613440520),(771,224307217989731),(772,1878068121400131634),(773,14610298737421724516418),(774,1491011),(775,1711554783766814797),(776,2535563671855448907461402672087084),(777,1878069771338817604),(778,7895895594564756512854),(779,7895967656007152246870),(781,1044928033422975013),(782,14499438108649850052614),(784,391859900516835353),(786,1153058409174204585),(788,563003285574426694),(790,3514711),(792,3210116313280386867225),(796,80273342496892),(797,113260906021007),(799,963850593599782998),(802,118209782268051),(804,3514721),(805,136904298897591),(807,1035908187637710950),(808,4612100396325907234836),(809,1008886589873487968),(811,7969952822022145908869),(812,3449189),(813,3481957),(818,3449191),(819,3481959),(822,3984857030433857282065),(823,307042076661112988414421516332),(824,1121512867729973332),(825,8117540287059971874949),(829,3481969),(830,127006345191574),(832,1860053722890649650),(833,1391626030229389320),(834,1031448572636463213),(835,6247244621162274576897000062631940),(836,6247244621162274576897001472032774),(837,83572548050968),(838,136354073264332),(839,131407143362722),(841,209464347951152),(842,68726255165481),(847,3137877),(848,9445746396616225038481),(854,9187519006129656234116),(856,548888),(857,1387137825576951828),(859,68726255525973),(861,75263823593770421912248452),(868,262472306053458114634186285122),(872,1941645),(875,986405427054018700),(877,1121518367436087446),(878,14648255077280829849604),(885,13134644787066249322537),(888,1585320400853245984),(889,812155164624347527336851349525),(891,1261061223655587857),(894,1878069770264682532),(901,1531279404348096532),(906,7969961830873688367239),(907,7674638255618497020039),(908,1585320401323090000),(909,37782658411533966114103316),(910,75264155684703894810968198),(911,8449599695888791535749),(912,1950105371587026969),(913,1121520016568819836),(915,3136315816840482070533),(916,123314344747336099095494722),(918,83572547723273),(920,238047958835236),(924,13208364209364596613161),(925,1153045214430691535),(926,59485103001838242485635442527357485100),(927,1121520014555685026),(928,102762605791365006471888902),(930,10920936384940078211079),(931,6896289168210393001981406527668228),(932,9187478468785342161058),(934,1121517267924459716),(935,41376927459830160175256884833294090265),(942,2150098843603716468584700197396484),(945,8117526774611486359576),(946,16040706239),(947,1010265462141159845005101645856),(948,972895727683575944),(949,1012719580152844817852717539348),(951,74357424381469331744276617),(952,10330933365181262250004),(953,30528439411059537521967124),(954,8523251546600273862791),(955,56826646987983072070371289755791048708),(956,563003286044237904),(957,4058720597062372016160),(958,2150098843603716459575852614696964),(969,13614079969752927993876),(973,32039670540121858879045636),(975,180326417072136),(977,27808430103891370167156756),(978,1013422626704621701),(979,27808430103891370167140360),(980,3579082725450399875080),(982,136349240836228),(984,1481753004130213956),(990,169328750534692),(997,1720442134777831503),(1003,1878056575655387161),(1008,8302025743299115614367),(1016,262474118076930293647676858374),(1018,188023401308247),(1021,210015110283326),(1022,1860096053819924562),(1023,11437445226701668032534),(1025,3416421),(1026,4058770140507771895876),(1027,1387155418031472665),(1028,1387155418165714969),(1029,3383639),(1030,26297162157935633918795784),(1031,1481735960290443286),(1032,3383607),(1033,25691961310803128658108438),(1034,3416445),(1036,37783433354953239219109968),(1037,111229625031189143929356325),(1039,63473172372309037777039007370652794924),(1040,210015110357054),(1041,1477234009930588168),(1042,12987985061900783452168),(1044,1396149973036736534),(1045,1531274456680013844),(1046,3383679),(1047,3137917),(1048,84122774044758),(1049,4612235518062315143248),(1050,141303955292256),(1051,71335183677961896652873934),(1052,563010432869728304),(1053,93695551441256352915464217),(1054,15237402456538739040278),(1055,4612122915425703338009),(1056,3137889),(1057,4501469478079372591136),(1058,3121461),(1059,1855536379099480096),(1060,4612181473766536831056),(1061,26296165957179615255666708),(1062,3416405),(1064,1878030185027371028),(1065,210015110414430),(1066,3449173),(1067,25692699239112873404039188),(1068,14094852763866106617878),(1069,89071113330823),(1070,29319845709414273399390228),(1071,210015110414398),(1072,999899734335545494),(1073,262470492037476332793191841836),(1075,140754200232119),(1076,120411020501188),(1077,210013633888318),(1078,3416373),(1079,111233277801860082050605073),(1080,932341889620869256),(1082,1121496924475875478),(1083,15237433991081509568534),(1084,3514709),(1085,684600475916083224),(1086,309517956370694817696558039095),(1087,9076843046387410649286),(1088,3383655),(1089,210013231210558),(1090,8191327264456335212694),(1091,10920756244804012417049),(1093,495447641426477104),(1094,26296165957176866208161800),(1095,118207768879236),(1096,118208439959606),(1097,1121523316177870989),(1098,169882936098908),(1099,4612235508163019046932),(1100,8449599696438547349637),(1103,1955571067137730707464),(1104,118757524570245),(1105,12545173129390964776980),(1106,13134568224770857803817),(1107,163284859355184),(1108,936837792666845320),(1109,3449175),(1110,1477224662806372377),(1111,3449161),(1112,2892105),(1113,3579082725450534092808),(1114,3579091732649788833800),(1115,1040457422299537541),(1116,1013428127954034847),(1117,111532594378455659948875801),(1118,3800421122591674408982),(1119,2150190453584585897409895756611588),(1121,208915598884965),(1122,1044961022799610052),(1124,1661854653530554404),(1125,1071983720276738231),(1126,959382182504931349),(1127,10920927384338228887560),(1128,990910679707459717),(1129,4612235510914549940301),(1131,4612235510914415722528),(1133,169328482099236),(1134,11990861078954968186946),(1135,1026940575633997924),(1137,33249260505569135985737753),(1138,4501501006573151379494),(1139,1396149973036736550),(1140,136904298651801),(1141,2695479),(1142,1265562078530912276),(1143,1724931989905834064),(1144,28412966863738020437475350),(1145,105015642619928),(1146,1044961022798831685),(1147,208915598770268),(1148,563005485268828192),(1149,2951794321361308139528),(1150,193520556802080),(1151,8560320698774472663204),(1152,69823657410009289765150852),(1153,3514697),(1155,1477224662940590105),(1156,140749300842655),(1157,1585320401456857105),(1158,1531279404817883156),(1159,1531279404817883218),(1160,936828446616625201),(1161,4706086072895540145821421006397460),(1162,3800277004653611393031),(1163,972895729294188679),(1164,117658348167263),(1165,4612172460518827204656),(1168,11879596177),(1169,436900845599621152),(1170,180326148710470),(1171,14647012062339038109700),(1172,180326417088580),(1173,981897982155833478),(1174,563003285439946777),(1175,1026913082406707240),(1176,1477234008789426201),(1177,3984960646211910934569),(1178,10330559516384881221654),(1179,1261029338288168967),(1180,121510330744965),(1181,8302021240249244057759),(1182,8523409190731657134287),(1183,2531609),(1184,927853684095934598),(1186,12138340443856163864596),(1187,756695457309204614),(1188,31133566403653505653219348),(1189,3481929),(1190,93095405637101061159690290),(1192,1062977070778040488),(1193,92368640614409),(1194,29319845686869884097691656),(1195,1121531562716471449),(1196,15053020599039849799746),(1197,170980971102246),(1198,14508622639543973983731720),(1199,1261030437799796756),(1200,10920927384338228887577),(1201,1265559329550417942),(1202,972870439318790277),(1203,75264709114053204440154264),(1204,1860016886029533206),(1207,30528992813381748808515604),(1209,117661570228358),(1210,9076811514592278274198),(1211,69219231389185426411004063),(1212,972894631594008597),(1213,963862685744357416),(1214,9224480046622218576019),(1215,8560320698775009263749),(1216,7674638247921714266245),(1217,1261030437799796758),(1218,10330415389651463372805),(1219,74357719601440902302318798),(1220,10330559516385485201430),(1221,567659611894114294978831787170373013356594),(1222,68916889258320926755881092),(1223,29319919473851127208026134),(1224,1261021641035644935),(1227,1661854653530554376),(1228,972895731307806868),(1229,9076843046387410083975),(1231,8377244302933689243461209767206937),(1232,1720571877149884486),(1233,69823731201487537983512728),(1234,1333091880732508185),(1235,208915598663771),(1236,15237506057473788264470),(1237,180324604715016),(1238,8449622214436684669076),(1239,210014909030494),(1240,3137895),(1241,1153058410315129045),(1244,187472101801992),(1245,16711950551),(1247,941321048845680688),(1248,9076811514592278274246),(1249,29319919527918515213860884),(1250,74961592143371466979074180),(1251,959350843269759108),(1252,37782510923167361879416857),(1253,120960776315027),(1255,1612345297286389801),(1256,463918595878207510),(1257,9445746394417134698655),(1260,33551491928950896100589612),(1265,29319919527918515347783700),(1266,2535563674877837207445473226784809),(1267,5839118384),(1268,24025817155),(1269,140749770719394),(1270,202317388111920),(1271,14363033724),(1272,14295408774),(1273,37783433282871452972195881),(1274,1153045214363582679),(1275,118757524684933),(1276,193520556818524),(1277,136904701681880),(1279,9445746394417134674079),(1280,1121520010662830181),(1281,126458065182804),(1282,63777072713835864866758788),(1283,563017030879019056),(1284,3800484172986658922516),(1285,4612172462718655832132),(1286,180324470497288),(1287,563009333223882800),(1288,8191250689517163757703),(1289,1612349146651090982),(1290,12581143367518601535526),(1291,7674638255618496987271),(1293,202865264607240),(1294,463909247747497992),(1296,14094924861596077187166),(1297,70126147137343280272146580),(1298,1022646678062650957788982468678),(1299,1153058410315161769),(1300,684626311486185496),(1302,79173159100457),(1303,954842291477291049),(1305,8302025743848468373649),(1308,1112507869511753861),(1309,563010432869408785),(1310,2535576055185145854442073225543724),(1311,1612349146651181143),(1312,972878135497531540),(1313,125352647761989),(1314,3023129),(1315,16644448272),(1316,5839118344),(1317,1396149973036507155),(1322,1333091880732491801),(1323,74961370777932934717628548),(1324,196819494412358),(1326,11437373169107428777991),(1327,1612349146651205719),(1328,10330568524684251570196),(1329,1603350193733673028),(1330,23892623427),(1331,3113067),(1332,25502392421),(1333,208915598762076),(1334,208915598639163),(1335,208915598712924),(1336,227057540644958),(1337,1117010915759415428),(1338,210014908588079),(1339,238047824592916),(1341,1540282755445891091),(1343,74357719601440902302277839),(1344,3210102794234831904775),(1345,990910129817288852),(1346,1955580069388444942356),(1348,999917878962077719),(1349,972895723387936791),(1350,609136020532996765649718132870),(1353,3579091739247529984008),(1354,3579091732649654616072),(1355,540419908405385789073630399235132445892629),(1356,2951785314162053398536),(1359,936845489248256133),(1362,14942340134597927993410),(1363,14610298741271156064322),(1364,1121517267924459668),(1367,3579091711206761898004),(1368,819708464737198134),(1374,4501501003276764282912),(1375,7674638264415529607308),(1376,6493970066010503446663),(1377,194072191680574),(1379,1261025489527685127),(1380,4612235510914549981264),(1381,3456759802610970293228846808983953707041439748),(1383,1107986125593895081),(1384,140754200223897),(1385,1585320401456799761),(1387,563009333962178640),(1388,6198822165229935296552),(1390,233653603532848),(1391,972895729294188692),(1392,463918593596334088),(1396,1540298698834763798),(1398,118757524643973),(1399,1477224662806241285),(1400,609136020532996765652402487430),(1401,195719848419405),(1402,972870438916137095),(1404,4058720595962860273696),(1405,118757524668551),(1406,15385147574503235821645),(1407,3726490030009114501128),(1409,15385071001762416369684),(1410,1121526065091354820),(1411,1153058408905498777),(1412,9076770979996407218326),(1415,4706086072895687719774011890827344),(1416,140748361293969),(1417,1121527164602982497),(1419,140754200355045),(1420,7464233776522707283905759834374210),(1421,56826646987983072070380302455355416580),(1424,549498535080083536),(1427,463918593596399633),(1428,180324470562833),(1429,1477234008789426193),(1430,3137865),(1431,549495785898360864),(1432,4990064567963310287404147288637574),(1433,15089828501747556081668),(1434,210014103625815),(1436,68725986926624),(1437,262472003526792244406432153644),(1439,169328482099220),(1440,1121520017173348568),(1441,990910679573217413),(1443,118758598451333),(1444,15301476419),(1447,1121520017173348505),(1449,3579091711206292094993),(1450,9187514498681872752846),(1451,77379554463060768196911254),(1452,1387155418434150425),(1454,9445746394417134690449),(1456,9076770979996205965462),(1457,1121520012542263444),(1458,8301967182756440096913),(1460,4501446951832146821140),(1461,1153058409308528856),(1462,1873519987390619665),(1467,136904768757913),(1468,68726389719107),(1469,208915598770235),(1470,17180385329),(1473,1544801748974714930),(1475,1950087779065298964),(1476,9076798002144061571207),(1477,74357424381469331744546969),(1478,1022438075987951764),(1479,1121518367436087431),(1480,563006582968270886),(1482,1121531562515169449),(1483,74357461301979076927676551),(1484,9076770979996205637767),(1488,140748831080607),(1489,1130525566757953671),(1490,999903581552459799),(1492,262470492037476332793527459884),(1493,136904701575337),(1494,15435694147),(1495,1153047959786766438),(1498,7932955736241568268438),(1499,1153058410315030681),(1500,126457663250599),(1502,70125593671962976278880422),(1506,1013422626436186257),(1507,11879653538),(1509,119311306506264),(1510,9445854497302006997205),(1514,1396146124611772457),(1515,3210116308882340356121),(1516,1878069770600489028),(1518,1022569303526504009374862876676),(1520,210015110357086),(1523,227056064118822),(1525,1121515609998917656),(1526,136349710721158),(1527,549495783079452719),(1528,252559716987521837668862312452),(1529,1612345298024448007),(1531,8412679160296561352741),(1532,202317522280496),(1533,1720443784515035223),(1534,972870438513442949),(1538,1008926177124515936),(1540,196825936879717),(1541,210564866326620),(1542,1153022121666142361),(1544,990910679572709459),(1547,8560320698774942482564),(1548,11363649242107862130708),(1549,9076843046387410387110),(1550,8191327264454321799303),(1551,262472305979671137239970709570),(1555,9076870067985173766183),(1556,11437373172956055117849),(1557,202317522141229),(1558,4427119889657407211445616782257457991342301188),(1559,1153045214564909269),(1563,716156463525953590),(1564,1062977070778040357),(1565,563003285574426679),(1566,118757524660360),(1567,37782953658532082238308398),(1568,11437445230550093045801),(1569,114861530230045052840542285),(1570,169328750534676),(1572,1031445275444158597),(1573,1955517018993661739016),(1575,972878135497531528),(1576,1391638675888308249),(1577,1612356293946564646),(1578,10330568516987066195975),(1579,14647106643980540108804),(1580,1612345298024652847),(1581,10330568516986596392967),(1582,1531279404482338836),(1583,59847953106111429574983815),(1585,1878056575655624724),(1587,1333088032106160145),(1588,14315123807345938309124),(1589,4990064567963310287404147288637573),(1590,8707854109071898083473),(1591,227056332455986),(1592,202317387915335),(1595,1783483730447704105),(1596,119688268305299409180672066),(1598,1035923583082487951),(1599,11275640973),(1600,1387137825644060713),(1601,15237573608719084118071),(1602,1540278906819895303),(1603,9150274191577006022788),(1605,195720251220053),(1607,1035947774888738918),(1608,981897982156013608),(1611,1008889885857849365),(1613,262472003526832783400886222854),(1616,1117016417612955807),(1617,999888188389638291),(1618,1657381293090275375),(1619,11363433067675876753413),(1620,12819292322),(1621,122056462246035),(1622,1720577375983206447),(1623,2535563671855448907461402336337926),(1624,54500497985454437489163651991176626182),(1625,140749770662050),(1626,1116993323573371012),(1627,9445746397716005118097),(1628,77380403053827703516528799),(1629,70126147029229947958919301),(1631,136349105725449),(1632,1116980129031184516),(1633,1117016417277452433),(1634,3023159),(1635,15827698275141298602004),(1637,124807321936022),(1641,8412404431376664789092),(1642,70126147164368727669645445),(1643,202317522370637),(1644,127005875298466),(1646,123709890871443),(1647,136904701649065),(1648,2951794321361308123144),(1650,1612345298024587311),(1652,169328347611155),(1657,125358352932996),(1658,124830114095222513684111382),(1659,7748727293939270622022410609287230),(1660,124830151204845509595815961),(1663,1031444175731146949),(1664,188022595969046),(1665,8265100695865148883040),(1666,7674561686727914750087),(1667,12618072893808955547667),(1668,1076480171736342663),(1670,1387164214258737193),(1671,154485075124244),(1672,2029380556482165260308),(1673,116011228913830),(1674,463918594066292761),(1675,1112510068535361684),(1676,51509734994936261081140763764432666646),(1677,1153058409375506585),(1678,1261089810957910024),(1679,227060359159902),(1682,10330415394599735599109),(1685,24696938576),(1686,15089733919008555704326),(1687,8560320698775747829966),(1688,14966120535),(1691,6913007703),(1694,24696938593),(1695,8486430124843791212694),(1700,136354543165655),(1702,1035947775090065607),(1703,567044548113810799563835556045),(1708,1008922871676461140),(1710,1612349146650828807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc11782470ea5 0x7ca117c17b00ba 0x2bec09f8cd301d6 0x1f140728425028a) (w 0x27ec02e822f0f6e 0x5ec09280af0312 0x1b3c1b68a1680bb 0x8a45148b050576)) (q (w 0x109442488390982 0x2cc44cd84d70886 0x412c83a51626 0xd8428c84a108ce) (w 0x49401f805d0daa 0x1b52057c05d0dde 0x5ee01f86ef048e 0x17436f80af0dca))) (q (q (w 0x2bc61d86ee815f 0x2be02e81250002 0x62616c843b07e5 0x2c3a0bdc05d02f5) (w 0x119c01f83610a6e 0x1b9458984d70942 0x1bbc09283fb02f6 0x101458741f380ba)) (q (w 0x135c23386ef0a6e 0x128402e803f0dbe 0xa7a117c1251626 0x1d3466a89cb00a2) (w 0x96428c8bcb06fa 0x1284233803f0002 0x2bc37086d3045e 0x1740bd86e506c2)))) (q (q (q (w 0x1d0201fc1f3024a 0x23fc1af405d8342 0x4961578750815f 0x86427582250161) (w 0x7ce009892a82f7 0x7ca117c41d07e5 0x91e20b8cdd081e 0x7ca14fc4cf0f89)) (q (w 0x130c50541f3802e 0x11ac32d850485fb 0xd5c63882ea8693 0x305a175c6770bfa) (w 0x6f623381bd18d6 0x182c1afc4df0ef5 0xce4248436d954e 0x128423380ae8673))) (q (q (w 0x126c1fb8496815f 0xbf620282fc881f 0x206220bc6b70e1d 0x107e20f83ff0a72) (w 0x108c164880f1045 0x12e62648aa4892b 0x7b46458aa70895 0x3b41ad865b0c86)) (q (w 0x1e9c42e861f109a 0x964306890d0f46 0x21f42aa435b855e 0x183434d86a90a8a) (w 0x14d4225c53704b2 0x133e30c882d10f2 0x119c00388b70a81 0x21fc10f8bbc8a83))))) (q (q (q (q (w 0x1d5210cc4eb0432 0x17ba10fc7d1063a 0x7b42b8c985127e 0xdb407680f10ace) (w 0x8fc12c860d1026 0xd6c1fe840306c2 0x19c2b8436d81b2 0x6343c984f08ae3)) (q (w 0x182c2df84df098e 0x17c2f181ac898f 0x249c49a8a990b1a 0xa042b884c70b56) (w 0x100c1fe836d04fe 0x8fc12c860d06b6 0x17721adc36101b2 0x159c0d6837718c6))) (q (q (w 0x96430685ab124e 0x131e3b9885686db 0x249c1b685871321 0x9fc14085bf0fae) (w 0x36411f82590c1a 0x23ac179436d831a 0x15e6078805f1052 0x1c2c2ac8af30f35)) (q (w 0x179442688030d56 0x17fc10645598bba 0x239c0958bf105e6 0x15e42ac8a4b04c2) (w 0xd8412c860d06da 0x8fc06c84c706b6 0x4c2106c4c7031e 0x15c2130c5e30b1a)))) (q (q (q (w 0x4a4131435b81aa 0x16bc43688111832 0x1c411f88cf0b62 0xdb63418c188253) (w 0x1dc22acc5170e05 0x5722b8c3fb11da 0x78c4cf415d844a 0x18c440485cf1022)) (q (w 0x1941b641e3847e 0x137c5d4457d81aa 0x2d840c481208ba3 0x146400480070536) (w 0xfc093800104b2 0x1c3a090c37d079a 0xc8407086390a2e 0x626090837d079a))) (q (q (w 0x4840c48bab0d59 0x2eac3b04189879a 0xfc4fd87e5063a 0x83214dc0190f82) (w 0x12043f28a43063a 0x3643f98001047e 0x62400c803f0f82 0x13ac3b2815c841b)) (q (w 0x305c0a6811505ee 0x119c24c83230c72 0x31c0b0415d8942 0xedc1dd83b90eca) (w 0x57423384f31346 0x49c00082590a32 0x110c38784a1007e 0x83458981890536)))))) (q (q (q (q (q (w 0x576697817a818f 0x3044e58419002d 0x163c56381ac802f 0x626038836c8183) (w 0xc9c356420d8dea 0x1c1214dc3cd1756 0x3ac1528517041a 0x3341be8b09093a)) (q (w 0x83416f8222841b 0x6411f85190642 0x2eac1be803f0002 0x48414d83cd0016) (w 0x88e4968018841b 0x78214dc00b0d1d 0x65e0d98235032e 0xc9e25281e18586))) (q (q (w 0x64496852d0f6d 0x8340638327007e 0x1284233895086db 0x1b4416c815c876f) (w 0x412c851909e6 0x5761db84a108ce 0xfc51788bb09e1 0x13040ae86bd06c6)) (q (w 0x2c4c26b8443076e 0x5761b6820d0392 0x15140bf8b870d39 0xedc29b84c11226) (w 0x12842338001047e 0x101400c803f01b2 0xdb406381c902ba 0x6449680c682bb)))) (q (q (q (w 0xee405040c7807e 0x534697887f02f6 0x1bfc17b8893022a 0x2eac19182a5182e) (w 0x146406387510932 0x1284233820d0886 0x2860ae836d1626 0x274c1e0833f11bd)) (q (w 0x3ac382843513fe 0x1cec1b88570818f 0x1c120aec93d16ba 0x31c0ae88df13fe) (w 0xfc00c80d9063a 0x31e1e8855d13ea 0x6be3ab89ff035d 0x10cc16c8a8902b9))) (q (q (w 0x27d406381af1922 0xf4401f801901b2 0x6401f821f0aba 0x63c616860a818f) (w 0x10042ee82eb031a 0x62c04484c70812 0x8fc12c860d0986 0x6406c82bf0002)) (q (w 0x1f4415787d5007e 0x1c0a063c0c7065e 0x21fc1dd83b91946 0xc8c3298c1705ee) (w 0xcbc24c800b1756 0x128423383890a32 0x135423c415d818e 0x128423381af815e))))) (q (q (q (q (w 0x1b0411480b4841b 0x17542da8c6714aa 0x5fc63f894704a6 0xb7c16c8d2f041a) (w 0x49c12c851909e6 0x3641c48001047e 0x1284233803f0032 0x576063815d0eaa)) (q (w 0x8361e8855d16d5 0x194a063c0c702ba 0x2eac02883f1002e 0x1ed41e6837d0242) (w 0x119c250820d0e5e 0x31c00082590a32 0x3842ac8652802f 0xf341be81210642))) (q (q (w 0x14600b80c70f6a 0x11040908cf308bd 0x4861e8837d082a 0x117c35e83530cd9) (w 0xfc0f982470d42 0xa843a8855d13ea 0xfec4df415d87a2 0x2d7439d845d145e)) (q (w 0x1574261815d0866 0xf441508751030e 0x157409087b70032 0xafc063801700a2) (w 0x2c0c5b640178142 0xe8c35080cd0d7e 0x18fc67988690026 0x4e3e284151396)))) (q (q (q (w 0x2d0c074837f0019 0x2fdc3e284c30026 0x2dac22f873b0ea6 0x6420a83d71756) (w 0x157400b87cf007e 0x12940cb81f48027 0x1cac14f875300a3 0x2c5c00b803f0026)) (q (w 0x1a3c10c40138aba 0x119c39585190143 0x4c3e18b130942 0x1ab427940c7802e) (w 0x31c598800707ee 0x412c85190e02 0x1f0c58984a108ce 0x124c063c0170026))) (q (q (w 0x4c3e181670d7e 0x1d4a090c017007e 0x1f143e781210d2a 0x48600b8019018e) (w 0x2a9c34884df14e1 0x2ce42a383ff0c16 0x1834067856711f2 0x14dc26181f104b2)) (q (w 0x151c4228b3e82bb 0x13842c080d6832f 0x5740cb41f18502 0x25a20aec4c30a6e) (w 0x4cc47d85850086 0x4840ae80f100be 0x1f3c0008019047e 0x1f0c1b0803f0f92))))))) (q (q (q (q (q (q (w 0x5c06387c50026 0x13dc10385c28027 0x19ec2ec8b7b09e2 0x17742f0886d102a) (w 0x12cc42440178986 0x24dc5f840c78026 0x33c2f2858f04c6 0x7ac53381970d3a)) (q (w 0x9643068481096e 0x6400080f5047e 0x184a078c03f0026 0x6b42ee801705d2) (w 0x17c30e856d0b52 0x9643068133025e 0x48611f835b0986 0xaac27d8539042d))) (q (q (w 0x205430985d91186 0x18342c3858510da 0x4820aec4c304b2 0x3d40ae812f019e) (w 0xd6c34a80f10d2a 0xfc009823f0902 0x3c626180190002 0x1464090c55d1799)) (q (w 0x1c356412f8942 0x4c1d284a11662 0x412c851908ce 0x33e4212884682bb) (w 0x4c01f8001094a 0x1d440ae8b1283d7 0xd844e481eb0eae 0x4c07880010032)))) (q (q (q (w 0x36425d41eb807e 0x119c250812f0ea2 0x8fc28c87570eaa 0xfc00980f50032) (w 0x1874688420d8002 0x1c7401d81ad0b52 0x183424082630332 0xe9400c823f04b2)) (q (w 0x401f801301ea 0x157451341ad88ce 0x236c0bf81ae842f 0x40d685dd10da) (w 0x3c40f5820d094a 0xa820d6c4670032 0x344406c87b707ae 0xfc00980f50032))) (q (q (w 0x8340d687d10002 0x2ea0d6c0f103d6 0x5b436e837b0296 0x2a5c2c9884b030a) (w 0x96430685bf0b86 0x2044131819b1016 0x1eea05dc23f01ea 0x31bc3ea8373025e)) (q (w 0x6411f87df1a7a 0x102a0a5c0010026 0x18d423287670aee 0x33c2b3856d0ade) (w 0x34440c285490992 0x1ef429d8b5916f6 0x320452e814b0176 0x2054408867b0c9a))))) (q (q (q (q (w 0x16142c5858f10da 0x6b403881330b0e 0x964306848101e2 0xfc00980f5047e) (w 0x307a078c0190002 0xbbc1bc879f0592 0x11942f88c830572 0x1324067856d0ac2)) (q (w 0x2dec59f81850a92 0x2ec3de853b16b2 0x20444a58c8114ba 0x16142c5886d102a) (w 0x8fc12c860d0b0e 0x9fc614414b80e2 0x16ec63441ad9022 0x6be24a83ff0f3e))) (q (q (w 0x15b41d784651705 0x102c1678379134e 0x15242f8863305de 0x241c27781d883d7) (w 0x7ac2b082cf0342 0x2dec2a484c9035e 0x6b434885af0bf6 0x8fc12c860d0a76)) (q (w 0x33c07a898900e2 0x6b60a58a6101aa 0x17cc2b382cf05dd 0x16bc2fd81d918ee) (w 0x96430680bb0efa 0x314464041af80e2 0x6ba0f5c22d0302 0x298406a8989019e)))) (q (q (q (w 0x3d40f5814b035a 0x111c419414b847e 0x4c01f83610e9e 0x5fc42541ad81e2) (w 0x6f43dd80af01b2 0x12840d687d5025e 0x12dc25987df08ce 0x12040e4814b0962)) (q (w 0xfc00082590a32 0x2be00c8013074a 0x31bc1eb84151821 0x78c34880cd0f76) (w 0xfc28c8a67032e 0x640008013047e 0x103a0a5c4b70962 0x12840a58709006a))) (q (q (w 0x14643ef875b08ce 0xbfa01ac013074a 0xb841ff88631156 0x1124188827f0d4a) (w 0xa045fd86910c82 0x14dc67c84250156 0x135c1b082590c1a 0x2bc01a84a11626)) (q (w 0xd601f80130002 0x2c01a80510ead 0xc9c3ab4035815e 0x6cc0fa4051815e) (w 0x289c2ae8703081e 0x2c00983a50a32 0x1d520a5c4a108ce 0x78c0a58751025e)))))) (q (q (q (q (q (w 0x4c00080190a32 0x1442508467007e 0x7da01ac0af006a 0x4c00c8361018e) (w 0x11a40f040518986 0x4843a840af806a 0xfc000851903c6 0x31e05780130032)) (q (w 0x1d541b0897b0e9d 0xe9401f80af018e 0x2be01a84c30026 0x62063c40709a1) (w 0x1d6c01a801303ee 0x364663865c825f 0x484092875108d6 0x3d428c812f0eaa))) (q (q (w 0x64000803f0026 0x2bc23080350986 0x218c16789248243 0x2dec53782810fe2) (w 0x1a6461482630bb2 0x17942bd83371206 0x195432e865b06f2 0x183423583490cbe)) (q (w 0x130c07a823f04b2 0x337c09041258a6e 0xde40c68ba88243 0xcdc3408c2911b6) (w 0x1a7434885e50af6 0x14dc09282ab14d2 0x8fc12c860d0902 0xfc00980190002)))) (q (q (q (w 0x4843ea80af08c2 0x1d42028c03500a2 0xfc00083d70c42 0x2be25280130032) (w 0x2f743a8841d185d 0x65c34880d901aa 0x2bc261853714d2 0x400c84810aba)) (q (w 0x129401a803f0026 0x31c40c40af80a2 0xd8420f8537084a 0x2bc3aa81670986) (w 0x183402884a50eb6 0x6400080f504b2 0xd401f801301e2 0xd600c80350d2a))) (q (q (w 0xb2430583e70a95 0x13fc54083b10ace 0x229423682ab09f2 0x18bc32f869d0532) (w 0x15f40c380cf0e62 0x96430684c30312 0x572028c0f5047e 0x4c1d289ef0392)) (q (w 0x2be01a82bf1626 0x2c4c05780a10ec1 0x2c28c84670942 0xd415f8013074a) (w 0x3432057c3270143 0x3ec26640c78b9e 0x31c405882d0c02 0x9ec09481a10ace))))) (q (q (q (q (w 0x9643068425131e 0x12542be83610fe6 0x1d840c480cf00e2 0x1f9400980f5015e) (w 0x8fc01a82bf0142 0x601f80190002 0x2ea009c1fd0a8d 0x16fa01ac23f1902)) (q (w 0x18346408b3f152e 0x305a01fc23f04b2 0x157461740a18646 0x2ee20a89ca815f) (w 0x31e1c281150785 0x20f2078c51b1381 0x19d40a1825d01d6 0x136450e84f500b2))) (q (q (w 0x2c4411486b506ca 0x1d6416687131212 0x4861ee86f50002 0x15740908b070e95) (w 0x49613f88288243 0x2872094c4150e75 0x242435a89530452 0x43ac87131622)) (q (w 0xb3409086d50aba 0xe6a090c0010eb2 0x26ec3a9412f99fe 0x2f82090c6f50242) (w 0x88c36a414b91de 0x1d4c1e683d50ea2 0x1d5400087591a6e 0x7a0aec7610242)))) (q (q (q (w 0x1d5200fc4c30992 0x62600c8121125a 0x4243a98c3b0e95 0x1d544fb86f50216) (w 0xe2a0d0c15d0242 0x68456c813f019a 0x1b540ae81210eaa 0xdc42a141ad8312)) (q (w 0x8841e2841d035f 0x10140d687530a36 0x374152804b019a 0x68456c8143027e) (w 0x1d540c486d502ba 0x4843aa83610242 0x192437841898dea 0x109c21088630896))) (q (q (w 0x136429b8abd17de 0x10643a641a1880a 0x58c4908156835b 0x25ec085816e82af) (w 0xd9c0b3814b0daa 0x4843aa80010eb2 0x6f60c4875102ba 0x1d4a0f0c7130511)) (q (w 0x43ac81e39a6e 0xd0421d815683d7 0x324435a809903d6 0x1c4c20c8411037a) (w 0x6243a881210eaa 0x55e37a81e107f6 0x10e45908cff125d 0x1d4c3a4841d0876)))))))) (q (q (q (q (q (q (q (w 0x1d6438983611a6e 0x55c37a85370002 0x6243a881210eaa 0x6f43a681e2837b) (w 0x4843aa80010eb2 0x55e0ab81890ea2 0xa9457c891112a5 0x4541b088b30daa)) (q (w 0x1bd4163834b0216 0xfcc28d837d1712 0x10744bd83410db6 0x10642088abd1922) (w 0x1d6426c875507f6 0x1d440ab85370002 0x576090815d0312 0x43ac828d0ea5))) (q (q (w 0x2cba0dec1210eaa 0x1c4c0de8749083a 0x1d5429b80010eb2 0x1d44090815702ba) (w 0x63c4b741218312 0x4843b04157856e 0x57627d8abc8243 0x4c20c4c10b027d)) (q (w 0xc22033c06701aa 0x2a0c38f82bd0dae 0xef20c7c9390116 0xd1c44283c100aa) (w 0x16640b540558222 0x138453a84f4837b 0xc541ae82f283c3 0x7ae2f5828283c7)))) (q (q (q (w 0x1ee20fbc831027d 0x17120fec7bf0002 0x32b40f4420d8aba 0x155419c87fa8433) (w 0x309c178421f8a6e 0x60412b422383b2 0x464089863e848f 0x104420c81f28227)) (q (w 0x98c5ea875c84f7 0x9fc2d0428d847e 0x98613082628533 0xa3214fc0d5194d) (w 0x6140c088e704fe 0x30fc20388328543 0x109c19d886312b2 0x2fbc4ad827f0842))) (q (q (w 0x14dc26c82a111ca 0x1f242ae87cf0f86 0x1f1c0c081a30f2a 0x20843e742b78002) (w 0x2694114829304fa 0x17842f285b50d56 0x68c3ca87c90542 0xade15b80010f8e)) (q (w 0x16fc2da87450acd 0x14dc1468bef0bc2 0x1f1c0d187950f92 0xa7c12980cf0002) (w 0xadc3e78c810f7a 0xa842b1428d847e 0x173c2ea88110b6a 0xaf60d1828d056f))))) (q (q (q (q (w 0x43e387950f92 0x2ea42bc856685d3 0x13242658421154e 0x9ec419814b065a) (w 0xe741b082a707f6 0x157429387c3073e 0x1f3c29b87011742 0x1cac3e482e90ea6)) (q (w 0x1f1c26c850b0f2a 0x33c06a80cd0002 0x2fe217fc0d90f66 0x15ec33d88db0c36) (w 0x239435586a70332 0x43e384d91042 0xc2629b82e90ea6 0x20b42e18aa517c1))) (q (q (w 0x65c2e784c90996 0x2fbc184827f167e 0x14943e787c30a6e 0x1d4c3808ba10aba) (w 0x1cac3e482ff05d2 0xbfe00087c70f2a 0x85e10b84a712cd 0x49c10b82e90ea5)) (q (w 0x1c0210bc38905fe 0x1f0a174c72b1742 0xba42ae87cf05fa 0x1f1409c82af0ea6) (w 0x1f3209cc127042e 0xfaa10bc7c311d2 0x19dc42688150c1e 0xb2c27a883905d3)))) (q (q (q (w 0x1afc0358a1d06ca 0x30c06c87530452 0x1b8400c873f13d6 0x1cac3e482170f9e) (w 0x1f1c26c84430f2a 0x762035c55d0002 0x1afc0378365114e 0xa4c0fa82290472)) (q (w 0x1d4c0d188e504fa 0x7fa11cc4d90e56 0x8e400c84a70272 0x1f3c29b81790f8a) (w 0x157400087c70886 0x1f343d9806b0f02 0xf2c1be812e80d7 0x4e62ed8262825f))) (q (q (w 0x190211cc3d90529 0x39c44c42958b92 0x21dc03f83b285fb 0x152203fc82d1016) (w 0x2bf45d442ff983e 0x68c331822d11ca 0x136429b873913ca 0xf22184c4290856)) (q (w 0x228a188c3c508a6 0x11f2191c86d109a 0x20cc0a284c10052 0x14dc26c87c306c2) (w 0x2edc3e387cf0aba 0x142c28887cd0002 0xbf416083fb073e 0x8c409c41f783ee)))))) (q (q (q (q (q (w 0x6407581a3047e 0x1afc10b8b630f02 0x9c03e86150ea6 0x43e387c300b2) (w 0xf7445040098012 0x1aa004c4430012 0x1f1c500806b8e46 0xbf63e687c50002)) (q (w 0x107427a83530419 0x16bc2dc85c90cfe 0x8a40a1805903b2 0x239413e82931062) (w 0x157400483dd0a6e 0x110c10b87810346 0x43e384d90ea6 0x314a004c7cd00d6))) (q (q (w 0x1ae2f088e50cce 0xbf400484a703fd 0x263e681270886 0x7fe0728b470641) (w 0x1f14106c1c117d5 0x43e38a270a5e 0x5f6261817c842f 0x4ec13882490c2d)) (q (w 0x49c3e78217051e 0x85e3e680090f86 0x9ac5e381e517f9 0x7d20f2c07d04d2) (w 0x85c08181e5159e 0x7d2081c7cd0e56 0x1cac0818137050a 0x70407287b283cb)))) (q (q (q (w 0x7942d287c5042f 0x43e381030f9e 0x40e3e680090f86 0x1f0c00082170f8d) (w 0x2e543e287cd0012 0x26c46ae41e58f9a 0x133c5d487411042 0x132c2648421084e)) (q (w 0xd8426c8ad70296 0x3340f28beb080a 0x1f1c09387950f92 0x1f3400487c30002) (w 0x20820f2c1030f02 0x10842138ba91816 0x2b5c0a584cb0992 0x2fac1b084050a6e))) (q (q (w 0x49c3ca87c9172a 0x40c3c080090f86 0x40e3e680010f8e 0x243e181270419) (w 0x1f3400087c70f8a 0x2b5c2f68804841b 0x13640e087b306c2 0x1f14231820d0986)) (q (w 0x43e381e50206 0x1f3c3e680090f86 0x20845ec86a28207 0x109c23b8ba9054e) (w 0x52c26084cb0842 0x284202830b1066 0x129c3128d1b17d6 0x1f240bc87c506c2))))) (q (q (q (q (w 0x1e0428481270f2a 0x1f0c3e785370a3a 0x43e384d90012 0x185a050c7cd0206) (w 0x149c0a1813f01ba 0x79608187cd0142 0x41c30b8965038d 0x40f281011062)) (q (w 0x28429285270a3a 0x28638081030f9a 0x1ae0d1806b1881 0x1ecc5f580e503ed) (w 0x682081c7cd024e 0x167409380a502d2 0x40c20289f30b86 0x1f0c3ca84c50f8a))) (q (q (w 0x1ac13f823f0012 0x14dc5f7875309b2 0x28400087c70f9e 0x283a0d0c7c90f9a) (w 0x8c41b388390972 0x27cc2e181a10d7e 0x2fbc13f8103080a 0x131429b806b0f8a)) (q (w 0x1f2411f87cf09b2 0x1d4c00487c30f2a 0x1f3400087c70142 0x218463e81648343) (w 0x71e143810904da 0xd840a5841d1232 0x1f3405080010f8e 0x79600487c3080a)))) (q (q (q (w 0x1f1452089190395 0x1ecc5f5810301ca 0x243e1812703ca 0x43e380a10ea6) (w 0x62004c7cf0f9a 0x2600487810342 0x61428084dd0d0d 0x28612b82510302)) (q (w 0x1bba081c22b1949 0x20b442c41a188de 0x315469641e59016 0x32d466541f78ed6) (w 0x486090875e841b 0x1210bc3610495 0xbe4171400581b2 0x3c628d83d101e2))) (q (q (w 0x80e53a820318a5 0x3c6000830101e1 0x1d02124cc590e79 0x10dc65b424b8b06) (w 0x1a340008c8e84d3 0xa161a18a7e84d7 0x63a0b9c17314b1 0xbec1b7418f81d2)) (q (w 0x25e42a4428f8602 0x28445f8bf285f3 0x14041208243030a 0x1dfa050c25104ae) (w 0x10140fe42439562 0xbf624080010fee 0xc0622787210c99 0xc9e06a80651895))))))) (q (q (q (q (q (q (w 0x218a0aec15d13c5 0x129c23c41498292 0xce606c8a84865f 0x4821a3c10f02dd) (w 0x107451d41e783ce 0x1dc11086c10242 0xd26087814300e6 0x1cda1b1c4050dfd)) (q (w 0x280c5fc40fd81fa 0x27dc03b82a486cf 0xf5428d8b9486db 0x41408787ac86f7) (w 0xe165ca8120821f 0x2bec0a280290549 0x280c25781fc8737 0xec603b8120875f))) (q (q (w 0xece11f88bd0241 0x3f448489eb0df1 0x28721dbc1270002 0x48435c83b980de) (w 0xb3437c8ba11622 0x49c00080fd0f0e 0xf741db822910ce 0x8a40378ae0876f)) (q (w 0x30c4f581210d82 0xedc3e987831966 0xede093800101fa 0xd8429b84251591) (w 0x202c02043b7876e 0x18a41b087190c82 0x10941c580d301b6 0x642028373024e)))) (q (q (q (w 0x10740e387028083 0x43e984bd00c6 0x1043c1855d0faa 0x30ec020c3b70aba) (w 0x2e84500870480c7 0x1574093800101fa 0x15745d78b77094e 0x123c093800101fa)) (q (w 0xc2425e40d380c6 0x1ac43e987d5059a 0x48403181270002 0x3102031c04101a6) (w 0x12d440882530532 0x7642d885af10da 0x2d8c0a180cd00b2 0x68c1d980eb01ee))) (q (q (w 0xf7412c81270d62 0x6411f83731502 0x206c50641c78242 0x16c42fe867703b6) (w 0xd9403789e708e2 0x14240e387e70d8a 0x8a4254852f08d2 0x407e89091622)) (q (w 0x15741ee8537024e 0xdcc540806316ee 0x48400c8041047e 0x31e4415429981a6) (w 0x33413e855b142a 0x315c1148b630526 0xecc16681c701d6 0xa6438387090346))))) (q (q (q (q (w 0x409386b10e4e 0x8fc069812106e6 0x18c2ae80410032 0x18e20e88388083) (w 0x13645f089b10e71 0x3c4fb82a481a7 0xf540008111122e 0x27dc25f82a4838f)) (q (w 0xa661ea8001001e 0xc260e484a90a61 0x2428d83d50002 0x2a321c5c4690082) (w 0x2d1c418814300ee 0xecc0078a048767 0x105c5a3810b0ed2 0xf54093800101fa))) (q (q (w 0x48402080090a36 0x3c1b643b38716 0xf54000810b0ed2 0x4082800e86db) (w 0x2804381400f87aa 0xecc1dbc0010e0e 0x241c5812106da 0x3340d7438b8082)) (q (w 0x42c3b481890ede 0xf54000814b0e0e 0x101402080090a36 0x88404041af86c2) (w 0xee2040c76913ee 0x20438386af0462 0xf5400083c1058e 0x1bc09c42218242)))) (q (q (q (w 0x1abc11f81a30462 0x3ac08586f90e0e 0x6409080550442 0x1c1202ac3d50002) (w 0x223a09cc37b06da 0x4e402a829915da 0x241ea81af083a 0x1f4a02ac38b0082)) (q (w 0x1e0a0d7c0011376 0x97c152438b9376 0x14bc2ae83490e06 0x3c02a81af09b2) (w 0x10400483d50a36 0x13d42e48674801f 0x4841108a2d083a 0x71c1b682990f1e))) (q (q (w 0x1fb426c82bf06c2 0x106387810b0002 0x3e007820f0012 0x4085876f0ed1) (w 0x9b202ac51b07aa 0x1fb20d7c6751a3e 0x10400480011a6e 0x34dc0044041857e)) (q (w 0x245bb8d58838f 0x3c0fe837b094e 0x28bc03180808443 0x2fac085829906c2) (w 0x136437f8d370012 0x104093855d0f6a 0x3c0fe82210242 0x27945be88e480c7)))))) (q (q (q (q (q (w 0x24166853709b2 0x4840d1806315a2 0x10409386b10442 0x19c43bf81fd0f76) (w 0x5e40204063801e 0x3c0fe80630f6e 0x241b686fe8103 0x24cc0908001075e)) (q (w 0x64338877f0986 0x1ed40fe80630f6e 0x10400780810aba 0xdec1be81fe801f) (w 0x3c1ed8d370012 0xdec4dd87d080c7 0x142c07283208103 0x1f442ae89b31472))) (q (q (w 0x104261800f07b6 0x2cd42158ba882f3 0x1364416882117c2 0x15244bc825483fb) (w 0x7f434885cf03ff 0x1e0c197823f02fe 0x2e542ae85090a16 0x240bc85a50c4a)) (q (w 0x132426580630102 0x1ac425884c10986 0x3c1ed8019024e 0x1f42031c0410a6e) (w 0x2e542ae84f106c2 0xa9c2858a63176e 0xf6c02083a3073a 0x15141fd80e5001e)))) (q (q (q (w 0x10434886550cea 0x129c3824081801e 0x41c38183b716ee 0x2403b8bfb0286) (w 0x37c07386bb054a 0x104093800101fa 0x189203bc00f07b6 0xe0438183210aba)) (q (w 0x2bec09f82a50202 0x37e00783db17fa 0x4e41be8c09077d 0x37c21280090a36) (w 0x220400783db00ee 0x2044168be1083a 0x10429b84d900c6 0x313c0248d0280c7))) (q (q (w 0xf6c3c187031482 0x7cc61b8b5680ef 0x5dc51c86f9081a 0x15744d9864b169e) (w 0x2f8413e841d00ee 0x3c1ed80411042 0x3c1ed80ae8103 0x1c0c1438076815f)) (q (w 0x3c20e80af0f06 0x13fc13283b480ef 0x3c1ed82cd147e 0x199445584d900ee) (w 0xe2a03bc0810d4a 0x2428d837d1716 0x3c1ed800100ee 0xdf402a870280ef))))) (q (q (q (q (w 0x310a040c00f1376 0x30fc43188150cea 0x10a43318881045a 0x34c24589e50856) (w 0x49c35887d5059a 0x2be0d184d90a6e 0x21b440a82f9167d 0x1ce41d58be081fb)) (q (w 0x177433186a304c6 0x3f2083c1a309b2 0x15744d981070a16 0x9fc0408009015e) (w 0x1dc11f8bef00d6 0x14dc00783db0032 0x18c09084d90082 0x223c16084ac80ef))) (q (q (w 0x154382816f01ca 0x3c1ed8d370012 0x10403181210d2a 0x71a02ac01900ee) (w 0x1dc007805506fa 0x1444342881880ab 0x195c4ab84a907f6 0x28e45fe86730056)) (q (w 0x24327839b084a 0x10429b810b0202 0x2bec0a2816f06c2 0xf6c000805501ca) (w 0x1540008707001e 0x37c57a89c68083 0xf6c2ae89b31472 0x353c1354063801e)))) (q (q (q (w 0xc3403184a90252 0x15744d9850b0e0e 0x15402087d316ee 0x3e00783db0002) (w 0x3012020c0e50471 0x208202ac43b0872 0x20b45bd82e10492 0x19dc33a88151102)) (q (w 0x2b5c278840707fe 0xd8429b84c308c6 0x101c56b406389b2 0x47408940778992) (w 0x15621a80548103 0x106a057c00116a9 0x3a400640df8a1a 0x3f641f820e801b))) (q (q (w 0xd52080c25b041d 0x36c0ab41078846 0x44e103820281b7 0x1d1a094c18502d9) (w 0x8d409041398962 0x5b611d812082af 0x4820bbc4a70241 0x8dc09041798946)) (q (w 0x7760ee8120838f 0x48203ec07d0241 0x1d4090407b80f6 0x6c60d8812080eb) (w 0x4820d9c1b30241 0x6dc09041b98372 0x64e0c98120836f 0x4820dac1b50241))))))))) (q (q (q (q (q (q (q (q (w 0x7240e2412183be 0x6560e48194838b 0x12aa042c1c90109 0x72425441df8392) (w 0x20e0e4808283fb 0x126a0e4c19508f5 0x233412b4203836e 0x13f44a642078dfa)) (q (w 0x130447b854707f6 0x2054103817f08fa 0x80e2908202840f 0x224413681b103e9) (w 0x88612c811d050e 0x2fc20dec61d0379 0x10e02182cd00ce 0x354098801d04a5))) (q (q (w 0x19e04b8162803b 0x109c22281e110c5 0x1b9a0b1c537080e 0x2bfa11ac001001e) (w 0x268211bc06f0462 0x5c211cc6a90cd2 0x5b405a417186fa 0x16340988059197e)) (q (w 0x8fc07a82530bae 0x25cc029867c8477 0x95a029c2031952 0x48c335857b019a) (w 0x1e32101c4610f9a 0xb8442f8ba9041a 0x1c3440a86a70512 0x10ac21486630cce)))) (q (q (q (w 0x14dc25e812309b2 0x1eac3a187ef0fee 0x26aa091c4610fd6 0x2e32106c6cb197e) (w 0xbdc41b82038406 0xaec0b887eb05f6 0x9261eb83290826 0x104c15d81710405)) (q (w 0x774126420387ae 0x1fac3a1820308fa 0x9241eb83290576 0x5545d2821483bb) (w 0x2343658cbf06ca 0x1c3422987430512 0x1f343f583d90dda 0x77420982bb02e2))) (q (q (w 0xb409141dd87ae 0x7740bf847d171a 0x5c43e6830b0652 0xb61eb84130576) (w 0x1d0c1448d3102c1 0x1d40ba82a48247 0x5b41b580b500f6 0x7a20bac4130576)) (q (w 0x2c9c52487f50226 0xc2c26087f70a6e 0x1e320eec7ab0fde 0x3d40cc820384da) (w 0x136410a848b01d6 0x1c3414487eb059a 0x17ec44083650e86 0x1b2c3f582cd041a))))) (q (q (q (q (w 0xb400c4249997e 0xb615d84130656 0xbec0168cc30491 0x5c43e683d90dda) (w 0xb61eb84130576 0xb436881750491 0x104c15d81710f9a 0xb61eb83d90dda)) (q (w 0x2fc05e81230145 0x1c5a041c2a50106 0x20c38680a39242 0x1f343a181c9171a) (w 0x9c511408382e2 0x20c45480278052 0xf5c3f583d90e86 0x220441681dc8053))) (q (q (w 0x17f42fd88151016 0x77c01486cb041a 0xb3417b831f0da2 0xf64376802d00e2) (w 0xaec0b887cd0fd6 0x319a014c3d70826 0x181423f85b902fe 0xb34365820d03be)) (q (w 0x1fac1ec86ed005a 0x104c15d81710f9a 0x31b2016c02907ae 0xaec014802d06d6) (w 0x71c55f40298826 0x2d402280b0805b 0x20440928034808b 0x4cc2c3858510da)))) (q (q (q (w 0x1c43e687ef01ea 0x1d0c66c40838dda 0x161c43682068163 0x14541d080cd026a) (w 0x1c3414380b104ee 0x1484038846701d6 0x643fb80830f1a 0xaec0b883d90dda)) (q (w 0x20e1eb80290826 0x262c58d83a705dd 0x202c4368071053e 0x2572058c60b0be6) (w 0x170c06b82050412 0x34042e380b10482 0x202c416894b05c2 0x161c2c2858b102a))) (q (q (w 0x14dc52480830266 0x1fbc23483890616 0x1fdc03884810f56 0x5c43e683d90dda) (w 0xf5c01484130576 0x32fc44640838032 0xe0415181510146 0x1e3411d80cd0742)) (q (w 0x1b440bf819300a6 0x20dc18d801908f6 0x1d0c17b808302f2 0x104c15d81710f9a) (w 0xbec1eb83d90dda 0x2032041c02908ce 0x126c2fa82c70572 0xa8c01d81b90ade)))))) (q (q (q (q (q (w 0xe8428583710702 0x33409680d5019e 0x1f343a1823b0712 0x14c3c640b18f56) (w 0x1b440bf81930162 0x20dc18d801908f6 0x11a418582f702f2 0x119c17d87430576)) (q (w 0xa9452380448163 0x2f605283d701c2 0x1454151877502a1 0x1d0c28783a112fa) (w 0x10a43fe40bf8a42 0x307c02b867506f2 0x283c0df809f09ee 0x32c15281f51492))) (q (q (w 0x8c41b2870d196a 0x2fc05e86cb010a 0xc2c19584c11952 0x1eac3a187ef0712) (w 0x2c403882fb08ce 0x1bb43fb84430106 0xaec0b887cd07b2 0xa429083d70826)) (q (w 0xca40ca847c80af 0x20c058846700ae 0xf5c1ec86ed0052 0x15e20982bb02e2) (w 0x27e194802f08f9 0xe604280e90071 0x27c17b817b1195 0x21fa042c2bb08ce)))) (q (q (q (w 0xcac042803908ea 0x15c0038973013e 0x20c058846705ee 0xaec0b883d90dda) (w 0xa429083d70826 0x7bc0f5833480af 0x8340f08b3b0676 0x19fc29b87bd05c2)) (q (w 0x21b440a882d1206 0x16c42d785b70b72 0x11f4118817f03b6 0xd4c661831f0d96) (w 0x1fbc185825900ae 0x1c417d84670f56 0x1bb43fb80830162 0xaec0b887cd07b2))) (q (q (w 0x15e1eb80290826 0x16bc43687bd0069 0x8c40bf81db0b62 0x330c18f86cb08fa) (w 0x21603887ef05f6 0x11f4195802f0329 0x15040198d16805f 0x2afa019c475032a)) (q (w 0x1e9404fc1f51242 0x1d0c1ec803901d2 0x281a01cc6d107ae 0x1b2c11883650a6e) (w 0xe0415181510146 0x13043fb87430742 0x343c53040bd8da2 0xe405e80bf819a))))) (q (q (q (q (w 0x1e34042802f0066 0x119c3e682f700ae 0xa404180b105f6 0x1bb420982bb02e2) (w 0xa600c83d707b2 0x7fa017c43502bd 0x130423381791872 0x14dc53485470fc6)) (q (w 0x50c08682a48067 0x1241524039987a 0x144c67b40398072 0x3ac136827304fa) (w 0x202c29081b719ea 0xf640b74049905a 0x944010819080af 0x168c2bf82410f7a))) (q (q (w 0x245c06e82a48043 0x20e0888adf13ee 0x21620e82c71341 0x2c60da811f04d9) (w 0xdf45848b611a7d 0x3a435d40bd8a46 0x106415d83a281af 0x4465788b08821b)) (q (w 0x5e4233819312fd 0x17243648738823f 0x13643ea87991102 0x48c2e788088247) (w 0x34a091c4090802 0x46c20e83c5058e 0x4961be851b171e 0x8ba0a8c2c11331)))) (q (q (q (w 0xaec0d6415f858e 0x50a02ac70300aa 0xd2c0b2416f8762 0xdf408841758782) (w 0x11c0258b088223 0x53442d82a4808f 0x1f62025c16102ca 0x116417a417b801e)) (q (w 0x65661f84c90f7a 0x11e20d6c0751581 0x118423187d102ee 0x95a0e3c0010fa6) (w 0x258c62d41c98d06 0x227a0eec0f305aa 0x7ca032c065030a 0xa920efc30d086e))) (q (q (w 0x7ca0f0c3b100fa 0x114059808d012a 0xdac1b481f2808b 0x7d2022c045012b) (w 0x1b8a059c29302ae 0x46c62f417b82f6 0x7ae16f81b900ea 0xfb202dc2cf00b5)) (q (w 0x276426941ff85a2 0x81e4908394840b 0xe2104c21d0389 0x134104403993ee) (w 0x13602681c4843b 0xa92117c23f1901 0x6b203ac07500f6 0x63c0f982a5011a))))))) (q (q (q (q (q (q (w 0xd2c50882e2831f 0x8ee074871e835b 0x282124ccff1505 0x2c2126c361039e) (w 0xaa43cf40b1850e 0x13d40fd8ba90152 0x2a613f82811856 0x946270822b17f1)) (q (w 0xd7a12bc11d0415 0x30ac102425b884e 0x19342718b08840b 0xd84491844d058e) (w 0x2f2c072839c84bf 0x3961be83a50dda 0x652132c10b0e19 0x1c7c3f14195819e))) (q (q (w 0xec49b82a512c2 0x4d406680cf01fe 0x16cc2c48d251306 0x9ae03887ab074a) (w 0xa92139c43b12ed 0x1a8c5104293829a 0xd5c61f42998cc6 0x32626c80c91072)) (q (w 0x21c4022808b0549 0x2340f9404580ea 0x1d46618045016a 0x25d428383f8808b) (w 0x68c15b40b58706 0xa842ef87ca8547 0x8fc622825310c6 0x8bc29b8bef0346)))) (q (q (q (w 0x8e448189308543 0x2c6452280d0856f 0xb56301823881a3 0x2b61a5853d0159) (w 0x8b40c088c913d9 0x13640d1806b1752 0xffc15182a085c7 0x1c3c37c8709080e)) (q (w 0xa8613987070c1a 0xbe63c781cb0f09 0x1c1a186c95b0ffd 0x1c540dd82c7056e) (w 0x2e643a4841d0002 0xf341fd8aa913e2 0xc7e005837d0a36 0x25243f281250e09))) (q (q (w 0xbe61e682f9047e 0x1f743c3823f0e35 0xc7c15082f90fda 0xa9c3a4841d0002) (w 0x2aa44f880cd0e9a 0x932150c00b07f6 0x1a9c2bd86650cf6 0x1bbc5f086ab0d4a)) (q (w 0xa8435886e70dd2 0x3343a4841d0002 0xa8600583fb1552 0xafc0e580550fa1) (w 0x107400082a10fa6 0xa8600583fb0e92 0x8e611c89031251 0x8e4362816704bd))))) (q (q (q (q (w 0x97e1e6851b0002 0x1ba437780630dc9 0x412f82f98dce 0x14dc0b9425f8c1a) (w 0x97c3e982bf0fa2 0x46c6828b09058e 0xb1424483250162 0x11c150838519e6)) (q (w 0x107415380cd13e2 0x1d341e68aa91686 0x41fd837d0e92 0x95a023c00b0a36) (w 0xd8c38740b18016 0x1fb420287b88237 0x30fc3dd82e282e7 0xa0413f8405080e))) (q (q (w 0x6ba12bc4d900d6 0x1c3c58c8287023a 0xd8403882d50596 0x1f043d783fd0806) (w 0x65412641af89b2 0x2c8416582d104a2 0xb542bd86650cf6 0x1a94353836100e2)) (q (w 0x2de41ff8be10d56 0x96413381af0a6e 0x1340b24195874a 0xa1c08e826d10c2) (w 0x652026c41d0236 0x4026817308d2 0xa6411e88508237 0x61c387811d10ea)))) (q (q (q (w 0x61e3e087e501b2 0x61c20281cb0f6d 0x40b9804d0236 0x46e40387c0809b) (w 0x8bc14f87bb1595 0x1ffc076811b080a 0x8fc2e4895b0b9e 0x1ac140827f0346)) (q (w 0x282458c40ed89b2 0x100c06c85d50cf6 0x109c12b87c10236 0x8fc0768421088a) (w 0x1364026860d0486 0x1b7a026c00102e6 0x88438740ed90f6 0x101411086fe8237))) (q (q (w 0x29dc32641878236 0x69c29a8204832b 0x2044440882d0cf6 0x202426c85cf0baa) (w 0x18342348361035f 0x1a7c43541cb847e 0xb440c68ba90272 0x8e426388050596)) (q (w 0x183426c8361055e 0x118c11f80db01b2 0xff420181cb0fca 0x40b987c10fe6) (w 0xd9a09cc0ed0486 0x842e68ad30466 0x15ec3dd800108d2 0x1924353867b0d56)))))) (q (q (q (q (q (w 0x1a8c40a82e10d52 0x1eda010c53717c2 0x2fbc3dd802100c6 0x5cc09c8537080a) (w 0x3b4121860d0002 0x34623480d08043 0x118c06d89270671 0x1ca455380d10fca)) (q (w 0x13643e087f30806 0x108411f800102e6 0x3462138447088a 0x19ec29a8c2b02c5) (w 0x2cfc2e785d5105a 0x8fc26c89151a5a 0x101c17a8447088a 0x1eec06dc4270842))) (q (q (w 0x90c01080d1080a 0x3b402681870c1a 0x282010c00102e6 0x15ec40a866505c2) (w 0x2f8435586a30d4a 0x1f4c29b87990faa 0x2cb4178404d8002 0xd5c1658283043e)) (q (w 0x3460f788630bd6 0x26942d788810141 0x91c068822b033e 0x1c42048401188a) (w 0xcb45dc80de81a3 0x3ac1f5827104da 0x21e442f898904fa 0x173c2eb882d0b1a)))) (q (q (q (w 0x1e643ea851b01a2 0x1f4c091878309b2 0x13420e83a50002 0x29c178404d8812) (w 0xd5c165833d0466 0x3242b588630b96 0x1a9445786a709b2 0x8040fa40a797c2)) (q (w 0xb440d540c98016 0x136c241848518f2 0x954260817f038e 0x324053824116f6) (w 0x100426c87990faa 0x1aac2bd82590812 0x205417086a50cca 0x43e98be10d46))) (q (q (w 0x1acc34940c98a6e 0x9b2076c4cb05c2 0x47443a81ad01be 0x41968703050e) (w 0x1f541d28491083a 0x102420080c90f32 0x311405340c9809a 0x2f84355857b01da)) (q (w 0x1e0a053c53709b2 0x1b40fd40df9012 0x252c33d853505e2 0x37c2e785d5105a) (w 0x29c24883570596 0x13643cc87d5074a 0x2fbc02684090802 0x14dc3c180010fa6))))) (q (q (q (q (w 0x14dc5f780a6809b 0x325c064804c81bf 0x8437187b5057e 0xb441764021808e) (w 0x1c7c15240478596 0x9415c404d93e2 0x6dc5f387ea804b 0x29cc65140c98332)) (q (w 0x147c5cb811f009a 0x1a72076c00b06fa 0x7c40f489270182 0x1f8c261801706b6) (w 0x8fc06d87eb01da 0x111429b83ff07f6 0x16b45538427088e 0x1fbc3d58407154a))) (q (q (w 0x107420287bf0e1a 0x5c058878c802f 0x17443fd40178e1a 0x205441682e110a6) (w 0x30629b86430c82 0x10ec21c89f10491 0x1bca076c0ed03d6 0x2f8406f86a5115e)) (q (w 0xd8422680ed0fd6 0x1c3420287bf07f6 0xffc0608ad30d96 0x3b63f787ab080e) (w 0x1a44113882d0045 0xa2453480970366 0x8e005816d03ea 0x1f8c01180630fd5)))) (q (q (q (w 0x30456986cb01da 0x101c3d587ef0e1a 0x2c4386402387fe 0x1fdc00b80230f1a) (w 0x2c08a8ca2802f 0x13411b87e28047 0x2c4428f8b970d96 0x1eac3f780db0fd6)) (q (w 0x1bb42af801706fa 0x1efc20e870d0046 0x843ec87f7080a 0x1f8a058c00b07f6) (w 0x94402681e90986 0x1a5c33c8165009e 0x9ac143811d0386 0x1c3401180b10f1a))) (q (q (w 0xfec20e8447084e 0xffc20387ab0fde 0x14dc20287bf06fa 0x1bb42af80170fee) (w 0x1b2a011c0210fb2 0x1c34569804f9622 0x1bb43d587ef0182 0x199405040b18016)) (q (w 0x1a9402384cb0af6 0x2f8415b8b210d56 0xd8429b83ff080e 0x13ac04d815281db) (w 0x10ec139849f1506 0x2e5c23381bf05be 0xfec02680ed0fd6 0x148c1be87ab0fde)))))))) (q (q (q (q (q (w 0xa1c20287bf0196 0x1a543f1404d823a 0x1e34386804d0247 0xffc20380230162) (w 0x1bb42af80170fee 0x346200bc0210fb2 0x21b440a88110026 0x7b409985870b0a)) (q (w 0xd6c4938d11019e 0x86305823f0a6e 0x2c045807b0a7d 0x9406a82528047) (w 0x10cc09740258572 0xfe46a6404d885e 0x2e8c28f870d14ae 0x5c44f882bb1712))) (q (q (w 0xf2c1be823b073a 0x17645bd81ee80f7 0x19fc33b857b102a 0x102c26f863709e2) (w 0x2402097c4c3183e 0x2c843f5893d001a 0xf2c1be83e507ce 0xf2c46841398016)) (q (w 0x295c05a8d4c82c7 0xc2c0b1890114e6 0x1e340f88139025e 0x1eac3f784431172) (w 0x115c1a983890a6e 0x1fdc26183fb0796 0x2d0c4e240b58016 0x1c32097c3cb06fa)))) (q (q (q (w 0x1ec3f180b5816a 0x35241e583fb08ae 0x17544a5820c8273 0xa24404806702e3) (w 0x65a0bfc00b03ea 0x5c20c3c0d90a6e 0x130404788091986 0x53c4a082b5030e)) (q (w 0x124419682cb02fe 0x1fbc22183fb01be 0x102420080d90f56 0x23e003870d0fee) (w 0x34440b5806d04c1 0x126c493859f0332 0xcb416c8c7905ea 0x8fc204840101b2))) (q (q (w 0x13040cb41718a3e 0x5fc0a782b508fe 0x5e40b8887f058e 0x23c3f5851f08ce) (w 0x110c1d2801b0326 0x1fdc29b87ab0fde 0x4e438687bf01b2 0x83405281fa811f)) (q (w 0x20b44a5867b0a6a 0xb2c40485cf0baa 0x13645f780df0922 0x36429b87ab0fde) (w 0x305a0b8c4090802 0xba0c3c46705ee 0x21fc16f82a5029a 0x147c2338179030e))))) (q (q (q (w 0x23c53981710fd6 0x1efc3fb8443074a 0xbe00581390e1a 0x249c0b0801b0525) (w 0x1fac68881eb01d6 0xa242cf80df02d6 0x1b2c63c82f50922 0xe94017836506ae)) (q (w 0x3643d587ef0886 0x4e43df84090802 0xbe005870d0fee 0x1c3401782210f19) (w 0x1e32017c0170dda 0x167c0b582210042 0x17f41758b2905ea 0x1eac3f782af0112))) (w 0x1c343f184c30f7e 0x1efc20484010886 0x1bb409c802f0fee 0xbe00b8d49002e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,93702598165064096694992915),(2,93694924242954495960981525),(4,14362550358),(5,163),(6,981903480318443653),(7,2039961),(8,968374537145335967),(9,114859316620756203868667949),(10,8191322743263112454289),(11,1008924524232286261),(12,52),(14,93097618525725993520513029),(15,99143871261569238558179398),(16,170158797780159604619751045279875334406169),(17,87420906283048),(18,6572263312873585897289868238012441),(19,70126147137343280271925381),(20,1031448024290336973),(22,7674633752018869649448),(23,9150553418048947527720),(25,517280378028273759019053828684050673844264),(26,8377397769412083893835069747699737),(28,7969849224387309518994),(30,99143944944950097314693188),(31,6288309580234891915500328847745049),(32,123709353640089),(33,381130707746119746003516050035947564351506),(34,74961702832821663719104552),(35,2150190460838805019495259122638869),(36,15238051037009635106856),(37,8191210141727354699908),(38,8449622218285445210325),(39,1153057854921629712),(40,309517050082199002694948298777),(41,574474002033391397286987448360),(42,75264081888725351607738464),(43,123709353566358),(45,180325745565703),(46,6896281736338326593700355950043156),(48,37782843027611083434532905),(49,4612163456619516796994),(50,1955571067136992509957),(51,8191210148874180313233),(53,4058747601066272399401),(58,80274080735272),(59,563006584780357709),(61,614087478790756307117501227217),(62,84121834528808),(63,124830151204843860328374294),(64,824246153117728854),(65,118761685704857),(66,1720571885203808359),(67,1071984270166769830),(68,229256563826773),(72,13221625997),(74,123709689569425),(79,936837793606410380),(80,7261865241211832352356026535976980),(81,7674575205223713833095),(83,170158797820734330974146128012756572766228),(84,275400254509589969507562483903536523255708972449333281),(85,4612122915424159850521),(86,8486398569956229841030),(87,1121518367436087502),(88,5192910922738106445422029263437879),(89,140750240366632),(90,614086269754224698992735526965),(91,193520556802135),(92,155037179535383),(93,123709555384467),(94,69521204589672050697101462),(95,5497521577373154484249),(96,874023450578474562715013103671),(97,140749770604689),(98,29319845686869884097708052),(99,9076798002144061153427),(100,15238127598208199409704),(101,117110270582931),(104,230484381364155422078013629279631487978149268284448788),(105,4612149940870751641641),(107,9187478466036428456085),(109,20771337624602265640401160169958318105),(114,1117013668297089048),(118,20771337624602265603507672022404898841),(120,136904298946775),(125,210013029621815),(126,436896998315434009),(127,25994340335139282386731012),(128,423388948346871863),(129,1657381293090267177),(131,436896997912608776),(134,1031443076219510932),(135,1117010915356762244),(136,74357424381469331945603206),(137,1720571877149515823),(139,118209782145156),(141,118209781923880),(143,1040457422299242536),(144,792724804889280552),(145,1117018060302491689),(146,41376602901658493364223234683401855017),(148,51509734987502575441508606129801043986),(151,74961702850860256115466423),(158,7969682573058819367045),(160,767554863178799545422083964932),(163,216057927393298),(164,500913923142748972006124452145663838634028),(165,4612149942521629999184),(168,8449581681490282053765),(169,855771350442352782),(171,11879702568),(173,68007944116079295816859781),(174,33249039131141550169653268),(175,1121514519010205767),(177,1013430876867567749),(182,11879456808),(183,972861642218987560),(185,1035944469373657181),(186,69521425955105634350522518),(187,136904835899432),(188,128108608659496),(189,15033171992),(190,563006585048891477),(191,5030587275143540283681640691441689),(193,4612109404625277739030),(196,972895727683575956),(197,68726255485013),(199,4422097672195857611697034682834984),(200,10773348923201055662084),(201,125905155432488),(202,194067359481876),(203,4612235516959246426132),(208,684626316519809057),(211,128461577598983638876569647),(214,8486502186286723874975),(215,1382786415261245636071926503987510143724437529),(216,100617059360808),(217,127005338427432),(218,100616522227752),(219,127005875298344),(220,127004801294376),(221,100616455315591),(222,237704436774320158508234964998),(224,563006585048932437),(225,8191322758108935544991),(226,1035923583015108649),(228,1955517015145169715208),(230,32039744336092707045056537),(231,1657393387718156329),(233,4990007617582793082260203461935129),(234,1477237308465479748),(235,8191210141727354732689),(238,31133049957863237821300743),(239,77379554494590914934702239),(240,84122438541352),(241,14021002745424701399048),(242,1860047125552488470),(243,1044931881580167208),(246,1787965337627672585),(247,1806001728584532012),(248,549498533536260143),(249,14631420108),(251,1012719580152844824450391343129),(253,911157118285149348113598971920),(254,128108541542441),(255,1477237309136248839),(257,1116997172333822006),(259,8302016706958238793861),(260,1035919733113798697),(261,140749770604694),(262,1477317026883616793),(263,8322211925),(264,210015110283311),(265,15385134050510213914643),(266,463918595743858696),(267,1585335794821480533),(268,520014602449230011705857864469573249105986),(269,180877045629008),(270,126455045546025),(272,118209782210600),(273,54504352029562670621589363097424175112),(279,1387138925357015081),(282,16710942744),(285,1031445275377049733),(290,229252134264858),(291,1387137825308483604),(293,8052958443916356020440079561826310),(295,37782990583550375119724580),(296,202316649455657),(301,436893149622157344),(302,124825649622825273462874167),(306,136353871503511),(308,9445746396615620681873),(310,104465886920854),(311,74356907868082182910910549),(314,2892057),(317,14832804046),(322,9076843046387410673871),(324,12819120287),(325,1013428126947205273),(326,762646327727659063359754805273),(327,14698553488),(330,1589827299619299369),(333,16040911055),(334,3689794720588882346055),(335,11363433067675876794373),(337,765078984612911344560489439257),(338,9798992004),(348,11953940565911115702276),(350,41376562066935109343094662936440152089),(351,16711123040),(353,174),(363,193520556802127),(365,8191327264457945718919),(368,208915598884909),(370,14056914439506230026321),(371,32039855016569794759639046),(372,61313176869252007149931193747896811540),(373,228705666981956),(375,99143871148965503038455812),(378,15053020595190753755202),(380,8486529178190828027928),(382,127007820882013),(383,63140865403073370083766635821663879234),(384,240188176051521720542388551705),(385,4501469476429635403846),(386,1044961022799651012),(387,8523409190178344132761),(388,9187586560674829631529),(390,31133308090689677959675926),(392,77682560721752317327098006),(394,1711436586065436741),(396,1932099771653791756),(397,1044961022799651021),(398,454910295165706265),(400,8412688192243149996164),(401,1878051627853062164),(403,1955539539191291650053),(408,202316515500080),(411,27716673615),(413,1842030525603495980),(416,9187487476534352683215),(419,972895731307454599),(421,15436669071),(423,131401304367238),(428,999917327058460826),(450,1121531562515169320),(451,228706606628926),(470,31133049971380634846961686),(472,84121834545192),(480,999917878962077846),(483,3121521),(503,124826092304153396034289690),(505,1121518367436087494),(506,31133049971388881184170004),(508,1126023616599310495),(542,1481734860644581396),(543,4612140932570844307476),(544,1121520016569286852),(562,222108194734179),(568,4649875535349972517949877382022667729516273670),(569,1481744757457207334),(579,1261090910469521416),(582,194070715285542),(584,262472306053458114634320543810),(599,563010433473847383),(606,6912983127),(615,103065538303612107117674551),(626,3910993502292410744876),(628,16040902862),(629,16040706222),(630,1585320401322582033),(642,1909593318791725106),(660,69823436044574058253271172),(666,210014103363639),(670,126457864577158),(678,15385147558008279416877),(679,229256563998828),(681,945885326543316805194851999752),(683,67299104108408413215215053980158861333),(690,1769950938648330244),(692,563000536660877332),(694,1823994134176776196),(695,1842008532686258180),(697,1878069770264682516),(698,8265069183311872639112),(701,3547445),(703,1769972931565568044),(705,14647097636781151133702),(710,3514649),(711,3547417),(712,127005875232918),(714,3350811),(725,3252519),(730,3481897),(732,3547433),(734,14499618272979467206722),(735,1783483730447679532),(736,14794766178158820032578),(737,1819512527466643500),(745,563000536660877337),(751,3137847),(754,3547447),(761,3252549),(763,3187015),(771,224307217989731),(772,1878068121400131634),(773,14610298737421724516418),(774,1491011),(775,1711554783766814797),(776,2535563671855448907461402672087084),(782,14499438108649850052614),(790,3514711),(792,3210116313280386867225),(797,113260906021007),(799,963850593599782998),(802,118209782268051),(804,3514721),(805,136904298897591),(808,4612100396325907234836),(809,1008886589873487968),(812,3449189),(818,3449191),(819,3481959),(823,307042076661112988414421516332),(825,8117540287059971874949),(829,3481969),(836,6247244621162274576897001472032774),(837,83572548050968),(838,136354073264332),(842,68726255165481),(856,548888),(859,68726255525973),(877,1121518367436087446),(885,13134644787066249322537),(891,1261061223655587857),(894,1878069770264682532),(908,1585320401323090000),(915,3136315816840482070533),(918,83572547723273),(924,13208364209364596613161),(932,9187478468785342161058),(945,8117526774611486359576),(946,16040706239),(948,972895727683575944),(955,56826646987983072070371289755791048708),(956,563003286044237904),(980,3579082725450399875080),(982,136349240836228),(984,1481753004130213956),(997,1720442134777831503),(1008,8302025743299115614367),(1016,262474118076930293647676858374),(1021,210015110283326),(1023,11437445226701668032534),(1025,3416421),(1028,1387155418165714969),(1029,3383639),(1034,3416445),(1036,37783433354953239219109968),(1039,63473172372309037777039007370652794924),(1040,210015110357054),(1042,12987985061900783452168),(1044,1396149973036736534),(1045,1531274456680013844),(1046,3383679),(1047,3137917),(1050,141303955292256),(1052,563010432869728304),(1053,93695551441256352915464217),(1056,3137889),(1057,4501469478079372591136),(1062,3416405),(1066,3449173),(1070,29319845709414273399390228),(1071,210015110414398),(1072,999899734335545494),(1073,262470492037476332793191841836),(1075,140754200232119),(1078,3416373),(1079,111233277801860082050605073),(1082,1121496924475875478),(1084,3514709),(1087,9076843046387410649286),(1088,3383655),(1089,210013231210558),(1091,10920756244804012417049),(1093,495447641426477104),(1098,169882936098908),(1099,4612235508163019046932),(1104,118757524570245),(1106,13134568224770857803817),(1108,936837792666845320),(1110,1477224662806372377),(1111,3449161),(1112,2892105),(1114,3579091732649788833800),(1119,2150190453584585897409895756611588),(1121,208915598884965),(1122,1044961022799610052),(1125,1071983720276738231),(1129,4612235510914549940301),(1131,4612235510914415722528),(1134,11990861078954968186946),(1137,33249260505569135985737753),(1139,1396149973036736550),(1144,28412966863738020437475350),(1145,105015642619928),(1146,1044961022798831685),(1149,2951794321361308139528),(1150,193520556802080),(1152,69823657410009289765150852),(1155,1477224662940590105),(1156,140749300842655),(1157,1585320401456857105),(1159,1531279404817883218),(1165,4612172460518827204656),(1170,180326148710470),(1171,14647012062339038109700),(1176,1477234008789426201),(1181,8302021240249244057759),(1186,12138340443856163864596),(1189,3481929),(1194,29319845686869884097691656),(1197,170980971102246),(1199,1261030437799796756),(1209,117661570228358),(1216,7674638247921714266245),(1219,74357719601440902302318798),(1220,10330559516385485201430),(1222,68916889258320926755881092),(1227,1661854653530554376),(1234,1333091880732508185),(1236,15237506057473788264470),(1238,8449622214436684669076),(1239,210014909030494),(1241,1153058410315129045),(1244,187472101801992),(1245,16711950551),(1248,9076811514592278274246),(1249,29319919527918515213860884),(1250,74961592143371466979074180),(1251,959350843269759108),(1252,37782510923167361879416857),(1253,120960776315027),(1255,1612345297286389801),(1256,463918595878207510),(1257,9445746394417134698655),(1260,33551491928950896100589612),(1266,2535563674877837207445473226784809),(1267,5839118384),(1268,24025817155),(1269,140749770719394),(1272,14295408774),(1273,37783433282871452972195881),(1276,193520556818524),(1286,180324470497288),(1287,563009333223882800),(1288,8191250689517163757703),(1289,1612349146651090982),(1293,202865264607240),(1294,463909247747497992),(1298,1022646678062650957788982468678),(1300,684626311486185496),(1303,954842291477291049),(1305,8302025743848468373649),(1310,2535576055185145854442073225543724),(1313,125352647761989),(1316,5839118344),(1327,1612349146651205719),(1330,23892623427),(1332,25502392421),(1333,208915598762076),(1334,208915598639163),(1335,208915598712924),(1337,1117010915759415428),(1341,1540282755445891091),(1344,3210102794234831904775),(1349,972895723387936791),(1353,3579091739247529984008),(1354,3579091732649654616072),(1359,936845489248256133),(1362,14942340134597927993410),(1363,14610298741271156064322),(1367,3579091711206761898004),(1377,194072191680574),(1385,1585320401456799761),(1387,563009333962178640),(1390,233653603532848),(1392,463918593596334088),(1396,1540298698834763798),(1399,1477224662806241285),(1404,4058720595962860273696),(1412,9076770979996407218326),(1416,140748361293969),(1420,7464233776522707283905759834374210),(1421,56826646987983072070380302455355416580),(1428,180324470562833),(1429,1477234008789426193),(1433,15089828501747556081668),(1436,68725986926624),(1439,169328482099220),(1440,1121520017173348568),(1441,990910679573217413),(1444,15301476419),(1449,3579091711206292094993),(1456,9076770979996205965462),(1458,8301967182756440096913),(1460,4501446951832146821140),(1469,208915598770235),(1479,1121518367436087431),(1480,563006582968270886),(1492,262470492037476332793527459884),(1494,15435694147),(1498,7932955736241568268438),(1506,1013422626436186257),(1509,119311306506264),(1514,1396146124611772457),(1515,3210116308882340356121),(1518,1022569303526504009374862876676),(1520,210015110357086),(1526,136349710721158),(1527,549495783079452719),(1532,202317522280496),(1542,1153022121666142361),(1549,9076843046387410387110),(1550,8191327264454321799303),(1551,262472305979671137239970709570),(1556,11437373172956055117849),(1557,202317522141229),(1567,37782953658532082238308398),(1570,169328750534676),(1572,1031445275444158597),(1582,1531279404482338836),(1596,119688268305299409180672066),(1602,1540278906819895303),(1603,9150274191577006022788),(1613,262472003526832783400886222854),(1616,1117016417612955807),(1620,12819292322),(1621,122056462246035),(1622,1720577375983206447),(1623,2535563671855448907461402336337926),(1624,54500497985454437489163651991176626182),(1626,1116993323573371012),(1628,77380403053827703516528799),(1629,70126147029229947958919301),(1631,136349105725449),(1632,1116980129031184516),(1633,1117016417277452433),(1634,3023159),(1635,15827698275141298602004),(1637,124807321936022),(1643,202317522370637),(1648,2951794321361308123144),(1650,1612345298024587311),(1652,169328347611155),(1657,125358352932996),(1663,1031444175731146949),(1664,188022595969046),(1667,12618072893808955547667),(1668,1076480171736342663),(1673,116011228913830),(1674,463918594066292761),(1678,1261089810957910024),(1685,24696938576),(1686,15089733919008555704326),(1691,6913007703),(1700,136354543165655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2507515 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x10b2047c2b115dd 0x199c1f387390596 0x18f43ff85e112b6 0x9fc2df81ef124e) (w 0xa8c035822f053e 0x14dc11f81a317de 0x8ec4e240df89b2 0x4209cc37d0796)) (q (w 0xd2c18885150412 0x586291811d02ca 0x14541a2863b0021 0x53c0e181651986) (w 0x46143811d06b2 0x3642c3886d01a1 0x116c1a5801081a3 0x1c34143816102ca))) (q (q (w 0x4607583fb000e 0x58600582870095 0x15ec33282470141 0x14dc4d786ab0d4a) (w 0x440b0870c82e3 0x1efc068898901d6 0xe9406f878d0272 0x1eac3f7844307f6)) (q (w 0xbc00b87f70dda 0x1ec22b40118fd6 0x286c198407b8796 0x2622068c4910666) (w 0x2cfc49385d70b1a 0x37e06c84df18f2 0x8c41b280d11071 0x27e005809e8273)))) (q (q (q (w 0x27040a782c702fd 0x27c5888cc308aa 0x37c09c86cb0116 0x1fbc22183a50036) (w 0x1fdc20484010f56 0x22e005870d00e2 0x22c53982890095 0x5c01786ed0e1a)) (q (w 0x88a045c00b0a3e 0x28f206fc5b51296 0x16e4443413989c2 0x13d4445867f09ca) (w 0x17541708c450272 0xd9406880df0d32 0x1fbc365834f0462 0x100406c85370f56))) (q (q (w 0x1c00a80710812 0x147c3fb8443074a 0x1e3408e828702ca 0x474025800b0e1a) (w 0x5c017870d050e 0x1efc376808b0f1a 0x33a42b740158016 0x76c308819d030a)) (q (w 0x16d41238c45134a 0x3642c3858b10da 0x102420082f500e2 0x119c03d80148117) (w 0x352400b83fb0022 0x2d43df4011802e 0x443f18d49063a 0x4601780170dda))))) (q (q (q (q (w 0x4200ac00b1951 0x271a008c0171376 0x2f2c3b18b43068e 0x2fb200bc7bf06fa) (w 0x1c343b481890762 0x4fc08281e0805f 0x5a05ac011028a 0xe943ec87f7080a)) (q (w 0x5e008812707f6 0x38c5f6810f02dd 0x4400b83d3016a 0xf040d6870c816b) (w 0x1ac20e827d05b6 0x1ac43f584d902e2 0x1e343fb87ef024e 0x2fb406683d30106))) (q (q (w 0x4400b80e3021e 0xa2c38640b5816a 0x2fb400b80b505be 0x307429e40b58022) (w 0x1c3421a828b08ae 0x5c05a83d307f6 0x2c18340b58022 0x5c05a80d18e1a)) (q (w 0x46008800f0022 0x339429a8c2b0291 0x1754440882d0cf6 0x5e23184d90b9e) (w 0x2d611f81950891 0x1c32082c1570585 0x29b2087c78d0442 0x4764318821105e)))) (q (q (q (w 0x52629b836111ad 0x1c340a48167009d 0x1f643fb80110abe 0x2cfa027c00b0dda) (w 0x2a2c2244149912a 0x17f432189891262 0x1ea0abc3610b0e 0x14dc0a4407b809a)) (q (w 0x14a43f541618022 0x3245f0800d0c8a 0x4bc20e8433085e 0x10541e5837d0fee) (w 0x58c679400d905a 0x1c3406687e10746 0x1a44006878d02c2 0x4403d87e314de))) (q (q (w 0x13c20a83cb0fee 0x14dc06c8148801b 0xac421e808e8193 0x4406487f6825f) (w 0x3408787bf0dda 0x1ec21f87e2801b 0x13c3fb8011082a 0x33420a839c80f7)) (q (w 0x13c1e5837d00f6 0x145410e8bb4809f 0x1bb203dc34b0386 0x13c3df80110ba6) (w 0xa22006c00d0fee 0x2c484404f8016 0x43e00589ea8193 0x2402061c00b0185)))))) (q (q (q (q (q (w 0x2c0eb41618016 0x5be00588a882c7 0x1020b8c00b0e91 0x2c10540418016) (w 0x12e005804a82ff 0x2ca029c00b00a5 0x2c06b40b38016 0x28e00580a281af)) (q (w 0x2fe2005c00b040d 0x61e26c81a3132e 0x9420c4c2950891 0x5920c6cbd5198a) (w 0x1234224407b80f6 0x9940064195883a 0x32608280c8833b 0x61a082c70d0abe))) (q (q (w 0xb0a0c3c06f0462 0x5940c386cb012e 0x1ac0c4827d083a 0x13641b080110f1a) (w 0x6520c3c7d9033a 0xa1c136807b0332 0x6741b08011030e 0x1c343ec87eb020a)) (q (w 0x4fc06e81e080f7 0x210416b41878286 0xbc00641898f96 0x5be046816e805f) (w 0x3403d83d3005d 0x42c21a8174805f 0x1364035827d0e1a 0x1ec1e980830f1a)))) (q (q (q (w 0xbe3f5802f001a 0x2134002805d11cd 0x113c32686430bca 0xf2002c36104b6) (w 0x165c2de85f70552 0xb5c44181690b32 0x190c33b86a310de 0x1761b085b10bfa)) (q (w 0x218a03dcac3042d 0x213440a8a6d0c1e 0x109c210805d032b 0x6341d2800500f6) (w 0x1611f853713e6 0xdd455280c1042d 0x213440a86090c1e 0x2a9202ec537047e))) (q (q (w 0xb5c10b803d0552 0x181c02e85fd0c86 0x15fc2e1833b0bf2 0x27cc3f1800504fe) (w 0x6343fb85370d6e 0x1eac00883a5047e 0xbc24081270fde 0x341e787bf06c2)) (q (w 0x142c8878c800b 0x1c3408587d9005e 0x9ea002c105001a 0x49c08580e516c2) (w 0xbc386837d0a3e 0x17201ec00d000a 0x6342e1833b0c0e 0x4440a854d14da))))) (q (q (q (q (w 0x8fc24087ef0f56 0x9bc00680830f1a 0x1b2a02ec02f0a3e 0x38c09e82c71656) (w 0x85c20e81610782 0x1fdc02e85fd0c86 0x1c34006810b005e 0x143ec803d0f7e)) (q (w 0x3440174005820a 0x6ba002c00d000a 0x7ea006c421047e 0x20b433d81a70a6a) (w 0x186430f85e51102 0x3415483910c46 0x8fc18080b502ce 0x3606c836109b2))) (q (q (w 0x1dfc5d48bef0239 0x132c21086ff0442 0x1dc56b814b0312 0x1eec3e083610a6e) (w 0x2c62017c7b90f22 0x44c6958c2b032a 0xaa4440882d0cf6 0x191c2138421055e)) (q (w 0x217457c86430c82 0x13641b088fd02ba 0x8840a48786807b 0x43f685370e0e) (w 0x5c404405d81b2 0x2d400684270842 0xd843f9811b0f1e 0x1942006c05d01b2)))) (q (q (q (w 0x132c55285a70322 0x52c03b8ad70962 0x174097800d02fa 0x2e42006c36101b2) (w 0x2ea412582d10352 0x1b3c11086d9099e 0x6242108aa70996 0x14dc0a5807715ae)) (q (w 0x1ba437386ef09b2 0xbc1b08bad001a 0x140088001079a 0x1e0c1108702801b) (w 0x1f6c06c85370292 0x4400686e30f6a 0x3600283d1079a 0x40c115819f132d))) (q (q (w 0x22bc01288ac802f 0x90434e86970af6 0x17cc00b8c3f14da 0x2b5c0c48421154e) (w 0x14dc031814b00ee 0x1eec03883610f82 0x436f87b90f22 0xaa4210866e804b)) (q (w 0xb5c2248c2b09e2 0x17f43218677115a 0x15a43f6407b86c2 0x1ea041c0d90002) (w 0x20c26c831d0646 0x3642b4807b81b2 0xd845d683cd004a 0x69423940b58002))))))) (q (q (q (q (q (q (w 0x15a42c182d103fe 0x3460a58077154e 0x1ba437384d90dde 0x41b08bad016a) (w 0xe4205ac3cd004a 0x174c3ed40e59372 0xf3405a86e30f6a 0x14008800d07a2)) (q (w 0xd2c54f8320801b 0x35c05786c50682 0x10742768171077e 0x283c40c86490452) (w 0x14dc53784c30d36 0x1fb43ee836106fa 0x110c28d80010f72 0x2c2404286da816b))) (q (q (w 0x19040758881105a 0xd8428d88fd018a 0xc8403a8980810b 0x2bc06383410696) (w 0x40b883bf01ae 0x5b41be851b070a 0x1b0c3638062815f 0x2bc20e814a818b)) (q (w 0x146c1c28443018a 0x272c0c740d786c2 0x2bc21d843904f6 0x2be22181a102da) (w 0xe140578b4901ad 0x18a057c3610a36 0x1c3c38287090df6 0x146c1c28167015e)))) (q (q (q (w 0x8ca042c085015f 0x173457c8c2b0226 0x19ec532856509b2 0x1b44018881105a) (w 0x190c320864700be 0xd84057844f0f52 0xe7c15380d5019e 0xe1405a8085019a)) (q (w 0x428d802f06fa 0x14006805d005f 0x36401e405d8022 0x19ec0548828807b) (w 0x10843c785e51296 0x188c30f812b084e 0xe4407289c30442 0x3643f98a4309b2))) (q (q (w 0x1e12042c3611692 0x9bc11085370292 0x1c12042c0d9010a 0xf4042870f04de) (w 0xbc02e83611692 0x146c00683850022 0x1ac417c402f800a 0x146c0008385005e)) (q (w 0x542017c00d000a 0x57c224403d81d2 0x163c4a5864d1262 0x112202ec3610b16) (w 0xb1c20e89311162 0xd8428d8b090db6 0x1c1c3ff86f8810b 0x17945c782a5022a))))) (q (q (q (q (w 0x22b45498605083a 0x5441cf8117054e 0x2140758131019a 0xd84038800100ba) (w 0x121c04240a986fa 0x238a02ec07100ba 0x65445f89d90596 0xdd440a8a6b188a)) (q (w 0x140c129818106ee 0x364436884d071a 0xaa4041801700f6 0x36409780e5052e) (w 0xd84038802502ae 0x1b3406286c4804b 0x200c1f98a65015a 0x22b454985fd083a))) (q (q (w 0xa9c0158031000e 0x3340b3839f0642 0xdf4054805d03a6 0x428d8361004a) (w 0x3ac186400780e2 0x4942e18111154a 0x63403586cf04fe 0x1ba4358851b0346)) (q (w 0x4373807709b2 0xf408b402586c2 0x1b6400088f3017a 0x1b9c56b84cb004a) (w 0x1c37783610002 0x96000851b0612 0x1ba435884d901a1 0x1b7c37783610dce)))) (q (q (q (w 0x440178007004a 0x1e00680050002 0xe12012c41502e1 0xb9456b402f8a36) (w 0xc626c84c314de 0x44dd87d30fa2 0x1400882bf005e 0x1ee2017c007001a)) (q (w 0x2ca01ec7dd0316 0x1762ae8015802a 0x31c32989f102a1 0x146c02a8703171e) (w 0x13420981f280ab 0x15ec050404d8866 0x198c34e818113d2 0x14dc2b98549112e))) (q (q (w 0x3c4026802480f7 0x14003800d00aa 0x1f440188834804b 0x14ac2ae80010fa6) (w 0x146c008802503fa 0x40178007001a 0x174c15f4025800a 0x2b742f040318f6a)) (q (w 0x444dd8030809b 0x460128005000e 0x3ac514804d0ffd 0x274c0ba8353012a) (w 0x1ac13e86cf086a 0x3c42ae88670db2 0x437384d90dc6 0xbc003800d0022)))))) (q (q (q (q (q (w 0x16002800f000a 0x173c03a83810065 0x139c0f285750d22 0x6cc04b822709ae) (w 0x2b4c365816d0586 0x60c060870d04fa 0x1fbc3d5823f01ea 0x3f43df84250886)) (q (w 0x143e68d370fd6 0x1b2c3208ad2800f 0x1c3c680c30092 0x1fdc2af83ff080e) (w 0x34dc21283e30fd6 0x1bb400287cd0886 0x17ec4928c1e800f 0x26a41f3842b001b))) (q (q (w 0x1fac26c82cd097a 0x1f3407a87ef0f56 0x28444b94011800a 0x21fc3b284eb044a) (w 0xb0a012c285130e 0xd0c19f80870366 0xfe467f402f82f2 0x116c012802f0a0e)) (q (w 0xbe0bc8467000a 0x13c16180670121 0xa6c1a8403182b2 0xa9434682dd013a) (w 0x1154018814d029e 0x32841cc8393005e 0x47c0bc8029118a 0x13c0b1402f88ce)))) (q (q (q (w 0x1a341b7814f0063 0x2f72019cca11972 0x29a40cb869101aa 0x2832024c4c30a6e) (w 0x130c3658cbf0f62 0x4c02d87f0809b 0x9fc34885cf0bf6 0xfa40c18bdd11e2)) (q (w 0xacc0f88c1f0852 0x1b2c02683650626 0x1f3407a823f0a6e 0x12043d587ef000a) (w 0x32fc52484c30022 0xca026c0050f9a 0x12420e845b06d6 0x1fdc3e6870d04d2))) (q (q (w 0x5540b14033800a 0x1154027809f0093 0x1f8c026803308a6 0xe240088481005e) (w 0x1fdc38683fb07c2 0x1437680070fb2 0x342419f8086805f 0xc1418d828f06de)) (q (w 0x161468e403388ce 0x1074650807f021a 0x3d465f803308ae 0x312405d82a50e1a) (w 0xfe428380248067 0x114218893b06fe 0xa940dc803302da 0x4405d846702f2))))) (q (q (q (q (w 0x1c341fd83891892 0x4600287cd0fb2 0x175c0098139103d 0x9fc663869b0d52) (w 0x2f5c06c84090502 0x1fbc3d580110f7e 0x3d411f87f70a6e 0x2f12008c0050f9a)) (q (w 0x11434680e1029a 0xbec1bf898c8027 0x5b40118a330026 0x1c341fd8389009a) (w 0x4e3f187d90fee 0x1a8c012c69b0431 0x22466382eb0cee 0x36415784090802))) (q (q (w 0x1f8c26180130f7e 0x1eac07a802f0022 0x1bb400287cd0fde 0x4600387f70a6e) (w 0xb3426c88811449 0xf9c215800d0027 0x1eac3f582cd097a 0x3600287cd0fde)) (q (w 0x47c0db8cb504d9 0x1fdc3868287001a 0x139c029400d8712 0x14840db8c1b092e) (w 0x58a017c46702f2 0xf8422b8095029e 0x1c34006820d050e 0x12f4009841d0bf6)))) (q (q (q (w 0x1f3401787eb059a 0x1fdc376800507f6 0x230a003c0070fb2 0x3629b80130d22) (w 0xdc01582910241 0x32d400a89f10742 0xa1c0dd8d1304da 0x92015c1b70e1a)) (q (w 0xbac33b86a310f2 0x1024200808918ba 0xac3df80d9055e 0x1f8c261800d0fd6) (w 0x14dc008878d000e 0x1f343f787ab0fee 0x1e376800507f6 0xc5c187821b1249))) (q (q (w 0x1eac1c48c1e801b 0x251404740118fde 0x2ccc1a982e7030a 0xeb422b80f301de) (w 0x443df83e101b2 0x10741f3800d05ea 0x136416684bd0fb2 0x1fbc3d587eb1a6e)) (q (w 0x143e68a4907f6 0x54a006c6ed00e2 0x1454365839d0126 0xa1c696827716a6) (w 0xec0df81190a42 0x312405887ad0f1a 0x157c17a870d1396 0xbf41ff840707c6)))))))) (q (q (q (q (q (q (q (w 0x1fbc3d58443084a 0x1f343fb8a4907f6 0x463768071000a 0x15ec40a8b7b0069) (w 0x22b430285fd0bf6 0x9618b8313061e 0x9fc2f2857b007d 0x34040c1862f0502)) (q (w 0x3d40128c1f0852 0x960388a49039a 0xc3c179854f0bf9 0xce29b83170626) (w 0x3114282855708c9 0xb843fd84e50482 0x1a6431586a70baa 0x20e426b84e101be))) (q (q (w 0x14dc038823106ca 0x32d201ac481004a 0x1a3404c8b650016 0x28c4f8400b850e) (w 0x2c014810d011a 0xf9401a86cb1986 0xcc60f83e90852 0x1f64233878d0a42)) (q (w 0x292423480250712 0x1fbc00287cd00e2 0x2622005c70d0f56 0x19459940258116) (w 0xbd406c8231004a 0x10240388a490802 0x1844115808a804b 0x161c4368c45048e)))) (q (q (q (w 0x5ac4af402981b2 0x17042cd80250052 0x1efc06c84090802 0x1eac00680110016) (w 0x1f343fb8a490fde 0x1bb40038071000a 0x1e00387f70246 0x2e169842b0605)) (q (w 0xbc0fb886f02d5 0x1eac2a88c290f1a 0x23d2006c0050f9a 0x21bc59484f102f2) (w 0x22bc34e85b906ca 0x119c34c867b0d2e 0xa60b581f68023 0x740f6804305dd))) (q (q (w 0x3d414082630006 0xa4017878d047e 0x1eac006885f0022 0x179400287eb0f9a) (w 0x1a742bd85b90b1e 0x1a5c4578691105a 0x17cc2d586990cf6 0x311414140038fc6)) (q (w 0x1fec58d80d5167e 0x362e085eb0422 0x202c34e857b0006 0x166c30582f5105a) (w 0xcdc3f787ab0b82 0xe2400287cd0d22 0x34b41d581308007 0x294036805b041a))))) (q (q (q (q (w 0x163c00287cd0f56 0x4634b88af0d3a 0x82014c4150055 0x44014878d02d6) (w 0x1a742bd800d0d2a 0x2dc3ec882d1016 0x166c17a869b0c92 0xcdc3f787ab0b82)) (q (w 0x14dc00385490d22 0x1fdc00287cd0dda 0x2dc37687eb0006 0x14dc2a4869b0c92) (w 0x143e680070fee 0x1a240de81328007 0x241c0e782cf0756 0x1e34017807110de))) (q (q (w 0x32b427885511852 0x132429b87ef0f56 0x4600287cd06ba 0xbc3c680f500fd) (w 0x1e32010c7cd02f2 0x15b42e180fb1196 0x22b416382cf055a 0x29ec0108907039e)) (q (w 0x32b4278801109ae 0x163c2f287ef0f56 0x202c34e857b0b72 0x1a5c4578691105a) (w 0x192405b86990cf6 0x1f3429b85490d36 0x1f8c1ae84c9000a 0x1e3430e81488023)))) (q (q (q (w 0x17c11980290b9a 0x229459482f303f2 0xaac18c8cad141e 0xc264835d0022) (w 0x20b437687eb0f56 0x1a5c32c88af0d22 0x2dc3ec86990cf6 0x14dc2a4869b0c92)) (q (w 0x143e680070fee 0x1efc06c882a8007 0x152434b88550006 0x1c37680050f9a) (w 0x17a2001c7f70a6e 0x9e407a8283028e 0x340453d87fb0422 0x1a44405882d07de))) (q (q (w 0x1f341bc84290a6e 0x1c3768549000a 0xe00187f70a6e 0x3d40cc827d0405) (w 0x26a4509882101d6 0x15243488881105a 0x1f3416684d90a6e 0x1c00186ed000a)) (q (w 0x743bb40038fee 0x178c436858d0c5a 0x9d456940078bba 0x272410740118dee) (w 0x5140738cc0803b 0x71413640218286 0xae22181048053 0x20544058ae90a91)))))) (q (q (q (q (q (w 0xbe4fc86430c82 0xce17083c7039d 0x29244f381d1049d 0xcc5d484df0592) (w 0x60c0178779080e 0xd61b084250a6e 0x1f343f787ab0f1a 0x30341614037800a)) (q (w 0xdc021c70d007f 0x1fdc22180030abe 0x91435140378056 0x218c2ca87fb0172) (w 0x246a022c2f51752 0x8c452480450992 0xd84212877900de 0x15940348a48809b))) (q (q (w 0x5a42038599008a 0x3e407b844d0e32 0x1522022c42506c2 0x190c0608815080e) (w 0x1de4019804d008a 0xd842128537031a 0x13637e85fc808b 0x49c3f787ab0089)) (q (w 0x1f3401580370006 0x10a015c7f7000a 0x1e3422180030abe 0x13c025402b8056) (w 0x7640cd8128806f 0x10e037823103b6 0x1f62022c079190d 0x13c0b240418082)))) (q (q (q (w 0x12c04d82c28097 0x1faa025cbed026e 0x4840bc819913a2 0x33040c9829103ce) (w 0x12e025813b01d6 0x32141c78caf121d 0xbac34b862710aa 0xabc2618a690112)) (q (w 0xdcc3f787ab0fc6 0x12a027c0050f9a 0x1f342298cab03c2 0x1f6400180c9000a) (w 0x1f4450404b8056 0x14e00181871982 0xdcc3c6804b009d 0x143e680410f7e))) (q (q (w 0x14c01587f70006 0x6d413640418e1a 0x9b40d882c28097 0x10438682870212) (w 0x11c41c340418006 0xd9452480331752 0x1841b9853700de 0x13e0808401097a)) (q (w 0xc2c027816f0d95 0x1eac20e8ca108a2 0x2a043fb870d0fde 0x1f643c6823f06e6) (w 0x10400287cd0056 0x1a8c2a98140809f 0x2b8423885dd0bfa 0x1bc11883651492))))) (q (q (q (q (w 0x1c9c54080610a6e 0x10a029c23f06e6 0x19dc13f84f51a0e 0x14c2ee85b10c4e) (w 0xd94570803308e2 0x2a0403085370462 0x10e524823f06e6 0x5345e28ca11955)) (q (w 0x16402186cb008a 0xac3ec80030fde 0x1f343c680410e1a 0x1bc0214045800a) (w 0x1f6402b80028087 0x38c01b40538056 0xc0a1813b009e 0xde38680530f7e))) (q (q (w 0xdc0398bed0089 0x14c3df80430d96 0xc3e687ef0fee 0xde3c680050082) (w 0xf6420a86730041 0x8601587d90006 0x56c5e28ca10061 0x10c36580e300f2)) (q (w 0x1c3466080210f7e 0x1402087cd0fde 0x1f643fb80030f1a 0xb0a010c0370056) (w 0x42401f845310c2 0xc01587d90042 0x37401c402b8e1a 0xac084813f050e)))) (q (q (q (w 0xe01080030e1a 0x411a80f50f0d 0x1b1469b86c08043 0x1c4670402b8d7e) (w 0xde0c283268063 0x1b7a01cc00f0dd1 0x177c5f0403f801e 0x2600486e08083)) (q (w 0x1364416825d1041 0x11628e83848087 0x1fb2027c2cd0c61 0x34dc15f40538002) (w 0x1400180530f9e 0x15606486fe80a7 0x15e29b80db0291 0x15c0a583ff014d))) (q (q (w 0x14dc5f7836100ee 0x644026801e80af 0x2b5c2d385f30996 0x36c5528aa7008e) (w 0xd8403b80630842 0x11c178404d81aa 0x1a941ff812d115e 0x1345f0814b1086)) (q (w 0xd8429b807700ae 0x1f1c02987c90f2a 0x13600280030002 0x332c23f81930101) (w 0xe5c56b88c50982 0x32ea02cc3fb0832 0x3a40c982c1004e 0x204025863e804f))))))) (q (q (q (q (q (q (w 0xa1c0658059004e 0x1f14380804502ee 0x1f243ca805300c6 0x1400180010f8e) (w 0xe24026878106c2 0x9e00287c3000a 0xd0c1a680490059 0x98c0cc822709d2)) (q (w 0x1de40178407000e 0x1b140b682c3012e 0x2ac008870704fa 0x1f9c3d0823f01ea) (w 0x6ea003c361084a 0x4606582a5036a 0x139458d83ff14d9 0xb8418a82110ff6))) (q (q (w 0x190440a880b105a 0x242c0838a950c86 0x109429b816700da 0x6c011802b06c2) (w 0x1c3c387070022 0x143d087e70fa6 0x14c01380030002 0x460118010800f)) (q (w 0x13c400f831511b9 0xb3426c853703aa 0x1a4425e842b0852 0xbfa00dc6750bf6) (w 0x10c348801b06ba 0x10ac21482cd0a6e 0xd9400d401f897a 0x1e0c00880130056)))) (q (q (q (w 0x1e643ea8703003e 0x400280071a6e 0x14c01383890006 0x23f41ff8046800f) (w 0x19244988825026a 0x17542eb894b0b1a 0x11c344401180e2 0x5c29b84210066)) (q (w 0x2ce4168836100e2 0x1f2400087c70022 0x1400180530f2a 0xec43080288037) (w 0x3ac38080ff050e 0x6c01888fb019e 0x1c41b0841d006e 0x1f1c008828d0f02))) (q (q (w 0x14c3ca87c90002 0xae2008c0050006 0x200c2fa86eb1672 0x35416886431a5a) (w 0x2abc54a88b5089a 0x1c43ca83890022 0xc00087c706c2 0x24c2008c053000a)) (q (w 0x1ec34b8047115e 0x1084213886314da 0x1dc0388017088e 0x5e1b085370066) (w 0x4400b80ed0295 0x1f1c3e4879500a6 0x141b080030002 0x8401a87868023))))) (q (q (q (q (w 0x6e00087e70f42 0x6142c382130add 0x7e69681c90262 0xea443a823d16d1) (w 0xa74696801f01d6 0x7e167807105ea 0x15ec405882d0019 0x7c49886050bf6)) (q (w 0x1e8434a87790036 0x234c00087070fce 0x1c452483610a6e 0x34dc0018053084a) (w 0xbfa006c0070022 0x4c34885fb03c6 0xe2429b84290856 0x43e987d50f32))) (q (q (w 0x1f4c68a878300e2 0x43e984bd0002 0x1c00680050f86 0x1b9a003c00300a6) (w 0x34dc11a400d9a6e 0x24000800c8023 0xc002800702f6 0x2d02003c003001e)) (q (w 0x1c20a800307ae 0x15740648700801b 0x1574059401b800a 0x860bb8532803f) (w 0x142c2208b4319e5 0xf5c2ae845f1366 0xf5c2ae8021082a 0x1f1a010c003000e)))) (q (q (q (w 0x400287c9057a 0x8e12c860d0006 0x1c1c0ef80bf1359 0x1f9c02887dd001a) (w 0x157401080530046 0x1c00183d70002 0x9c020883a804f 0x14c006841d0046)) (q (w 0x192c3c0400d8042 0x43258786804f 0x12f420e8b408053 0x9c01483d7082a) (w 0x340018007000a 0x30fc33a8cd6801b 0x2204116827f1752 0x27945c884290856))) (q (q (w 0x13640698bef139e 0x9e16681a30a6e 0x9a014c00f0d9d 0xae11a80390d62) (w 0xac007864b0db1 0x14010800d0012 0x1e003800300a6 0x1f1402280570f01)) (q (w 0x1f1c3d980d90382 0x43e187950f92 0x49c1ef80530006 0x1e1a006c007000a) (w 0x1ee43ee801d008a 0x1e0a00ec0010fa6 0x1ed43e88045009e 0xf7c001801d1a6e)))))) (q (q (q (q (w 0x340038005024e 0x1f4c0b9803c803b 0x1ed404486628043 0x8426c8d3714be) (w 0x4006801d08d2 0x3600380530006 0x460bd80110011 0x360018005001a)) (q (w 0x1c44aa80170295 0x1ecc1b0840501b2 0x1f0c3ca87c90f8e 0x3402980030002) (w 0x1ee200bc007000a 0x7600087d301fa 0x77407785fb1961 0xdcc1d680d90026))) (q (q (w 0x1ed43c18a490852 0x1c425e87990faa 0x136425782cd1a2a 0x14c0018017003a) (w 0x14008800d000e 0x1c02a400d8006 0x4600680030aba 0x30c35e8a2f1439)) (q (w 0xb3468a80710efe 0x442ae80010f72 0xc00287b3007e 0xa003c00d000e) (w 0x1e1a008c00d0036 0x7c00a827d17ae 0x4e00082350aba 0x13c2ae80c90df1)))) (q (q (q (w 0x44001800d0026 0xc006805d000e 0xa42ae80c88023 0x460088003001a) (w 0x287427a82cb05d1 0x1afc1b284d91072 0x1e0408780c30452 0x1f1c038855d0046)) (q (w 0x14c00287950f92 0x4008800d0886 0x4e00380d90006 0x30c36280250ad1) (w 0x1f9c0e6855d0f0e 0x606c80010f42 0x14dc25e800b1935 0x1e2407783f506e6))) (q (q (w 0x7740298d15075a 0x1c06c801106e6 0x1c00880130002 0x2e0018053001a) (w 0xeb4075855d02fd 0xc00980010016 0x44003800d00a6 0x3c01386d88003)) (q (w 0x1e11a80390d62 0x1a2c39680eb0429 0x3c2ae80c302fe 0x40048007046a) (w 0x340298003000a 0x190022 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h56 h58 h59 h63 h64 h78 h80 h92 h94 h96 h100 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1129,Z2335,Z3656⟩,⟨(R Z190 u100 100),(R u63 Z1571 63),Z2594,Z3833⟩,⟨Z539,(R u101 Z1895 101),(R u57 Z2927 57),(R Z3971 u15 15)⟩,⟨Z894,(R u121 Z2100 121),Z3424,Z4055⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1169 85),(R u63 Z2385 63),Z3713⟩,⟨(R Z349 u69 69),(R u101 (R u65 Z1698 65) 101),Z2675,Z3881⟩,⟨Z559,(R u101 Z1936 101),(R u121 Z3040 121),Z3991⟩,⟨Z944,(R Z2168 u122 122),Z3488,Z4089⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),(R Z2434 u127 127),Z3758⟩,⟨(R u65 Z440 65),Z1758,Z2753,Z3909⟩,⟨(R Z615 u92 92),(R u101 Z1986 101),(R (R (R Z3155 u93 93) u126 126) u127 127),(R Z4011 u60 60)⟩,⟨Z983,Z2218,Z3522,(R Z4122 u126 126)⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1364 u28 28) u59 59),Z2488,Z3784⟩,⟨(R u78 Z492 78),(R Z1813 u100 100),(R u63 (R u56 Z2815 56) 63),Z3930⟩,⟨(R Z773 u80 80),(R u56 (R u36 Z2028 36) 56),Z3317,(R Z4032 u126 126)⟩,⟨(R Z1037 u92 92),(R Z2273 u100 100),Z3577,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1140 21),Z2346,Z3663⟩,⟨Z259,(R u96 Z1587 96),(R (R Z2618 u52 52) u59 59),Z3854⟩,⟨Z544,(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),(R Z3975 u15 15)⟩,⟨Z899,Z2117,Z3434,Z4059⟩⟩,⟨⟨(R u65 Z64 65),Z1182,(R u63 Z2394 63),Z3719⟩,⟨Z370,(R u36 Z1723 36),(R (R Z2696 u100 100) u120 120),Z3885⟩,⟨Z566,(R u101 Z1941 101),Z3095,Z3997⟩,⟨Z956,Z2185,Z3500,Z4094⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1277 121),(R (R Z2456 u44 44) u64 64),Z3762⟩,⟨(R u65 Z450 65),(R u36 Z1770 36),(R u56 Z2767 56),Z3913⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1996 101),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4017 u90 90)⟩,⟨Z989,Z2222,Z3540,Z4127⟩⟩,⟨⟨(R u36 Z157 36),Z1379,Z2541,Z3791⟩,⟨(R u78 Z503 78),(R u36 Z1831 36),(R (R Z2853 u120 120) u127 127),Z3934⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z2046,Z3322,(R Z4039 u90 90)⟩,⟨(R u21 Z1049 21),(R u37 Z2281 37),Z3608,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1144 21),(R u78 Z2362 78),Z3670⟩,⟨(R (R Z296 u69 69) u86 86),(R u96 (R u94 Z1647 94) 96),Z2636,Z3873⟩,⟨Z548,(R u37 Z1908 37),(R u121 Z2942 121),Z3981⟩,⟨Z906,(R (R Z2143 u44 44) u58 58),Z3443,Z4081⟩⟩,⟨⟨(R u65 Z68 65),(R u56 Z1201 56),Z2412,Z3733⟩,⟨(R Z403 u80 80),(R u36 Z1727 36),(R u37 (R u21 Z2710 21) 37),Z3898⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1960 37),(R (R Z3102 u92 92) u122 122),Z4001⟩,⟨Z967,(R (R Z2194 u44 44) u59 59),Z3509,(R Z4100 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2466,Z3773⟩,⟨Z463,(R u36 Z1775 36),Z2771,Z3920⟩,⟨(R (R Z670 u69 69) u93 93),Z2009,(R u63 Z3231 63),Z4023⟩,⟨Z1001,Z2255,Z3564,Z4133⟩⟩,⟨⟨(R u36 Z161 36),(R Z1390 u92 92),(R (R Z2567 u52 52) u58 58),Z3817⟩,⟨Z520,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3961 u15 15)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2064,Z3328,(R Z4043 u90 90)⟩,⟨(R u85 Z1065 85),(R u101 Z2304 101),Z3632,(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1159 85),(R u78 Z2373 78),Z3707⟩,⟨Z335,(R u37 (R u1 Z1672 1) 37),Z2643,Z3877⟩,⟨Z555,Z1931,(R u121 Z3027 121),Z3985⟩,⟨Z936,Z2158,Z3470,Z4085⟩⟩,⟨⟨Z87,(R u96 Z1216 96),Z2421,Z3747⟩,⟨(R u1 Z417 1),Z1737,(R u101 (R u85 Z2736 85) 101),Z3902⟩,⟨Z606,(R u37 Z1972 37),(R u57 Z3111 57),Z4005⟩,⟨Z972,Z2201,Z3515,Z4117⟩⟩,⟨⟨Z141,Z1341,(R Z2484 u80 80),Z3778⟩,⟨Z475,Z1808,(R u63 (R u56 Z2811 56) 63),Z3924⟩,⟨(R (R u78 Z719 78) u80 80),(R u56 Z2019 56),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4027⟩,⟨(R (R Z1014 u28 28) u52 52),Z2262,Z3570,(R Z4138 u60 60)⟩⟩,⟨⟨Z178,(R u21 Z1461 21),(R Z2589 u122 122),Z3828⟩,⟨Z532,(R u101 Z1890 101),(R u57 Z2923 57),(R Z3965 u15 15)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2076 57),Z3337,(R (R Z4048 u90 90) u126 126)⟩,⟨(R u21 Z1079 21),Z2325,Z3644,(R u21 Z1079 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1130 21),Z2340,Z3658⟩,⟨(R Z191 u100 100),(R (R Z1574 u15 15) u32 32),(R (R Z2615 u52 52) u59 59),Z3835⟩,⟨Z541,(R u101 Z1896 101),(R u57 Z2928 57),(R Z3972 u15 15)⟩,⟨Z896,(R u121 Z2102 121),Z3427,Z4056⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1170 85),Z2387,Z3715⟩,⟨(R Z352 u69 69),(R u101 (R u65 Z1703 65) 101),Z2677,Z3882⟩,⟨Z560,(R u101 Z1937 101),(R u121 Z3041 121),Z3992⟩,⟨Z945,(R Z2169 u122 122),Z3489,Z4090⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),Z2435,Z3759⟩,⟨(R u65 Z443 65),(R Z1760 u100 100),(R u56 Z2764 56),Z3910⟩,⟨(R (R Z616 u80 80) u92 92),(R u101 Z1987 101),Z3166,(R Z4012 u60 60)⟩,⟨Z984,Z2219,Z3524,Z4124⟩⟩,⟨⟨(R u36 Z154 36),(R (R Z1365 u28 28) u59 59),(R u57 Z2490 57),Z3786⟩,⟨(R u78 Z496 78),(R Z1814 u100 100),(R u63 Z2823 63),Z3931⟩,⟨(R Z774 u80 80),(R u36 Z2029 36),Z3318,(R Z4034 u90 90)⟩,⟨(R Z1039 u92 92),(R Z2274 u100 100),Z3578,(R Z4145 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1141 21),(R Z2351 u14 14),Z3665⟩,⟨(R u78 Z284 78),Z1596,(R (R Z2619 u52 52) u59 59),Z3861⟩,⟨Z545,Z1905,(R u121 Z2937 121),(R Z3976 u15 15)⟩,⟨Z900,(R (R Z2138 u44 44) u58 58),Z3436,Z4060⟩⟩,⟨⟨(R u65 Z65 65),(R u56 Z1189 56),(R u63 Z2399 63),Z3721⟩,⟨(R Z400 u80 80),(R u36 Z1724 36),(R (R Z2698 u100 100) u120 120),Z3886⟩,⟨Z570,Z1957,(R Z3099 u122 122),Z3998⟩,⟨Z957,Z2188,Z3501,(R Z4097 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1282 u90 90) u93 93),(R (R Z2458 u44 44) u64 64),Z3763⟩,⟨Z455,(R u36 Z1771 36),(R u56 Z2768 56),(R Z3915 u60 60)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1997 101),(R (R Z3183 u30 30) u58 58),Z4018⟩,⟨Z990,Z2250,Z3545,Z4128⟩⟩,⟨⟨Z158,Z1381,(R (R Z2562 u52 52) u58 58),Z3792⟩,⟨Z512,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z2856 u120 120) u127 127),Z3935⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z2052,Z3323,(R Z4040 u90 90)⟩,⟨(R u21 Z1052 21),(R u37 Z2287 37),Z3610,(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1154,Z2366,Z3677⟩,⟨Z331,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2639,Z3874⟩,⟨Z550,(R u37 Z1910 37),(R u121 Z2943 121),Z3982⟩,⟨Z925,Z2145,Z3447,Z4082⟩⟩,⟨⟨(R u65 Z69 65),(R Z1203 u32 32),Z2413,Z3742⟩,⟨(R Z404 u80 80),(R u36 Z1728 36),(R u37 (R u21 Z2716 21) 37),Z3899⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1969 37),(R (R Z3104 u92 92) u122 122),Z4002⟩,⟨Z969,(R (R Z2195 u44 44) u59 59),Z3510,Z4114⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1312 u28 28) u58 58),Z2467,Z3774⟩,⟨Z469,Z1782,Z2778,Z3921⟩,⟨(R u94 (R u78 Z703 78) 94),Z2011,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4024⟩,⟨(R Z1010 u28 28),Z2256,Z3566,Z4134⟩⟩,⟨⟨Z172,(R Z1391 u92 92),Z2577,Z3823⟩,⟨Z521,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3962 u15 15)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 Z2067 57),Z3331,(R Z4044 u90 90)⟩,⟨(R u85 Z1068 85),(R u101 Z2310 101),Z3635,(R Z4158 u126 126)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1166 85),(R Z2376 u126 126),Z3708⟩,⟨Z343,(R u37 (R u1 Z1677 1) 37),Z2644,Z3878⟩,⟨Z556,(R u101 Z1932 101),(R u121 Z3028 121),Z3986⟩,⟨Z941,(R Z2164 u122 122),Z3472,Z4086⟩⟩,⟨⟨Z88,(R u96 Z1225 96),Z2426,Z3752⟩,⟨Z429,Z1755,(R u101 (R u85 Z2742 85) 101),Z3905⟩,⟨(R (R Z612 u80 80) u92 92),(R u37 Z1974 37),(R u57 Z3112 57),Z4006⟩,⟨Z980,Z2205,Z3517,Z4118⟩⟩,⟨⟨(R u36 Z148 36),Z1353,(R Z2485 u80 80),Z3780⟩,⟨Z479,Z1809,(R u56 Z2812 56),Z3926⟩,⟨Z761,(R u36 Z2022 36),(R u63 (R Z3237 u59 59) 63),Z4028⟩,⟨(R (R Z1015 u28 28) u52 52),Z2265,Z3572,(R Z4139 u126 126)⟩⟩,⟨⟨Z179,(R Z1470 u30 30),(R Z2591 u122 122),Z3829⟩,⟨(R Z533 u15 15),(R u101 Z1891 101),(R u57 Z2924 57),(R Z3967 u15 15)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u57 Z2080 57),Z3339,Z4051⟩,⟨(R u21 Z1080 21),Z2329,Z3652,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1131 21),Z2341,Z3660⟩,⟨(R Z192 u100 100),(R u96 Z1584 96),(R (R Z2616 u52 52) u59 59),Z3839⟩,⟨Z542,(R u101 Z1898 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3973 u15 15)⟩,⟨Z897,(R u121 Z2106 121),Z3432,Z4057⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1171 85),(R u63 Z2388 63),Z3716⟩,⟨Z353,(R u101 (R u65 Z1704 65) 101),Z2682,Z3883⟩,⟨Z562,(R u101 Z1938 101),Z3083,Z3995⟩,⟨Z946,Z2170,Z3491,Z4092⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1248 57),Z2437,Z3760⟩,⟨(R u65 Z446 65),(R Z1761 u100 100),(R u56 Z2765 56),Z3911⟩,⟨(R (R Z617 u80 80) u92 92),(R u101 Z1988 101),(R (R Z3179 u58 58) u64 64),(R Z4013 u126 126)⟩,⟨Z985,Z2220,Z3525,Z4125⟩⟩,⟨⟨Z155,(R (R Z1366 u28 28) u59 59),Z2511,Z3787⟩,⟨(R u78 Z498 78),(R u36 Z1819 36),(R u63 Z2824 63),Z3932⟩,⟨(R Z775 u80 80),(R u56 (R u36 Z2030 36) 56),Z3319,(R Z4036 u90 90)⟩,⟨(R Z1040 u92 92),Z2276,Z3579,(R Z4146 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1142 21),Z2356,Z3666⟩,⟨(R u78 Z288 78),(R u96 (R u94 Z1634 94) 96),(R Z2620 u59 59),Z3866⟩,⟨Z546,(R u37 Z1906 37),(R u121 Z2938 121),(R (R Z3978 u15 15) u60 60)⟩,⟨Z901,(R (R Z2140 u44 44) u58 58),Z3437,(R Z4062 u60 60)⟩⟩,⟨⟨(R u65 Z66 65),(R u56 Z1195 56),(R Z2404 u15 15),Z3722⟩,⟨(R Z401 u80 80),(R u36 Z1725 36),(R (R Z2699 u100 100) u120 120),Z3895⟩,⟨Z576,Z1958,(R (R Z3100 u92 92) u122 122),Z3999⟩,⟨Z959,(R (R Z2191 u44 44) u59 59),Z3505,(R Z4098 u60 60)⟩⟩,⟨⟨(R u65 Z126 65),Z1296,(R (R Z2460 u44 44) u64 64),Z3764⟩,⟨Z459,(R u36 Z1773 36),(R u56 Z2769 56),(R Z3916 u126 126)⟩,⟨(R u78 Z645 78),(R u101 Z1998 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4020⟩,⟨Z992,Z2252,Z3546,(R Z4130 u60 60)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1388 u92 92),(R (R Z2563 u52 52) u58 58),Z3810⟩,⟨Z515,(R (R u36 Z1840 36) u44 44),(R u56 Z2862 56),(R Z3937 u60 60)⟩,⟨Z830,(R (R Z2058 u100 100) u120 120),Z3325,(R Z4041 u90 90)⟩,⟨(R u21 Z1053 21),(R u37 Z2291 37),Z3613,(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1156 85),(R u78 Z2368 78),Z3680⟩,⟨Z333,Z1659,Z2641,Z3875⟩,⟨Z551,(R u37 Z1911 37),(R u121 Z2944 121),(R Z3983 u90 90)⟩,⟨(R (R Z930 u86 86) u90 90),Z2152,Z3449,Z4083⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1213 96),Z2415,Z3745⟩,⟨(R Z405 u80 80),Z1729,(R u37 (R u21 Z2719 21) 37),Z3900⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1970 37),Z3105,Z4003⟩,⟨Z970,(R Z2196 u59 59),Z3512,Z4115⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1313 u30 30) u58 58),Z2478,Z3775⟩,⟨Z473,Z1785,(R (R (R Z2803 u86 86) u120 120) u126 126),Z3922⟩,⟨(R u94 (R u78 Z705 78) 94),(R u36 Z2016 36),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4025⟩,⟨(R (R Z1011 u28 28) u52 52),Z2259,Z3568,Z4135⟩⟩,⟨⟨Z173,(R Z1392 u92 92),Z2580,Z3826⟩,⟨Z522,(R u37 (R Z1888 u5 5) 37),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3963 u15 15)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2070 57),Z3333,(R Z4045 u90 90)⟩,⟨(R (R (R u85 (R Z1075 u69 69) 85) u86 86) u93 93),(R u101 Z2316 101),Z3641,(R Z4159 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1167 85),Z2382,Z3710⟩,⟨Z344,(R u37 (R u1 Z1678 1) 37),Z2645,Z3879⟩,⟨Z557,(R u101 Z1933 101),(R u121 Z3029 121),Z3989⟩,⟨Z942,(R Z2166 u122 122),Z3473,Z4087⟩⟩,⟨⟨(R u1 Z92 1),Z1235,(R Z2429 u127 127),Z3754⟩,⟨(R u65 Z434 65),Z1756,(R u101 (R u85 Z2745 85) 101),Z3907⟩,⟨(R Z613 u80 80),Z1983,(R u63 (R u57 Z3117 57) 63),Z4007⟩,⟨Z981,Z2211,Z3519,Z4119⟩⟩,⟨⟨Z149,Z1358,(R Z2486 u80 80),Z3782⟩,⟨(R u78 Z486 78),Z1810,(R u56 Z2813 56),Z3927⟩,⟨(R Z771 u80 80),(R u56 (R u36 Z2023 36) 56),(R u96 Z3309 96),Z4029⟩,⟨Z1028,Z2268,Z3574,Z4141⟩⟩,⟨⟨Z181,Z1553,(R Z2592 u122 122),Z3830⟩,⟨(R Z534 u15 15),(R u101 Z1892 101),(R u57 Z2925 57),(R Z3968 u15 15)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2093 121),Z3341,Z4052⟩,⟨(R u21 Z1083 21),Z2330,Z3653,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1133 21),Z2343,Z3661⟩,⟨(R Z193 u100 100),(R u96 Z1585 96),(R Z2617 u52 52),Z3840⟩,⟨Z543,(R u101 Z1901 101),(R u121 Z2935 121),(R Z3974 u15 15)⟩,⟨Z898,Z2112,Z3433,Z4058⟩⟩,⟨⟨(R u65 Z63 65),Z1180,(R u63 Z2390 63),Z3718⟩,⟨Z359,Z1712,Z2688,Z3884⟩,⟨Z565,(R u101 Z1939 101),Z3084,Z3996⟩,⟨Z954,Z2181,Z3495,Z4093⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1251 57),Z2439,Z3761⟩,⟨(R u65 Z449 65),Z1765,(R u56 Z2766 56),Z3912⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 Z1995 101),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4014 u126 126)⟩,⟨Z988,Z2221,Z3531,Z4126⟩⟩,⟨⟨(R u36 Z156 36),Z1378,(R u121 Z2516 121),Z3789⟩,⟨Z500,(R u36 Z1822 36),Z2851,Z3933⟩,⟨Z795,(R u56 Z2031 56),Z3321,(R Z4037 u90 90)⟩,⟨(R Z1041 u92 92),(R u37 Z2278 37),Z3591,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1143 21),(R u78 Z2359 78),Z3668⟩,⟨(R u78 Z291 78),(R u96 (R u94 Z1636 94) 96),Z2630,Z3868⟩,⟨Z547,(R u37 Z1907 37),(R u121 Z2940 121),(R (R Z3979 u15 15) u126 126)⟩,⟨Z903,(R (R Z2141 u44 44) u58 58),Z3439,(R Z4063 u126 126)⟩⟩,⟨⟨(R u65 Z67 65),(R u56 Z1198 56),Z2409,Z3724⟩,⟨Z402,(R u36 Z1726 36),Z2700,(R Z3897 u15 15)⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1959 37),(R (R Z3101 u92 92) u122 122),Z4000⟩,⟨Z962,(R (R Z2193 u44 44) u59 59),Z3508,(R Z4099 u126 126)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2461 u44 44) u64 64),Z3769⟩,⟨Z462,(R u36 Z1774 36),Z2770,(R Z3919 u15 15)⟩,⟨(R u78 Z648 78),(R u101 Z2000 101),(R u63 Z3227 63),Z4021⟩,⟨Z995,Z2253,Z3563,(R Z4131 u126 126)⟩⟩,⟨⟨(R u36 Z160 36),(R Z1389 u92 92),(R (R Z2565 u52 52) u58 58),Z3816⟩,⟨Z516,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u56 Z2875 56),(R Z3938 u126 126)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2060 u100 100) u120 120),Z3327,(R Z4042 u90 90)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2299,Z3620,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1158 85),(R u78 Z2370 78),Z3684⟩,⟨Z334,(R u37 (R u1 Z1666 1) 37),Z2642,Z3876⟩,⟨Z554,(R u37 Z1913 37),(R (R u121 Z2945 121) u122 122),(R Z3984 u90 90)⟩,⟨(R (R Z934 u86 86) u90 90),Z2154,Z3469,Z4084⟩⟩,⟨⟨(R u65 Z71 65),Z1214,Z2417,Z3746⟩,⟨(R u1 Z408 1),Z1732,(R u37 (R u21 Z2720 21) 37),(R Z3901 u90 90)⟩,⟨Z595,(R u37 Z1971 37),(R u63 (R u57 Z3106 57) 63),Z4004⟩,⟨Z971,Z2198,Z3514,Z4116⟩⟩,⟨⟨Z139,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2483 u80 80),Z3776⟩,⟨Z474,Z1791,Z2806,(R Z3923 u90 90)⟩,⟨(R u78 Z706 78),(R u56 (R u36 Z2017 36) 56),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4026⟩,⟨(R (R Z1013 u28 28) u52 52),Z2261,Z3569,Z4136⟩⟩,⟨⟨Z175,Z1393,(R Z2588 u122 122),Z3827⟩,⟨Z528,(R u101 Z1889 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R Z3964 u15 15) u90 90)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2074 57),Z3335,(R (R Z4047 u60 60) u90 90)⟩,⟨(R u21 Z1077 21),(R u101 Z2317 101),Z3642,(R (R Z4165 u60 60) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1168 85),Z2383,Z3712⟩,⟨Z346,(R u101 (R u65 Z1692 65) 101),Z2646,Z3880⟩,⟨Z558,(R u101 Z1934 101),(R u121 Z3039 121),Z3990⟩,⟨Z943,(R Z2167 u122 122),Z3475,Z4088⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1239 57),(R Z2432 u127 127),Z3756⟩,⟨(R u65 Z437 65),Z1757,(R u101 (R u85 Z2746 85) 101),Z3908⟩,⟨(R (R Z614 u80 80) u92 92),(R u101 Z1985 101),(R u63 (R u57 Z3118 57) 63),Z4008⟩,⟨Z982,Z2217,Z3521,(R Z4121 u60 60)⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z1363 u28 28) u59 59),(R Z2487 u80 80),Z3783⟩,⟨Z489,Z1811,(R u63 (R u56 Z2814 56) 63),Z3929⟩,⟨(R Z772 u80 80),(R u56 Z2025 56),(R (R (R Z3311 u120 120) u126 126) u127 127),(R Z4031 u60 60)⟩,⟨(R Z1036 u92 92),(R Z2271 u100 100),Z3575,Z4142⟩⟩,⟨⟨Z184,(R u63 Z1566 63),(R Z2593 u122 122),Z3832⟩,⟨(R Z538 u15 15),(R u101 Z1894 101),(R u57 Z2926 57),(R Z3970 u15 15)⟩,⟨Z883,(R u121 Z2096 121),Z3401,Z4054⟩,⟨(R Z1102 u30 30),Z2332,Z3654,(R Z1102 u30 30)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
