import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2751182 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906218125) (lf 5704933395) (lf 3293449)) (node (lf 13892968591) (lf 30239925518358) (lf 15101239453) (lf 3342703)) (node (lf 10537312397) (lf 140200551833775) (lf 495453140528414790) (lf 125356405981236)) (node (lf 56628540137479) (lf 745551) (lf 67076786634802) (lf 16643981419))) (node (node (lf 4630814725) (lf 12819226791) (lf 696388) (lf 3260715)) (node (lf 10403094675) (lf 136351858475188) (lf 12913153249393756520526) (lf 136349106503696)) (node (lf 6509830173) (lf 1614019) (lf 893035) (lf 139650191573046)) (node (lf 26940786663433) (lf 7315529805) (lf 13946306040904549089338) (lf 26940786663433))) (node (node (lf 10134560903) (lf 11879686313) (lf 999917878962176150) (lf 3293509)) (node (lf 954862087519248530) (lf 12550824091) (lf 17114587351) (lf 11274616867)) (node (lf 1351717) (lf 125908377182341) (lf 1941677) (lf 16644595832)) (node (lf 101716705222793) (lf 6375989319) (lf 69827243532351) (lf 101716705222793))) (node (node (lf 92918464454791) (lf 12550824083) (lf 6376087579) (lf 3342673)) (node (lf 2147663880) (lf 12685058221) (lf 1876069) (lf 13087604776)) (node (lf 125906229469349) (lf 14027382981) (lf 140203773255855) (lf 136353804124246)) (node (lf 1925307) (lf 1712335) (lf 17249067233) (lf 1925307)))) (node (node (node (lf 548883) (lf 4228259887) (lf 14430150867) (lf 3244315)) (node (lf 114908697043081) (lf 101717107859607) (lf 1745101) (lf 3277179)) (node (lf 12819062927) (lf 4228358177) (lf 495452590436827174) (lf 136351522422836)) (node (lf 127005338443943) (lf 1695949) (lf 1859795) (lf 139654620758136))) (node (node (lf 13221568645) (lf 16040452239) (lf 14564368581) (lf 3211569)) (node (lf 12013756563) (lf 4228358203) (lf 15101321435) (lf 98966515908636)) (node (lf 270353) (lf 1613893) (lf 1941739) (lf 14362894422)) (node (lf 216195324652584968) (lf 486432745389064204) (lf 17114816731) (lf 216195324652584968))) (node (node (lf 13355835527) (lf 1466419) (lf 123709622509781) (lf 3293511)) (node (lf 5838659603) (lf 4094124085) (lf 6510329936) (lf 1597475)) (node (lf 55528894308389) (lf 12027664488512300269574) (lf 69826438291535) (lf 123159530176596)) (node (lf 828759099802173576) (lf 14966989007) (lf 69827176415294) (lf 828759099802173576))) (node (node (lf 11342520453) (lf 3557179428) (lf 14967070931) (lf 3211615)) (node (lf 262152) (lf 4228341815) (lf 468429893160960036) (lf 125355600674856)) (node (lf 125906229436549) (lf 14027382921) (lf 140753462198480) (lf 15033262176)) (node (lf 4094042157) (lf 14027448465) (lf 3162371) (lf 4094042157)))) (node (node (node (lf 1597573) (lf 7449468967) (lf 14430134419) (lf 3211559)) (node (lf 7674566190327676371080) (lf 828762948696850582) (lf 1008926177527169180) (lf 9664225296)) (node (lf 999887088542466190) (lf 4161241120) (lf 130857387704486) (lf 116560447045686)) (node (lf 100617059360903) (lf 1695939) (lf 2039929) (lf 100617059360903))) (node (node (lf 7231862348606289805445) (lf 3288719377) (lf 1761367) (lf 3277107)) (node (lf 117108525670547) (lf 4228341811) (lf 140202833862863) (lf 116558702215196)) (node (lf 10805813393) (lf 11953940561512599404548) (lf 1941613) (lf 15302418532)) (node (lf 468400752277356552) (lf 1679557) (lf 2105581) (lf 468400752277356552))) (node (node (lf 7305658333200028598407) (lf 3959873587) (lf 136904298930391) (lf 3244363)) (node (lf 10256777044238822162438) (lf 4094074909) (lf 15101321433) (lf 15301640227)) (node (lf 55528357404677) (lf 13893165191) (lf 17114718439) (lf 15772319828)) (node (lf 876591) (lf 13893165199) (lf 1153061709118423230) (lf 876591))) (node (node (lf 95118293082253) (lf 846777897163571364) (lf 15101288661) (lf 3342687)) (node (lf 14698127515) (lf 8523341871) (lf 129757741859012) (lf 136350717116456)) (node (lf 1026919682362613892) (lf 972891882010476680) (lf 140753461969072) (lf 126459138850916)) (node (lf 11879686309) (lf 14027432081) (lf 3252619) (lf 11879686309)))) (node (node (node (lf 106662426886276) (lf 11879702695) (lf 5704925252) (lf 3326247)) (node (lf 1204243) (lf 136901614297269) (lf 53332690001999) (lf 123154966773776)) (node (lf 999903581216882830) (lf 565315) (lf 57731273498665) (lf 126456051843126)) (node (lf 1035927981531660455) (lf 1925339) (lf 16711876792) (lf 1035927981531660455))) (node (node (lf 2617434119) (lf 11215841098488869093392) (lf 47834259308566) (lf 3277119)) (node (lf 117110136348821) (lf 16845873339) (lf 14967070935) (lf 126454307012636)) (node (lf 303139) (lf 14295801989) (lf 1941733) (lf 1925187)) (node (lf 97318121824393) (lf 1695823) (lf 140754267504828) (lf 97318121824393))) (node (node (lf 1140924421) (lf 12550840499) (lf 16711885013) (lf 3211601)) (node (lf 12282159239) (lf 103916399665309) (lf 6913040483) (lf 17046683683)) (node (lf 99517413531813) (lf 127008023109831) (lf 17114718383) (lf 125358687682646)) (node (lf 1532077) (lf 1712209) (lf 2105599) (lf 1532077))) (node (node (lf 918828892453707908) (lf 846777897163456660) (lf 14698586269) (lf 3342701)) (node (lf 981886983818403986) (lf 12819325111) (lf 129757741613220) (lf 13087703092)) (node (lf 56628003282983) (lf 118761216049288) (lf 1007667) (lf 139653278580836)) (node (lf 12684992677) (lf 15101206673) (lf 3326211) (lf 12684992677))))) (node (node (node (node (lf 155653) (lf 8707709976289488437388) (lf 6107619411) (lf 3326221)) (node (lf 44533509398537) (lf 34088551759894) (lf 1843405) (lf 3252619)) (node (lf 12684861581) (lf 17114325175) (lf 495453140528414758) (lf 126455917625396)) (node (lf 88858040197222780681601030) (lf 876623) (lf 2056419) (lf 16644923512))) (node (node (lf 9463472261) (lf 11745419407) (lf 119311307530389) (lf 3309867)) (node (lf 14161191059) (lf 136351858475176) (lf 12913288357382577635406) (lf 139647641436176)) (node (lf 2214830097) (lf 1630403) (lf 909419) (lf 14227767363)) (node (lf 26940786647049) (lf 5436448781) (lf 2089211) (lf 26940786647049))) (node (node (lf 11208302727) (lf 11879686289) (lf 972895731106496662) (lf 3342661)) (node (lf 954862087519248516) (lf 16845856923) (lf 17114587343) (lf 12080021539)) (node (lf 29140078370853) (lf 8412670172895966150788) (lf 15906480301) (lf 17046683715)) (node (lf 828759099802173604) (lf 7449731143) (lf 69826438225983) (lf 828759099802173604))) (node (node (lf 9731907719) (lf 1482805) (lf 1827035) (lf 3162451)) (node (lf 262166) (lf 12685058205) (lf 55531981545509) (lf 116559507521576)) (node (lf 125905424130181) (lf 14564253893) (lf 9372022478413690945710) (lf 139652339056726)) (node (lf 128655344124076) (lf 14027448465) (lf 2105593) (lf 128655344124076)))) (node (node (node (lf 9518817198302440767492) (lf 7449485359) (lf 14698586323) (lf 3277083)) (node (lf 97317584773261) (lf 105015642742935) (lf 14295867549) (lf 85771570872336)) (node (lf 12819030159) (lf 4228259873) (lf 127008828350631) (lf 139650057355316)) (node (lf 100616656707719) (lf 1679555) (lf 1859763) (lf 100616656707719))) (node (node (lf 11074183301) (lf 8781505959783715618958) (lf 14564368533) (lf 3244337)) (node (lf 14161240211) (lf 4094124083) (lf 123710025162959) (lf 100066027552796)) (node (lf 6509830161) (lf 55531042086981) (lf 1958123) (lf 15033172035)) (node (lf 468400752277372964) (lf 14027432133) (lf 17114816699) (lf 468400752277372964))) (node (node (lf 11208417415) (lf 3691421747) (lf 14564384981) (lf 3342663)) (node (lf 3691175943) (lf 4094124061) (lf 6510329888) (lf 14227767331)) (node (lf 55528088969221) (lf 12027736546106338197510) (lf 69826438291503) (lf 125358553464916)) (node (lf 828759099802157192) (lf 16040730831) (lf 69826371108926) (lf 828759099802157192))) (node (node (lf 11342585993) (lf 4026966052) (lf 16846151899) (lf 3244383)) (node (lf 1270064576834265106) (lf 8523341883) (lf 486444291670442020) (lf 126455112319016)) (node (lf 810742502202318980) (lf 14564253833) (lf 140753462198448) (lf 15772418144)) (node (lf 7315267629) (lf 1712333) (lf 3187075) (lf 7315267629)))) (node (node (node (lf 1204359) (lf 4228243471) (lf 14698569875) (lf 3227943)) (node (lf 7674638256168252850316) (lf 855785096552431766) (lf 1826911) (lf 13087408144)) (node (lf 999903581619568790) (lf 4161142816) (lf 127008761233574) (lf 117659958689846)) (node (lf 127005875364007) (lf 1794255) (lf 17181909208) (lf 127005875364007))) (node (node (lf 1543577607) (lf 3288703017) (lf 52232641372183) (lf 3178813)) (node (lf 117110136283283) (lf 8254906427) (lf 15101321423) (lf 117658213859356)) (node (lf 15100813469) (lf 14295867589) (lf 59930162339885) (lf 15435874371)) (node (lf 97318121824421) (lf 15906480325) (lf 17248919741) (lf 97318121824421))) (node (node (lf 1122313) (lf 3691405331) (lf 16711885015) (lf 3293515)) (node (lf 12282159251) (lf 4094009373) (lf 15101321377) (lf 15435874339)) (node (lf 55528894275589) (lf 15503909063) (lf 16040911055) (lf 136353669906516)) (node (lf 876603) (lf 16040845519) (lf 1153061708313116862) (lf 876603))) (node (node (lf 112710479126669) (lf 846777897163571348) (lf 1843419) (lf 3342691)) (node (lf 12550627475) (lf 69823216705591) (lf 129757741858980) (lf 139649252048936)) (node (lf 1026919682631049348) (lf 114362498449544) (lf 140753327751344) (lf 15301697636)) (node (lf 12685025453) (lf 1843409) (lf 3260675) (lf 12685025453)))) (node (node (node (lf 2483101701) (lf 12819243183) (lf 5704925252) (lf 3162411)) (node (lf 1812127763) (lf 136901614297257) (lf 69825498701911) (lf 125353990062096)) (node (lf 1318945) (lf 581699) (lf 66527500754985) (lf 12214689846)) (node (lf 1035923583082487942) (lf 1053962173398220994) (lf 2056315) (lf 1035923583082487942))) (node (node (lf 4764917767) (lf 97318524493969) (lf 51682885550102) (lf 3350935)) (node (lf 117110136283269) (lf 12819325107) (lf 17114587355) (lf 15771861020)) (node (lf 319523) (lf 15369543813) (lf 15906676941) (lf 1597547)) (node (lf 101716705222821) (lf 5436465223) (lf 2089087) (lf 101716705222821))) (node (node (lf 2751537157) (lf 12148170899) (lf 16711950553) (lf 3244369)) (node (lf 14429642887) (lf 12685107381) (lf 106993846205060452603936802) (lf 98967321215016)) (node (lf 95119098552453) (lf 118211393151111) (lf 16040714415) (lf 126458199326806)) (node (lf 1925293) (lf 53331750395921) (lf 17249067233) (lf 1925293))) (node (node (lf 9731956871) (lf 1499191) (lf 1794205) (lf 3211631)) (node (lf 1286173) (lf 140200551866551) (lf 1892455) (lf 116560312827956)) (node (lf 56628540153895) (lf 630851) (lf 811091) (lf 15435915366)) (node (lf 15906218149) (lf 1728595) (lf 3350935) (lf 15906218149))))) (node (node (node (node (lf 155655) (lf 1433647) (lf 5839151123) (lf 3277079)) (node (lf 88520417992845) (lf 101717107957927) (lf 15101173917) (lf 3187075)) (node (lf 6936696433977169445004) (lf 17114325167) (lf 468430992672604198) (lf 12080472116)) (node (lf 88859811084653856798556166) (lf 745539) (lf 2056403) (lf 17046683755))) (node (node (lf 10000343173) (lf 16040452263) (lf 14295916693) (lf 3326251)) (node (lf 10403111059) (lf 136351858458792) (lf 123710025195735) (lf 10469269532)) (node (lf 53328528777233) (lf 1728707) (lf 876643) (lf 14228676692)) (node (lf 57727649128485) (lf 7315497029) (lf 2056411) (lf 57727649128485))) (node (node (lf 13355786375) (lf 11879653521) (lf 999917878962077846) (lf 3211591)) (node (lf 1237015) (lf 9224227824150620029082) (lf 9371954918371161194702) (lf 12214255651)) (node (lf 55528357437477) (lf 1630279) (lf 15906676909) (lf 17047249022)) (node (lf 792726454291169416) (lf 7449862223) (lf 69827176546398) (lf 792726454291169416))) (node (node (lf 11342520455) (lf 32988906012708) (lf 1794259) (lf 3342675)) (node (lf 180232) (lf 12684992669) (lf 486445941139456068) (lf 117659019165736)) (node (lf 99517413499013) (lf 13356277897) (lf 17248936113) (lf 125359358771296)) (node (lf 1417261) (lf 15101206735) (lf 2105569) (lf 1417261)))) (node (node (node (lf 1106053) (lf 4228243495) (lf 14295916691) (lf 3178789)) (node (lf 114910844559501) (lf 855785096552530086) (lf 1745053) (lf 9663963152)) (node (lf 14966841495) (lf 4094042145) (lf 131407143297191) (lf 12214362166)) (node (lf 127005875314855) (lf 1794253) (lf 1728691) (lf 127005875314855))) (node (node (lf 13221666949) (lf 1450033) (lf 14295802005) (lf 3195187)) (node (lf 7748434236364146507923) (lf 4094124059) (lf 140202833862871) (lf 10469531676)) (node (lf 794657) (lf 55531042021381) (lf 1925347) (lf 15033983072)) (node (lf 468396903785332744) (lf 1712333) (lf 16846119099) (lf 468396903785332744))) (node (node (lf 13355901063) (lf 3959857203) (lf 136903762043093) (lf 3162443)) (node (lf 5838659591) (lf 33539064504349) (lf 53332622835744) (lf 14362001443)) (node (lf 29140078338053) (lf 14430101703) (lf 13503516619794991923246) (lf 126458065109076)) (node (lf 483373) (lf 14966972615) (lf 1153061709118554334) (lf 483373))) (node (node (lf 9887797121270329483268) (lf 103916265447589) (lf 14967070875) (lf 3293535)) (node (lf 10537361555) (lf 4228309039) (lf 486445941139210276) (lf 11275165736)) (node (lf 1026919682631073957) (lf 14564335813) (lf 130857723101360) (lf 136354475212896)) (node (lf 4094009381) (lf 14027432081) (lf 3195139) (lf 4094009381)))) (node (node (node (lf 1597575) (lf 7449600047) (lf 8043744303020015894674) (lf 3260711)) (node (lf 7674638256168252850312) (lf 855784546461073558) (lf 53332690034775) (lf 116557896908816)) (node (lf 999903581619568782) (lf 4026925088) (lf 130857387475110) (lf 123157516910646)) (node (lf 127005875298439) (lf 1925327) (lf 17181909176) (lf 127005875298439))) (node (node (lf 2617319431) (lf 3288702993) (lf 51682885648454) (lf 3277117)) (node (lf 99516339626117) (lf 12819341499) (lf 17114603743) (lf 123155772080156)) (node (lf 15100813457) (lf 15369609413) (lf 1639370194860933164) (lf 15436636262)) (node (lf 101716168335525) (lf 1941709) (lf 2105533) (lf 101716168335525))) (node (node (lf 1140924423) (lf 92484965266054652776169490) (lf 15101272277) (lf 3342667)) (node (lf 14429642899) (lf 33538661785629) (lf 9445746397715736690848) (lf 1925155)) (node (lf 88255274378863047984037892) (lf 14430036103) (lf 16040911023) (lf 139652204838996)) (node (lf 10994736881380318609442) (lf 16040714383) (lf 1148555359906676926) (lf 10994736881380318609442))) (node (node (lf 112711552868493) (lf 828761849185206420) (lf 15101288605) (lf 3178861)) (node (lf 14698111123) (lf 69823216672815) (lf 125909249589412) (lf 100067638165556)) (node (lf 1368103) (lf 118760544960648) (lf 1007715) (lf 15772450916)) (node (lf 11879686285) (lf 15101206673) (lf 3293443) (lf 11879686285)))) (node (node (node (lf 4630585349) (lf 11879702671) (lf 696402) (lf 3195179)) (node (lf 5570224147) (lf 136901614280873) (lf 69825498701903) (lf 126453501706256)) (node (lf 2214830097) (lf 680003) (lf 66527500738601) (lf 15772074038)) (node (lf 1384489) (lf 1679437) (lf 8523833435) (lf 1384489))) (node (node (lf 4765048839) (lf 11879702697) (lf 122610110881991) (lf 3178821)) (node (lf 810733704834072708) (lf 12819325083) (lf 140202699579599) (lf 136349911810076)) (node (lf 417827) (lf 125908377247941) (lf 15906676909) (lf 1925315)) (node (lf 97318121808009) (lf 6376005711) (lf 69827243663455) (lf 97318121808009))) (node (node (lf 2751602697) (lf 12550856883) (lf 1794139) (lf 3260753)) (node (lf 14429905047) (lf 12685107357) (lf 15504023779) (lf 100066832859176)) (node (lf 125905692598437) (lf 127008023044231) (lf 140203773452495) (lf 14362173526)) (node (lf 1532079) (lf 1513254010252525584) (lf 17249067257) (lf 1532079))) (node (node (lf 11745239183) (lf 34088551858214) (lf 15101239501) (lf 3285391)) (node (lf 17594132414476) (lf 17114325179) (lf 61029808365607) (lf 117659824472116)) (node (lf 56627600613383) (lf 745549) (lf 811059) (lf 15772467302)) (node (lf 12684992653) (lf 5839167571) (lf 3178761) (lf 12684992653))))) (node (node (node (node (lf 548871) (lf 3288719399) (lf 102157552558725185994768402) (lf 3293463)) (node (lf 97317584773263) (lf 105015777091751) (lf 1843357) (lf 3219847)) (node (lf 10403111055) (lf 1144019321196298414) (lf 495453140528185382) (lf 15772057652)) (node (lf 100617059377319) (lf 12175328519692063703106) (lf 2056371) (lf 17047576702))) (node (node (lf 11074084997) (lf 16040583343) (lf 117112149942421) (lf 3178801)) (node (lf 14161207443) (lf 1531963) (lf 140202833862875) (lf 92369446043676)) (node (lf 6509830173) (lf 1859779) (lf 1007723) (lf 14362001475)) (node (lf 57727649128457) (lf 5167947789) (lf 2056379) (lf 57727649128457))) (node (node (lf 11208351879) (lf 797232803100295312) (lf 999917328870719638) (lf 3227975)) (node (lf 3691175955) (lf 1548349) (lf 1843297) (lf 548899)) (node (lf 29139809902597) (lf 56630687883271) (lf 1957999) (lf 117661971955796)) (node (lf 828755251310133384) (lf 14027448519) (lf 69827176546366) (lf 828755251310133384))) (node (node (lf 9731907717) (lf 4026966066) (lf 1794203) (lf 3162463)) (node (lf 2147663880) (lf 1564735) (lf 486445941139456036) (lf 123156577386536)) (node (lf 125906229502117) (lf 14564335815) (lf 17248690353) (lf 126458870415456)) (node (lf 3288703013) (lf 123709085573265) (lf 17249018081) (lf 3288703013)))) (node (node (node (lf 1204357) (lf 3154436111) (lf 14698602707) (lf 3227941)) (node (lf 6493974569610265067656) (lf 855785096552530070) (lf 1679517) (lf 98965710602256)) (node (lf 855771900466610318) (lf 4161241136) (lf 130857387704518) (lf 13087719478)) (node (lf 127004935774343) (lf 1925325) (lf 137454121795762) (lf 127004935774343))) (node (node (lf 13221798021) (lf 3288719401) (lf 972894631594852500) (lf 3227955)) (node (lf 99516339626131) (lf 8254890043) (lf 15101321431) (lf 13087506460)) (node (lf 6509830161) (lf 11953868503918561476612) (lf 2056427) (lf 15301640259)) (node (lf 468400752277372936) (lf 15906513101) (lf 2105595) (lf 468400752277372936))) (node (node (lf 13356032135) (lf 3557187603) (lf 15101272279) (lf 3195211)) (node (lf 5838921751) (lf 4094074925) (lf 6510215200) (lf 15033172003)) (node (lf 55528894341157) (lf 15503843527) (lf 13503584176538449985582) (lf 14227955796)) (node (lf 876589) (lf 16040714439) (lf 1153061709118554302) (lf 876589))) (node (node (lf 86321394720901) (lf 101716973625493) (lf 14698569883) (lf 3318163)) (node (lf 12550643867) (lf 8523341879) (lf 125909316706469) (lf 15771959336)) (node (lf 1026915284316102788) (lf 118761216065732) (lf 1153052362329948336) (lf 139653010145376)) (node (lf 7315365933) (lf 123709085556881) (lf 3227907) (lf 7315365933)))) (node (node (node (lf 1597587) (lf 4058562945784431820814) (lf 1744981) (lf 3309863)) (node (lf 7674638256168252833928) (lf 101717107974313) (lf 69825498701915) (lf 117657408552976)) (node (lf 999903581619536014) (lf 1597507) (lf 66527500755045) (lf 125356540198966)) (node (lf 819750800968704134) (lf 1794243) (lf 140754200232120) (lf 819750800968704134))) (node (node (lf 4764803079) (lf 3288670225) (lf 51682885648406) (lf 3211583)) (node (lf 117108525670533) (lf 12685107355) (lf 140202699612375) (lf 125354795368476)) (node (lf 123156108116112) (lf 15369674949) (lf 1639370194860736556) (lf 876611)) (node (lf 101716705222823) (lf 15906480269) (lf 1941693) (lf 101716705222823))) (node (node (lf 2751537159) (lf 12282405043) (lf 136904298930389) (lf 3178833)) (node (lf 118209782145171) (lf 11658617006051033448476) (lf 1859683) (lf 16643981347)) (node (lf 88255274414894044026257412) (lf 15503777927) (lf 17114718415) (lf 123159664394326)) (node (lf 1433773) (lf 8781650092566125265038) (lf 17249067257) (lf 1433773))) (node (node (lf 918828892453732493) (lf 846776247694688404) (lf 1794261) (lf 3195245)) (node (lf 14698373275) (lf 11732696719070832541742) (lf 1062975421309026468) (lf 12080144436)) (node (lf 30239724216359) (lf 118761216065672) (lf 1007699) (lf 136354743648356)) (node (lf 15906250925) (lf 1712273) (lf 3318163) (lf 15906250925)))) (node (node (node (lf 2483134469) (lf 16040468655) (lf 5704925252) (lf 3244331)) (node (lf 10134659219) (lf 101717040857256) (lf 69825364451415) (lf 15771762704)) (node (lf 270365) (lf 811075) (lf 1925227) (lf 136351656640566)) (node (lf 26940786663461) (lf 5436448837) (lf 8523833403) (lf 26940786663461))) (node (node (lf 9597689991) (lf 11879702673) (lf 999917878962176198) (lf 3195205)) (node (lf 954848892909928580) (lf 16845889723) (lf 14967038159) (lf 139648446742556)) (node (lf 811043) (lf 125907840311429) (lf 1941709) (lf 16643981379)) (node (lf 101716168319113) (lf 7449747535) (lf 69827243663423) (lf 101716168319113))) (node (node (lf 9740061023700435124228) (lf 12282388627) (lf 6376087635) (lf 3293521)) (node (lf 118209782145159) (lf 103915996946589) (lf 1053968771944571074) (lf 11274838056)) (node (lf 99517145063557) (lf 8486466157489704943750) (lf 140203773452463) (lf 15772336214)) (node (lf 1925295) (lf 1513262256791076880) (lf 141304358969569) (lf 1925295))) (node (node (lf 13892722831) (lf 34088551858198) (lf 1843413) (lf 3309935)) (node (lf 32987496554508) (lf 12819292335) (lf 61029808136231) (lf 123157382692916)) (node (lf 56628540203047) (lf 876621) (lf 679987) (lf 139653412798566)) (node (lf 15906349229) (lf 6107603027) (lf 3211529) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9e22d0c5270b41 0x59605a816505be 0x10da3c5c257051d 0x15dc2e4478d87fa) (w 0x45c02683d68f1f 0x1e4610d821f0966 0x10fa3c9c24b04cd 0x162c2884795897a)) (q (w 0x1e6606780e28f2f 0x10da3cdc57904fd 0x92c13f479d8afe 0x1e861fe841c8f3f) (w 0x1e8e07680af0209 0x1e96255834d0889 0x2ec3d3c339085d 0x1eae16882668f53))) (q (q (w 0x1eb612f825d01f1 0x1c0230ac67d0c29 0x14e43a547af8a72 0x1ece26c85008f63) (w 0x1ed638484590df5 0x164a3dbc6870c9d 0x1dbc3b687b98bae 0x1ef61aa80508f77)) (q (w 0xa3a3dfc3030525 0x14e427847c18606 0x144a3e2c3370f87 0xd4c22147c7831a) (w 0x1f2e2bb85c48f93 0x16e220dc3fd0835 0xd5422247cd8b46 0x5843ba81e28f9f)))) (q (q (q (w 0xbbc2e447d182b2 0x1f5628b87648fa7 0x83e109820f04f9 0x181a109c24b04d1) (w 0x19bc32945f78bee 0x181e0ea83870c46 0xa423ebc55903c5 0x96c13947d98316)) (q (w 0x623eec0b30fb7 0x17ec31247df86aa 0x15f4274462583aa 0x1f8e17383128fc3) (w 0xeae1ba83ab06ed 0x623f2c1f103c5 0x61c14947418e82 0xbee17d81e28fcf))) (q (q (w 0x1f7a3f4c29d0b29 0x16742e447df8646 0x1fb629c85688fd7 0xe6a3f7c58d0521) (w 0x15fc20f47f188f6 0x188e31181d48fe7 0x10da3fac3cf0ac5 0x52413547f78f1e)) (q (w 0xf6402983788ff3 0x1ff6177827c8ff7 0x163a3ffc33709e9 0x15fc13348018b5a) (w 0x2016173827c9007 0x15341c387b70cf5 0x20260a081aa900f 0x126c3fe85790fa5))))) (q (q (q (q (w 0x20362d185cc9017 0x187c407c6830bdd 0xb840f148118016 0x203c328481385b6) (w 0x1eb2328c3870016 0xa3c08b81190262 0x20561258264901f 0x10d240bc25704e9)) (q (w 0x4bc26748198936 0x207617783129037 0x9f240fc57d04f9 0xb940f148218496) (w 0x123c3f842dd85ba 0x208e0a484e88fe3 0x45c08882bd060d 0x17e62fd85f8904b))) (q (q (w 0x13922fdc25b0159 0x78a413c4190af6 0x9d413982f903f2 0x163a414c2570f16) (w 0xca4278482b84ba 0x2bc3ed44198832 0x20b60a481aa8fb7 0x2082417c25d03c5)) (q (w 0x15ec20f483185de 0x20d62d2858e9067 0x15c2234c4c508d2 0x4b4265483786ce) (w 0xd9c2a185689073 0x16ac1cd859303c6 0x173c1e6852f0b52 0xf3619182870ba6)))) (q (q (q (w 0x150e2b881f70ad1 0x65a41dc4590b25 0x78a41ec219036e 0x11643a345ab8b56) (w 0x2106067843a907f 0x2102421c4590e21 0x202c42148458936 0x8b418a484382ea)) (q (w 0x21261ec84ce908f 0x17be2f885ef0015 0x9a42f8c57f0839 0x213607781129097) (w 0x1a02400c40f1001 0x314071484f8c4a 0x64c417828e90a3 0x214e12b8270905f))) (q (q (w 0x75242ac2bf0b1d 0x187c0ea48119022 0xb7c16c81e28c3f 0x65c2d3882a90af) (w 0x150c10c81b703c6 0x7e413948598ae2 0x217614c885290b7 0x1e2a42fc0ef0589)) (q (w 0x151427948618532 0x1ff42bc85c890c7 0x17ac2f4800a90cb 0x17ae09680e68bd3) (w 0x132a433c0cf0871 0xc0c2ea48698242 0x16aa436c49310d7 0x4f413445ab8a5e)))))) (q (q (q (q (q (w 0x12ec2ea486f8272 0x124c26548718b52 0x21d606580e690e7 0x15c243bc5a30b9d) (w 0x1654286804f107a 0x21e62f1859306ce 0x304018808b0225 0x5b423784130032)) (q (w 0x14e43f888590736 0x15a412385290a7e 0x21dc23485710a86 0x64c14c8287050a) (w 0xc8c0628879031a 0x1654285850d009e 0xd3c1b1836b06ce 0x105c1a985e30b26))) (q (q (w 0x4b4071408b898e 0x4b404580e282db 0x11a61a9883e8117 0x1d523f8c5930116) (w 0x21dc3f884591086 0x22c28682210326 0xbac42747f18b26 0x17142e482150a9a)) (q (w 0x20de41b8592907f 0x1d5442c83fb1031 0xd1422c83670ea2 0x21dc2c9808b0a16) (w 0x13c3f88197050e 0x1d521b3c50d0b2a 0x21044058493101a 0xd9c0c684590e22)))) (q (q (q (w 0x22c2868175068a 0x164c04584690b26 0x14c073408b8bc6 0x11a6342860c86cf) (w 0xa02285c4590b31 0x132a3f8c4390afe 0x924133480b8936 0x210e06787f09083)) (q (w 0x24a427c249051d 0x97c2c748598486 0x3b40564879881a 0x15c243ec0b110f7) (w 0x178c2c9487f8bc6 0x220e05081109103 0xb0e16182c10b1d 0x1ede1c387b70cd1))) (q (q (w 0x1052442c2370629 0x20f441b4887814e 0xf3241bc50d009e 0x165428688370326) (w 0x143614c8594879b 0x1dbc41bc45b0b25 0x1dba1e6c08b079a 0x20f61e6808b0bce)) (q (w 0x20f2444c11f0f31 0x10ba1e6c3cd0bba 0xebc2b5483d8812 0x221c2c743af8ae2) (w 0x14bc1cc852d0e7a 0x10e42bd8500910f 0x161c0f882709117 0x2520fbc1f70b72))))) (q (q (q (q (w 0x179c2ca488d80fa 0x224626e8512911f 0x186a449c4ab087d 0x11a60ea815708d2) (w 0x225620784a5087d 0x35c44bc4110885 0x226e06b87409133 0x196431fc6870c7d)) (q (w 0x9640b78270913b 0x13c148489f83b2 0x152c30348a1809a 0x137428848a38a92) (w 0x229e1f284d4914b 0x1352454c4af09a9 0x9e2455c3e50956 0x65a456c025004e))) (q (q (w 0x22be110828b0096 0x1f92458c5390b71 0x160c2e747e58436 0x17e62fc800a9167) (w 0xa4245ac4ad0889 0x1f408b48b78086 0x22ee03d80949173 0xa3217dc30105f5)) (q (w 0x168c18085cf044a 0x1e2c11082908603 0x136428148bd84ae 0x216e42d8274917f) (w 0x1412460c4ad0881 0x22f441448c389b2 0x231603f83d69053 0xc0612b83011025)))) (q (q (q (w 0x9d4217833702dd 0x23261f98376918f 0x232e0218047011d 0x233629d833509e1) (w 0x16aa467c4dd0a1d 0x23462e985d10ab2 0x16ac0f182fd0ba1 0x158e295856291a7)) (q (w 0x137a1afc32306bd 0xc9420a44df864e 0xd0e1908342882b 0x1fd23d2c44f0f49) (w 0x148429b47f58a56 0x14d629085348a6f 0x6120c1c13b0305 0x4f412a41858276))) (q (q (w 0x101e18e840684ab 0xd22198c3190661 0xc6c1a543498636 0x153e291854e8697) (w 0x1532197c319065d 0x149426d454d8a46 0x55609c815489b7 0x16620abc13902ad)) (q (w 0xb840fb48d58536 0x228e29188a283ef 0x2a10ec21d0f21 0x17b400545f58bea) (w 0x2e2f9800a8bdb 0x7522f9c61b03a9 0x18840ea461b8c3a 0x1876317825483ab))))))) (q (q (q (q (q (q (w 0x952310c63104a9 0x19341c342558c5a 0x18be32783868c5b 0xe1a318c653070d) (w 0x199420343878caa 0x101e33184068c9b 0x168226dc67309b5 0x1a1433345a18d12)) (q (w 0x17ce34285f28c9f 0x101a316c6850c59 0x1a1c33b44078d0a 0x17b634385ec8ca7) (w 0x95230dc6870c35 0x1a1c31742558d0e 0x183e341860e8c5f 0x191a309c6830c25))) (q (q (w 0x1a0c30e46478d06 0x195633e865c8c3b 0x752005c67d0015 0x19bc30041d58cfa) (w 0x190633786408c03 0x197a324c66f0c91 0x19bc336465d8cde 0x17d633785f48cbf)) (q (w 0x1862318c66f0c61 0x18ec30146198c76 0x18ee39e80188c07 0x621c8c3910031) (w 0xc8400c4325864a 0x198e36480188643 0x62332c73b0031 0xc8c00c4317862e)))) (q (q (q (w 0xc9e19380188647 0x621c5c38b0031 0x1b8400c4397872e 0x19b639880188ccf) (w 0x62337c7250031 0x1ca400c46738e8a 0x19f638780188cef 0x62341c7350031)) (q (w 0x1be400c46858e5a 0x1a2634980188d0f 0xe6a00cc6af0031 0x441cd4017802e) (w 0x5600a839a8023 0xa4a1cdc13f09b5 0x15f413444db905e 0x5243f082648d27))) (q (q (w 0x93c12688108d5f 0x9ac13381470d93 0x5400b87408dc3 0xde237cc7830022) (w 0xa3a387c3f30676 0xb4418a472585f6 0x7ac1d286068e53 0x1cb627384e90a42)) (q (w 0xc92398c15f04e9 0x1e5a39ac7ef0316 0x232c148473b8aa2 0x167c3e9473d81be) (w 0x1e46260880c8e8b 0x9643cbc02b04e1 0xffc32847e1913e 0x50427446518802))))) (q (q (q (q (w 0x20463f982668fdf 0x9ca417c5a30ba1 0x17ba3f0c2590fc2 0x125c3f5489f818e) (w 0x235e057866e8fd7 0x34246cc17b117d 0x6aa302c00b0c0a 0x2b246dc13b0272)) (q (w 0x96c20888dd81aa 0x38a46fc0af01da 0x15c2fc48e1818e 0x238e47080e900b6) (w 0x2396063825304fd 0x20ba473c11b10a1 0x12dc37c48e98982 0x23ae43b882f07a6))) (q (q (w 0x107a476c57f04fd 0x1752477c31d0632 0x75431a48f18982 0x52c19748f385ae) (w 0x23ca47ac4e509ce 0x2ec18b41ef83de 0xed447548f78166 0xd343ca48eb8f9a)) (q (w 0x12fc25c86f88f2b 0x122406e844111f3 0x9f247dc4090896 0x5433948fd8af2) (w 0x25a47fc7870022 0x22ea480c06f00ce 0x139c36848bb80c6 0x227a481c139027e)))) (q (q (q (w 0x36c3e7489f8196 0x1602482c7410f9f 0x22ec3a0490784a2 0x36c3a049099202) (w 0x37c44d490b81aa 0x82410585c69137 0x243e1ff841c921b 0xef429b86750c5a)) (q (w 0x23bc26784cb0742 0x24460f5812d0a42 0x1cb4489c1a301d1 0x18bc0e981d10a4a) (w 0x8dc1ee41d38cb2 0x95c15141d383a6 0x6b248ac27904ee 0x245e02b80e70072))) (q (q (w 0x240c477890f03a5 0xef448888270656 0x243e09684cf0996 0x20ba0e9c8ef03a5) (w 0x24662ec89118606 0x246e31686750a6d 0x247629081eb0742 0x246e0f585211235)) (q (w 0x82410388fd1219 0x247e2f9862691fb 0x18b61ee862d0cad 0x18fc317831f11e9) (w 0x10fa32bc3dd0cb2 0x7ac29b492186a6 0x195c29288f48a6f 0x196431f86530a6e)))))) (q (q (q (q (q (w 0x112c220465787ba 0x244c27649238812 0x195c1cf83a11227 0x24961de8497046e) (w 0x1544493c5d91019 0x1d52494c7190e42 0x24a406e89231232 0x14dc47a892989b2)) (q (w 0xf7432c863f0ca6 0x1392495c3bd0926 0x24ac1cf83a11252 0x68414049298926) (w 0x16c07441a181ce 0x31c06585ed1257 0x240c47a857d0342 0xe1431f86530a6e))) (q (q (w 0x18fe1ee86570cb2 0x32c2f686690945 0x15f40a581a1018e 0xe8427284ed1206) (w 0x18fc1bd837d073e 0x249411b83bd1252 0x4b426584cf121e 0x194e29284e68c7f)) (q (w 0x187a32cc5d9105d 0x19a6158861d8c3a 0xf7247ac57d0a09 0xec282489d913a) (w 0x249602b80d0921f 0x24a61058207117d 0x1942496c4d909cd 0x23bc20e84210656)))) (q (q (q (w 0xf041e28500925f 0x190e321832e878b 0x18aa487c039121d 0xe7c197462b8bde) (w 0x24ce2a885709263 0xf7249ac4d909c9 0x19e21bec38106fa 0xe0629085370c4a)) (q (w 0x14de29385230b89 0x19e6175859f0b91 0x154449bc3f70ad9 0x24ee1a9850e9273) (w 0xdca49ec4d9121d 0x1dfc351835307ee 0x25062ec88e8927f 0x127426683bf0b89))) (q (q (w 0x194e29086529287 0x3a24a2c02f0641 0x15c43a494780ae 0x2526491874a90eb) (w 0x35c336844b0f51 0x1d2c491840901be 0x252606289489297 0x39c129805b0be9)) (q (w 0x1dcc31189490342 0x68643a872f0da2 0xb2c129c48d0d6d 0x1c5c0d082e90622) (w 0x8bc096874b1296 0x27420e41a18466 0x183c0ab89169293 0x245e311861f0bea))))) (q (q (q (q (w 0x1b444a489470c09 0x38c096892b0e5e 0xffc251494b825a 0xe6c2a685810b8e) (w 0xc4413e82af02f6 0x19c434082e904a2 0x252c47088e3122e 0x124c1de81a11256)) (q (w 0x8bc11984cb099e 0x1b443b98263025a 0x5433641a18e5e 0x682338c011002e) (w 0x16c0d841a18c7e 0x112c3e441b18296 0x154428a463f8812 0x245e06e829491c7))) (q (q (w 0x252e06284930889 0x209a4a6c057125d 0xf72413c39f0742 0x15c02e85ef0cb6) (w 0x209c20e80e90802 0x23bc26784cb077a 0x17224a7c8db1256 0xe7c44e45c9893a)) (q (w 0x8340f7489d9262 0x236c0d5865309da 0xbc447941ef8552 0xdf41ee84a306fe) (w 0x18cc31a864f0caa 0x236c0f7814505ae 0x19820f7c2a9077a 0xe8c03683dd0c06)))) (q (q (q (w 0x2c1bd83dc80db 0x1184075860b0caa 0x38c03680fd0136 0x17444e81ef05a6) (w 0xc4c15480e900ae 0x6c446d8263062a 0x2e26784cb077a 0x167c2e3406d8342)) (q (w 0xb5e2ab880c83df 0xdf617085410f99 0x1b603681a1129d 0x24a230c7e103c5) (w 0x1a2a251c07f07d2 0x4b40364603891a 0x182e00b832280db 0x18ce26584930cb1))) (q (q (w 0x684096831305ce 0x6ac0f684688c6b 0x3a414a805b02ea 0xbc438b825701ba) (w 0xaa431a877905de 0x4b418a831305ce 0x1b443b981a104c6 0x1a042a6406d80da)) (q (w 0x1c42a082028343 0x240445d866c88d3 0x22bc223463587ee 0x160c2c484c10baa) (w 0x67447185510a1e 0x69e0d380e88c9f 0x10fa329c5a710bd 0x1956204844b10e6)))))))) (q (q (q (q (q (q (q (w 0x107231ac1310c69 0x124c223866187f6 0xbbc38b84cb01ba 0x1d2c32787790626) (w 0x1dc41a981a70caa 0x4b4036851d0a36 0x193e2a8851080db 0x188a32ac5591025)) (q (w 0x24523f0c22f0466 0xc4a44ec0b905c6 0x64c28848af85e2 0xe7c48948bb8aaa) (w 0x195e11b891d0cae 0x154438988d90eb5 0x20bc40682fb0a8e 0xdf42ec851d0ebe))) (q (q (w 0x1d6426584930bb2 0x17641be491380da 0xef43938656923b 0x14742658497099e) (w 0x147420b800b082e 0x253c41381d28017 0x1d8c24b800b0e8e 0x132c26783bd1226)) (q (w 0x1b43ac851d0d9a 0x4400a86768017 0x2a036c75f002e 0x4c4484400b825a) (w 0x18e631c82f683a7 0x110232bc05d035d 0x216c46349099136 0x24143d4825b0166)))) (q (q (q (w 0x1ea424989090546 0x37c22148c78812 0xbec2e8490586aa 0x244e2d185d906fa) (w 0xbec43b865511d5 0x19563c185d906fa 0x1182475c2cb0621 0xebc37c44619026)) (q (w 0x173c25b84bd0436 0xdf42308559101a 0xa8c3c185a30bb2 0x16c4a644618caa) (w 0x3a43c086d70cab 0x11ec37c49318ea6 0x112c463494d891e 0x195632a80e8918f))) (q (q (w 0x67424e88c71261 0x11843c487770996 0x2e005819d0ec2 0x118648588f90889) (w 0x1412463c4d909d1 0x136428c88d90786 0x15441d7493182f6 0x112c2048920875f)) (q (w 0x253e1a983769243 0x25461f083eb0df1 0x16e2005c12d0015 0xef426549538b4e) (w 0x203411388d292ab 0x14521bec37d105e 0x15042dc49578aaa 0x25124acc1e31026))))) (q (q (q (q (w 0x160c288495b802a 0x25762ee85510b9a 0x22c2e685830a1d 0x25762ee895d0aa2) (w 0x125e24e84970c61 0x257e2a9834f0a29 0x23fe3c3801711fd 0x1d524b0c589088d)) (q (w 0x151c2e549638982 0x259e260874292cb 0x1f324b4c0dd0f81 0xf6c267496b8bae) (w 0x111c2c4851292db 0xd341aa860a92df 0x25c620487a88c17 0x25ce1a684bf087d))) (q (q (w 0xeae1d5834306e9 0x10824bac5e30015 0x14b426f49778652 0xddc014836e89bf) (w 0x25e61a1836e8053 0x9ca4bdc0b3085d 0xed44b547978f2e 0x114c4ba859292d7)) (q (w 0xbf42e749758016 0x90c11f85ab03c6 0x8fc03e809292fb 0x156418285ce92ff) (w 0x2e442b82729303 0x25f64be85709307 0x20ea216c42d04ed 0x11942c749858bc6)))) (q (q (q (w 0x256403684df04b2 0x14fc2ac85570aa2 0x1a5c1fb857310fe 0x178c3af822d046e) (w 0x1f8c43b49878b46 0x163c232806c9313 0x204c26f825912d6 0x15642ab855112b2)) (q (w 0x1d7c2d189871312 0x127432a44658bc6 0x1d643ae86cd0996 0x11943b189850e8e) (w 0x2e4ba812d0016 0x1c8a232c9290625 0x117c2c0465591de 0xf161e284cc88bf))) (q (q (w 0x133a4bac03d0691 0x247c11c495592aa 0xbb40bf827c923f 0x227c0c08280930f) (w 0x606311861f0bea 0xf141df83bb0a01 0x25401180928777 0x8d611a8314877f)) (q (w 0x14421e2c32d0841 0xf362dd850f079a 0x24c04a802300f1 0x229e25988a68047) (w 0x262626c853109c9 0xcc62f4863d0661 0x18f629e816709e5 0x22e287808b0a21)))))) (q (q (q (q (q (w 0x13c24c5c4dd09e5 0x864047498d89ba 0x1024221498f80fa 0x264e2f185949323) (w 0x16624cac4dd0115 0x37c4c8459988a6 0x13561f984d4932f 0x4f413e4999889e)) (q (w 0xc6c433499b8276 0x47c071499d863a 0x268620f8722933f 0x3a24d1c17b0501) (w 0x48407149a58242 0x26a64ce8726934f 0x174a4d5c49b10d1 0x219c39349ad8ab2))) (q (q (w 0x26be18e831b0896 0x26c613382d10d59 0x79c2d0c1d50b41 0xc5417682ef05d2) (w 0xb44093831104ca 0x92c1c287370d8e 0x26d61a7850e9367 0x17324dbc51d09d1)) (q (w 0xc6c40c49b98aa2 0xabc48349bb863a 0x26f618f831d120f 0xc7c18e824b0b01) (w 0x155c25885d2937f 0x270e12587aa9383 0x26da4e2c337085d 0x26de18f83190292)))) (q (q (q (w 0x174a4e3c1fb02d5 0x130c2e949c9896a 0xa44bc49cb8aae 0x26f40f4838092f3) (w 0x1b1c189831109d6 0x8141bd831f0632 0x5640b081e30e5e 0x9cc13b82a30282)) (q (w 0x164439c8311058e 0x26bc220437b8e1a 0x1c8c1bd82ef12ce 0xc644ce87270842) (w 0x1ffa1bdc11f0e1a 0x3cc1bd44eb89ba 0x2ac05080ed0d5a 0x26c2050c0a9014a))) (q (q (w 0x28437b824b01da 0x57c15140a18e1a 0x2a647b827304ee 0xadc05489c30ded) (w 0x119c07d80f90582 0xc5c47787230b22 0x1ab2050c70d0142 0x1c8c05080a9891a)) (q (w 0x130c00840a191de 0x77415b88d312d6 0x175c39c80f903b2 0x5b20ecc317091a) (w 0x4425f8441018a 0x1c9c22684090912 0x1d0c18b87391376 0x76623f872b03b2))))) (q (q (q (q (w 0xc3a15bc5a31301 0x76432a42c185de 0x76623380a10e7e 0x2ac25f84530881) (w 0xdee39c8017014a 0x26a41bd84890ca9 0x1136177831086f7 0x119c386837b03b1)) (q (w 0x10ba050c0a10e7e 0x15542b641d98762 0x1ab609684ce86f7 0x171a469c2370625) (w 0x177c41b496785de 0x10fc026844092d7 0xd6e1ad84449303 0x164a4d8c4531101))) (q (q (w 0x13ca4dec4510bce 0xbbc13f49cd8a72 0x13ca4e8c24b139f 0x9fa4e9c5b904da) (w 0xcdc27849d5819e 0x2766122857093af 0x1c324edc2ef0b95 0x122400a499d933a)) (q (w 0x112c3e7846d097e 0x1c9c47787230e72 0x26b2050c0a1133a 0x12fc3e7446d85ce) (w 0x87610e8094933b 0x2776257844f0f9d 0x19524efc05d01d1 0x14e44a949e188fe)))) (q (q (q (w 0x278e10d856e92a7 0x174a4f2c4dd09e9 0x14524f3c3c90796 0x33c4e849e986a6) (w 0x27b6096879893d7 0xfc61f88073012d 0x27be2d182e31161 0x25c24f8c3e10ae1)) (q (w 0xada4f9c70d135e 0x1b1c48f42b78bb2 0x17641be491f8e6e 0x23bc4f9872286fb) (w 0xc5c12d88dc93e7 0x102405088f713e6 0xdda050c8ef0e46 0x124c4c048dd9092))) (q (q (w 0x4b438689af0996 0x1c8c20489e10e56 0x1c344d480a111de 0x1c344d980a88143) (w 0x23bc39189e10e56 0x1c3405086f7137e 0x3a43fd84ce8143 0xf8419b836e8153)) (q (w 0x50427c470d869a 0x26a62ad856a8ff7 0xc424d7c49310d1 0x26fe17389b3824e) (w 0x143a4f0c9e70add 0x103c22049e786ae 0x27d62c484f093e7 0x271e27a89c709e1))))))) (q (q (q (q (q (q (w 0xb4418849f78b12 0x27ee181829493f3 0x136a4fec2e7061d 0x27fe050873905f6) (w 0x16fc2c082490529 0x28418f831d05ce 0x165e2eb85968b7f 0xc3a500c18d0521)) (q (w 0xb5a501c2e7045a 0x97c18b42d78962 0x1f1c0b1829506ae 0x7ec4ff82a5036a) (w 0x28426e84f509e2 0xb3c10285a093ff 0x160413281e3055e 0xc7439c824904ba))) (q (q (w 0xe1418f87370d8e 0x6d415243858142 0x7ec1c2828f052a 0x98c27a84f10282) (w 0x5d428443858142 0x162c2ea82950a8e 0x28418f831b0b06 0xc0c4ff8733070a)) (q (w 0x28440c8743066e 0x10d424980c504c6 0x1c9c18d831d0872 0x168622a872a870b) (w 0x23bc3918591070a 0xc0c39d8294870b 0x115439588190e86 0x23bc39180a1031a)))) (q (q (q (w 0xc6c18e8439018a 0x99a39dc9b70dbe 0x186c40cc2c9049a 0x8440a781830c22) (w 0x145c461850109d2 0x1cbc4db873b0e66 0x1cdc363831b070a 0x9ec18f8319000e)) (q (w 0x1d0a1c2c7270142 0x2842cd85bd10d6 0x18722cdc5470926 0x1b1c33483110556) (w 0x28413d80090e6e 0xc4c2df82f68b7b 0x185431b81830466 0x16f40e6862104aa))) (q (q (w 0x28413d8009000e 0x1c8a003c21102ea 0x4b4395841f08aa 0x14142cd8581000e) (w 0xc6418e831b0a02 0x1c8a003c0c5063e 0x1d0c20f849b0b42 0x146c36f82970f82)) (q (w 0x10e421a80c5000e 0x1c9c18c831d0636 0x2841c286f704ae 0x2620d8722800f) (w 0xc644dd872b08aa 0xc6400441cd8e4e 0x13743e240098e4e 0xc5c07982c484ab))))) (q (q (q (q (w 0x5a413681e30b56 0x1ce426e87ff02ce 0x3ce050830304ae 0x8b411b89390d21) (w 0x14c448a82c7062a 0x147427484e50282 0x1cac09680f30e5e 0x1b7c004845511ee)) (q (w 0x27ec14b8193032a 0x7343a18303051e 0x164418f8319018a 0x2841c286f704ae) (w 0xc6c21c80070e66 0x9ca003c727063a 0x112c0034009852e 0xa5c0b08816800f))) (q (q (w 0xc7400389a081e7 0x1e7414040078632 0x4400b866e839b 0x72217bc751002a) (w 0x164a18bc189047a 0xbc0b5438588ae 0x166e27881f908af 0x140428282110305)) (q (w 0xf8e1f188c48b43 0x3e22d5c09f1105 0xbec43b42bd857a 0x16fe3ce827e8b7b) (w 0x1b241334615819e 0xbbc24d87f68c3b 0x18de2ee86d88c43 0x1e32334c0cf0501)))) (q (q (q (w 0x166436646918936 0x1b2624d88388d8f 0x198a363c2990d8e 0xa6444746df81b2) (w 0x143436386368e77 0x1cc231bc73b0d9e 0x37c3ec46c78176 0x1cee22589708e63)) (q (w 0x21523c6c0dd0521 0x5640b081e309be 0x14c074479d8daa 0x9c40f981cb023e) (w 0x1a943ce82f903c6 0x22f436a80a3015e 0x95c148818d0f16 0x7cc3cb479d852e))) (q (q (w 0x940e582f903c6 0x62c3ce866302be 0x1b5414888bd0f16 0x71a3cec29704ae) (w 0xa2c36f815f004a 0x1a92145c09f052e 0x12c33180b5133e 0x31404f828b051a)) (q (w 0xa2e14b82570f3a 0x1b7a331c6d51025 0x61c17f829301a6 0x9cc13a815f0cc6) (w 0xa2e145829704ae 0x139a331c1931149 0xd4c44846a58a62 0x1b4236fc51d0da2)))))) (q (q (q (q (q (w 0x15b4298892d0a72 0x8dc2a3868d07ee 0x4ec46d8503045a 0x5a3cec13f0272) (w 0x251419a8411106a 0x1f0629c84f309e2 0xd4c0ca850f0aa6 0x1b4426e86d50dbe)) (q (w 0x1b7e28d86d30a3a 0xca419b841b0d95 0x1b7c366853909e2 0x147436884dd04ae) (w 0xa2c360851b0da6 0x10da31bc6370dae 0x1b2436746cb8f96 0xfdc2b685510db2))) (q (q (w 0x4ec0d6805d0d1a 0x1b4c46d822d0272 0xa2c36086370f3a 0x8b41fb85730bca) (w 0x6b402e868d11b6 0x1b0431b81390276 0x14e448146d78516 0x18dc36b86df8a62)) (q (w 0x1b7e31b86de8daf 0x154c44881950f81 0x1b4a3cec35309ba 0x15b42a3879d0a06) (w 0x4fc36a813b07ee 0x1b4e31b8257045a 0xfd436ac44f06f1 0x2c27486cf0652)))) (q (q (q (w 0x1b3436f86d30da2 0x14c02e868d0dae 0x4e409d88db035a 0x18dc14586c1027e) (w 0x4f409d87fc8273 0xa8a09fc1390d8a 0x112c4e2428b833a 0xb9c47442a38812)) (q (w 0x1b3409f86d91336 0x1b1433481390d8a 0x4e609e813b0272 0x1b6209dc55110ed) (w 0x4e609c85d9027e 0x111a09ec4930ba5 0x113c220413f8b0a 0x1a3622784448c6f))) (q (q (w 0x3a20c4c18912ad 0x155c4f846c1823a 0x1b3622c87b88d8b 0x1b0a1e6c5510799) (w 0x165209cc13910de 0xf6426646c38536 0x1b4609683148d9f 0x15ac2b983cb0ac5)) (q (w 0xe6e18f839a8da7 0x230a09dc5d90275 0x145c45f46d78a2e 0x1b7e28b893c8db3) (w 0x1c323cec5d913dd 0x145c496470d8896 0x1f2e09488d28f83 0x30a3ecc51911b1))))) (q (q (q (q (w 0xeaa007c0c1001e 0x1dc2060c375005a 0x1a82061c51b0a3a 0x225a1d5c6f100d6) (w 0x52410947f7813e 0x208e26c8822902f 0x9a242ac01712b5 0x15c0d6486b82a6)) (q (w 0x4e4198486f82fa 0x220e2ed880c8663 0x225e2a082430ae5 0x229620280c90871) (w 0x4e411c891f0c55 0xaa4155827c8c57 0x207e40f85028557 0x392462c20b0412))) (q (q (w 0x1dd433848d9819e 0x236e2d1858e8ce3 0x55a474c0c9086d 0x18340ab48f783ce) (w 0x247e06781cc9207 0x2249cc5d71019 0x4a411a400984ae 0x1040228444846b)) (q (w 0x22561a98894928b 0xd2a3cdc79b0b8d 0xf9c00849578c96 0x176c48843ef87de) (w 0x20fe09c883e92b7 0x1b82451c1391145 0x4e439646e18272 0x17a609c85e88e5b)))) (q (q (q (w 0x19422f6c1390bd9 0x4e42fc46518272 0x17be09c85ee8bf3 0x188a2fac1390be9) (w 0x4e431246238272 0x187e09c861e8c4b 0x186a2f9c1390be5 0x4e40ea461b8272)) (q (w 0x24be09c892e83ab 0x181a302c1390c09 0x4e43f046078272 0x23ce09c88f28fc3) (w 0x227a1c0c1390701 0x4e40c0489f8272 0x4e609c861c8303 0x61230ec5e30d85))) (q (q (w 0x188a30bc5f50c2e 0x52437249718bea 0x7c42b6499b8eb2 0x17a42fe49a183f6) (w 0x184c0c145fd80be 0x5434249b78c3e 0x26ee3b580170022 0x27be29f83eb0ad1)) (q (w 0xc4418a82e90fc1 0xa042be850293e3 0x104406b844093f7 0x281629c857293ff) (w 0x18e2503c14904d1 0xa5c42941d583aa 0x2826105854c8c73 0x1b1a03bc20100ed))))))))) (q (q (q (q (q (q (q (q (w 0x92c4ea4201852e 0x14ac1f985688d8f 0x14a44eb49d58a52 0x14ac4f349d78a5a) (w 0x28c31d49e78a5a 0x14bc3cb82730b1e 0x5ec4104a0b8a5a 0x212e0a4884a941b)) (q (w 0x6ba507c28d0e39 0x170c1414a1182f6 0x28561a285149427 0x1aea4abc5f912ad) (w 0x210c38e4a17891a 0x143c0ba818d068a 0x14b449d875f0a22 0x115c2784a198a56))) (q (q (w 0x14a40ed8a1b89e6 0xfe42b44a1d8a5a 0x14ac045876b0bce 0x163a045c52d0a52) (w 0x287e296852f07f6 0x15a2510c3530ebd 0x14ac511c3f90bca 0x77c0ed82470a52)) (q (w 0xd4c364875e944b 0x2896512876b0f0e 0x21b6295852f10d9 0x287e3838257143d) (w 0x45c08c813101f1 0x14b4295850e81f3 0x8b4096881c944f 0x28945134a298ed6)))) (q (q (q (w 0x6ac0a48a1e944b 0x1d444eb87750a3a 0x1e0c436843507fa 0x14440ba83450116) (w 0x65c510852b0a5a 0x289c512851113ce 0x1bbc116852d0a56 0x22e0ef81db048e)) (q (w 0x77c3ba87d109e5 0xff6296852903c2 0x219a3e8c12d0625 0x1aea433c0cf11da) (w 0xc3c168886d890e 0x22e50c808a91db 0x275e09782450d3d 0x9144f3c1290d3d))) (q (q (w 0xbbc50fc3131433 0x286418a4a21845a 0x121c364876a9433 0x1e62512c2d10d76) (w 0xb4450b4a278612 0x9241258a0e942f 0x13cc0a081bb04ca 0x14b4294830f05ce)) (q (w 0x25dc27841bb845a 0x14a40dd8a170ea2 0x1b7c32841bb8a5a 0x107409680e30776) (w 0x1ce428f832d0656 0x22c3be84d90a2e 0x121c3b58a170ea2 0x1dd421082d10d76))))) (q (q (q (q (w 0x1d4239cca170ea2 0x206a507ca170842 0x9142b4869f07b2 0x1ce2515c5290a56) (w 0x23c43c341bb8376 0x12b42ea473985de 0x18da478c52b0a5e 0x37425782950b1a)) (q (w 0x23c43c382c10e3a 0xc54173812d0ed6 0x18de11681bb061e 0x23c61168a251431) (w 0x23c43c384b50ba9 0x23b4295852f05ce 0x6ec36848ed845a 0x18dc3af88ed0ed6))) (q (q (w 0x57c31d41bb845a 0x12d4368876a8c6f 0x14ac29785d5045a 0xa32476c22d13fa) (w 0xb0438e829704ae 0x8b447687871406 0xa0a476c1bb0e0e 0x109c1ba48f18866)) (q (w 0x6f444388a10846 0x214c1488a0b0b1e 0x14bc14b82570012 0x289c50f44238a5a) (w 0xb1c211871d045a 0x6ec383875f11da 0x14bc17387388847 0x8b450f84278a56)))) (q (q (q (w 0x1cc431b81c68e73 0xa4406b829704ae 0x1ce438e829704ae 0x18de21181bb0e0e) (w 0x279a398c2570f19 0x18ee057863b00c2 0x9e431d811f0d75 0xc3c18982c7115a)) (q (w 0x6f4398871d084e 0x1c1c21186370382 0x1c720ddc22d0376 0xc4c1638639084e) (w 0x1d7a0e0c22d062a 0x1344260876b13da 0x175c36185930e3a 0x6ec3c1852b1272))) (q (q (w 0x6ec22d87828847 0xb241678624884f 0x3143f1829289a3 0x1dac116812d01c6) (w 0x109c514871d0536 0x6ec3c184230f0e 0x18de1168312884f 0x109c46a8a210e39)) (q (w 0x6ec3c184230f0e 0x108e1fb85688377 0xfdc213c5e30ad1 0x76c12385290a56) (w 0x1ff231dc1bb03be 0xd0a35dc17b11ea 0x14b4294838f09e6 0x14ac511876a8d87)))))) (q (q (q (q (q (w 0x77c0ed82470a52 0x1d7c36487318376 0x3e617380f88e73 0xa5414982570549) (w 0xbbc38e80dd0f1b 0x1ce4096831305ce 0x1cc431d81bb045a 0xb9c06282948c77)) (q (w 0xfdc2ec85688e63 0x18ec3c385290a56 0x77c0ed81bb048e 0x18ee307861e8377) (w 0x1daa31bc2ef0c6d 0x219239cc44f025a 0x5ec17786bb11e2 0x10c0dc819a8fc7))) (q (q (w 0x66402789968373 0x6cc27948658336 0x221e0dd852d0a52 0xdda432c44b10c9) (w 0x76c12383f70372 0x6ec0ef819b009e 0x3e418948d58116 0x11543b584c5025a)) (q (w 0xe540f085bb11aa 0x76c123822d0732 0x66c023804b0026 0x22c0ef81bb10ca) (w 0xc0c2ec85ce808f 0x11c3c3852b0a5e 0x77c04581bb0332 0x1c741248668808f)))) (q (q (q (w 0x285c383863904e2 0x1d7c0968315058e 0x6dc0ba822d0896 0x3e60dd80470366) (w 0x6e407c812f11b9 0x1a7c36b834503be 0x1dd40dd8175048a 0x11c045877d110e)) (q (w 0x1dac22a88c881f3 0x1dd436b834501f2 0x6e40ba8047110e 0x22c3be81df0376) (w 0x3e60d984f8808f 0x6cc07c833b0d85 0x146c28b86ef0eea 0x6ec045877d0a52))) (q (q (w 0x1ca443640f9808e 0x21443c54199845a 0xb9c17787070e3a 0x6dc11683130332) (w 0x6ec122869f0252 0x13841a183728333 0x6e41fc804f008e 0x340ed838f048e)) (q (w 0x6ec0ef81990336 0x1b0c27c41e18116 0x11c29481e10eea 0x22c0ef819b001a) (w 0x5d437781ab0282 0x3e40cc822d0376 0x1e1c2f089d481f3 0x13ca07cc76b01f2))))) (q (q (q (q (w 0x14a41fe86ef1012 0x6ec0ba822d0a5a 0x221c50e419989c2 0x221c37741998332) (w 0x22c3be81990a36 0x3e42b38a2a8333 0x283c0f0c32906e6 0x1b5c1a281df0372)) (q (w 0x5d4045877d0eea 0xc521c7c1990376 0x3e4116838f13ae 0x5d4116882d0dde) (w 0x6643ba85170376 0x3e21c7c08b0efa 0x6e40f04395825a 0x1dd436b834503be))) (q (q (w 0x5d4045877d0332 0x1ce40e041e18376 0x3040f0841b0ebe 0x11c3a881df0372) (w 0x6643ba86d7068a 0x9e40ba808b0efa 0x6dc0d9838f0e0e 0xe5418a40478376)) (q (w 0x11e1168047058e 0x1a042a785c30995 0xc4c10a82a90c4a 0x6ac0a2812d062a) (w 0x8b428f80470dde 0x145c36b88bf0786 0x1df40cc877501f2 0x11e0dd81750116)))) (q (q (q (w 0x6dc02385950f05 0x178c3c1408b8376 0x108a045c08b008e 0x77c12385290a56) (w 0x1e0c2f181db0116 0x5241324047808e 0x3060ba86d88117 0x171207cc25104f9)) (q (w 0x21f20ccc49d0a92 0x6ce206825f01a6 0x52e0a5832d09d1 0x6e60be83470dad) (w 0x14a429588490ad9 0x17943b5812d008e 0x11c294852b0ad6 0x6ee17581ee808f))) (q (q (w 0x17d20e0c1750519 0x17e20edc0e900b6 0x1fc20efc0c9019a 0x7860678037006a) (w 0xc421c7c61b0c21 0xe3c0c2439585ce 0xbc41758622871f 0xff60ba82828733)) (q (w 0x4f220dc5750a05 0x854281413d85ce 0x67c1324423841a 0xc3e125830f1042) (w 0xdc2262c25f10f5 0x4bc469437187b2 0x147e2f887aa89d3 0x2082024c0490221))))))) (q (q (q (q (q (q (w 0x392294c2e702ea 0x256a295c057019a 0x176c417452d896a 0x1d9c24386b88a5f) (w 0xf4403d835e8acf 0x4ea1e8c373012a 0x1e7439046698606 0xcc234fc7170d56)) (q (w 0x23dc0d743198632 0x13fc1414331835a 0xe7c26746c38f36 0x1c1e168826a8ddf) (w 0x53c135471d8292 0xc1443b4739859e 0xfcc1b7455f8abe 0x1d7e4b285148ea3))) (q (q (w 0x16023b5c1950a25 0x9aa3bac5270a4a 0x1423bec143059e 0x1544467478380f6) (w 0x1fc629c84f88f0f 0x1602404c5b709ed 0x1f5a13ec27d0566 0x7e4468880d056a)) (q (w 0x11c2d188b10fe2 0xb5413541f98bb2 0x137432742b38286 0x193e0bd850685ab) (w 0x1dba3ebc9130f09 0x1bfa417c5d90bca 0x1f5c38d48658bca 0x160c27847d7808e)))) (q (q (q (w 0x21ee2f2871490db 0x21f638589190de9 0x151c2be88050ba5 0x193e0bd864f0a0a) (w 0x1c0438187af1319 0x78e02381e28f5f 0x20a226dc04709b5 0x11c16e4805808e)) (q (w 0x20a6023885685bb 0xbea3f2c0470fc9 0x11c40942fb808e 0xc0602383009027) (w 0x42392c0470e49 0x11c00a4011808e 0x5e0238016802b 0xdf242bc0471225))) (q (q (w 0x11c4ac437d808e 0x23460238982910f 0x182a469c04712f9 0x11c2de460b808e) (w 0xfbe02383ee8b7b 0x9f2023c04710a9 0x44343427d84a2 0x235606c829290ab)) (q (w 0x19f246ec2ed0c45 0x1a0a33ec011002e 0x1a0e0088017002a 0x215600b801510a9) (w 0x199e00880170ccd 0x78a476c3051359 0xc0400448f1860a 0x23d648785a08603))))) (q (q (q (q (w 0x244e16482cf0c45 0x26ea345c1290d15 0x155c4acc48f08f6 0x1f4047495b8d6a) (w 0x8f412081e292cb 0x260e0b0863892fb 0x265e17f82f903c5 0x3a4266805306e1)) (q (w 0x26b62a387b286e3 0x16e42b9821f1025 0x275629f83eb13de 0x4400b80150031) (w 0x238c294813a93af 0x12ec26189ba8a53 0xb3c0a7826491c7 0x1544120856a829f))) (q (q (w 0x199e00a866684cb 0x280233ec0150cf9 0x50435249e784ae 0x23560c588d48d4b) (w 0x1a124fec5a703c5 0x265a500c0d301b2 0x18e6409863902b2 0x21364cb884d03c5)) (q (w 0x1f92436c53910d9 0x7b40aa4a0385f2 0x1dea505c26904ce 0x148c0ba818d0a06) (w 0x34c3a04a0f8a4a 0x5744314a1781b2 0x287609480e69433 0x1a4250fc5550a21)))) (q (q (q (w 0x47c35e4a21819e 0x289625986f89447 0x16dc11e855b0add 0x12ec37c4a279026) (w 0xc5c1b581889453 0x9640ac81e2862f 0x5a13cc27304f2 0x122242c475090a)) (q (w 0x177c2c94049809a 0x28ae1f28a268bbf 0x28b629d833509f1 0x25f2514c4c31451) (w 0x120c42a4a2f85fa 0xf1c1af4a3188e6 0x1452519c37506f2 0xcec27c4a358a8e))) (q (q (w 0x22841914a3782c6 0x138e271841e9143 0xdca51cc2ff0529 0x72251dc053068a) (w 0xd1451a436b86d6 0x28f61188312946b 0x78a46ec2e911b9 0xa542c5825d143e)) (q (w 0x6c1354a1f932e 0x12ec261867c947f 0x290e24386be9483 0x277a522c2ef1419) (w 0xb1c1354a478256 0xace15986e09493 0x13d2370c5530ae1 0x1d92525c33b02d2)))))) (q (q (q (q (q (w 0x1b6a526c6e70a3a 0x2812527c7010a3a 0x15041324a5187e6 0x1b861f086e084cb) (w 0x78a529c29f0b29 0x154c47f4a558aaa 0xbf40f14a578aa2 0x223611f888c94b3)) (q (w 0x24b24dac5531369 0x178c529492d8a32 0xb942ac85bc94a7 0x156c2b44a5b85ba) (w 0x28a6514891094bb 0x15ca52fc24f04d1 0x286c279836d03e2 0x47c35a4a6189e2))) (q (q (w 0x286c0f884f294c7 0x28d60ba8a349437 0x23c241bc5e3106d 0x265c08b48f185fa) (w 0x299e249891094cb 0x3a2534c99709b5 0x244a535c05d0252 0x238c4884a6d8bea)) (q (w 0x29be25d866691c7 0x17d2538c05701cd 0x229c5184a738192 0x29d61738a0c914f) (w 0xb14055846f0829 0x1da20ac25d1056 0x113c44a4077876e 0x80612b8200876f)))) (q (q (q (w 0xb5a237c29713cd 0x146441142d78bb6 0x20ae2f28a509047 0xdf218ec31d0ca1) (w 0x7ac1c0437d8982 0x194628d8a108703 0x296a44ac31b12ad 0x14b447149578bb2)) (q (w 0xc0614b830091c7 0x28aa462c17f1189 0x14dc41f49e78bca 0x284617187da907f) (w 0xc1417ec2fd110d 0x14e44e943058b46 0x28ae14e899293a7 0x2892528c0c5133d))) (q (q (w 0x28bc2e944a98952 0x91a512c5570d8a 0x1b842a1824787c6 0x22e44264a2f869e) (w 0xbf409d484d932e 0x157e2ec85a30abe 0xdca45cc3b50f99 0x49c2264a5b86ce)) (q (w 0x287602e8a1c889b 0x124410d84630ba5 0x1e7429c89d50ad6 0x168c45888130ab2) (w 0x61c0e4456b8bb2 0x2416d881312fa 0x9e640982788ba7 0x275629c84dd0831))))) (q (q (q (q (w 0x29de373851b0ecd 0x29e6379851b0efd 0xfcc40985590ad1 0x168c2ec856b1162) (w 0x162c147456b8a72 0x13742cd898a94f7 0x4ec13282fa8b37 0x145c3bf42658bb2)) (q (w 0x145c3814a7d8ef2 0x1f543b34a7f8e02 0x8b442485728fab 0x3643394a81862a) (w 0x5c00883269507 0x26143aa4a85802a 0xbda544c789150f 0x2a2e247847b091a))) (q (q (w 0x2a363b689850e91 0x2a22547c71d0eed 0x4b43d086691016 0x20dc23f87529523) (w 0x2a363d08a91151a 0x1ad2548c2c90701 0x294c38f4a93891a 0x250c41f4a53951a)) (q (w 0x324071483f8af2 0x9ac0a98138951b 0x14e453041538e72 0x298626e88810bc6) (w 0x2a5623b84890ccd 0x36454bc0630f05 0x15c254cc19506ae 0x19a43aa4a9b8aaa)))) (q (q (q (w 0x295c2a18a68953b 0xf6454e84770912 0x29a63d086c9099e 0x2a7e18a81a304d5) (w 0x29a607180c514d1 0x2a7c168848d0d55 0x1bd438880e91543 0x1bca534c7a114d2)) (q (w 0x1b7436484cb14ce 0x294c2c882a514d2 0x1b2454e4a67825a 0x175254ec7a114d3) (w 0x1afc24983030aba 0x15764eb86c90996 0x124c14787ad0225 0x175607184cb018a))) (q (q (w 0x4402389c702e1 0x214043807f0406 0x175453d8137101e 0x124c07180c5098e) (w 0x27e438540858996 0x136a043c2e70606 0x126c2ae8087010a 0x132c244848d08ee)) (q (w 0x16d42d785b1153a 0x164407180c5054a 0x21e16487e0810b 0x216529808514cd) (w 0xc4413382e7109d 0x1bd455086dc8407 0x21438880e909b7 0xd5c54b40858f42)))))))) (q (q (q (q (q (q (q (w 0x4b40424195832a 0x157611788ae810b 0x2a7c29689130eaa 0x1c8c3a787490bea) (w 0x175623f876e8b5f 0x123435a82d1153d 0x1e8402d85af08fe 0x16be07480cd0192)) (q (w 0x16bc371847f0dcd 0x17643b745af8f42 0x16be04285ae8f5b 0x1a3c09a8865114d) (w 0x1bfc22a80e900ba 0x1e842d786fb0db6 0x136c38845af810a 0x1e8407480e30b5e))) (q (q (w 0x16be24386b089b7 0x2a4a407c749023e 0x214407811f08fe 0x1bfa042c4db0f42) (w 0x24226dc6fb08fe 0x41e078810707de 0xfbe239848305ed 0x203e23b84890df1)) (q (w 0x2442427c21b03c5 0x4b4405875510e6 0x275a453c7a10e92 0x1234457c4770912) (w 0x1afa529c95f138f 0x299e24686b50d92 0x2a5e0c682d114a5 0x2a7637f86c90e15)))) (q (q (q (w 0x47c4cf87310621 0x99c1248a530e63 0x9940c68a9d152e 0x29a43a44265914e) (w 0xe0427348a78f42 0x229e53388a68703 0x1cc616888410e61 0x63439885d9114d)) (q (w 0x21413285d9153a 0x63452985ae84cb 0x229e23f85ae9083 0x63439887a11081) (w 0xc9c19187c69083 0x210423f86fa8f8f 0x99613280850f42 0x41e0378133020d))) (q (q (w 0x188a099c91302a5 0x2902420c2cb05a6 0x11fc3884a418912 0x8c43e84a538f42) (w 0x4cc1cc805f14d3 0x1ce42f685f50bfe 0x4cc41f886a8267 0x1c5a099c12d0e72)) (q (w 0x13ec24d813304aa 0x1e84388871b0142 0x38c06680c901d2 0x29044dc4133825a) (w 0x4cc39085a30bb2 0x1c440ce8a530e2a 0x21413286f50f42 0x151c50a8866810b))))) (q (q (q (q (w 0x33c1fe80cf0f36 0x38c18487928267 0x956067824b04fe 0x5b44cf88a70dfd) (w 0x95612a87a1019e 0x212099c2ef0265 0x1dd430d408584aa 0x61430b8611080a)) (q (w 0x6c0f081ed0552 0xa0446c8793041a 0x28412582130d8e 0x1b2a0f0c0cf04f6) (w 0x73642281cd146a 0xb3c13581e70629 0x126c06781cc84ab 0x5400b8320839b))) (q (q (w 0xc42132c341067a 0xaa6163827f825a 0xf0c07380571129 0x29c219ec43b0d96) (w 0x33c3104341819a 0xc4417587e087fb 0x1ed444045ff862a 0x130c49c46218b22)) (q (w 0x11dc24488548d8f 0x127c20184368d97 0xbd40bb88208807 0x1dd603d809082ef) (w 0x6823dac2d102a5 0x50427541a18c4a 0x20fe168808a89d7 0x14e419b89f51389)))) (q (q (q (w 0x225612589a2908b 0x166a46cc0cf134d 0x334159459b8a72 0x10b427b493981c6) (w 0x15040f9856e885b 0x155c36344f78792 0x1b1e2c188b08a83 0x238a4d1c55f0e31)) (q (w 0x13dc40648e38912 0x185227bc5570b7a 0x21dc40682e70926 0x26ec2ab85bd0e2a) (w 0x16f6244891d08ee 0x1a6230ac4c311d9 0x8b411b856f07d2 0x238c3cc871490ef))) (q (q (w 0x12244dd49f5823e 0x26a40f14a1588ee 0x160c2d38a1912fa 0x5ec42145a78a72) (w 0x16f62de86fe9087 0x26a64e5861514b1 0x1f042988a490f99 0x12ec3384a198292)) (q (w 0x123435c4a358986 0x1bae375808b05a2 0x12ec457883f0ccd 0x1bac4dc848d0986) (w 0x26e2375c4890b46 0x92c3758771146a 0x19c2375c4890b46 0x1c0418289cb08ee)))))) (q (q (q (q (q (w 0x20fe40b86f2860b 0x15fc0a7c14f136d 0x290611f8022946b 0x21044f84a4983ae) (w 0xbb4117831293e3 0x210418a49f193e2 0x272c16889be94a7 0x26fe2468a950d4e)) (q (w 0x26fa52cc2c70f25 0x29ba41fc83f102e 0x122418189111396 0x1aaa4dfc6f30dba) (w 0x1234537c6bf1222 0x130c5374a718926 0x29be24688af0d7e 0x26fc38e8a711071))) (q (q (w 0x185417e483f907e 0x153a17ec5a31396 0x185633d87d91262 0x19f2538c2fd115d) (w 0x124c48886f505fa 0x11dc53781270996 0x67c36c4a978912 0x1dfa54ec92d033f)) (q (w 0x1a8c1fb8a9d1536 0xc5411682371236 0x18c433d88410a9e 0x8143a187850c5e) (w 0x136445d877e840b 0xe7c1d084e509ae 0x126424a8205099e 0x816093851d10d2)))) (q (q (q (w 0x13a418a84231081 0x49c318862d046e 0xe7c1d084e48c5f 0x139628e84d90c5e) (w 0x13943bf8a57145d 0x124c24c849507b2 0x122426584cf11fe 0x1afc093820508ee)) (q (w 0x1e143a18721091a 0x20fc4f689bf152e 0x8bc49c42058d92 0x1cbc3b982d1062a) (w 0x81412982050dd2 0x8140968489060a 0x94c405877884a7 0x1c52102c205025a))) (q (q (w 0x16f450c86eb11c6 0x94e10287650dce 0x294a0edca8d03b5 0x33419e43058fc2) (w 0x76c00280010372 0x1cb2002c679060a 0xc4417585c3033e 0x1b820cfc4d9062a)) (q (w 0x1f8c1898767045a 0x10cc07141db85de 0x64c123433d8f66 0x1b844af834f0a86) (w 0x1cb2123c3e10aa6 0x170c07483130346 0x13640cf82cb067a 0x124c24f82470ece))))) (q (q (q (q (w 0x76c38a855d000a 0x123450a86b50772 0x293437387690e56 0x814129876f0eca) (w 0x142468a62800b 0x7f40114005840a 0x1b3c2b740238126 0x76e18a822d033f)) (q (w 0x1a9c09383951395 0x81624686f3152a 0x272a123c2c71501 0x22bc35c8a6f14ea) (w 0x91a129c48d0d7e 0x166c1028253024e 0x8161318539058e 0x1afc09382d11501))) (q (q (w 0x123429c82050f9a 0xb9c4f042058d92 0x155c18a8311045a 0xb1c29c870b10aa) (w 0xc4409e81da84a7 0x14e447f88130ab2 0x156c409413d858e 0x8b4424856e83b7)) (q (w 0x94c09e81db062a 0xb1c24484770a72 0x29c4354413d840a 0x76e24681270d7e) (w 0x156c26783d90ad1 0x1c2c216816703c6 0x1f342c1858711fe 0x76c09e88b112a6)))) (q (q (q (w 0x81424484770a72 0xfa411f8022827b 0x22bc30188130102 0x46c093812f0d52) (w 0x8e244848d1016 0x1fc0b38a4903c5 0x22bc301842d07d2 0x46c093812f0d52)) (q (w 0x254c2c185871016 0x81409e80231162 0x1429c848d0912 0x272c53a87668047) (w 0x1c5417e86ff0b36 0x14e43e68a1509ee 0x4f601186e7000a 0x24e20edc23f03c5))) (q (q (w 0xb1c3b4872b0aba 0x1b9c37f811f0d6a 0xf842b442058d6a 0x1a641f48a4884a7) (w 0x20418a811b0246 0x814409855b10ee 0x12342448a150d6a 0x1b9c0028539058e)) (q (w 0x816011813d0ede 0x8b443b83cb0ae5 0x154c12942fd862a 0x225c0f1425394ee) (w 0x1a641f4807f1492 0xb4417e811b0246 0xa5217ec6b50a72 0xb9c17787151402))))))) (q (q (q (q (q (q (w 0x1a641f48a40867b 0xcf4189811b0246 0x21dc0d581750102 0x5a40b381e30ab6) (w 0xbf437f842d0282 0x122450a86b504a6 0x254c2c18587091a 0x4f43b782051162)) (q (w 0x1429c80230dce 0x5c1938808800b 0x11dc00a801104ca 0x202c37940238912) (w 0x1bca09ec1270bb2 0x131c00285d90d92 0x94e0ef80e2840b 0xe1a17ec5370f09))) (q (q (w 0x1f4524439584a6 0x1c8406281948797 0x2ec46c899f0ce6 0x8fc1bd41958166) (w 0x65448a85b31026 0x1dfc35184ed0282 0xf641ed83a1073e 0x1c2c1ca84cf09ca)) (q (w 0x1d0c3c2892b0e3a 0x21a424d8499092a 0x131c00285910bb2 0x65609382050a3a) (w 0x1c2a1bdc92b0729 0xe560a08149113a 0x133c1d0839f09d9 0x1afc096837b072a)))) (q (q (q (w 0x126424a87430f0a 0x16442ec88390936 0x81428e84c7000a 0x8cc18a4195832a) (w 0x1b243bc420585a6 0x65426380050bb2 0x94e4958252832b 0x296a1bdc1790a9d)) (q (w 0x14121cac3450866 0x1a041ca850106f6 0x1dfc26783d904a6 0x1d0c27884d709ba) (w 0x126c2ec8539027a 0x1426583370932 0x1afa129c195098e 0x132c24d85d9091a))) (q (q (w 0x4b4263800504a6 0x1409e86a684a7 0x26ac35c413d898e 0xcdc27884dd14f2) (w 0x1764129813d0a36 0x65429c84c7000a 0x54192413d891a 0x1e1409d877a832b)) (q (w 0x176412388b084a7 0x19f2123c5390b46 0x12244888a2508ee 0xcdc1b9437b8bb2) (w 0x6560088194872b 0x77c00d869311e9 0x186407180e90866 0x27b41bd813c83bf))))) (q (q (q (q (w 0x18aa1bdc4cb0926 0x93c06680830036 0x3a412a82090562 0x9fc135826701c6) (w 0xe1a041c72905a2 0xcdc1e841df83be 0x91403581310ef2 0xe7c35f86a3126a)) (q (w 0xf6404183db0742 0x1e143a181df099e 0x4f40ce843106f6 0x126424d808513da) (w 0x27b443e84cb092a 0x20e265849b0926 0x20c38c89190efd 0x21426584930936))) (q (q (w 0x1f9c409408393da 0xa5c163827f05ce 0xac60698a8283bf 0x5641c8899711a9) (w 0x2442988ff0166 0xac40ef84770912 0xdec39082970402 0x27b409e84cb0936)) (q (w 0x1c5a004c12d0106 0x2428b82470f32 0x77e36487208107 0x20e04182b193da) (w 0x20c38c81e10e05 0x78609e819d010a 0x20321bdc3370fe1 0x8c51385570792)))) (q (q (q (w 0x17642d181611162 0x7843cc89a28047 0x4b43cc81df0106 0x102c00883248107) (w 0xa140db88db0d8a 0x12242d188790316 0x9ec53741e18bb2 0xa162ec85bb0106)) (q (w 0x38c0f080c50405 0x4f414282d10e62 0x29fc09684df0106 0x1b2453e41e18012) (w 0x78600481e10407 0x176446d84250601 0x137c0f0820304ae 0x260418009027a))) (q (q (w 0x13dc00b8015064d 0x17643e6848908ee 0x1c1c38541e18a72 0x299a101c1411356) (w 0x13c40f08203098e 0x20c19b8a370fe2 0x78609e80090a72 0x204c4be81870385)) (q (w 0xa5c0b0898305b6 0x20c09e800903c2 0x1f1a0f0c0850013 0x10ba101c46f01b2) (w 0x9e418b818906ca 0x80c20680b30ba6 0x240f08201052e 0x17ca004c13d0106)))))) (q (q (q (q (q (w 0x55430685e90e6e 0x824126824f019a 0x99c071825504d6 0x20e16883150622) (w 0x20c09eca3f01d1 0x46c074408385a2 0x62654685f482ab 0xc4418a82eb0fc2)) (q (w 0x5041bd41e1823e 0x240dc886f0eca 0x7840c488408373 0x47c495855d0407) (w 0x176441781b914ce 0x1d9c00286e714ee 0x11fc004872b0ed2 0xde4022836e8373))) (q (q (w 0x12344fa86b4850b 0xc06004882f0ede 0x33c17786c310cd 0xd1c2bc814e862f) (w 0xbac45f87b30b8a 0x1b7c51a414f85e2 0xd9627f843b086a 0x1ecc1a38739136d)) (q (w 0xbc417585c3117e 0x1f9c05982788743 0x80446a8a010d0a 0x1ed45334201852e) (w 0x53c1b28505068e 0xbc410086ff0742 0x1cac0ce82e705d6 0x1c542dd84d90ed2)))) (q (q (q (w 0x420a7c009062e 0x27e213cc3e107d6 0xbfc31c4347823e 0xd1c53342018402) (w 0x1c540a782010dfe 0x1d9418085bb062e 0x53e0dc847f0012 0x240a7847f0fa9)) (q (w 0xc0620288e8829f 0x2a4c041c11f0105 0xd1e00484e1033a 0x241a380230dfd) (w 0x80610087148047 0x1bfc011876f062e 0x10ea011c009068e 0x33c433888b0b86))) (q (q (w 0x53c23f8022862f 0x11fc3b340238372 0x120a7c0230012 0x23aa002c0090f5a) (w 0x14ac53941b985d6 0x24ac0dc8305133e 0x1da4395811f0aba 0x2a4c00480050dce)) (q (w 0x2140a740058012 0x144448200829f 0x24549814f0012 0x1224514400588fe) (w 0x8e42f986268013 0x1e141818252829f 0xa642cc41b98e36 0x94e06e88c08403))))) (q (q (q (q (w 0x1c6c129858d12d1 0x37438d4253889e 0x91a1a3c75d060b 0x1efa1b2c785025a) (w 0x1f040a486ed141e 0xe8628b871b0a42 0x1c1412b80c10521 0xd1c1b287730742)) (q (w 0x94c3b4871b0a46 0x3063ae87850372 0x1e043c284530b2d 0x1992060c75d0182) (w 0x94e00a8011002e 0xa921a3c4530f71 0xf7426684930fae 0x196c0c1819d148e))) (q (q (w 0xd2432586470c32 0xe0c2808503007a 0x1494291837f03a2 0x6e43ae8785068e) (w 0x91c3b940c18182 0xd1c3c080c10a2e 0x4b40dc875d0f0a 0x5400886648183)) (q (w 0x12b44ff89f30906 0x6e622787688307 0x12b444183cf0305 0x146c2804183916a) (w 0x1da40dc818283a3 0x1d7406083050e36 0x146c28140c18f0a 0x1e920c1c5250a46)))) (q (q (q (w 0x1c6c3ae81b981ba 0xd1e2a988ce860b 0x27fa1b2c3530ef5 0x120c129437f889e) (w 0x1992129c30508e6 0xa3a182c0d701be 0x149c2e382e701ba 0x182c22143a18a46)) (q (w 0x12242258477060a 0x111a182c4090e76 0x1dec1a989d507f6 0xa543a781750306) (w 0x1bb400580dd060a 0xbf414b82e70926 0x148c29383a10b8e 0xc1612b85bb0eba))) (q (q (w 0x1e02100c2010eb9 0x8063b48201060a 0x5d4223818306c9 0xb9c1d082930b1a) (w 0x124c29185270b8e 0xa942dd82fd01ba 0x27320c1c5910dda 0x14243b9834512c2)) (q (w 0x283c0da877b0a2e 0x14942918175031a 0x6c2008604860b 0xa5412482690b02) (w 0x38c0748033060a 0xb9c39b8525025a 0x1d3c29185270b8e 0xbf406e84931246)))))))))) (q (q (q (w 0x8040c187050b76 0x1d7406082530ed2 0xd1428443058e36 0x5d40c684470ef6) (w 0xc141d082930b1a 0x171c17385250306 0x37424985230a4e 0x3042dd820105fa)) (q (w 0x3063ae871b04a6 0x1e020c1c8030839 0x3063ae80c11362 0x140c0a084d709e5) (w 0x13c0cb42018356 0x1b02129c5110a1e 0x89c18342fd80ba 0x1bec3d086fc860b))) (q (q (w 0xd961a6843e860f 0xd921d0c41b0b8d 0x22aa1b2c4ab089e 0x182c3a843d1889e) (w 0x5400b80110642 0x14743ac43db889e 0xbda1eec6e50ec2 0x1e9217bc06d0f42)) (q (w 0x182a212c3d111ce 0x10b63fb892308c6 0x10ce06f80d70641 0x25a0a8c15109cd) (w 0x4bc3f70486 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14295179351),(3,14563614787),(4,9445881519998007435384),(5,1026920227353051177),(7,116560313417877),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(17,1035945020404588631),(20,118761216065669),(35,981897982156251301),(36,999908529421893767),(54,981902380337037398),(59,130302598054029),(65,450407795049955357),(66,15503622231),(67,14905446626656480796713),(69,454896551270432809),(75,779210706197250184),(80,1491011),(84,118760409931808),(96,7181353014),(97,1035953266741813289),(121,1031424932129874068),(124,34088820334630),(131,68007870329103000978653317),(153,127002116546615),(156,262463237818372264577114095620),(157,17114652862),(158,32988905865221),(159,1130525566690705558),(165,3837377684775725506565),(167,32038674262801896899411984),(168,3984965149814423920645),(169,32040260759361126771572742),(170,1318920),(171,10773348927599370608644),(178,828761848849604741),(182,794646),(187,571987392802971689),(192,17614360195764928077450771906454241284),(193,5704745013),(194,10847144907794660253702),(196,14942254549158349291524),(202,981900731069595794),(204,572024229798355023),(207,77380034168461628520775712),(208,33551602663459632861003820),(211,57727649128480),(216,468429889805295621),(217,117110270566547),(220,123709488226487),(221,8523726907),(224,855785096552529959),(230,1040401339421220919),(232,4464607518428148318249),(233,74961075454361527884324984),(234,38085074311363111413989420),(236,972894631594926228),(237,102266461061265),(239,1144014367420506166),(240,2576128489248662461534013315137540),(241,12483674284),(247,69826370846779),(251,1153022671824756909),(252,140203102290116),(256,584376913604624554478056841254),(257,21103644583925042368377804664550244356),(258,24741763350557),(263,30239925592079),(265,3691421732),(270,4564057206446336809721012212007047),(282,4026900497),(291,140203101265952),(297,8781690634856698331304),(298,3557138464),(306,1031444175731146949),(316,14631444613),(318,441397847418920998),(319,6510067772),(322,118761216049287),(325,136351858475049),(337,125908511531156),(340,12684369982),(341,33539064520742),(344,139650191335511),(345,262463237818372264576912957446),(347,2089135),(350,981889732597473426),(352,69823015346224),(353,124258908332187),(362,140203236565158),(363,17114603727),(366,12685000861),(379,981902380739707084),(381,140200551833772),(382,2751701009),(384,6308945939),(386,1144045709810942134),(387,117661972725812),(391,279256165937225769),(395,4685941425714160517175),(396,3689691126247949647876),(398,32039670540121858879045636),(400,108311694327940),(401,109411205955716),(402,116008275722372),(403,124804368744580),(407,1459212463857246212),(408,722988418703555085364703068164),(414,67706413686979588818468927),(416,47831507533831),(417,1026937276964839556),(419,127008962633926),(420,1468220762757849094),(421,1468229558850871302),(429,8191327264457945694343),(431,1035945575865442438),(434,123709488251087),(435,9194176534),(437,8006783245482674430118),(440,7969885260327395508256),(445,15369674916),(446,17114521781),(447,1013431976378949779),(448,257522057164208510473557360676),(450,140754200305877),(451,15053020595190753755202),(453,112709740839044),(455,262474118076930293647676858374),(456,113809252466820),(458,1031441426616467592),(459,120406322233476),(460,1819524075560099884),(461,224307217989731),(464,4685968447862754230310),(469,1116968032187777040),(471,1153061707843215536),(475,127008694296791),(477,3837386691975785865248),(479,7674638256168252850309),(482,6778691589),(485,7674764365205163180177),(486,140204444541154),(488,1153045214095073440),(493,1013429777355882700),(494,9150611998933997396054),(497,1071978770998018193),(503,123709286891604),(504,7563957791726800871560),(510,69825498636343),(513,69825095983126),(515,14351972260597132320786),(522,619038331847659695132846284983),(524,1062975421308117074),(525,554003234286264358),(529,468430992672546863),(530,140752589611215),(531,136905171501264),(534,534855084593320357272187199620),(537,968382234062151812),(550,572010483016982557),(555,887308094182588581),(559,549493036985049138),(560,74961370777932934717407352),(562,3837386693622704234528),(564,6936768500367971557521),(566,1153061707238989887),(578,123708883837075),(587,122408425186410819356295234),(593,932341890627543180),(596,1117016417612955768),(610,7748456756011550802067),(616,1842030525804879918),(618,1153045214564909216),(621,98962489638964),(623,15436906723),(625,454917993894920229),(628,53330475032593),(629,127008962682917),(645,16711852216),(646,140754199961781),(655,5704687645),(660,1148544911860490293),(662,17114603703),(663,140202833854654),(666,200118431940652),(672,17114800335),(678,1648378493358686254),(679,1648386740299874350),(686,69822142816288),(687,17114652853),(689,1144045712428351662),(691,126450683084828),(693,140203102208181),(716,16711868600),(720,727940178971584252433408524294),(723,1153059508685758633),(725,999887088206897294),(727,123709285892124),(735,423386197889835030),(740,572024229395554366),(746,139652271947872),(751,140204444491992),(756,1751936540138848260),(757,6509740040),(758,1769950938648330244),(759,1787965337157812228),(760,696371),(761,1751958533056086060),(762,1823994134176776196),(763,3318039),(764,1842008532686258180),(765,7748447747163028619411),(766,19948751844240868136501252),(767,14905541226988136898592),(768,3318025),(770,25994340335139282386731012),(771,262470492037476332793191841836),(773,981902929958592644),(775,3252517),(777,3252519),(778,118479379365666524575940649),(779,252559716987521837668862312452),(780,3350823),(781,1769972931565568044),(782,16711606441),(783,1783483730447679532),(784,136901277941812),(785,1819512527466643500),(786,1842030525603495980),(790,32039854998555396720312336),(793,140200484020256),(794,8412508017467434606692),(795,97315302334496),(797,1319612968828518444),(798,125909249466541),(799,127008023158934),(800,3318085),(801,1837514832556367876),(803,3252551),(804,3318087),(806,15052948535398095282194),(807,633902377325937933076073472041),(808,4464575966839121977352),(809,855787295844221085),(810,1736771),(811,468400752277372945),(812,17114579134),(814,3318097),(815,3318111),(816,1728597),(817,1071983720276615343),(818,80273342496875),(819,981897982156013608),(820,17114652855),(822,1026900988382969956),(823,954843394345042004),(824,1026940575633997924),(825,1143994578694602878),(827,963850593599782998),(828,8523595835),(833,1035947774888738918),(834,1008886589873487968),(835,810728206269186100),(836,657604719426961424),(837,85771570913308),(838,1013431976379072662),(840,572010484829167638),(847,6715430063638774726684),(850,1067443828376248418),(854,794704),(855,3837377668281373466665),(861,4685941425713019543593),(867,140752858144956),(868,8523620439),(869,117111814258740),(870,17114800341),(872,6510051376),(873,9445877009802451091630),(874,1013428127618597000),(875,544992186539229222),(876,544996034964398118),(879,544992186538844167),(887,53331481894944),(892,1117012568181407864),(899,3557064733),(902,125908511531215),(903,1031448024222597253),(914,9408668240540568223894),(916,29140279623709),(920,100616454447133),(922,63777626210742464689619076),(924,6778429485),(925,118211795656837),(926,4361173682034490242070852326752391),(928,1116972980930379896),(930,69825297080375),(936,123709555261636),(943,8523287566048020906046),(949,1040455772025577607),(954,7674566190327542120583),(958,3557138473),(961,7305658333200229924999),(963,140203236565190),(965,855785096552554646),(966,9150440845105727586454),(967,69825297276990),(968,140754603065559),(969,4026982453),(970,1148536666665402575),(971,846777897163571333),(972,5838921760),(973,572017629976780822),(974,140203101954205),(975,34088551882774),(976,712789),(977,6936791011218812985484),(978,123709488226454),(979,972894631594459269),(980,972894631594729605),(981,3557179421),(983,882804489857040436),(984,130306355789908),(985,495453140528439366),(987,12950091770787864870978),(988,17114800344),(989,1008925072243490912),(990,7932847631706153353351),(992,544994935452770340),(993,15369781444),(994,15369781461),(996,1040450275608510614),(997,4161085457),(998,140754603049148),(999,122060287959175),(1000,6510067760),(1001,69827176415287),(1002,8486529217774857560160),(1004,495452590638030889),(1005,846777897163399315),(1006,959370087072440467),(1007,118210855846020),(1008,1819512527466668073),(1010,105015844151461),(1012,140754199945385),(1013,69825498669118),(1014,140753462141136),(1015,743151119899574340),(1016,15369535652),(1017,5704810547),(1018,1144045712428294318),(1020,55529364168745),(1021,129757741613093),(1022,69822679760934),(1023,125909249728676),(1024,1017933926738911410),(1026,828762948898046100),(1027,274854729019115366590001463342),(1029,69825498636320),(1030,140754603065566),(1031,136353737719928),(1032,46733808074805),(1033,12685058222),(1034,32989040255012),(1035,55529028624425),(1036,483381),(1037,6510215185),(1038,69822679744544),(1039,4058752127206357917734),(1040,34088551882790),(1041,463926291520200745),(1042,76774980719648480066453646),(1043,468429892288651341),(1044,103915996954781),(1045,15369773232),(1046,3837377660034230853670),(1047,17248010336),(1048,69822679785510),(1049,6644473924),(1050,124259512500402),(1051,2040033),(1053,17181909205),(1054,972895731307806868),(1056,1819512527667970077),(1057,463918595073040425),(1058,125908578640020),(1059,11878760480),(1060,14026547232),(1061,55531041890345),(1062,67102135271650004267352209),(1063,105015844151468),(1064,1237024),(1065,846777897297813668),(1066,981897982156111924),(1067,140202632208565),(1068,7674624745369370738828),(1069,828761849185280148),(1070,1121499673590669476),(1071,9224227824150620029085),(1072,1121500773102297238),(1073,125909249400996),(1074,141299324551220),(1075,47833453936695),(1076,6510329885),(1077,55528894382085),(1078,16846201028),(1079,468430988847120391),(1080,140203706245310),(1081,14966071328),(1082,30239321489415),(1085,141299458768950),(1087,136905171271856),(1088,2040024),(1090,32988100558865),(1091,1153058956044050606),(1094,936844940499099784),(1095,16711950520),(1096,127008962560166),(1097,8302007728900404797638),(1098,463901001746030614),(1100,972895730301067411),(1101,9150553435095270719608),(1103,1787965339640979460),(1104,7342632904285098229892),(1105,314470321470415540720478142508),(1106,5839044627),(1107,15100182556),(1108,9445746394417134698656),(1110,846777897163235461),(1112,140754267447484),(1113,1153061708313157822),(1115,6789226075723526119559),(1116,140754602795196),(1118,828762948898250902),(1119,495453140528439334),(1121,468430992873930790),(1122,468430989786751023),(1123,468430992873914404),(1124,123709555261576),(1125,6494006103054195196039),(1126,15369781453),(1128,7859141737249454276765),(1129,1153061708313002129),(1131,64079746868077093224218708),(1132,53332152868893),(1134,1819512527802261548),(1135,118209647976595),(1136,3691249683),(1138,4161200147),(1142,140754602934447),(1143,696387),(1144,17114325164),(1145,32038784983802034472189980),(1147,10773348927599706152964),(1148,1117015317564457080),(1149,1117010919383556216),(1150,69822679752751),(1151,1144034165945630846),(1152,7674638256169058181253),(1153,14315123789751604518916),(1154,972895731106373767),(1155,441397847553171511),(1156,614085362838499057492575682680),(1157,1117010915222388856),(1158,69827176046639),(1159,468430992672219143),(1160,140754602934455),(1161,1819512527668027438),(1163,968378385771675814),(1164,17114579127),(1166,17114243245),(1167,51682885427238),(1168,127008492937429),(1169,122060220833942),(1170,84023517546414327094984713),(1171,17114710238),(1172,468430992873758767),(1173,2751725573),(1174,486445391383175204),(1175,3911164653923268083716),(1176,463926292258414633),(1177,1153061707843240112),(1178,486445941273698372),(1179,130857722839185),(1181,130857387704535),(1182,468430992873545735),(1183,76774722528260949912895504),(1184,17114521790),(1185,572024229395554336),(1186,999917878961578119),(1187,2751725575),(1188,5704441875),(1189,972895730300346391),(1190,136353267556472),(1191,1040450275608494216),(1192,136354073288824),(1193,140752857825467),(1194,6510207008),(1195,140200417616029),(1196,123159128023136),(1197,1148549311652167708),(1198,1148554809681100897),(1199,15503843494),(1201,1004420928631717972),(1202,6494042131851214160008),(1203,69827176546359),(1205,17114800353),(1206,53331481591825),(1207,8523395679381877997718),(1208,262463237744553761983627837444),(1209,118761685926095),(1210,1468220762757849127),(1211,1613909),(1212,8412688191693260423366),(1213,7969952822025031950483),(1214,12483698857),(1215,936844940499099788),(1216,999917878962176135),(1217,1031427681043259561),(1218,2040021),(1219,56628540227631),(1220,1067410293204492356),(1221,129757876101284),(1222,129757876101316),(1223,6457112614906776092808),(1224,972895731307823254),(1225,2039992),(1226,1121527164602982497),(1227,12819292332),(1228,1153045214564901024),(1229,8412679160296561352741),(1230,118761685901447),(1231,237590),(1232,130855843766437),(1234,6509797384),(1235,6509797398),(1236,140754602811564),(1238,1076417492459233350),(1239,14966071325),(1240,2040023),(1241,53330475188253),(1242,15503999183),(1243,262460819745340580137078677510),(1244,1153061709118496990),(1245,1008926177124515936),(1246,16711950551),(1248,1153061707440578750),(1249,3691421725),(1250,1031443076219551892),(1251,14295875612),(1252,1153061708313141438),(1253,140754602811582),(1254,15369781412),(1255,69822679760918),(1256,69822679785494),(1257,9445858991555382550709),(1259,981897982155915292),(1260,1153052360450580625),(1261,69826371108919),(1262,15101255815),(1263,2751725585),(1265,9445804952206936891567),(1266,127008962543780),(1267,1013423728296894633),(1268,130857387614374),(1269,69824827285557),(1270,6510272567),(1271,17181819085),(1272,14905446623357140467741),(1273,999919528296767638),(1275,8449559153044570308740),(1277,4058752127205888016406),(1278,16845750444),(1279,999917878961954963),(1280,1008906931979452512),(1281,105015642824869),(1282,140752857989296),(1283,55528894382121),(1284,1648378493358686257),(1285,10773348928149529100292),(1286,463904850171043881),(1288,101167217746067),(1289,4685972946511357853718),(1290,123159598186592),(1291,1116993323036344440),(1293,8707894651362471190696),(1294,2751643665),(1295,1040432130780610710),(1296,572010484829167671),(1297,136349911810081),(1301,16711590057),(1302,15369609380),(1304,123708884025396),(1305,8486475169086804394118),(1307,129757741392005),(1308,824256600089084054),(1309,114362363207689),(1310,34088014839825),(1313,139653077254172),(1314,572013781216305193),(1317,125909249466501),(1319,8412526037911579992116),(1320,1237021),(1322,131407143190700),(1324,12684025909),(1326,1153051260939264175),(1327,3557064723),(1328,1121523316177666216),(1329,123155772080161),(1330,8191178622027588354190),(1332,53330475081745),(1333,335889),(1334,262463237855265752722788368388),(1341,1022421581367271574),(1342,9371981942711529709673),(1343,8486529193585601749044),(1346,124809201172684),(1347,139654687866964),(1348,139646433427540),(1349,13825712212),(1350,5838733331),(1351,9150611947249232846877),(1352,4021732515179024228398),(1353,123159597285404),(1354,117111814160424),(1356,127005875118215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751182,get4 s2751182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37414a81b7051d 0x12b429741b7932e 0x3a4019892e886b 0xb5221dc3c501c6) (w 0xd1a027c787009e 0x7418e4347869e 0x3a4210841d0066 0xdc282443f81c6)) (q (w 0x11be36f80e7006a 0x125638987a10e21 0x1d2224cc1291109 0x1b9224fc7a1000a) (w 0x139637e84cd8016 0x13b625e84b710a9 0x13de37e8005060d 0xc74322827d0c35))) (q (q (w 0x7ac0d5427d8692 0x186a284c145125a 0x243c33d828104a2 0x9f63d0827d0a9e) (w 0x1282140c5391315 0xbbc3cd45258f6e 0x168c2ec88b08a57 0x1006200841c8a5f)) (q (w 0x1402179c2f303dd 0x39229bc50312ea 0x3744264543806a 0x165e1e083488b0f) (w 0x11921f6c3ed06e5 0x1b4a211c4d90846 0x7c60eb81f103f6 0xde20fdc5e70709)))) (q (q (q (w 0x36c339427984f2 0x23fc3d2846581aa 0x38a2cdc47d08e2 0xdc609083711296) (w 0x19cc04f84890859 0x10241098721120a 0xd541b8442d8896 0x2e405986bf0ce6)) (q (w 0x166c3b7842d0e16 0xac19b844b0282 0x42151c7550546 0x224a1b8c48b08f2) (w 0xac217442d86b2 0x1124232802f0b37 0x269c35f45b38812 0x16cc3b780c5091a))) (q (q (w 0x10c400581708b67 0x20f22dec2a30de6 0x16f4225802b005e 0x10242cd45bd8eaa) (w 0x12ac1ad459b8892 0x11c405988ff0ce6 0x5c4217835b88fa 0x12ae22484090b36)) (q (w 0xbc0b8844906b5 0x16cc2de876f0956 0x11a0b8c7550546 0x5c40ec84710f4a) (w 0x16f43b784490956 0xa8c3aa84090b66 0x1dfc53e88c6808f 0x1de420481410f92))))) (q (q (q (q (w 0x112c01784650652 0xbe54487550546 0x1dbc0b8c12b01d1 0x26820ecc36f07e6) (w 0x5ca0ebc1d70fea 0xd4c1b481d712f6 0x194351867303b2 0x1024029802700d6)) (q (w 0xfac23b88fe82e7 0x5cc1ba8379069a 0x1d541518047005e 0x412017c7550896) (w 0x25ea023c09f014a 0x143b140a5881a 0xbe5448755005e 0x1d420b9c4a513e5))) (q (q (w 0xe9c18c41d786a6 0x3fc210894900ae 0x3fe071892b01d2 0x7660f481e704d5) (w 0x1bf2151c5e11265 0x4218cc353010a 0x21521adc60b069a 0xe9e23183c9075a)) (q (w 0xc1a232c47110a9 0x110a183c4171362 0x122449184b906b6 0x129606e84090887) (w 0x2f2183c3070c41 0x3bc08240bd801a 0xedc19988548957 0x10b6204842d03ae)))) (q (q (q (w 0x29fc386847d08c9 0x163a216c449085a 0x14ec4c6444988d6 0xd4c1d3836e88cb) (w 0x49426743a79242 0x1a3c42a84790d52 0x1c341ec83f707d6 0x1ac0b8868e88d7)) (q (w 0xcdc235837900a6 0xe9c381851b0db6 0x4ac0734171866e 0x253c029806b0d1e) (w 0xe9e20487c9018a 0xfac1e484b910a9 0x29fc5278921074e 0x1bfa0b8c44b02e2))) (q (q (w 0x1a1a0b8c171085a 0x8b42b643a781aa 0x11ae06e8446885b 0xf641fb881b0d1d) (w 0x16ce1f9859b8dfe 0xe7c19584c909b5 0x1c1408f843e8993 0xfcc36a44db8d52)) (q (w 0x3a421080530652 0x47c183870909ee 0xd3451845bd8d52 0x13dc1f9844f06de) (w 0x26e22e9c3070e12 0x25dc3d744ed89da 0x5c437d84fb09c2 0x179e183870909ee)))))) (q (q (q (q (q (w 0x180e265849d0875 0x17642a889ef09d9 0xc1c38484f70b46 0x4b4382860289db) (w 0x13dc0b886fb0e02 0x1c2453f84ed0e16 0xec44bc44ed860e 0xfcc22785d30c07)) (q (w 0xd4c0b884ed0dfe 0xc1c38484f714fe 0x14e42d9857289db 0x20ac2cd45d389da) (w 0x3d43ef459b89da 0x12e406e811908d6 0x15dc4b340f5881e 0x28dc07a86f5083a))) (q (q (w 0x146c11482270db6 0xe4c2f387030ac6 0x176438581710df6 0x166c2b685470ba6) (w 0x1c2427b84ed0a72 0x3ec24840f5860e 0xc4447e81e911e6 0x4b417782f30fa2)) (q (w 0x6d40df87bc8453 0x104439a89cd0d0e 0x28dc06e846b0b12 0xc1c38484f70a72) (w 0x1c1411441bf89da 0x166c2b680f50a8e 0x176438586f50a72 0x20ac37f81710ba6)))) (q (q (q (w 0xc1c38484ed09ee 0x1c0c28d86db037e 0x21541e9834707aa 0x166c2b680f506b6) (w 0x1c2427b84ed0a72 0xa841b540f5860e 0x172c2498441088e 0x1bd429582ef018a)) (q (w 0x89411386db122e 0x13743d785630a36 0x233419a858b0b12 0x15b42a380f50712) (w 0x174c2ec870b0b36 0x13dc276853909c2 0x1eba07ac3070e12 0x28dc19d86db0a36))) (q (q (w 0x1c24276853909c2 0x13743814171860e 0x6fe36d8a1b0a36 0x1bfa114c12f0625) (w 0x91c385436b88e6 0x4bc37a822905de 0x1e944a283a6825f 0xd6c42a837707a6)) (q (w 0x15a4241844f07e6 0x21941b583f30453 0x13b429c81710dfe 0x5c6183870909ee) (w 0x4be097825d036d 0x9144be868f02e2 0x3d411681bf0482 0x1c2427b84ed0a72))))) (q (q (q (q (w 0x1c3436540f5860e 0x5c6183870909ee 0xbbc10081c10de9 0x132c173870b0b86) (w 0x14e409687d1048e 0x1bfc1b28a30836f 0x1b6c11684f7036e 0x1c0c2c4858b054a)) (q (w 0x3d429c8a1b09ba 0x13da0dbc3070e12 0x8b41838709025e 0x914347897d0482) (w 0x21941b58228825f 0x1c242d984f70dfe 0x6dc51b812f060e 0x4b437f412f8a72))) (q (q (w 0x21520dbc12f1056 0x132a0dfc48f08f6 0x4bc41586ff036e 0x259c23586f48383) (w 0x151c20e857707f6 0x133c24983d90ada 0x806183870909ee 0x14042bd84d70831)) (q (w 0x133c1ec856d0a8e 0x8041a283190e06 0x6dc123870b0382 0x20ac37f853901ea) (w 0x4be0b886fb025e 0x13dc23d848f06b5 0x125a0b8c3070e12 0x48c38286f712da)))) (q (q (q (w 0x70651886fe836f 0x1c1418881b71081 0x170c1a681c1024a 0x13dc1a987030a96) (w 0x6de35483070e12 0x151c0db89270e15 0x1c0407a87b30926 0xd4c3818345025e)) (q (w 0x6de183870909ee 0xd340e081250995 0x6dc183870909ee 0x49634781710d52) (w 0x78c17c825d122d 0x15c40b8c23f0486 0x14140ba812507ee 0x1c043d9854709b2))) (q (q (w 0x1c0c07a8345025e 0xc1c38484f706a6 0x7061fb89d8836f 0x1b6c0db86bb0de9) (w 0x249c38581250382 0x4bc38087b30a8e 0xd4c38180f5068a 0x16c4183870909ee)) (q (w 0x1aec37a81710ada 0x5d409283f70db6 0x249c38584d90a0a 0x4bc38087b30a8e) (w 0xd4c38180f5068a 0x6de183870909ee 0x1ac2b686a50389 0x151c0ba81b7048a))))))) (q (q (q (q (q (q (w 0xd1407a87b30a0a 0x13dc1a9870309b2 0x4bc38083070e12 0x7120dbc12507ee) (w 0x70603582450fde 0x13640e081751185 0x3d403583790652 0x1c0c1a2812f0e02)) (q (w 0x10f409283f706a6 0xc1c38484f7036e 0x5ec0b886f48383 0x3d411f819b0a0a) (w 0x1c0c26c8355068a 0xc1c38484f706a6 0x1b6c092812f0e02 0x26b42b841718382))) (q (q (w 0xd14097870101ea 0x1c2427b83530e06 0x5c409283f7060e 0x132422e88a28403) (w 0x1f0449a835b028a 0x151c2b685310a7e 0x176438581d10cf2 0x3d437b81710402)) (q (w 0xd4c38184d9068a 0x1c04183870909ee 0x124c09283f7025e 0x4960e086db036e) (w 0x11fc37d84870b79 0xf418e41458dfe 0xf141dd87b30db2 0x1bec2678827083a)))) (q (q (q (w 0x51407a87050d96 0xc1c38489270a8e 0x168c4dc870309b2 0x49c09787010bb2) (w 0x1c2c0a281bf0d52 0x1c2427b870b0982 0x8b43e84171860e 0x12740df84da836f)) (q (w 0x51424486fb073a 0x123c35441bf82e2 0x6fe0a281bf10d2 0x706434849d09b5) (w 0x124c22287cf074d 0x1c0441386ac8403 0x70409780f5028a 0x1b2c23d86fb0d52))) (q (q (w 0x6fc42a814502e2 0x5c6014820081eb 0x1bec21d812d0289 0x13dc38281710896) (w 0xf841dc81250e02 0xc1c384812f01ea 0x5c62ab8926825f 0xf8c347812b0995)) (q (w 0x5160a280f5024a 0x1c2c0a2854713b5 0x11ac37a80f502e2 0x494183870909ee) (w 0x1c2427b84bf025e 0x1bea07ac0f5060e 0x1c2427b84090cc2 0x249a07ac0f5060e))))) (q (q (q (q (w 0x161a092c557097a 0x35c148412f8262 0xd441ca414584be 0x4c05e417180ca) (w 0x6fe177827e817b 0xc4a0e0c0710945 0xbbc274420183d2 0xce4219863e8453)) (q (w 0x24a423789708633 0x7cc427431d89b2 0x6c109434d856a 0x74197436b81d2) (w 0x17cc33a8534865f 0xe5611b81ae8713 0x1daa1cec0050e45 0x137431e435786ae))) (q (q (w 0x9cc14485fa874f 0x89c14a43c584ae 0x5a113c1930cc6 0x144c1eac3cf119a) (w 0x9ca20cc41309ba 0xa1e12b82b5050e 0x13cc1d989b5002d 0x1e2c13682b589ea)) (q (w 0x10342c284dd082a 0x29e20980a70822 0x29c14384190a21 0x1442051c4dd0146) (w 0x163c2d6851307aa 0x29e26e82570146 0x27c3c5826f0569 0x16b415f80a7078a)))) (q (q (q (w 0x28c2c782c30572 0x78a051c25709ba 0x28c26e81930c7a 0x78c1378862814f) (w 0x95c04f82270522 0x27e26e80a70146 0x59c27981ff04ed 0x78c0698226814f)) (q (w 0x1374051809f014e 0x13741ab409f84ae 0x19bc3d086768147 0x292c04f80a303ff) (w 0xd5c19040a389ba 0x59c05384f5005a 0x29e04f825709ba 0x28e26e87c50145))) (q (q (w 0x1daa113c0dd0c7d 0x154c008428786ba 0x20043e18321067e 0x143c0c980a703c6) (w 0xa1c04f82570a26 0x28c1a984dd0146 0x28e2078834813f 0x1d82053c26509e1)) (q (w 0x1ff20c9c7530f42 0x3bc08a42658af2 0xa1e23f83ee81df 0x8a15ac47f1429) (w 0x113c0eb402389f6 0xae6290838883af 0x21320d0c5230341 0x146428442bf8262)))))) (q (q (q (q (q (w 0xcfe28b846e8587 0xa8a18ec5170639 0xcd423242a387e6 0x144410c825286af) (w 0x12d44dc42538ada 0xedc19a83da8713 0x1d2a0ebc1d7068e 0xf163ac83b38f42)) (q (w 0x94a1eac1e709cd 0x1374287816106c2 0x1d32129c98d1316 0x4521b0c7a1000a) (w 0x16ac0768105069a 0x8e01186b087df 0xdba207c0050dc5 0x1c404b44118c06))) (q (q (w 0xfb619a83ec812f 0x1742183c50d060d 0xa4220ac5a90976 0x23842fa441984ae) (w 0x10f608f892b13e2 0x117607480590471 0x21042f985f50c4e 0x32c063881d11fa)) (q (w 0x6fc0b682cb05a6 0xdac5364465825a 0x1192237c27b0142 0x2840b680cb087a) (w 0x1a04504443d84f6 0x17240c2c1850c32 0x23cc15782ab0376 0x5b4065846f03d2)))) (q (q (q (w 0xbbc472881d11fa 0x6fe21e812d037e 0x7020edc24303b5 0x9c3ff41c18486) (w 0x2162232c58913ee 0xbb42f9446f80e2 0x12d629d856c892f 0x12f60678a13123d)) (q (w 0x13263ab88690d65 0x1d6a26dc5e50fd9 0xf0428044e78276 0x168c26989b889db) (w 0x11cc241806c89a7 0x5ec13285c689eb 0x31c0c0426585de 0x142600283b289ef))) (q (q (w 0x143e25f84b90ce1 0x872044c08907ad 0x2341eb421d87ce 0x2363bc85610456) (w 0x1d62022c0450111 0x8ae28780898f42 0x143e246874b00e6 0x16b4130810310bd)) (q (w 0x1ec33881e30cda 0x1cc038807f00fa 0x1a44046426180de 0x12c3ac821d0eca) (w 0x19b406d8041009a 0x3b40f180c50ce2 0x454077811701e2 0x1cc038813104c2))))) (q (q (q (q (w 0x143c246874b00de 0x36c51087588097 0xf1c1f380510eca 0x88410d8045012a) (w 0x265c38b81e3060a 0x222022c8f10ef2 0x1140ee882501b6 0xeca022c8f1132e)) (q (w 0x44406d8759091a 0x4c4022867101e2 0x143c246874b00e6 0x222022c0710096) (w 0x19b4076811101aa 0x12343a58131008a 0x2b2022c50f00de 0x19b420982bb0202))) (q (q (w 0x1ec084867103c6 0x114085807f00fa 0x1c4039806f0096 0x1fc23d8670808b) (w 0xf24338404b891e 0xd342318093075a 0x8ac088404d820a 0x2c4247874b0262)) (q (w 0x4c40258111009a 0x1212025c0ed008a 0x17ac3b2404d87ce 0x23c0498053009a) (w 0x314085810d07de 0x12e02281310096 0x121403f84b30229 0x1c5c3ac89ed0eca)))) (q (q (q (w 0x3b409880d301aa 0x1f416e404d8096 0x3b4098804d021e 0x123c338404d8096) (w 0x44c087846300fe 0x3b4025804d008e 0x1cfa022c0450262 0xc641ba4007800e)) (q (w 0x12e3248348808f 0x85a026c0b70f4d 0x83c2a5817f118a 0xdac44f405185ea) (w 0x2361a8836e8113 0x10ea047c3bd099d 0x112c25240ad92aa 0x3be25f846a81db))) (q (q (w 0x3c637289df0d2d 0x4063b187a10ea9 0x1ac2084c3290ff5 0xa4a085c6b30f42) (w 0x1d32086c0430082 0x3d2087c75b0f42 0xd843ad4113910e 0x5fe24f8756822b)) (q (w 0xcba0eec5090eb1 0x83e3e088c7074a 0x220422c84530929 0x157448985fe842f) (w 0x27c30e8a608437 0x116c3ab421d842e 0x986131829e8457 0x1eea005c00b01e9)))))))) (q (q (q (q (q (q (q (w 0x1d2214fc59108a6 0x26c43ab82bb8f42 0x15444594305930a 0x20dc182432f879a) (w 0x2b609680ac860b 0x21406087590e8e 0xc1410e883b08a6 0x85e10b85930a1a)) (q (w 0x8762a983590a29 0xd3635880b511ad 0x1d8a10bc5e3042d 0x9da1a8c9b10f42) (w 0x19ca12dc25b0166 0x2a1a1acc06700c6 0x5d43fe435186a2 0x3140ba896e86c3))) (q (q (w 0x22421d9c9d11062 0x8a434a43c786c6 0xf2624686b28453 0x25404881f500f1) (w 0xbbc197835080f3 0x3d2048c21705ce 0x6dc43f41f59456 0xd420dbc3050aa2)) (q (w 0x1a541fb81b7039a 0x33c2f18091143a 0x85c37184530e8e 0x116444081f5060a) (w 0x114c26640919102 0x6de182888101ea 0xe9c4e9855513f9 0xa740db84dd132a)))) (q (q (q (w 0x3d43d089930bc6 0x5b2048c091060a 0x114c3a341b7818e 0x150417b41cd88b2) (w 0x257422989ef08c6 0xd442eb84590aa2 0x98c042822a83eb 0x114414f422b8122)) (q (w 0xf1a0fac1f50456 0x14e4140898d036a 0x244131899314c2 0x185c103881c853f) (w 0x27443fe88e50196 0x281c435812d05de 0x92c13d80a109f6 0x98c0428759042e))) (q (q (w 0x114c115829f0122 0x26ea048c88103ea 0xa7407a41f58972 0x8ae08f868a842f) (w 0x3d214ec2e9092d 0x1241af429f86fa 0xc163cb80f48093 0x1bb421086ef087d)) (q (w 0x35606a8444865f 0x15f42bd84e304d1 0x2e605c80f486a3 0xdf62ac89e30b9d) (w 0x10521e3c86101e9 0x143a743cd8606 0x14ac27f84bc87cf 0x1e843a680cf062e))))) (q (q (q (q (w 0x15a42a3852a862f 0xff40bf85e507e6 0x145c3d880cf0862 0x4cc3d0874d062e) (w 0xfbe08f8254862f 0x3d216fc2df01e9 0x9c407a415982b2 0x9d613a80f484e3)) (q (w 0x3d20b2c16501e9 0x9cc07a44138f16 0xa6614c80f484e7 0x3d213bc27701e9) (w 0x2d407a44518f46 0x2be05780f4816b 0x3d2059c0b301e9 0x9bc07a40bb8176))) (q (q (w 0x57e0af80f484df 0x3d214bc29701e9 0x96407a425784ae 0xb6616c80f484b3) (w 0x3d216dc2db01e9 0x59c07a416182c2 0x5a60b480f482cf 0xa82152c2630549)) (q (w 0x98c0b542a184c6 0x9b613680f482d7 0x3d2171c2e301e9 0x1fa407a42e185c2) (w 0x121642980f488d7 0x3d224bc85d01e9 0x20a407a44a5900a 0x138e45680f4899b)))) (q (q (q (w 0x3d20fbc1f701e9 0x204c07a450990b6 0x143e45e80f48a1b 0x3d2288c8df01e9) (w 0x247407a451590ae 0x14c63d480f48a43 0x3d229ac8d101e9 0x98c4fb453b8f3a)) (q (w 0x155639d80f48aa7 0x115a079c0f301e9 0x98c007445784c6 0x155e34f80f4801f) (w 0x3d22b0c7db01e9 0x279c07a45719306 0x15ee50880f48aef 0x3d22afc55f01e9))) (q (q (w 0x98c04245879496 0x15ae2b580f4810b 0x3d2052c0a501e9 0x98c05e458f8fba) (w 0x27e04f80f4817b 0x3d2129c25301e9 0x98c23244198832 0x96e12d80f484c7)) (q (w 0x3d21a6c34d01e9 0x15fc13440f5874e 0x7400d83a7883e 0x1d4c048874c803b) (w 0x1a5c08e80f088cb 0x3640698676823b 0x16ae43688b08b37 0x16b623287a10eb5)))))) (q (q (q (q (q (w 0x9da2d8c44f129d 0x26622d9c25905b2 0x112c3ca44ad895a 0x5cc00845bd8812) (w 0x113c3878027145a 0x11cc241835a8b87 0x5ec25e89fa8b93 0x7ae0f583d4897b)) (q (w 0xf562d484b70b99 0x13e21e4c2d10791 0x121c35945a982c2 0x85441045cd85a2) (w 0x14e405342158422 0x173e23b80a7950a 0xcdc1b783ad07c2 0x175e38689c68ba7))) (q (q (w 0x179e38684890b9d 0x175c2f5c1210151 0x17ac35945d7866e 0x175e19b80050bae) (w 0x175c2f5c47f02fd 0x9413189c48baf 0x5aa012c33700d2 0x179c2eb416b837a)) (q (w 0x26840b5856c837b 0x254401583cf1466 0x211429c880f010a 0x1d842e9833708ee) (w 0xcdc3f885e7037a 0xf3c29c84268057 0x244519835f06d2 0xcdc2e985e70056)))) (q (q (q (w 0xac05e88448057 0xc941f081708057 0xcdc20681950aa6 0x541f0808c817b) (w 0x1a2409580a8811b 0xc8c342836f07ee 0x120405e89c50162 0xac2458479011a)) (q (w 0x9413c40a9866e 0xcdc01584790152 0x2342c38390804b 0x271423c8589032a) (w 0x9405280b90916 0xe44053402b866e 0xcdc01280a50716 0x2341f58284814f))) (q (q (w 0x161c2c48530811b 0xcdc04680a68153 0x122046c0250152 0x11c41c9802b026e) (w 0x137414283f708ce 0x29405483971302 0x102c19b802508c6 0xbf43734049811a)) (q (w 0x442053c6b50d32 0x10401f80e90236 0x118c024837500a6 0x2a4046839708ce) (w 0xfe19b8025014a 0x1ffc0b086ad014d 0xa141ec83f7007e 0x2a40468471072e))))) (q (q (q (q (w 0xcdc01280a50056 0x140958696804b 0x9422583f71092 0x9422a844b02fe) (w 0xfe225817e8057 0x10629e816709f1 0xfe0128455007d 0x13e40a082130b51)) (q (w 0x1412024c3370a72 0x146c0bd81ad1476 0x12f2046c6e50eb6 0x232053c0cf0a36) (w 0x135c0a0804907fa 0x14e4278898d09f2 0xac012844b066e 0x27b401f4049807e))) (q (q (w 0x15a41e985ce811b 0x14e424481f90bb2 0x1d8c01580a9866e 0x234012844b0092) (w 0x123438386b28093 0x504012844b000a 0x77c389408d86f6 0x94024803f0896)) (q (w 0x6ac2a3842c8093 0x265c3c681750a06 0x1b9426b851b0b36 0x454278814102d2) (w 0x3cc29c87f1000a 0x11642258049013e 0x104012842b0056 0xac0548337011a)))) (q (q (q (w 0x16d452e850c8057 0x48440587888083 0x12341f086bd0152 0x1d8422a876d101e) (w 0x9422584590056 0xae04083d6804b 0x2702024c7a1081d 0x10f436e40818bc2)) (q (w 0x11fc37386ed01da 0x16f4379848d0d4e 0x12602486e5152a 0x12602489850de1) (w 0x2052046c03d136d 0x5041d340a983ce 0x2c627884f30652 0x14da05ec2010621))) (q (q (w 0x171c30d85750c8a 0x81c20d40f383de 0x23c197412b921a 0x1e7a047c0490dc6) (w 0x132a01cc8210072 0x10fa047c12d011e 0x12740b5c421073e 0x1b8a0b8c4cf0996)) (q (w 0x1e92024c0490f42 0x11cc353866714a2 0x12437284870906 0x6562a785368093) (w 0x126024808f0dcd 0x11cc1e8848311fd 0x6b601c838e811f 0x86a0dec5f90c85))))))) (q (q (q (q (q (q (w 0x28e20efc92b0bea 0x1220c8c0df0322 0xfdc4d041e78ae2 0x31c06585e883df) (w 0x1a543d0869683f3 0xf7404885ac8403 0xf140ce85190a3a 0x98e17782a8840f)) (q (w 0xdb4249855b0055 0x164c26582f706c6 0x16ac2d281e3066a 0x59c2f188b112a6) (w 0x160c2dc402b825a 0x9e629c85e309e6 0x10ea142c4e504c6 0x1d7423d806d0772))) (q (q (w 0x178c2c981cd091e 0x1d5c09682d10d66 0x7c422b42a9906e 0x24429782790b56) (w 0xaa43ac41f18bc6 0x7c60ce82c703e2 0x21bc0ef427984d6 0x10a40c1874685fb)) (q (w 0x5044cd853909f2 0x178c2c981f104f2 0x15ac3b141f1833a 0x13e42c98429050a) (w 0x20dc3ab800b0a72 0x7c41838713033a 0x98c01542798bc6 0x2c012856b0ec6)))) (q (q (q (w 0xc1c38988370eae 0xae13c85e303e2 0x1242f182a908d5 0x233403641f18056) (w 0x22c42c185a50b4e 0x178c16381f10eb2 0x11aa0f8c02b0092 0x187438985e30f26)) (q (w 0xae0f8802b0092 0x17e068800300bd 0x15bc28f855b0a19 0x1acc1f28315045a) (w 0x179429c848709ea 0x131c01f8747058e 0x143201fc02b0ec2 0x48c34b83cb0306))) (q (q (w 0x120c27a86b307ca 0xfc23f8747090e 0x60c2bb403f858e 0x46c163813501e2) (w 0xfc23f874709ea 0x3c608e86b2807f 0x254c07881db1055 0x22c427a85a7090e)) (q (w 0x12201fc03f0bca 0x58402440f18396 0x48e0e38048823b 0xd6a0b0c4bf03e9) (w 0x18920e3c48908ee 0xc4418a82eb0466 0x4e20e5c55d09a2 0xcc18883ef0412))))) (q (q (q (q (w 0xb4407480e3062a 0x118c1da806c8273 0x7c60968a6280db 0x19bc06c88b70ee9) (w 0x59416f807108a2 0x41c08241f584ae 0x1332082c06f09c6 0x1bc083c10512fe)) (q (w 0x364069834d0cde 0x3ec0fa89970826 0x265c083841281f7 0x41e05a816500de) (w 0x158433b80430ee9 0x143c4cb84cd00e2 0x41c2cd84130522 0xfd412b80fb0f42))) (q (q (w 0x1204094811b0402 0x594450868c8087 0x12bc2888413132e 0x10e12b804301ba) (w 0x1cf207dc12d0d31 0x1c409686850486 0x1444209899702ca 0x3ec08d825701ba)) (q (w 0x5fa083c0430252 0x10e0218107025a 0x1a1424b87e51195 0x2d405784cd00e2) (w 0xa44287899705f2 0x95c3b683c7094a 0x3ec021811b025a 0x263c14640718252)))) (q (q (q (w 0x1bc4cb84cd004e 0x2d4284827304ea 0x3ec038812d1402 0x9e08d82570252) (w 0x1c603e83f5077d 0x864038888f142d 0x1c612b82ff051a 0x13340ff80b50209)) (q (w 0x36406e82570a6a 0x10c08d807101a6 0x223c3504071804e 0x10c03880af8252) (w 0x10c0574071804e 0x223c01340af804e 0x12a40398774820b 0x11bc4cb82bf021a))) (q (q (w 0x1d02039c3f900f6 0x265c26681650ac2 0x414039841305fe 0x10c0138071015e) (w 0x1f9424240278236 0x12cc4eb80750126 0x36400982bd0222 0x4e03d82f9132e)) (q (w 0x4c1c688b700f1 0x1ec06c800d04ae 0x7cc0fe8092801b 0x8ac03d83f5001a) (w 0x265c0f8811b023e 0x3606c8413004e 0x4e35980050215 0x9c00980dd0825)))))) (q (q (q (q (q (w 0xdfc00c4043823e 0x12bc12b850d060a 0x47c021801305fe 0x36006802703e2) (w 0x7c400688371445 0x1e944eb400d804e 0x4c06e848308e6 0xa6451181f1023e)) (q (w 0x662438013801a 0x5844dd81c1025d 0x1e843ab847b091e 0x4a407d80130236) (w 0x5fa009c12d0032 0x1db4009874901da 0x4b400c800d0532 0x1f344e5806c801b))) (q (q (w 0x148417d85d90a2a 0x661f984da8027 0x9e38980050929 0x1be2021c8170015) (w 0xe5c1c58005130a 0x21cc222406d8722 0x4b4191816d018a 0x1b433b847f0d0a)) (q (w 0x1b603686770896 0x1f0c33686650159 0x1b433783270642 0x1b417b83db0d0a) (w 0x1b61c8838b072e 0xf9a038c7a10739 0x3742cd40738f42 0x1e6257816080eb)))) (q (q (q (w 0x8a049c12901f5 0x34c26240238f42 0x34e012856a815f 0x18d206cc2e508d1) (w 0x148c4034045808a 0x4162ed84d281f7 0x102083c20b0255 0x136419f40418b6e)) (q (w 0x44612b8724821b 0x122095c2410091 0x564024412f82b6 0x56e14d804882b3) (w 0x1220b0c2450091 0x8ec02441c1847a 0x1ae035804883e7 0x122030c0610091))) (q (q (w 0x57c024406580ca 0x7d614b804882bf 0x1220c3c1870091 0x634024418f831e) (w 0x5760ae8048831b 0x1220b1c1630091 0x6d4024406980d2 0x62e0c58048836b)) (q (w 0x1220fec2170091 0x72402441c38386 0x1260e280488393 0x66a0cbc19d032d) (w 0x6740b7419b833a 0x7160ce82a482df 0x144a0cec19d04c1 0x8840cb41ff831a))))) (q (q (q (q (w 0x82e1a081de8413 0x9a20a7c90d029d 0x12210bc0e50036 0x10042f4422b831a) (w 0x17c4505823b8c1a 0x3a4071801d0066 0x9061f985b0847b 0x4e2121c6df0a85)) (q (w 0x47c09cc2d1027a 0x91620085f4827b 0x98622383630881 0x242c27c833511f2) (w 0x78a131c4f90676 0x3820e0c12b0382 0x12bc3a34273921e 0x1ee03d819a84f3))) (q (q (w 0x10c40428005021d 0x14740d881bc850b 0xdc01d80e48363 0x15540528684806f) (w 0x97c224835a8077 0x984342899109be 0xce419984330632 0x11a052c409120a)) (q (w 0x29401d404786a6 0xee2048905004a 0x51414782210335 0x3c2052c25f01ae) (w 0x6340e440d78256 0x6f628e882c828b 0x10da110c0210425 0x3e212fc4390782)))) (q (q (q (w 0x3e611987e111ba 0x1f5214bc18d1121 0xeb41be429b804a 0x168c29f88b90a1a) (w 0xaa614f817e854b 0x256c28f84770e91 0x1d2215ec17f07aa 0xaf44dd84890a3e)) (q (w 0x1ad215fc17f024a 0xaf44dd82bf091e 0xaa60bf81250552 0xaf609289590d69) (w 0x49415a42bf82fe 0x1d2428f82be856b 0x12215ac17f056a 0x5ec40f412f825e))) (q (q (w 0x120c23983da857f 0xb9636389cc85bf 0x1b217bc11d09f1 0x460088017002a) (w 0x135200ac07d00f5 0x129c008401788aa 0x5e23e80170962 0x1ee2a2815d09e5)) (q (w 0x106203ec1590909 0x37e0fa818b01be 0x1f60fa82e100f9 0xb7a17cc25509ed) (w 0x105400842d785ae 0xc6603f801085ff 0xc8623d848f0021 0x24643554323824a))))))))) (q (q (q (q (q (q (q (q (w 0xc9628f84c10646 0xe0c29185370ef5 0x192c1a8831311ba 0x17e42fa8a0b045a) (w 0xcc063860d01e2 0x9540fc814100a6 0xdac10980e901c6 0x2841258431025a)) (q (w 0xc9e2c8827b0542 0x145c189877b11b9 0x17d40788a0b045a 0x32c06380530c1a) (w 0x95407481f90282 0x4b41b5821301c6 0xa84050824b064e 0x38a0fcc59104f6))) (q (q (w 0x22613d80a10112 0xc940fc89c30579 0xc8c35841f985ae 0x1c8c3a7812d0272) (w 0x7e616b81f90e92 0x134432486810329 0x136421183bb1226 0x6542118152832b)) (q (w 0x3a401982470eb2 0x1d6c3ae812d01c6 0x23bc2dd87a10eae 0x1c4c4ab852e857b) (w 0x1d62193c7590d66 0xcbe16387a10a5e 0x147c3d08793064d 0xaf40878517065e)))) (q (q (q (w 0x14b424a42bd83f2 0x12542e68792864f 0x7e415e87a10a5a 0x123c4e582fe857b) (w 0x1ac438883030bb2 0x1d3c391812d0272 0x1d2409687470f32 0x229a09cc1f9057a)) (q (w 0xaf429687111386 0x26bc35841398272 0x7e62ec89571222 0x12444d982e70829) (w 0x28b415b82dd0d62 0x7e438888150282 0x1d242ec852f058e 0x4341a485a083f3))) (q (q (w 0x4e414f410d89b2 0x4440ac80d6856f 0x3a40718053018a 0x16444f40d783ea) (w 0x189c07480e30472 0x1d62088c61f0be6 0x1e843ae8247015a 0x1e8415b8757025a)) (q (w 0x91e4bb84f882b3 0x178429089a909e9 0x4e43d08159056e 0x8b402980f082b3) (w 0x1ac2078c31501d2 0x27b43a48487133e 0xaf63a38711019e 0xadc15e800d01ad))))) (q (q (q (q (w 0x4206bc13902b2 0x22430f4139896e 0x15442ec87908113 0x12ec008415981ae) (w 0x1c4c294834f056f 0x176440689ef0cd2 0x56406b85510f42 0xa941ea8010857b)) (q (w 0x9c217fc1250bb2 0xaf42af427184b2 0x36c3c142bd81ae 0x1861ae818f00c2) (w 0x5643a3808501ad 0x35e06b855f057a 0x21e18980870621 0x3141a2813f0ba1))) (q (q (w 0x283444a864f05ce 0x9a4084842081b7 0x4fe1e081d08213 0xcba0acc2591001) (w 0x75410681bd1282 0x206409686d104aa 0x30417385bb056a 0x14ba0c7c0d70f42)) (q (w 0x1e8400586d1058e 0xa7c3ab41bd81ae 0x63e3d0818f037a 0x4e20dec2e71281) (w 0x176432c8125054a 0x74614e89028273 0x1b5c161814b04f9 0x5ec3ec893109b2)))) (q (q (q (w 0x22540a184f6841b 0xba413d80a10496 0x5ec0d5801b05da 0x7420a1c6510a36) (w 0xbb4174861b0c2a 0x49c29d86b283a3 0x7b416183150eb2 0x6ac00d814303a2)) (q (w 0x1d7428d865102f6 0xb9c2dd87a109ce 0x6e0de818f01ae 0x1e843ab82b50271) (w 0x10d200dc2e70036 0x1c4a0a1c01b05ce 0x6c3d081430a5a 0x1f6401f87588287))) (q (q (w 0x27242a38551021e 0x35c2f082e7086a 0x6e00d87a10286 0x13c10441438fa2) (w 0x1764154418f85aa 0x12b20a1c143037b 0x6c2f083130236 0x121c08541d18286)) (q (w 0x744189811f0413 0x75200dc01b0286 0x8bc06085bb1032 0x249407441438466) (w 0x21c2fb840101c6 0x3040de8143025a 0x21e06b801b0f42 0xb1c4d941398272)))))) (q (q (q (q (q (w 0x13842dd852f0aae 0x6f409c82e70606 0xcac1c04087810e 0x22c357857d049a) (w 0xc94005408b8292 0x21c3d080d7037a 0x21a42498514810f 0xc340ca41398a3e)) (q (w 0xf14009822f0116 0x4e435989570a5e 0x35c3d0801b0b76 0x21c24a875b0eae) (w 0x2812009c7a10182 0x8dc34e83f70bb2 0x35c009851b0186 0x18ca009c01b045a))) (q (q (w 0x6c50682e70616 0xc8c35c408781ae 0x1432043c9c3010e 0x22e29782ff0ab2) (w 0x9ec05081b70be9 0x21e043808a8287 0x1dc206dc4c101b5 0x176406b80db102e)) (q (w 0x1e8406b80870016 0x26cc249846c810f 0x14ec28686b30992 0x1e8429782c714b2) (w 0x10c3ac40db8bb2 0x4c0de808701b6 0x2052021c7a101ae 0x1d6c297808b058e)))) (q (q (q (w 0x146c0d280c30f42 0x6c06b80130086 0xf541d780108027 0x6c11685d9024a) (w 0x362021c0130aa2 0xbec09c810b03de 0x10c24a84e70d2e 0x6c11680d7046e)) (q (w 0x1e84009855109f6 0xc340cf4043837a 0x124c008830f0a7e 0xbfc49383d505ce) (w 0x8b42ec81250276 0x10c009801b0aa2 0x205c2af408781ae 0x21c273818f078a))) (q (q (w 0x9ec3d0801309f6 0x4e0de80d70086 0x4a021c6690e25 0x4c193808785ae) (w 0x15cc19589888187 0xfe4151810f041a 0x80401f8207078a 0x8dc11780870eba)) (q (w 0x1e8400d822d0b76 0x30c06b80130bc2 0x4c48c87108027 0x4c2dd89630037) (w 0x151c17382be810f 0x258c06b89270cb2 0x1d3404380130b76 0x123c15b40878026))))) (q (q (q (q (w 0x272c26581270d62 0xc0c00985d90926 0x4c3a487110036 0x205c0fc874a8037) (w 0x42061c01301ae 0x96416288b901ee 0x44c28688f11352 0x176447680c30a42)) (q (w 0x247a061c01b0b46 0x6c0bd80c30926 0x35c3a680870e8e 0x1c44334801b8026) (w 0x123c35840878026 0x130c187801105a2 0x4ec40682e70976 0x6c00985510bb2))) (q (q (w 0x6c2af80d7010e 0x4c388852d0037 0xb9c0408286810f 0x20600980d7141a) (w 0x20429089a9050d 0x1d32040c0130bc2 0x4c2d180810712 0x6e043801b0bc2)) (q (w 0x6c28d86690e99 0x12d2040c01301ae 0x864438801107d6 0x1544040818f032e) (w 0x1e1c1a7804f05aa 0x146c3a6851d0e96 0x4e00980d70036 0x92c4c382f902d9)))) (q (q (q (w 0x11dc008401b825a 0x2062448125009f 0xdac3c982c90035 0x204009401b825a) (w 0xd4c1d6836e8103 0x252043c3330896 0x25609883f10632 0x259c06040c382c2)) (q (w 0x4206bc5270a46 0x5841f8809507d2 0xbd410a85ca81b3 0x11bc25f8a6481b7) (w 0x4c406e83e900fe 0x296052867281ef 0xbbc187803914d9 0x243c068410f82ee))) (q (q (w 0x36609880d88227 0x8c41d580950d41 0x4963e88951045a 0x1a82093c54713d1) (w 0x30e4a883ab0186 0x265c0f1825d051d 0x5b625c80108273 0x2c626e85390161)) (q (w 0x5de1ab847b0021 0x164a0c7c7f3140d 0x61c09c419588a6 0x1ee53d829300f6) (w 0x11820cbc1f312c9 0x11dc0e389510052 0x1a409740298912 0x270c47d871e825f))))))) (q (q (q (q (q (q (w 0x67c0c18752833f 0x112c014419f85a2 0x227c092861e8053 0x11ec06180e900b2) (w 0x1e4c0718819059e 0x4b439f878105de 0x6964a48604824b 0x38c074805500b2)) (q (w 0x1cfc218847b0186 0xc8c3c48125025a 0x67c35e80290ea6 0xdc403640c38eda) (w 0x10240d9890512e6 0x50413141258896 0x10742bf83fb04d2 0x1d4c42587770a72))) (q (q (w 0x42014c0c30052 0x30e22787a502e6 0xde427c83f500ed 0x1a419d81630062) (w 0x23342c489088063 0x113c44d80c3095e 0x3c22780310052 0x1c7a007c02908fe)) (q (w 0x3e35e800f1386 0xfcc00785c90821 0x3e014844f08fe 0x3e00784870051) (w 0x270c2b181b90e3d 0x20ac0eb84db043e 0xa416b83f30d7a 0x121c35e800f151e)))) (q (q (q (w 0x12ac0f1400f8052 0x1ea014c19705ba 0x602018c0dd132e 0x1de12588e51032) (w 0x45a007c9b1001d 0x2200ac289002a 0x64a004c7890bb2 0x63450f407b88fe)) (q (w 0xc4417881528187 0x943bb800905a2 0x288c3c0873f0326 0x269c46c871f019a) (w 0x2600787610d7a 0x243b6800f00f5 0x33602c85f48013 0x17d430f83991479))) (q (q (w 0x64a0a9c0590bde 0x26004800f091a 0x1b202ac05502a5 0x1d52032c06900ca) (w 0x1d62034c45b0bbe 0x3c0154153804a 0x20ec004400f8012 0x5ce4f6800e82c7)) (q (w 0x1d220c0c5411515 0x1c420b9c16302e6 0x220b1c17302c6 0x27ac3aa4173870a) (w 0x240b9845b0f72 0x1c420cbc00f02c6 0x58e0b1819702e6 0x240b1815b0b29))))) (q (q (q (q (w 0x58e3d0800e82b7 0x178c00787a102b5 0x297c17e415b8012 0x240ce899282e7) (w 0x2614004419782b6 0x940fd8764833b 0x1c8c3a781de833f 0x6743d08341151a)) (q (w 0x56e007815b025a 0x1d220dbc4750021 0x56c0ce8009106e 0x2a1c007c00f0f42) (w 0x24366815b8012 0xb444238572833b 0x4435883eb0a7e 0x65c1e681810a82))) (q (q (w 0x6740ad85dd025a 0x25ac3a4415b8012 0x240ad819d0eaa 0x1822004c163001e) (w 0x14359400f913e 0x2744063810e82b7 0x14040468502818f 0x1dfc040875a811b)) (q (w 0x1c4c0408720821f 0x8ac09580c282c7 0x181452f81818282 0x2043b74197818a) (w 0xbc43e8419d8eae 0x261c27b4107820e 0xad43b741bd8496 0x2043c241c78012)))) (q (q (q (w 0x2043a141d18eba 0x142d741d58e4e 0xb3c05482c083af 0x13e244804e8153) (w 0x7be12682cd04cd 0x7ce071803301d1 0x17e07180e900be 0x7e617781ad1061)) (q (w 0x2220fdc5af0e91 0x6b441040899032 0x20643c980890612 0x1de404087588113) (w 0x36603580d8835b 0x1e6490848900f1 0x38c0f9801d0349 0x4943a6820781d2))) (q (q (w 0x4f408a87190d72 0x83600481bf025a 0x2a2a10ac8510c7d 0x1c44358818d043a) (w 0x8c610a82070457 0x7cc029801d032d 0x12343a380e901c6 0x83411886b30e26)) (q (w 0x65e09e812d037e 0x1a5c34c85e51331 0x84c0a081c302c2 0x124c189811b0252) (w 0xb240fc80db11fa 0x20c4150826702ea 0x164413d824b05de 0x60438a40db8012)))))) (q (q (q (q (q (w 0x74302824114be 0x3a40f980c500a6 0x12bc4cc401d81c6 0x172a0c0c71510f6) (w 0x151c24984af067a 0x25bc2c5812b025e 0x7fc06e80c313d2 0x7408d8181031a)) (q (w 0x4f403c822b06a6 0x257c24181b6803b 0x1acc3898757031a 0x65c2b380db003a) (w 0x29a42fe401d827a 0x2240f988e105da 0x1e6096836b01d2 0x1cc410e83210d7d))) (q (q (w 0x20403c8163031a 0x9fa03cc009021e 0x4c09d82e70792 0x2408780790ec6) (w 0x23c029815480f3 0x20bc0e380810482 0x41400b40898012 0x20bc04487630026)) (q (w 0x740878079038e 0x259c0e840178012 0x5c29385230182 0x11c39140178012) (w 0xd4c44c88ef00ca 0x28439980070e4e 0x5c003c0090b22 0x7614b8710802f)))) (q (q (q (w 0x12fc25c80870021 0x743a540479242 0x1e60968206803b 0xecc0ba84930ebd) (w 0x42043c2ef1062 0x1c5c1db81b90906 0x11ec06c40898eca 0x5a047c6b50126)) (q (w 0x1e4a00bc009050a 0x159a06cc21303da 0x76416783ef0da2 0x36606c801681b7) (w 0x72082c997122d 0xb3c06d87390306 0x5c06d8353008e 0x2dc014401d81b2))) (q (q (w 0x4c40d9806d00de 0x1d640a089e48053 0x204439c826b0652 0x1ac54c80290e8e) (w 0x4f411a86b30d2e 0x1c4c16781cf03ca 0x21400380d9010a 0x2400e8115002e)) (q (w 0x84c0a380c6800f 0x24218877b021e 0x21a00bc27b0142 0x76003801706a6) (w 0x205c0a082810359 0x1c00b801d0426 0x91200bc0090862 0x38c074874d0066))))) (q (q (q (q (w 0x4b4076821b1256 0x1ccc38c813d0ace 0x10c400b80c1000e 0xa60968214803b) (w 0xa4395813d1525 0xa621880c108fe 0x1f442c085c10995 0x27450381a30736)) (q (w 0xcc0ef824f14be 0x4b40e580e301d2 0x1ae1a38176808f 0x195421880c1008d) (w 0x5c00e80070052 0x2c4425808880df 0x10c4060813d03f6 0x7403780290caa))) (q (q (w 0x6b200ec017000e 0x24fc194806b031e 0x3a4029813d0d7e 0x29ac0ea80c1025a) (w 0x43c0b182270eaa 0xa600484310102 0x113c44c83591191 0x29ac35180290ede)) (q (w 0x74087816306a6 0x10c40048081000e 0x13ac3ac4017802e 0x11a00ec8170426) (w 0x1d5a014c7270eba 0x4f43598029090e 0x2143ae8727000e 0xa60048017022a)))) (q (q (q (w 0x2143b1801d0025 0x2143b180430012 0x5c08a80070052 0xc0410540078012) (w 0x1aaa00bc49b025a 0x314221401d81da 0xa62258409134e 0x302021c47b0129)) (q (w 0xb240de404780e6 0xbbc4e880a90622 0x1ae13d80a101ae 0x28403581d10035) (w 0x10c4096827b06d6 0xeec086401b8012 0x1641278a0b09b2 0x183c309805f01a2))) (q (q (w 0x187c30085f70c92 0x38c07481f30c46 0x4b4004881904aa 0x17e2188059820e) (w 0xa400ec48d0039 0x1be003801b0053 0x2400d804700bd 0xd6c077405f800e)) (q (w 0x273451685890022 0x98425f8010810b 0x162c2c684f1119a 0x57401881b5020a) (w 0x1ac406e847b010a 0x1e43a587b10e22 0x195409e805f0a2e 0x6c023843100de)))))))) (q (q (q (q (q (q (q (w 0x1d52018c009000e 0x4f435f8125040e 0x11c01881d502c6 0x1c21880810036) (w 0x1aa018c12d0012 0x17e09683fd06d6 0x166004800500b2 0x1402c851702a5)) (q (w 0x1e43a340598012 0x4b402c880b0caa 0x11c018800700be 0x166003800900be) (w 0x56a02fc0730eb9 0x17c035c13d091a 0x4c080406f8012 0x14393806e80f3))) (q (q (w 0x24018805900f2 0x2428d81728063 0x14e42f8810880b3 0x21e388871700df) (w 0x1be358806f0d6d 0x273434d81db0089 0xb9c1478a7b04ba 0x3a406281a30626)) (q (w 0x5040968a6b01c6 0x74043806f0292 0x71409e80590292 0x2914023812d0b22) (w 0x760048031000e 0x291400e80290ca9 0x42200ec031000e 0x14e43a383290fe6)))) (q (q (q (w 0x5240ee80250fe2 0x4b400b80590282 0x5e0048a45008e 0x7400b80710e4d) (w 0x5e01880070012 0x112c02689050149 0x7cc0d2401d8812 0x743aa802981c6)) (q (w 0x7440b1813d0d7e 0x13ec21880810036 0x6e004812d1256 0x6c02f806b00f1) (w 0x1c40ea401b8012 0xc40e280170036 0x5e00380090b22 0x2401b82430dad))) (q (q (w 0x5e417883a08037 0x38200ec51b0a96 0x53c2fb80550226 0x15e42be824f0732) (w 0x1eac0f787290622 0xb4408f89c307de 0x117c3e9403181ae 0xf7c1d483870b3a)) (q (w 0x20c4125854909fa 0x172c2ba84ec808b 0xbbc06b896701e6 0x114094836a809b) (w 0x21ac00f804d0572 0x13442fa865d0442 0x239401c88191226 0x2a4109879300a2))))) (q (q (q (q (w 0x10c406b824b05de 0x16842a48348803f 0x85c2be8039811a 0x17dc001800101a2) (w 0x186c30886230c92 0x1412000c0d71032 0xe01b890f0a86 0x282c2be824f0bea)) (q (w 0x188c2f9860d0002 0x392000c81901ae 0x53400186050bfa 0x99c135857d049e) (w 0x412a82cf0252 0x188c32480388003 0x2001c61b0c22 0x1b5a01cc431003e))) (q (q (w 0x24f401b80e5006a 0x35c40c87390006 0xe426c80090862 0x7e0038017003e) (w 0x14dc25086470cd5 0x15d42ce85010782 0x152c17885c70b96 0xffc250878e806b)) (q (w 0x842a4865f083e 0x84c03b804d0c46 0xd406b82ef0152 0x1ce400140219032) (w 0x10c401a801e806f 0x1d1a00fc007002e 0x206401b403988fe 0xc4453403789b2)))) (q (q (q (w 0x332018c00902fe 0x38c07481f30192 0x1409e85ae808b 0x240bf805f0062) (w 0x400d80368063 0xc43d08021006a 0x5c004801f00be 0x11c09e4001800e)) (q (w 0x7e00482d10f26 0x229a010c29b0e91 0x5c27d8021003e 0x7e00380090002) (w 0x113c2f283f31151 0x4f411e811b011e 0x5c218801f01ae 0x1c00480010a2e))) (q (q (w 0x140418208803f 0x7c0bf81dd007e 0x5c00480010a2e 0x11fc3914001800e) (w 0x9ca00fc8ef0e56 0x1eac159857d00ae 0x2428d82d1023e 0x123c07b80108043)) (q (w 0x1c5435a869908f6 0x179421282de8063 0x845358031006b 0x291400f801d008e) (w 0x297c2fa40318012 0x52426c814b0036 0x5fc0eb803e8037 0x74023802103ba)))))) (q (q (q (q (q (w 0x245228031003e 0x1fe454881b08043 0x21bc52f892d074a 0x7c01081491046) (w 0x86004851b003a 0x6c0bf803f03b9 0x1e8440c877d0c46 0x7402380310042)) (q (w 0x7c000851b148a 0x60048007002e 0x2043b7847f0ea9 0x1c2f58078800f) (w 0x290c3b740078012 0x1e840e8813d0026 0x7c0008007082e 0x1b2000c009002e))) (q (q (w 0x11431140079202 0x5e25f816c8013 0x6e35f80810d65 0x1b200ec0130ea9) (w 0xd6c25f899d01aa 0x10bc23b804f0672 0x7e24484090896 0xa4c0918a030391)) (q (w 0xc611487108043 0x254a01bc00102b1 0xea023c00105b6 0xee000844b08fe) (w 0x982028c539048d 0x132c24980e3018a 0x1ec44e682f70b12 0x4b401284e10e8e)))) (q (q (q (w 0x14202ac001023a 0x15602a8001023a 0x1c4438d817102c5 0x17e00982b080b3) (w 0xc2035c43d0d61 0x1aec2a3834507c6 0xd1c3a6851b04ca 0x17c02a84cb0926)) (q (w 0x940098755025a 0xc4545806a8063 0x9400987550e9e 0x5ec4a18a088063) (w 0x1f8407c82af05e6 0xbbc06b881d0622 0x5aa035c67f025a 0x1e1426584cf077a))) (q (q (w 0x21d4495814300d6 0x15409680130062 0x4b402c802500be 0x5c2018c02500be) (w 0x98a02ac12d01ae 0x16629c89cd0b12 0x1d4c08e87a10ec2 0x254a02fc001004a)) (q (w 0x1fc1eb81db0aca 0x123c4a681d306b6 0x132c24987cb0d42 0x4b4045878905de) (w 0x4171847b12a2 0xa2c3d087610af6 0x1c7c02f80250ea6 0x16202fc0010062))))) (q (q (q (q (w 0x43648761023a 0x3ac02d800e80d7 0x269c22682ad0136 0x18b41d180fd134a) (w 0x1fac26584cf093a 0x1ac17787cb0242 0x4069400f8f02 0x17c35e800f0f12)) (q (w 0x3e018871f0142 0x34c01583fd0201 0x401285e3032a 0xc44d884948063) (w 0x9c2007c00f004a 0xaa018c00105b2 0x19c036405f8f42 0x413a406380c6))) (q (q (w 0x1ae000816480cf 0x2e2037c00104ed 0x405940778002 0x20e00080ba80ff) (w 0x95a043c00104dd 0x412c40898002 0x26e0008156811b 0x5a204ec00102cd)) (q (w 0x413640a58002 0x2c600082e28153 0x1212059c00105c1 0x418340b78002) (w 0x2ee00081f68173 0x143a063c0010a19 0x428840cd8002 0x34e000852081a3)))) (q (q (q (w 0x23ca06ac001053d 0x400540d98002 0x36e00083048017 0x23da070c0010aa9) (w 0x419840e58002 0x3b6000858e81d7 0x94a04fc001013d 0x420c40ef8002)) (q (w 0x3f6000825a81f3 0xa6207ac00101e9 0x405a41078002 0x42600085b2816b) (w 0x7f2020c0010081 0x408e410d8002 0x476000815e8227 0x7d2006c0010019))) (q (q (w 0x40f341238002 0x1f6000807c824b 0x22a06fc00101bd 0x295407740018002) (w 0x44c123408b81ea 0x3be01285390e92 0x3bc0bd85f10ff9 0x3c3a480130ede)) (q (w 0xec400840ef804a 0xd1c4c6808b006e 0x1d243d087570a72 0x1d9c26e8025001e) (w 0x1db201bc00f01de 0xde00780371362 0x1d5c012800f0575 0x10201bc00f006e))))))) (q (q (q (q (w 0x179417282df07ca 0x22e01b80418226 0x20ac05d821f03c5 0x2ee2f280470032) (w 0xdc04589bd0516 0x40418b803e8117 0x22c01b80250026 0x1a431b882a81df)) (q (w 0x42c0c987a1023e 0x3bc0128487007e 0x1c5201bc0370116 0xfe01b800f0082) (w 0x3c01b80bb0e29 0x1c544de803f0516 0x9424a8037001e 0x17c0c9400f806e))) (q (q (w 0xfe00e8752806f 0x1d8a020c19d0ed9 0x3c2034c7610026 0x48c09282c70226) (w 0x2fa045c00f001a 0x1814016847b0132 0x7cc02d87f1010a 0x9ec03780e901c6)) (q (w 0x22c39184310112 0x1f82016c025001e 0x6ec28381990096 0xfdc2b685470836) (w 0x6ac11682370d2a 0x274437810502ea 0x10c406080890282 0x1d34045851b04f6)))) (q (w 0x12e007809f004a 0x86411289370d29 0x2cc0638499020a 0x1d24025802d058e) (w 0x43aa800d0112 0xb600780250116 0x16e416f858506c9 0x25c02d0bca))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17114636503),(1,1416241617112322323451350796071661005269434374),(2,14295179351),(3,62870636594536924688031878),(4,262469584900308688262932987921),(5,125350835830825),(6,1499169),(7,1876150),(8,14631420108),(9,17114497145),(10,4665503911648129457602633107906601),(11,14967038156),(12,15973785825),(13,702630819223224348),(14,116556689252436),(15,14430150804),(16,6789226069126456344616),(17,702628069236203548),(18,1876181),(19,117659958976566),(20,3173222822933877227524),(21,16711860310),(22,8707894650265307914324),(23,139649050722388),(24,102816686571677),(26,1843415),(27,117661972234325),(28,123709420126292),(29,118211795673184),(31,136353669955668),(32,1117015861346697302),(33,936845490053587080),(34,1824005682270306321),(35,17181745339),(36,792724804889280552),(37,8707894645315693650004),(38,314470019275912677502579228716),(39,1745102),(40,15369273429),(42,69825498628181),(44,1117018616099012728),(47,16711860309),(48,1040449721154461736),(49,9799082121),(50,9799016488),(51,101167016476820),(52,1117010369560166486),(53,101166680875141),(54,9798992004),(55,103366039732372),(56,8120885315),(57,8121049175),(58,100615448461398),(59,14295474325),(60,117661972283513),(61,136354543091832),(62,12282339368),(63,14295408787),(64,17114521721),(65,14295408773),(67,12416491669),(68,1499315),(69,1876008),(70,1532083),(71,1008859095773749276),(72,2040039),(73,15033565217),(74,8043717261627418091656),(75,779210707002597512),(77,1315106069726666756),(78,15369347237),(79,15504023735),(80,1491011),(81,124259512541362),(82,15369281669),(83,4686017986907825692713),(84,12685090981),(86,58280895062101),(87,945856537599049875),(88,1548445),(89,1548461),(90,10537312389),(91,103366442541220),(92,17181909175),(94,4161118240),(96,7181353014),(97,1040432130780479528),(99,1548462),(102,101167352111254),(104,14429692051),(105,2089133),(106,2089175),(107,8523702358),(108,3910984495092619116572),(109,103366442500229),(111,118209782013992),(112,14430150789),(114,1315106070062211076),(117,88255422205017766615908356),(118,117110606332051),(121,21103725760616665366321801553984733228),(123,968387731620339857),(124,101167352037526),(125,33551455035463848864268334),(126,117110606168211),(127,3689731653698337374237),(130,968374537145385126),(131,16711622839),(132,102815344337044),(133,117661972529180),(134,16711622696),(135,1035897191648772182),(136,2150098843603716482096599866343456),(138,126458199482470),(142,11074052136),(145,12416639016),(147,127008022773871),(153,127002116546615),(156,828762948428464278),(159,36574064790963392701128745),(162,8523224525002375233576),(165,3837377684775725506565),(168,3984965149814423920645),(173,963887428715618332),(176,11879456808),(183,1026915284114505769),(194,274853519207667371243443904518),(195,100617059360808),(196,14942254549158349291524),(197,100616522227752),(198,127005875298344),(200,968374537145409671),(201,136353804877944),(205,1035923583015108649),(207,136903492665440),(208,4095636594410358423596),(210,25995041365474321643913220),(211,57727649128480),(220,123709488226487),(221,8523726907),(224,12483698728),(230,136903760986196),(234,69277353427011),(237,12483698833),(238,125358687854692),(240,2576128489248662461534013315137540),(241,12483674284),(245,468429893160804397),(248,15033663521),(249,262151),(256,117661972430864),(257,21103644583925042368377804664550244356),(258,24741763350557),(260,123709421158428),(263,802221719300356454291347898377),(285,1319601424492969988),(290,1824004582758465540),(303,47834259382294),(316,1013432525932642388),(325,136351858475049),(341,33539064520742),(349,123159530176599),(366,12685000861),(377,69826370822199),(398,164714279950016639465063052577125869699076),(416,47831507533831),(417,1026937276964839556),(421,1468229558850871302),(432,91817744195634),(435,9194176534),(458,468396903785177096),(460,1819524075560099884),(482,125358688600164),(502,1031437027898433672),(513,69825095983126),(515,14351972260597132320786),(525,554003234286264358),(529,468430992873742368),(541,477437091543367712),(550,572010483016982557),(558,91880170278820815613198341),(562,116556286443604),(588,4026867729),(591,123153423269975),(593,932341890627543180),(628,53330475032593),(634,123709421109334),(645,16711852216),(658,262472306053458114634320543810),(661,69826370789398),(678,1648378493358686254),(686,69822142816288),(715,1468225711097044998),(716,16711868600),(735,423386197889835030),(737,8449622213886458642565),(746,139652271947872),(758,1769950938648330244),(761,1751958533056086060),(762,1823994134176776196),(764,1842008532686258180),(771,262470492037476332793191841836),(775,3252517),(781,1769972931565568044),(783,1783483730447679532),(785,1819512527466643500),(797,1319612968828518444),(800,3318085),(804,3318087),(806,15052948535398095282194),(809,855787295844221085),(810,1736771),(811,468400752277372945),(828,8523595835),(833,1035947774888738918),(868,8523620439),(875,544992186539229222),(930,69825297080375),(973,572017629976780822),(976,712789),(984,130306355789908),(988,17114800344),(999,122060287959175),(1000,6510067760),(1002,8486529217774857560160),(1007,118210855846020),(1008,1819512527466668073),(1013,69825498669118),(1038,69822679744544),(1045,15369773232),(1049,6644473924),(1051,2040033),(1056,1819512527667970077),(1057,463918595073040425),(1075,47833453936695),(1076,6510329885),(1079,468430988847120391),(1082,30239321489415),(1094,936844940499099784),(1106,5839044627),(1119,495453140528439334),(1123,468430992873914404),(1129,1153061708313002129),(1138,4161200147),(1150,69822679752751),(1155,441397847553171511),(1163,968378385771675814),(1173,2751725573),(1181,130857387704535),(1185,572024229395554336),(1187,2751725575),(1192,136354073288824),(1199,15503843494),(1206,53331481591825),(1218,2040021),(1225,2039992),(1227,12819292332),(1236,140754602811564),(1240,2040023),(1246,16711950551),(1255,69822679760918),(1262,15101255815),(1272,14905446623357140467741),(1277,4058752127205888016406),(1279,999917878961954963),(1350,5838733331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1a5406681350029 0x9e424c80dd020a 0x2cc063831105ce 0x224016804b058e) (w 0x27c218800d0116 0x9427087b1001e 0xb60838992802b 0x9400780150ea6)) (q (w 0x12e0838598802b 0x6ac0f6863b0135 0x2bc09b405b862a 0x45c03683f70156) (w 0x644111856d0232 0x19e40f185470926 0x41406e82a70376 0x912042c9970112))) (q (q (w 0x21c04287e10caa 0x2944378997051e 0x1441168141013a 0x30404480250fa2) (w 0x54495827b0862 0x146c00780dd001a 0x1412042c5390116 0x3aa043c31b063e)) (q (w 0x187c122860f00ae 0x22c27082330fc2 0x3c13d84310182 0x9141cc4099802a) (w 0x6bc0d5805703da 0x21c055c099062a 0xb9c175891702ea 0x9ec21880c10112)))) (q (q (q (w 0x3400a892b0aba 0x21e045851b001e 0x1f8404c817d0489 0x9ec21880c10116) (w 0x212057c015001e 0x15d409f4085810e 0x151c2e380f30b96 0x8dc34c83f70ada)) (q (w 0x157418980bd045a 0x165c2e240878a36 0x15c2a3841b0a0e 0x183c1fb80eb0ada) (w 0x1f8430f86990c92 0x13841168233046e 0x3c13d80c10116 0xbac48b817500b6))) (q (q (w 0x224270808705ce 0x157413d84310182 0x146c007800d1256 0x16e04285390116) (w 0x5d42a381bb0131 0x2741fb81050ada 0x13a4028822d0d3a 0x24ac2ae80890fa2)) (q (w 0x1ccc006808b002a 0x14629c800f013e 0xbac48b81750155 0x304044805105ce) (w 0x24ac2ae827b0862 0x1ccc006808b002a 0x1f42028c00f013e 0x22c007800d034e))))) (q (q (q (q (w 0x340d3808a810b 0x251c1224087801e 0x9ec21880c10732 0x3400a808b1256) (w 0x123c3414099801e 0x11ec02e869d01ee 0xb4c0f686b90352 0x5d404383150132)) (q (w 0x14404282e7122e 0x1ccc045800d0112 0x16c007809f0ece 0x64432981e280a3) (w 0x16e04480d100da 0xfb427780a30921 0x2a402d802506e6 0x265c06e8089051e))) (q (q (w 0x3c02c809d014a 0x8942b6405b87ee 0x16c1aa819b047e 0x14c02e86a107ee) (w 0x41429c808b013e 0x3c0448059013a 0x144007800d01d2 0x344031804280a3)) (q (w 0xb2c07f404387ee 0x2bc35180430036 0x1384116822f046e 0x10c4087851b03aa) (w 0x94009809f1256 0x3c006808b002a 0x7b411d809a8037 0x5d40d781ab00ae)))) (q (q (q (w 0x1f4418a82e7122e 0x75404484e10036 0x24ac218810f0a36 0x340458015013e) (w 0x10c40288041001e 0x540008788802b 0x27fc036400180a2 0x37425789dd0b86)) (q (w 0x4007844f0372 0xda000c00f0096 0x394437401580f2 0x187c311860f048a) (w 0xfdc2b685470376 0x8b411982370d2e 0x24ac2ae851b09c2 0x27c3ad87270182))) (q (q (w 0x1a43b0808b04f6 0x3c00680250e8e 0x15c0d2401b8002 0x31414a8175035e) (w 0x146c393892b0112 0xc4c173809f0eb6 0x943a385390036 0x22c007827b001a)) (q (w 0x38a00dc0010ec2 0xac00d800f001a 0x24100401b8002 0x151c0ed82050376) (w 0x6441586b1008e 0x1b243a484870bca 0xfc2ae87230e9e 0x3400d80250002)))))) (q (q (q (q (q (w 0x6a000c08b001e 0x3c01680010f42 0x112c3e7806c8003 0x122403f801701c2) (w 0xb2c0884009803e 0xc4447e80d703d2 0x17e2007c2ef103a 0x101c326862708ba)) (q (w 0x5e000812d0016 0x135c26c893b0e99 0xbcc2a38017120e 0x1fac06581e901b2) (w 0x38c18888e511fa 0x1c4417787d1001e 0x284004874b0e9e 0x66000812d0016))) (q (q (w 0x5c48384d90309 0x167c15582f31286 0x1fac06581e901b2 0x38c18888e511fa) (w 0x1d7417787d1001e 0x4b400c87130eb2 0x5e00080a10016 0x5c3ab80090e91)) (q (w 0x3b406d806c802f 0x6e06d816e8033 0x48c066807d0271 0x400fc0dd0016) (w 0x20c08e8066804b 0x960128016805b 0x61c0c580c70031 0x22403e89970526)))) (q (q (q (w 0x48c01680750246 0x22401287470016 0x1d5a00cc001002e 0x5c00c87490076) (w 0x50419588c6802f 0x5d41ff80490a4a 0x13641558745120e 0x35c026854901b2)) (q (w 0x8b417780bd0622 0x49a00cc81d11fa 0x36415582f302ea 0x19400c8767004b) (w 0x2f435a88fd01a2 0x35c007881d0622 0x6600082ef0eca 0x28400c811f011d))) (q (q (w 0x6600b80550e2a 0x27c434c80430d69 0x21d42fa822d046e 0xc2016c92b103a) (w 0xb74000808d0036 0xfdc04b888d03c6 0x7c404980d100c6 0x64145802d0236)) (q (w 0x1c5417788e50142 0x6600b80d700aa 0xc4447e81e90049 0x35c177800f103a) (w 0xfdc03080068037 0x7c404980d102c2 0x1f5428e801b0236 0x1c543b280a10032))))) (q (q (q (q (w 0x1e000801700aa 0x1f7c1b9848f0685 0x11ec4a880d100ca 0xd8402440198002) (w 0x42403781c10492 0x2c400c811d016a 0x1c7c20b80d100ca 0xb2c4b686068033)) (q (w 0x8e200dc2d3025a 0x23f42f9801b0c4e 0x113416582d30626 0x6435e8869093a) (w 0xbbc005812d0fd6 0x1c38f87810eda 0x1e00080a1002e 0xa3c036806b132d))) (q (q (w 0x48c04480dd01a2 0x1f44cb401981be 0x2c09180dd051e 0x400f80068037) (w 0x13641658002803f 0x1d9c1888423017a 0xa3c0c682e70faa 0x3a4062803301f2)) (q (w 0x48c00c86b501c6 0x3413d80c10112 0xa2001c0010eca 0x7c39580031256) (w 0x5c003827b001a 0xc00d876c8007 0xe00080070112 0x1e00b80550ead)))) (q (q (q (w 0x20cc0a540038006 0x4342cc4017865a 0xa003c0070006 0x2c3ab40039362) (w 0xe00080070006 0x4344c940078d92 0x40ee87768033 0x127c4c2876c8037)) (q (w 0xd2a00fc0070006 0x32420288a504be 0x7c15d40258682 0xd4001c0070006) (w 0x7e0008759000f 0x10c400d819f0789 0x400184c7003e 0x82408f800e803f))) (q (q (w 0x1c001847f0e4e 0x24ac0f985f4801f 0x121c085811f13e2 0xc23f88e5001e) (w 0xbbc003875d0e4e 0x22fc1e1843a801f 0x30c0ba875b0dae 0x38c02980c50042)) (q (w 0x48c23f874701d2 0xc006875d00fa 0xe400b80288043 0x1c4c00687270042) (w 0x257c27a40178006 0x145c28e8115031a 0x7c0018713002e 0x512007c007001e))))))) (q (q (q (q (q (w 0x39c1898053045a 0xb9c14880c5001a 0x224091818d051a 0x1c0158760802f) (w 0x4cc08a4007801e 0x1e6c141886709fe 0x10c401380cf05de 0x862408002801f)) (q (w 0xa6091800f000d 0x19040748141041d 0x341638841016e 0x11411c402b8a2e) (w 0x7ac30d86230c52 0x1c188831505d6 0x13643d0802b003e 0x1c28b800d0846))) (q (q (w 0x121c011402b803e 0x3c00b81150056 0xc218807300e2 0x1ea007c029000e) (w 0x3c00180070862 0xb2c546831c801f 0xc4c240815b1256 0x1cc2188311017a)) (q (w 0xe6200bc00d00e2 0x56c102892b0312 0x10c400180170902 0x341a0807100e6) (w 0x17d200bc007003e 0x7844208649004a 0x5c010815b1256 0xd0403880730862)))) (q (q (q (w 0x5e003800d0aba 0x121c085892b0405 0x341a0855d002e 0x1c403984310006) (w 0x5442f6400d800e 0x15340d0867b0a66 0x8442be825101f6 0x100c14183c1007a)) (q (w 0x219c29585bf139e 0x33c05382ef11ca 0x10c4038800d004e 0x3c003801f0a3a) (w 0x10c403d8002801b 0xa003c007001a 0x6a001c007106e 0x43bb87790102))) (q (q (w 0x26a402740078006 0x1d8c006c5d901a6 0x2600280030012 0x1e1400380ad0081) (w 0x1e8400a80350006 0xc0048013007e 0x1d8406a8788800f 0x1e22004c003000e)) (q (w 0xc2188193001a 0x64003c0070012 0x128c08180fc8013 0x122c04a801100c6) (w 0x76c09883f708f2 0x2a007c0770212 0x160008009000a 0x3c02983950d45))))) (q (q (q (w 0x441a283e106ee 0x122c28c817b1086 0x24422c877f08f2 0xbc3bc80050f12) (w 0x400180090016 0x2411b8656801f 0xfdc1b383768023 0x210c1a280110d46)) (q (w 0x11643bf851902f6 0x48400287890122 0x2c067800f0d7e 0x400480030ef2) (w 0x1e24083850a801f 0xc0078721000a 0x1600680030baa 0xfdc469854713f5))) (q (q (w 0x33c0bd80110d2a 0x146405c81cd0e22 0x11943a587b90bba 0x1401f801d0eaa) (w 0x1600480010006 0x400484310015 0x44de876e8003 0x606a80070006)) (w 0x14000805f000d 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h12 h28 h32 h44 h58 h59 h62 h64 h76 h79 h81 h100 h110 h116 h120 h122 h123 h126 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751182 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1112 85),(R u57 Z2074 57),Z3357⟩,⟨(R u79 Z346 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u110 Z2368 110),Z3825⟩,⟨(R u110 Z715 110),Z1597,(R (R Z2615 u59 59) u179 179),Z4042⟩,⟨Z956,(R u37 Z1879 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4156⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1166 85),(R (R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58) u170 170),Z3522⟩,⟨(R u65 Z437 65),(R (R Z1443 u76 76) u96 96),(R Z2404 u15 15),Z3915⟩,⟨(R u12 Z790 12),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z4064⟩,⟨Z995,(R u37 Z1908 37),(R Z3129 u62 62),Z995⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1221 120),(R Z2219 u123 123),Z3639⟩,⟨(R Z508 u76 76),(R u85 Z1490 85),(R u79 Z2427 79),Z3981⟩,⟨Z883,Z1758,(R u126 (R u120 Z2794 120) 126),Z4098⟩,⟨Z1032,(R u37 Z1969 37),Z3227,Z1032⟩⟩,⟨⟨Z173,(R u121 Z1280 121),(R u37 Z2291 37),Z3696⟩,⟨(R (R (R u12 (R Z586 u10 10) 12) u28 28) u140 140),(R u126 Z1544 126),Z2541,Z4021⟩,⟨Z924,(R u100 Z1845 100),Z2852,Z4130⟩,⟨(R u85 Z1073 85),(R u120 (R u100 Z2043 100) 120),(R u120 Z3298 120),(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1131 21),(R u121 Z2093 121),Z3445⟩,⟨Z392,Z1375,(R u126 (R u110 Z2372 110) 126),Z3870⟩,⟨(R u79 Z764 79),(R u32 Z1609 32),(R (R Z2620 u59 59) u179 179),Z4047⟩,⟨Z969,(R u101 Z1889 101),(R u121 Z2942 121),Z4166⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1171 85),(R u110 Z2154 110),Z3546⟩,⟨(R u65 Z449 65),(R u21 Z1449 21),(R u79 Z2412 79),Z3944⟩,⟨(R u32 (R u12 Z794 12) 32),Z1712,(R u101 (R u85 Z2736 85) 101),Z4084⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R Z1931 u46 46) u166 166),(R u121 Z3143 121),(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),Z1235,Z2250,Z3649⟩,⟨(R u12 Z516 12),(R u32 Z1501 32),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3990⟩,⟨Z898,(R Z1787 u36 36),Z2823,Z4115⟩,⟨(R Z1040 u116 116),(R u101 Z1986 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z1040 u116 116)⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u101 Z2313 101),Z3752⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44) u140 140),(R u32 Z1554 32),(R (R Z2565 u58 58) u178 178),Z4026⟩,⟨Z929,(R u100 Z1851 100),(R u120 (R Z2906 u116 116) 120),Z4135⟩,⟨(R u21 Z1078 21),(R u120 Z2047 120),Z3317,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1142 21),(R u121 Z2106 121),Z3500⟩,⟨Z401,(R Z1391 u123 123),(R u110 Z2377 110),Z3904⟩,⟨(R u79 Z772 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2642 u116 116) u123 123),Z4054⟩,⟨Z979,(R u101 Z1894 101),Z3052,Z979⟩⟩,⟨⟨Z87,(R u32 Z1190 32),Z2170,Z3559⟩,⟨Z492,(R u21 Z1458 21),Z2416,Z3950⟩,⟨(R u79 Z805 79),(R Z1735 u36 36),Z2753,Z4088⟩,⟨(R (R Z1015 u28 28) u148 148),(R u110 (R u101 Z1936 101) 110),(R u126 (R u110 Z3198 110) 126),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z139,(R u57 Z1248 57),Z2255,Z3665⟩,⟨(R Z538 u15 15),(R u32 Z1512 32),(R u110 Z2462 110),Z4001⟩,⟨Z902,(R u100 Z1798 100),(R u120 Z2837 120),Z4119⟩,⟨(R u21 Z1052 21),(R u101 Z1997 101),(R Z3260 u123 123),(R u21 Z1052 21)⟩⟩,⟨⟨Z287,(R Z1336 u122 122),(R u110 Z2356 110),Z3757⟩,⟨(R u79 Z648 79),(R u32 Z1562 32),(R (R Z2588 u116 116) u122 122),Z4031⟩,⟨(R Z933 u81 81),(R u100 Z1866 100),(R u120 (R Z2910 u116 116) 120),Z4141⟩,⟨(R u85 Z1103 85),(R u120 Z2053 120),Z3322,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1156 85),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3506⟩,⟨Z406,Z1424,Z2387,Z3909⟩,⟨(R u79 Z776 79),(R u37 (R u1 Z1666 1) 37),Z2651,Z4058⟩,⟨(R Z984 u81 81),(R u101 Z1901 101),(R (R (R Z3102 u116 116) u122 122) u123 123),(R Z984 u81 81)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1205 u56 56),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3610⟩,⟨Z504,(R u85 Z1482 85),(R u79 Z2421 79),Z3954⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1753 100),(R u126 (R u120 Z2790 120) 126),Z4092⟩,⟨Z1021,Z1958,(R u126 (R Z3206 u122 122) 126),Z1021⟩⟩,⟨⟨(R u12 Z152 12),(R u121 Z1268 121),(R u100 Z2263 100),Z3690⟩,⟨(R u79 Z555 79),Z1532,(R u57 Z2490 57),Z4015⟩,⟨Z920,Z1808,(R u120 Z2841 120),Z4125⟩,⟨(R u85 Z1062 85),Z2011,(R u126 (R u120 Z3292 120) 126),(R u85 Z1062 85)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1340 u122 122),(R u110 Z2362 110),Z3817⟩,⟨(R Z669 u69 69),(R u79 Z1591 79),(R (R Z2593 u116 116) u122 122),Z4037⟩,⟨Z943,(R (R u100 Z1870 100) u116 116),(R u57 Z2925 57),Z4147⟩,⟨(R u85 Z1107 85),(R u120 Z2057 120),Z3327,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1128,(R u57 Z2076 57),Z3380⟩,⟨Z372,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u126 (R u110 Z2369 110) 126),Z3854⟩,⟨(R u110 Z717 110),(R u79 Z1598 79),(R (R Z2616 u59 59) u179 179),Z4043⟩,⟨Z957,(R u37 Z1880 37),(R u121 Z2939 121),Z4157⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1167 85),Z2147,Z3524⟩,⟨(R u65 Z441 65),(R (R Z1445 u76 76) u96 96),(R Z2408 u15 15),Z3917⟩,⟨(R u32 Z791 32),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z4081⟩,⟨Z1001,(R u37 Z1909 37),(R u126 (R u121 Z3132 121) 126),Z1001⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1224 120),(R Z2220 u123 123),Z3641⟩,⟨(R Z511 u76 76),(R u85 Z1493 85),(R u79 Z2428 79),Z3983⟩,⟨Z894,Z1763,(R u120 Z2795 120),Z4101⟩,⟨(R Z1037 u116 116),(R u37 Z1970 37),Z3231,(R Z1037 u116 116)⟩⟩,⟨⟨(R u100 Z174 100),Z1288,(R u110 (R u101 Z2304 101) 110),Z3697⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44) u140 140),(R u126 Z1545 126),Z2551,Z4023⟩,⟨Z925,(R u100 Z1846 100),Z2858,Z4132⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u100 Z2044 100),(R u126 (R u120 Z3301 120) 126),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1133 21),(R u121 Z2096 121),Z3446⟩,⟨Z393,Z1384,(R u110 Z2373 110),Z3896⟩,⟨(R u79 Z767 79),(R u32 Z1614 32),Z2636,Z4049⟩,⟨Z970,(R u101 Z1890 101),(R u121 Z2943 121),Z970⟩⟩,⟨⟨(R u65 Z69 65),Z1180,(R u110 Z2156 110),Z3547⟩,⟨(R u65 Z450 65),(R u21 Z1452 21),Z2413,Z3945⟩,⟨(R u12 Z795 12),Z1729,(R u101 (R u85 Z2742 85) 101),Z4085⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1932 101),(R u121 Z3144 121),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1239 57),(R u100 Z2251 100),Z3651⟩,⟨(R u12 Z520 12),(R u32 Z1503 32),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3995⟩,⟨Z899,(R Z1788 u36 36),Z2824,Z4116⟩,⟨(R Z1041 u116 116),(R u101 Z1987 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z1041 u116 116)⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3753⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1557 32),(R (R Z2566 u58 58) u178 178),Z4027⟩,⟨(R Z930 u81 81),(R u100 Z1853 100),(R u120 (R Z2907 u116 116) 120),Z4136⟩,⟨(R u21 Z1080 21),(R u120 (R u100 Z2049 100) 120),Z3318,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1143 21),(R u121 Z2109 121),Z3501⟩,⟨Z403,(R Z1392 u123 123),Z2382,Z3905⟩,⟨(R u79 Z773 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2644 u116 116) u123 123),Z4055⟩,⟨Z980,(R u101 Z1895 101),(R (R (R Z3099 u116 116) u122 122) u123 123),Z980⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1193 32),Z2188,Z3598⟩,⟨Z495,(R u21 Z1462 21),(R u79 Z2417 79),Z3951⟩,⟨(R u79 Z807 79),(R u100 Z1749 100),Z2772,Z4089⟩,⟨Z1016,(R u101 Z1937 101),(R u126 Z3199 126),Z1016⟩⟩,⟨⟨Z141,(R u57 Z1251 57),(R u100 Z2257 100),Z3668⟩,⟨(R u79 Z550 79),(R u32 Z1514 32),(R u110 Z2465 110),Z4003⟩,⟨Z903,(R u100 Z1799 100),(R u120 Z2838 120),Z4121⟩,⟨(R u21 Z1057 21),(R u101 Z1998 101),(R Z3262 u123 123),(R u21 Z1057 21)⟩⟩,⟨⟨Z288,(R Z1337 u122 122),(R u126 (R u110 Z2358 110) 126),Z3774⟩,⟨(R u79 Z656 79),Z1566,(R (R Z2589 u116 116) u122 122),Z4033⟩,⟨(R Z934 u81 81),(R (R u100 Z1867 100) u116 116),(R u120 (R Z2911 u116 116) 120),Z4142⟩,⟨(R u85 Z1104 85),(R u120 (R u100 Z2054 100) 120),Z3323,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1157 85),(R (R (R (R Z2139 u10 10) u44 44) u46 46) u170 170),Z3517⟩,⟨(R u1 Z417 1),Z1429,Z2388,Z3910⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),Z2656,Z4059⟩,⟨(R Z985 u81 81),(R u101 (R Z1904 u69 69) 101),Z3105,(R Z985 u81 81)⟩⟩,⟨⟨(R u1 Z103 1),Z1214,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3613⟩,⟨Z505,(R u85 Z1484 85),(R u79 Z2424 79),Z3956⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1754 100),(R u120 Z2791 120),Z4093⟩,⟨Z1026,(R u37 Z1959 37),Z3211,Z1026⟩⟩,⟨⟨(R u12 Z155 12),(R u121 Z1271 121),(R u100 Z2266 100),Z3691⟩,⟨(R u79 Z556 79),(R u126 Z1533 126),Z2511,Z4017⟩,⟨Z921,Z1809,(R u120 Z2842 120),Z4126⟩,⟨(R u85 Z1064 85),Z2026,(R u126 Z3293 126),(R u85 Z1064 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1341,(R u126 (R u110 Z2365 110) 126),Z3820⟩,⟨Z671,Z1592,Z2594,Z4039⟩,⟨Z945,(R u37 Z1874 37),(R u57 Z2926 57),Z4148⟩,⟨(R u85 Z1109 85),Z2064,Z3328,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1129,(R u57 Z2080 57),Z3427⟩,⟨Z381,Z1369,(R u110 Z2370 110),Z3866⟩,⟨Z718,(R u79 Z1599 79),(R (R Z2618 u59 59) u179 179),Z4044⟩,⟨Z959,(R u37 Z1882 37),(R u121 Z2940 121),Z4160⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1168 85),(R u110 Z2150 110),Z3525⟩,⟨(R u65 Z443 65),(R (R Z1446 u76 76) u96 96),Z2409,Z3941⟩,⟨Z792,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2719 21) 37),Z4082⟩,⟨Z1002,(R u37 Z1911 37),(R u126 (R u121 Z3137 121) 126),Z1002⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1227 120),(R Z2221 u123 123),Z3644⟩,⟨Z512,Z1496,Z2429,Z3985⟩,⟨Z896,Z1765,(R u126 Z2797 126),Z4102⟩,⟨(R Z1038 u116 116),(R u37 Z1972 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1038 u116 116)⟩⟩,⟨⟨(R u100 Z177 100),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u110 (R u101 Z2307 101) 110),Z3706⟩,⟨(R (R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44) u140 140),(R u126 Z1546 126),(R (R Z2562 u58 58) u178 178),Z4024⟩,⟨Z926,(R u100 Z1848 100),(R u120 Z2894 120),Z4133⟩,⟨Z1076,(R u120 Z2045 120),(R u126 (R u120 Z3304 120) 126),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1140 21),(R u121 Z2100 121),Z3488⟩,⟨Z395,(R Z1389 u123 123),(R u126 (R u110 Z2374 110) 126),Z3898⟩,⟨(R u79 Z769 79),(R u32 Z1620 32),Z2639,Z4051⟩,⟨Z971,(R u101 Z1891 101),(R u121 Z2944 121),Z971⟩⟩,⟨⟨(R u65 Z70 65),Z1182,(R u110 Z2161 110),Z3555⟩,⟨Z455,(R u21 Z1455 21),Z2414,Z3947⟩,⟨(R u32 (R u12 Z796 12) 32),Z1732,(R u101 (R u85 Z2745 85) 101),Z4086⟩,⟨(R (R Z1013 u28 28) u148 148),(R u110 (R u101 Z1933 101) 110),(R u121 Z3150 121),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),Z2252,Z3661⟩,⟨(R u12 Z521 12),Z1506,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3997⟩,⟨Z900,(R u100 Z1796 100),(R Z2829 u56 56),Z4117⟩,⟨(R u21 Z1046 21),(R u101 Z1995 101),(R Z3258 u123 123),(R u21 Z1046 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1325,(R u101 Z2317 101),Z3755⟩,⟨(R u79 Z645 79),(R u32 Z1558 32),(R (R Z2567 u58 58) u178 178),Z4028⟩,⟨(R Z931 u81 81),(R u100 Z1855 100),(R u120 (R Z2908 u116 116) 120),Z4138⟩,⟨(R u21 Z1081 21),(R u100 Z2050 100),Z3319,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1144 21),Z2112,Z3503⟩,⟨Z404,(R Z1393 u123 123),Z2383,Z3907⟩,⟨(R u79 Z774 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z2645 u116 116) u123 123),Z4056⟩,⟨Z982,(R u101 Z1896 101),(R (R (R Z3100 u116 116) u122 122) u123 123),Z982⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1196 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3602⟩,⟨Z502,(R u85 Z1475 85),(R u79 Z2418 79),Z3952⟩,⟨(R u79 Z812 79),(R u100 Z1750 100),(R (R Z2775 u56 56) u62 62),Z4090⟩,⟨Z1017,(R u110 (R u101 Z1939 101) 110),(R u126 (R u110 Z3200 110) 126),Z1017⟩⟩,⟨⟨(R u12 Z146 12),Z1256,(R u100 Z2260 100),Z3670⟩,⟨(R u79 Z551 79),Z1517,Z2486,Z4006⟩,⟨Z906,(R u100 Z1800 100),(R u120 Z2839 120),Z4123⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),(R Z3263 u123 123),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z289,(R Z1338 u122 122),(R u110 Z2359 110),Z3810⟩,⟨(R u79 Z657 79),Z1571,(R (R Z2591 u116 116) u122 122),Z4034⟩,⟨Z936,(R (R u100 Z1868 100) u116 116),(R u57 Z2923 57),Z4143⟩,⟨(R u85 Z1105 85),(R u100 Z2055 100),Z3325,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1158 85),(R (R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58) u170 170),Z3519⟩,⟨(R u1 Z421 1),Z1435,Z2390,Z3911⟩,⟨(R u12 Z788 12),(R u37 (R u1 Z1677 1) 37),Z2662,Z4060⟩,⟨Z989,Z1905,(R u57 Z3117 57),Z989⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1215 120),Z2201,Z3632⟩,⟨(R Z506 u76 76),(R u85 Z1487 85),Z2425,Z3958⟩,⟨(R u21 (R u1 Z847 1) 21),Z1755,(R u120 Z2792 120),Z4094⟩,⟨Z1027,(R u37 Z1960 37),Z3225,Z1027⟩⟩,⟨⟨(R u12 Z158 12),(R u121 Z1274 121),Z2276,Z3692⟩,⟨(R u79 Z557 79),(R u126 Z1536 126),(R u121 Z2516 121),Z4018⟩,⟨Z922,Z1811,Z2849,Z4127⟩,⟨(R u85 Z1066 85),(R (R Z2034 u36 36) u56 56),(R u120 Z3295 120),(R u85 Z1066 85)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u110 Z2366 110),Z3823⟩,⟨(R (R (R Z693 u10 10) u46 46) u142 142),(R u79 Z1595 79),Z2607,Z4040⟩,⟨Z946,(R u37 Z1875 37),(R u57 Z2927 57),Z4149⟩,⟨(R u85 Z1110 85),(R u57 Z2067 57),Z3351,(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1130 21),Z2086,Z3428⟩,⟨Z387,Z1372,(R u126 (R u110 Z2371 110) 126),Z3868⟩,⟨(R u79 Z761 79),(R Z1601 u96 96),(R (R Z2619 u59 59) u179 179),Z4045⟩,⟨Z967,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),Z4161⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1170 85),Z2152,Z3545⟩,⟨(R u65 Z447 65),Z1447,Z2411,Z3943⟩,⟨(R u32 Z793 32),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2720 21) 37),Z4083⟩,⟨Z1008,(R u37 Z1912 37),(R u126 (R u121 Z3138 121) 126),Z1008⟩⟩,⟨⟨(R u65 Z126 65),(R Z1229 u96 96),(R Z2222 u123 123),Z3645⟩,⟨(R u12 Z515 12),Z1500,Z2435,Z3989⟩,⟨Z897,Z1785,Z2806,Z4114⟩,⟨(R Z1039 u116 116),(R u101 Z1985 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z1039 u116 116)⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u110 (R u101 Z2311 101) 110),Z3750⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1553,(R (R Z2563 u58 58) u178 178),Z4025⟩,⟨Z927,(R u100 Z1849 100),(R u120 Z2905 120),Z4134⟩,⟨(R u21 Z1077 21),Z2046,(R u120 Z3307 120),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1141 21),(R u121 Z2102 121),Z3491⟩,⟨Z400,(R Z1390 u123 123),(R u126 (R u110 Z2375 110) 126),Z3901⟩,⟨(R u79 Z771 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2641 u116 116) u123 123),Z4052⟩,⟨Z972,(R u101 Z1892 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z972⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1187 32),(R Z2167 u122 122),Z3557⟩,⟨Z491,(R u21 Z1456 21),(R u79 Z2415 79),Z3948⟩,⟨(R u32 Z797 32),(R Z1734 u36 36),(R u101 (R u85 Z2746 85) 101),Z4087⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1934 101),(R u126 (R u110 Z3187 110) 126),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),(R u100 Z2254 100),Z3663⟩,⟨(R u12 Z522 12),(R u32 Z1511 32),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3999⟩,⟨Z901,(R u100 Z1797 100),(R Z2830 u56 56),Z4118⟩,⟨(R u21 Z1048 21),(R u101 Z1996 101),(R Z3259 u123 123),(R u21 Z1048 21)⟩⟩,⟨⟨Z284,Z1328,(R u101 Z2320 101),Z3756⟩,⟨(R u79 Z647 79),(R u32 Z1560 32),Z2577,Z4029⟩,⟨(R Z932 u81 81),(R (R u100 Z1865 100) u116 116),(R u120 Z2909 120),Z4140⟩,⟨(R u21 Z1085 21),Z2052,Z3321,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1154 u151 151),Z2117,Z3505⟩,⟨Z405,Z1422,Z2385,Z3908⟩,⟨(R u79 Z775 79),Z1659,Z2649,Z4057⟩,⟨(R Z983 u81 81),(R u101 Z1898 101),(R (R Z3101 u122 122) u123 123),(R Z983 u81 81)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1199 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3608⟩,⟨Z503,(R u85 Z1481 85),Z2420,Z3953⟩,⟨(R (R Z829 u76 76) u96 96),(R u100 Z1752 100),(R (R Z2777 u56 56) u62 62),Z4091⟩,⟨Z1020,(R u101 Z1941 101),(R u126 (R u110 Z3204 110) 126),Z1020⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1265 121),Z2261,Z3689⟩,⟨Z554,(R Z1525 u62 62),Z2488,Z4011⟩,⟨Z908,(R u100 Z1801 100),(R u120 Z2840 120),Z4124⟩,⟨(R u85 Z1060 85),Z2009,(R u126 Z3291 126),(R u85 Z1060 85)⟩⟩,⟨⟨(R Z297 u69 69),(R Z1339 u122 122),(R u126 (R u110 Z2361 110) 126),Z3811⟩,⟨(R u79 Z660 79),(R Z1579 u15 15),(R Z2592 u122 122),Z4036⟩,⟨Z941,(R (R u100 Z1869 100) u116 116),(R u57 Z2924 57),Z4145⟩,⟨(R u85 Z1106 85),(R u120 (R u100 Z2056 100) 120),Z3326,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1159 85),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3521⟩,⟨(R u65 Z434 65),(R (R Z1441 u76 76) u96 96),Z2394,Z3913⟩,⟨(R u32 (R u12 Z789 12) 32),(R u37 (R u1 Z1678 1) 37),Z2700,Z4062⟩,⟨Z990,(R u37 Z1906 37),(R u57 Z3118 57),Z990⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z1218 120),(R Z2217 u123 123),Z3633⟩,⟨(R Z507 u76 76),(R u85 Z1488 85),(R u79 Z2426 79),Z3960⟩,⟨(R u21 (R u1 Z849 1) 21),Z1757,(R u126 (R u120 Z2793 120) 126),Z4097⟩,⟨Z1029,(R u37 Z1961 37),Z3226,Z1029⟩⟩,⟨⟨(R Z164 u36 36),(R u121 Z1277 121),(R u37 Z2287 37),Z3694⟩,⟨Z558,Z1543,(R Z2537 u81 81),Z4020⟩,⟨Z923,Z1817,Z2850,Z4128⟩,⟨(R u85 Z1068 85),(R (R Z2036 u36 36) u56 56),Z3296,(R u85 Z1068 85)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u126 (R u110 Z2367 110) 126),Z3824⟩,⟨(R (R (R Z697 u10 10) u46 46) u142 142),(R u79 Z1596 79),Z2613,Z4041⟩,⟨Z954,(R u37 Z1876 37),(R u57 Z2928 57),Z4153⟩,⟨(R u85 Z1111 85),(R u57 Z2070 57),Z3352,(R u85 Z1111 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
