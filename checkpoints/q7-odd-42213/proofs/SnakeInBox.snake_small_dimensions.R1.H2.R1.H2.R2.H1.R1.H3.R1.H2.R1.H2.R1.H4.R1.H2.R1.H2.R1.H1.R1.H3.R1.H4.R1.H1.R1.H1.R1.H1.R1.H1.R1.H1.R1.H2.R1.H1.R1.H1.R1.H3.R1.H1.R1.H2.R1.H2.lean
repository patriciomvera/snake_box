import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2755182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139647641436176) (lf 57349) (lf 57349)) (lf 15906349229) (lf 15906480325) (lf 1007715)) (node (node (lf 112710479126669) (lf 125356405981236) (lf 112710479126669) (lf 112710479126669)) (lf 169328347856932) (lf 122610110881991) (lf 3252619)) (node (node (lf 1279072873654468620) (lf 15772450916) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 139101174472891) (lf 140202833862875) (lf 3359031)) (node (lf 3154452519) (lf 5704818693) (lf 13208364209916567142438) (lf 3473761))) (node (node (node (lf 4630814725) (lf 11274616867) (lf 4630814725) (lf 4630814725)) (lf 16040468655) (lf 14966972615) (lf 16711876792)) (node (node (lf 114910844559501) (lf 16644571200) (lf 114910844559501) (lf 114910844559501)) (lf 170428463464470) (lf 6376087579) (lf 3326221)) (node (node (lf 999903581619568790) (lf 17047683198) (lf 999903581619568790) (lf 999903581619568790)) (lf 9298023808193998979228) (lf 53332690051153) (lf 3408193)) (node (lf 57727112241189) (lf 127008023109831) (lf 876643) (lf 3506535))) (node (node (node (lf 2617434119) (lf 15302156388) (lf 2617434119) (lf 2617434119)) (lf 11215908654132681342992) (lf 123709085573265) (lf 2072701)) (node (node (lf 85771907383428) (lf 2031683) (lf 85771907383428) (lf 85771907383428)) (lf 8254873627) (lf 53332555767885) (lf 3490077)) (node (lf 319523) (lf 17114325167) (lf 1013431976714698912) (lf 3162443)) (node (lf 828759099802173576) (lf 1477237857751449668) (lf 15906480301) (lf 3539315))) (node (node (node (lf 73733) (lf 11274977320) (lf 73733) (lf 73733)) (lf 7084346957107568115856) (lf 14698569875) (lf 69827243532351)) (node (node (lf 18790662152) (lf 125358687682646) (lf 18790662152) (lf 18790662152)) (lf 68723570860061) (lf 139103322218653) (lf 3244331)) (node (lf 88255274414894044227608610) (lf 869299194305052832) (lf 129757741859012) (lf 3359063)) (node (lf 1417261) (lf 1053962173398220994) (lf 17114718383) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 15906480269) (lf 811059)) (node (node (lf 9731956871) (lf 16644472884) (lf 9731956871) (lf 9731956871)) (lf 103916265447589) (lf 999917878962176150) (lf 3350935)) (node (node (lf 121506572181645) (lf 15435915366) (lf 121506572181645) (lf 121506572181645)) (lf 106115557138605) (lf 15101321431) (lf 3506487)) (node (lf 56627600613383) (lf 125907840311429) (lf 130857387704518) (lf 3228003))) (node (node (node (lf 11074084997) (lf 12885426211) (lf 11074084997) (lf 11074084997)) (lf 12819226767) (lf 14966972559) (lf 8523849851)) (node (node (lf 7674638256168252850312) (lf 1597524) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106115288703145) (lf 16846135515) (lf 3424537)) (node (lf 10805813393) (lf 4362592303) (lf 1585320401457348688) (lf 3522881)) (node (lf 10920688686960707141640) (lf 963883583311200390) (lf 1925347) (lf 3309933))) (node (node (node (lf 11208302727) (lf 1335403) (lf 11208302727) (lf 11208302727)) (lf 12953460911) (lf 14027432081) (lf 1711436586065559612)) (node (node (lf 188435) (lf 17046683715) (lf 188435) (lf 188435)) (lf 12819325107) (lf 53332555702301) (lf 3309861)) (node (lf 1368227) (lf 1441187619047702576) (lf 6913040483) (lf 3293515)) (node (lf 483375) (lf 1477237857751433224) (lf 139104127393965) (lf 3219847))) (node (node (node (lf 335881) (lf 126455112319016) (lf 335881) (lf 335881)) (lf 3557187603) (lf 186922681647172) (lf 1720444884831944766)) (node (node (lf 1270064574820999186) (lf 16644751446) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 35738221912093) (lf 1826911) (lf 3457327)) (node (lf 125905692598437) (lf 565315) (lf 129757741613220) (lf 3490135)) (node (lf 7315267629) (lf 7315529805) (lf 131407143362735) (lf 92368640737296)))) (node (node (node (node (lf 1597575) (lf 117658213859356) (lf 1597575) (lf 1597575)) (lf 3154436111) (lf 7449747535) (lf 2056403)) (node (node (lf 13892968591) (lf 13087801408) (lf 13892968591) (lf 13892968591)) (lf 828761849185206420) (lf 136904298930391) (lf 3482023)) (node (node (lf 8117414157133615939724) (lf 139653412798566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472877) (lf 140202699612375) (lf 3440955)) (node (lf 96218610196615) (lf 1630279) (lf 1071983720075411622) (lf 3424613))) (node (node (node (lf 11074183301) (lf 1597603) (lf 11074183301) (lf 11074183301)) (lf 1450033) (lf 6510223439) (lf 8523833403)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (lf 105565532881064) (lf 9224371956933029675162) (lf 3162395)) (node (lf 15100813457) (lf 8523341871) (lf 123710025179345) (lf 3293511)) (node (lf 10920940892388331913224) (lf 7047012421) (lf 68726792429613) (lf 3285391))) (node (node (node (lf 11208417415) (lf 16912449571) (lf 11208417415) (lf 11208417415)) (lf 11879686313) (lf 5839167571) (lf 139105067049149)) (node (node (lf 712727) (lf 15301640276) (lf 712727) (lf 712727)) (lf 16845856923) (lf 68725718556701) (lf 3375401)) (node (lf 29140078370853) (lf 175926223011888) (lf 1876069) (lf 3211601)) (node (lf 1417379) (lf 12175328519692063703106) (lf 69826438291503) (lf 3441021))) (node (node (node (lf 92368171745412) (lf 138549740404776) (lf 92368171745412) (lf 92368171745412)) (lf 12148170899) (lf 52232641470535) (lf 140204511707326)) (node (node (lf 12550643867) (lf 126458870415456) (lf 12550643867) (lf 12550643867)) (lf 68723570810925) (lf 69825498701911) (lf 3309873)) (node (lf 99517413499013) (lf 1614019) (lf 61029942616103) (lf 3342685)) (node (lf 7315234829) (lf 5167947789) (lf 16040960177) (lf 9664364560)))) (node (node (node (node (lf 1089541) (lf 10469859356) (lf 1089541) (lf 1089541)) (lf 91277957943850287122137102) (lf 14027448519) (lf 1728691)) (node (node (lf 44533509398537) (lf 125357211287616) (lf 44533509398537) (lf 44533509398537)) (lf 4228276247) (lf 1794139) (lf 3383707)) (node (node (lf 12819062927) (lf 16913358972) (lf 12819062927) (lf 12819062927)) (lf 139100905971869) (lf 14967038159) (lf 3309885)) (node (lf 1035923583015338118) (lf 5839052807) (lf 7047258153) (lf 3359079))) (node (node (node (lf 1105927) (lf 14362632278) (lf 1105927) (lf 1105927)) (lf 26941055115281) (lf 53331750395921) (lf 17114816731)) (node (node (lf 14161240211) (lf 15436636262) (lf 14161240211) (lf 14161240211)) (lf 4228358203) (lf 53332555816989) (lf 3326235)) (node (lf 123708011454621) (lf 12953575599) (lf 123709622460577) (lf 3424585)) (node (lf 101716705222821) (lf 7047094341) (lf 15906676941) (lf 3359091))) (node (node (node (lf 1122313) (lf 98967321215016) (lf 1122313) (lf 1122313)) (lf 106114751733905) (lf 5839151123) (lf 139104999932092)) (node (node (lf 14429642887) (lf 2031700) (lf 14429642887) (lf 14429642887)) (lf 35738222026781) (lf 123709890977949) (lf 3506473)) (node (lf 55528088969221) (lf 106115557171361) (lf 13134568226422340206660) (lf 3424597)) (node (lf 1925295) (lf 1695939) (lf 17114718439) (lf 3359103))) (node (node (node (lf 9887797121271134814221) (lf 13087703092) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 33538661834789) (lf 1540278906820018198) (lf 3162371)) (node (node (lf 14698373275) (lf 138553498501216) (lf 14698373275) (lf 14698373275)) (lf 95509714830349899919622172) (lf 12913153249393756520526) (lf 3424565)) (node (lf 8412526040113757855906) (lf 1613893) (lf 13208364209916567371846) (lf 3318163)) (node (lf 12684992677) (lf 14027432133) (lf 130857723101360) (lf 126453501706256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10940022812) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218125) (lf 13758931085) (lf 1007699)) (node (node (lf 112711552868493) (lf 126455917625396) (lf 112711552868493) (lf 112711552868493)) (lf 169328817643556) (lf 119311441649815) (lf 3260675)) (node (node (lf 1279072875734867994) (lf 16644866148) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 103916399665309) (lf 15101321435) (lf 3408183)) (node (lf 56628003282983) (lf 6778560517) (lf 13208364209366475784230) (lf 3490145))) (node (node (node (lf 9592613182895642705925) (lf 11275624488) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 12819226791) (lf 16040714439) (lf 16711876792)) (node (node (lf 6493974569610265067656) (lf 138551351017536) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 170427658059798) (lf 6107586587) (lf 3358995)) (node (node (lf 999903581619568782) (lf 139654889193596) (lf 999903581619568782) (lf 999903581619568782)) (lf 1564735) (lf 1585320401457348688) (lf 3440961)) (node (lf 26940786663433) (lf 118211393151111) (lf 1007723) (lf 3539303))) (node (node (node (lf 4764917767) (lf 15435874339) (lf 4764917767) (lf 4764917767)) (lf 106114751783081) (lf 14027448465) (lf 68726792364093)) (node (node (lf 98966516703378) (lf 2031811) (lf 98966516703378) (lf 98966516703378)) (lf 94905178124558541550665754) (lf 68725987057749) (lf 3522845)) (node (lf 417827) (lf 1144019871287689390) (lf 1013431976446263456) (lf 3195211)) (node (lf 828759099802157192) (lf 1477224662940811272) (lf 139104127590605) (lf 3252619))) (node (node (node (lf 2751602697) (lf 117659019165736) (lf 2751602697) (lf 2751602697)) (lf 1466419) (lf 981902380672499858) (lf 69826438225983)) (node (node (lf 18790662152) (lf 126458199326806) (lf 18790662152) (lf 18790662152)) (lf 35738221977645) (lf 139103053652125) (lf 3260715)) (node (lf 88255274378863047984037892) (lf 869299194036617376) (lf 129757741858980) (lf 3408215)) (node (lf 3288703013) (lf 1679437) (lf 16040714415) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 1695823) (lf 679987)) (node (node (lf 11745239183) (lf 138550545711156) (lf 11745239183) (lf 11745239183)) (lf 101716973625493) (lf 972895731106496662) (lf 3416479)) (node (node (lf 121508719730829) (lf 15772467302) (lf 121508719730829) (lf 121508719730829)) (lf 106115557138589) (lf 140202833862863) (lf 3522871)) (node (lf 6912598055) (lf 125358017388738) (lf 130857387704486) (lf 3342691))) (node (node (node (lf 13221568645) (lf 12886237248) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 16040714383) (lf 8389615707)) (node (node (lf 7674638256168252833928) (lf 14362001475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 136902151184565) (lf 14832853147) (lf 3473689)) (node (lf 12953329821) (lf 8523358271) (lf 193520556818512) (lf 3547567)) (node (lf 10920940892388331929636) (lf 1035941177349128326) (lf 2056427) (lf 3342701))) (node (node (node (lf 13355786375) (lf 1925283) (lf 13355786375) (lf 13355786375)) (lf 11879702673) (lf 15101206673) (lf 14020088513050138345532)) (node (node (lf 5838659603) (lf 17047249022) (lf 5838659603) (lf 5838659603)) (lf 12819325083) (lf 68725987057693) (lf 3211559)) (node (lf 1466531) (lf 1441187619047702576) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 876603) (lf 745549) (lf 9298226494919463764140) (lf 3375485))) (node (node (node (lf 92918464454791) (lf 11275165736) (lf 92918464454791) (lf 92918464454791)) (lf 483379) (lf 1531274456545771588) (lf 1720444884026638398)) (node (node (lf 1270064576834273307) (lf 138552827412566) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 68723839311917) (lf 53332690034775) (lf 3178801)) (node (lf 99517145063557) (lf 581699) (lf 1892455) (lf 3539287)) (node (lf 4094009381) (lf 5436448781) (lf 140203773255855) (lf 98965710602256)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 6375989319) (lf 2056371)) (node (node (lf 927837190414786694) (lf 12885590080) (lf 927837190414786694) (lf 927837190414786694)) (lf 846776247694688404) (lf 15034163414) (lf 3490053)) (node (node (lf 10805797015) (lf 2031723) (lf 10805797015) (lf 10805797015)) (lf 139101174472861) (lf 14967070935) (lf 3178813)) (node (lf 127005338443943) (lf 5839118407) (lf 7047274597) (lf 3457381))) (node (node (node (lf 13221666949) (lf 688163) (lf 13221666949) (lf 13221666949)) (lf 35737416622121) (lf 53331750412305) (lf 17114833147)) (node (node (lf 10403094675) (lf 15301640259) (lf 10403094675) (lf 10403094675)) (lf 136351858458792) (lf 1810525) (lf 3244315)) (node (lf 15101075617) (lf 11732696719620923932718) (lf 123710025179297) (lf 3342663)) (node (lf 101716168335525) (lf 4765294601) (lf 13429720636300764741676) (lf 3309935))) (node (node (node (lf 13355901063) (lf 16912769148) (lf 13355901063) (lf 13355901063)) (lf 106114751766673) (lf 6107603027) (lf 139104127525053)) (node (node (lf 5838659603) (lf 15435874388) (lf 5838659603) (lf 5838659603)) (lf 9224227824150620029082) (lf 105181121531399715726917660) (lf 3408169)) (node (lf 55528357437477) (lf 106115691389105) (lf 55531981545509) (lf 3342673)) (node (lf 1532077) (lf 1695949) (lf 69826438094895) (lf 3473789))) (node (node (node (lf 15944059559941) (lf 139649252048936) (lf 15944059559941) (lf 15944059559941)) (lf 12550824083) (lf 52232641372183) (lf 140204511576254)) (node (node (lf 14698127515) (lf 15033262176) (lf 14698127515) (lf 14698127515)) (lf 68723570810909) (lf 69825498701903) (lf 3326257)) (node (lf 125906229502117) (lf 1630403) (lf 57731273252903) (lf 3211615)) (node (lf 11879686309) (lf 7315628109) (lf 16040730801) (lf 117657408552976)))) (node (node (node (node (lf 872488965) (lf 16644276252) (lf 872488965) (lf 872488965)) (lf 11879702695) (lf 14966989007) (lf 137454121795762)) (node (node (lf 88520417992845) (lf 126456722931776) (lf 88520417992845) (lf 88520417992845)) (lf 3422871575) (lf 6376104027) (lf 3178765)) (node (node (lf 12819030159) (lf 17046683755) (lf 12819030159) (lf 12819030159)) (lf 139100905906333) (lf 17114587351) (lf 3277119)) (node (lf 1384489) (lf 6912794631) (lf 1925227) (lf 3408231))) (node (node (node (lf 1543577607) (lf 15033172003) (lf 1543577607) (lf 1543577607)) (lf 35737416605713) (lf 6510223377) (lf 17114816699)) (node (node (lf 7748434236364146507923) (lf 876611) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094124083) (lf 68725718605909) (lf 3375389)) (node (lf 123708011454609) (lf 140200686117039) (lf 1013431976714764496) (lf 3457353)) (node (lf 6789194545579406164104) (lf 5436383241) (lf 15906676909) (lf 3391859))) (node (node (node (lf 2751537159) (lf 105564391079976) (lf 2751537159) (lf 2751537159)) (lf 12953460905) (lf 6107586579) (lf 1139548160517701820)) (node (node (lf 18790662152) (lf 16912449620) (lf 18790662152) (lf 18790662152)) (lf 68723839311931) (lf 139103053766813) (lf 3522857)) (node (lf 55528894341157) (lf 7121298999747529801888) (lf 13134568226422340206628) (lf 3473749)) (node (lf 1532067) (lf 1794255) (lf 16040911055) (lf 3383707))) (node (node (node (lf 86321394720901) (lf 12080283700) (lf 86321394720901) (lf 86321394720901)) (lf 1387141674136125476) (lf 1540282755446259734) (lf 3187075)) (node (node (lf 981886983818403986) (lf 139653010145376) (lf 981886983818403986) (lf 981886983818403986)) (lf 95509714816837451367415836) (lf 12913288357932669026382) (lf 3473717)) (node (lf 8412490009117514285188) (lf 5704884293) (lf 13208364209916567371814) (lf 3375457)) (node (lf 11611185293) (lf 14832771277) (lf 130857723101360) (lf 15771762704))))) (node (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 15906611405) (lf 1007667)) (node (node (lf 95118293049477) (lf 12080472116) (lf 95118293049477) (lf 95118293049477)) (lf 103916265447603) (lf 118211661586583) (lf 3293443)) (node (node (lf 1279072875734867980) (lf 138553766936676) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 139100906021045) (lf 123710025162959) (lf 3424567)) (node (lf 2751782919) (lf 55531042086981) (lf 127008828350631) (lf 3514795))) (node (node (node (lf 9463472261) (lf 12080021539) (lf 9463472261) (lf 9463472261)) (lf 11745419407) (lf 13893165199) (lf 16711876792)) (node (node (lf 7674566190327676371080) (lf 139650862661696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 170428463366166) (lf 8255135771) (lf 3375385)) (node (lf 999903581619536014) (lf 4362592315) (lf 1585320401457348688) (lf 3473729)) (node (lf 57727649128487) (lf 127007486173319) (lf 1941739) (lf 3178861))) (node (node (node (lf 4765048839) (lf 15436374118) (lf 4765048839) (lf 4765048839)) (lf 11879702697) (lf 15101206733) (lf 1711436586065690716)) (node (node (lf 98966516703364) (lf 16912449603) (lf 98966516703364) (lf 98966516703364)) (lf 12819341499) (lf 53332555767837) (lf 3178789)) (node (lf 811043) (lf 1581121) (lf 1013430876934635680) (lf 3244363)) (node (lf 483373) (lf 1477237857080344584) (lf 139104127590573) (lf 3449251))) (node (node (node (lf 139273) (lf 123156577386536) (lf 139273) (lf 139273)) (lf 434227) (lf 1531274456545771588) (lf 1720444884832075870)) (node (node (lf 2293768) (lf 14362173526) (lf 2293768) (lf 2293768)) (lf 35738221977629) (lf 1135030266232520908) (lf 3309867)) (node (lf 88255274414894044026257412) (lf 869298094524989600) (lf 125909249589412) (lf 3424599)) (node (lf 4094042157) (lf 5436448837) (lf 140203773452495) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 5436465223) (lf 1666398938913718322)) (node (node (lf 13892722831) (lf 139650057355316) (lf 13892722831) (lf 13892722831)) (lf 846777897163571364) (lf 999917878962077846) (lf 3449251)) (node (node (lf 6936696433977169445004) (lf 16644882534) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472885) (lf 15101321423) (lf 3359035)) (node (lf 6912532487) (lf 112163408068740) (lf 127008761233574) (lf 3375461))) (node (node (node (lf 10000375941) (lf 548899) (lf 10000375941) (lf 10000375941)) (lf 16040452239) (lf 8781650092566125265038) (lf 8389615675)) (node (node (lf 1812127763) (lf 14362894422) (lf 1812127763) (lf 1812127763)) (lf 136901614280873) (lf 14698569883) (lf 3490073)) (node (lf 15100813469) (lf 69823350956079) (lf 193520556802128) (lf 3211591)) (node (lf 10920940888539839889416) (lf 1035945575395639430) (lf 1941613) (lf 3211631))) (node (node (node (lf 11208351879) (lf 2031651) (lf 11208351879) (lf 11208351879)) (lf 106114751766697) (lf 1008921229322190992) (lf 1711436585126035516)) (node (node (lf 188423) (lf 14362001492) (lf 188423) (lf 188423)) (lf 16845889723) (lf 68725718556749) (lf 3227943)) (node (lf 1859747) (lf 175926223028284) (lf 15504023779) (lf 3391821)) (node (lf 10994736881380318609442) (lf 745551) (lf 1957999) (lf 3391869))) (node (node (node (lf 92918464454789) (lf 15771959336) (lf 92918464454789) (lf 92918464454789)) (lf 417811) (lf 186923151433796) (lf 14093884496544365527102)) (node (node (lf 1270064576834265106) (lf 139652339056726) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 68723839311901) (lf 69825498701915) (lf 3211569)) (node (lf 125906229469349) (lf 680003) (lf 57731273482279) (lf 3178845)) (node (lf 7315234853) (lf 6241755205) (lf 9372022478413690945710) (lf 105562780467216)))) (node (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (lf 4228243471) (lf 7449731143) (lf 1859795)) (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (lf 846777897163456660) (lf 16644776150) (lf 3514795)) (node (node (lf 12819112087) (lf 2031851) (lf 12819112087) (lf 12819112087)) (lf 103915996946589) (lf 17114587355) (lf 3244349)) (node (lf 127004935774343) (lf 6912860231) (lf 57731273498665) (lf 3506533))) (node (node (node (lf 13221798021) (lf 1335380) (lf 13221798021) (lf 13221798021)) (lf 35737416622097) (lf 6510223437) (lf 16980599003)) (node (node (lf 10403111059) (lf 15302418532) (lf 10403111059) (lf 10403111059)) (lf 136352328261800) (lf 53332555817045) (lf 3277083)) (node (lf 106113677893777) (lf 12953575611) (lf 123709890961617) (lf 3375433)) (node (lf 101716705222823) (lf 5436399625) (lf 13429788191944845393964) (lf 3342703))) (node (node (node (lf 13356032135) (lf 17046683683) (lf 13356032135) (lf 13356032135)) (lf 12953460909) (lf 5704933395) (lf 139105000063196)) (node (node (lf 5838659591) (lf 876628) (lf 5838659591) (lf 5838659591)) (lf 1548349) (lf 105181121517887267174711324) (lf 3424553)) (node (lf 29139809902597) (lf 106115691389089) (lf 59930430971941) (lf 3375445)) (node (lf 1925293) (lf 1679555) (lf 13503516619794991923246) (lf 3506557))) (node (node (node (lf 42333143965709) (lf 105565196386356) (lf 42333143965709) (lf 42333143965709)) (lf 837768498751226002) (lf 1540282755446358086) (lf 140203706269886)) (node (node (lf 120407060603027) (lf 15772418144) (lf 120407060603027) (lf 120407060603027)) (lf 68723570745373) (lf 69825364451415) (lf 3375413)) (node (lf 125906229436549) (lf 1728707) (lf 61029808365607) (lf 3277151)) (node (lf 12685025453) (lf 7315496973) (lf 15973843152) (lf 123154966773776)))) (node (node (node (node (lf 2483101701) (lf 138548935098396) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 16040730831) (lf 2040024)) (node (node (lf 114908697059469) (lf 12885778496) (lf 114908697059469) (lf 114908697059469)) (lf 4228177943) (lf 6241869851) (lf 3244301)) (node (node (lf 855771900466610318) (lf 17047576702) (lf 855771900466610318) (lf 855771900466610318)) (lf 7084401006900703232156) (lf 17114587343) (lf 3350935)) (node (lf 26940786663461) (lf 56630687883271) (lf 893035) (lf 3424615))) (node (node (node (lf 2617319431) (lf 15033720928) (lf 2617319431) (lf 2617319431)) (lf 35737416572945) (lf 12396644407632502292496) (lf 16846119099)) (node (node (lf 99516339626131) (lf 1925187) (lf 99516339626131) (lf 99516339626131)) (lf 8254890043) (lf 51133398294557) (lf 3391773)) (node (lf 1335331) (lf 17114341567) (lf 8302034753247350751392) (lf 3490121)) (node (lf 828759099802173604) (lf 7046995977) (lf 16980484301) (lf 3473779))) (node (node (node (lf 73735) (lf 11274838056) (lf 73735) (lf 73735)) (lf 11879653521) (lf 14698602707) (lf 139104060407996)) (node (node (lf 18790662152) (lf 17046683732) (lf 18790662152) (lf 18790662152)) (lf 33539064504349) (lf 139103322218701) (lf 3162411)) (node (lf 55528894275589) (lf 869299194305118384) (lf 13134550210374361710628) (lf 3490133)) (node (lf 1925307) (lf 1925327) (lf 16040911023) (lf 3408255))) (node (node (node (lf 95117487743109) (lf 117659824472116) (lf 95117487743109) (lf 95117487743109)) (lf 1387141674136125476) (lf 122610110882003) (lf 3195139)) (node (node (lf 1286173) (lf 126459138850916) (lf 1286173) (lf 1286173)) (lf 106115557187765) (lf 12913288357382577635406) (lf 3506485)) (node (lf 8412526040113556504708) (lf 6778626117) (lf 108202919607636519910162470) (lf 3408225)) (node (lf 15906218149) (lf 15906513101) (lf 15973613744) (lf 16644177936))))) (node (node (node (node (node (lf 1204357) (lf 98966515908636) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 14832738445) (lf 811091)) (node (node (lf 918828892453707908) (lf 15772057652) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716973740197) (lf 999917878962176198) (lf 3326211)) (node (node (lf 121506572230797) (lf 139653278580836) (lf 121506572230797) (lf 121506572230797)) (lf 139100906021021) (lf 140202833862871) (lf 3473719)) (node (lf 6912548903) (lf 55531042021381) (lf 131407143297191) (lf 3539297))) (node (node (node (lf 10000343173) (lf 12080930868) (lf 10000343173) (lf 10000343173)) (lf 16040452263) (lf 16040845519) (lf 2056315)) (node (node (lf 7674638256168252850316) (lf 688195) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1396149972701069334) (lf 14967087323) (lf 3408153)) (node (lf 999903581216882830) (lf 69823350956091) (lf 193520556818524) (lf 3506497)) (node (lf 26940786647049) (lf 127008023044231) (lf 1958123) (lf 3244397))) (node (node (node (lf 10134560903) (lf 1925155) (lf 10134560903) (lf 10134560903)) (lf 106114751783057) (lf 123709085556881) (lf 1711436586065690684)) (node (node (lf 1237015) (lf 16913031292) (lf 1237015) (lf 1237015)) (lf 16845873339) (lf 68725987057741) (lf 3227941)) (node (lf 1351843) (lf 35738356260913) (lf 1859683) (lf 3260747)) (node (lf 876589) (lf 1477237857751449608) (lf 130307497500845) (lf 3187075))) (node (node (node (lf 2751602697) (lf 125355600674856) (lf 2751602697) (lf 2751602697)) (lf 3959857203) (lf 186923151433810) (lf 1720444884832075838)) (node (node (lf 1269787) (lf 15772336214) (lf 1269787) (lf 1269787)) (lf 68723839311925) (lf 1008927827197264028) (lf 3326251)) (node (lf 99517413531813) (lf 1597507) (lf 1062975421309026468) (lf 3473751)) (node (lf 3288702989) (lf 6241787981) (lf 140203773452463) (lf 85771570872336)))) (node (node (node (node (lf 1335431) (lf 10469670940) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 6376005711) (lf 2056419)) (node (node (lf 11745222791) (lf 12885450816) (lf 11745222791) (lf 11745222791)) (lf 846777897163571348) (lf 999917328870719638) (lf 3457285)) (node (node (lf 8117414157133615939732) (lf 138553901154406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557073053) (lf 17114603743) (lf 3391803)) (node (lf 88859811084653856798556166) (lf 125357547602052) (lf 130857387475110) (lf 3391845))) (node (node (node (lf 13221601413) (lf 1335363) (lf 13221601413) (lf 13221601413)) (lf 8781505959783715618958) (lf 1712209) (lf 8523833435)) (node (node (lf 10109185075051814371347) (lf 15033172035) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 136902151184553) (lf 16846119067) (lf 3522841)) (node (lf 12953329809) (lf 8523341883) (lf 123710025212121) (lf 3227975)) (node (lf 10920940892388331929608) (lf 5436399685) (lf 68726792429645) (lf 3244399))) (node (node (node (lf 13355835527) (lf 2031779) (lf 13355835527) (lf 13355835527)) (lf 97318390276241) (lf 1728595) (lf 139105067180253)) (node (node (lf 5838659591) (lf 15033172052) (lf 5838659591) (lf 5838659591)) (lf 12550824091) (lf 51132995575837) (lf 3309863)) (node (lf 1351717) (lf 175926223028272) (lf 8634112179769926238370) (lf 3178833)) (node (lf 1433773) (lf 876623) (lf 69826438291535) (lf 3416479))) (node (node (node (lf 79174032212100) (lf 16644374568) (lf 79174032212100) (lf 79174032212100)) (lf 12550840499) (lf 1761367) (lf 140204511707358)) (node (node (lf 10537361555) (lf 125359358771296) (lf 10537361555) (lf 10537361555)) (lf 33538661785629) (lf 53332690001999) (lf 3244337)) (node (lf 125905424130181) (lf 811075) (lf 61029942616135) (lf 3277149)) (node (lf 7315365933) (lf 7315497029) (lf 16040960209) (lf 9664225296)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 7449862223) (lf 1859763)) (node (node (lf 44531361882121) (lf 123158187999296) (lf 44531361882121) (lf 44531361882121)) (lf 4228276263) (lf 16644833497) (lf 3547567)) (node (node (lf 12819062935) (lf 16912449643) (lf 12819062935) (lf 12819062935)) (lf 139100905971885) (lf 140202699579599) (lf 3277117)) (node (lf 783718705347707014) (lf 6912925767) (lf 7047274537) (lf 3539301))) (node (node (node (lf 7231862348606289805445) (lf 14362001443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416605737) (lf 5436448785) (lf 16980598971)) (node (node (lf 12013756563) (lf 15435874371) (lf 12013756563) (lf 12013756563)) (lf 1531963) (lf 68725987057755) (lf 3293467)) (node (lf 123705863938193) (lf 140200686117051) (lf 123709890961569) (lf 3408201)) (node (lf 101716168335497) (lf 7047012361) (lf 16980484325) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 17046986878) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686289) (lf 6107619411) (lf 139105000063164)) (node (node (lf 14429642899) (lf 1925204) (lf 14429642899) (lf 14429642899)) (lf 35738222026805) (lf 139103322218715) (lf 3457321)) (node (lf 55528894308389) (lf 106115557171377) (lf 59930162274341) (lf 3391829)) (node (lf 1532079) (lf 1925325) (lf 13503584176538449985582) (lf 3539325))) (node (node (node (lf 9887797121270329483268) (lf 12080144436) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1482805) (lf 1540282755446358038) (lf 1148555359906676926)) (node (node (lf 14698111123) (lf 16644833376) (lf 14698111123) (lf 14698111123)) (lf 95507501207548606221221916) (lf 69825364418639) (lf 3391797)) (node (lf 6641602578041397330052) (lf 1859779) (lf 61029808136231) (lf 3293535)) (node (lf 15906250925) (lf 100344827939109294114897932) (lf 15973843120) (lf 125353990062096)))) (node (node (node (node (lf 4630585349) (lf 139648446742556) (lf 4630585349) (lf 4630585349)) (lf 11879702671) (lf 14027448463) (lf 2039992)) (node (node (lf 114908697043081) (lf 15772155968) (lf 114908697043081) (lf 114908697043081)) (lf 170428463464486) (lf 6376087635) (lf 3293453)) (node (node (lf 999887088542466190) (lf 16913465468) (lf 999887088542466190) (lf 999887088542466190)) (lf 9298023808194401697948) (lf 1843297) (lf 3375425)) (node (lf 22542605918217) (lf 98531217821735768159698950) (lf 909419) (lf 3457383))) (node (node (node (lf 4764803079) (lf 15301640227) (lf 4764803079) (lf 4764803079)) (lf 11215841098488869093392) (lf 15101206735) (lf 9372081034554964132026)) (node (node (lf 99516339626117) (lf 1597547) (lf 99516339626117) (lf 99516339626117)) (lf 4228341787) (lf 68725718605853) (lf 3440925)) (node (lf 303139) (lf 17114325179) (lf 1013431976714764448) (lf 3539273)) (node (lf 792726454291169416) (lf 7047094281) (lf 16980484269) (lf 3506547))) (node (node (node (lf 2751537157) (lf 13087604776) (lf 2751537157) (lf 2751537157)) (lf 12953460881) (lf 14430134419) (lf 2089087)) (node (node (lf 2293782) (lf 123159664394326) (lf 2293782) (lf 2293782)) (lf 68723570860085) (lf 123709890863261) (lf 3195179)) (node (lf 88253503491431971867082756) (lf 869299194305118368) (lf 13134568226422339960868) (lf 3539285)) (node (lf 1053944579064430754) (lf 1794243) (lf 17114718415) (lf 3441023))) (node (node (node (lf 95118293082253) (lf 123157382692916) (lf 95118293082253) (lf 95118293082253)) (lf 169328817643570) (lf 119311441748167) (lf 3227907)) (node (node (lf 1279055281468424204) (lf 15301697636) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 106115557187741) (lf 123710025195735) (lf 3522869)) (node (lf 1368103) (lf 6778691653) (lf 13208337187768711561254) (lf 3440993)) (node (lf 12684992653) (lf 14832738501) (lf 15839396016) (lf 138548129792016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfa492c39708e9 0x149c493c6a90f8a 0x5c418a82949253 0x5ac14a492b817e) (w 0x18a4334492d817e 0x24c62288476925f 0x24ce322860308c9 0xcde19b833b03bd)) (q (w 0x10b219dc6030cd1 0x884286812500a6 0x1f3c3c74221843a 0x1a643b0847a926b) (w 0x99413f49378d4a 0x24ee3ed87609273 0x1f6c380493d8e6a 0xa844a0c6a5127f))) (q (q (w 0x1f324a1c26501be 0x251e3be89458f9e 0x252602d805f0005 0x7341988181053d) (w 0x1a0436286e102c6 0xc33c867f0cf6 0x253606880de9297 0x1a924a7c6110cdd)) (q (w 0x38c23b89519276 0x1814150495380ca 0x1f7c38489558cd2 0x1d943b4868d0d2a) (w 0x2566305847692af 0x19524adc2650541 0x1144233495d8c66 0x25863ed87d892bf)))) (q (q (q (w 0xb9413f49638f96 0x6624b3c60b12cb 0x257444649698446 0x16dc440496b9116) (w 0x16dc468496d9116 0xce40ef496f91b6 0x1f3c35e4335866a 0x25c631986588d7b)) (q (w 0x25ce3b087db0ea9 0x25d647b81331141 0x25de37c87c50d7d 0x1c8213dc27b020a) (w 0x1f243a149798f9e 0x25f63ed877a92f7 0x2606295897f8fb2 0x18324c1c97308d1))) (q (q (w 0x77a3dcc6990f72 0x1f1437c49858682 0x262619e8672930f 0x1edc3b3498b8a36) (w 0x24fc37a498d8f3e 0x2646303855c931f 0x1df44c9c7cf0ead 0x265e2db8560932b)) (q (w 0x1e0a4bec97d0ec1 0x266e39389998f0a 0xd244cec9790ded 0x14a64cc8528933f) (w 0xb0625282c101d9 0x129634586f70501 0x1afc4d0c7c50eb1 0x1df2235c10508d6))))) (q (q (q (q (w 0x18cc32b49a38f9e 0x5b448081de934b 0x19a24d3c14702ce 0x1f6c38f49a98656) (w 0x26b649f871e9357 0x26be250849d0a49 0x77a24ec49d01d1 0x84414f49b1849a)) (q (w 0x96c1b24211842a 0x26ce380829e842b 0x19724dac2650501 0x184c32b49b78b6e) (w 0x26ee4d6834e9373 0x1d22360c6950d81 0x7341e886e50ef2 0x169c2f081de937b))) (q (q (w 0x2706138828e937f 0x19624e1c25b06b9 0xb5432c49c5861a 0x1b9a4e4c4b3138f) (w 0x1962373c1cd0d12 0x266c1a749cb8632 0x7cc0ef49cd8a56 0x27463e786f6939f)) (q (w 0x230e42788c3002d 0x138c4e9c5bd0cb9 0x1d743c286fc93ab 0x11a44ecc28113af) (w 0x1e4c3db875a93b7 0x277e2ae846913bb 0x1f624f0c9950a59 0x278423649ab9356)))) (q (q (q (w 0x278e3c2875c93c3 0x19724f2c2ad0c3d 0x1f6c3cc49e78b5a 0x27ae317866893d3) (w 0x12c24f6c5b70be9 0x137429d49ef8c6a 0x27ce259865893e3 0x11a24fac4db07c1)) (q (w 0x1b940e649f78c16 0x27e627089ca8dcb 0x12c24fdc0f3023d 0x11da07ac46101ea) (w 0x132c08249fd8676 0x65c0eb827493ff 0x28060a482af0556 0xa8a4d6c9ad0699))) (q (q (w 0x1f42501c6990e02 0x192413f8a05930e 0x1f42503c4cb05e6 0x28143244a098f8a) (w 0x283626586489417 0x192414f893f0f95 0xa7a507c6290656 0x26b414f4a118656)) (q (w 0x25e43e649ad8656 0x1b4a509c34d12f3 0x285e37b8a158f9e 0x286636a87c50e45) (w 0x9fa50dc63d0c35 0x25ec3d64a1d8c16 0x1d9250fc5d507a2 0x28863ef87658f8a)))))) (q (q (q (q (q (w 0x1dfc39cc7c50e71 0x14ac512c3c71447 0x28a60da85fc944f 0x1c12515c6330cdd) (w 0x28b63ef87058f8a 0x17f2517c669053e 0x1f0c33f4a318436 0x28d600186e11467)) (q (w 0x1b5251bc31703bd 0xc1451b46d58f8a 0xc5198744946f 0xb4431f4a3387a2) (w 0x28e6138861b0176 0x14b44a3c9470c91 0x28f6132827c9477 0x11d251fc2d50c8d))) (q (q (w 0x1f3c39b4a4189e2 0x136c2584a438eae 0xcac1a74a4581e6 0x29262e18562948f) (w 0x77a525c265053d 0x27d2526c3070636 0x25fc33449f589c6 0x47c1658342949f)) (q (w 0x1a243434a51824a 0x1a2630385588d0f 0x1a2c3ab878f08ca 0x77a52ac73714a7) (w 0x12bc31f4a5783f2 0x12143118a010c36 0x48c09280b50906 0x1e143b440b580aa)))) (q (q (q (w 0xac2311c709090b 0x2f44e04a59850e 0x296e31386689383 0x186a52ec32b1495) (w 0x13142334a5f8c6a 0xf842e481de94c3 0x197432c86350c6e 0x17da2e4c9f5149a)) (q (w 0x10bc2fe49f58b5a 0x2996314864894c7 0x1bda533c12b0169 0xd324d1c52d1346) (w 0x29ae2938a699336 0xea2536c37f1131 0x16e42b04a6f86e6 0x29ce16a836094e3))) (q (q (w 0x124a53ac45108e9 0x29de28f861d0902 0xd3253cca130c91 0xf824cec27f133a) (w 0x17f42fb84190b82 0x77c0da8a7b86e6 0x18ec111861f032e 0x19bc33a85ab0c72)) (q (w 0x161c02a814914ee 0x251e4a3852694ef 0x29f62fe81f70be9 0x187253fc4810cdd) (w 0x2a0e33a8a818902 0x2a162fa8a7d0b95 0xea2543ca7b03bd 0x6d40cb4a898842))))) (q (q (q (q (w 0x19d2546c21b1517 0x18ec0ef4a899512 0x2a464bc8646951f 0x2a2e0a48a8b0bf9) (w 0x2a4e13282e71359 0xa8a518ca311515 0x99423d8a8b8c46 0x10642fe4a9581a2)) (q (w 0x86c1d4c3a9152f 0x1540a48373032e 0x2a6e1b983a89533 0x2a763f781291015) (w 0x1cf254cc5871531 0xf1c36c8a9f8f0a 0x2a640da8a9a9543 0x224a54cc58700aa))) (q (q (w 0xab4157887b1526 0x98c4d64aa382fe 0x12bc407861b05da 0x113409281270252) (w 0x17f42fb83fd07c2 0x65c11282230436 0x235c0bf81490a3e 0x2a9e35380e4954b)) (q (w 0x2aae3e68aa98d16 0x394357c6970d5d 0x1a3435480e4955b 0xdcc5524aaf8e46) (w 0x2a8c2c2858700aa 0x281c533880e954b 0x75c112822304ca 0x224c155819710f6)))) (q (q (q (w 0x23743148aa3154a 0x11fc240848311ae 0x52430e8a990742 0x29dc320858500aa) (w 0xd8c18783349533 0x38a551c12b06ca 0x2a840d64aa5818e 0x2a6430f4aa18b32)) (q (w 0x2ac61bf84649533 0x17f43be842f0a59 0x18a432287cd0d16 0xab40da888d13ea) (w 0x2ace26185870c3e 0x11b455ac9a10fa1 0x15942d683790c8a 0xdfc2364ab78ac6))) (q (q (w 0x1f4434687591573 0x27d43224abb8986 0x2a4c55b88991576 0x16142c3817f0c52) (w 0x180c2334a938986 0x1f443ae8abb8c92 0x1be437e868d0d2a 0xb9c55fc939157b)) (q (w 0x130c54988a51583 0x6d40d982af1566 0x19fc0014a938c3e 0x1a644d94ab38d02) (w 0x55c55b89069367 0xa0c3028ac3829e 0x130c1738abd04fe 0x1a343ac8466958b))))))) (q (q (q (q (q (q (w 0x192413f87d10c16 0x18c4004ac7957a 0x17dc118825f0352 0x1b4c3e886450b5a) (w 0x1d5c3ac868b0d1a 0x2b1c305827908ce 0xdfc2b089068353 0x191423685ad06f2)) (q (w 0x1a3434a87d10eba 0x2b0c14086f90dfa 0x280430d41a98352 0xe34249800708fe) (w 0x159430e861f0802 0x53c0ab89070ac6 0x1d7434a86fd0502 0x180c302862708ce))) (q (q (w 0xf0a13cc05506e6 0x6a237cc46d1486 0x21cc56288a504f2 0x16142c3817f0a3e) (w 0x2a6453b8a930986 0x119c4b98a408353 0x28543ab427988a2 0xdfc2cc846d035a)) (q (w 0x16b455586448ebb 0x65a50ac21b0bee 0x1d7444c4ac38292 0x52450a8196958b) (w 0x18a42c3805500d2 0x29dc54981a90986 0x86c1b04a159532 0x24a40724ac98446)))) (q (q (q (w 0x2b2e21785f49253 0x16b42aa8acd8782 0x1a3439b87d10c8a 0x11b43ab87590d16) (w 0x53c55b886706fe 0x8941118a668aab 0x216c402819703ae 0x120456382e705e6)) (q (w 0x285443688630c3a 0xe440d4862904f2 0x19042c280550292 0x29dc54c8a930986) (w 0x18fc25780ba8353 0xa2c0ba861b002e 0x1a360ec81d7050e 0x186c31f84af024d))) (q (q (w 0xac40bb80071402 0x76411282230d1a 0x5240cb81cf03ae 0x1204241861f0c82) (w 0x2adc30e849308fe 0x161402a851f06e6 0x29dc54c8a930986 0xff42e544af8c52)) (q (w 0x86c3acc5f70bfa 0x65c0e781d9142b 0x161c02a8149095e 0x29dc54c8a930c82) (w 0xde421786f8895f 0x86c34685650bfa 0x120c3ae8197120e 0x187430f849308fe))))) (q (q (q (q (w 0x12bc439888d00d2 0x52428f839106e6 0x16142c3805502fe 0x2a6454984c30c82) (w 0x3920d4c1a914ee 0x1a3643984af80d2 0x1a9c3468629156d 0xde423687570d16)) (q (w 0xf123aec4c30aca 0x1a45534a678b32 0x65c0e78a14958f 0x155250ac1491202) (w 0x1a9c563868d0c52 0xdfc23687570d16 0x6a40a7875d142a 0x16142c380550722))) (q (q (w 0x2a6454984c30c82 0x27d42ac41a994ee 0x11940d786070462 0x1a543ab878f0db2) (w 0x155639b873d0d16 0x482346c3791265 0xfe41c6469581e2 0x1e3e06382a48ebb)) (q (w 0x286a3aec0350eb9 0x1a453349f588ba 0x299e1bf8880942b 0x19f253bc0c701bd) (w 0x175400187ad0f92 0x50c06684f30b3e 0xa7c15289a90cce 0x2a4e1f786448f5b)))) (q (q (q (w 0x1b6a54cc42f0bf1 0x1a5c38546db8d2e 0x2b460c981de959f 0x26d437fc6970dfd) (w 0x73256ac75f15a7 0x16b43224a35946a 0x2b66511852c95af 0x73255ecabd04fd)) (q (w 0x182414f46e18dc2 0x2b7655a846695b7 0x77a3a2c74507a1 0xc0c0ef4adf85fa) (w 0x180c3244ae1862a 0x1d5c3e6846515c7 0x288c1e047cd8d16 0xdfc4f04ae58a5a))) (q (q (w 0x1872574c90515cf 0x2ba253fc63314fe 0x65c0da8a7f14c6 0x52430f8a830446) (w 0x10bc5184ae980aa 0x2ba4483861f15ce 0x1aac0724ae780aa 0xf14348c73b0d22)) (q (w 0x64c43980690b32 0x241c40f837f0b92 0xe441b98923123a 0x12c2574c4c50292) (w 0x2bae31c851501e6 0x6d43ac8a7b08ba 0x88c48c881d032e 0x2ba430f8a8314fe)))))) (q (q (q (q (q (w 0xe842c380550292 0x161c57384c50966 0x77c2e3856295cf 0x18e431d81b307c2) (w 0x1204111866f032e 0xdcc30e861f1506 0x246449180550292 0x171e1d085850b0e)) (q (w 0x1a9a574c5b70ac5 0x158237bc6f70f9e 0x2ba451885b70eba 0xdcc57385c70c3e) (w 0x171e2c2858700aa 0x197414481f902ed 0x158401a838d07fe 0x29660d98a588ebb))) (q (q (w 0x157c573c9350e6d 0x2bbe2e1875c95db 0x5e2578c3fb0be9 0x1974579c28903f2) (w 0xf8457785bd15e2 0x296430d86350b56 0x6cc0a48373068a 0x1a45624aef8c3e)) (q (w 0x73c0cb4ac590b6 0x6cc0a482ab02f2 0x19742598ac502f3 0x5fc0a4875d15e6) (w 0xf123aec1b3029e 0x216c034859915da 0x53c0bc889914da 0x1c50041798366)))) (q (q (q (w 0x186c1438a5902ee 0x5e42e183e10c6a 0x1d742d285ad03fa 0x5241c8837315de) (w 0x11fc30f81b300aa 0xe842c285870c3a 0x6ce4fb828082f3 0xda3aec9350da5)) (q (w 0x30c09381210136 0x186c13982c9002e 0xf840ef863501f2 0x11342df85b70716) (w 0x6dc51885f707fa 0x1204241847f036a 0x227c30e861f0b92 0x1540a4851f06e6))) (q (q (w 0x184c4f9852c806f 0x2a1a07cca630137 0x186c2d586350c6e 0x8c407c861d08fe) (w 0x1a6438f877b069e 0x26b450882d50e02 0x52401b832b04ca 0x171c0c9817902fe)) (q (w 0x161c2c283a10352 0x16dc53389e0806f 0x201c2fb842f098a 0x187c2e481b51462) (w 0x5241b98037110e 0x64c1d0858700aa 0x3e6157861e806f 0xde07c89e5006d))))) (q (q (q (q (w 0x5e619589bb1421 0x1aac0dbc7b70e75 0x2de05b82748717 0x26a239dc07f0409) (w 0x1f6450889bb8c0a 0x280634c89f38e02 0xd3a52cc52b0ef6 0x1943f44a638e46)) (q (w 0x249c2964a8780d2 0x158a576c0e5158b 0xde42344aef8b8a 0x1a5c3c34af18aca) (w 0x284416a870b0136 0x49a04dc263135a 0x187234bc2ab016e 0x75c34b470b88fe))) (q (q (w 0x5240cb8223044a 0x29b437c469780aa 0x26c42d4af38136 0x19642598af300d2) (w 0x186c34b82b1050a 0x16f42db83e10c6a 0x120c51885f7085e 0x5fc1c883730902)) (q (w 0x86c0ec83a10b0e 0x187c02a8149032e 0x16140d485c7006e 0xa163028668806f) (w 0x250407146979422 0x1c2c01b861c95e7 0x3dc0598a38806f 0x49c00c801708be)))) (q (q (q (w 0x81c11282230f5a 0x9b4302865f0292 0x5fc15280c71422 0x264c35340f78656) (w 0xa3d6c4690e17 0x47a33cc67b0cf2 0x44404e861d0906 0x131440e812901e6)) (q (w 0x11341f084e90966 0x10bc1fe8a590a5a 0x8c416a85f70bfa 0x1c7c3bd834f069a) (w 0xcac48c851f06e6 0x279407b8196813b 0x27cc52584e91116 0x27434c87010fb2))) (q (q (w 0x5242b583730656 0x16142c3805502fe 0x171c46289190742 0x113409780b4813b) (w 0x17dc2fe87590b72 0x75c11282230436 0x12041578197039e 0x52428f861d0c3e)) (q (w 0xe842c2858700aa 0x228c48c85c70cbe 0xde0d48037013a 0x276345875708cd) (w 0x1a6405ac6a501bd 0x34423c80f78ec2 0x19ee35280e28b8f 0x1bd2345c7610d32)))))))) (q (q (q (q (q (q (q (w 0x1edc36b46999276 0x171a380c6ab0daf 0x2a2c23c476188a2 0x28e6068826513e7) (w 0x2bd63eb86ff0501 0x37a547c5ab151d 0x119a57bc4670e16 0x50c1404af98e16)) (q (w 0x3340714afb827e 0x1a0433f89490006 0x1a063e286a88cff 0x252606f86a98e46) (w 0x19c257ec45115ed 0x5245464aff8c66 0x2c06249861c951b 0xa9201bc51f006e))) (q (q (w 0x259c5304b038646 0xc4c0958ac8960b 0xf8404d8a5e960f 0x17f42fb85bd085e) (w 0x2a5c537847f11ba 0x161c02a817f06e6 0x224c30e80370b0a 0x764111821b15fe)) (q (w 0xa0204dc0370b0e 0x2a5e07285858dee 0x2b0a584c06101c9 0xb944074b0b80aa) (w 0x23742e48265135a 0x29fc46b889310f6 0xab40da8a9b0742 0x1540bf814906e6)))) (q (q (q (w 0x26c30f80370b0e 0x1540a4809b032e 0x25bc0ab8aa08137 0x1a451885f7085e) (w 0xaac546886110f6 0xe4430f809b01f2 0xdc2c3805502fe 0x182c151409b8c82)) (q (w 0x1a407145c988f2 0x18a41958a7894ff 0x6a60d488da9537 0x2a860ab85990359) (w 0xde04d80370351 0x192204dc07f014d 0x1ac20d4c27f0c0a 0xe2c07146b18f8e))) (q (q (w 0x2c360348aa08717 0x1e1a587c33f0ced 0x1bf40d44b11955a 0x266c29641a98faa) (w 0x2c4e3ed86d09337 0x47a55ec2f31579 0xb3c30d40b38166 0x1e0c29642d185a2)) (q (w 0x1dca3c1c7850876 0x13f44bdc3d112f6 0x2c3e31d8b0e89fb 0xd4258ac2250125) (w 0x188c23c4b17847a 0x2b7a153c2a70c47 0x74c1904adf8612 0x2a0c544431f863e))))) (q (q (q (q (w 0xdcc0a481970446 0x114451c432180aa 0x18e453d8a8e9473 0x2a260a48a838b56) (w 0x19ba4c7c98f04fd 0x64c5448b198a1e 0x1542c38a8d0642 0x237c54a887e9637)) (q (w 0x2a2433784e91636 0x154546839102fe 0xdc190819313ca 0x2a0c3374a898b0e) (w 0x64c54481490a36 0x161c02a8a8d0642 0x28e446e43218c3e 0xe4430e849111da))) (q (q (w 0x86c24883a89473 0x22344f281970c3a 0x23ec1b981491472 0xdc190817f00aa) (w 0x2aa43ab41978b0e 0xea620085628643 0x2ad423247578aca 0xd4251cc37f0c9a)) (q (w 0xbb41a849499292 0x2a262688abc9507 0x17da54ac7db0f19 0x392554c5fd07fa) (w 0xe842494abd8e02 0x2c7603481ae9637 0x2c7e23c86070af1 0x1882590c4d112bd)))) (q (q (q (w 0x7cc1464b238922 0x2c960fb86570c26 0x2a2593c24906c5 0x13442334b298116) (w 0x1f6654a87d89657 0x1f7a54ac70b01b9 0x15342c64b2d8f8a 0x2cc62f381de965f)) (q (w 0xf22599c7370791 0x28243c84a439486 0x282628284868f23 0x2cd622e84ff090d) (w 0x2cde498897308cd 0xbfe17f830f03bd 0xd9259cc50f0ce5 0x2be406e4b3b84aa))) (q (q (w 0x2cfe5368468967b 0x2b762688add0c91 0x74c137817b0519 0x2d0e09c83649683) (w 0x26f25a2cae70789 0xf125a3c5cf0ba2 0x25cc23c4b49927a 0x25ce228839712be)) (q (w 0x18243c287a10afd 0xa9e23c82a70ed2 0x1e523b4c3091675 0x27742ac4b3b8f0a) (w 0x2cb6596879c9697 0xd7c1b282550669 0x1e7e3db879e969b 0x2d3e2288a6708d1)))))) (q (q (q (q (q (w 0x150a5a8c5090a85 0x15125a9c43f0a0a 0x2d5e2228b5589be 0x2d6627f84d90a7d) (w 0x192a3cccb130f31 0x1e4a589c55f0f22 0x86c1b147938f6e 0xd94129833496b7)) (q (w 0xe442c64b5d86be 0x3c41694b5f82fe 0x2d862db865685a7 0x273a5b1c9b90519) (w 0x12c2c649cf843a 0xa5413789ce96cb 0xf1a4e7c365051e 0x159239ec7850e7a))) (q (q (w 0x2ad43224b678056 0x2dae307867096d3 0xa32593c337164d 0x17643374b6d8c2e) (w 0x1a1e343800296df 0xd7a033c0670791 0x15ea5b8c2d50646 0x5d41484b738f36)) (q (w 0x2dde2a4857a96eb 0x1ca25bcc5b70acd 0x112c05547298e56 0xe5c2a4857e96f7) (w 0x2dfe046842c96fb 0x1ab25c0ca8f0ce1 0x1340514b3b9676 0xcd41b14b838092)))) (q (q (q (w 0x1f143ce4b858266 0xc4418081de8f3b 0x2e1e2a685888f8b 0x199a59bc451166d) (w 0x17845474b898c52 0x26145c5c6750ce6 0x159a4c2c5d9161e 0xcfc3394b8d8c1e)) (q (w 0x195a5c7ca8f03be 0xa3c4e786130b4a 0x24124e7c30d06be 0x13458a4b9186fe) (w 0x9d60a58274962b 0x17b231fc5ab0c7d 0xdcc1d545ed8b4e 0x153e1bb854e8757))) (q (q (w 0xe32231c37508c5 0xdc41c7438d86e2 0x6660a48198871f 0x172a1d6c3730759) (w 0x51c0bd45cb8b4a 0x5de0a3817682f7 0x25a20bec14702f9 0xb3c05b49698292)) (q (w 0xb3e2ce85b4816f 0x63a2d9c59d0b65 0xdac1cf418f8282 0x57e09f815e873f) (w 0x17522dac59f0bad 0x16842a545d58b3e 0x58e09f81628a97 0x5820b2c13f02c9))))) (q (q (q (q (w 0x164c5be4161827e 0x2c9618b8b248baf 0x2d0253dc1d514f5 0x4bc5ae4b4183b6) (w 0x2d1e2cf8b4696bb 0x252a10fc21f0441 0x1a140014221827e 0x19f633e80028d0b)) (q (w 0x8a001c6830005 0x1a3c01146838d26 0x2be35180ae8047 0x732347c6dd0399) (w 0x1b8c0e646938dbe 0x8663748218839b 0xb0a351c70d0585 0x1c4416146dd8e1e))) (q (q (w 0x1b7e3a083d08587 0xf42371c74307a1 0x1d241e846e98e8e 0xf463a583d08e1b) (w 0x152a1fbc74d07ed 0x1e2c2a5470f8f12 0x1c463dd860c8a97 0x18323a0c7c10c19)) (q (w 0x1ef430647438f7e 0x2be3ed80ae8c1b 0x1b72351c7db0d45 0x1f3c1fb46dd8f9e) (w 0x1c463e7871087ef 0x862011c7b70045 0x1e1435642198f6e 0x1a0e3c286828d5b)))) (q (q (q (w 0x1a3a361c72b0d85 0x1f1c36f468f8f8e 0x19f63e4867c8dbf 0x1b8a349c7c90d25) (w 0x1f0c36346e38f92 0x1b363e186cc8d8f 0x1c3a395c7c30e5d 0x1ec4001470f8f86)) (q (w 0x7363d881cc8007 0x1a7a374c7b10dd1 0x1de435b469f8ef2 0x1cbe3bc87308d6f) (w 0x1a12398c7790eed 0x1de438646858ef2 0x1ae638e86b88e1b 0x1bca350c71d0d41))) (q (q (w 0xf6400b46f38e3a 0xdd61ba801687b3 0x5a1b8c371002d 0xd9c00b471d917e) (w 0xdce1b9801686cf 0x5a1bbc377002d 0xf7c00b43d587aa 0x1d1e42f801687bf)) (q (w 0x5a3a4c8b5002d 0x224400b474b9152 0x1dde46380168e9b 0x5a3bcc8cb002d) (w 0x22e400b4785915a 0x1e2e45880168f13 0x5a3d8c879002d 0x541f04017901a))))))) (q (q (q (q (q (q (w 0x1ede41883e0802b 0xf82005c00b07c1 0x212c3db40118022 0x153e0a6854e87c3) (w 0x1c7205bc14b016d 0x20bc1b3471d9092 0xdde0a6837686cf 0x1c3a2a5c1450a95)) (q (w 0x208c3a3470f828a 0x1d2642087488e8f 0x1d323a5c8350e95 0x214c3bb474d9056) (w 0x1de642b87788eef 0x1e223c2c8390f09 0x20f43c54789908a 0x1ec641387b08f17))) (q (q (w 0x28d200bc803002d 0x230a3dbc26904ce 0x24540058011002a 0x1f9456782a08f77) (w 0x18dc128831c8f7b 0x16dc32e86550bfe 0x1f061cb88828f7f 0x11ec22c83991565)) (q (w 0xdfc48347c388ee 0xb9c17688068f8f 0x1f3e21f853a8f93 0x199a3edc9571261) (w 0xc414648038b9a 0x20be5a0826f101b 0xd7c592821d03be 0x28ca418c9cf06ca)))) (q (q (q (w 0x2782424c45508a6 0x1c2c236484b898a 0x131443cc0e510bf 0x22a656c83c89123) (w 0x9fa456c99308d9 0x22c64e8899313ee 0x60e0c181891469 0x20c245ac6330ce5)) (q (w 0x7f40bd4831861a 0x184c146828f0062 0xa3a45cc65d0cb2 0x77a417c26f105e) (w 0x2aca129c253048e 0x13b44f548bf8192 0x3a605680e8918f 0xb4a465c18716ed))) (q (q (w 0xa740d7494b84de 0x9ac51a49cf81c6 0x27ae0d6829f02b2 0x18d4289845d1489) (w 0x117c06b80ba9467 0x28d605e80ef04e2 0x273e36d86af139d 0x1a1a522c0c901bd)) (q (w 0x39456cc05f00b6 0x25fc2934b41948a 0x12d427688c716fb 0x9ac06482a09727) (w 0x6140c086e70d0e 0x6c40d7815902a6 0x2e5e13682a0972b 0x2b645ca4b998192))))) (q (q (q (q (w 0x12d42324ad99732 0x2e6e2768526972b 0x146c45a4b9d896a 0xa6c2a98710973f) (w 0x2e8607181b1035e 0x264c4b0833b08cd 0xcee293877d0ef6 0x109c5d1c5110f75)) (q (w 0xa825d2caff116a 0x18dc32c4ba78c16 0xbec0e687169753 0x2eb619e88b49757) (w 0x12e45cd4baf8a36 0x1fb409488089737 0x2ece0c3857e9763 0x2b625dacad907a1))) (q (q (w 0x19625dbcacf0db6 0x26945d28bb9880a 0x144c3dd4ba58c66 0x543a64bbb8a32) (w 0xa7a5dec00b0022 0xdfc1e44bbf8c0a 0x6141514bc180d2 0x2c00887789787)) (q (w 0xcf41b04bc5923a 0x17c1c38022978f 0x33445f4bc982b2 0x2f2e4b086a4917f) (w 0x1dec567896112a9 0x130c29649558f0e 0x168c3238916979b 0x1c4c17b4bcf8b3a)))) (q (q (q (w 0xccc0e6871a85ef 0x168c32243338572 0x1c6e31686488e27 0x36446142e185c2) (w 0x8343334bd181ae 0xda42324bd38416 0x189c4014bd586da 0x2f660958bc697af)) (q (w 0x2f6e36f87a5059d 0x2f762ce81e907d2 0x7a45edc59d17b5 0x8245df8bd297bf) (w 0x1a3c3754bbf8416 0x17ea5f1c24117c3 0x1d3a5ebc65717ae 0x7a4167474f8dbe))) (q (q (w 0xdac1b48a1497cb 0x169c1138a3697cf 0xc245c54be98292 0x1bcc1e84beb86ba) (w 0x82c10482a497db 0x2fc60ac81ac97df 0x6b2389c59d0e25 0x19325f9c141027e)) (q (w 0x2fd62d8864d83ca 0x1ee238dc2db0e35 0x146c4524bf78536 0x2fee021857e97f3) (w 0x21225fec05f01c9 0x2f54233846d070a 0x104c20b857897ff 0x69e0d380e49803)))))) (q (q (q (q (q (w 0x1bba020c04117f5 0xfa45f246ef9566 0x300e28d892297f7 0x1562602c5d90bf9) (w 0x10c43a24c078a92 0x334064867c9813 0x30362df83349817 0x303e14986130cb1)) (q (w 0x19925efc3f317bd 0x19a2608c5a30b3e 0xa8a609c3270c62 0x90413586ed1816) (w 0xfcc2ac4c0b97c6 0x305e03483c6982b 0x13cc29584110cc9 0x306e193834c9833))) (q (q (w 0xf2260ec03506e1 0x16c0724c1f8876 0x1d22610c6af00b7 0x308e00580150022) (w 0x1932612c5b30c89 0x176433b464d83d2 0x30a60cf82a2984f 0x6ba615c6ad01bd)) (q (w 0x30be3558c2d8dae 0x3072618c5d90b1d 0x31c2464c1d828e 0x2ef644f8bbc9867) (w 0x30d61f283e914a5 0x156261bc4f30cd1 0x199a61cc59d0b42 0x177c5154c3b8c62)))) (q (q (q (w 0x30fe2df89a4987b 0x20bc0ef4c41862e 0x47c08380a69887 0x22400885190886) (w 0x110c053410781b2 0xe842164c45811a 0x146404684430bb6 0x2e2c12a8360988f)) (q (w 0x16ca624c33d0256 0x1752625c70d0f52 0x16fc1024c4d8f6a 0x2c3a44c4f80fe) (w 0xd8460685fe98a3 0x306e16d8c1a981b 0x314e11982370dc9 0x1e1262ac30b17b1))) (q (q (w 0x239c00a800b0022 0x14ac51183c898af 0x316635784ae9447 0x162262dc52d0f0e) (w 0x192262ec48f0c2a 0x25e460d4aab9556 0x28640d74c5f8e36 0x1a441e44c61869e)) (q (w 0x319626188d898c7 0xa743708bf11565 0x319e1bf887897e3 0x240c632806911b2) (w 0x6041948c6098d3 0x1a0407480e298d7 0xd3438f87230d46 0xb6c316832504d6))))) (q (q (q (q (w 0x31b46298bb698db 0xf441e486b90e7e 0xcac27985210e1a 0x1a425b84c70996) (w 0x31be55687e498db 0xfac0ac805f0045 0x16c2968ab307ca 0x2b3c35789991732)) (q (w 0x19143eb87d30faa 0x8dc37089bd0b5e 0x16bc1e840238466 0x251436a864515b2) (w 0x1c7c3908723127e 0x13cc2768023069e 0x8e62f832b0c52 0x11a262fc7290699))) (q (q (w 0x28942964c719326 0x6260c4857e944b 0x1b92639caaf0699 0xd44193832d05d2) (w 0x14aa63acaaf069e 0x1f943344c779622 0x31d426a4c79955a 0x1a436f870d0eda)) (q (w 0x31ee034892898eb 0x1192609cc131379 0x28dc6214c7d88a6 0x17ec1fd86549887) (w 0x145c10e87bb0b7a 0x178451586710a22 0x213c3198c411886 0xd32621c91f122a)))) (q (q (q (w 0x2f0263fc6810e46 0x166446c8c818d22 0x320e29080691206 0x1abc3a28b990cfd) (w 0x1e1c1c1837d159e 0x1a42cc852d1152 0x22b43538b408cff 0x240c42688d906fe)) (q (w 0x10d4460891307a2 0x13cc2768c830cfe 0x240c4608913109a 0x2d02641c8a10656) (w 0x304c1e887e50d5e 0x2362609c2370466 0x244c4268c13096a 0x66c62189211182))) (q (q (w 0x24fc36a8bb4990b 0x1c7c39188c70dab 0x3214556834f0fca 0x213463b83e70862) (w 0x240c2cc88c11226 0x320c450832b00d2 0x66c15a8c431242 0x310c4908c831252)) (q (w 0x23a40cd8069056a 0x2584335492998d2 0xd3c4d5866a955b 0x138c26d87ba976b) (w 0x31a635680e49887 0xa82641c68518a5 0x26ee49f89611376 0x31562658c551035))))))))) (q (q (q (q (q (q (q (q (w 0x1e8421789990a59 0x24342e088cb0bfe 0x177c2ec86390f76 0x19d43398b8b0b9a) (w 0x13a42cc884f067a 0x248462a82311206 0xcdc5c54c858462 0x1e663cc81ae990f)) (q (w 0x176448681871196 0xcf433a4c898b9a 0x16646428c891917 0x248427480691206) (w 0x310448f4c859252 0x213c2748c87190a 0x32164948921122a 0x7942ad86010c95))) (q (q (w 0x251449a81e903c6 0x10ec29487a0991b 0x243409787fd1196 0xc242e685d906c2) (w 0x146c19e8c870cea 0x2454427823118aa 0x2e02294c9030b32 0x2e0612a8249066e)) (q (w 0x14a4644851b1915 0x14a603489030b32 0xc3462083371749 0x24846428529123e) (w 0x24a44748915109e 0xf4464686e68a53 0xdf43be832f0662 0x1664454852d0cfe)))) (q (q (q (w 0x2efc1204ba580d2 0x1cd45678c8d12c2 0xf1262ac73f0e6e 0x2acc1c88c858706) (w 0x31c06480cd091e 0x24fc5f782409913 0x38c35386a5191a 0x15743ae81ac9917)) (q (w 0xe7c646c549030e 0x5641c18c8f878a 0x322c06480cd1566 0xf4439586f318aa) (w 0x2e9421d84350e8a 0x1e1a379c0690b32 0x1664296867f139e 0xcc43734ba580d2))) (q (q (w 0x191456c85b1065e 0x1aac4a2893f0dae 0x39431486a70d4a 0x1bcc5d2843507a2) (w 0x213427984ed18ca 0x24a41a288c11226 0x14a403489030b32 0x85c1978bf08de7)) (q (w 0x199449780c90b62 0x258402d80e30c8a 0x1dec35786db128a 0x319429387870efa) (w 0x244c42686290de6 0x1a448185991182 0x9ac4de46f38a52 0x6bc64482390546))))) (q (q (q (q (w 0x1aac49f86d7036e 0x13243a280e50d4a 0x4bc0bf881b0ffa 0x178c1b0822f0256) (w 0x1eec10382490122 0x18dc31a833503be 0x19642de85bf0c22 0x213442784b30cba)) (q (w 0x166446089151226 0x16c1cf423980d2 0x1abc4f488cb0e56 0x1e1c3bd86630e8a) (w 0x22a4296867f06fa 0x13cc0348599144a 0x244c426867f89da 0x13cc27682391182))) (q (q (w 0x247c18684e90a52 0x240c47489290de6 0x2fc60978c0c95b3 0x2b64217843b0ffa) (w 0xc3448a884f0462 0x2b6649486f3123e 0x2304489884d1749 0x2e9627684f31206)) (q (w 0x2edc2df87e517ad 0x4bc1b08323066a 0x10d43fe83d104be 0x2b645d2842f0876) (w 0x13a427984ed0472 0x2454489884d109e 0x240c2cc88e91182 0x1bcc48f830d0a52)))) (q (q (q (w 0x4ac40d45299252 0xcd411c83610972 0x16f43dd840b1776 0x16fc0ef82490c6a) (w 0x12cc32c86370cba 0x8e6474884f122a 0x149225cc1870359 0x2fc256cc0691622)) (q (w 0x10bc21d87fd04be 0xc34294823915b2 0x245442786f3123e 0xa9211cc9291206) (w 0x198c465452995e6 0x1a9449f89e9054a 0xd82379c18701c6 0x15fa494c25f025e))) (q (q (w 0x15242ca88cb082a 0x89c0ef4ad9830e 0x183c31b858d0b12 0x2c4632e86590b7e) (w 0x29925d2c9d50f75 0x18dc32b4a139426 0x2df65be892e97af 0x2e3a5f8c40f0a4d)) (q (w 0x310445a8a2b0456 0x31564a08b98981b 0x1d141e88ab31682 0xd3c5cc8c829683) (w 0x1f943948acf1836 0x392641c32b125e 0x17742c74b3b9676 0x2abe557834e9917)))))) (q (q (q (q (q (w 0x394380c7010359 0x324e22f848e9923 0x54c17585b11625 0x325626188789627) (w 0x3072640c5991901 0x183c2c54c1d8022 0x38a64bc5d90cde 0x1e843578a9f1912)) (q (w 0x234c37088cb0f46 0x17342ec861103c2 0xca433a86731716 0x20cc41a8323064a) (w 0x32262cc88a711aa 0x3266337860f0b11 0x326e64b85d9006e 0xa7c64ecacf0f45))) (q (q (w 0x17341318b77193f 0x12ba650c66f0c36 0x329636c8ca38d5a 0x2b84653c3411715) (w 0x53c1498ca9862a 0x235c41a8ca5035a 0x132c1768a789957 0x24fc5cc89ea94f3)) (q (w 0x3943a586a50072 0x6bc05f8233046e 0x23544198ca51956 0x28d44078599114e) (w 0x184c3138a79101e 0x303446d85991942 0x61c644883511ae 0x16c11989ea8073)))) (q (q (q (w 0x1abc36d834f1732 0x1e8c0f08729159e 0x17342f08b77171e 0x153c0c38039129e) (w 0x20d46448c9b11a6 0x229c46a88d71066 0xd3201cc8d10b32 0x13b4386494f9522)) (q (w 0x30843f24a7989e6 0x29e4548c6691906 0x155c4a782db18a6 0xdf465281af035a) (w 0x229c46a88330706 0x155e19586290b32 0x30862cc8c6d0045 0x2354419855718f2))) (q (q (w 0x31b61958629114e 0x1a1c3338a2d1731 0x13b43d983d10baa 0xdf46418a7909e6) (w 0x31e6314832b0706 0xd342af86430a4d 0x56439489351332 0x320c3f287dd0fc6)) (q (w 0x61463c8c210cd2 0x23544198c6d0302 0x18a41958599114e 0x30840ac8a9098db) (w 0x31b40c38557191a 0x229c46a88330c52 0x6b22abc32b0b32 0x1abc36d8bb7034e))))) (q (q (q (q (w 0x2a461198c6a834f 0x308627984ed0e89 0x1abc36d8c531741 0x1f943ee860b04d6) (w 0x1d1431788c7145e 0x1a146108a590862 0x16641c1837d117e 0xcac29480cd0192)) (q (w 0x17543f286669743 0x29e41e887b3034e 0x318a635c4ed09e6 0x2e842cc8c63886a) (w 0x56439f8c8e98db 0xf4439588bf034e 0x13cc2768c6d1842 0xcac29480cd0b32))) (q (q (w 0x54c4f541a79742 0x2b3c36d89350aba 0x28bc3f287dd0c12 0x7944de49eb8cd2) (w 0x18c431789ad02f2 0x10c421a89eb0c0a 0x3345d081a714b2 0x2a4419585290192)) (q (w 0x315407141a78b32 0x289a5d0c8bf1566 0x19ac3a284150862 0x2e846108c6f118e) (w 0xcac2cc838306fa 0x258461d8c5298ab 0x285439f8735176e 0x1ecc39585d5073e)))) (q (q (q (w 0x166453c8c2107a2 0x1cae27684f30656 0x61c2cc8a9118c6 0x2ede0d3818518aa) (w 0x26644de8b9b1755 0x19ac0ef87e3056e 0x17f42df85cd0bba 0xd3c0f282310bfe)) (q (w 0x304c63a4c63869a 0x25844cc88c70a4e 0x10d4631871f0e4e 0x2edc511842f0862) (w 0x61c0c288d318aa 0x155c46d8a91034e 0x166401c88dd0656 0x20cc46b88d5114e))) (q (q (w 0x8e413b883511a2 0x8a01cc0691126 0x2eac4d640238986 0x12cc43c41a78c62) (w 0x130c011833a976f 0x131419d40238656 0x31d61bf8c9498db 0x1abc63cc8bf01c5)) (q (w 0x5640a987a30dc2 0x243c2e68c8d16ee 0x320e64d88b50cea 0x2c4421d84b318b5) (w 0x215c62383a11002 0x11543d64c5b923a 0x1b8445f8ab301c6 0x2444646815902a6))))))) (q (q (q (q (q (q (w 0x28cc4ea8bc518b6 0x248c40f8319146a 0x22442cc8c751906 0xc94195832306fe) (w 0x114c5ca47ad8652 0x10c421a870d172b 0x6dc0d78bc118a6 0x1a9c35589930dae)) (q (w 0x1eb2641c37f0b32 0x1eb61928c8300b6 0x273c3e98347179d 0x246c3cb8793116a) (w 0xd1e19583231872 0x21546468c9b1085 0x17342be47d3827e 0x326c33a89e9116e))) (q (q (w 0xdbc5f388c90e6a 0xd1c3e987ad06d6 0xdfc2cc83230656 0x242c4228c0c8afb) (w 0x2fec5e047ad921e 0x1c1c49a81b70ab2 0x1b84135829f0e06 0x32340ac8ba10f4e)) (q (w 0x3341bf85990a92 0x326c3d647d38a52 0x316c4ea8bc48f5b 0x24445198319146a) (w 0x1f4c3d68923103e 0x2a44630823718ea 0x273e1bf88910b32 0x9ac4d9c9b30da1)))) (q (q (q (w 0x54c3e986e1035e 0x166464681591742 0x1f4e29480cd06fe 0xbec0d78a190691) (w 0x1c543e981c90466 0x32340ac81531742 0x14a4066837f0b32 0x130421a867e8e2b)) (q (w 0xdfc2cc89eb18d6 0x19fe29480cd0192 0x8dc33f8605034d 0x8c5488c610e2a) (w 0x22442cc8277139e 0x2f9a011c57d06fe 0x2cec61c41a78d22 0x69c1bf85990046))) (q (q (w 0x2fcc3ae855c8047 0x6c22bec13f028a 0x1cbc3498c5302a6 0xf14218839f0e5a) (w 0x1aac36b81b71782 0x15f4192829d01c6 0x6040c3859906fe 0x10c4609429d830a)) (q (w 0x15f4260872b1446 0x1b5233fc59906fe 0x288c38f87230862 0x130433f872b069e) (w 0xdfc2be8b9310f2 0x545e2467f8b32 0x272c1d086350dab 0x275448e88571622))))) (q (q (q (q (w 0x247436a472b8632 0x24445db872a8dab 0x1eb433f8923103e 0x6040c3889118ea) (w 0x15f4011829d030a 0x1572395c59906fe 0x1ca449a834f033a 0xdbc5f3873f0e6e)) (q (w 0x8c14e872b0e5f 0x1cae2cc837f0afa 0x325c4b086671235 0x30e41a389090f1a) (w 0x61c39585a30b3e 0xdfc2be802302fe 0x1c0407140238b32 0xd1e36388bf02ca))) (q (q (w 0xd1c380c38110f1 0x24140f084c30dc2 0xc9448388b51716 0x23fc42083230656) (w 0x6b21a3c8b3107e 0x1b840b2826b1366 0x23fc33c88bf0d8a 0x33406488b3107e)) (q (w 0x303460989068e57 0xf2448284310a42 0x6dc25a84c30982 0xe045fe86ab10f2) (w 0x14a463082370e56 0x210413b8a91068e 0x22cc41f88ff1202 0x29642798b40868f)))) (q (q (q (w 0xcac1dc838106f6 0x24040088c508773 0x1eb630a848e8e57 0x1cac2ed83a118b9) (w 0x2414519831913aa 0x224440a8a35192a 0x14a406380cd0772 0x326c483832b1726)) (q (w 0x23fc1a3859711fa 0x1dea1a3c8b3107e 0x289c2958415155a 0x2e845a08c210862) (w 0xee65c9838106f6 0x18d451a83a10e55 0xc644e589d51622 0x205425984c3120a))) (q (q (w 0x21041dc889110f2 0x22cc41f88ff1202 0x69455743b98656 0x326c483832b0772) (w 0xd1c0c3818511fa 0x228a011c2390046 0x20ac6068347992a 0x302c0d74415913e)) (q (w 0x10ec25988a88e57 0x311c1d087ed1622 0x1caa3e9c89f1056 0x288c49f86d70876) (w 0x38c37986a50d56 0x5640a986e1117e 0x2ef43e9889b191a 0x228c18c8a3313aa)))))) (q (q (q (q (q (w 0x20a41978331192a 0x20242cc889d111e 0x81c4f546f39122 0x18dc64081df0a42) (w 0x19744e585bf0c4e 0x12cc26188a30632 0x14a406480cd10f2 0x20a420a88a50de6)) (q (w 0x227c415889d111e 0x226444888090b32 0x18d41d08bbc882b 0xc644e589d51622) (w 0x20ac25984c31146 0x61c44d8879113e 0x29b44488809082a 0x8e03480390046))) (q (q (w 0xcac01cc51b11b9 0x24fc4b08696882b 0x148435280e48a43 0x13a420a80390a43) (w 0x1bce28d89068d2f 0x23744698a811861 0x1f4e3f2866a8e57 0x163c4b085cd0cd5)) (q (w 0x187463184810e3e 0x288c2178431086a 0x155c2cc8c5511b6 0x235c46a88a711a6) (w 0x6143958277106a 0x10540a0817f0302 0x13a411c8697030e 0x8c034889311a2)))) (q (q (q (w 0x320c49a8c38882b 0x16642be80e50d4e 0x295450a455786fe 0xf441cf8be5096a) (w 0x16641bf87330f56 0x1e45e486aa8d2f 0x1a5c35080e50d0e 0x318406480cd18ea)) (q (w 0x7140e583250a52 0x16642be88910aae 0x146c48d41cb86fe 0x320c63c86e08aaf) (w 0x1a5e1bf85990afa 0x1a5c1928c750e29 0x32340ac81530aae 0x10ec21884350396))) (q (q (w 0x22445118a910afa 0x9dc1bf81a70b32 0x146c46441a789d2 0x12d45ef855e8397) (w 0x1dfc1a78527033a 0x1a9c34089350e46 0x10c40e58c7501ca 0xdfc2cc829d1446)) (q (w 0x1bcc0d384e90aae 0x130421a8524833b 0x13a41958520834f 0x14862cc872e853b) (w 0x19fc61c87d91821 0xcac1bf85990a42 0x6140c0818709d2 0x69c2188b408a43))))) (q (q (q (q (w 0x1a044cc8bfd0a56 0x6941a787230e4e 0x23fc45988fd0772 0x5040c381850a42) (w 0x6741958b93053a 0xc644ea419d89d2 0x14645de8347034f 0xa7644888090a26)) (q (w 0xd1e28985191779 0x10540ce8a6d0539 0x15fa011c0690046 0x16542a481870f32) (w 0x36e35680da833b 0x14b214ec4c30a4d 0x149a1dcc4c10872 0x9240ef44158996))) (q (q (w 0x51c146452184aa 0x310419b45578296 0x19fe155861e8afb 0x123a011c2390046) (w 0x97c1b246978722 0x1c7c49f82a08d43 0x1c56079810c8de7 0x14b2395c97906a1)) (q (w 0xcac4dd472f8f0e 0x16241138ac28e67 0x1a0453147998b1a 0x153e2d4854e92f3) (w 0xcac399871f069d 0x26ee4ca84669367 0x203414749cf8a4e 0x27ae5dc89a4901b)))) (q (q (q (w 0x199222fc45f06e9 0x1992511c52712fe 0xaac3104a278c52 0x77c19f867094ab) (w 0x296612b824b151e 0x2a12531c06918ed 0x147c2494a818bbe 0x8e430e8023150b)) (q (w 0x92c04580a68047 0x17841a086708473 0x2ab604480a29523 0x307a52cca590bf9) (w 0x104c2954aaf80ca 0x38a59dc4310782 0x16bc2ac4b41876a 0xe441e14ba186fa))) (q (q (w 0x2f16600852a9773 0x264c2d783851265 0x2fc42964bc9928a 0x2f7e5f0823e979f) (w 0xa7a5f0c969037d 0xa8a5f8c3290316 0x1a1445f8bfb831a 0x15e2605c6e50dc2)) (q (w 0x2f14609c411081a 0x307e1dd80e4978b 0x31060548025014d 0x121a628c23b06a1) (w 0x7b40af4c558a22 0x31761c3846c98b7 0x16240cbc1970b15 0xb9c3234c638cbe)))))))) (q (q (q (q (q (q (q (w 0x31d621183aa98d7 0x31e634787a50b65 0x21a640c43b0a55 0x9605380a9004a) (w 0x48408f82290125 0x24e38887dc810f 0x1952114c4e908e9 0x322631a8c838b6e)) (q (w 0x199a647c6030c95 0x2e0264bc4850fc6 0x1245b24b818bb2 0x149c4be847696cb) (w 0xd742f889a492fb 0x328657f85e10f8a 0xeaa652c5bf0cb9 0x122e24584890842))) (q (q (w 0x32ae3b4833706bd 0x158a656c07f0155 0x162a657c5bb02e6 0x158a658c589006e) (w 0x15342b04cb38a9a 0x32de2be8ca0996b 0x149a54cc5ad1531 0x15346584a4f949e)) (q (w 0x32ee0f68bda9973 0x57c65ec6c70e89 0x26364c6857e997f 0x2c7a660c8ad0e6d) (w 0x199a58fc93b13d2 0x2d2c2344b2d965a 0x330e05f8b749697 0xbac326c64d06a1)))) (q (q (q (w 0x126c24f8466998b 0x5040a1829e998f 0x332e06884789993 0x186a10ac2a90429) (w 0x30ac37e4ccd8a9a 0x217c06f4ccf84fe 0x2a6a669c4c519a3 0x130c5ea4cd589a2)) (q (w 0xdac1b685c697ab 0x335e262846c8b8f 0x3366278832b12ad 0x336e1b6836b1995) (w 0x19d266ec9d704fd 0x112c2a04cdf8bc2 0x338e048812499c3 0x177c672c50b0ce9))) (q (q (w 0x150c20f812499cf 0x33ae5b088b299d3 0x2eca676c1fd02ed 0x338a677c36f06d6) (w 0x143c33a4ce38a1a 0x177c28e867499e3 0x18cc188865699e7 0x13c44ab4cf58b8a)) (q (w 0xdb41b580d11482 0x29040ba80229483 0x2fc156829310ba 0x223c1958319101a) (w 0xdb431387b89483 0x24e416a865906de 0x11a43af87550dfe 0x33de132836906da))))) (q (q (q (q (w 0x2ce2548c6331521 0x336a67cc6330682 0x11042a14cdb9306 0x33f637f879699f7) (w 0xaac1474cff8502 0x1c844c98cd6851f 0x33ba680c32b069a 0x1bcc1a64cef8b2e)) (q (w 0x340e64d88b68de7 0xf12682c6291351 0x2a7c50a4d07836e 0x9943884d098f42) (w 0x343609c85409a17 0xdbc1b682650e85 0x336c4534d0f8c52 0xda41b684911156))) (q (q (w 0x33fe0ab8cfe99b7 0x150a688c4910c39 0x14c2444d138262 0xb9c49c4d15890e) (w 0xabc43b888f1a2f 0x1d7c37f861f13ca 0x1d544f48cef10ba 0x27541c64d1997aa)) (q (w 0x347606c848e9a37 0x14fa68fc4450a89 0xdb42344d21825a 0x17646314d2386d2) (w 0x349e14485629a4b 0x38a694c06501c5 0x1bac11f4d2b81a2 0xe8e1d1848e9a5b)))) (q (q (q (w 0x3452697c2f304fd 0x6545974d318c22 0x9946974195874e 0x34d618682149a67) (w 0x17ea5ebc5b717ad 0x15342b24d37843a 0x27be27f89ee9a73 0xda41b68cdd08d1)) (q (w 0x34f630e88c09a77 0x344a69fc32b0541 0x4cc1584d138a1e 0x350e22e8d149a83) (w 0x336e4608cdb1a79 0x19aa3e9cacf0fa5 0x18cc5b04d3d9302 0x351e04080aa9a8b))) (q (q (w 0x33ac4624d498892 0x6dc687862717ce 0x1d6c4f182d50f72 0x9946918d3b0eaa) (w 0x26da5f3c36f06da 0x130c4628ceb8632 0x284c4624d0f8966 0x32e269dc2d50632)) (q (w 0x1d5445b89611006 0x22bc5ea86291a32 0x29041c6480399b6 0x2d8430786130ac2) (w 0x200c46285b7034e 0x223c1958d0f1a76 0x2f9c43b80230cfe 0x171c45388911016)))))) (q (q (q (q (q (w 0x1a466d88af06d2 0x18cc18c8b609007 0x72c6778d02916f 0x2324691875513d2) (w 0x336c45788a71006 0x348a401c5c71156 0x662520c8a70642 0x27ac5198a91020e)) (q (w 0x18cc64d8a9d19ee 0x23240e5880b118a 0x223c50882e505ce 0x70c0df82af02fe) (w 0x26d449c814f05aa 0x9744f2887704ca 0x290402c80650fde 0x348c3af8acf0dfe))) (q (q (w 0x22ac401885d114e 0x336c45788bd0b8e 0x17fc20e85f6820f 0x22ec4168bde8397) (w 0x41e08388c08b8f 0x17f23f7c5e30bed 0xeac24348038bbe 0x20b622e84889017)) (q (w 0x22ee2b28ced0ac1 0x320a4f5c5bb0ad1 0x8c41a54a418c66 0x173457f4a9d8646) (w 0x2f7e2858c3c97ab 0x2a025f3c5bb0ac5 0xa8a540c3d3087e 0x543a54cdb92b2)))) (q (q (q (w 0x33b646b80110016 0x2b844a5c33f1295 0x95c12581df151e 0x12241d3845e99df) (w 0x9bc146445f891a 0x90c4d84cf782da 0x177412285f69363 0xf12681c65d149a)) (q (w 0x343e2eb8397033e 0x346619783311379 0x19544db863714ad 0x89c01a838d07fe) (w 0x16dc2c485610ac6 0x5da52bc54d165e 0x15840fc8d23806a 0x26dc32a860f0ac6))) (q (q (w 0xc644044d3b8b6e 0x130c3148a229a97 0x35360998bc69447 0x27ba058c0b10165) (w 0xa82059c4d708ba 0x24ec49f80d112b2 0x80416281de93df 0x6ea100c6590caa)) (q (w 0x9fa018c031004e 0x117462a47b78f6e 0x18a41798a0c98ab 0x353e3738c4c941b) (w 0x354630783130cad 0x1b1c06a8bc302c5 0x2f0e37286e10d0a 0x3441518c2b0e11))))) (q (q (q (q (w 0x354e261897c9857 0x157263fcc7f01bd 0x18c0724d5586fe 0x35662de89a49aaf) (w 0xe326adc5b71965 0x158c2b084dd02ea 0x20fc2a689b70b6e 0x20842cb85991086)) (q (w 0x3576426861f055a 0x16644218d5b107d 0x20846ae82890b2e 0x20fe426861f055a) (w 0x20fc09f81411921 0x213430f82ad1042 0x187c156882100d2 0x344151483f909a))) (q (q (w 0x2a2e54584769923 0x35760a181411855 0x15ec42a832317a9 0x24fc4f48a111992) (w 0x165c03481ad0da2 0x4fc0a181411086 0x187c1558829028a 0x1c225eac9e51042)) (q (w 0x2bba634c06918d2 0x146c2f38b8f02e6 0x32e46348a1110aa 0x50441b80230a9a) (w 0x20a4423813d0286 0x2794410861f0556 0x30ac5ea883f1076 0x2bfa09ec1430282)))) (q (q (q (w 0x4f4426483f8bb2 0x17342748674827b 0xa741918855108f 0x26646648a110af6) (w 0x1b4436c893f13d2 0x504419806917e6 0xab441081450286 0x344441d813d10a2)) (q (w 0x20842cb82ab1052 0x28b43334833855a 0x18a4508832b17ab 0x4f442881430282) (w 0x4f42ec8854827b 0x20cc4218cb90b9a 0x20a4688883b0046 0x11bc15682ab1042))) (q (q (w 0x20ce200838c827b 0x214633b8611091d 0x324209ec13d0c3d 0x19920a1c1430282) (w 0x20825f9c62909e2 0x1ab4071806913ca 0x20dc06881430e12 0x130c4af413d827a)) (q (w 0x30ae2d986468287 0x173430886970b05 0x5140a086750ce6 0x1a5e2dc838c828b) (w 0x322a634c43b0a59 0x31c2474c8b8326 0x33262ec87589923 0x357e15482fd19ed))))))) (q (q (q (q (q (q (w 0x32ac3b48b2715bd 0x4f609e884c964f 0x162c655c42314dd 0x358e15786249ac3) (w 0x1f126b2c54d1a49 0x106c2a24d678bc2 0x35ae217852a9ad3 0x5126b6c9d708cd)) (q (w 0x326c4218a4b0646 0x37c42a80c70a36 0x24fc4f486ad14ba 0x20ec57d86f50dfa) (w 0x4f441281411a22 0x20a20a0cd5d106e 0x20820a0c14101f2 0x1bf43568141095e))) (q (q (w 0x4f4412813f136a 0x4fe2618abe827b 0x17dc2ff841d0bd9 0x5162258b508283) (w 0x138c410c0350719 0x209632e85630ac2 0x20a62de84450bfd 0x186a41bc31313a9)) (q (w 0xb4405b80f30c7e 0x4f609e884c8c7f 0x152a387c36f0e1d 0x13345e4436f86de) (w 0x20ee1ee8a808a97 0x3232421c5991781 0x1c062484d8b2a 0x165446540078186)))) (q (q (q (w 0x3161f38c348187 0x21561ff84030221 0x232e25a84c107a1 0x3072540c4e119d5) (w 0x12943694afb802a 0x1572252c15704ca 0x6b456987970766 0x16542bf84a515a7)) (q (w 0x2f060ab8549030e 0x61c2ca8ad30afd 0xcc463c4ad38a92 0x191449781ef0572) (w 0x12144a287e30e26 0xdfc06889310ec6 0x1ee25e4c13d06f6 0xa643438c1d86de))) (q (q (w 0x24bc1cc839701a6 0x24ec4b0847508ee 0x192214cc13d020e 0xe0414c87cb1792) (w 0x353a14cc45106fe 0xe5c15c833103de 0x304432286490726 0x1f5423a892f0cca)) (q (w 0x1d544f1893b12c2 0x4f4228829908ca 0x2f260ae82808533 0xa0a608c2570bfd) (w 0x12cc16a846713ae 0x229261ac6550cae 0x20ac27484f1181a 0x3dc4984c79913e))))) (q (q (q (q (w 0x18d426d89ca81ef 0xe6c1f38848991b 0x15fc4218b3f08da 0x1e544f48a9f13c6) (w 0x21342ac81590f1a 0x223c44e8549030e 0x1664536865d0b5a 0x33ae09e80691132)) (q (w 0x162c20c83a51461 0x20ac675889b1622 0x178c4db840b113e 0x224c30f82ad10b6) (w 0x183c31b85bf03be 0x227c41589cb0cba 0x183c2b14a318632 0x2092675c5b716c2))) (q (q (w 0x20962db8b610c1e 0xab442d83190046 0x28c427088970c3e 0x353e64681a7177a) (w 0x2262412c3191049 0x1d8c4c988251562 0x31e422880d11262 0x225c44984b31a9e)) (q (w 0x69c5de8a3109c2 0x343c2ae4825991a 0x1d6c4f481b70f26 0x15242288ab10eaa) (w 0x31e6200865c9463 0x336e49f893b19b5 0x254607089511995 0x3440348d0f872e)))) (q (q (q (w 0x35761bc88789a9f 0x11444f28d4f10b5 0xe4452b4d6f9126 0x264c49d8b3f1996) (w 0x1a407086a70d4a 0x11440688d6f1136 0x216c449889f1056 0xa245b04a5793ca)) (q (w 0xde42b085690c1e 0x8c2db80691122 0x2254688861f112e 0x224c4f2885b14ae) (w 0x2082412c8251012 0x35be2b18a5787fe 0x35c61408cfd0ab9 0x25ca6b9c4950a7d))) (q (q (w 0x2ad45954d7581a2 0x35de302860b0c92 0x4f411f85c70ddd 0xae415d829e8b8f) (w 0xaee56d857a8573 0x15e2377c20d0416 0x35e62a48adb872e 0x1972611c9011845)) (q (w 0x13ea18bc5bf062e 0x246c3b9c6e30ee6 0xe5c23c48c99192 0x24f649e8cca9af7) (w 0x11926bec45d091d 0x25144c984cd1526 0x35fe0f181649527 0x19da0b2c6c502c9)))))) (q (q (q (q (q (w 0x169c5984d818bce 0x7b416745918b22 0x2cc6303855d0ab2 0x15026b4cd690a7d) (w 0x2ce26c1c44509be 0xbac3244d85867a 0x13d427b89bc9b0f 0x99c13f4d89827a)) (q (w 0x14ac1f385269b17 0x2d1e09e8b469b1b 0x19e20c1c13d0305 0x4f40014679827a) (w 0x19f609e867c8007 0x1a1a424c13d1091 0x4f45594687827a 0x1a1609e86849567))) (q (q (w 0x1b9a372c13d0dc9 0x4f437046e7827a 0x1a3e09e868e8dc3 0x732349c13d0d25) (w 0x4f43e141cd827a 0x2ffe09e8bfe8f87 0x314a4dec13d1379 0x4f45f14c53827a)) (q (w 0x2eae09e8baa97c7 0x22fa199c13d0665 0x4f460548bf827a 0x346609e8d189817) (w 0x2f0a3dbc13d0f6d 0x10bc2ff413d827a 0x1a14367818e9787 0x363e374876e8d9f)))) (q (q (q (w 0x218a6c8c6850dc9 0x160a6c9c8e102ae 0x317c3f24d958c12 0x365e34286c898bf) (w 0x1e2a6ccc0d101ed 0x23d400a800b0022 0x367634383d09b37 0xd825a1c2ff1685)) (q (w 0x2f545254d9f826a 0x2f560c585d10662 0x31e26d0c5b70bfd 0x18d42734c7987fe) (w 0xa026d1c6570cba 0x359c57f4da582ae 0x369e2d789bc9acf 0xa60e080290379))) (q (q (w 0x15620e0c14915a1 0x75c18e4ad1968a 0x8342ea4b45839e 0x36ae1bd8d9c9b53) (w 0x36b613280d10541 0xf5c2b088210ac5 0x162a1ebc5a90b4a 0x55c0d84daf82fe)) (q (w 0x162c02a85889b63 0x36d62d485a71b67 0x292a68ec3a71a39 0xde42364db7830e) (w 0xf5e1eb89009b73 0x6aa56dc60915b5 0x6ae0c38157094a 0x165411882ab110e))))) (q (q (q (q (w 0x2f02252c86d07ae 0x24525e0c6d113d2 0x129448a4dbb8c3e 0x11455944a59b76) (w 0x36ee24d89bc808b 0x1892252c25b0949 0x29bc47a8491151a 0x162c2c48db51962)) (q (w 0x242c2d483dd0b4e 0x34466d44a5894a 0x31363738c4c99b7 0x158a6dec0330719) (w 0x129448a4dbf829e 0x158c6918560894b 0x370e0288ac29b83 0x23d46e2c44b0be9))) (q (q (w 0x16a42d285a71962 0x14c0278a509b8f 0x13c406889b29b93 0x9846e389149367) (w 0x371e0ec84a503aa 0x158a3fdc25d0ff5 0x7740ec8901134e 0x24520eec5a90b4a)) (q (w 0x16a42d388f51962 0x372e5d38cca934f 0x6d4312849114dd 0x24542c58db50b12) (w 0x371c2d483dd0b4e 0x7ac34943dd934e 0x3444a149a78d96 0xc8c443851b11ce)))) (q (q (w 0x169c5158aff13ca 0x246414e88d69b6b 0xd2c393899909d2 0x19bc443832305ce) (w 0x169c2d589e50ce2 0x2464252889f0462 0x23d248cc9151b6a 0x169c2d589191632)) (w 0x1233 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(3,12080873621),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(17,1026920227353051177),(18,515044718053547161499015979150),(20,828759099802173573),(24,6789194545579406041221),(27,1121523314164293729),(28,122609975935060),(32,13208337187768711176199),(34,14647034586385428398084),(45,18790817799),(51,12101532530699741241361),(67,67102983767830900373586054),(73,1724945734069534770),(77,62870636653085369849487502),(78,229254349103186),(87,15237379927543069720595),(88,999887088206897294),(89,1139534415481462938),(90,3375126),(91,12081062043),(97,1612349146651205673),(98,15385052987366054699085),(109,28789882888),(116,1270064574820999191),(122,9224371956933029240979),(123,51682885672982),(124,16711688361),(131,67),(158,3456759802112935745219127364654724322785640452),(159,563003285440004149),(160,1144044063160664238),(161,1531292599292977237),(162,1013428677843878033),(175,10773132750418941878276),(176,10773348927599370633253),(177,10773348923201055662084),(178,14315123789751604518916),(187,810742502202318980),(188,571992890159792166),(189,1026915284316102788),(190,1026919682631049348),(193,2150190453584585897409895756611588),(196,108202698242201285109817351),(199,10847144907794660253702),(202,1040457422433755271),(203,9187550532427432124542),(204,126455515504774),(206,3800484181232660586504),(211,139101979713693),(212,1927609366165815349),(213,3837386693622100262953),(217,12545173125541533229092),(219,3481929),(224,8634116660276118233255),(229,15839387824),(230,1806001728584532012),(238,129204764352612),(256,76473782516625421978943650),(264,170427658133519),(266,869298094323605664),(268,128452426897000134244352014),(271,68009752131199995640807559),(272,3456788386828941772213592664506104151971774468),(276,1540353673946349638),(284,936844940499099788),(297,8633945523490613641361),(314,102266662445202),(316,4685909894469455093830),(317,27807507699143586621923340),(322,1720444882952634419),(327,9187347846801680384148),(332,38388007008273741445259349),(334,1585335794821480533),(339,257522661221316976362240917526),(348,170428396429350),(349,108210298332288151586324518),(352,155039394127890),(353,126941712344346214680379418),(359,1639378441399271468),(360,124258908332187),(361,9224227824150620029085),(368,1711436584052023325),(379,117268165960611931365933084),(383,8633945525139679756445),(395,139102986346669),(399,1135012671898681500),(400,2793480),(409,38085074315869460290191404),(410,1053948428495978658),(411,9408893426020367302818),(413,4685909895569302265918),(419,1004420928095387712),(435,80273342496835),(439,224307217989731),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(453,22078996488),(454,13691822212),(455,15302434948),(463,12027736550504854511622),(465,8191322758109539254407),(468,1031448573240713380),(469,126457663250566),(470,126458200121478),(476,1585320400853245969),(488,15053020595190753755202),(490,923326993851793540),(491,1925220),(492,932334193106534532),(494,15772475569),(495,986377388634980484),(496,119860593524899),(507,126034501605920164077404172),(522,1585335794821480477),(559,69823657410009289765077124),(561,119861130453138),(565,27808430166961558508511244),(578,3514711),(581,8486475169637499846790),(590,1270066224088440850),(594,15772164273),(599,2293801),(604,10920940922624901677064),(638,311992929939422362203222278210),(656,1053948428160475298),(660,34087410778120),(677,1878069770868924493),(679,15436906723),(682,54669328797662391313618084282545520648),(683,103366442524835),(702,77078356106882335416688802),(706,154484940881956),(712,631419243840446821342454792354),(729,1639370194458083372),(730,1648386740299874350),(739,1176501089039917271056484411686916),(740,12618969110135271899158),(741,1135037413527748780),(746,1648378493358686254),(747,1612345298226176038),(758,1144045712428351662),(774,1909593318791725106),(785,1400667318371532822),(799,76776087722471078795387035),(806,114859759342597481028878381),(828,1751936540138848260),(829,27649032200),(830,1769950938648330244),(831,16711688373),(832,3449113),(833,15827612679809471152133),(834,1823994134176776196),(835,1842008532686258180),(836,13134568226422340083780),(837,23018520584),(838,114860497536637747409420373),(839,1751958533056086060),(840,2695176),(841,1769972931565568044),(842,8191210155471317213334),(843,130307497435268),(844,2810165),(847,3318029),(848,869298094524858513),(849,124826092160020613624643610),(852,2629913),(854,3514649),(855,3547417),(856,3186971),(859,3318043),(860,3350811),(862,3416349),(864,3514653),(865,3547421),(867,3252517),(870,3252519),(871,252559716987521837668862312452),(874,1144034165945630846),(875,3481897),(877,3547433),(878,126035017979635242799349786),(879,14352044320389790793794),(880,1783483730447679532),(881,14499618272979467206722),(882,1819512527466643500),(883,1842030525603495980),(884,14794766178158820032578),(887,108210298305266000442286118),(889,292768064666484758),(891,2531609),(892,3394583759516047278088),(895,3547445),(896,50583239196677),(898,3449143),(901,2793753),(902,14942340130748496445506),(903,218259904036963),(904,1878068121400131634),(905,208915598762076),(906,8080520668986196787340),(909,1711436584052072507),(910,80273342496875),(916,3547457),(917,209461327659056),(919,237501021913168),(920,3318111),(921,1860056471401144342),(924,3449161),(925,71333560125763489279221905),(926,1932101420115869704),(928,1945622115810689074),(929,1927607717301207090),(930,14610298737421724516418),(931,756685010740740136),(932,1026900988382969956),(933,80273342496852),(934,864771401797632064),(935,12433582936723997425730),(939,125909249663140),(940,9298230998519090905260),(942,2924841),(944,5839167558),(946,3449175),(948,869295895300382880),(953,311992929976338370547801489474),(955,1134987379439861884),(956,1143994578694602878),(961,235851754471441),(962,963850593599782998),(964,1035908187637710950),(965,1008886589873487968),(967,170434436251686),(968,3121509),(969,3481957),(972,1040455772025454726),(974,3449191),(975,3481959),(982,1022439175633813654),(984,810728206269186100),(987,6247244621162532862840330510188548),(988,1860053722890649650),(989,136354073264332),(990,210560637878294),(991,626466878999079603339101806748),(992,1035926876180766772),(993,119998505593084561080893444),(994,9335106449725394895010),(995,1144039658134085701),(996,810733703222796349),(998,15385147558010427047996),(999,1013431976714764495),(1001,1400689310483333182),(1004,3137893),(1005,4685896380921659506710),(1015,129756265054383),(1021,129204495917072),(1025,140201692881072),(1029,69521425955105635693084806),(1030,846777897163571333),(1040,13691822245),(1042,1139547607808778304),(1044,139103322087600),(1046,999919528296767638),(1047,8412562077158187901096),(1048,5132029054578151165235470724776096),(1049,15906414724),(1051,139101979811997),(1053,1148556458747240655),(1055,140204712976574),(1057,1477236208819634217),(1059,140200484135007),(1060,262468981064678267941168398340),(1061,436895898468384797),(1062,3800484180132679155720),(1064,77077802650529023699435670),(1066,7564052382712339865754),(1071,154487558414404),(1084,50583239688200),(1096,436895897662758920),(1108,3837359667078345818120),(1110,229254349103172),(1112,1878047778421571637),(1114,140204712902846),(1115,1148557008569802909),(1116,76472970796818191319736488),(1117,8449626707038980866180),(1119,218257487486980),(1121,136349240836228),(1123,1720444883154198590),(1124,76771438557433324471173196),(1125,123314344747336099095494722),(1164,140203504574633),(1170,1540287703718486098),(1171,2892057),(1172,106115624304785),(1173,828761848849604741),(1174,6936804533563372576901),(1175,1720444885033271358),(1176,1540282755446382614),(1177,114860497212369227316109380),(1178,3416421),(1179,1265563178176659478),(1180,20670021685),(1181,3383639),(1182,180875501912134),(1183,3383607),(1184,2547993),(1185,4161183766),(1186,3416445),(1187,4612235510914550038588),(1188,35738154827798),(1189,9408965480865357799581),(1190,2293847),(1191,4612235516959917588540),(1192,391858252255772680),(1193,423386199231741969),(1194,1589840493758890006),(1195,1544804497485185046),(1196,1540282755446104086),(1197,170428463489046),(1198,140204713017564),(1199,186923151450197),(1200,3383679),(1201,3137917),(1202,1387144422915194909),(1203,1387154319325175837),(1204,126456656355462),(1205,8707854093673433104436),(1206,1067452076055625780),(1207,130300450209876),(1208,140204712886460),(1209,463921344993206294),(1210,136350247157824),(1211,2531613),(1212,154485746286640),(1213,12950091770787864870978),(1214,3579091739247999860758),(1215,3137889),(1216,210562987049040),(1217,188571949088836),(1218,9408893446913168605346),(1219,3449141),(1220,140204511576257),(1221,140204511518913),(1222,12654934865557425012774),(1223,170978085085234),(1224,13134550210373355077668),(1225,3416405),(1226,2892117),(1227,139103590695108),(1228,3514721),(1229,176478126571600),(1230,292768064666509362),(1231,1391648023146627120),(1232,3449173),(1233,169881056804944),(1234,140204713017532),(1235,10884056418588134064165),(1236,1720444884831944769),(1237,3137857),(1238,571992890830897190),(1239,1585320401255923739),(1240,8633945523490613698722),(1241,572010484829003824),(1242,20669964324),(1243,139103590645948),(1244,139104060145843),(1245,194069977014354),(1246,262470492037476332793191841836),(1247,1148549309102653602),(1248,846777897163399315),(1249,869299194305118377),(1250,1139548159443738805),(1251,139104999931965),(1252,139104998891581),(1253,1139548159443640477),(1254,3579091732649453535280),(1255,436900847076155474),(1256,3416373),(1257,139102986543292),(1258,139101979771037),(1259,2793781),(1260,187470289715236),(1261,3136315825087020679204),(1262,2924885),(1263,31435797993682746101760036),(1264,436899747094724676),(1265,3514709),(1266,16711590057),(1267,139102986403949),(1268,3383655),(1269,125907236135076),(1270,139104194699472),(1271,227055460081726),(1272,9335065933273479381197),(1273,3210102802481169088534),(1274,1017933926738911410),(1275,186922681532467),(1276,1139548159779184797),(1277,8191340745016902598798),(1278,115465033918152339079282710),(1279,10478313637150787346444),(1280,1860056471401144358),(1281,227052506890262),(1282,3121461),(1283,4612235510911798231069),(1284,8302007728900404797638),(1285,1391681012522254396),(1286,14020097521897922011165),(1287,38388006873149807557754918),(1288,1396185707835703334),(1289,4686035995257544884284),(1290,1477236207812902953),(1291,2531625),(1292,2629929),(1293,1017933926403367090),(1294,169330361204789),(1295,274854729019115366590001463342),(1296,3137879),(1297,4686036005155297280085),(1298,3837359667078345834504),(1299,1720444885033402462),(1300,1071971072939991207),(1301,140204713033950),(1302,3137847),(1303,4686022485557972975654),(1304,257522661737870855769774653481),(1305,139102919516317),(1306,118209647976595),(1307,9335106447525834768546),(1308,37782916814591228576940092),(1309,4612235510914415722556),(1310,169328817643556),(1311,1711471770639220844),(1312,140204712960220),(1313,1535784652907249672),(1314,2293779),(1315,175930383802416),(1316,1139536614974398628),(1317,170428463489062),(1318,9335106447525364908189),(1319,4686022487209388245054),(1320,76774980764684476340158606),(1321,126034501659974905484714052),(1322,136903694753973),(1323,14832672933),(1324,9408911462960005922961),(1325,1720513054888411198),(1326,1396185707835727910),(1327,1139534965237235890),(1328,1531277205324840989),(1329,53332622835753),(1330,1711437685778513980),(1331,1026919676791791668),(1332,194068164886588),(1333,3579091739246523301948),(1334,1026926273861558336),(1335,117661570228358),(1336,125909249663172),(1337,869299193499615293),(1338,1540282755446382662),(1339,2293911),(1340,122408425186410819356295234),(1341,1071976571437711533),(1342,15973613741),(1343,18790817814),(1344,1139536614907093149),(1345,1441220604597764125),(1346,14564376673),(1347,11275468809),(1348,562996686222671901),(1349,3468379744108309430294),(1350,101716705206406),(1351,1148555905367113890),(1352,17114833071),(1353,15385147574503101579341),(1354,22884302856),(1355,29140413874184),(1356,130853695758417),(1357,572025878327337020),(1358,1441256895997812796),(1359,3514697),(1360,10920927384338228887560),(1361,8633945522391034904733),(1362,18791718920),(1363,3407880),(1364,15973589168),(1365,563017029805113352),(1366,6493974569610130817159),(1367,1477237858892283921),(1368,1531279404817883218),(1369,1787965337157812228),(1370,3121493),(1371,69219341839917903522791509),(1372,186923755470933),(1373,14021056788618216644668),(1374,2433032),(1375,563000536660934709),(1376,563000536660975669),(1377,95668787273862),(1378,154487894016080),(1379,3407913),(1380,869298093920936096),(1381,15973843025),(1382,12102136098814132011076),(1383,3547447),(1384,32644834507279762436161544),(1385,108209781791927237704228900),(1386,22884556836),(1387,1711498158918287452),(1388,1612345298226110505),(1389,13208364209916567281715),(1390,4612235504316674703389),(1391,8633945525140149616802),(1392,8633927506343123763357),(1393,1711436584052219964),(1394,3837359667078345834564),(1395,2924873),(1396,139103590695076),(1397,1148538865957093533),(1398,53332488617992),(1399,1139536614974136484),(1400,12544817418692983431250),(1401,20871036936),(1402,209460522270756),(1403,50583239802902),(1404,154487558414418),(1405,8634058124478226407589),(1406,50583374045206),(1407,140204713033918),(1408,16711942358),(1409,170437120409622),(1410,102770058298488782395449373),(1411,1139516820342235293),(1412,2293765),(1413,109413085282471),(1414,1333121018595975206),(1415,140203706269883),(1416,76473192207304264861057186),(1417,2535603289261842402432283144724521),(1418,113260906021007),(1419,1441187618913329169),(1420,140204511707361),(1421,1040454673789214919),(1422,1333122667527872550),(1423,124825649627337670324174870),(1424,1531292598621872157),(1425,136904298913976),(1426,1139511872942645421),(1427,77077654945955001257967776),(1428,7674638264415596716168),(1429,1531292598487629853),(1430,1616862093402554430),(1431,127008962560166),(1432,901327947572963502295234478148),(1433,1873554624960036872),(1434,1013430327178879174),(1435,423388948346871830),(1436,140204511600830),(1437,12987985065750416711748),(1438,414377900465373192),(1439,12544812896396356763712),(1440,153937064288278),(1441,579423947584183263095891968157),(1442,864795044384989340),(1443,314470321470415540720478142508),(1444,1544791851490902024),(1445,32644834507279763442909252),(1446,8633945524590595031200),(1447,12544812889799421239348),(1448,1013428677844271264),(1449,1013428677844263072),(1450,8302007725051778171037),(1451,1013428677172789405),(1452,8302021240249377882269),(1453,7121298997547902492832),(1454,8633945524590595031185),(1455,127008760193063),(1456,139105000005820),(1457,9335115454175535079588),(1458,127008760733831),(1459,1031448570488758405),(1460,1535796200598241372),(1461,140203706310846),(1462,1022420481855627428),(1463,140204511650014),(1464,869295893890195517),(1465,15348186522466875359270),(1466,8449437547608159715461),(1467,13208364209916567396390),(1468,1139536614974324900),(1469,8301827554674377588872),(1470,4686035998008270356542),(1471,8781650092566125265041),(1472,9408893446911222489250),(1473,6494006103054195196039),(1474,70730462351584870983368866),(1475,130857387729094),(1476,1720444885033402430),(1477,1148539963522252962),(1478,1130533264211607716),(1479,9408893441962145054882),(1480,1135032458745126981),(1481,572010485097603134),(1482,1531277205727518788),(1483,170428463235091),(1484,20804255763),(1485,1585336894333083677),(1486,1585336894333083733),(1487,140204712845502),(1488,13134644787616005505101),(1489,9408956492909435797708),(1490,9335169513865214394525),(1491,170429872848918),(1492,139102986404027),(1493,307041168527758110209454997532),(1494,140204712902849),(1495,140204712845505),(1496,864779643436367888),(1497,13208337187768711561257),(1498,4685968442362645954608),(1499,121501739679752),(1500,1477290084553752584),(1501,136354408882380),(1502,981897982156210240),(1503,1720545490481061935),(1504,1337625720956297257),(1505,15839133777),(1506,108211847831768195333365839),(1507,1148524020469465248),(1508,1387164214124494853),(1509,3137817),(1510,1585335794821406800),(1511,193520556802127),(1512,136353871487108),(1513,1720444884831576111),(1514,572024229797994543),(1515,139103590383803),(1516,1148524020469465245),(1517,37480722203628425615786028),(1518,37480722203630075017445425),(1519,140204712927439),(1520,69520282076803788751044742),(1521,32038895664264827462058000),(1522,1639378441399271473),(1523,125909249400996),(1524,1139542110049312935),(1525,631416522539831549666054766754),(1526,11252991316006586122306),(1527,170427591024662),(1528,1396172513696170031),(1529,14093884498193632993367),(1530,14020088501504192159789),(1531,15237560097920201842711),(1532,1004420927289540672),(1533,1396172512689307655),(1534,18790817797),(1535,841831266974935055394060419076),(1536,13208337187768711766095),(1537,1135029716073300092),(1538,140203236393136),(1539,13134568226422474448964),(1540,119687567288490562035482690),(1541,51509735027119074660946957828498800644),(1542,9408979016955356160162),(1543,9335043396581295685780),(1544,129756332138641),(1545,13208337187768711651407),(1546,107598235323386772811522116),(1547,1477237857751449641),(1548,14094897809210108289103),(1549,1441221708136063035),(1550,124836643967869845626306610),(1551,18791145541),(1552,119688342092277903713206338),(1553,1026940575633997924),(1554,940944446718709452741915803692),(1555,1148555359436914878),(1556,11437206528223762104329),(1557,940944446718709452740841930796),(1558,15680200863405396246536),(1559,10367538570177045381128),(1560,140203236311206),(1561,999917878962077719),(1562,76473782525558396882952228),(1563,14093884496543492988990),(1564,1603340298196131908),(1565,1720444884026376251),(1566,140204712902863),(1567,140204712624301),(1568,7674638256168252850309),(1569,1139547059999326365),(1570,932341890627543180),(1571,127008023109777),(1572,9408839382824637448349),(1573,269902968788186869195566759980),(1574,33551602663459632861003820),(1575,76471494859125663271723153),(1576,1441187618913361937),(1577,14905446628855839596585),(1578,1148538315999994054),(1579,981902380337037398),(1580,3547177),(1581,10773389459995748507652),(1582,1531279404817883141),(1583,210560839303228),(1584,31434469665959508711882760),(1585,1148554810150936802),(1586,136347831246941),(1587,55531511914504),(1588,193520556802065),(1589,14020088513050138124341),(1590,4685909895568832315421),(1591,3137544),(1592,229253879316548),(1593,35738289143816),(1594,131407076188294),(1595,53332622835720),(1596,139101979844796),(1597,53332622934057),(1598,1531274456948449348),(1599,35738289143830),(1600,193520556818449),(1601,139105000005852),(1602,12101532542244747280389),(1603,9408893441963420123298),(1604,139103590645979),(1605,127006881996969),(1606,139102919237789),(1607,14020088505352483135548),(1608,999917328870719511),(1609,999917328065020051),(1610,563003285440069640),(1611,1544804499364626494),(1612,1148548762367148230),(1613,1148554809681100897),(1614,2941239),(1615,197366498344998),(1616,77078356106882335349604514),(1617,3514409),(1618,139102986404013),(1619,1148539962515620002),(1620,77077655076562139230781597),(1621,131406002446470),(1622,62870636653085369849487496),(1623,125909249466541),(1624,1121527164602957921),(1625,129757876101284),(1626,129757876101316),(1627,77078356106882334946926754),(1628,1121527164602982497),(1629,37480722203628425615786021),(1630,10810269458237556883522),(1631,17614096554156082120610028742137651204),(1632,180875837481028),(1633,8449437547608159789189),(1634,14020966716625669070893),(1635,186923352809557),(1636,77078319213415081201500332),(1637,188022327492678),(1638,1126026915805282482),(1639,32988906012694),(1640,50583239688214),(1641,436895897662758934),(1642,4686035991409254170653),(1643,1531277205324726301),(1644,12655038445049581412374),(1645,227055460081702),(1646,187470759501874),(1647,140202632265903),(1648,1013431976714305681),(1649,8301967182757513920662),(1650,1148548761964372158),(1651,140202833731774),(1652,68010268680582949835636886),(1653,139103590383780),(1654,119860593524820),(1655,77077654891907956163715217),(1656,140203706294462),(1657,17114456254),(1658,1148557008569901229),(1659,8449455565305607004329),(1660,140204712927407),(1661,8302034751047723122833),(1662,2924853),(1663,1607840595865649193),(1664,38386973823958132034338845),(1665,626468995135876361187879043229),(1666,1720444885033271361),(1667,1914087020935282696),(1668,1616847796261388329),(1669,1878068121400131637),(1670,8302034753246813757597),(1671,463918595878076424),(1672,16711950551),(1673,1148541614534819985),(1674,999917878962176135),(1675,169333179818037),(1676,314468809833471633322033012780),(1677,1139519020237824132),(1678,1040453574143393927),(1679,1013430876934611104),(1680,1013431976714764445),(1681,887308094182588581),(1682,140204444541154),(1683,8707894651363075236021),(1684,18790662161),(1685,18791194632),(1686,14314894102872073764880),(1687,1387177408264028189),(1688,1130525566757953671),(1689,169333179719709),(1690,1139516820744904864),(1691,1071986467646464175),(1692,127008962543780),(1693,1139536614571540648),(1694,4685968444013859700798),(1695,1396185707835703318),(1696,1013411633064902817),(1697,999919528296767623),(1698,140204712960188),(1699,62871706577752443885592712),(1700,7563957791726800871560),(1701,9334917296341484306460),(1702,1148541612991152304),(1703,56630687973417),(1704,1139540463332106397),(1705,37782510954693660796141590),(1706,13134550210374361849892),(1707,18790817809),(1708,140204712763580),(1709,139103724937380),(1710,108308070047752),(1711,1031430430090764457),(1712,8523413693230698774662),(1713,136903694753961),(1714,140204444541157),(1715,77078356106882335349645474),(1716,1013430876934627488),(1717,193528073035870),(1718,169880721203282),(1719,1062975421309231301),(1720,31435797993673398306619428),(1721,9150598492536652349600),(1722,56631023558741),(1723,4612100396326377119773),(1724,13208364209916567396439),(1725,1540287703248683030),(1726,999919528229519510),(1727,10773348927599706152964),(1728,9408965504507206680751),(1729,1013431975707672733),(1730,140204511600833),(1731,14020088513049064382509),(1732,2576128491667288936085707345477676),(1733,169328817692725),(1734,193520556818509),(1735,12876304794493026664514),(1736,262463237744553761983627837444),(1737,8412679160296561352741),(1738,13208364209364596580390),(1739,1319590975911280644),(1740,6308946005),(1741,1008926177124515936),(1742,262470492037476332790507159556),(1743,7121298999746992775313),(1744,139103590547632),(1745,9335115473968086614172),(1746,1387164214124494889),(1747,20771398479259925572409333558976823340),(1748,1648378493358686257),(1749,2150158272886700103058918511525892),(1750,170430141284405),(1751,130857387704359),(1752,89464348029142593159110664),(1753,130857387704455),(1755,1396172513494868009),(1756,186930197921877),(1757,2150170654704944627616125928456236),(1758,13691822229),(1759,129757741858853),(1760,8707894651362471149736),(1761,95668787273879),(1762,130857723240593),(1764,76774980796219570276008071),(1765,12618969110135272095766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755182,get4 s2755182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7742c9837f1599 0x2b3c0db8dad110e 0xcac665876b0ece 0x235c4738451072e) (w 0x227c2d285a70922 0x246448e8915094a 0x1fea0eec3dd1216 0x1ce42c9837f155e)) (q (w 0x242c118834f0e46 0x129444f832b07ba 0xf5e46b88f507ae 0x1fee16b82e30dcd) (w 0x246448e81dd07ad 0x444016810e83bb 0xf5e5e48c0a805b 0x3240c5893f13a2))) (q (q (w 0x1c7c39082d705c6 0xd3c4ce894302f2 0x242c11888bd0b36 0x994252889f07ba) (w 0xab42b188871202 0x16a42d286250372 0x24740ee889f0656 0x5e625289151232)) (q (w 0x2b020d5c5950355 0x2acc61041b98986 0x166e0348c6083bb 0x8c42cb81870656) (w 0x21b41ee890b113e 0x26f21eec179094a 0x21b616d85a985d6 0x221e2d285a71b89)))) (q (q (q (w 0xc8c274842f1399 0x23d4338866f0bea 0x9841ee891d110e 0x169c2d581d502f2) (w 0x227c11885a503b2 0x12ec3224179894a 0x61c14f41d58c56 0xf762cb8a3083b3)) (q (w 0x5e42d285a70bed 0x25643de866a82f3 0x13c4068832b19b2 0x169639e87a0894b) (w 0x169e2ac8ae70781 0x1ef22d5cb1f0d49 0x341439ec95712b2 0x2ac23dec32b01a2))) (q (q (w 0x227e3228887956a 0x22f61a88a190361 0x11a246bc04f0755 0x22fc37048e786fe) (w 0x240616a827e91eb 0x242e2ae8c5b0ab1 0x199248ac26b053d 0x22c248cc4f30b9e)) (q (w 0x16c465f491d86fe 0xdfc25d8c7c939b 0x28c634787a49433 0x6c20c1c1830afd) (w 0x10f255ac153046e 0xe1c2ae474f8e9e 0xfb42964acd82b2 0x14b2573c4350792))))) (q (q (q (q (w 0xdf621a837d182a 0x18402e867d0dd9 0x84c3734b1f847e 0x31f6266864498b7) (w 0x2aca65fc0690791 0x1a1a6dac6e1030a 0x26f2065c0cb019e 0x13042964dc58982)) (q (w 0xfc01e85c89b8f 0x1a4c365403f81a2 0x1b92349c18f0b93 0x2a4a6e6c32d064e) (w 0x12cc32a4dcf88a2 0x374e5ce8bda9ba3 0xd3a6eac6010af5 0x2f742ac4dd78652))) (q (q (w 0x26461bf89909bb3 0x2c1637f89931609 0x30561c28c1508c9 0x1dbe374876f09a5) (w 0x33826edc0bd0175 0x16c43234ddd8a1e 0x352e1868d4a9bbf 0x19926f0c30d1171)) (q (w 0x30aa6f1c65b0c4e 0x191a615c7a50c5a 0xcac3334de58c5a 0x6b46bf81ae9bcf) (w 0x11e41d980e09aff 0x37a622883b388d2 0x1c5a6f5c50f1ae5 0x1ec217cc2f9039a)))) (q (q (q (w 0xc3c5c54717802a 0x373c1e84b8b9892 0x312627a84f70c52 0x1c5e00580110e2d) (w 0xdac065839307a1 0xb8c0ad82828197 0x377e1758dde9bdb 0x22026f5c12d1bd5)) (q (w 0x37be445888d1482 0x36726f2c2db1bc9 0xd926cec3810726 0x16843dc4df1861a) (w 0xb8c1414df38b46 0x18bc1e84df582a2 0x37de0f481b08c5f 0x55c13281510441))) (q (q (w 0x37ee04480569bf3 0x1b7a6fec5d9170d 0xfb4269876d0726 0x133425d874489a7) (w 0x23bc27088148edb 0x38062db85689bff 0xd82701c323107d 0x18143224e058626)) (q (w 0xdec1cc8d9c9c0f 0x38260968d729b3b 0xa840c386611839 0x138447846618546) (w 0x16ca60ec659102e 0x17642c543ef87de 0x2f7c38b4e0b8a9a 0x22346f784d709ba)))))) (q (q (q (q (q (w 0x158238bc17910fe 0x179c5154def8c1e 0x2e5e0698b969c1b 0x22044468e0b1105) (w 0x61c705890e9c1f 0x25b465a4e1182fe 0xcda709c8811106 0x5e40ef433782f2)) (q (w 0xcd60bc833483bf 0x1d62551c1791545 0x5e4526475982f2 0x2b860bc8ae0949b) (w 0xbfa56fc17915bd 0x5e45a642ff82f2 0x26160bc8984969b 0x2e125aec17916b9))) (q (q (w 0x5e43e24b8582f2 0x28de0bc8a368f8b 0x2a5c7c179171d 0x5e4418400b82f2) (w 0x94e0bc82529063 0x52008c1790021 0x5e4606401582f2 0x2c460bc8b10981b)) (q (w 0x32a2643c179190d 0x5e465b4ca982f2 0x32860bc8ca0996f 0x2962290c1790a41) (w 0x5e45934a5982f2 0x15f60bc857c964f 0x8025c0c1791701 0x5e44d8420182f2)))) (q (q (q (w 0x340e0bc8d029363 0x2bea677c17919dd 0x5e46644afb82f2 0x2d0e0bc8b429993) (w 0x359a0e0c1790381 0x7bc2d9417982f2 0x385600587b09acf 0xbda70bc3290dc9)) (q (w 0x34643b942f78d1e 0x4c46704e198826 0x387600a87769c37 0x2c00a80110f11) (w 0x3886307866e9c3f 0x2ec4097812b0fcd 0xc2c09c82148fcf 0x2ec64c98ab0842b))) (q (q (w 0x388e209840f0781 0x389612d87691709 0x389e09581331025 0x19d45ec85e105fd) (w 0x3852714c33d04b6 0x2f9a70ac0150022 0x5a44f54be782d2 0x155c2be89c293d7)) (q (w 0x543a3457d861a 0xd0466f47478016 0x156a715ca371387 0xd040ef4e2d8a92) (w 0x9bc4df86769c5f 0x4470e46778c26 0xb8c37249bf8016 0xbb44024e1d85ae))))) (q (q (q (q (w 0x38ce1cc84789c63 0x360271ac5490ab9 0x3547194d818682 0x38de26d8d9a9c67) (w 0x1dca715ce2b12e1 0x38e624d84c3099a 0x38ee122825103bd 0x2ef271ec0f103bd)) (q (w 0x14745de4e3f89b6 0x7e432e4e418a2a 0x145428e8d9a9c87 0xb8c0ad827c9c8b) (w 0x360430785909c8f 0x1d1a2c8c1df0382 0x131440f47478022 0x392e107818e9c93))) (q (q (w 0x70a726c3230249 0x393e0b68d5f1362 0x2e12728c24d0669 0x394e18883011362) (w 0x17526d5c3811b55 0x10fc2a04217842e 0x395e5e9834a9cab 0x37ba72cc25b1545)) (q (w 0x58a6f7cc830b6e 0x14841b04e5b83d6 0x38960998e249cbb 0x1dba6b0cd610b19) (w 0xbb456e4e5f87da 0x2140864add8c52 0x398e0b48aee9cc3 0x1c0a732c0650ff9)))) (q (q (q (w 0x39a62288e6798e2 0x206a735c26b1b11 0x13c46a94e6d95ba 0x17742c54d5388a2) (w 0x39c626c87ba9cdf 0x150c29f8d83087e 0x39d654a84689ce7 0x12543de84e91ce5)) (q (w 0x354a73bc12d08de 0x39dc73cc8f701a2 0x3892736c4511cda 0x39b44508e79109e) (w 0x143c24a8e729c4b 0x39c2736c46f025a 0x39de6b98d831076 0x252e0ef8a8f1295))) (q (q (w 0x11bc096850f1ced 0x389449086410aa2 0x39de385894c9c4b 0x14b273cc45108d2) (w 0x1df40688ccb1682 0xdfc45686a70ec6 0x2d0647b84c308a2 0x2d024c6c98d1995)) (q (w 0x39dc5954b419c4a 0x206c73dc4511c4b 0x2faa5a0cb411cfb 0x112c2a24beb84b6) (w 0x18d42868ba49cff 0x3a0628687ba974b 0xc644fc8ba51ae5 0x23dc237812d123e))))))) (q (q (q (q (q (q (w 0x143472a4ba58966 0x2e5c02282a49d07 0x1dcc3a2893f0656 0x37c20983870d4a) (w 0x12f43b08d991cf2 0x3445d2881b099e 0x178c2fd4045820e 0x1140688af6974b)) (q (w 0x3364498404588a2 0x272c40d4e8589e2 0x2bdc4e5c4b3098a 0x3a14490863308a2) (w 0x11648f804501a2 0x34d2743c2d518fd 0x296a744c8a112ea 0x25f424289cb0fc6))) (q (q (w 0xd7427883231262 0x11442be825b1242 0x11444be49cb861a 0x3a244e588a094b7) (w 0x2d0402280d1123e 0x272e02c8528808b 0x272c1958cf11241 0x6f40bf82270446)) (q (w 0x213c57082450386 0x6f402488c29397 0x24b471d80bd0386 0x213c4e58cf7052a) (w 0x12146f449cb82da 0x1c244c986ad1683 0x272c73e4cf78e06 0x272e06888f71206)))) (q (q (q (w 0x272c06884c315f9 0x16472749cb808a 0x85440d84d1167a 0x856481884f08a2) (w 0x2484274833d17d5 0x23dc2618d5314b6 0x2284022884f042a 0xa8210ac0d11396)) (q (w 0x2714450832b19ee 0x25c413186131242 0x272e2708319051a 0x3a1c15082630519) (w 0x2cf419584fa967b 0x133c25e86e90eea 0x2bdc67b8d990826 0x13ee40d84510ec2))) (q (q (w 0x1714018822303bd 0x184c13886570182 0x26c414a828d06ba 0x13ec450830d1abe) (w 0x213c083851f1396 0xc648f890302da 0x206c060c4c515ed 0x3a1449088b7052b)) (q (w 0x13ee48f890308a2 0x32040dd806b0ff9 0x24b40ef88c30322 0x1dec32d881b0b8a) (w 0x296c49d84b3098a 0x357c42789b11262 0xc3414682710c26 0x2eb4490419182da))))) (q (q (q (q (w 0x22840c884e909e2 0x240c01888f709f6 0x8740924031923e 0x85406880308323) (w 0xe5c3b04031808a 0xe5c2c8890c808b 0x19220ddc4e90722 0x187c0184215910e)) (q (w 0xf042e68aca8063 0x39e2138c3971af2 0xcc41944fb86fe 0xa9a019c5650ac6) (w 0x30ea153c39d031a 0x24e318826b0126 0x130c22889bb0539 0x16462618af6873b))) (q (q (w 0x3a123bac3911995 0x13c44be483381a2 0x7e41b2488788a2 0x35ea45bc133170a) (w 0x24b644187c11692 0x1843b186871891 0x220c4968d7b054e 0x39a45cb80d108a2)) (q (w 0x2222153c32b0f7a 0xc6018892d8c3e 0x264c5908e59100d 0x13a44c449b18ec6) (w 0x201c18988749313 0x34427880f69377 0x34474288749397 0x2b2e2598af694b7)))) (q (q (q (w 0x240a59ec2130ccd 0x2eb601882ad09f6 0x39f44908e6d11ed 0x39f42378e0897d7) (w 0x312615684e90966 0x24f61c9893d1c45 0x31261568c4911ed 0x24f6228893d0ee5)) (q (w 0x11a26a9c46f1bd5 0x24826afc0e1003e 0x12cc62487bd1aa6 0x23dc15488a11cfa) (w 0x25e40714c49855a 0x2bf60688afc92f3 0x34422885911892 0x34474389b69893))) (q (q (w 0x114457b84b3123e 0x18cc59c4d5381a2 0xc8c19589211af3 0x354e48f88f71aa6) (w 0x75c3b081bb1b31 0xc6432d85c51296 0x213c25984c51036 0xebc39741bb8c66)) (q (w 0x37c3b08cd10d5e 0x34474289210376 0x2eb4624891f1aa6 0xc415482ad1142) (w 0x38cc1cc8b488377 0x2d2609b8ce08e5f 0x2eb60dd84fb1101 0x1d54597893b0ee9)))))) (q (q (q (q (q (w 0x114449e8469054e 0x13dc6008e0e854f 0x1e7c070805d1b56 0x332c3b587670d5e) (w 0x34422882a71b3a 0x18246cc817f0aa2 0x33dc5cc82a50542 0xa9e25d84cd01a2)) (q (w 0x254c3b983930ec1 0x22340968ddd0fd6 0x12ec40382a70656 0x34422884cd09a2) (w 0x3672153c4b310fe 0x39e467b87611732 0x8023b9c49b01a2 0x22d451587758456))) (q (q (w 0x33e45c7493d8c66 0x22344b585c50a1e 0x34441387730fb6 0x2eb4153888b0966) (w 0x41c01882af10ea 0x1dce0dd888910fe 0xc8c1958d791119 0x41c153888b0ee6)) (q (w 0x21fc01882af10ea 0xa9e0dd8889175a 0x5fc1c88b2f0f81 0x2b3c49d82a51996) (w 0x1dce068875f0eaa 0x2bf24a9c4e11a41 0x3a1c32c42a7854e 0x12cc261888b0c66)))) (q (q (q (w 0x21d41538e85111a 0xc40688889055e 0x329c5c74afd8376 0x31265268c3e975b) (w 0x3442288afd15ed 0x19645488a4c95fb 0x131444588070c66 0x329e41384b30986)) (q (w 0x13a445a85911115 0x2bf41918ca712fa 0x21d41538e85111a 0x6ec44482af01a2) (w 0x28aa018c4510062 0x137c73841bb8bca 0x16462748b6e854f 0xcd257ec4a709cd))) (q (q (w 0x17843ac4ca78b7e 0x39ba67cc2ff061e 0x183c31b81df0382 0x1e7c56d82a09a43) (w 0x35ec3b58767159e 0x135c26e8e1495b7 0xd7c2e283349aa7 0x260c6bd4e098cae)) (q (w 0x383e1bf898388a2 0x9941958e670541 0x34145108a749c47 0x388a510c4f70726) (w 0xcb472b4a7588a2 0x37b40ae87b71c47 0x1f743af86ff0506 0x393e23488b10e42))))) (q (q (q (q (w 0x33c72bc05d01c1 0xdfc48e8e4f0d4e 0x17342c74e4f88a2 0x1d146bd870e9ccf) (w 0x13dc27a8711090a 0x1f6c381870906f6 0x99422882a114ea 0x36aa53ac32b0c52)) (q (w 0x1bfc13f4e6989ee 0x299425d8daa9cdb 0x39b43af87d708d2 0x29d406a80d31442) (w 0x34e13282e708a2 0xb9c195898f0541 0x278c6f440d584ca 0x1bd437e893b0d5a))) (q (q (w 0x382510c939131f 0x3445104a758d4e 0x2cb65968b769443 0x27ca5bbc4131c71) (w 0xf61cc872f007a 0xa8a397c9d712c9 0x2b3c5f84de982fe 0x133425d89bc9c73)) (q (w 0x83e10783329cdb 0x16ca738cdad0546 0x13a43de4a319462 0x2b7440d812d1ae6) (w 0x24842288ac10966 0x2faa56ec46f0062 0x247c47b8add0cbe 0xc445081b91142)))) (q (q (q (w 0xa9c68f4add923e 0x39cc281850d0f76 0x2cac1798cdc97d7 0x9945f5881b19bb) (w 0x11bc24a84510266 0x148c2e68a989a3f 0x18a42788bf30c8a 0x2fce16a89389533)) (q (w 0xf1a5e3c25b178e 0x1cc4d780dd0196 0x40c032843b00ea 0x206c3fe82f3020a) (w 0x1abc5e3812b025e 0x6dc3af86c30dfe 0x1f5454c89210eb6 0x25844c9877d13c6))) (q (q (w 0x130c22884670eaa 0xc412d8d1f11ee 0x8a2039cadd123e 0x35842c68dc90722) (w 0x34a03ac46f1cde 0x18a408382e71c9e 0x362407b40cb8062 0x36b416f82f10662)) (q (w 0x13344c78cf71272 0x151c0bf807481a7 0x2b3c49d87b90546 0x119c44d875f0eaa) (w 0x34413280d31aea 0x18a408384510196 0x34406a40758062 0x34e1738a208197)))))))) (q (q (q (q (q (q (q (w 0x1d60188075114a 0x332c4988b7708cd 0x1bd437e893b13c6 0xb9c068893901ab) (w 0xc4083865f08a2 0xbc467b8e7081ef 0x3dc13280d11442 0x1d603a865f0062)) (q (w 0x253407bc6f71271 0x202254cc2e70453 0x11440968a991c4a 0x27203ac03100ea) (w 0x36ea04ec7030966 0x2bdc194837b0726 0x250c73c87611b32 0x114451082e305ae))) (q (q (w 0x1d445180d1118a 0x114406a40758062 0xb9c065893901a2 0x83a065c1070062) (w 0x36b406ac2a305e2 0x278c2788acf0352 0x3442338b370ebe 0x32c44b82650986)) (q (w 0x32e03a803108a2 0xb8c16b83291b89 0x250c57b841309d6 0x3443b08d991442) (w 0x32c47c88c51146 0x1d6018845100ea 0x6f2065c5ad1785 0x5f20d4c1470292)))) (q (q (q (w 0x35449c40298052 0x3e403a40d59b5a 0x1a944a6407380e6 0x5f61c88e6680eb) (w 0x11a423384d308f1 0x27444c9848512ca 0x114415087030e12 0x13743dd44d384ca)) (q (w 0xca46c84add89ae 0x99469f4b77864a 0x2f1e2df81de9787 0x134a68fc3251c2d) (w 0x2ba2269c4f50656 0x25926ddcc830c1e 0x12cc270881b1ada 0x37162e289a49adb))) (q (q (w 0xc1c5268e3b0fdd 0x2f5c71d81ca860f 0x2bea0e5c5b7060e 0x37bc31a843f088a) (w 0xc1e6418dbb0f7e 0x397a57dc3ff0ad1 0x12544a944138826 0x385e47b846f09d2)) (q (w 0x9944b286f71299 0x206c70b8d989c4b 0xb8c49c4e179c4a 0xc9419489d10dce) (w 0x250c57b86a71196 0x35ca727c0df09de 0x23dc09984e908de 0x29ce1918a729ae7))))) (q (q (q (q (w 0x3442288acb1ae5 0x7ae0f582f89ae7 0x13a42788e291241 0x34426942f9909e) (w 0x322c5268b109c53 0x190471480309cbf 0xdba714c073020e 0x38a46cc436f8d0e)) (q (w 0x16b41384e299396 0x31c45a587370f36 0x9c6228854906fe 0x39e24e4c9c904fd) (w 0x53c307856506f2 0x263c16a89b50cb2 0x138427d8a21120e 0x2d2e0688e25103e))) (q (q (w 0x366408384511c9d 0x2d2c47d4c7181a2 0x104c6654b4b98e2 0x12142348467198e) (w 0x36b438187091326 0x31c45a588b50646 0x41c6cc8e2509d2 0x190401884511c52)) (q (w 0x138c71f407380e6 0x38a60a38ae88827 0x2a8c71fce5106bd 0x1bfc5f94e4f8256) (w 0x11dc259876b0cb2 0x250a728c451166e 0x394427486730646 0x38fc1b24e678c66)))) (q (q (q (w 0x2bc271fc1331ca6 0x26d44c9860f029e 0x22644c787630cb2 0x35d41388d7b0966) (w 0x34451082d508a2 0x9c6018861f055e 0xcbc19889a7031d 0x1bfc6d682a3136a)) (q (w 0x2cfc01e875f159e 0x994228855106fe 0x141c649a79442 0x34e45248d6115e3) (w 0x26d4151814f02fe 0x22644c78cf70a9a 0x11bc138889b134e 0xabc132819b01a2))) (q (q (w 0x802138c0310c3e 0xc8c1158dad013a 0x3944274866f0ce6 0x34413888a50c66) (w 0xc430f82af1056 0x5546fc409d88a2 0x25ce4e4897284e3 0x269e0ab837f13b5)) (q (w 0x108621084190a81 0x272616a84b3136d 0x22d2033c43b00cd 0x29263198671084e) (w 0x22e26fcc55112d9 0x14de18688310a6e 0x37c41af8b250669 0x2c9641288749173)))))) (q (q (q (q (q (w 0x219a655ccab0f31 0x26d4234819f0aa6 0x1abc37f899301c2 0x1dac3b184850e86) (w 0x39444988a8b0c4e 0x154e22880d104ca 0x277a6f8c33506c1 0x2082729c9a70c12)) (q (w 0x34ec65a856309ba 0x154c2a68e718b6e 0x154e13b846f0926 0x39ce0688cf71b59) (w 0x269e1328451134d 0x54435286e70cc1 0x198603489b501c2 0xcc44d38cf7131e))) (q (q (w 0x3441328e73065e 0x17222a9c55308a2 0xcbc198818f02b6 0x1bfc6d682a3136a) (w 0x11a401e875f159e 0x994068845106fe 0x16dc6df89b4807b 0x219c2e4c98f0a9a)) (q (w 0x18742a980d1007a 0x67c070403d8ad6 0x2a2c3b589b50d5e 0x3441328931131e) (w 0x1a2c498419f88a2 0xe440bf8b2e8aa7 0xcbc19886608d17 0x9947398cf7131e)))) (q (q (q (w 0x394a330c45101a2 0x67a545c15706fe 0x1144545819f8cc2 0x394e26b87468cc3) (w 0x1984739c04510d1 0xda46d5403d807a 0x21fc2498a5486d3 0x1a454a8b4e8cc3)) (q (w 0x36ae2a88a9581a2 0xc342ab85370c41 0x14de2a88dab0556 0x1440268e4d0549) (w 0xe44597879902fe 0x4cc49f893b08f2 0x154c07084e90d4a 0x220406880690a9a))) (q (q (w 0x13629b867f08a2 0x13433f8d4f1105 0xf4228846f0cc2 0x14dc33f88588a6f) (w 0xf604e89cb007a 0xcca060c0c1103d 0x28844da818102a2 0x33dc4c782a30542)) (q (w 0xf4199c0d104ca 0x21cc0688e668a6f 0x188601e809d0a6e 0x18cc446830d051d) (w 0x4ac060428f8c26 0x223442b82ab1062 0x19864c48b368183 0x20c631989710966))))) (q (q (q (q (w 0xc3440384c50cc1 0x30431988310626 0x188401e809d08a2 0x129c70a40c181a2) (w 0x33d419b88b51492 0x22344138d5912e2 0x26246cc46618cfe 0xc34003888d051e)) (q (w 0xf406086610626 0x361443f40078c42 0x155c65b40c18c66 0xa3e06082ab061a) (w 0xf4147867f1119 0xa8a147c537000e 0x14de068826519ee 0x21cc43286331b09))) (q (q (w 0xf4003828f0c43 0x269c0cf4007813a 0x274003885b0666 0x2762e68cb0807b) (w 0x2e3a147cacb0ee9 0x22d41a08a371b8a 0x1c01e8b248667 0x38461489b4800f)) (q (w 0x1c4435286f50e06 0xabc43582651be6 0x114430f85a10b46 0x2274068867f110a) (w 0xa02003c007007b 0x16fc19b466184e2 0x20c62378b008eeb 0x183c32c49898a3e)))) (q (q (q (w 0x30a631a8658966f 0x187c65bc2770561 0x3841db8cca9b0b 0x1d7c3aa86af1276) (w 0x3441bf84691b57 0x1344414dc588a2 0x67a026c87f10b2 0x3442e4419f9b8a)) (q (w 0x67c43488671c9b 0xabc33f804d1b8a 0x13600389890c3e 0x1d8c313856d1a15) (w 0x263c6bd89730546 0x216413280d119ee 0x19fc228804d0b2e 0x136003861f055e))) (q (q (w 0x14dc4c781a11369 0xabc026862101a2 0x67e00389890c3e 0x19fc0cf80c11119) (w 0x2cfa026c04d1312 0x11442a880d11b56 0x66c4128e708183 0x393443a419f8a9a)) (q (w 0x22640cf885b13ca 0x1c4c488970182 0x27246ba419f809a 0x216c4f288751442) (w 0x22640cf889b0b2e 0x1e003804d0182 0x13632b8ca706b9 0x158c188830d1a45))))))) (q (q (q (q (q (q (w 0xf400340c18ac2 0xf63ba89a4800f 0x14820cfc5db0be9 0x23c0ef41a185a6) (w 0x101425387ba811f 0x179c3e289a512e2 0xcdc45a8aff1492 0x1632202c84f19ea)) (q (w 0x17342fb462180a2 0x27263e283608eeb 0x162a59fc3110669 0xfec2ff4cf58bce) (w 0x348e2db89b71b46 0xaca6d5c84f0669 0x37160cd82b384ee 0x39366cc84f11ae5))) (q (q (w 0xa566b982f90529 0x394217cc1870a6d 0x344228829501a2 0x14de154857c852b) (w 0x15f64da8e5b1271 0x28844404d738d8a 0x2a2e2cc8a8a9ca3 0x3932674c50d19d1)) (q (w 0x17743e24e4d800e 0xdfc73a4e5b8bee 0x399e068806908a2 0x1482738c0690aa5) (w 0xbe44864e7d97ae 0x11445458903080a 0xa5443742f99112 0xa56319888905f2)))) (q (q (q (w 0x240c2028d0f1219 0x1a422880d11cce 0xbe429b886e85f3 0x39340038921052a) (w 0xbe612e85fe852b 0x31c0934405885e 0xa5400388a08a6f 0x77c0e08cf4800f)) (q (w 0xa562de85fe8383 0xd14545c2b10c3d 0x1b52726c00719eb 0x2ca2743c5d90bb6) (w 0x16547164b298496 0x3a262f185f49c5b 0xd34142c9ab0509 0x32d24d5c32b135a))) (q (q (w 0x158a6b7c54d1ade 0x5f2745cdc103e6 0xcfc717417d82fe 0x38be2708970867f) (w 0x11e423a80cf1cd1 0x354a067cd9d08a2 0x67e3298535033e 0x15842b18c791041)) (q (w 0x31e62db8b610c1e 0x7e401a8d1b1a45 0x37042b085631d16 0x248268dc5b70a9a) (w 0x26dc4d284b304f2 0x23dc4d389030b6e 0x288213cc90d072e 0x240c68d827905aa))))) (q (q (q (q (w 0x3934444886f134e 0x1bfc6df828284f3 0x206c17284670ebe 0x26dc30784b309c2) (w 0x16dc003845116c2 0x370268dc9a71206 0x138418d8c830c1e 0x346c4d389030b6e)) (q (w 0x3934444886f04f2 0x165c1cb81828637 0x5544f48cb3121a 0x30d43aa814f02a2) (w 0x119c304826904ce 0x11442598d6d0ca2 0x16dc00388c11226 0x60e68d89a71206))) (q (q (w 0x18dc18e81f90ac5 0xd140c18c830c1e 0x269c48185b7000e 0x9e418d88891a36) (w 0x19520c1ce4d10de 0x3702134c5c309c6 0xc8c59c42798a9a 0x1946162831c8637)) (q (w 0x2bba4d3c627138d 0x25922e2c5c51c86 0x128407549c784ca 0x2bbe0a8827c81d7) (w 0x118a142c2851339 0x35f205cc0b9095a 0x4c46ee44638a22 0x2ce60a68e28895b)))) (q (q (q (w 0x3032424c36d1091 0x19047094c0d8a36 0x252e570894a986b 0x35da45bc147116d) (w 0x1c5c4454d1b89a2 0x348e1b58d9c8e2f 0x1bba14cc6290531 0xcf45c546ef8316)) (q (w 0x24e19780929717 0xf72569c15715a5 0x52c33b43dd86fe 0x33e61898cf88cef) (w 0x354e45a8e0d0401 0x1abc695c0691a55 0x1f1c2348d6d8ebe 0x2fa463c4d7788a2))) (q (q (w 0x332c1c88b2f0b12 0x153469586a51276 0x154a5f4c4511aee 0x18cc03480d10b22) (w 0x13a44f7459197d2 0x18cc41f8b6f0646 0x2fa622888e70eaa 0x28dc4b88d591ca5)) (q (w 0x318c2f285e70926 0x2fa4433854d0c3a 0x11bc2c888731046 0x353c43945918306) (w 0x22d25f4c4511222 0x36642748a2b051e 0x3443198451108a 0x22d449f8b02851f)))))) (q (q (q (q (q (w 0x366406f84e90d4a 0x2fa4147818701a2 0x32ca147c5911ce6 0x16462db8c790512) (w 0x183c1bc8dd110f1 0x239a581c5630ad2 0x2cbc4844be99326 0x11a41c88d2311fe)) (q (w 0xa945cb8ccb02fe 0x264c49f893b11ce 0x154c35386a509ea 0xcac0688d2b1a9e) (w 0x154e003845100d2 0x187c27d859110cd 0xa3c2a98e730aa6 0x2d2c44641838306))) (q (q (w 0x2f1a147c0071236 0x293432c865d0c6e 0x16461c685688aa7 0x2b3c2d185a10e81) (w 0x9946cc8dad09a6 0x3a14083832b08a2 0x30e403944d381a2 0x24ec3c98ccb076e)) (q (w 0x239c73a87550eb6 0xede068845106fe 0x389416a8dff12e1 0x1c48388811ca2) (w 0xb544b98c1c92e3 0x288471285c9131e 0x1c5c00380d104ca 0x25c414786330c82)))) (q (q (q (w 0x60c00383b71312 0x172603280e4851f 0xc1a17cc44b05f1 0x209c30e819f1a06) (w 0x343c1de8468833f 0x31e2183c0d108a2 0x2204320896d033e 0x21fc3b983071106)) (q (w 0x296c44280311102 0x190426983b70656 0xa3c003834508a2 0x60e0c189e50306) (w 0x67e4f486d715a5 0x385a147c5031d01 0x1c0c1891318e2 0x196a183c1831112))) (q (q (w 0x33c73c43b78c1e 0x1a9449f893b1732 0x244c6cc84f5129a 0x2484003832b1182) (w 0x32742bf40078306 0x213c5658e2a819f 0x11446cc84e901a2 0x1e0c18307000e)) (q (w 0xd320c1ca030d49 0x178c0ef4285850a 0x263430489f2860f 0x18c4bc44d381a2) (w 0x15342f28c628e2f 0x25c609685408ee7 0x15020c8c19114a1 0x1c7a4b9c12d051e))))) (q (q (q (q (w 0x2fc24bcc34f13de 0x1f4e19585d10fa6 0xe324c6c5bd1a05 0x29ec0e0498f87f2) (w 0x2ea40ef41c19c76 0x16644404a03946e 0x55c54b4a2190b2 0x24dc06f4a5b80d2)) (q (w 0xa0c0ae87b6926f 0x37341a647b79bda 0x16dc6b78d3a952f 0x2b4e49380de9597) (w 0xc4c2a9824906c1 0x135c26e8cec9697 0x2ea610e81de972f 0x1eda5e3c4e1101d))) (q (q (w 0xba437247b79c3a 0xbbc3724c1d85b2 0x143c6a94c7185ba 0x8d41a74d0f8c66) (w 0x24fc5e18892846b 0x344003894d0d4a 0x353e6bc88dc9a47 0x1a9449f8dad0646)) (q (w 0x354e00380d101be 0x14546cd89011ab1 0x240647d88b51492 0x14b41cc83ed0785) (w 0x26f43668435031e 0xe6627584ef0dc2 0xb8c14181e306a1 0xfc1cc87c289d7)))) (q (q (q (w 0x1b84366818f0002 0x246a000c0d1020e 0x15ac2758001107e 0xc8c13280d10546) (w 0x24046d68329064a 0x1e1c6d6832304ca 0x24fc49d81b70e4e 0x1aac35686af13a2)) (q (w 0x66c4a686a70d4a 0x36b2000cd231aa6 0x37c352893f1c06 0x3446918001114a) (w 0x8bc71e81228003 0x236201fc41d0836 0x21ec003800101f2 0xc042904001800e))) (q (q (w 0x13ae00388d88733 0xcbc23b84590cc1 0xa8c0c2810709e2 0x34ac43044ef84ca) (w 0x2b2c4684661800e 0x274400388611b4a 0x198413280010d4e 0x1c43d40018002)) (q (w 0x17f2000c0010cc3 0xdb423a483f84be 0x54409e436b86d6 0x28b44fe413d82ae) (w 0x13c41958bc319b2 0x24063568d2888eb 0x4f608382650279 0x115e27a845708ed))))))))) (q (q (q (q (q (q (q (q (w 0x36342958b9b1811 0xcc40c08a4a93fb 0x285e50b82829597 0x37a604c9d11b49) (w 0xaa41ae4d2381ee 0x59c1464d5384b6 0x13419a86130552 0xc3412d82a91aa6)) (q (w 0xc4419b8178809b 0x17ea01ec03d02f3 0x38b219bc5bf03ea 0x33fe132815719fe) (w 0x24fc49d84ef13dd 0x37c35386a513a2 0x34449b44ef89e2 0xf1a6b7c3971aa7))) (q (q (w 0x181c067438b8716 0x1632067c9f30546 0x3442774d779bd2 0x534692884489df) (w 0x134c30580ce9afb 0x134e21385fa819f 0xc043e285211749 0x36662808b6e974b)) (q (w 0x15722ebc1870bad 0xe0e2cc81590706 0x77a6cec33d19e5 0x18dc7318e3b0fde) (w 0x33a6dfc5b70c1e 0x33e0c3839701a2 0x349a2c2c5851a55 0x187c4db8d3b0c1e)))) (q (q (q (w 0xdd2693c5b71906 0x142c0dd4dd187c2 0x24ec1c88dca8377 0x5fc352858f127e) (w 0x3776068852901c6 0x33a18bc3171405 0xc8c42340cf8b2e 0x10d4264852c908f)) (q (w 0xcb4119834e8993 0x29c0ff80248467 0x26dc30780c0804b 0x77a060c5b71906) (w 0x352c4dd41ff8496 0x155e2ab88269377 0x1992501cd8f09a9 0x10d41e84217842e))) (q (q (w 0x1a145f887b69a97 0xe442398d768f6f 0x181c238857888e7 0x15e6048822e88e3) (w 0x15826b5cd6b0bf9 0x2f0a1fec3fd07f2 0x1846424d7781a2 0x1b2c584867c990b)) (q (w 0x1b2e58486848cfb 0x2162200c4010cb5 0x328232dc883019e 0x1a3c375403d807a) (w 0x327415046eb847e 0x26a2238c60b08e2 0x1ca44b0834d134e 0x269e19587870ef6))))) (q (q (q (q (w 0x19a24d4c32b10e5 0x277a584c631065e 0x16641bf8d710c16 0x27746034c9d82ae) (w 0x30e61bf8c3893bb 0x119a650c5db170d 0x6046da4d8f943a 0xfd61fa80769b6b)) (q (w 0x2cb6198818b1659 0x2c2e2c58b0b0b11 0x134413f8a050c95 0xbf42904a0585e6) (w 0xbf63b48b4d170a 0x1da635689e31681 0x2d060aa838113b5 0x20b25adc22316b5))) (q (q (w 0x1c47480b30226 0x187426b853f11b2 0x44e11583428167 0x21f21a1c3111949) (w 0x1fc2652c87b000e 0x8240d84de980ca 0x6c60ab80691542 0x17ea6f6c37f180d)) (q (w 0x7ec6e04e038846 0x16b434441fb8ac6 0x264c49a865d08d2 0x383600388348d13) (w 0x1c6764e139072 0x441d54e1798ae 0x141467d4e258832 0x2ce27f80b299f7)))) (q (q (q (w 0x1abc072801f08d9 0x38a63be89930f0e 0x16221d6c4830759 0x22f2715c5e50742) (w 0x362245ec23705d6 0x37a716c2eb05b6 0x1c6c3704e3d8d02 0xec5ff4e43998a)) (q (w 0x2ffe62e80df01ca 0x5bc2b2802b037d 0x37f402a8e0a9c9b 0x2bbe1788aee9ca3) (w 0x2122729c4b707a1 0x11b4233803b003e 0x16a2734c0df01ca 0x16a64a287cd0e36))) (q (q (w 0x121a30cc619090d 0x512739c37306ea 0x130c3a541458262 0x27604e8a269ceb) (w 0x39e609c82ff06bd 0x3a062e684e9144d 0x274449d89671af5 0x3a3606f86a70d4a)) (q (w 0x32fa747c02310c5 0x21ec53388591442 0x327430388e69d23 0x5240a6858c993b) (w 0x145c2888e149d27 0x384e5918e129d2b 0x355274bc25b0351 0x3c6b04cfd99fa)))))) (q (q (q (q (q (w 0x13e20a4c14d0292 0xe541e0497b92f6 0x51c5bc43c19826 0x173c4bd4b79829a) (w 0x109421588509827 0x11542334851824a 0x3a6620c83aa9ac3 0x155e413830d0aad)) (q (w 0x5360a681470ead 0x1bea3abc32f1875 0x332a0cfc6f5033e 0x2b5464e46998d32) (w 0x4cc5a84ad582ae 0x3a6e1fd853e993b 0x1562210c42114dd 0x124424349e793ce))) (q (q (w 0x3a7e1558b229d3b 0x3452750c07f0219 0x13fc68a4ea38a0a 0x18ec0e085889a2b) (w 0x2dbc2ec860f0c72 0x314c68f834e8383 0x3a9e30a8cb09d4b 0x100630783ff0801)) (q (w 0x264c4e889f712c9 0x3141cd884893ef 0x3161bf83c9078a 0x1a6622886991271) (w 0x1c2288cdd1245 0x15242ca8bc49d53 0x3ab626189229d57 0x264c49a899108c9)))) (q (q (q (w 0x10d4263852c9323 0x3ac61d08ca09d5f 0x73c0f981fd0281 0x1616132858483e7) (w 0x266e21d899b162d 0x38a759c6a701bd 0x1740c68eb58306 0x3ae61578e589d6f)) (q (w 0x1e6225cc0690971 0xe8450446218c42 0xb5430389e69413 0x264c49a88b108d2) (w 0x1e1c582877c93cf 0x15340cb8b86960b 0x3aee132899c832f 0x66c5454ebd8656))) (q (q (w 0x3b0644483451d7f 0x3b0e1198a790dc9 0x129c20d83fb1c29 0x336c5af847a9d8b) (w 0x33c25afc0d11276 0x24fc3c74cdb8b9a 0x1e3e1c886d1091a 0x2f82678c0691121)) (q (w 0x22441c68059000a 0x15a42a6837907fe 0x7d475f88591cc6 0x25ac07e887b0ca2) (w 0x2f8644589a50cbe 0x29242888afb1c29 0x25ac6528be1116a 0x209c0bc888b0cbe))))) (q (q (q (q (w 0x28aa57dc88b134a 0x136c70a85170bd6 0x2bec4038269149a 0x197c413896b134a) (w 0x9a64458ca50c66 0x28ac162822b03bd 0x19445cf4afb916a 0x2bec74a84e30f8a)) (q (w 0x209c4d2826903f2 0x197c4b5888b194a 0x5e45a246519bf2 0x2bec74a84e30ca2) (w 0x25ac4d2826903f2 0x329432f88271bf2 0x344443f41f99116 0x222c65281f904d3))) (q (q (w 0x222c6888ca483f3 0x25ae5548e948ca3 0x38524d2ca911115 0x138c26d8e95187a) (w 0x15242c98d5495f7 0x326c0f0815f1106 0x1a1428d8b8f0d92 0xec06480610f26)) (q (w 0x2ae466988910eb6 0x8042598afb100e 0x18cc43b8827134a 0x21ec533819b1102) (w 0x21fc4458ca503f2 0x33c4403415f8ca2 0x209c1008afb14ce 0x222c652887b0c66)))) (q (q (q (w 0x2164328887f03f2 0x57e4458a9102be 0x2e7a0fcc4db1c29 0x57e4458ca502be) (w 0x222a100c9990f29 0xcac44646518cc2 0x110c70a466182be 0x8e24d2c5fd1552)) (q (w 0x178c70a80810892 0x23452842398252 0x269411c85ed0a32 0x22a257dc25d0252) (w 0x2e7e4408a670b26 0x154c52684b318f2 0x2f86445887b104e 0x138c70a81cb173d))) (q (q (w 0x294a5cfc8270966 0xda444085ad0ae2 0x31e432e8c3b0572 0x8ec16a8bab019a) (w 0xd3c1a68b9901c6 0x2b3c357896109e6 0x1df43bd89a70e52 0x2e4c442852d0f0e)) (q (w 0x222c0af888d10f6 0x172211dc43b00ca 0xf2439f89a78d5e 0x299a61dc43b00ca) (w 0x385261ec3791bde 0x72c6f785ff07f2 0x30ec2c9888112da 0x2f841228b9f187a))))))) (q (q (q (q (q (q (w 0x2bec3f580650876 0x21ec2b588271466 0x21f4445815f068a 0x8e43f541cb8ca2) (w 0x28cc217843b0bfa 0x2bee445865110fa 0xf0a11cc2391349 0x38c2b986ab036e)) (q (w 0x1fac0328c3b0a52 0x30f41228afb0472 0x28cc41384b30aa6 0x21ec44581cb018e) (w 0xf0e330865110fa 0x14a45cf818b0475 0x28cc07e80650876 0x21ec44581cb018e))) (q (q (w 0xf0c330865110fa 0x8e462285ec8477 0x974094807b134a 0x3643d8823b0fd6) (w 0x15ac51981cb01ae 0x57c328887d1116 0x335c2c989dc8397 0x17fc61e88810b5a)) (q (w 0xf4c22184e70f7e 0x974403887b0a3e 0x8ee22482948473 0x97411d82391c29) (w 0x164c4ee8ab88473 0x16b42db896d14ce 0x2d142f642959116 0x8e41ed8da30bee)))) (q (q (q (w 0x15ac28f825d0476 0x10ec56285c88473 0xa5411c87eb0787 0xd140e58807098a) (w 0x72e43d815f1116 0x72e0e580f910e9 0x117c06c80d71ce5 0x311c11d8e148473)) (q (w 0x30f45dc8e5e8cc3 0x19421d852d0966 0x1ec63c3873f104e 0x1ec2330c25d0cc1) (w 0x28cc33087eb134e 0x30d2330c8831116 0x131466b8ab906f2 0x2efc53c8c1c8f63))) (q (q (w 0xd3c1a684c90a4e 0x1ca456789610efa 0x1ec43af87551326 0xcac3308807098a) (w 0x72c07c887510f6 0x2234445888510ee 0x72e328887d02be 0x1a444583210f61)) (q (w 0xc82328c1cb10b2 0x72c42c866180d2 0x1aac36b84b88f63 0x299c2b480e5029e) (w 0xa543d88cd706f2 0x216403486510b2e 0x21ec40384c50396 0x15643ae81ae852b))))) (q (q (q (q (w 0x16b42a3823102fe 0x17d465885fd0b1e 0x154c27181f88ca3 0x7e641385db0bba) (w 0x3a423aec1cb19e9 0xe4439b8651085e 0x16b42598ad114a6 0x32c42a38d51166e)) (q (w 0x21ec4408a2114ce 0x3f44dd8c7903f2 0x1d7443a8069052a 0x7e60e588591116) (w 0xaee567879d0575 0x222c14a831318f1 0x92c3f78e148ca3 0x266c27187eb09b6))) (q (q (w 0x34ec16a8a4d0966 0x72c42c882718f2 0x194443a888b052a 0x20fc3f5424b9bf2) (w 0x21647488067085e 0x37b2033c87b14ce 0x24d425a84c117b6 0x173403387370aaa)) (q (w 0x165c43b80c315b2 0x1a44268153030e 0x220442c887b14ce 0x3a442188bdc80cf) (w 0x2a7c0d78b951bda 0x1e8436d8993126a 0x61c03387a30f36 0x7e4441859710ee)))) (q (q (q (w 0x92c440887b14ce 0x19e0e5885900d2 0x21d2061c1350d41 0xdf45ed406780ce) (w 0x2ad45ca8ded1d56 0x264c49a89e90f02 0x1cdc39a81b70db6 0xa562a485970e7e)) (q (w 0x264c49a8b3111cd 0x1c343d480e50d4e 0x2e744ca8b9486fb 0x3a44218843506fa) (w 0x299c0348067052a 0x2234442887710f6 0x7e4441859702be 0x92c44081cb10b2))) (q (q (w 0x165c684857e80cf 0x19c134415f8a92 0x332a033c88b194a 0x1f0443d84511362) (w 0x21f40338827055e 0x196c43e41cb9a22 0xd820e5c1cb1a22 0xe6c1e241f9947e)) (q (w 0xa565b58cb08497 0xb421bec2ff06c1 0x9ac6da45558172 0x153467c8bd88ca3) (w 0x196e4138d251702 0x216432d80cf1105 0x222443e892d055e 0x1a8628d8b8a8cb7)))))) (q (q (q (q (q (w 0x176464d8b8112d5 0x1cd6688887f104e 0x196e32d88270d41 0x16c06681850305) (w 0x11546cb81858c16 0x264c36b8b2b1afe 0xdfc1c086a70d56 0x1a4678859701ca)) (q (w 0x1cd4441818710f6 0x21fc49682af10b2 0x222403388771a22 0x21ea39ac65b100e) (w 0x201c44480671cf6 0x196e39a887d0cb6 0xbde197833105ed 0x199c3f282bb0fbd))) (q (q (w 0x1cd607c88888577 0xbfc18785dd0eb1 0x1cf639e892e8ebb 0x2bb23c0c43b18ed) (w 0x1ec603487a18876 0x1fac49482d51555 0x223426186290f62 0x1a4033887b0cb6)) (q (w 0x1ec639a88591112 0x191433385ad0ee9 0x1a9c352894512c2 0xc8c1a984af0c52) (w 0x222403384c30f62 0x223439a885910f6 0x92417f47358cb6 0x2a8c0958b4d0eeb)))) (q (q (q (w 0x1cd639a892c8f63 0x1cf627880d10e79 0x196c446829900cd 0x1dd41af42999112) (w 0x3443ed83231546 0x4e432d888d104e 0x19c14c84d1100e 0x1dd639a887f1112)) (q (w 0x190441385510eb9 0x1cd443f81cb00ce 0x9e444047bf9112 0xc3c32385ad0f7e) (w 0x19c31482d506ae 0x223439a887f0396 0x9e644482af0cb6 0x2e1c2c580550841))) (q (q (w 0x154546430f8a9a 0x68202ac5890b16 0xd84413860f0c2e 0x15439a887f0272) (w 0x289c2e6827906c2 0x121419189450fc6 0x34449887db0ec6 0x134440381390eea)) (q (w 0x21fc0e580670532 0x196c44688890e6a 0x1cd413441a190f6 0x2e431f42699112) (w 0x9a454a887c84f3 0x1344668429990f6 0xabc72c880701a2 0x209c533829910b2))))) (q (q (q (q (w 0x21ec134887d00ce 0x35b459042999112 0x257a3bac8070843 0x4423dfcd2b0e16) (w 0x17742f782ff03f6 0x1efc259830f0a82 0x3e442c877504f2 0x4cc43d82990a9a)) (q (w 0x9a443e81a109d2 0x196c39a887f0396 0x209c44480670c82 0x9243e28e7c8223) (w 0x72e2dc8cb48343 0xeaa0fdcad30a59 0x2aca124cc551a86 0x29ba134c06100ba))) (q (q (w 0xa8a13ccdfd1ca2 0xa6630584551b6a 0x17be1cd839506d1 0x187217bc32b05ed) (w 0x196e444887f0a6a 0x1df44c9895f10f5 0xe4453b84628e6b 0x2fc41048d948eeb)) (q (w 0x38f406685c68fb7 0x44443a8b990fb6 0x171c2cb8c168b8f 0x326c04a88830eea) (w 0x38a439a887d089a 0x147c1ed866f0b9a 0x27a43578acf07f6 0xd3c3bf87390ef6)))) (q (q (q (w 0x1df44a28cc50e36 0x12a4339832310f6 0x14b43c387291d8a 0x19c32d842f0966) (w 0x12a608888751112 0x17dc2e3c5cd1bcd 0x19c446862904ba 0x1cd476088588e6b)) (q (w 0x25144b086450b5a 0x14b4226877d0ef6 0x147c1fd84b3085e 0x12a4446862907b6) (w 0x44443a865b00ce 0x196c28f84e51112 0x2224033864107f6 0x2d1c3058a928953))) (q (q (w 0x18a41958de70542 0x1060208bfa89cb 0x91c097808b0049 0x196e12f8d9e804b) (w 0x177c39ac5171455 0x85e10b86688eeb 0x148e27984310a45 0x19a66438179187d)) (q (w 0x27f23edc1310a79 0x22405347ef9842 0x321459d89cc900f 0x1e1c603855d142a) (w 0x1aac3578935036e 0x20fe2a485930d4e 0x298229ec1370a79 0x1e1c37f892d943a)))))))) (q (q (q (q (q (q (q (w 0x398a4afc77d1326 0x100c1c6496b8a9a 0x7d45d4402f805e 0x2a1c07041f5858a) (w 0x25b63038d708807 0x203a4cac4611435 0x356a4cdc89305da 0x117452f49a5828e)) (q (w 0x21840038862934f 0x26ee68d8a889363 0x222448f8a891035 0x1c47449cd91b2) (w 0x4ec67d49dd91b2 0x4cc18688b88277 0x32d452b8d5a9173 0x392c15149fd8b6e))) (q (q (w 0x7a43234a1b8542 0xa92323c2eb0696 0x188e22880d10c46 0x391250ec0f10245) (w 0x7c41fa4a218a1e 0xeb602983ac87eb 0x3452515c4e11691 0x2ce46df4a3f88ba)) (q (w 0x214628e885094af 0x31324ddc2f31375 0x165c25c4a5f8b3e 0x26461bf89908973) (w 0x1c5a1b5c36b0f85 0x3a4c5884717847a 0xfe20f803e8f87 0x390a20fc0cd1d6d)))) (q (q (q (w 0xdb414c4a778e26 0x147c71385408533 0x162c10d8b0a86db 0x18e46cc4a898bf2) (w 0x13642818970952b 0x2d1c7168c2a92e3 0x1b7e2e8859f0dbe 0x702555c2eb18a1)) (q (w 0x86c2c54ab58a1e 0x27ea10dc60f151e 0x13e5378011009e 0x1ed41e884f5042d) (w 0x126c32442178c5e 0x1c468449b8c56 0x30923dac8e10c5f 0x1ca426186290c8e))) (q (q (w 0x27ee3ee89450fca 0x29be610826901c9 0x1a1a562c4351b8d 0x394030805d148a) (w 0x2b660f1855a95a3 0x2bee2db8b8d16c1 0x29c400883a51941 0x67c51e43a58a9a)) (q (w 0x317c6f3419f82ae 0x263c5444a3d8656 0x32cc2a6817502da 0x386423b498f996a) (w 0x24fc49d8ccb1b5a 0x325c665447781a2 0x3822b9c5730ae2 0x191c6da405f80be))))) (q (q (q (q (w 0x9b41358605052e 0x142474d8b509513 0x2cc609b8e7e9623 0x234a515c5091455) (w 0x1f3a59cc8e3000e 0x34c440547cf8a0a 0x387a405c61107a6 0x28cc27084451caa)) (q (w 0x279c3534b3b9672 0x2cec2a04b9f86fe 0x2ce4096850909c2 0xa8454482a49677) (w 0x48a544c1070656 0x2c4077810d03ea 0xa845b8827e8163 0xfec2a14b7184ca))) (q (q (w 0x1c2c53f45438a7e 0x2124134824a9753 0x114c22a83c10e8a 0x2d7c2398cca8497) (w 0x114447344739276 0x260c1de80e096bf 0x11446bd876b0d5e 0x11c456d43bd91b6)) (q (w 0x2ad449144718656 0x1da448787091aee 0x34446d8073077a 0x228c4458d1111d6) (w 0x21c430f82af055a 0x36c2039c853122e 0x27bc33d43bd8b32 0x19ee19580d100d2)))) (q (q (q (w 0x254206dc0d101b5 0xa940bf8b2f0722 0x34419580db0e12 0x36c733890481b7) (w 0x33c0348451121e 0x1ca06dc07311b6 0x1dcc13c488b9cce 0x1cc067890f0ee7)) (q (w 0x241406d892308de 0x344447540db9116 0x36e46d80db1117 0x222e03980cf1115) (w 0xa8c4a8cc090e05 0x1a942a6847295b7 0x2b5453f890519ee 0x11ce22880d104ca))) (q (q (w 0x236c239867f00cd 0x243c30e849111d6 0x1cc06d88a31116 0x3cc26c84b080e7) (w 0x11ce039891e81b7 0x3182445c91f1062 0x176414a4bd9847a 0x18e428a8672852b)) (q (w 0x101e20380a697bb 0x762239c47311f1 0x11541b441d98c16 0x2f86236846708a6) (w 0x21e25fdc3b513c1 0x14841b24c2589a2 0x20e409c830b105e 0x187c24a482f8aa2)))))) (q (q (q (q (q (w 0x103456688489857 0x210c50a8607030a 0x264c49a81b711ce 0x21e435386ab099e) (w 0x1a41bf859901ca 0x1fcc1c88dfa986b 0x28545b2817f018e 0x1e1450882a11aae)) (q (w 0x2f456786af036e 0x303c3af875b017e 0x1824303814f11ce 0x37b42ac855f11c6) (w 0x16b459b837f0b32 0x30d440883190cba 0xcac56a887d11ca 0xf9c229876e8abf))) (q (q (w 0x285423688e7081a 0x1e5454f89e31086 0xc6471788ed0abe 0x225461a881109c2) (w 0x22ac4758c2b0556 0x21f428f837f11ca 0x157e24a849315aa 0x10345b2c4cd0e9d)) (q (w 0x210c50a846d1432 0x1abc54f89e31aae 0x303e1bf87970f2a 0x1d4468f87170879) (w 0x1db4371870d117e 0xdfc4218a15081a 0x35540f68691099a 0x28643038559159a)))) (q (q (q (w 0xdfc2cc846d11ce 0x239428f8c0f00d2 0x12ec5b246919156 0x124c33086908ea3) (w 0xaac615455f8abe 0x21f424a855f112a 0x10dc3b7455f95aa 0x210c50a8453081a)) (q (w 0x1aac4c981b711ce 0xdfc07288790d4e 0x2394455851f00d2 0x2cc43f9443781fa) (w 0x23ac2af84e1086e 0x10dc61a8810886f 0x1544472802311be 0x252221bcad510fa))) (q (q (w 0x1a1c11e86430086 0xf443a88acd0ab2 0x10341f3860708aa 0x2854473846d1432) (w 0x1cfc3af87971086 0x166447288ab18b2 0x1544011843706fe 0x20ba021cad510fa)) (q (w 0x134440888e90556 0x10dc1bf819b08da 0x21f42a8802311be 0xc84021889515aa) (w 0x10242e5404380d2 0x130c43d42038406 0xf9e2848e9c8643 0x379a204cd1110f9))))) (q (q (q (q (w 0x157e2e684378c52 0xe44618858f111a 0x19c3b187dd08f2 0x21ea2e5c11110ea) (w 0x5fc2e58993169e 0x44475f45cb81a2 0x1d4627887bc8d23 0x1dbe16d826b0de5)) (q (w 0x20be49f893b1b95 0x15bc4a4c7e51bcd 0x15cc1528623159e 0x15ce19580d108a2) (w 0xa940bf8b2f0b95 0x344228839119ee 0x18a42b988830656 0x21d4442803100ce))) (q (q (w 0x9ac62d45cb8222 0x191c15082171bce 0x1f2c5678dcf0fc6 0x1dac3b184850e3e) (w 0x172c23c882f0c46 0x1ef419584f70ae6 0x114403388770c52 0x21d4442887b0062)) (q (w 0x2ad210bc0d10222 0x11e610b888d104e 0x191c3708d5f1565 0x1c44136826b052e) (w 0x264c0c6818b0ada 0x336c2c14297928a 0xa9415183230c12 0x189c18d82a08adb)))) (q (q (q (w 0x220c2b682970c0a 0x2b3c357879f08f2 0x1dac3b187670e52 0x114403388771996) (w 0x21d4442887b0062 0x85c44680d10222 0xc6e2b587c0852f 0x176461885311451)) (q (w 0x220c0e0861f0c3a 0xa5c41383910636 0x7fa0e0c217111a 0x1a4442c41ff84ae) (w 0x136400841c18382 0xa5e0968b54842f 0x102218dc5090a75 0x258427241c18382))) (q (q (w 0x1e1c3be877b159e 0x1fac3c187268813 0x21fc118825d069e 0x11e608888750382) (w 0x70443f832100cd 0x2d1c22989ce8643 0x251c51182db05d6 0xf0406244e58c52)) (q (w 0x8dc3958dde818b 0x2ff4559456d85d6 0xcac1a645cb8dc2 0x2e405b861a8d23) (w 0x1dec4b0809c816f 0x21ec0e0887f053a 0x1df4562409d80ce 0x1cae56883d08173))))))) (q (q (q (q (q (w 0x1f943ee86af0a96 0x21d443b88851bce 0x173403386290222 0x13cc43d8cb10ecf) (w 0x70443f809d09da 0x25146c38dcc8f07 0x1ea431487dd13f6 0x2e645628a6e8f83)) (q (w 0x1f8c56786af1332 0x22141958de70fca 0x18a4088887510ee 0x273e0e0887f00ce) (w 0x70443f8cb90b9a 0x1e0c440887b013a 0x35aa04ecd25111a 0x25e44f782310ef6))) (q (q (w 0x176414a84e90646 0x21f43a8888d1936 0x21d40e0887f00ce 0x146c64d47518222) (w 0x25e60e0887f0f07 0xc840e08a4f10fd 0xd3a4fdc0670c52 0x152c2d4896117a6)) (q (w 0x1e1c3be877b0e52 0x44443a8877110a 0x19c314887b0642 0x17f423c8a8a8b53) (w 0x1d9c19183210222 0x13b42d48bcd085e 0x21fc19189fb09e6 0x25e4446887b0382)))) (q (q (q (w 0x11e6033854d1102 0x1fac0ff87670bf9 0xb4c5e6842f0876 0x1f2427984ed0b52) (w 0x209c50989fb05aa 0x44443a81c110fe 0x223443d83210c2e 0x19c2a6888112f2)) (q (w 0x21d423c832b0c1e 0x11e64bc888d0222 0x11e22d4c5c10bf1 0x15343a8887b14ce) (w 0x152c05c409d813a 0x11e603488788173 0x2abc5e684050fd5 0x227c0db877d0b5a))) (q (q (w 0x2864229875b1326 0x19c0e0887f0c56 0x10c41ca8ae4880b 0x101423c88588a97) (w 0x2fec43c44058b26 0x11e441f8ad088f3 0x2e42a5840507a2 0x2214190887b14ce)) (q (w 0x19c0e0887f10ee 0x27444188810b26 0x2f34456877c880b 0x1d4623784928bf3) (w 0x2d1a3b3c1c11061 0x2e4c3b78409158a 0xdec37c44098656 0x2d1c3708269086a))))) (q (q (q (q (w 0x174420480c905b6 0x2e4c52782eb139e 0x2234314832b1536 0x70443f8877110a) (w 0x274441811110ea 0x1026033887b0642 0xfe47128aeb063d 0x17fc24782050952)) (q (w 0x27ac1288615005e 0x2e3c2dd8be702d2 0x209c063851b1386 0x21f4202809d0c82) (w 0xc7e03381110ece 0x2e3c4f5837919a1 0xc7c413851b1386 0x1d9c43e887b0642))) (q (q (w 0x304218fc409080a 0x146c4e18b8f0b76 0x273c43d4409904e 0xb6c1758b468953) (w 0x13b425486631426 0x1fac204888d09ca 0x289421784350876 0xc7c42c80690b2e)) (q (w 0x21d40e0887f10ee 0x101404e88830222 0x1d9c43e887b0642 0x264c5f0411180ce) (w 0x11e218fcbcd0efa 0x16cc0ea4405875e 0xc7a204c7ab07a2 0x21ec1ca839b080a)))) (q (q (w 0x19c0e0887f0642 0x2744418111110a 0x2762748c9a80cf 0x1b7a088c02f0409) (w 0x18a4497864709ea 0x8342c041c18b9e 0xdec65f431f8412 0x19e03388888643)) (q (w 0x1a3a190c4350641 0x2e6453744058652 0x12a6024819888f3 0x395a2c0c0610791) (w 0x109446b4663819a 0x1be65d286568dbf 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139103724535895),(1,1805979735667294212),(3,16979255381),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,1026920227353051177),(18,62871669760841434258440337),(20,564556275143456272935235666085),(22,8117414157133615939717),(23,1613965),(24,6235476935654773530676),(25,125909249327253),(27,1121523314164293729),(28,122609975935060),(30,1148557006153908386),(31,4239536171769933726358021562695837),(32,108210298305266003730644999),(33,963825851366547497),(34,6912925781),(38,1139516820744904866),(39,549710062575035626820522451094),(42,1071983720075305137),(45,18790817799),(47,153934379532293),(51,1474612),(57,138555177050236),(58,3375191),(67,67102983767830900373586054),(71,837764099563708551),(73,572017632392921147),(77,62870636653085369849487502),(78,1148554809680076895),(87,15237379927543069720595),(88,549698878387692531539994853516),(89,1139534415481471191),(90,3375126),(91,1126024166019334299),(92,563005485268770893),(96,1139536614571647144),(97,869298094524833937),(98,38094378702795274068066930002361793037100629688324),(101,11812053073),(103,6912925737),(105,562997787881906229),(106,51513832130822087532393477757483761686),(109,9224385468831423414429),(116,1270064574820999191),(117,1270067325613342747),(122,9224371956933029240979),(123,18858082357),(124,16711688361),(131,67),(136,8707750515283405938852),(137,1144045709878091962),(157,8302007728900203356305),(158,51509734987502575367690101888523583492),(159,563003285440004149),(160,1144044063160664238),(161,1531292599292977237),(162,123709555400849),(164,15503900835),(166,15369609379),(175,3800484181234002763814),(176,10773348927599370633253),(177,10773348923201055662084),(178,14315123789751604518916),(187,810742502202318980),(188,1148557006153949346),(189,1026915284316102788),(190,127001042673703),(193,154484739457046),(194,5570371591),(196,108202698242201285109817351),(199,10847144907794660253702),(200,76774980764686125607600270),(202,1040457422433755271),(203,1121527164602982526),(204,126455515504774),(206,3800484181232660586504),(207,463926290983329833),(208,1139536612759576738),(211,139101979713693),(212,101166882300067),(213,463926290513526825),(216,10920940921526195445801),(217,12545173125541533229092),(219,3481929),(220,563003285440045109),(221,1148557008704381135),(224,34897589168445561679320240218884658893547415019582),(229,127008962617540),(230,1806001728584532012),(234,1711436585126027349),(236,1396172514904227881),(238,2576128492272046993798198600974340),(239,102266259734690),(245,307041168638452088749129244700),(249,139653413183653),(250,105016045478050),(252,940892767538240884294380634220),(253,53332488618006),(255,102266460979345),(256,2924897),(257,138554371768461),(263,38085074315869460290175015),(264,170427658133519),(266,37783433323425292444385340),(267,8302030241950336262279),(268,128452426897000134244352014),(269,77078282337941328869294242),(271,68009752131199995640807559),(272,3456788386828941772213592664506104151971774468),(276,5838962741),(281,1441221704109383721),(282,1441187619047596049),(284,8523395679932774629508),(285,139101979672721),(292,77077507502626044578029774),(293,3992279858616762383393142519677769382013452292),(297,869296994543485073),(308,218257487446025),(312,51510160965148391581751650419803832326),(314,102266662445202),(316,1148544913942167758),(317,27807507699143586621923340),(322,4685896368825488080949),(327,136354543165644),(330,1148554809680838753),(331,1013428677374484637),(332,6287809446113082419602002656018436),(334,1585335794821480533),(339,1117016417478754461),(345,136351858360373),(348,170428396429350),(349,38387896273771601955635238),(352,155039394127890),(353,126941712344346214680379418),(359,1639378441399271468),(360,124258908332187),(361,9224227824150620029085),(368,1711436584052023325),(379,38387305766268417840873500),(380,129757472956561),(382,8301904129064598519968),(383,869298643609600157),(387,1076474122878681250),(391,71939609694280514199535776),(395,1139531664151920802),(397,1013430876934693072),(399,13208337187766832341039),(400,12101532540046731223081),(409,9408979014206577090722),(410,106115691282594),(411,1139541561568633005),(413,4685909895569302265918),(415,140200551743650),(417,139102986444973),(419,1004420928095387712),(435,80273342496835),(436,32039855016569794759639046),(437,14648255077280829849604),(438,8302034753246813757468),(439,30831298194880434066735108),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(446,58337681351883070110957725),(449,1603336999258103813),(453,468418346409443336),(454,13691822212),(455,15302434948),(460,1139516821281841314),(462,563003286044205141),(463,12027736550504854511622),(465,8191322758109539254407),(466,1040457422635303047),(468,1031448573240713380),(469,126457663250566),(470,126458401448087),(473,103375702624076647056949270),(475,1139540463332327612),(476,1585320400853245969),(478,10920927384338698674184),(480,108210962388052657274740804),(481,6510313489),(488,15053020595190753755202),(490,923326993851793540),(491,3457034751262653465548171999537449819902935058),(492,932334193106534532),(494,3800484193329906098217),(495,986377388634980484),(496,119860593524899),(499,1121520016703504582),(503,1639370194458026028),(506,1207024624592855044),(507,126034501605920164077404172),(510,125909249695949),(512,1139535514053419196),(513,153942903357462),(514,14352044306644888666156),(515,66800826302577616448790670),(516,67798335410197147198151780023988142124),(521,9335047910077265846336),(522,1585335794821480477),(527,6912622599),(528,562997787881709597),(539,1720444885033402433),(555,1540300897656692758),(559,69823657410009289765077124),(561,1148538315932745878),(565,27808430166961558508511244),(568,314470019275912682452529192982),(569,16912449632),(570,4685909891719199367190),(571,68623545455525960599561125613449682988),(572,6288240261941323563787089888165950),(578,3514711),(581,8486475169637499846790),(589,1711436584253612092),(590,1270066224088440850),(594,572017632325853249),(596,126455515504777),(598,140202833838225),(599,2293801),(604,162734633459748),(612,193520556679197),(617,1062972121566273712),(626,21104029989330963953467185632526221377),(629,16980574295),(631,4685950429614880235561),(637,6778708053),(638,311992929939422362203222278210),(656,106115355779234),(657,1585336894333091919),(660,34087410778120),(667,999903581216817175),(670,68010268698602297355378833),(673,1013431976446238880),(677,3837386691425694507076),(679,15436906723),(681,1139531663682060445),(682,124259176767643),(683,1139516820946182196),(687,1720506457818898497),(694,4612235513111626752041),(697,38387896251253052989415489),(700,8781582528674029494438),(702,11364509455475414466564),(704,1477237857751433221),(706,47832312913956),(712,1062975419832369284),(717,3837215535395447840806),(722,1616849446199934984),(723,32644834507279763107266628),(724,1071971074282225837),(725,84931097580054907558871062),(729,1639370194458083372),(730,1648386740299874350),(738,1139536614974521517),(739,1720506457818873921),(740,2293777),(741,5679337152260212272467215531524102),(746,1648378493358686254),(747,1612345298226176041),(758,1144045712428351662),(759,32040334654437557770166290),(764,4612122918174482628676),(774,1909593318791725106),(780,999917878962077875),(784,1040455772025454743),(785,391859901523542054),(791,139103522553943),(799,76776087722471078795387035),(803,114859759342613973703311405),(806,114859759342597481028878381),(808,262463237486290336104581316612),(813,869299194304897169),(816,2793513),(817,2293767),(820,1148557008100139170),(827,9408839381174900383916),(828,1751936540138848260),(829,572008835561562153),(830,1328715826131517446),(831,16711688373),(832,3449113),(833,15827612679809471152133),(834,1823994134176776196),(835,1842008532686258180),(836,1032518465439511900904701468740),(837,127008961519655),(838,114860497536637747409420373),(839,1751958533056086060),(840,175930383802428),(841,262474118076930293647676858374),(842,8191210155471317213334),(843,130307497435268),(844,391859901523525685),(847,3318029),(848,1148536115432800413),(849,124826092160020613624643610),(852,2629913),(854,3514649),(855,3547417),(856,3186971),(859,3318043),(860,3350811),(862,3416349),(864,3514653),(865,3547421),(867,3252517),(869,1824111785142272006),(870,3252519),(871,252559716987521837668862312452),(874,1144034165945630846),(875,3481897),(877,3547433),(878,126035017979635242799349786),(879,15436669071),(880,1783483730447679532),(881,14499618272979467206722),(882,1819512527466643500),(883,1842030525603495980),(884,14794766178158820032578),(885,32038674262801896899411984),(887,13209264929842041069615),(889,292768064666484758),(891,2531609),(892,76473782525626025237815458),(895,3547445),(896,50583239196677),(898,3449143),(901,2793753),(902,14942340130748496445506),(903,218259904036963),(904,1878068121400131634),(905,208915598762076),(906,8080520668986196787340),(907,292768063391186961),(909,1711436584052072507),(910,80273342496875),(916,3547457),(917,10330654112321108541506),(919,1535763210618421277),(920,3318111),(921,1860056471401144342),(922,1148557009174061263),(924,3449161),(925,71333560125763489279221905),(926,572025878663061566),(928,1945622115810689074),(929,1927607717301207090),(930,14610298737421724516418),(931,981897982156013608),(932,1026900988382969956),(933,80273342496852),(934,864771401797632064),(935,262472305868950137102397882384),(936,15034163287),(939,210015244632123),(940,1135037963283333292),(942,623991603678498999639297245341),(944,5839167558),(946,3449175),(948,235851083325462),(950,119688268305299409180672066),(953,1148554809681158358),(954,140204712845519),(955,1134987379439861884),(956,1143994578694602878),(960,53332622319624),(961,1148554809681043553),(962,963850593599782998),(964,1035908187637710950),(965,1008886589873487968),(967,89770933433650665040101414),(968,3121509),(969,3481957),(972,1040455772025454726),(974,3449191),(975,3481959),(976,53332488101896),(982,1022439175633813654),(984,106115221438621),(986,139103523487844),(987,3457034751262653465548172257791866849957298180),(988,1860053722890649650),(989,136354073264332),(990,572025878461734977),(991,50583374045225),(992,549959944310710296518036129784936180318273),(993,1139537714083315900),(994,1139516821281816738),(995,1144039658134085701),(998,15385147558010427047996),(999,1013430876934693071),(1001,4685936917165254262831),(1004,3137893),(1005,8302034753247350751377),(1011,88514981232656),(1015,980554901272097694701622673437),(1021,15089914069593136472110),(1025,140201692881072),(1027,7674638256168252833927),(1029,9261301474976778084557),(1030,846777897163571333),(1040,13691822245),(1042,1139547607808778304),(1044,139103322087600),(1046,999919528296767638),(1047,1860034479557951510),(1049,572010484829167681),(1051,139101979811997),(1053,1148556458747240655),(1057,1477236208819634217),(1059,140195182403647),(1060,32039670540121858879045636),(1061,436895898468384797),(1062,3800484180132679155720),(1064,9408807865323961450646),(1066,7564052382712339865754),(1071,154487558414404),(1078,2535563670948496279326200072478766),(1084,50583239688200),(1091,4685909894469455093782),(1093,16912449623),(1096,436895897662758920),(1108,3837359667078345818120),(1110,229254349103172),(1112,1878047778421571637),(1114,140204712902846),(1115,1013416031379914917),(1116,9335065917328413073570),(1117,8449626707038980866180),(1118,37782769078483210838769672),(1119,218257487486980),(1121,136349240836228),(1123,1720444883154198590),(1124,76771438557433324471173196),(1125,123314344747336099095494722),(1139,186923755413586),(1146,32038969451239472898433028),(1152,28789882897),(1157,7221260807318735326679160785797124),(1162,170428463538214),(1164,14093884496543895789647),(1166,1878056575655444533),(1170,1540287703718486098),(1171,2892057),(1172,106115624304785),(1173,828761848849604741),(1174,102770058298488782059905053),(1175,1720444885033271358),(1176,1540282755446382614),(1177,114860497212369227316109380),(1178,3416421),(1179,51682885550102),(1180,20670021685),(1181,3383639),(1182,1148557008100360354),(1183,3383607),(1184,2547993),(1185,4161183766),(1186,3416445),(1187,4612235510914550038588),(1188,1945624866200600641),(1189,9408654724793481052317),(1190,2293847),(1191,4612235516959917588540),(1192,1400675013006606377),(1193,1139534415682797725),(1194,1589840493758890006),(1195,1544804497485185046),(1196,1540282755446104086),(1197,170428463489046),(1198,140204713017564),(1199,13023838211936069525533),(1200,3383679),(1201,3137917),(1202,1387144422915194909),(1203,1387154319325175837),(1204,126456656355462),(1205,1139537714687090857),(1206,31435797926119403896061988),(1207,130300450209876),(1208,123709756670109),(1209,9150598491436335333533),(1210,136350247157824),(1211,2531613),(1213,262472306053458114634320543810),(1214,3579091739247999860758),(1215,3137889),(1216,210562987049040),(1217,463918596079779862),(1218,1148544913472061602),(1219,3449141),(1220,16710901847),(1221,140204511518913),(1222,76473081477291978419093661),(1223,1071986469190279349),(1224,15385052987366524493860),(1225,3416405),(1226,1017933924859789459),(1227,139103590695108),(1228,3514721),(1229,864776898751397949),(1230,292768064666509362),(1231,1391648023146627120),(1232,3449173),(1233,169881056804944),(1234,139103724937379),(1235,1139534965237276850),(1236,1144006668691431464),(1237,572008834085126182),(1238,571992890830897190),(1239,1585320401255923739),(1240,139102583586856),(1241,572010484829003824),(1242,20669964324),(1243,139103590645948),(1244,139104060145843),(1245,68725181423645),(1246,262470492037476332793191841836),(1247,1135026966690889852),(1248,846777897163399315),(1249,17114579119),(1250,1139548159443738805),(1251,169329153187869),(1252,76471679389618445088997536),(1253,69825498636373),(1254,1135043457620082738),(1256,3416373),(1257,139102986543292),(1258,139101979771037),(1259,2793781),(1260,187470289715236),(1261,3136315825087020679204),(1262,16980574422),(1263,31435797993682746101760036),(1264,436899747094724676),(1265,3514709),(1266,16711590057),(1267,1032518465439133596885661024309),(1268,3383655),(1270,139104194699472),(1271,227055460081726),(1272,9335065933273479381197),(1273,3210102802481169088534),(1274,1017933926738911410),(1275,15384967400829850394653),(1276,1139548159779184797),(1278,139103724937437),(1279,10478313637150787346444),(1280,1860056471401144358),(1281,2515281262251981731506388558430236),(1282,37783433354946639397535773),(1283,4612235510911798231069),(1284,8523409190731657134287),(1285,1391681012522254396),(1286,14020097521897922011165),(1287,38388006873149807557754918),(1288,1396185707835703334),(1289,4686035995257544884284),(1290,1477236207812902953),(1291,163281503690788),(1292,1531292599561445461),(1293,93702598165043754723098630),(1294,8191210155471317213326),(1295,274854729019115366590001463342),(1296,140202699489376),(1297,4686036005155297280085),(1299,1720444885033402462),(1301,1139534415212552337),(1302,3137847),(1303,4686022485557972975654),(1304,32947139744644019507281964),(1305,139102919516317),(1306,118209647976595),(1307,1139514621721690274),(1308,37782916814591228576940092),(1309,4612235510914415722556),(1310,572024230267854908),(1311,1013430327178879111),(1312,140204712960220),(1313,1535784652907249672),(1314,2293779),(1315,175930383802416),(1316,140204712779966),(1317,170428463489062),(1318,1139514621251829917),(1319,4686022487209388245054),(1320,76774980764684476340158606),(1321,126034501659974905484714052),(1322,136903694753973),(1323,1139548709803647145),(1324,1148548760823152785),(1325,55528894382121),(1326,1396185707835727910),(1327,4095636594410358423596),(1328,1531277205324840989),(1329,53332622835753),(1330,1711437685778513980),(1332,194068164886588),(1333,3579091739246523301948),(1334,1026926273861558336),(1335,693284809305732363441989500946),(1336,125909249663172),(1337,869291495843684413),(1338,27917467656),(1339,119697677108564913964982318),(1340,122408425186410819356295234),(1341,1071976571437711533),(1342,15973613741),(1343,18790817814),(1344,1139536614907093149),(1345,1441220604597764125),(1346,14564376673),(1347,11275468809),(1348,63144820938417884861338469122250555396),(1350,101716705206406),(1351,1148555905367113890),(1352,17114833071),(1353,15385147574503101579341),(1354,140203236532443),(1355,122113314269300151913250860),(1356,68725315739701),(1357,572025878327337020),(1358,1441256895997812796),(1359,3514697),(1360,10920927384338228887560),(1361,869295894964748445),(1362,18791718920),(1363,3407880),(1364,15973589168),(1365,1441220604597739537),(1366,6493974569610130817159),(1367,1477237858892283921),(1368,1531279404817883218),(1369,1787965337157812228),(1371,69219341839917903522791509),(1372,186923755470933),(1373,14021056788618216644668),(1374,2433032),(1375,563000536660934709),(1376,563000536660975669),(1377,95668787273862),(1378,193520556744781),(1379,3407913),(1380,869298093920936096),(1381,1396185707030372393),(1383,3547447),(1384,27449819202),(1385,2891798),(1386,55531041890345),(1387,1711498158918287452),(1388,107598382910851810972803117),(1389,3726481021160122531862),(1390,1139547060267884750),(1391,869298644079460514),(1392,851279847053607069),(1393,1711436584052219964),(1395,12987985065750416695304),(1396,139103590695076),(1398,53332488617992),(1399,11363757328498919055401),(1400,13691822215),(1401,20871036936),(1402,209460522270756),(1403,50583239802902),(1404,154487558414418),(1405,1139536612960993444),(1406,1008928926910218396),(1407,140204713033918),(1408,16711942358),(1409,9335115476714180485128),(1410,13023838211936405069853),(1411,1139516820342235293),(1412,210015244501051),(1413,1071983720075215016),(1414,1333121018595975206),(1415,140203706269883),(1416,1013428677844246688),(1417,2535603289261842402432283144724521),(1418,113260906021007),(1419,1441187618913329169),(1420,140204511707361),(1421,1040454673789214919),(1422,1333122667527872550),(1423,163422896224259110650398244873),(1424,1531292598621872157),(1425,136904298913976),(1426,1139547607807819828),(1427,9408708773487171616928),(1428,936844940499099784),(1429,1531292598487629853),(1430,38387896273771601955954735),(1431,127008962560166),(1433,1873554624960036872),(1434,1013430327178879174),(1435,139103456428220),(1436,139103657705574),(1437,1139537164662710374),(1438,14093884496541143916583),(1439,1139516821416157346),(1440,3136315816840482070533),(1441,68009198625294443101831325),(1442,864795044384989340),(1443,314470321470415540720478142508),(1444,1013431976714281105),(1445,76472675527316920062967965),(1446,869298094524874912),(1448,1013428677844271264),(1449,1013428677844263072),(1451,1013428677172789405),(1452,8302021240249377882269),(1453,869295894897680544),(1454,869298094524874897),(1455,186923755429973),(1456,139105000005820),(1457,9335115454175535079588),(1459,1031448570488758405),(1460,1535796200598241372),(1461,140203706310846),(1462,1022420481855627428),(1463,140204511650014),(1464,93703115083779060013637654),(1465,15348186522466875359270),(1466,8449437547608159715461),(1467,262463238002884740209226858500),(1468,139103590449315),(1469,8301827554674377588872),(1470,4686035998008270356542),(1471,8781650092566125265041),(1472,1148544911525945506),(1473,6494006103054195196039),(1474,8301904129064263057570),(1475,130857387729094),(1476,1720444885033402430),(1477,1148539963723497629),(1478,1130533264211607716),(1479,1148539962448511138),(1480,1135032458745126981),(1481,572010485097603134),(1482,1531277205727518788),(1483,1139534415615606868),(1484,20804255763),(1485,1585336894333083677),(1486,1585336894333083733),(1487,84936373871278095961071669),(1488,13134644787616005505101),(1489,9408956492909435797708),(1491,170429872848918),(1492,22884458518),(1493,307041168527758110209454997532),(1494,140202632118434),(1495,140204712845505),(1496,1878056576125411410),(1497,13208337187768711561257),(1498,4685968442362645954608),(1499,121501739679752),(1500,1477290084553752584),(1501,136354408882380),(1502,981897982156210240),(1503,1720545490481061935),(1504,1337625720956297257),(1505,1396185707835727894),(1506,108211847831768195333365839),(1507,1139534415614607388),(1508,1387164214124494853),(1509,3137817),(1510,1585335794821406800),(1511,193520556802127),(1512,136353871487108),(1513,1720444884831576111),(1514,572024229797994543),(1515,139103590383803),(1516,31434469665955660219686920),(1517,37480722203628425615786028),(1518,17114554558),(1519,140204712927439),(1520,12544263402266236141574),(1521,32038895664264827462058000),(1522,1639378441399271473),(1524,229254953082962),(1525,1117016417142833309),(1526,11252991316006586122306),(1527,170427591024662),(1528,1396172513696170031),(1529,20671078453),(1530,14020088501504192159789),(1531,15237560097920201842711),(1532,1004420927289540672),(1535,102769025321361849212117070),(1536,13208337187768711766095),(1537,1135029716073300092),(1538,140203236393136),(1539,13134568226422474448964),(1540,1878056573507878953),(1541,51509735027119074660946957828498800644),(1542,1148557007630278818),(1544,129756332138641),(1545,21103746043025966528323443807335579714),(1546,881516070503235683983752314957),(1547,1477237857751449641),(1548,14094897809210108289103),(1549,1441221708136063035),(1550,14905446628856040898589),(1551,18791145541),(1552,119688342092277903713206338),(1553,1026940575633997924),(1554,562996687229132808),(1555,1148555359436914878),(1556,139102986657980),(1558,15680200863405396246536),(1559,10367538570177045381128),(1560,140203236311206),(1561,999917878962077719),(1562,477437091543064605),(1563,14093884496543492988990),(1564,1603340298196131925),(1568,7674638256168252850309),(1569,1139547059999326365),(1570,932341890627543180),(1571,127008023109777),(1572,9408978983966718836893),(1573,269902968788186869195566759980),(1575,76471494859125663271723153),(1577,14905446628855839596585),(1579,981902380337037398),(1582,1531279404817883141),(1584,31434469665959508711882760),(1585,1148554810150936802),(1586,136347831246941),(1587,55531511914504),(1588,193520556802065),(1589,14020088513050138124341),(1590,4685909895568832315421),(1591,3137544),(1592,14905446626656480772125),(1593,35738289143816),(1594,131407076188294),(1595,53332622835720),(1596,16980418748),(1597,53332622934057),(1598,14020088513050138288205),(1599,35738289143830),(1600,193520556818449),(1601,139105000005852),(1603,1148539963723579554),(1604,139103590645979),(1605,127006881996969),(1606,139102919237789),(1607,14020088505352483135548),(1608,999917328870719511),(1609,999917328065020051),(1610,563003285440069640),(1612,1148548762367148230),(1613,1148554809681100897),(1614,1013428677844271297),(1615,197366498344998),(1617,3514409),(1619,1139541010806202530),(1620,9408839380625144430749),(1621,8818584123006264868998),(1622,62870636653085369849487496),(1623,125909249466541),(1624,1121527164602957921),(1625,129757876101284),(1626,129757876101316),(1627,105565532782645),(1628,1121527164602982497),(1629,37480722203628425615786021),(1630,10810269458237556883522),(1632,180875837481028),(1633,8449437547608159789189),(1634,14020966716625669070893),(1635,186923352809557),(1636,9408974511706863960236),(1637,188022327492678),(1638,1126026915805282482),(1639,32988906012694),(1640,50583239688214),(1641,436895897662758934),(1642,4686035991409254170653),(1643,1531277205324726301),(1644,12655038445049581412374),(1646,4612068869479248314397),(1647,140202632265903),(1648,1013431976714305681),(1649,8301967182757513920662),(1650,1148548761964372158),(1651,140202833731774),(1652,8302007724501015724182),(1653,139103590383780),(1654,119860593524820),(1655,9408654726442077364369),(1656,436895897662857245),(1657,17114456254),(1659,170979897286678),(1662,11400556267445663997988),(1663,486445391383273513),(1664,38386973823958132034338845),(1665,76473265994280557752893597),(1666,1720444885033271361),(1667,1914087020935282696),(1669,1878068121400131637),(1670,8302034753246813757597),(1671,9408979015306290364578),(1672,16711950551),(1673,1148541614534819985),(1675,169333179818037),(1676,314468809833471633322033012780),(1678,1040453574143393927),(1679,1819512527936544812),(1680,9335183031808640229538),(1681,4026966038),(1682,140204444541154),(1683,1139547610292125864),(1684,18790662161),(1686,14314894102872073764880),(1687,1387177408264028189),(1688,1130525566757953671),(1689,169333179719709),(1690,1139516820744904864),(1691,1071986467646464175),(1692,127008962543780),(1694,4685968444013859700798),(1695,1396185707835703318),(1696,1013411633064902817),(1698,140204712960188),(1699,62871706577752443885592712),(1700,7563957791726800871560),(1701,123314344747334449559617602),(1702,1148541612991152304),(1703,1139534413534576724),(1705,6308945990),(1706,13134550210374361849892),(1707,18790817809),(1708,140204712763580),(1710,108308070047752),(1712,186923151433747),(1713,136903694753961),(1714,140204444541157),(1715,1639370194458083389),(1716,1013430876934627488),(1719,6912983127),(1720,31435797993673398306619428),(1721,14316060564862980653060),(1722,56631023558741),(1723,1396185709312221237),(1724,140204712927422),(1725,1540287703248683030),(1726,140204443983974),(1727,6004316231099598000573751083728900),(1728,1148555359436914863),(1729,1013431975707672733),(1730,136902083936309),(1732,2576128491667288936085707345477676),(1733,169328817692725),(1734,193520556818509),(1735,12545173129390964834357),(1736,262463237744553761983627837444),(1737,8412679160296561352741),(1741,1008926177124515936),(1742,17114456257),(1744,139103590547632),(1745,9335115473968086614172),(1746,1387164214124494889),(1747,20771398479259925572409333558976823340),(1748,1648378493358686257),(1749,136352395419820),(1750,170430141284405),(1751,130857387704359),(1753,130857387704455),(1754,262463237744544753136515039236),(1755,1396172513494868009),(1756,186930197921877),(1757,139103590645924),(1758,13691822229),(1760,8707894651362471149736),(1761,95668787273879),(1762,136351857418281),(1764,76774980796219570276008071),(1767,15385147574503235821645),(1768,65894242622850078675615876),(1769,58488607987598038720321357927275839532),(1770,13208422760010325221414),(1771,175926222913583),(1772,484582695638971730457588180224453869322289),(1773,63475284052849770200481939),(1774,1071983710746165256),(1775,14020088513049668362285),(1776,76472970796820940098805928),(1777,945862663279975253389777682526),(1778,1711436585125814331),(1779,1720444884832075841),(1780,9664364553),(1781,9408956494009283035293),(1782,13134568226422474448981),(1784,7121289985950399873184),(1785,227056332455986),(1786,1387144422915153961),(1787,89464532510089730620424200),(1791,9335079443514820132892),(1792,139103590449316),(1793,1062963875161890992),(1794,9334921800490532733085),(1795,1711436585126035507),(1796,626473226191606417275875508384),(1797,140203236565158),(1798,16979877975),(1799,463926292795531286),(1800,9408974510600371904551),(1801,1139547610023395491),(1803,1139530566855147724),(1805,123709958094993),(1806,14905446628856040955950),(1807,1035947774888738918),(1808,140203706310878),(1809,115464222261428487545389103),(1810,1035947775090065607),(1811,106113677393948),(1812,194069977014277),(1813,1148544913740849359),(1814,21104029996757999467943174895263260718),(1816,6198808639032118452264),(1817,188022327492615),(1818,13134550211474074664996),(1819,76472823227379098217324640),(1820,1950115267862741039),(1821,102266461036706),(1823,9335065917328412975266),(1824,1148540514217754688),(1827,11363649248705133297709),(1828,9371648620262064889941),(1830,8449626696043126374533),(1831,7121289990348245057693),(1832,140203236565127),(1833,1010196854899879905402200621122),(1834,1013431976714690720),(1837,76473265994265715688210594),(1838,7121298999747663904928),(1840,56825896815999337094086789),(1842,16644177929),(1843,55531176370217),(1844,102769025321356900939972684),(1845,2576128491667288936085706875715628),(1846,2535563671855448907461402672087084),(1847,127008761045158),(1848,423386199433224214),(1849,67103352950414751847989380),(1850,5387052824449413554269),(1851,2793559),(1852,68009198652320438912565405),(1853,68725315903517),(1856,1720506464261365885),(1857,123709823770784),(1858,4685909891720541642774),(1859,1076487319165960318),(1860,129756332417199),(1861,8707894651362471190696),(1862,3800421128089433776150),(1863,8412679167448890220630),(1867,106115221495971),(1868,126457864577158),(1870,9187491980683735875782),(1871,1121520016703365301),(1872,56825896815999337094086801),(1873,8302007728900404797575),(1874,122113314174702019280207913),(1875,1121527164602835041),(1876,76771438516895427783442461),(1878,9372080965826292457557),(1879,193522435891277),(1880,127008962699471),(1881,3407894),(1882,27490341011464),(1884,1121502421430059165),(1885,35738289143861),(1886,69823350931509),(1889,435582533303409925842092692381444505698345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a285c50b1ca9 0x267c13f476795be 0x315a3b7c26505ca 0x19a3e4c4d709ba) (w 0x24e403347eb861a 0x209e16a883915be 0x42418c0431199 0x32ba41fca3f1d46)) (q (w 0xcbc36e48598a9a 0x236a36ec63104d6 0x14346114875898a 0x144c611450d8a06) (w 0x256437948778a32 0x10b243dccd909e2 0x87c054409f813e 0x284216421f8882))) (q (q (w 0x28648385eb045e 0x2a204fc04b013d 0x1d240238051007e 0x1c1ce8904807f) (w 0x23bc43b88e109d2 0x8be46880810a1a 0x3bc129803f1845 0x48c50e812501e6)) (q (w 0x8bc03d80810252 0xfe420807f066a 0x1d2431e827305a5 0x22461181df05fe) (w 0xcd401f808d0116 0x1ec040807f1082 0x9cc08582d2807f 0x77c3a4863d01ea)))) (q (q (q (w 0x23404580891846 0x1ec040807f1082 0x3a1405040f5845e 0x144470821f11de) (w 0x1d2406c804700a6 0x3bc0ef80c71846 0x48c50e812501e6 0x1fc094884101ea)) (q (w 0x8bc468807b0102 0x2382028c03f1132 0x15c47780d91066 0x27c05484190882) (w 0x77c0898223043a 0x210419f89071132 0x199c3b487e280af 0x18a4220842d0b9a))) (q (q (w 0x1c419890511de 0x294406380d911c2 0x226402b81d71b92 0x210419f89070646) (w 0x20cc4b888ee80af 0x20cc477844b120e 0x241c468803f1132 0x210403f8051067e)) (q (w 0x36447080811846 0x15c61180f3023e 0x8bc46880810252 0x15e03f8051007e) (w 0x15cc067803110cd 0x1c482862911fe 0x199c1098a5e8063 0x1c9c3ea87e30c8e))))) (q (q (q (q (w 0xa9413580310ed2 0x13dc67b8dad0542 0x1c48286290f7a 0x47c06380d711c2) (w 0x4a402b874901de 0x2264117807b11a2 0xcfc4838323007e 0xc6420807f00a2)) (q (w 0xb2405d81090961 0x77c3a48461059a 0x22c04481191846 0x144018811b011a) (w 0x1fc040807b045e 0x53c10240319082 0x31ac20b8c4a807f 0x25843eb892f0cce))) (q (q (w 0xbfa028c6f50dfe 0x3c40ff40578672 0x2104023811f0103 0x110405380a50a1a) (w 0x136426f8c23011a 0x28740ff409f825a 0x1104420850d014e 0x137c611808d025a)) (q (w 0x432050c03109b2 0x9c05081f50102 0x29c05880a50e92 0x308c04680310882) (w 0x4b426f850d09b2 0xc6018809f1082 0x1942040c5171745 0x222c475409f84da)))) (q (q (q (w 0x2960318be28143 0x119a053c0d116e1 0x9640e140b18986 0xa8c6f9820e8177) (w 0x3446d682f1110e 0x114426182651272 0x1d543af86ff159e 0x61c56d40f58286)) (q (w 0x2b2c15c80a48217 0x67c0d6859d03d2 0x33fc0d58bc112a2 0x61c13281570b2a) (w 0x9944a88db6814b 0xce42dd81408237 0x1d720a0c353066a 0x17c4745419f86ae))) (q (q (w 0x6b62ec81968357 0x75e69786f701c9 0x2bda107c8bf1841 0x42c469421d8c16) (w 0x2344132800101a2 0x87e13b8861119a 0x297a117c9271799 0x19fc0334253968e)) (q (w 0x42e132810a84b3 0x86206dc50301b5 0x8442e8818b0dde 0x2efc10c426d8662) (w 0xcc410885d10316 0x866288882c8423 0x2ffa139cacf174d 0x10a408e42c9979e)))))) (q (q (q (q (q (w 0x39b4233411d8242 0x130c265880e86af 0x34844fe8c828853 0x27f4693442d92d6) (w 0x118602a85fc8883 0x14c09244b18a72 0x14361fc85fe80a7 0x15847458035071a)) (q (w 0x26f42188a628bd7 0x362a31ec2331d86 0x2e7431e865185ae 0x1c9c3c38df5158a) (w 0x1a9c35686af13a2 0x5231ec06901ca 0x1244059475d932a 0xe261c4800a9067))) (q (q (w 0x23e243ec60518d5 0x138432e487f80e6 0x1a9c25986889103 0x1b9a344c0e510f2) (w 0x21f413f488385d6 0x2216284895290fb 0x221e40780071021 0x26c44708ad51199)) (q (w 0x226456a88929113 0x227e56a8814911b 0x19a46bcad51209 0x2b5448349278046) (w 0x2daa4a9c87312a3 0x2c624accd250bb2 0x25e669285d90c1e 0x2aa24cac9e500cd)))) (q (q (q (w 0x31da4cfc58f036a 0x138c67649cf80ca 0xe842c749eb89b6 0x6e407a49fb8bb6) (w 0x2876003888b01eb 0x22941578139014d 0x1c2437e893905ce 0x3447548769103e)) (q (w 0x124c13280071116 0x187447689e500ce 0x72c7438196814f 0x23b2512c3790f8e) (w 0x12ec46447618ec2 0x1c44587bf099a 0x23b405388730726 0x18743b084930a3e))) (q (q (w 0x21cc47680d11ce2 0x12ec23b40a7814e 0x1efc3528151099a 0x11440838a7f0b0a) (w 0xe4e06880071116 0x50e00381431115 0x1423bc38d1175 0x344464a88fa8ec3)) (q (w 0x26d40a78d3906f2 0x2b5448380a700d2 0x22ec65186fc9177 0x248c22089529177) (w 0x1f1a45dc19b1176 0x358a464c379196a 0x311c36a49538922 0x21e403288011466))))) (q (q (q (q (w 0x29460c98e6e9453 0x12cc2a98a63966e 0xb9440f89d51452 0x1b52514c85705aa) (w 0x97411d840b1466 0x335c40088cb103e 0x278c2e48ad11572 0x24e448e86fd0d4e)) (q (w 0x10b448387c71452 0x215c08381b91246 0x3e445280a71236 0x23ea36ac8bb10e6) (w 0x29c36a88bb9a22 0x28a668880a68dab 0x27d44918a251929 0x2b840ef8c7904de))) (q (q (w 0x1a442b8caf0bba 0x11bc01181970a9a 0x23ec36a8067014e 0x1b544ca4a679452) (w 0x77a533ca6710e6 0xa1c2ee8a2513ea 0x232469c81fd0c3e 0x21cc034889106f2)) (q (w 0x215c2a6819713ca 0x207c36a8067014e 0xa1e51488fb14ce 0xa1c01189e510e5) (w 0x1b540338a2911f6 0x6f2053c0a708de 0x2372143c1930486 0x1bfc69740a7814e)))) (q (q (q (w 0x9745548e408dab 0x1fb405385d91936 0x1e1c04e852a9193 0x2324694843b0d5e) (w 0x352464c0a701a2 0x99406887090dfa 0x9dc000888a81ab 0x37c35389d11a2e)) (q (w 0x1932464c8c901a2 0x1a9c35689450e4e 0x23244ca464d85d6 0xb9c75d48c981f2) (w 0x28a628d8238944b 0x5fc4b085c70b15 0x18a45328a0f0f96 0x299e4b08de68b8f))) (q (q (w 0x2f823c1c783014d 0x264c685870f0eda 0x6ac02a470f820e 0x14d4187476d8a9a) (w 0x187430f854d08c2 0xa8404f82a488c3 0x1794672409f820e 0x287c25086a28a6b)) (q (w 0x1d62351c41714be 0x15602a8b0b039e 0x39ba3acc2ab1bc1 0x1f0c2a98b37006e) (w 0x27405340378626 0x287e0fb8e8a813b 0x29a1d4c3a91a71 0xc8c1958a5f852a))))))) (q (q (q (q (q (q (w 0x2ad61bf88609517 0xd0604583410245 0xd044a58ae11d41 0x252a566c0bd01de) (w 0x4361a0810d00fe 0x1a94567805f1511 0x20bc3b5871f0f96 0x114419580d11996)) (q (w 0x2a261768a3c80bf 0x21c256dc00b1ba1 0x14743374adf9c62 0x204454488948a3b) (w 0x34438b4a898c52 0x2b7e56f885a95cb 0x2bae44a82ed1021 0x2b964708ae50fed))) (q (q (w 0x219a58cce8f11bd 0x2382598c8ef0046 0x111c29e48319062 0x15643c9860c888f) (w 0x156621788428a7b 0xe260ba83891a71 0x29bc1e884311a79 0x18365c9810715a2)) (q (w 0x19ac1a782371d85 0x1ab44b087270eae 0x29be19581070d4a 0x29bc53f80c90c19) (w 0x105c4bd4a6f8656 0xa2e1458032882f 0x1d94152868b1995 0x379c3f287df159e)))) (q (q (q (w 0x1f92345c0d10656 0xcac6f3868b04e6 0x43c26f821684e7 0x344139410f825a) (w 0x224c2108808842f 0x43c544821710b6 0x177465581df0aaa 0x21640a485cd0bb6)) (q (w 0x34940538629055a 0x1874249861f0516 0x1182087c0670a9a 0x34e210bc54d0962) (w 0x1414485630d2e 0x21fc10b8cab021e 0x19c30f82ad0882 0x43e30e84930a9a))) (q (q (w 0x225210bc54d0751 0x204a139c893000e 0x253c6cd82ed01e6 0x49c4c785ad0b72) (w 0x18a41958223044a 0x2c2c58d84830902 0x15345c381970b16 0x1874248806713ca)) (q (w 0x18a46378de6832f 0x65c2e68d25014e 0x2194034854d10fe 0x1874248806713ca) (w 0x12444f288970882 0x43e30e8067021e 0x195c2d68a53158d 0x1f0c2c484b30c1e))))) (q (q (q (q (w 0x32346cd8b1b0bb6 0x30d44098319034e 0x187c15688650b32 0x233c1bf88f300ce) (w 0x1874248810f11de 0x176428d8e20832f 0x324429442259a4a 0x16240bf86150517)) (q (w 0x16c2e543a98b1e 0x1abc60d82331732 0xcac0838729159e 0x13a42e683a88963) (w 0x28546828de70722 0x15b4258873f0fca 0x89405386290656 0xdfc479886500d2))) (q (q (w 0x21fc30e849111de 0x225c0cb806713ca 0x43c30e8491119e 0x2d7a112cb01032f) (w 0x5fc61845559326 0x10c4f288628b97 0x338227dc06709f6 0x4b457284e90062)) (q (w 0x25e4053832b0f7a 0x222c4c98b21102a 0x23844ca8867000e 0x2654433806914ea) (w 0x13ec44c88e101a2 0xc60cb810f044a 0xc8c1958959014d 0x23340688a74844b)))) (q (q (q (w 0x17344a444fb80d2 0x349402a8acf014e 0x182430085470542 0x1f9421b4055844a) (w 0x17342ec8acf014e 0x16b42d885f5013e 0x2bcc04f4437844a 0xe0c21b855b02a6)) (q (w 0x66c46a864100aa 0x112c03488d10b32 0x34411287170fe2 0x17745cb831680ab) (w 0x15443f8ddd0bb6 0x20d4033861f044a 0x24d44678069119a 0x2794430405589f6))) (q (q (w 0x65c018889300aa 0x2252018c067021e 0x1cd202ac8970922 0x19fc018409f8bca) (w 0x43e4c4803180ce 0x2a1c0728bcb0cc9 0x189c42a84e90252 0x173430d82d1091e)) (q (w 0x3ac400883a515c2 0x21640ef826f13ea 0x188465c85dd00ce 0x147c30e8493074e) (w 0xb4a0cbc54d0062 0x9bc57081970c22 0x1774033885903be 0x376a0cbc0311972)))))) (q (q (q (q (q (w 0x11fc241837305a2 0x27d41c481970f32 0x21642a681df04de 0x18742498eb100ce) (w 0xc465c85dd0a3e 0x5341c68d38832f 0x65e0cb8009028e 0x25843938bd3148d)) (q (w 0xf4456886a50d5a 0xbac16d84f3137a 0x2e45c98a13149e 0x218419584c30c52) (w 0x219c42d886b10e2 0x19c08381970046 0x65e08782590062 0x24fc232860b1421))) (q (q (w 0xb4e35386a51326 0x79c5df82b91755 0xfdc4b08a47069a 0x1df43bd8729159e) (w 0xf4456284350f0e 0x195c2d682d315a2 0x16240bf84b30c1e 0x2c6c2ed89fb0f86)) (q (w 0x21ac5c98ab50816 0xcac43388610e8e 0xc640d38c8d0046 0x65c32088250882) (w 0x187403381070926 0x43c07e80310a3e 0x26540188a5f04b2 0x3444f780b4821f)))) (q (q (q (w 0x65c28d8b18832f 0x43c191851f00ce 0x13a432f81ad132a 0x11e20cbc0311936) (w 0x2ef456786af07c6 0x199c13789f50fca 0x224c2e681131446 0x3ac42a68cb90c52)) (q (w 0x209444a80231146 0x19c083889d10b6 0x65c05383230062 0xae612c810f132a) (w 0x2b6a169c45d0925 0xe263ae83838022 0x21540948a8701c9 0x3334169838914e2))) (q (q (w 0xc428f861d0a9a 0xb14033826f132a 0xb1608782cb059a 0x21ac43080b90c19) (w 0x2e6416280231662 0x379c3f28acf0d5e 0x19c2e685db0226 0x43c4ca83230a3e)) (q (w 0x18a401882b904b2 0x2b42162c197014e 0x293c27983d110be 0x21845c984c30172) (w 0x8c598886b156a 0x41c31482c51972 0x2654191851f00ce 0xc40cb80a7021e))))) (q (q (q (q (w 0xf8c1c48ccc858b 0x29bc13782cd13ea 0x32e446d85cd0226 0x23ac0118eb10a9a) (w 0x43c0338871122e 0x29c15c8259132a 0x44e1628031032e 0x311c28c8a870751)) (q (w 0x8c3a38b1b0bb6 0x69c2208c8d0926 0x147c30e80670226 0x43c4ca83230062) (w 0xc428f861d0ea2 0xc428f8b00821f 0x10d440c8a6e8227 0xd3429682ed1336))) (q (q (w 0x1f943f187291332 0xcac31484291bce 0x22441bd8a6e832f 0x65c40e891711b6) (w 0x6b4053419780d2 0x173412c810f032e 0x8c22080311972 0xc4033811308de)) (q (w 0x77c13789f4832f 0x176c2ee81cb177a 0x22441bc8d3902e6 0x65c41588091126) (w 0x1a4011854d1972 0xc412c810f00ce 0x28f2011c11308de 0x21c456f80a70c52)))) (q (q (q (w 0x32e42208d250b9a 0x2720cbc85b0a9a 0x1df43a28527173a 0x10d42188061117e) (w 0x212c4488cd31326 0x65c5988ab51572 0x96428f8067020e 0x2014262886b08de)) (q (w 0x8c4308031021e 0x308429340238226 0x1e4c3be82691872 0x264c0648435077e) (w 0x334443c89e10eb6 0xc61bf81071572 0x32c2011c9950045 0x1314164409d8f5a))) (q (q (w 0xa8c1918536821f 0x1a4a089c2651496 0x3941718bbf0346 0x28441a682d7148e) (w 0x3aea0cbc2650656 0x19f40c741a385ca 0x1dbc4fb82090d4e 0x140c027418f820e)) (q (w 0x3a0c2de8c8b18ae 0x13840968d030aa6 0x31c066818f110e 0xcac5e18a111732) (w 0x20c41bf80f900aa 0x2a1446f88cd1112 0x238441c82650ad6 0x13e01182770002)))))))) (q (q (q (q (q (q (q (w 0x2cdc4438a510aa5 0xb5402a89670966 0x247407c88e708da 0x20e4466888906fe) (w 0x8c13b800111c2 0xac20d6c99313a2 0x9dc30f855314c6 0x2a140d642b98046)) (q (w 0x343a027c04f0e06 0x29c24981bb0f92 0x9dc0008839009e 0x322470b404f8046) (w 0x14cc1878427035b 0x13a0ddc04f0926 0x36bc08941ad835a 0x44a162c4250846))) (q (q (w 0x2cbc2c4817f0856 0x24e437a893f058a 0x153405b865905aa 0x350205bc02304ee) (w 0x17a42c5830f0326 0x6b405b863703be 0x171430f88390376 0x402784930a9a)) (q (w 0x370205bc02304ee 0x171405b85c3085a 0x9dc000854d1072 0x13c4fe804f0046) (w 0x269421684408003 0x2a8460486d2809f 0x1fc205bc26500d2 0x12cc4f58c69188e)))) (q (q (q (w 0x68c16a880f0572 0x233c41a8265135a 0x1c244cc832b0922 0x218407c889314ba) (w 0x402788d1016e 0x28cc67640b78046 0x203c4f58d030b7a 0xac4449832b0346)) (q (w 0x187c011883504ee 0x405b817f13f6 0x3e452d8860816f 0x8c13288d1016e) (w 0x329c49440b7809e 0x24e411d82d51b46 0x1d7c54386ff04be 0xdfc55c88231122))) (q (q (w 0x44e26280fd15aa 0x61449c82dd04e1 0x24fc1408a6108aa 0x1a9c35289d11326) (w 0x23fc433806901ca 0x44e13281070226 0x21dc5838dc3091d 0x2c6c4fd85db1d4e)) (q (w 0x205441b8a331846 0x3e402780010922 0x311c5438878835b 0x20dc01b87470966) (w 0xdfc41188051466 0x124408981ad15aa 0x8c05b804f0002 0x2b54432403781f2))))) (q (q (q (q (w 0x3e401b811391de 0x13c00084910046 0x1945db4037816e 0x311c64587f50aa6) (w 0x26320d6c83d1636 0x6b46cd81bb89c6 0x28420d6c83d1466 0x1c0c06480cd031e)) (q (w 0x6b440989f71286 0x9942b588970656 0x1314018418f8336 0x9dc158837f031e) (w 0x124405b80370c3e 0x2720d6c0230002 0xd1c5de8b1b0bb6 0x2404384409d8922))) (q (q (w 0x31c0bf87ed0546 0x2ef404e89fb188e 0x20ac4048a330376 0x9dc158800104ca) (w 0x348204ec61f0046 0x16fc2de8b1b07c2 0x196432e87c30c6a 0xc44ce84b305aa)) (q (w 0x272162c2650656 0xdfc0c782c5035a 0xac405b80010922 0x187c0118277006e) (w 0x311c1e187f6813b 0x6ec15c8c230966 0x68c16a88151466 0x23bc44c832b133a)))) (q (q (q (w 0xdc158809d1082 0x124413282770c3e 0xde011804f0002 0x18407286f71791) (w 0x11545f48702813b 0x1b3445f8ab31436 0x25b44ed40b7820e 0x10c42e98d3c831f)) (q (w 0x30843a286e10347 0x6ee0ae818e835b 0x2dc5e1805d15e5 0x2b541328107117e) (w 0x196471b8812816f 0x18cc16a82e51ab2 0xb1628d893c8573 0x1bf44f1846d0966))) (q (q (w 0x3e444b82b91272 0x23bc56a837f10ca 0x15ac6be804f0922 0x401b80a7013e) (w 0xdc3c1404f8046 0x326a027c04f0002 0x233c01b80a70072 0x6000804f0922)) (q (w 0x65a01bc2d71339 0x13e4b086ad0e42 0x27e151894114fd 0x41c3708db5117e) (w 0x2be4201419784ca 0x6000861c8573 0x218a165c1b91199 0x281a166c8610d32)))))) (q (q (q (q (q (w 0x6c00186b50582 0x27fc08180c9019a 0x1ab436080e501be 0x34bc17984cb0dfa) (w 0xc3e0118265020e 0x39423683bb0a59 0x1ab44f18999068f 0x1ffc15780ba8713)) (q (w 0x164034806510e2 0x34e45c840bb8002 0x53c05d889106f2 0x1bf44b289b51146) (w 0xc3c46d84c50712 0x2ee011800104ca 0x405d81d710fd 0x292a187c02304ca))) (q (q (w 0x72415f80630d9e 0x1a7435980ed07ea 0x33445f8103020a 0x1bd449f82f3020e) (w 0x99469786fd0d82 0x115400f8a0501be 0x3374236860308a6 0x278c356856b09a2)) (q (w 0x8c1328d2f0dfa 0x233c68888cc8713 0x2ec43f830f0712 0xb8c0d640bb8002) (w 0x26745c984c105ae 0x41c19580b70062 0x19ba187c265013a 0x29c658860f1806)))) (q (q (q (w 0x448b8905061e 0x29c2ec856b0046 0x245c2b588a3061e 0x3ae400089050046) (w 0x214c4828ad510e2 0xc3e011800111b6 0x32ca1c4ca1f06c1 0xd8419a85bb0bd6)) (q (w 0x3e417f81ab0256 0x214c01182770bba 0xc3c65c854d0002 0x274449f804e8357) (w 0x123a027c6f50dfa 0xb4c2898e4d0b0e 0x158c1c689bf0be2 0x26d40a78d39042e))) (q (q (w 0x31c0668871009e 0x29c19589430c7a 0x41c2b58d250bb6 0x446d89170a3e) (w 0x32e42a6861d0046 0x207418781ab1146 0xdec68c404f8002 0x2c42368523093e)) (q (w 0x278c4cc8a270cce 0xa0437a86fd12c2 0x29c3148ab7029e 0x173409f82f11a4a) (w 0x994083854d1972 0x8c0dc889d0986 0x13b41988da68357 0x148c51386670c8a))))) (q (q (q (q (w 0x34942e680a70c52 0x256a169c1071962 0x114c3a28d19117e 0x148c32287430b5e) (w 0x1df456781070c52 0x2f244f187d51326 0x1bfc4da815b04ca 0xc3e2618ab90ebe)) (q (w 0xc3c0538bf91935 0x258444e82d30a8e 0x1f544c9877d0eaa 0xb7c4da815b13c6) (w 0x2ae43af86ff1272 0x226401184c30372 0x13c01181b90356 0x99452d41ab9126))) (q (q (w 0x2a2c5128022874b 0x6ae05d804f0356 0x2bbc05882df0531 0x27444c9893f1272) (w 0x99453f86a70d4a 0x90c01482868533 0xc2014c1cf0326 0x2a8c40788150852)) (q (w 0x29c1578e9704b6 0xe944304031809e 0x151c169428791a2 0xc3c4b0877d0faa) (w 0x21ac3aa899313c6 0xbc42618ad51572 0xb4e011813f05be 0xe040aa89d908d9)))) (q (q (q (w 0x264c2798be0874b 0x2b2c1988703145e 0x32406681971b6a 0x23fc43383a50532) (w 0x4fc17882df05a6 0x18a401882870986 0x13c1328107014e 0x1943f340318046)) (q (w 0x25620cbc34501ca 0x2a3a018c031067a 0x262c19e82ff0712 0x153401182770bce) (w 0x17ac2b142878256 0xa662a6802304ee 0x16ec17f83350cb5 0x37c2169c2990bba))) (q (q (w 0xe262ee85bb05fe 0x4ac14c861f0eda 0x66c65c802304ee 0xe96018880f106a) (w 0x2adc322814f15e9 0x29c14c86290b5a 0x130c011854d04ca 0x66c1d28d25074f)) (q (w 0xe96018854d009e 0x349407c83a710c1 0xc42a6804f074a 0x308a018c0bb0356) (w 0x2c445a8848d0832 0xae2027c0c70a12 0x4ec6b4844f0966 0x2c44611413b9412))))))) (q (q (q (q (q (q (w 0x8c56a804f0276 0x13e09c849116b2 0x14141d08c330275 0x2d640278b570e8e) (w 0x2012027c4910272 0x8c089804f113e 0x204c17f8e4e809f 0x254c1578e970052)) (q (w 0x13e0118277009e 0x21c19c82d31615 0x318a089c54d0242 0x1d0209dc54d050e) (w 0xe220d5cb4106de 0x44a143c2990be2 0x2e1c6d983a10902 0x6ac227863f050e))) (q (q (w 0x33409d80a70c52 0x29fc0cb80c70192 0x15ac37e86ff0d5a 0x21fc1328277020e) (w 0x20f42a685510002 0x3e4409861d10ca 0x1c52089c04f0046 0x1e641d08d9b0256)) (q (w 0x85c0178477000a 0x53c16a80331a72 0x204c08989b51272 0x13c2a6802304ee) (w 0x34444678d1101f2 0x377c3518de6809f 0x1f5c68284cd1c46 0x1bfc55f87210fba)))) (q (q (q (w 0x233c49c891d0dea 0x15ac05386290656 0x23bc4798265020e 0x21fc011889705ce) (w 0x12042e541138002 0x183c1128b6f1496 0x2474381861d1a4a 0x21fc01182e711de)) (q (w 0x225c08988cf0002 0x3594089c04f1a22 0x1c843eb86468277 0x12ec4e886ff00a2) (w 0xb9c0838939099a 0x233c028c32b0c52 0xb9c09d80a70b8e 0x21fc13288f3112e))) (q (q (w 0x154402780230002 0xc468881130a9a 0x96c5a140318176 0x20c443182af0052) (w 0x2ec408883904ee 0x1d82014c0310046 0x118414c8cab0b72 0x4e4014854d01f2)) (q (w 0xc4408802304ee 0x157c05340298176 0x1bd44b0877308c2 0x1ab42e487f3026e) (w 0x23ac17389390dfa 0xa444a80230002 0x13e05d80311022 0x30142e68667014d))))) (q (q (q (q (w 0x97422582250bfa 0x20c447388630c06 0x17243f9804f11c2 0x1bf44b086ad13c6) (w 0xb9c46689390dea 0x23ac0118029112a 0xc458080010062 0xc61738ebc8053)) (q (w 0xdac22c80eb015d 0x1adc2c28155027a 0x60449d86e10dca 0x994068893f0546) (w 0x232419e82b0809f 0x9dc32f861f052a 0x21fc01480af8046 0x13bc43840bb8002))) (q (q (w 0x29c23a88a301f2 0x8c43f89170176 0x2ee01480d10002 0x1abc3b189e30765) (w 0x11443a087110e86 0x34413285a111aa 0xa2075c0290046 0x2bbc0274113929a)) (q (w 0x2182027c2651a5e 0x4ee40788931d72 0x24c471984f70e1d 0x13c09d845111ce) (w 0x34bc6d68d77065e 0x27444c9893f1276 0x15ac08986a70d4a 0x3ac068802304ca)))) (q (q (q (w 0x52405d80a70c52 0x2bc027c02908de 0x267c51040a78052 0xe442ec861f014e) (w 0x36b4384848508f6 0x13a401189590646 0x344692860f16de 0x2e0a053c04f0052)) (q (w 0x14c420d844d0406 0xd542fe8aa90bee 0x29c1588ac31702 0x11ec1c88c310446) (w 0x13a46d68709090a 0x183c4ac8b6f0646 0x349430e861f0bb2 0x401182770ee6))) (q (q (w 0x13c6be80d108de 0x19a000c0290ad6 0x53c55b4023855a 0x13e19284048053) (w 0x2012053cc0d00cd 0xc2c03340af8daa 0x146c5c580ae8177 0x9944118ab90ebe)) (q (w 0x143453840af8986 0x321c3a385210b76 0xcf45ee860f0c76 0x208c4c5851b1b3a) (w 0x19fc03380af10ce 0x14443a340af90c2 0x1dd40bc86691ab2 0x2bc43840eb9046)))))) (q (q (q (q (q (w 0x2be688886501d6 0xe0437e868f1ae5 0x260c3b4818b156a 0x222c16f82f113e6) (w 0x21844d882cd08a2 0xe5c068826510d6 0x35443840eb90c6 0x1ab42748323116a)) (q (w 0x19c4a689371286 0x197c1a2886b0cfe 0x3440008869072e 0xaac59340d590c6) (w 0x2be05780d48227 0x1ee413686310dc1 0x1d6c45f8acf13d2 0x56c0ae875f0eaa))) (q (q (w 0x164c55a89df11ce 0x994435885d0a92 0x2cfc43840d590c2 0x4bc5ae8a0d06c6) (w 0x278c54387d504be 0x20142628ab91122 0x2bc43988230f62 0x6dc06288e68277)) (q (w 0x1a94355899313d2 0x3162c985490d4e 0xf241ca84351091 0x1304167413d878a) (w 0x24d455c8ded0986 0x1e9c09e87371326 0x38406a80cd117e 0x56c435885d018a)))) (q (q (q (w 0x15241328d7102ba 0x3162c98861156a 0x16b4321865d10e1 0x11b46f682d50966) (w 0x164c4c98935123a 0x4f6155806681ab 0x9620a4c8230f61 0x60640288611376)) (q (w 0x4ec033830d16c5 0x1b2c1368c70832f 0x19c06482651272 0x16b40a781970556) (w 0x27a43c98ded1aaa 0x1d6c56786af0dfe 0x334c02e875f0eaa 0x2ad426288911572))) (q (q (w 0x21cc435885d10c2 0x21a42c98549015e 0x313c19a405d8002 0x2a1c0a7825f1252) (w 0x19c13280c5031e 0x2bc43988230556 0x2ad400088690b26 0x174402831310c2)) (q (w 0x2abc2598cc0818b 0x30c03387e90eb2 0x201418980c50276 0x164c4308ab500ba) (w 0x219400088690aa2 0xd64091405d90e2 0x31e430f822b045a 0x1d1c2f684a70956))))) (q (q (q (q (w 0x17fc2fb83fb083a 0x219c69385b70342 0x4411887100ba 0x8bc072405d815e) (w 0x196c3f48a870876 0x19c55f82d50282 0x208c261861f0556 0x60443280af0002)) (q (w 0x30e433886100ba 0x31602e81490301 0x314155830f00cd 0x174061854910c2) (w 0x4434886b10ca 0x1d1a02ec0af10e6 0x344407540af96a6 0x19c02e800110d2))) (q (q (w 0x31631280c38556 0x1ec440284d11ae9 0x30c00088691046 0x12444d888631116) (w 0x176430805d018a 0x35c2061cacf1495 0x1d1a062c38702ba 0x4ee27184db0eea)) (q (w 0x4d609a825f1a8d 0xa920a4c80d00cd 0x17443741818316 0xd8c1cc835e832f) (w 0x28c0258e988357 0x12e36f807f0136 0x21ba04dc3231169 0x1d1a051c8690002)))) (q (q (q (w 0x25c46c1807f188a 0x143c4e1894b19de 0x1fa4402844b026e 0x1abc4c98d291656) (w 0x332c033876b0ec6 0xe5c41180eb01a2 0x2184228800110d2 0x11144f840eb90c6)) (q (w 0x178469b86708407 0x1740dc885a842f 0x32f4485422590c2 0x264c49a8a1918ba) (w 0xb5401f8d548457 0x17043ad82150f26 0x18ac229808304ae 0x13f44e18b8f172a))) (q (q (w 0x8ac3be829d09d2 0x152c2fc843b0fd2 0x217455a85930a92 0x4434882310d6) (w 0x894261865f08de 0x2e3a041c3e310c2 0x10bc27489c31822 0x31a45e6829d0fd2)) (q (w 0x8ae26188230efa 0x5cc2d9868d0ad1 0x146c5d6422f83c2 0x2b443d5822f04af) (w 0x219c261882310ba 0x8be11589451326 0x10241188dd70dcd 0xa74217840f0bfe))))))))) (q (q (q (q (q (q (q (q (w 0x19343938787179a 0x1c6c11786ad0d5e 0x219c2dc822b128a 0x130c11280670106) (w 0x216c435885d10c2 0x299a041c3e300ba 0xbac16d86a5168e 0x13cc1e88a9b15a2)) (q (w 0x218426184e509da 0x4434886b10ba 0xf8c02e885b0c52 0xb22041c08310e6) (w 0x1f0435789931332 0x199c3f287dd0fc6 0x284c17582db168e 0x29e44d484c30c52))) (q (q (w 0x21c2112c4e509da 0x39dc0a140838106 0x8ae43088630287 0x10d44f040838106) (w 0x21c4261837b045f 0x164c1f7846484bf 0x2fc4377860b1c0e 0x2b4c1a788bf14ee)) (q (w 0x2b3c39484c31c52 0x27a43be89451326 0x1abc56887ab0ef6 0x2f743a342878f0e) (w 0x177c3a3429599e6 0x13f43f48a590932 0xa74634842f0862 0xa541918287179a)))) (q (q (q (w 0x217432f825703c2 0x11bc00088691046 0x216c430886b0986 0x894439428780ba) (w 0x443484c310ba 0xa1c02e885b10d6 0x2184041825f10e2 0xf6c28882488107)) (q (w 0x18ac25b8946844b 0x8ae041822a8493 0x97e3af87d71575 0x134412f86c30209) (w 0xa1e18a806684bf 0x19a0b8c17100cd 0x9dc13a416782ce 0xa36146806684eb))) (q (q (w 0x19a148c29100cd 0xc2403342959256 0xa4e14980668533 0x19a05fc0bf00cd) (w 0xaa403340bd817a 0x5ae0b580668553 0x19a155c2770639 0xc0c033426f84de)) (q (w 0xac61828066855b 0x19a0b6c16d00cd 0x5d4033417382e6 0x5de13b817682eb) (w 0x19a144c28900cd 0x2b8403342b98632 0xb3651b80668593 0x19a169cb7500cd))))) (q (q (q (q (w 0x28d4033430396da 0x69e0d38066860b 0x19a184cca900cd 0x2c9c033430b93f2) (w 0xc564e28066861b 0x19a18cccc300cd 0x2a04033431d99de 0xdae646806686ab)) (q (w 0x19a1b7c2771689 0x252c03343898cee 0xe964e080668733 0x19a1d3cd3500cd) (w 0x295403343338666 0x13602680668753 0x19a18bc31700cd 0x3a7c03342fd85fa))) (q (q (w 0x9de13b89cc8767 0x19a1dfc8b900cd 0x263c03343f5995e 0x100e42c806687ef) (w 0x19a202cacd00cd 0x44c033410d821a 0x236400088d280cf 0x199c20b892e8227)) (q (w 0x140c62b44178c52 0x108e5f9813c883b 0x9941518acb11e9 0x109e303857a884b) (w 0x9946d28c7911c1 0x108c1578863027a 0x12e40a78afa8847 0x109e21384668857)))) (q (q (q (w 0x10b638189d10845 0x10de37d86d70971 0xcbc13844238846 0x315c0bc8d588883) (w 0x20e419e8a4917ba 0x9c4211417991da 0xa8c19780c9019a 0x23940bc842d1496)) (q (w 0x61c09e82651156 0x447182af10c6 0xabc21b886282f3 0x15a2138c00111c6) (w 0x8c41fcc5ff07f2 0x1a462b81af0b72 0x23b45ee8cf30b2e 0x9c40a78d930882))) (q (q (w 0xa8c19180c9019a 0x1bec49f86d71496 0x99445588e50dea 0xabc4318187027a) (w 0x315a138c00111c6 0x2f7467985e11552 0x1b84413832f11da 0x2394191820b06c2)) (q (w 0x4ac157886315de 0x23ac1388d2f1022 0x8c409e826502f2 0xfe62dc83f88547) (w 0x15ec19a860103f1 0x17fc2e685ad0b76 0x61c41c842f0bfa 0x238c15788630b2e)))))) (q (q (q (q (q (w 0x34bc408812b0002 0x9940bc88eb04e2 0x1e7c3818945027a 0x127432541f98e0e) (w 0x16d416a862d0dba 0xcd410683610dc2 0x15a42a385bb0af6 0xde41f783950aca)) (q (w 0x1e7c0fc83c9182e 0x1c0c3838945036e 0x1e9c3d782a31b6e 0x53c0aa88bf0d66) (w 0x61c455883911ca 0x4471859715de 0x324157886300d2 0x9c469788110256))) (q (q (w 0x4f4132817911d6 0x9c414082310aa2 0xa020fcc13d04ca 0xa8e09e826504e2) (w 0x23b45c5850f0925 0x24fc52582a30882 0x18740fc81af0da2 0x61c455883911ca)) (q (w 0x23ac1388d2f1022 0x165c09e826502f2 0x218c034800111c6 0x5e606680c9055e) (w 0x61c4708bc11619 0x99404f41f990c6 0x238c0fc8179030e 0xabc431813d0002)))) (q (q (q (w 0x292c1978424813f 0x187a0bcc15502a2 0x5e425c41f9813e 0x1bd437d893f0dae) (w 0xa8e3148a0684e3 0xab613782ad0525 0x220a012c0250ecd 0xd0416443ef85b6)) (q (w 0x13645a4410d821a 0x251443e43418a02 0x12fc609442393a2 0x10b60968d82884b) (w 0x27a414f86091765 0x7a60f48ad8886f 0x19ba026c8350099 0xa4a220c6390a22))) (q (q (w 0xffc309844d9b7a 0x1fac4db8b6115f6 0x1186003888a88b3 0x264223ac9e308d9) (w 0x264c6c744778b32 0x5446fb447993a2 0x1f5c647846688f7 0x11fe37e86ff13c6)) (q (w 0x192463583f30b65 0x4474448185ce 0x2cfc5a6448391c6 0x220447541ab8356) (w 0xb5417282e71022 0x12766bc88ec8933 0x127e0c3832b0575 0x17da253c7931c69))))) (q (q (q (q (w 0x23a20facaff03ea 0x4cc17e44ab83f2 0x16ec0b9856885fb 0x136674482cc897f) (w 0x23a226dc2f30451 0x22c20344e58452 0x4bc3b38025048e 0x22e115886e804b)) (q (w 0x5c614381710525 0x2192123c1730525 0x2492041cd110106 0x349c041886308a2) (w 0x101e430876510de 0x218c23089a9125d 0x21ba277c65f10c2 0x101c3ef84ef0106))) (q (q (w 0xb5413f82b8880f 0x13be3328de30c0a 0x101e2038d2710dd 0x101e203819710b5) (w 0x145c28885c30e8d 0x8ac49e89b112ba 0x101c439882310de 0x26c4283893c89f7)) (q (w 0x344443745019046 0x21ba281c4fb10ca 0x1404438850301d6 0x101c43984fb10ca) (w 0x53c0d944078146 0x6ce2b0856306f2 0x124459a8a3f0755 0x20e693808289f7)))) (q (q (q (w 0x121c29d880b1c49 0x20c43745018c22 0x218c07584608107 0x21bc115886510c2) (w 0x702075c0831362 0x1c7c3e58a930fc6 0x35ec4178763090a 0xcac228839708e2)) (q (w 0x34423086290ae6 0x4434886110ba 0x21bc2a8805d10b6 0x20c43180eb10e6) (w 0xf6c27d4083880e 0x11443140eb8002 0x443488611a22 0x22a203c86f0383))) (q (q (w 0x11c620388650c82 0x16dc16685e103e9 0x21c4319882316c2 0x26c1a641f588e2) (w 0x11e4293872109d2 0x216c43082e5160a 0x4ec402409b832e 0x20c25981f50136)) (q (w 0x218c438840710ca 0x20e430847108c2 0x4ee437805d1b09 0xde468082b91009) (w 0x31e416a82890ad2 0x17442d85b70c3e 0x20c439813b10de 0x101c432847110e2))))))) (q (q (q (q (q (q (w 0xf94734408390c2 0x85c526413b88da 0x2a446248256832f 0x21bc411822b03eb) (w 0x11c6562824a880f 0x2e54242cac50e55 0x27a44f189990782 0x1e5c3c687950d5e)) (q (w 0x2ad442e886b0aba 0x219c2c9854910c2 0x21bc00088690106 0x1abc4cc848489f7) (w 0x8ba242c7970f2a 0x7b432e8bdb0966 0x2e4c2428ded0b5a 0xdac3a3840b1352))) (q (q (w 0x217443581a70572 0x22c3208861156a 0x219c2c9805d10b6 0x21bc00088690106) (w 0x2f6a02ec40710e6 0x1e6c5e28b9d158a 0x218442e80d50efa 0x20c43385930a92)) (q (w 0x21cc00088690c82 0x26642388468845f 0x1e343ca89e913c6 0x5740ad822f1bda) (w 0x217443584fb00ba 0x15240458861156a 0x21a404188670b26 0x22e203886f0002)))) (q (q (q (w 0x24d471a80d500b9 0x21a42c9808b0e6e 0x2ad4430886f0002 0x28a02ec08310ce) (w 0x22e04188670b26 0x1424096842d015d 0x174432849101d6 0xae432e405d90de)) (q (w 0x2be321846c8147 0xe5c66585550ec5 0x21bc000886908a2 0x219c02e886310c2) (w 0x39ec230405d8106 0x174402886101ab 0x21cc04d80a682bb 0x35540f68bdb1736))) (q (q (w 0x10d43c9877d1bda 0x2ae44f0875b1326 0x8ac26286410a96 0x2ad404581c110ca) (w 0x2014430885d1046 0x15240ae886300ba 0x20c433800110d2 0x13744e9405d90de)) (q (w 0x33c71f805c8107 0x172045ce1303f2 0x22c04f82af019e 0x2ea4233408b93ba) (w 0x3a74246844f018e 0x327429f84190966 0x26e24885050266 0x1be20aec1791369))))) (q (q (q (q (w 0xacc21f85b714ae 0x6aa0e0cd11109e 0x704591884f12ea 0x22e1a2851f0116) (w 0x2c8c157809b00b9 0x1ed446889030137 0x26c471408b8116 0x338a04dc0070002)) (q (w 0x382418887c5066a 0x706282848f0c22 0x1a944e8893f16e1 0x7040638a7f0d4e) (w 0x27220e0c05d0566 0x163419a85e9151a 0x38fc0ca896b0b12 0x15341d089750382))) (q (q (w 0x27744278903121a 0x147c04581130136 0x12cc72a408b868a 0xdfc381899308da) (w 0xa7c0bf89fa8137 0x9943e283610646 0xd1428f89750136 0x2b5402e884f04b6)) (q (w 0x22c4ee88d90a0a 0x64c19c8578832b 0x17412d81950bd2 0x65604588d915aa) (w 0x338c09180d701f5 0x381418087c50122 0x96c28283db06c2 0xd1428f897513ba)))) (q (q (q (w 0x236456a805d109e 0x25843ab40918116 0x17ec5f085cd0eaa 0x10fc72a85bf0966) (w 0x62c0c68c0b0816 0xcd41a9829f1732 0x3140ad80910646 0x24342a485931ae2)) (q (w 0x38fc490809b032a 0x147c0838975175e 0x244c4278265068a 0x1741bf89dd0a0a) (w 0x24604588d915aa 0x1741578b2303f1 0x33a204dc00715aa 0x46c24880c70646))) (q (q (w 0x154402e821f0216 0x42c1578e3e8217 0x26c41a81130266 0x387a045c08b0122) (w 0x240a048c7bb0002 0x135c048409b9a22 0x174060859709ba 0xabc0d48e3e8183)) (q (w 0x33c089410b84b6 0x12ac02e8007032b 0x6a408589dc8353 0x6a627f87ba8217) (w 0xb5407bc0f70b91 0xcd470d83610ffa 0x2b741a1884f0a12 0xaca045c10b0116)))))) (q (q (q (q (q (w 0x25d404581ab04b6 0x344442783450a3e 0x30e447f408b8216 0x33c026805c8217) (w 0x13604588cd0226 0x22c02683b311b1 0x14145048500809b 0xdfc34441ab8c22)) (q (w 0x142473941c19206 0x20fc005801507c2 0x197430881ab0b7a 0x2cc04587eb062a) (w 0x4cc5a98adc8357 0x6ae0d5808b0766 0x4ce0458133074d 0xecc03487eb0381))) (q (q (w 0x1fac4db41c180ba 0x5d45e8421f8116 0x1844327848f0ace 0x2432115cb610c1e) (w 0xde411583a10856 0x12cc2978add08da 0x1aac4c986d7043e 0x6ac3f580e50d4e)) (q (w 0xecc0e0805d00d2 0x6ae045804d0266 0x26c4868eb10181 0x6ac02e85970b32) (w 0x30604583b30266 0x20e44ee813d077d 0x22c02680070182 0x3444178074809b)))) (q (q (q (w 0xc8c1958d4e80eb 0x22e003839700ea 0x306191832b0939 0x92a099c99513b9) (w 0x2ae44738061099e 0x27a454f89e301ca 0x1e5c3c687950d5e 0x6ae1bf85490b26)) (q (w 0x2f7c28787c91279 0x10720e0c83911da 0x4c470d823b1d06 0x172415b87f31c76) (w 0x1a9c5f88b991816 0x239408389e70e06 0x56c2a480c51072 0x164c132837f031e))) (q (q (w 0x11b43978810843f 0x30410f84b309c2 0x2ce404588cd06fe 0x9cc3da89dd0002) (w 0x22e0998265009a 0x20c400080cf1671 0x306045805d13ba 0xdfc2c984a70eb5)) (q (w 0x2cf452541339572 0x87e198893f12c2 0x174036806b1185 0x8be20d84d28457) (w 0x19e2125c5931bd9 0x2072139c0c9019a 0x24ca159c42910ea 0x361215bc993128a))))) (q (q (q (q (w 0x1362180c19b068a 0x33ac69387c9087e 0xc0406088390b6e 0x2f5c18343158336) (w 0x10fc26c81f313da 0x349c3e48301062a 0x20e432f80c10b6e 0x40cd804d112a)) (q (w 0xbe43f941c18382 0x24e437e86ad0b92 0x22c2db89950932 0x13444a81c100ba) (w 0x70623c8aa68117 0x12e20f9c19b1b09 0x187a17cc069157a 0x1fba144cc790512))) (q (q (w 0x37c2648061117e 0xc1e356899901ca 0x17218ac6910e4e 0x22c5804339932a) (w 0x258410883d68117 0x1d543ad8acf0dfe 0x139a108c2650ebe 0x83a1b5c3d307b6)) (q (w 0x83e63f8385070e 0x22521d3cd1f0691 0x11d437e41f983f2 0x23a21dfc93906f2) (w 0x70c02e43d78116 0x96e12d805c8387 0x27820b6c16d00b9 0xe621edc37f0876)))) (q (q (q (w 0x101e594831d195a 0xef220dc7b11025 0x1b9a0abc157142e 0xd341a88327046e) (w 0x812119c2330ff6 0x258420b432784aa 0x10761e584f8877b 0x10a627085bf0145)) (q (w 0x10ae27f850507c1 0x113e74b82af1185 0xe3c1b8814d0719 0x92624d8248829b) (w 0xc2c0d3842b0a01 0x20cc61a801709c2 0x1e2c42780010922 0x1d2438e8ad5124e))) (q (q (w 0x11843c2814d16f2 0x5e3bb805d0e96 0x8440d684c11571 0x250c16b80c9117e) (w 0x2741958ebd1726 0x9940c7815b1056 0xaaa0d3c59306fe 0x16f46ac865509c6)) (q (w 0x215c319877507c2 0x26543c5874b034e 0x46888789134e 0xd9c1bb871d109e) (w 0x1d240ed814b03a2 0x5c3bb814d16f2 0x5c7068784802f 0x4f42ab40178eee)))))))) (q (q (q (q (q (q (w 0x1720a5c84f15aa 0x1d2441a814b089e 0x1ddc00b814d16f2 0x1a9c25989e6802f) (w 0x52e1bf80df19a2 0x1de475e87d31c39 0x123c34284e90a36 0x107c0a580c70192)) (q (w 0x1c742c98265013a 0x2441ba837306ce 0xf543bb83df1c2e 0x52e3a5801707b2) (w 0x2b5407cc0f900b9 0x265c3a4814b0e9a 0x1d2c0a683770f76 0xf641ea877707be))) (q (q (w 0xf9c3c5414b802e 0xdcc4ca805d124e 0x1ddc1ef8e1706ea 0x118400b83d907aa) (w 0xe0a0a5c14b0e96 0x4c00b41a7802a 0x6b65908460802f 0x4d20e8c4df088d)) (q (w 0x373c23041358892 0x6c62cc81b083b7 0x28c2108c39d08c1 0x174459642ab8b3a) (w 0xdc62ce8c4a86cf 0x10121b9c32b10f5 0x2ec01243758026 0xe0e1738422804b)))) (q (q (q (w 0x4321c7c42108c1 0x194c26c410d8252 0x936126805c873b 0x172127c24f00b9) (w 0x59c02e425184a2 0x90e121805c82cf 0x172157c2af00b9 0x97402e42a98552)) (q (w 0x916122805c84bb 0x1720dac1b500b9 0x1ac02e406d80da 0x5ae0b5805c80d7) (w 0x1720c9c19300b9 0x5bc02e416982d2 0x8e011805c82df 0x1720dec1bd00b9))) (q (q (w 0x66c561405d837e 0x5ee0cd817a837f 0x9820bbc19b02ed 0x66c15a42618336) (w 0x1c60cd8070856b 0x230a0cdc19b196d 0x5344cb414b8296 0x52e0a5877706ee)) (q (w 0x1d321f0c16d0ac9 0x187c157874b0372 0x34446cd814b07c2 0x230c1ea83d907be) (w 0x19121f3c14d06ee 0x1de431484b10fae 0x1d340a5871d04ae 0x1d3403488bd04b2))))) (q (q (q (q (w 0x165c0bb8e7504b2 0x16b40fe814f07ce 0x34442b085651b36 0x5341bb88c30122) (w 0xf641ef83d50296 0x15940fe817687ab 0x88c0df43d98ac2 0xf7e688878a8447)) (q (w 0x53456a83d90e91 0x51c2b243d986ee 0x51e1bb814d07aa 0xdfc12580af1239) (w 0xf22057c9351326 0x1e4c02c824b0196 0x1cdc0a7875b0386 0xdfc05781331572))) (q (q (w 0x1d3412d82af0b26 0x1e240a581b90986 0x51c3a483df0002 0x2a6a065c8c307b2) (w 0x32c3a5414d85ce 0xdde5558a968197 0x1e241eac0cf01f1 0x1e143a688c30002)) (q (w 0x1e140a58a990196 0xf6619c814b8196 0x230c0008789019e 0xf661ec88c287cf) (w 0x51e1f381470f09 0x51c1ec892707bd 0x52c46183e70f0a 0x52e5e986ea828f)))) (q (q (q (w 0x1ec12e813716f5 0x9440b4805c826f 0x93c03680aa87b3 0x2fc0b8407d80fa) (w 0xa1c73041718c26 0x2fc08a833f022e 0x45e6b08684822b 0x1ad407683bb135d)) (q (w 0xe056803b0006 0x264c3408c1f19ad 0xafc1a687210e46 0xfac37486b501da) (w 0x149c29684a1081e 0xec6c8424f898a 0x39415f820b03ce 0x1ca4357834d06a2))) (q (q (w 0x131412787871c52 0x230448988a1015a 0x14942198076849f 0x21240018c21038a) (w 0x278c66b8a6107e2 0x2acc49c869b0dfa 0x1a9c072803b0cf2 0xe056895f08f2)) (q (w 0xc08289771271 0x9ec305846a8007 0x6e00e801f0036 0x1afc4d089871259) (w 0x39400d80030206 0x19b2001c4790d4e 0x15f41098bff09e6 0x26844c38acb1496)))))) (q (w 0x1aec35f893f12c2 0x5fc02e401b8662 0x765658a4b04b6 0x1a1463883310e0a) (w 0x7e0a782e51142 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,21103644608691702610871548386971197463),(3,16979255381),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,89619191332988),(13,3256296767409316869093692127571524353048043524),(14,767581161078876791844341456943),(15,38458527309808712082026461763808145510221110886404),(17,136901613223976),(18,66800826248541567880142900),(20,69219341664275866774577189),(22,8117414157133615939717),(23,1613965),(24,69827377504309),(25,125909249327253),(27,292768064599400498),(28,122609975935060),(30,1148557006153908386),(31,8707709976289488240677),(32,108210298305266003730644999),(33,963825851366547497),(34,6912925781),(37,69520577224711166858862737),(38,16980385985),(39,1751958533525987372),(40,314474552821509701708244590645),(41,8191250689517230866567),(42,9187455935386055524416),(43,869299744127860893),(45,18790817799),(46,792724804889280552),(47,314474552821451150514035630121),(51,9408960980012831604788),(53,79723788034088),(54,79723788017704),(56,75325540171817),(57,138555177050236),(58,5839044670),(62,7674624745369370665000),(64,1148554259388358860),(65,139103322087612),(67,67102983767830900373586054),(69,139104932773974),(71,837764099563708551),(72,119860593524838),(73,572017632392921147),(77,125359426822244),(78,55528894382085),(79,1121513967912951894),(80,16913186940),(81,1139540462862049332),(82,4685936921013477875753),(83,1148557007630123060),(87,15385147564058814881845),(88,1531292599292960850),(89,1139534415481471191),(90,3375126),(91,982962778350955404078921195524),(92,563005485268770893),(93,106115556941876),(94,86321663205428),(95,86321663090740),(96,139103523578070),(97,238048428597286),(98,31435797993682744155455493),(101,968354193227153461),(103,6912925737),(105,562997787881906229),(106,5839167517),(109,1126023616599310493),(116,1270064574820999191),(117,136904298946775),(122,563003285574426677),(123,4026966033),(124,16711688232),(131,67),(133,1603406818850963541),(134,631416521395984781813470076980),(135,871612556682229075378531115037),(136,8707750515283405938852),(137,835668),(138,77076068386338228367564852),(139,122416283436329225825599492),(141,463926291117547561),(142,932349587209011350),(153,463926293131075620),(154,923344037020311688),(155,8301741978034516303912),(157,102769025321356900939997262),(158,136902151184436),(159,563003285440004149),(160,76775276079233289346818210),(161,6510272597),(162,123709555400849),(163,9798992004),(164,846777896961876020),(165,7748194942241065057763209997778960),(166,572025878327337013),(171,3726512548007251353608),(174,767615916330996509454077599782),(175,3800484181234002763814),(176,10773348927599370633253),(177,10773348923201055662084),(178,14315123789751604518916),(179,95118829191208),(180,125905692565544),(181,90718635196456),(182,125905154768936),(183,125905155432488),(184,1130498624762978356),(185,125905692565556),(186,125905155432500),(187,774709854475821097),(188,767561211662715545255395246117),(189,1026915284114505769),(190,127001042673703),(192,1396172513494818838),(193,154484739457046),(194,5570371591),(196,108202698242201285109817351),(199,31435797935126603150802980),(200,76774980764686125607600270),(201,127005338427432),(202,5839159337),(203,631425893818069566222582956189),(204,126455515504774),(205,105565531840553),(206,3800484181232660586504),(207,623991603678498999639901225117),(208,1139536612759576738),(209,4685909895568429662255),(211,119860929085644),(212,9150598493086072553676),(213,107900540574275572928626717),(214,186922815889437),(216,1333121018596024361),(217,102770058924568306241937461),(218,101716705206312),(219,3481929),(220,563003285440045109),(221,31435797935126603150802949),(222,828759099600830504),(223,95668719894569),(224,414377898989232136),(225,828759099466383400),(229,127008962617540),(230,1806001728584532012),(232,8302034751047588880529),(234,1711436585126027349),(235,562979093835128840),(236,1396172514904227881),(237,1878068120661958733),(238,2576128492272046993798198600974340),(239,102266259734690),(244,13134550210374361554989),(245,307041168638452088749129244700),(249,136902082994217),(250,1148557007630123165),(252,136903559659584),(253,53332488618006),(255,102266460979345),(256,2924897),(257,1139534415682797773),(263,172881056715544448626274825735525833883708),(264,53332622893141),(266,37783433323425292444385340),(267,1148555359772344495),(268,1148538315999994006),(269,77078282337941328869294242),(270,50583239548950),(271,1860056473280094255),(272,3456788386828941772213592664506104151971774468),(273,105014568730665),(274,1148544363515281623),(276,5838962741),(277,1116972981668618280),(279,129757339050160),(281,123624471543818438381576233),(282,1441187619047596049),(284,8523395679932774629508),(285,139101979672721),(289,106114751782952),(290,11879702568),(291,8449455560357066211380),(292,1711436584387829820),(293,1603340847884836949),(294,106114751766568),(295,5030512980000287193543690065993741),(296,11879686184),(297,2576140869556192473976843096408108),(299,140202162356386),(300,16711688244),(301,12953460776),(302,11879456808),(303,562996686692261900),(304,7084346957107567919145),(308,218257487446025),(310,1052357243690982083009507115055),(311,12550823988),(312,765085331584311425039440617510),(313,213859440975876),(314,102266595065909),(315,1135043456008626226),(316,1148544913942167758),(322,4685896368825488080949),(323,103915459944500),(324,1139547610291675188),(325,67103316034428391863402504),(326,846777896962129972),(327,136354543165644),(328,828760198978109492),(329,846774597487591476),(330,828757449729155124),(331,1013428677374484637),(332,106115557072948),(334,1585335794821480533),(337,4686035998005518549021),(339,1117016417478754461),(340,106115287646248),(341,4021840609816753848364),(342,842263300809064500),(343,136902151184424),(344,139100906020916),(345,138548934877277),(346,136352328261673),(347,15385147566806989971524),(348,139100905775156),(349,38387896273771601955635238),(352,155039394127890),(353,126941712344346214680379418),(354,1148557007966101666),(356,851275997957562420),(357,7895769466833195245621),(358,1139514621251829812),(359,1639378441399271468),(360,124258908332187),(361,8449437545956878884916),(368,1711436584052023325),(379,38387305766268417840873500),(380,6912548900),(382,1013416031379800116),(383,869298643609600157),(384,136893560168489),(385,1022420481855488052),(386,118208037281844),(387,15827878430676097712157),(388,9408839380623869321268),(389,1139548159778988084),(390,9408708773485896532020),(391,314474552821514208057456500789),(394,38387305919393554823086109),(395,1139531663682060340),(396,8449437545957482864692),(397,1013430876934693072),(398,9408636703796895031348),(399,13208337187766832341039),(400,12101532540046731223081),(403,8707732500884695056524),(409,9408979014206576934964),(410,106115691282594),(411,1139541561568633005),(412,16710533160),(413,4685909895569302265918),(415,140200551743650),(416,1148541614735728785),(417,139102986444973),(419,12988039205702968508501),(426,1139536614906896436),(427,56494725384528362084999567763980009516),(435,4686022491058282995759),(436,32039855016569794759639046),(437,123160135065756),(438,8302034753246813757468),(439,864795044049289269),(440,32946918338680239438708780),(441,4685909891719199424534),(442,77077212075463598836686900),(443,1000352270494192435406595129361),(446,58337681351883070110957725),(449,1878069771338522677),(452,9408839381174766108724),(453,468418346409443336),(454,13691822212),(455,47834460397597),(457,3911142137025113006121),(460,9408623198495906701364),(462,76472712488368409553420340),(463,12027736550504854511622),(465,8191322758109539254407),(466,846777895552704564),(467,122113314174702019414458412),(468,136903694753844),(469,126457663250566),(470,126458401448087),(473,1121520016703365172),(475,1139540463332327612),(476,1585320400853245969),(478,68623971457932995598547970588594946110),(479,887259709831610421),(480,108210962388052657274740804),(481,6510313489),(488,15053020595190753755202),(490,136902150512727),(491,16980295766),(492,1031419433564831784),(493,454916894853079057),(494,3800484193329906098217),(496,1031448572635545640),(503,15089999660526313381934),(506,125909249400884),(507,1071986469190279220),(508,125907840139428),(510,125909249695949),(512,1139535514053419196),(513,127008962355252),(515,631412290155629643059306758196),(516,67798335410197147198151780023988142124),(521,9335047910077265846336),(522,1585335794821480477),(523,63473212974266446591045718230008610878),(525,8265010640915903807516),(526,12913153249393488019533),(527,6912622599),(530,1416267479735343670697610428981491993435193373),(531,886467830881751647515994398758),(532,1139534412393979956),(534,123709957972125),(539,1022632168038130917407990292518),(544,140203706245335),(550,7527158894566128779316),(555,1540300897656692758),(556,1139536612759470132),(559,69823657410009289765077124),(560,8322211925),(561,1148538315932745878),(569,16912449632),(571,15385039471619369934884),(572,1878051627853119541),(573,89464532510094128935411720),(575,11400650846885726822460),(576,940944446718709452740103675948),(577,14362132566),(581,8486475169637499846790),(591,38387896273771601955659817),(594,572017632325853249),(596,126455515504777),(598,140202833838225),(599,2293801),(600,130870906009286562288074793),(604,162734633459748),(607,125907236134964),(621,68725315641373),(626,136353803632693),(629,16980574295),(631,7748643116132403840903512268324958),(638,311992929939422362203222278210),(645,1148541614803247264),(654,140204511707343),(656,106115355779234),(657,1585336894333091919),(660,34087410778120),(666,1148544913673674942),(670,302090014420140066838627778610),(673,1013431976446238880),(677,3837386691425694507076),(679,15436906723),(681,1139531663682060445),(684,1477295583521316905),(694,4612235513111626752041),(702,11364509455475414466564),(704,1477237857751433221),(712,1062975419832369284),(717,3837215535395447840806),(722,1616849446199934984),(723,32644834507279763107266628),(724,1071971074282225837),(725,84931097580054907558871062),(729,1639370194458083372),(738,1139536614974521517),(740,2293777),(746,1648378493358686254),(747,1612345298226176041),(758,1144045712428351662),(759,32040334654437557770166290),(780,999917878962077875),(785,391859901523542054),(791,139103522553943),(803,114859759342613973703311405),(808,169329153237045),(816,2793513),(817,2293767),(829,572008835561562153),(832,3449113),(833,15827612679809471152133),(834,1823994134176776196),(835,1842008532686258180),(836,76471494534826902380118024),(839,1751958533056086060),(842,8191210155471317213334),(847,3318029),(848,1148536115432800413),(852,2629913),(854,3514649),(855,3547417),(856,3186971),(860,3350811),(862,3416349),(864,3514653),(865,3547421),(867,3252517),(875,3481897),(877,3547433),(878,1878070867628875802),(879,15436669071),(880,1783483730447679532),(881,14499618272979467206722),(882,1819512527466643500),(883,1842030525603495980),(885,32038674262801896899411984),(889,292768064666484758),(895,3547445),(896,50583239196677),(901,2793753),(902,14942340130748496445506),(904,1878068121400131634),(905,208915598762076),(907,292768063391186961),(909,1711436584052072507),(916,3547457),(917,10330654112321108541506),(920,3318111),(921,1860056471401144342),(924,3449161),(925,71333560125763489279221905),(926,572025878663061566),(930,14610298737421724516418),(935,262472305868950137102397882384),(939,210015244632123),(946,3449175),(947,869298643609600052),(948,235851083325462),(951,292768064196706333),(954,140204712845519),(960,53332622319624),(967,89770933433650665040101414),(968,3121509),(969,3481957),(974,3449191),(975,3481959),(976,53332488101896),(984,106115221438621),(987,3457034751262653465548172257791866849957298180),(989,136354073264332),(990,572025878461734977),(991,50583374045225),(994,1139516821281816738),(995,1144039658134085701),(998,15385147558010427047996),(999,1013430876934693071),(1004,3137893),(1005,8302034753247350751377),(1013,139101174472756),(1021,15089914069593136472110),(1025,140201692881072),(1027,7674638256168252833927),(1040,13691822245),(1044,139103322087600),(1046,999919528296767638),(1047,1860034479557951510),(1049,1139547610023682263),(1051,139101979811997),(1053,1148556458747240655),(1057,1477236208819634217),(1059,140195182403647),(1060,32039670540121858879045636),(1061,436895898468384797),(1062,3800484180132679155720),(1064,9408807865323961450646),(1066,7564052382712339865754),(1071,154487558414404),(1078,2535563670948496279326200072478766),(1084,50583239688200),(1087,138555176222816),(1090,1139534415280136349),(1094,1026926272452141097),(1096,436895897662758920),(1103,8412417905886226620444),(1108,3837359667078345818120),(1110,229254349103172),(1112,1878047778421571637),(1115,1013416031379914917),(1117,1144051208979202144),(1119,218257487486980),(1123,1720444883154198590),(1125,123314344747336099095494722),(1131,9298185902040080097321),(1139,186923755413586),(1157,7221260807318735326679160785797124),(1162,170428463538214),(1164,14093884496543895789647),(1166,1878056575655444533),(1171,1026874047126208553),(1172,106115624304785),(1176,1540282755446382614),(1178,3416421),(1180,20670021685),(1181,3383639),(1182,1148557008100360354),(1183,3383607),(1184,2547993),(1185,4161183766),(1186,3416445),(1187,4612235510914550038588),(1190,2293847),(1191,4612235516959917588540),(1192,9371972879434429931561),(1194,1589840493758890006),(1195,1544804497485185046),(1198,140204713017564),(1200,3383679),(1201,3137917),(1204,126456656355462),(1207,130300450209876),(1209,9150598491436335333533),(1210,136350247157824),(1214,3579091739247999860758),(1215,3137889),(1216,210562987049040),(1218,1148544913472061602),(1221,140204511518913),(1225,3416405),(1228,3514721),(1230,292768064666509362),(1232,3449173),(1233,169881056804944),(1235,1139534965237276850),(1237,572008834085126182),(1241,572010484829003824),(1242,20669964324),(1243,139103590645948),(1244,139104060145843),(1245,68725181423645),(1246,262470492037476332793191841836),(1249,17114579119),(1251,169329153187869),(1253,69825498636373),(1255,53332622835729),(1256,3416373),(1258,139101979771037),(1259,2793781),(1262,16980574422),(1264,436899747094724676),(1265,3514709),(1267,1032518465439133596885661024309),(1268,3383655),(1274,1017933926738911410),(1278,139103724937437),(1280,1860056471401144358),(1281,2515281262251981731506388558430236),(1285,1391681012522254396),(1287,38388006873149807557754918),(1288,1396185707835703334),(1294,53332153114677),(1298,68723839320117),(1300,9408879927867479441540),(1301,1139534415212552337),(1302,3137847),(1303,4686022485557972975654),(1305,139102919516317),(1308,37782916814591228576940092),(1309,4612235510914415722556),(1312,140204712960220),(1313,1535784652907249672),(1314,2293779),(1315,175930383802416),(1317,170428463489062),(1318,1139514621251829917),(1319,4686022487209388245054),(1326,1396185707835727910),(1328,1531277205324840989),(1330,1711437685778513980),(1332,194068164886588),(1333,3579091739246523301948),(1334,1026926273861558336),(1337,869291495843684413),(1340,122408425186410819356295234),(1341,1071976571437711533),(1342,15973613741),(1345,1441220604597764125),(1353,15385147574503101579341),(1354,140203236532443),(1356,68725315739701),(1357,572025878327337020),(1358,1441256895997812796),(1359,3514697),(1361,869295894964748445),(1362,18791718920),(1365,1441220604597739537),(1366,6493974569610130817159),(1367,1477237858892283921),(1368,1531279404817883218),(1369,1787965337157812228),(1371,69219341839917903522791509),(1372,186923755470933),(1375,563000536660934709),(1376,563000536660975669),(1378,193520556744781),(1379,3407913),(1380,869298093920936096),(1381,1396185707030372393),(1383,3547447),(1384,27449819202),(1386,55531041890345),(1387,1711498158918287452),(1390,1139547060267884750),(1393,1711436584052219964),(1395,12987985065750416695304),(1396,139103590695076),(1397,7896071240446439505981),(1398,53332488617992),(1399,11363757328498919055401),(1400,13691822215),(1403,50583239802902),(1405,1139536612960993444),(1406,1008928926910218396),(1408,16711942358),(1409,9335115476714180485128),(1412,210015244501051),(1415,140203706269883),(1417,2535603289261842402432283144724521),(1418,113260906021007),(1419,1441187618913329169),(1422,1333122667527872550),(1423,163422896224259110650398244873),(1426,1139547607807819828),(1429,1531292598487629853),(1433,1873554624960036872),(1435,139103456428220),(1436,139103657705574),(1437,1139537164662710374),(1443,314470321470415540720478142508),(1444,1013431976714281105),(1445,76472675527316920062967965),(1449,1013428677844263072),(1453,869295894897680544),(1454,869298094524874897),(1456,139105000005820),(1459,1031448570488758405),(1460,1535796200598241372),(1463,140204511650014),(1465,15348186522466875359270),(1467,262463238002884740209226858500),(1470,4686035998008270356542),(1471,8781650092566125265041),(1474,8301904129064263057570),(1476,1720444885033402430),(1477,1148539963723497629),(1478,1130533264211607716),(1479,1148539962448511138),(1480,1135032458745126981),(1481,572010485097603134),(1483,1139534415615606868),(1484,20804255763),(1485,1585336894333083677),(1486,1585336894333083733),(1487,84936373871278095961071669),(1488,13134644787616005505101),(1495,140204712845505),(1496,1878056576125411410),(1497,13208337187768711561257),(1498,4685968442362645954608),(1500,1477290084553752584),(1501,136354408882380),(1503,1720545490481061935),(1506,108211847831768195333365839),(1507,1139534415614607388),(1508,1387164214124494853),(1509,3137817),(1510,1585335794821406800),(1512,136353871487108),(1513,1720444884831576111),(1514,572024229797994543),(1515,139103590383803),(1516,31434469665955660219686920),(1517,37480722203628425615786028),(1518,17114554558),(1519,140204712927439),(1520,12544263402266236141574),(1522,1639378441399271473),(1525,1117016417142833309),(1526,11252991316006586122306),(1527,170427591024662),(1528,1396172513696170031),(1530,14020088501504192159789),(1531,15237560097920201842711),(1536,13208337187768711766095),(1537,1135029716073300092),(1538,140203236393136),(1539,13134568226422474448964),(1541,51509735027119074660946957828498800644),(1546,881516070503235683983752314957),(1547,1477237857751449641),(1548,14094897809210108289103),(1549,1441221708136063035),(1550,14905446628856040898589),(1552,119688342092277903713206338),(1554,562996687229132808),(1555,1148555359436914878),(1556,139102986657980),(1558,15680200863405396246536),(1559,10367538570177045381128),(1563,14093884496543492988990),(1568,7674638256168252850309),(1569,1139547059999326365),(1570,932341890627543180),(1571,127008023109777),(1577,14905446628855839596585),(1582,1531279404817883141),(1584,31434469665959508711882760),(1586,136347831246941),(1587,55531511914504),(1588,193520556802065),(1590,4685909895568832315421),(1592,14905446626656480772125),(1593,35738289143816),(1594,131407076188294),(1595,53332622835720),(1596,16980418748),(1597,53332622934057),(1598,14020088513050138288205),(1600,193520556818449),(1601,139105000005852),(1603,1148539963723579554),(1609,999917328065020051),(1612,1148548762367148230),(1615,197366498344998),(1625,129757876101284),(1626,129757876101316),(1629,37480722203628425615786021),(1632,180875837481028),(1634,14020966716625669070893),(1635,186923352809557),(1636,9408974511706863960236),(1639,32988906012694),(1640,50583239688214),(1641,436895897662758934),(1642,4686035991409254170653),(1643,1531277205324726301),(1647,140202632265903),(1651,140202833731774),(1653,139103590383780),(1656,436895897662857245),(1657,17114456254),(1662,11400556267445663997988),(1664,38386973823958132034338845),(1666,1720444885033271361),(1667,1914087020935282696),(1670,8302034753246813757597),(1672,16711950551),(1673,1148541614534819985),(1675,169333179818037),(1676,314468809833471633322033012780),(1678,1040453574143393927),(1679,1819512527936544812),(1681,4026966038),(1684,18790662161),(1686,14314894102872073764880),(1687,1387177408264028189),(1688,1130525566757953671),(1689,169333179719709),(1694,4685968444013859700798),(1695,1396185707835703318),(1698,140204712960188),(1700,7563957791726800871560),(1701,123314344747334449559617602),(1702,1148541612991152304),(1705,6308945990),(1707,18790817809),(1708,140204712763580),(1710,108308070047752),(1715,1639370194458083389),(1719,6912983127),(1720,31435797993673398306619428),(1722,56631023558741),(1725,1540287703248683030),(1727,6004316231099598000573751083728900),(1728,1148555359436914863),(1729,1013431975707672733),(1732,2576128491667288936085707345477676),(1733,169328817692725),(1734,193520556818509),(1742,17114456257),(1744,139103590547632),(1745,9335115473968086614172),(1748,1648378493358686257),(1749,136352395419820),(1750,170430141284405),(1753,130857387704455),(1754,262463237744544753136515039236),(1755,1396172513494868009),(1756,186930197921877),(1757,139103590645924),(1758,13691822229),(1762,136351857418281),(1769,58488607987598038720321357927275839532),(1770,13208422760010325221414),(1772,484582695638971730457588180224453869322289),(1775,14020088513049668362285),(1778,1711436585125814331),(1779,1720444884832075841),(1780,9664364553),(1781,9408956494009283035293),(1786,1387144422915153961),(1791,9335079443514820132892),(1792,139103590449316),(1793,1062963875161890992),(1797,140203236565158),(1799,463926292795531286),(1800,9408974510600371904551),(1805,123709958094993),(1806,14905446628856040955950),(1808,140203706310878),(1811,106113677393948),(1812,194069977014277),(1813,1148544913740849359),(1814,21104029996757999467943174895263260718),(1818,13134550211474074664996),(1820,1950115267862741039),(1827,11363649248705133297709),(1828,9371648620262064889941),(1832,140203236565127),(1833,1010196854899879905402200621122),(1834,1013431976714690720),(1837,76473265994265715688210594),(1838,7121298999747663904928),(1842,16644177929),(1843,55531176370217),(1844,102769025321356900939972684),(1845,2576128491667288936085706875715628),(1847,127008761045158),(1852,68009198652320438912565405),(1856,1720506464261365885),(1862,3800421128089433776150),(1868,126457864577158),(1874,122113314174702019280207913),(1878,9372080965826292457557),(1879,193522435891277),(1880,127008962699471),(1881,3407894),(1882,27490341011464),(1886,69823350931509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39a461085d30cd9 0x7201dccd707e2 0x1f7c01d875f159e 0x39402c814f003e) (w 0x1a1463883311566 0xea00ec2e51142 0x1bd437e896113c6 0x7c00e8280803f)) (q (w 0x2acc3428c710662 0x264c3f2803a803b 0x1fe200fc703159e 0x21141578b5d00ca) (w 0x2b2c00e80011136 0xb5400f8a4b0316 0x1b84198826505ca 0x7607282dd05de))) (q (q (w 0x258452582130cd9 0x39a43af8755159e 0x3b41e683cb0942 0x1acc00d801d0202) (w 0xb7417786e10662 0x1dc04b85248037 0x14b200ec69d1842 0x1df4080801d07d6)) (q (w 0x119c3af89930d86 0x39400d86030582 0x19b200dc6b305de 0xe1430182131842) (w 0x335c5308a4b0442 0x264c49f89610502 0x6c35386a513a2 0x9cc37086c50662)))) (q (q (q (w 0x3240668265117e 0x3b200dc2ef05ba 0x4484401d8946 0x275c62e401f9226) (w 0xa01dc2651792 0x1e1c60c401b8036 0xbbc68c860312c2 0x2bdc1c286a50d5e)) (q (w 0x334406f8ccf1286 0x1de132803b0036 0x77a04bc2a906b9 0x6a2056c251048a) (w 0x7c40e641018a0a 0x115400e864b0d6a 0x2cac08181050c06 0xc94053891f05da))) (q (q (w 0x34fc49082a10652 0x1af4489884f043a 0x271c352893f128a 0x264c0d688e913a2) (w 0x7640d80df0d4e 0x54008800b028d 0x150c5a980eb0017 0x12443e740118922)) (q (w 0x6a628488cc802b 0x17fa0d6c25b0bfd 0x7362e487fd04ba 0x6b622285b90359) (w 0x46a038c02700e1 0x335208dc0a50656 0x164c67e41f185da 0x994477827d0a92))))) (q (q (q (q (w 0x53c0b3816905ce 0x3c404781468427 0x23e090812501de 0x23e416a814f19d5) (w 0x99468b827f0502 0x88616f8d8a81df 0x8dc6298d1f1229 0x9f60358aac84f7)) (q (w 0xafe19685d11711 0x85a160c4191c05 0x356432a82cd07f6 0x5a10bc6330b7a) (w 0x32ea00bc009001e 0x15241258e350782 0xcb61d5846285bb 0x16dc72d89fd136d))) (q (q (w 0x64c73743bb8342 0x137426b800a8797 0x2ba44148820879b 0xb1c30780ad0ac2) (w 0x190400b89b71906 0x9842fd42c78b6e 0x224a130c5ed066e 0x6345f04337809a)) (q (w 0x5b41ce8cea87bf 0x5da00bc641002e 0x9442ff4035806a 0x5b42b441778b76) (w 0x301453e821a87cf 0xffc2a0421b8bb2 0xfc646b88da87d7 0x200a202c1391b05)))) (q (q (q (w 0x4e41be4419887e 0x108621f800a86fb 0x2eca211c4450b51 0x15341e5442b872a) (w 0x70a1bec25b06fa 0xf420fbc1f703fa 0x31d424341fd8ff6 0x19cc33a86111a62)) (q (w 0x58c36387a68867 0x111e25f825682c7 0x113e49e8bdf0799 0x11ae51985bd0015) (w 0x2a0b1c1630901 0x10640054471811a 0x36a20cc16d07f2 0x51a23ac63908ba))) (q (q (w 0x260098009001e 0x10ca007c507089d 0x1642009c33d0a36 0x36e42b4444f8b76) (w 0x1216319830a8903 0x264c4a28ae30161 0x90c73c44998986 0x2a1b1c13906c6)) (q (w 0x183c10d8e2b088a 0x86e54a850716de 0x1dd410b84410015 0x77c1378290842f) (w 0x100c0b683cb0066 0x3602148c0090a9a 0xa42220c3cb0c1e 0x2a547058419036a)))))) (q (q (q (q (q (w 0x32640568a7a836b 0x17642878b0f130a 0xa1c123449b952a 0x9be13789f4848f) (w 0x127628a80f30219 0x88a0b2c04f02c9 0x2bba111ce0b1ca2 0xb5439d44a184ca)) (q (w 0x129e15586448947 0x351410b85e10599 0x41c5228684859b 0x132637f8d168957) (w 0x2c7a1d1c0d90745 0x5b402e44d380ca 0x1b7c02983aa89af 0x1366205800a80a7))) (q (q (w 0xeac093800d01f5 0x86a07dc6df075a 0x392446e41278012 0x352423880a88437) (w 0x110c00543ad8252 0x9746a483ad08e3 0x168c2cf8de6875b 0xc9c017856889bb)) (q (w 0x2ba226fc5bb02d2 0x8cc46543b7876e 0x8cc1e844e389e6 0x472119c4ed086a) (w 0x20dc72e800b01e2 0x2409583131466 0xde133803681e3 0x1e7407283b5063d)))) (q (q (q (w 0x1f943ef89bd0d5e 0x34f45da866b0862 0xdc14282e3168e 0x1fc19f808e823b) (w 0x2fc2047c00900f6 0x3874133cad11282 0x3af42798a791196 0x99426084b5023a)) (q (w 0x11ac4ae411d8656 0x13644de42858eea 0xc7e16a82e313aa 0x16419fc1290759) (w 0x13743ec810a875b 0x31e432c8635063e 0x81c4ce803705aa 0xc7a085c0090aa6))) (q (q (w 0x3af416a831f9852 0xcac2a98207006e 0xb5c18f43b58012 0x242a9820705aa) (w 0x994195810a863f 0x3941d688008217 0x1bf451986ad0b92 0x246c18fc31f04fe)) (q (w 0x41c14282650216 0x10c41348c768217 0x38744de86e114f2 0xe7c683446b85c6) (w 0x2b4439682690d56 0x232c371874506d2 0x68a1cfc4c1096a 0x474235839f09e6))))) (q (q (q (q (w 0x9944ce84c1096a 0x250c06680c9006e 0xe1c0dd411d8656 0x1f9410480c28347) (w 0x13cc2e9866b176a 0x130408540c38656 0x1ff2085c4b3096a 0x6ee2e480e5075a)) (q (w 0x240c1bc814f1c01 0x274448e88b10506 0x10c42e78d3c870f 0x99418f439f89e6) (w 0xc7e08382851236 0x1cdc3cd879305b9 0xdfc13f88b10df6 0x164c63c88fe85bb))) (q (q (w 0xed475e801f05aa 0xed61fe800a803f 0x17fc2fb860f0bc6 0x41c00f831e88d7) (w 0x12cc25a84c10216 0x391c2698ae6803f 0x26641a78bf11732 0x1ca456786ff153e)) (q (w 0x99460387970f2a 0x14ac3fd8a688217 0x13cc21880c30ee2 0x30e1958a0309aa) (w 0x320417182d70dd5 0x1ca44cc834d069e 0x13b446387e50fc6 0x1ff47328780863f)))) (q (q (q (w 0x25bc2c9810a89ab 0x28cc00585e30bee 0x30c1f183ed07e6 0x237446a832b063e) (w 0x91408382850226 0x19042598553040e 0x7e004801f01fa 0x7c40d84c511b1)) (q (w 0x42e00482c48187 0xb542c98c791029 0x42c10d8ebd023a 0x11bc2628819102e) (w 0x237208ec0010966 0x2354172810b062a 0x12cc083811d101e 0x247a00fc0c3003e))) (q (q (w 0x47600f80c398ca 0x23441c5809d117d 0x17fc22483fd1bd2 0x183c21883950b82) (w 0x19cc4de86e10016 0xca41928cf317ba 0x99445388d50646 0xff4468421b83c2)) (q (w 0x170410d85ff0b26 0x2f74339800b0c1e 0x944512832319e6 0x12dc263803904ae) (w 0x44c00484c311ba 0x169a10dc0310986 0x24145c885490b26 0xb3c2e085ff07fa))))))) (q (q (q (q (q (q (w 0x183c0058431072a 0x19cc5ee89bd0f4a 0xc8c194804f19e6 0x44878917118a) (w 0xe542d3404f83c2 0x1e9c3a282cf0862 0x2e442a4809d117e 0x99448b88c5120a)) (q (w 0x5a40888568850b 0x250a088c2510b76 0x24142c98285009e 0x243c16a82d70222) (w 0x9440f088db0002 0x134c34283a6809f 0x1c845f880e500c2 0x2744064893f0d5a))) (q (q (w 0x24e466786f50dfa 0x300c12b81e1009e 0x245c4628265083e 0x12d44918001121e) (w 0x13e00488db0982 0xb8c46582671379 0xcac75e839f006e 0x236c25a84c104ca)) (q (w 0x44878917118a 0x7c08e821b009e 0x130c18088d8803f 0x16dc0d94037803e) (w 0x240c4e889930a9a 0x24342578ad50d4e 0x7c01b891f11b2 0x2d1c27184ee809f)))) (q (q (q (w 0x16dc3288df51242 0x27444b087271482 0x1a9c35286ad1206 0x244c25984af15aa) (w 0x206c26084b51182 0xdc48f801f098a 0x158201bc04f11b2 0x320c3078ae9006a)) (q (w 0x42c46e40358b6e 0x7cc01b404f91b6 0x23c200fc345003e 0x111414b40379676) (w 0x54075811d8016 0x12cc46784910367 0x2b54477421b803e 0x1fd2142c03504cf))) (q (q (w 0x275411d82d501ee 0x17242c98b9e81ef 0x110c2db87f511de 0x2c2f185fd0bee) (w 0xa141228a3301ee 0x401b8553039e 0x20cc08e40378012 0xde01b8491002a)) (q (w 0xda07bc16f00b9 0x47610d801f0966 0x1bd20b1c38102c5 0x11bc68b832b077a) (w 0x12ec43f88af11e6 0x324a14bc87f099a 0x1b407080cb018e 0x12c109805d00b2))))) (q (q (q (q (w 0x1bf4356800111e2 0x1fc13e81991a2e 0x32e12880010252 0x1ab406585c90fe9) (w 0x95c4e18d170dfa 0xa5c47d80090a36 0x86c08e887f0602 0x12cc0d940cb803e)) (q (w 0x14ea065c0cb0922 0x3ac00584450352 0x233c248846f002a 0x195430785c4823b) (w 0xa1456a85bf11de 0x1acc07680fe8353 0x134c13481c503ce 0x1ab43608bf101ca))) (q (q (w 0x1bf43b780c9127e 0x24e41958ccf0dea 0x447888af04ca 0x42c47d81a905ca) (w 0x204c25e84d110fe 0x7fc21140ed8966 0x98431b81df0bda 0x1114041865506de)) (q (w 0x400a800b0b7a 0x20e00488330216 0x12cc08e8d1101d9 0xc6a065c0cb003e) (w 0x54075800b088a 0x3ae06588d8802b 0x4b42168e550015 0x320c31a80ed8a12)))) (q (q (q (w 0x1ff207fcad51206 0x154a08ec5c91456 0x164c59b890d0796 0x1a9c1c389e705aa) (w 0xb1c481837f023a 0x17207fc00901fe 0x3fa02ec16f16ce 0x3ac00f88f70966)) (q (w 0x1f7420b416f8196 0x11bc028832b123a 0xb9c4608913003e 0x247c07584cd0976) (w 0x2a028c0cb02de 0x11d4096850b085a 0x248428384b301d7 0x7c06588f700a2))) (q (q (w 0x2cc3e7800a80a3 0x134446c40b38406 0x172470d87fc825b 0x134448f83870d4e) (w 0x142440d82e511b2 0x32c00f88f700a2 0x10ec4e7401f8966 0x225c26188a280a3)) (q (w 0x5be15786248197 0x6ce1f884c304cd 0x227a0e2c0351119 0x32c4494203898a) (w 0x84e3d882b28197 0x86e43f84d10835 0x98664185b708d5 0x1e5c42486af0cc5)))))) (q (q (q (q (q (w 0x16b4205824b0a7a 0x275432e86310016 0xb740c782d503d6 0x22642c985490346) (w 0x994519826114da 0x73c10381c5048a 0x130426288090aa6 0x2274447889b096a)) (q (w 0x425988971126 0x23420c7c0090c82 0x2d2a052c113014a 0x241a1812b066a) (w 0x71410181a8838b 0xd0c07c8035014a 0x296259801f031e 0x24620c7c18704e1))) (q (q (w 0xa044de8179145a 0x2f540c382650442 0x23540c784a10c52 0x233c26384b7114e) (w 0x30b20d4c8db0226 0x5e41b087070462 0xb54095814102f3 0x9fc03485970502)) (q (w 0x243c1328187031e 0x197c15984c3122e 0x5e20f5c009020e 0x24e4140814105aa) (w 0x61c0c788130256 0x1a42cb84d104ca 0x7ac47988f110fe 0x197c000861f020e)))) (q (q (q (w 0x32c0d481b30012 0x32c10988ce82f3 0x84a0c7c009003e 0xabc0c7821b0012) (w 0x7c05280cb02f2 0x2b5402740a58012 0x22941a18035120e 0x7c25986410216)) (q (w 0x42c07c88a4809f 0x13e00f84b3009e 0xaca0bccead11b9 0x32c00481790d42) (w 0x13e052801f009e 0x21443088053091d 0x4ac4c5851b067a 0x61c0348eb5018e))) (q (q (w 0x3e400088f104ca 0x21fc46784d11026 0x13c44b88fb0216 0x13e00f84b3014a) (w 0x131440d84b30389 0x13c45088f711b2 0xbc468c4053803e 0x27445f8d231286)) (q (w 0x260448c40a584ca 0x2943a241798862 0x23dc02980c2814b 0x4d4732404f809e) (w 0x24350405380b2 0x4d6363857c8187 0x3cc08f86df091d 0xe042c0418f88ba))))) (q (q (q (q (w 0x247c096881a8353 0x7c450804f009a 0x2f4458a805c825b 0x63c0a081230c1e) (w 0x96c55180f301b6 0x10143dd845d0272 0x137c19a405d8012 0x2402e837d00ae)) (q (w 0x164c0578b3280af 0xb45e8405d86fe 0x243468e819f010e 0x3cc02b890300ba) (w 0x23643dd845d1546 0x2d24217843f1cca 0x4b409c84051a1a 0x13c026891f0966))) (q (q (w 0x2400f88a104b6 0x4b2016c04f0a12 0x7c450802d0d42 0x37143d8402d8012) (w 0x2284016812d0012 0x124400a401f803e 0x56259804f003e 0x38a4357801b01bd)) (q (w 0x114c57b401f8f0e 0xb601d80770036 0x24fc60580211369 0x8622a82ef13a2) (w 0xee22a84530bdd 0x14b4481842f1b41 0x244c460801f005a 0x184448401f802a)))) (q (q (q (w 0xcc4010402d8702 0x2bdc35386a5065e 0x334c06f8943199e 0x7c46c402184ca) (w 0x248200fc81b04b6 0x399200fc01f175e 0xcf40738121025e 0x1b0407281030a36)) (q (w 0x248437e80c70d5a 0xbcc1518d2f199e 0x206c00a801f123e 0x123200fc8f704ca) (w 0x16fc06382c1092e 0x1eec19183351286 0x4ac5198bbb06c2 0x7c41b831304b6))) (q (q (w 0x282c49c404f8012 0x22fc7148eae80af 0x1b8419d894314f2 0x15c16f82f10dca) (w 0xd8419188d90c52 0xb54095825b1182 0x18a402b890d17aa 0x23dc00f86a11242)) (q (w 0x244c027891f002a 0x39943d0405d8012 0x10bc0fd40778ffa 0x1ec03680c70156) (w 0x2eec0058239105a 0x87c253407b8012 0x1a9c352837f128a 0xf8c02980e510f2)))))))) (q (q (q (q (q (q (q (w 0x96c46c849700f6 0x15c17882df0256 0x248403b8c470c52 0x13c48f801f0d42) (w 0x2402e801511ee 0xb7c17886e0803f 0x14e21a8c20809f 0x2acc02789471476)) (q (w 0x18a41328bd5083e 0x40c127810480bb 0x744e386fd0d82 0x2284172801511b2) (w 0x7647b801f1036 0x148c104843503f9 0x231c1a68a470a5a 0x2584393878714ba))) (q (q (w 0x1a9435686af127e 0x10d4296407b8656 0x22fc3938c211332 0xcac379834d14d6) (w 0x1ec51981ba810f 0x247c4608913002a 0x11240cb40ab8372 0x28cc3dd85bd13aa)) (q (w 0x2ac49087750c66 0x23640dc8077123e 0x2447b88a1002a 0x3aca00ec01f003a) (w 0xdc2001c4790006 0x191475789bd0362 0x1b5c3c384a10442 0x1aac35789d1128a)))) (q (q (q (w 0x39427684f30d4e 0x7e314806918f6 0x2bec1b88645123d 0x10c4140814f02a2) (w 0xb54296860b0c06 0x11e43c38467198e 0xdec4e88993128a 0x21e435386af06f2)) (q (w 0x1a446084af18f6 0xdc203bcad51206 0x11b4322845306f6 0x2ae4c9894508ce) (w 0x23dc00e801500ed 0x13cc1b8401d91b2 0xa742968b9d07ca 0x25143c3846d0c8a))) (q (q (w 0x18a435386af1326 0xb04117848680ef 0x26dc5b08c430c22 0x2418985b70342) (w 0x13c1c0813481cf 0x27444c9821f08da 0x18a402b86a70d4a 0xe0466081a88207)) (q (w 0x11b41c08116820b 0x1bf410f89e30dca 0xb5423c41218dea 0x4b600481de8247) (w 0x2a8a09ac0090669 0x2452641518012 0x67e00482c8832f 0xbfa0d4c0090ecd))))) (q (q (q (q (w 0x245c241b18012 0x6ee00487c48367 0x29a0e2c009171d 0x2464340a78012) (w 0x7ae004830883bf 0xc320fec0090a41 0x2422f42038012 0x826004831c840f)) (q (w 0xe62109c0091715 0x24199421b8012 0xf6004803c8443 0x682117c009062d) (w 0x240ff41a18012 0x506004814083ff 0x1ec211cc0091451 0x2412b424f8012))) (q (q (w 0x19e004806684af 0xbf2086c0090219 0x2401242678012 0x9a6004839c804b) (w 0x101a0fac00903e9 0x241b142718012 0x3e004800e84fb 0x111a056c0090159)) (q (w 0x241dd42818012 0x4560048114850b 0x126a10bc009042d 0x2424e42978012) (w 0x2600482cc8567 0x74450804d04ed 0x2acc027427784ca 0x87c5cc86631792)))) (q (q (q (w 0x1d5456786af0dfe 0x9941bf846d0ebe 0x36aa10fc629157e 0x244c10f890309be) (w 0x236455f82d51182 0x30c490421f8646 0x2afc16a8361043e 0x5413b813911b2)) (q (w 0x96c00e804d123e 0x1c2c55c421f9142 0x75c40d40dd81ba 0x247c6e28265049e) (w 0x1a400e88a1009a 0x11e456341d7843e 0x9de56088d8843f 0x2b74353843f0399))) (q (q (w 0x16dc46c82c7070e 0x9dc48f41cd803a 0xb9400a81cd04ef 0x271a0e6c1d71036) (w 0x236455c875f0dfe 0x5440d81cd1206 0x138416341cd83ae 0x75c00e801504ee)) (q (w 0x217c08e42c1839a 0x7400a88d906fe 0x734160890304ee 0x236208ec1d7002a) (w 0x5440d82e5043e 0x236208ec11d03ae 0x47400e84e101fe 0x760eb801504ee)))))) (q (q (q (q (q (w 0x1042bf83951091 0x29841c0837b0c0e 0x1e6c37e89e308da 0x99423c89390e06) (w 0x10d46e98c068083 0x27842a587930efa 0x164c0ad875b1326 0x3fe0998ab906fe)) (q (w 0x148a08ec13506bd 0xf7a0e6c91912fe 0x75e1958a5d073e 0x47200dc01b0041) (w 0x860a8812b049a 0x1df4567899303ad 0xf4208ec52d0f0e 0xcac03d8ad11726))) (q (q (w 0x2e643288c0a83af 0x87e1328acf0dfe 0x9362be86630241 0x9345ea86c7009d) (w 0x8ca126c2df0c52 0xe6c0ee42338d52 0x119c60b852508aa 0x1abc4c981b70f0e)) (q (w 0x3941bd86a70d56 0x416082806910f2 0x119c5f086070311 0x1a94218899313d2) (w 0x39408283af0d4e 0x11b2082c06910f2 0xec60b41899486 0x1aac4c981b708ce)))) (q (q (q (w 0xee03481890d4e 0x1bfc567818702b9 0x7760668be082bb 0x233a009c0010025) (w 0x1e8c21342779572 0xb060ae81870ebe 0x243a0e0c2e50381 0x2372018c9110062)) (q (w 0x2342162c9230372 0xb2608388ff0582 0x2f84130840b0825 0x28cc33189e3048a) (w 0x202435386fd032e 0xb54001847904fe 0x2274447889318f2 0x16420cbc26501f2))) (q (q (w 0x102432283e30b5a 0x26d44f1814f0faa 0x1b9c00c812117c2 0xb7c178824d0cc6) (w 0x1544449813f0206 0x7345ea889d111e 0x226c0cb88a30c52 0x3e4452800101f2)) (q (w 0x6668880f9112e 0x40e00080f91135 0x17fc6d184430825 0x16b432e825d0476) (w 0x2abc12582d50fda 0x1bfc0db87931272 0x29b455c875f0eb6 0x3e444c85931126))))) (q (q (q (q (w 0x6c40e41218a3e 0x152446d80c5049e 0x241448b82af0b26 0x41c13288a31246) (w 0x6e00c81030242 0xabc151824f1029 0x3161328899120e 0x1a9c052845b0e21)) (q (w 0x22fc0fd80df086a 0x41c132809d00ba 0x15c02781cd0a92 0x2274452862917aa) (w 0x740818015055e 0x2064187880e809f 0x34ca02bc2650546 0x237440f8ab913ae))) (q (q (w 0x15e12d815100ae 0x2274452830f1125 0x3142a4804f00ae 0x40c00a80190036) (w 0x128c4044019803a 0x15430e401b8b5a 0x64237804f81f2 0x278c6dc4019803a)) (q (w 0x24e40b486fd0ad2 0x31e42db82d504ae 0x3e445188930242 0x12a40e140558206) (w 0xefc2b44057837a 0x4442dd816905aa 0x92c00d87ec80bb 0x1e4c5578d331272)))) (q (q (q (w 0x1d6c0a787370dfe 0x2ae409980af0ebe 0x17444c8a6d0b26 0x226c449825704a2) (w 0x13c000805501f2 0x7400a846f0032 0x6e083801e8033 0x447e8ad511a5)) (q (w 0x1d7c2e781dc809f 0x1a40ae82c91d6a 0x99447f890711a2 0x237202ac187020e) (w 0x15602a8ad50236 0xb541898003102d 0x4469890918f2 0xc00f890e8007))) (q (q (w 0x41c00089091222 0xfec57e81248007 0x6ec1ac8035045a 0x3c42ff85f70622) (w 0x236c0a081a118f2 0x187c2a8800112de 0xd63af8be0803f 0x41c160815d0b9e)) (q (w 0x1a475a80cd0b2e 0x1e6a052c18704ca 0x245c2bd8c790246 0x207a057c59f0b42) (w 0x31e416a83130082 0x7c05780a51246 0x3ad406385970a3e 0xc0c3826500d2))))))) (q (q (q (q (q (q (w 0x235400d88dc803f 0x16840558b728037 0x18a41e781c70b3e 0x61c2cb8107014a) (w 0x55408b86f08083 0x278c23d820b0482 0x36dc6ab84b9035e 0x1a9c36986fd08fe)) (q (w 0x41c23c89390e06 0x1a475a80cd0b2e 0x355a055c18704ca 0x24a4400843b0076) (w 0x246c0a080ab05aa 0x400f801b0082 0x187c00185970aa2 0x13c2cb80548007))) (q (q (w 0x165c08240038006 0x6400a80028037 0x2b544674003803a 0x294467401f91de) (w 0x344447888fb11e6 0x7400a80030002 0x41444940038032 0x165c44e888f002a)) (q (w 0xc44d88a50032 0x225a020c01d0002 0x7400180411a22 0x18e41da85fe8007) (w 0x262c12a85bb0c1e 0x123a020c2571b3a 0x74c308863901f6 0x3674009898b067a)))) (q (q (q (w 0x406182570a36 0x9940c38eb5018e 0x64020804f00d2 0x640f9801d0006) (w 0xb5463c4003803a 0x24440a68ebd121e 0x18463940138002 0x235446e832b010e)) (q (w 0x278c1a34019820e 0x11e437e86a70efa 0x6613280191272 0x2e4c1cf8ad11a95) (w 0x245c195807b023a 0x10608388db1246 0x6416a8c7905ce 0x173c6f340138026))) (q (q (w 0x198c2338be10c06 0x1bf44b086ad13c6 0x23c447980ef0dea 0x23ec46780011a22) (w 0x392009cd110026 0x10c40348c7b0466 0xcea027c06915da 0x2744f080b700a6)) (q (w 0x99447e88d306fe 0xeb43f840538656 0x203c51983c301ca 0x75a02ac2e500f6) (w 0xe7c02a811d086a 0x14e19580530032 0x242446a80ff11fd 0x1904000805300ab))))) (q (q (q (q (w 0x1b82029c013020e 0x334445f875f1c72 0xb8c16b809d1572 0x241c00c82650f8e) (w 0x14c488891b11ba 0x660098001020e 0xc60a680410061 0x6600c82c50002)) (q (w 0x27a4136815b043d 0x1d6c0d18d71159e 0x994195875f0eaa 0x9dc2a4859306fe) (w 0x23c445788f3119e 0x187424888ef11f6 0x6600c80130002 0x540838055009d))) (q (q (w 0x4c320801d0002 0x7400180150032 0x7400180010062 0x254446e4031802a) (w 0x6400980310083 0xc600a801d0006 0x70440a8dff006d 0x2214407403791a2)) (q (w 0x2d4c09887f0809f 0x20c0ab8b97047a 0x2b5402780fd05ca 0x1a400f8491006e) (w 0xde00c8013068a 0x124456081450fe1 0x1f5c3948b17003e 0xdc43f82e714ca)))) (q (q (q (w 0x6400980310082 0x4e0018015003a 0x6646981b9121d 0xb5421789a304fd) (w 0x95c132811102ee 0x3406b832c8063 0xfec27389a704ea 0x74c12885bf0bfe)) (q (w 0x363ba825703ea 0x32456786ff0f6d 0x3408540378ebe 0x106000854f0a3e) (w 0x348c4ce80c916ed 0x236c04e82e704ca 0x99420f88d511a2 0x27401b8cd0809f))) (q (q (w 0x241448b8b911572 0xde132841f0372 0xdc02781e104ad 0xc40208019020e) (w 0xc00983010002 0x95a00cc01d002a 0x66c68888cf00ba 0x32018c3450c3e)) (q (w 0x36000810b001e 0x23bc13b84c90ebd 0x153c006887f1a22 0x7a006c0010062) (w 0x64018800d1a22 0x740098003002a 0x3614787da8007 0x4e1e9843f12e5)))))) (q (q (q (q (q (w 0x36b449c825b14e5 0x1c2437e89750726 0x2284489876901ea 0x236400188e908c2) (w 0x5600188e901a2 0x247a00cc3230e79 0xcfc732401d93ba 0x8ac19f401f80b2)) (q (w 0x76001801c8063 0x74173800309c9 0x12546894015802a 0x7b40b1401d8896) (w 0xe0c458891d0506 0xde17389d1128a 0x54401082430361 0x33240fb85f68043))) (q (q (w 0x84a020c25b0bb2 0x2bc42b4404f89d2 0xf640b485bb0332 0x1561fc844e80a7) (w 0x1760fe83530d29 0x16aa03dc5cd1711 0x250a041c94d01a2 0x3440418d53108e)) (q (w 0x21e04588ea8107 0x7e2045c2af04f9 0x244204ec0150006 0xb2c46f40a5819e) (w 0x22e19e808a8157 0x2332057c4f302f1 0x73c02b40b78006 0x27c00088b70366)))) (q (q (q (w 0x22540b7849304b6 0x17f204fc003002a 0x112c12e8b491d02 0x1a9c3ee85c90fe6) (w 0x2b0401b88110966 0x27c05586291376 0x2dc00a8003010e 0x12cc2d6847e806f)) (q (w 0x94422584ad0bfe 0x17244e181c50fe6 0x345c37e86ad0a1e 0x21c04f80ab05ce) (w 0xdc00188ed016e 0x2741a281f3002a 0x124c0b74037802a 0x3e400a409d9126))) (q (q (w 0x226c2788d6e813f 0xdc000809f112e 0x8a401b40ab802a 0x22642c98082816f) (w 0x2da041c3971a8a 0x226c452808305aa 0x401b809f1146 0x1ca041c0150156)) (q (w 0x20e00a8083066e 0xd941ae80191c4d 0xdc11482d505e6 0x6600a82af04b6) (w 0x27600a80030139 0x237404584db101d 0x224c00a80370032 0x226a00cc083013a))))) (q (q (q (q (w 0xdc00a8001008a 0x2c0200cc019013e 0x2f1a022c0150006 0x30459c82c71d1a) (w 0x6400a80010006 0x21fa001c03701a2 0x5400c80031532 0xe01b80450a3e)) (q (w 0x6400180d308c1 0xe4c4694003806e 0x287446940199212 0x33c01b80150002) (w 0xdc00c8003006e 0x33c00180150002 0x3b2001c003006e 0x93c44d40159466))) (q (q (w 0x11142104019902e 0x9e41118534806f 0x20e2638e52808b 0x105a045c25b0bf9) (w 0x5204ec4cd0976 0x2341e6401589c2 0x27e1d081a6811b 0x36ea055c00304dd)) (q (w 0xce205bc00302da 0xac45eb40c58006 0x13c433d40d38006 0x3b6001826681af) (w 0x3be2c7842f1771 0x10da022c0451219 0x3abc43640f1927e 0x1e1c15f88c7069a)))) (q (q (q (w 0x1ab435789610e4e 0x2be31480af0d4a 0x164732825d09ad 0xe5c03a40f58006) (w 0x3e61f4837080eb 0x1a408380af01c9 0x167c24f40af8656 0x2be3148597015e)) (q (w 0xc1fa8617048d 0x61c60c8da881f7 0x314c13d82bd0eae 0xcac26e8a47069a) (w 0x13b407c40ff8f66 0x3e660c85270a5a 0xeda081cb9d0e55 0x130c48f85b70572))) (q (q (w 0xc0b688d90966 0x251456b8480820b 0x10e4129410b9326 0x2f346f38bbf0296) (w 0x1c0c3be87dd148e 0x2e4c279810b0e42 0xcac16d82eb16fa 0xc314816d1536)) (q (w 0x46e1818ab68223 0x44445080bb0552 0x5b448988d90c52 0x9c2088c003020a) (w 0x1c0a08ec0030252 0xdd41154121856e 0x31a43fe811d0252 0x2f34293842f09d2))))))))) (q (q (q (q (q (q (q (q (w 0x444490810511b2 0x180c05841118006 0x23644c9816d0216 0x414088877d0006) (w 0x185c200844c8163 0x16dc15c8ae907ce 0xc0b680b1123e 0x247c2db80a28163)) (q (w 0xc46c84b30986 0x1f9407c86448147 0xbac25887870fae 0x46a07cc6291536) (w 0x331475241058006 0x251402d84ab0e36 0x1df471487290d5e 0x23c40341118f0e))) (q (q (w 0xe22023c129008e 0x310418c82950232 0x11c0388147021a 0x82408e812906ea) (w 0x10bc2748c690ffa 0x24840888bcd0a4e 0x244c46c855101f2 0x2c41a282b50146)) (q (w 0x3fa023c003020e 0x1ab449f89610e4e 0x2b140818a790d4a 0x3082038c5270a46) (w 0x2acc0d28b090642 0x16c255827b18a6 0x258439c8a471732 0x38a43948acf0d5e)))) (q (q (q (w 0x1c43c3877b0efe 0x23a400489210656 0x28c0238461123e 0x41c058891311b2) (w 0x26dc48f40478006 0x1c646c84b30986 0x25143228d670c91 0x29e408187a90d4e)) (q (w 0x148c31485271d5e 0x2ec03889130aa2 0xc46c891f1142 0x24840278526811f) (w 0x228405d8071011e 0x764486408f8006 0x17341b883f71526 0xbdc4638b89186e))) (q (q (w 0x191432485ad03de 0x3f448985510c52 0x247c45080bb00e2 0x25143c38acf11b2) (w 0x23c3bd89610efa 0xc08380b1008e 0x1144027897c811f 0x248406188e901a2)) (q (w 0x2ec03888d9011e 0x1c600180471142 0x1c44ee849701cd 0x11e28f80471142) (w 0x1b8445f821d1a7d 0xba416c8a47177e 0xc5439387090fc6 0x1314489802d060e))))) (q (q (q (q (w 0x24474402d91b2 0xc46c8461123e 0x32425784d280e3 0x37c072832903ce) (w 0x1c84353834d1506 0x1c4176849904be 0xb646c802d1242 0x1a9c03b82f50931)) (q (w 0xbe44864077898a 0x1164142814f02da 0x2a94245408f8006 0x18542a680590092) (w 0xaa455b81c3037a 0x12bc001816d04b6 0x23c48f862900ee 0x15444e588e9092e))) (q (q (w 0xb445084c50a3e 0x41c023881b11b2 0x337c04088e880ef 0x243402b89691aea) (w 0x70c0de80490522 0x5b412d82a907f2 0x2f82040c00311b2 0x103c4c98b2b030a)) (q (w 0x1a463d8aed0d4e 0x24840388081095e 0x2284262891300ee 0x11c40d88d9005a) (w 0x8740c1402d820e 0xcac145404781be 0x88400288dd0756 0xffc57e88cd071a)))) (q (q (q (w 0x33c034861506d6 0x36ec2b48893030e 0x1fac15c802315d2 0x236c63c861f0512) (w 0x147c2a8811312de 0x9ea011c0030002 0x232c3868ad11282 0x3341b488790982)) (q (w 0xe7c294859b0192 0x243c48b81870b2e 0x1de1958b9300d2 0x1dc63c82d518e5) (w 0x1de03480010656 0x248c2db82891605 0x8c410240818006 0x207419181eb0b36))) (q (q (w 0xbc3078cf10ce6 0x16ec25f83f506f2 0x165c601825702e6 0x204004890f1c22) (w 0x21c000806900ee 0xc062802308c2 0x2459288a28013 0xb4083800304b2)) (q (w 0x8e2ef851c8013 0x3e4389896309b9 0xb5408240778986 0xc19c802c8103) (w 0x123c0028e98811f 0x8c406380550bfe 0x19cc191859b0a52 0x16ec1fa860f0c2a)))))) (q (q (q (q (q (w 0x237401c825702e6 0x1a40c380af119a 0x44c06280cf0b2e 0x2a6a002c0030002) (w 0x331a01cc6290102 0x10c427e80e50e16 0x4445e6829d158a 0x1dc26180a51236)) (q (w 0x12fa03bc0690aa2 0x124c040c2571aba 0x31403480770c3a 0x428f80050986) (w 0xc12c40058006 0x32c44e801a80ef 0x6e44986410a3e 0x225400d80811149))) (q (q (w 0x32c0478069019e 0x41c00288931136 0x1dc00486410002 0x16001851f005a) (w 0x1a044cc8ac50205 0x21a004c7230e4e 0xc143401b88c2 0x206001828c805b)) (q (w 0x4f2043c0030529 0xc14c408f8006 0x2be00182928147 0x582058c00305f5) (w 0xc0b940c38006 0x32e00181748193 0xae206fc0030fd5 0xc0cf40e78006)))) (q (q (q (w 0x3fe00181a881f3 0xc0a081c00305a5 0xc18241058006 0x29e00180a6821b) (w 0x249a088c00303d5 0xc10141198006 0x48e00181488237 0x822099c0030615)) (q (w 0xc1aa413d8006 0x5060018b24827f 0x86a0a2c0031afd 0xc1d241498006) (w 0x546001822e829b 0x242a0aac0030765 0xc1fa41578006 0x57600183f682b7))) (q (q (w 0x2f20b0c0030805 0xc03340bd8006 0x2ee00180ba80cf 0x9205fc003017d) (w 0xc15640258006 0x5a6001826882c7 0xa220b7c003097d 0xc0b641738006)) (q (w 0x5d600182a882db 0x5aa0bbc0030851 0xc0b3416b8006 0x5e600183a882cf) (w 0x25a0c1c0030831 0xc14040978006 0x65e00183e0830b 0x5a0ccc00307cd))))) (q (q (q (q (w 0xc08a40178006 0x5c60018170822b 0x91a0cdc003042d 0xc0b2419f8006) (w 0x68600182b282cb 0x12120d1c0030369 0x61c07840038006 0x69604780ec81e3)) (q (w 0x5840ae85dd0259 0x36cc56481be82bb 0x9ac1ab41a78b16 0x2c0a0d4c29f0c16) (w 0x16dc062817300d2 0x9ec1a54173919e 0x105c3f28729159e 0x173c38683d107de))) (q (q (w 0x12ec19581870ba2 0x191c0d441b1899a 0x6a638f87cb0eaa 0x1b5c25c814f0215) (w 0x129a0d9c7030e0e 0x251454987250c8e 0x12e20dac6d30dae 0x123c30a81b50052)) (q (w 0x280407884e90722 0x6a4305826b018e 0x6c40d98a11054a 0x165c24f85d10b9e) (w 0x23cc46781070aa2 0x23c4062818708de 0x23e4314832b0002 0x23dc03b889702e6)))) (q (q (q (w 0x38840ad4029800a 0x2c720d4c2570a36 0xb436d82050462 0x30942bd88130f46) (w 0x17341bc802f0a8e 0x3242dd816f02b6 0x1a42cb82570352 0x3140c3802911f6)) (q (w 0x23c4467817311f2 0xa600288f70002 0x23c4016c0cf0189 0xa446f80050002) (w 0x5a014c00511ee 0x236c05b8b97087e 0xf3421f8168802f 0x247c0b680b719d6))) (q (q (w 0x191a05bc0291a22 0x8fc3ee815b928a 0xfbc1bb834b082e 0x1b8c38683d10dda) (w 0x18a419585d10b9e 0x3a435887a482d3 0x379436e81738b66 0x1a0a0d4c94505b6)) (q (w 0x1b1c1c080790186 0x1b84605869f0b92 0x2e6414d81a90dca 0x3d4070818b0656) (w 0x2364489855102fe 0x160c1d8846880f3 0x284415d86090c16 0x25143ce864700f2))))))) (q (q (q (q (q (q (w 0x1f8c56786af1326 0x2e243f287dd0fbe 0x41c26684bb02d2 0x3f44898629000a) (w 0x11bc05b832b11b2 0x42a03cc0291a22 0x2fdc69440c38c52 0x1d4c0ea843d0f96)) (q (w 0x66434388490b5a 0xde41c0837b06d2 0x15d407a83c5078e 0x5fc0c685710aee) (w 0x23644898005020e 0xaac398841c81c3 0x3d632386450dca 0x3d43e889a117c1))) (q (q (w 0xa9450880cd04d6 0xafc5c485cf01c2 0x18a400285511a0a 0x2e6439b86a71226) (w 0x11bc46c80c30e06 0x5b405b80291a22 0x1e406187dd0656 0x34440b680b711b2)) (q (w 0x27406140798052 0x1e438f872112c2 0x23641958005020e 0x11bc0b680b71226) (w 0x206a03cc0291a22 0x236403c809d83e2 0x1e605b80291a22 0x379415081730585)))) (q (q (q (w 0x3aa05bc26b05b6 0xac02940c38a0e 0x270c128805507f2 0x141c0b68257030a) (w 0x34442b580791242 0x2ac04840538052 0xf2c659812d0b72 0x24342a681611d62)) (q (w 0x3444029805582da 0x133c5a340538052 0x2f8411b857b097a 0xe540d7860904d6) (w 0x3c436b80cd1422 0x14a44c9893f13d2 0x165c35386a50d56 0x4fc40d84af00d2))) (q (q (w 0x61c46c8913123e 0x1e61958d11020e 0x57205fc0bf028d 0x243448f85b701a6) (w 0x248203ccd1100f2 0x1c6688807900e2 0x8dc06684b10069 0x1a41958c610a52)) (q (w 0x165c24f85cf0362 0x140838187006b 0x2364489862908de 0xa4688805300e2) (w 0x1ca40ad84b080f3 0xcac20b87e50fba 0x34e25d84cd0c52 0x244c2378005020e))))) (q (q (q (q (w 0x386688807111b2 0x51c3f2807b1b65 0xbac065814d0962 0xcac54d803905aa) (w 0x1e448680e10a9a 0xad446c8913013a 0x14c03883451a22 0x4142b340398052)) (q (w 0x3242dd8087071a 0x141c12b8111085a 0xec1d780f080f3 0xe042cb82f902ca) (w 0x584486403b8d4a 0x134461284af0076 0x95c03c81e11036 0x2364489892100d2))) (q (q (w 0x14c15a80710072 0xd1401485511a22 0x1c0ca80168073 0x3622003c0a107ae) (w 0x2b3c0ed8647016e 0x1d940c5871f0f96 0x188c417876b0ec6 0x18a419583971af6)) (q (w 0x13d406a845101a2 0x64c07b40178f7a 0xe34056812d0056 0x65c01985b902c6) (w 0x24342a681611966 0x244c474809d002e 0x15440b680c511b2 0xa401c8007020e)))) (q (q (q (w 0xa9c2ed8b7e8057 0x13a422581d1001a 0x1ef41c8890d0ffa 0x17c06880cf0e2e) (w 0x244c4748495013a 0x2332006c32b11b2 0x239401a4033819e 0x61c3148005020e)) (q (w 0x1efa01ac0cf0066 0x1fe42748b490966 0xe3c38b87bd102e 0xd4471811301a2) (w 0xcac015800d0002 0x360148039000e 0x60a015c9c30291 0x34a43fe825d0682))) (q (q (w 0x206c6bd876b0d5e 0x11440d180d5121a 0x2364474892101a2 0xa9c6f54035818a) (w 0x11201dc32319ce 0x1164748921019e 0xac0b78dbd01f5 0x3092015c50f085a)) (q (w 0x714408816f06f2 0x233428789c30056 0x205a029c8ed00d2 0x33c089838f0056) (w 0x1140008053014a 0xe4003800d006a 0x89c0de40078052 0x5d412d808b00ae)))))) (q (q (q (q (q (w 0xae0ba80ec801b 0x14e430c80270205 0x2d6c2258e9900de 0x15c080800d0092) (w 0x6b42b581bd0386 0x228402a817504b6 0xa4688800702da 0x24a40128e1a801b)) (q (w 0xfac65a40258896 0xc9c084819e804f 0x4d400980c90b76 0x1740c783610f76) (w 0xa9414f80c704c6 0x10b405d80ed1a22 0xe8c3dd40138a12 0x2e340a3861501b6))) (q (q (w 0xc9c01780850ace 0x8c41b081350b76 0x1a425c81af029e 0x2ec6888597030e) (w 0xbe284842d021a 0xc8c1b08aa500b9 0x1b6449f86ad0026 0x1a405d802f0da2)) (q (w 0x3b428481870ad6 0x182c3308b2a8027 0x512017c187053e 0x16c1c081170d92) (w 0x264c36b86ad08da 0x1a438187070e12 0x1b143808144806b 0x12e40d781e30d1e)))) (q (q (q (w 0xe62cb818700d2 0x16c303842b17c1 0x264c4f486ad1656 0xe436986d10db2) (w 0xd4017832f0662 0x25d4009881b09a2 0x41c2a881870b2e 0x13448f8913000a)) (q (w 0x236400680071142 0xb42009c0291a22 0x10142a2885508fa 0x2ac04884450396) (w 0xa9c0d385dd025a 0x5842a680bb0272 0xbe688890d1d62 0x17c42f980270121))) (q (q (w 0x3fc09683610156 0x5842a68e6f0b16 0x9e688890d1d62 0x2c5409280c7008d) (w 0x4d4013817f004a 0x206c26889750a12 0x24340b08eb1005e 0x247c00680050026)) (q (w 0x236400388a1009a 0x3532002c0291a22 0x141c0ef82550146 0x344445080051242) (w 0x2252002c0070052 0x23a2006c8a1005a 0x3401581a5019e 0x360148007000a))))) (q (q (q (q (w 0x4e44d80011141 0xe3c40d813917d5 0x69408988e9092a 0x1400680130056) (w 0x4da002c029000e 0x3a469f400780da 0x9ac16d86dd0d72 0x3752006c9bd07a2)) (q (w 0x4e15d8605193e 0x96449815511b1 0x6e050801b13b9 0x1d543bd813b0a59) (w 0x30bc6ab40278d4a 0xcfa014c23d00c6 0x224035811f01e6 0x2ec2016c12901b2))) (q (q (w 0x293c293877d0c06 0x11546da8a2e805f 0x119438d81590c16 0x1f744c9894508ee) (w 0x18a41bf832b1a0a 0xd3c04c80e2806b 0x255438f86a50a56 0x1ff201cc32b0e66)) (q (w 0x28cc02880318062 0x92c2ea4045821a 0x24d44b081c90eae 0x79435386a50162) (w 0xd3c1a68ad117ca 0x232c38c87a90f66 0x1142798a790012 0x244c26184c1123e)))) (q (q (q (w 0x1407e832b1206 0x2b445e58bd2808b 0x2e460d83d1137a 0xd341a781e50c52) (w 0x21e2004c32b0012 0x2448f8a33003e 0x41c022802f09e6 0xdfc1958b931226)) (q (w 0x2647b80051206 0x26f43428e290771 0xbe26282d9183a 0xcac636820f1a01) (w 0x3341c28cd2808b 0xba416c802f137a 0x1a044cc810e805f 0x1c8439187271326))) (q (q (w 0x1a3c0178d2c808f 0xba4023834f177e 0x25845cc804505b2 0x31b42798027127e) (w 0x2e4c004881b098a 0x240c47b832b0232 0x1408388d91226 0x25a004c8e91142)) (q (w 0x202013c0df04b6 0x4d40b385bf1372 0x9e06f8175004e 0x82017c0bd017d) (w 0x804757402182ea 0x2da466b40459742 0x12626583850b5e 0x1f44868bd1040d)))))))) (q (q (q (q (q (q (w 0xd6c5c48135168e 0x13a42d882d51a32 0x2e6c17086450c92 0x25843be87d5082a) (w 0x278c2178431025e 0x212c3fe87551326 0x125c1bf83db1572 0x206c26588d90092)) (q (w 0x244c460825b0042 0x23dc48f89030c52 0x23dc08c800502ea 0x86002800911d2) (w 0x46401080270011 0x314004c00511ee 0x377c1e0800c8043 0x2b3c4a287390f3a))) (q (q (w 0x105c3f287dd0fbe 0xdfc2a484bb099a 0x18a42c983670656 0x291c2e4814a801b) (w 0x22b439086a70fba 0x18a454d82db05d6 0x82006c00d06fe 0x12600280278232)) (q (w 0x1463fa806317b1 0x17dc50885ad0241 0x58c05781ff04c6 0x10bc0c885fc80a7) (w 0xbc0c480d90112 0x14e094865f00a6 0x18a4507860b0429 0x15416a805280ab)))) (q (q (q (w 0x2c4c0a7803509d2 0x144034837f109a 0x18a400985cd0362 0x233c2ca88f3115e) (w 0x61c44b832b11de 0x24000804911e2 0x23ba01ac0050042 0x1a41bf80050d12)) (q (w 0x165401a88f901ce 0x233c004800111e2 0x14010804911de 0x26ac2d78424806b) (w 0xbb44a78a9b0026 0x61c19585950c52 0x133c1ca8bda8027 0x57c1258153097a))) (q (q (w 0xdfc0d5884d10f2 0x204c47988af11de 0x1460028069030e 0x22bc4778013119e) (w 0x2400088f111e6 0x12444b80351026 0x93a01ac0050042 0xd60048035011e)) (q (w 0x1a443c84d100a1 0x1440988ef06fe 0x12447888cf006a 0x2601080090002) (w 0x14004802711bd 0x8600289028013 0x363422b841117d9 0x25544ab852b047e))))) (q (q (q (q (w 0xdcc01c81e5041a 0x22844d984a50656 0x34408384f11226 0x1ccc05a40278012) (w 0x9e0628026806b 0x13c406880351141 0x35c00440358012 0x33c44d4039804e)) (q (w 0x401380090072 0x84446c4027806a 0x9c03b800909e2 0x23c41958074804f) (w 0x9c00488f70002 0xd41ea8896806b 0x2447b800111e2 0x26c4704009804e))) (q (q (w 0x18bc013c0050012 0x234201ac005120a 0x23f447f88b3002e 0xd401389030002) (w 0x69444c4017800a 0x144818009002e 0x19143c8824a802f 0xd63c7819c804f)) (q (w 0x51a01cc02b0011 0x2a2003c007005a 0x9740988e1b011a 0x344402c8e650896) (w 0x10346ec402d8a12 0x239c1e483c50c0e 0x24d40db87270692 0x1ab416a84bd1326)))) (q (q (q (w 0x1a2443c86a70d56 0x23641bf802d01ca 0x11cc68880151036 0x20200ac1070a3e) (w 0x184c15a812302f6 0x39c0bb81331a22 0x2c72024c005009a 0x4c43f8823d006a)) (q (w 0x1244008818700d2 0x4628488d90226 0xd24206823d0e9d 0x12f426783c51086) (w 0x21e40db872705aa 0xdfc35586ad0d12 0x244c40d84af00d2 0x12cc0348c66806b))) (q (q (w 0x4401a84910166 0xcac00a80490a12 0x2428f8473002e 0x5044504015820e) (w 0x147c239804d002a 0x3bc2fe40158012 0x54412285dd0326 0x21e435584b3036e)) (q (w 0xb446c837f01ca 0x11cc2cc8593121a 0x540048d110a3e 0x2428f847307ae) (w 0xef43524015802e 0x21e407284bb099a 0xcac08380090a3e 0x23641bf89131cca)))))) (w 0x5b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,140204712927389),(2,229),(3,68010268676051859464658984),(4,1835135),(5,14631420108),(6,1416267478904515321151466564186386519764041756),(7,140204712927447),(8,557138001278603087100548464681),(9,172884213733461342913997383313088082944029),(10,8523841622),(11,1040484),(12,1035929076210597916),(13,14362312789),(14,1148554259522568337),(15,1117012564891729929),(16,2031716),(17,17114808527),(18,123709487218752),(19,37783433354956538223755349),(20,468410098126209041),(21,15101075496),(22,74958714050426116114137153),(23,10537312390),(24,9150566931600165371920),(25,117654657073193),(27,15101280465),(28,12953051176),(29,9408956494008879915071),(30,140204712665272),(31,8707709976289488240677),(32,631425590885602350720634388520),(33,963825851366547497),(34,4612154448320549101645),(35,11843287132413880868893),(37,69520577224711166858862737),(39,140200685838431),(51,140204444229792),(57,138555177050236),(65,123315045764145496264917058),(71,16711688377),(73,572017632392921147),(75,869299194305052712),(78,9150287691929185067073),(79,8523377664984241242311),(81,12953559213),(82,1144040757645729833),(83,17114833111),(86,12483698728),(96,139103523578070),(97,1148541614803312797),(98,2039848),(103,6912925737),(105,21104029996758301920804053878772867113),(110,454914145603731464),(124,12685000861),(131,67),(134,14429692051),(136,140202632257693),(137,835668),(138,1148522918877257861),(140,125350835830825),(141,140200686059680),(142,1148532264726044808),(147,140203236532439),(158,140199612096657),(161,6510272597),(164,140199410892957),(171,881501563393400308432514646020),(181,11074052136),(184,138000320405637),(186,12953526312),(188,16711876801),(190,127001042673703),(192,1396172513494818838),(205,140204713033943),(208,1148538312040022161),(210,16711950529),(213,107900540574275572928626717),(219,3481929),(244,13134550210374361554989),(266,37783433323425292444385340),(268,1148538315999994006),(274,1148544363515281623),(282,1441187619047596049),(284,1148544913069760644),(292,1711436584387829820),(299,17114521772),(301,12953460776),(303,562996686692261900),(313,213859440975876),(331,140203236532264),(435,4686022491058282995759),(438,8302034753246813757468),(443,1000352270494192435406595129361),(455,47834460397597),(481,6510313489),(494,3800484193329906098217),(522,1585335794821480477),(534,123709957972125),(537,9408875427566454497470),(544,1148544913472086056),(561,1148538315932745878),(568,119860794851473),(569,16912449632),(570,1148541614736203933),(577,14362132566),(599,2293801),(600,130870906009286562288074793),(618,136349106315358),(629,16980574295),(638,311992929939422362203222278210),(684,1477295583521316905),(694,4612235513111626752041),(722,1616849446199934984),(747,1612345298226176041),(785,391859901523542054),(803,114859759342613973703311405),(883,1842030525603495980),(885,32038674262801896899411984),(902,14942340130748496445506),(907,292768063391186961),(916,3547457),(968,3121509),(975,3481959),(990,572025878461734977),(998,15385147558010427047996),(1047,1860034479557951510),(1053,1148556458747240655),(1062,3800484180132679155720),(1084,50583239688200),(1108,3837359667078345818120),(1117,1144051208979202144),(1176,1540282755446382614),(1178,3416421),(1181,3383639),(1183,3383607),(1186,3416445),(1200,3383679),(1210,136350247157824),(1228,3514721),(1262,16980574422),(1268,3383655),(1288,1396185707835703334),(1302,3137847),(1308,37782916814591228576940092),(1315,175930383802416),(1345,1441220604597764125),(1354,140203236532443),(1358,1441256895997812796),(1365,1441220604597739537),(1368,1531279404817883218),(1383,3547447),(1397,7896071240446439505981),(1415,140203706269883),(1476,1720444885033402430),(1488,13134644787616005505101),(1506,108211847831768195333365839),(1513,1720444884831576111),(1527,170427591024662),(1530,14020088501504192159789),(1536,13208337187768711766095),(1546,881516070503235683983752314957),(1554,562996687229132808),(1555,1148555359436914878),(1570,932341890627543180),(1587,55531511914504),(1598,14020088513050138288205),(1640,50583239688214),(1642,4686035991409254170653),(1666,1720444885033271361),(1672,16711950551),(1700,7563957791726800871560),(1732,2576128491667288936085707345477676),(1775,14020088513049668362285),(1779,1720444884832075841),(1799,463926292795531286),(1814,21104029996757999467943174895263260718),(1843,55531176370217),(1845,2576128491667288936085706875715628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755182 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xb40868509000d 0x27446c40078012 0x1e00a8017000e 0x34c258875f08d9) (w 0x18a4004851f0ada 0x244c46c837f020e 0x1e00b8015000e 0x12cc0db855906d9)) (q (w 0x1a425788790d56 0x206a016c0fd06fe 0xdfc034802d184a 0x228401c850911b2) (w 0x5400b8009000e 0x1c6888008800f 0x23642688c66800f 0x16bc63e402d9036))) (q (q (w 0x22ac28f800c806b 0x2254004801711ca 0x3f446680430056 0x1c2418015002e) (w 0x3354466400d8012 0x24015889515d6 0x147c00940399022 0x69444a40138012)) (q (w 0x3440880390026 0x23944558017002a 0x1c00488e90906 0x236426880dc800f) (w 0x14060400d9036 0xa940be8b888027 0x5649f8961105e 0x20bc15285771711)))) (q (q (q (w 0x8fa01cc93f12c2 0x1c341a586f106ee 0x1e346ef8c151c5a 0xe438f87cb0eaa) (w 0x34400b854906ce 0x13dc22886290656 0x12600387bd09ea 0x1362b8856f0c45)) (q (w 0x1f946c48acf0301 0xd40268de70126 0x152401c87cb1bbe 0x5c314832b01a2) (w 0xe600387bd08a2 0x2428f80c108e5 0x122026c00508de 0x28b45f740398072))) (q (q (w 0x38b4523804997a6 0x1f2c01a871f0f7a 0x230401c890d002a 0x2364068832b1226) (w 0x5c003804d0c52 0xddc024823e80a3 0x1c06886290696 0x1c3402886f10656)) (q (w 0x1c7c3e580351bbe 0x13d401c890d002a 0x34419587bd09ee 0x18a44608913002e) (w 0x5600388d9009a 0x2400a802b1141 0x547338016802b 0x31400ac00711b2))))) (q (q (q (q (w 0x2e847358d048057 0x25143f086471422 0x1e7c3948acf126a 0x61c1b387a30f36) (w 0x44c46a85490bae 0x5c3148599000e 0x4c03940358656 0x5c73380348027)) (q (w 0x5400981070056 0x26004800708de 0x226c1c7808f0031 0xac00080cf0226) (w 0x1e00380150012 0x23a448f80a71241 0x2648f84eb000e 0x4e16d83250699))) (q (q (w 0x300200ac3290469 0x20c26a83950b4a 0x5437383c31226 0x244c04a843b1556) (w 0x10ec01840158026 0x894086801f1152 0x236424b837f0986 0x164c47489210ad6)) (q (w 0x1c004851f0042 0x560328014802f 0x1bac0f4879117e9 0x2a0c00980150652) (w 0x244c2a48107069a 0x132c01082ed0b26 0x5600480171036 0x92420a8bc509f9)))) (q (q (q (w 0x1c9c4f489451332 0x1c176871f0e42 0x11400b881b002a 0x244c0048549020e) (w 0x9a00ac0210b26 0x8c2fa86270b5a 0xdc00584b30bbe 0x8423a842d0186)) (q (w 0x236447480090a0e 0x1c00a88f71242 0x55c13986c4802b 0x6ac268806119a2) (w 0xdfc00a881b005a 0x41c489859311b2 0x2601080090a92 0x240688e0f11b1))) (q (q (w 0x132c1e140098042 0xd4419486ea802b 0x4e176834d0026 0x12342448219013d) (w 0x309c10281150b82 0x5240568171010a 0x1104587816b01f2 0x49c24b851b0472)) (q (w 0x23a4004890d0bb2 0x4a00bc0071242 0x5412f835103ce 0x5c40d82ed008e) (w 0x23dc0cd891f0226 0x240c48981270bb2 0x23a44908009121a 0x44a009c005000e)))))) (q (q (q (q (q (w 0x4e00480130286 0x248400482971219 0x314003801311ee 0x4e00389208013) (w 0xcf412b80a3012d 0x24450801304b6 0x5e4ba811a802b 0x164498804f0019)) (q (w 0x24343aa80411276 0x5d44818e0f1562 0x130c22880091142 0x1446c801311ee) (w 0x23a400d89dd01a2 0x5a006c8d9002a 0x22840ba800d0a3e 0x2606280130012))) (q (q (w 0x4f408e8d4908e1 0x4490400d8252 0x1c47d8119014a 0x46200ac0050012) (w 0x44c0028009019e 0x662378118802f 0x237200bc017119d 0xc8c008401f800e)) (q (w 0x164c24885070866 0x44c46880330002 0x2400b801f11b2 0x940194011800a) (w 0x2400880170226 0x1408c88f68023 0x4447b81430012 0x10b441d800a802f)))) (q (q (q (w 0x5c283800308ea 0x247a001c0050026 0x1a4016400f801e 0x5c00789030006) (w 0xe00280090026 0x34438b801d0ff9 0x23a400b88a10076 0x3e00480130006)) (q (w 0xdc2fd8a9d0ce1 0x24343908a950bb2 0xf743e686270b5a 0xbb426882151472) (w 0x6c228800f1036 0x22841bf800311d2 0x4400b80131206 0x22007c0050012))) (q (q (w 0x1c45d80050032 0xfc4264007801e 0x3400580590b82 0x4a409e807f188a) (w 0x364017400b8012 0x12c00581a108c6 0x95c0888129027a 0x2c01487f48017)) (q (w 0x16640c38c251026 0x23bc478847306fe 0x11bc000811900d2 0x146c00280090022) (w 0x1e003800f014e 0x140038019112d 0x1e0078d110012 0x24003804311c1))))) (q (q (w 0x23f2003c0050022 0x1c0078001019e 0x1c7338009000a 0x19a000c0110012) (w 0x400a80170256 0x1c6128812800f 0x1a4477847306fe 0x124c01e846f0232)) (q (w 0x5400b808f02f2 0x400480050022 0xc73388e8800b 0x69400480110042) (w 0x1000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  intro h10 h12 h15 h16 h27 h28 h36 h44 h58 h59 h64 h79 h91 h106 h116 h120 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3917,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1111 85),(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨⟨Z288,Z4042,Z288,Z288⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2201,Z3322⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z4143,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,Z1530,Z2411,Z3572⟩,⟨(R u27 Z941 27),(R u36 Z1727 36),(R Z2619 u59 59),Z3761⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3981,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1159 85),(R u101 Z1995 101),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z395,(R Z4076 u60 60),Z395,Z395⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u37 Z2291 37),Z3380⟩,⟨⟨(R u79 Z773 79),(R Z4166 u60 60),(R u79 Z773 79),(R u79 Z773 79)⟩,Z1552,Z2437,Z3615⟩,⟨Z993,Z1808,(R u37 (R u21 Z2719 21) 37),Z3791⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4002,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1206 u56 56),Z2046,Z3158⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4097 u60 60),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R u21 Z1467 21),Z2340,Z3456⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1599 79),(R Z2485 u128 128),Z3661⟩,⟨(R Z1040 u116 116),(R (R u36 Z1839 36) u44 44),(R u120 Z2795 120),Z3841⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R Z4023 u106 106),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1229,(R u121 Z2109 121),Z3227⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z4125,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,Z1510,Z2371,Z3521⟩,⟨Z905,(R Z1656 u128 128),(R (R Z2588 u116 116) u122 122),Z3716⟩,⟨Z1076,(R u101 (R Z1904 u69 69) 101),(R u120 Z2841 120),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3946,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1130 21),(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z331 79),(R Z4047 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1325,(R Z2219 u123 123),Z3328⟩,⟨⟨Z715,Z4148,Z715,Z715⟩,Z1537,(R u79 Z2415 79),Z3578⟩,⟨Z946,Z1757,(R (R Z2641 u116 116) u123 123),Z3769⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3987,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1169 85),(R u101 Z1999 101),(R u57 Z3106 57)⟩,⟨⟨Z404,(R Z4082 u106 106),Z404,Z404⟩,Z1431,(R u101 Z2310 101),Z3434⟩,⟨(R u79 Z805 79),(R u27 Z1558 27),(R (R Z2459 u16 16) u64 64),Z3619⟩,⟨(R Z1010 u28 28),(R Z1813 u100 100),(R u101 (R u85 Z2745 85) 101),Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4007,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1217 120),(R u120 Z2053 120),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z4101,(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,(R u85 Z1484 85),Z2344,Z3495⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1627 u16 16) u28 28),(R u57 Z2490 57),Z3668⟩,⟨(R u21 Z1050 21),(R (R u36 Z1844 36) u44 44),Z2799,Z3868⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4027,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u57 Z1245 57),(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z640 u5 5) u15 15),(R Z4130 u60 60),(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1514,Z2382,Z3540⟩,⟨Z922,(R u37 (R u1 Z1666 1) 37),(R (R Z2593 u116 116) u122 122),Z3722⟩,⟨(R u21 Z1080 21),(R u37 Z1908 37),Z2851,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1141 21),(R u37 Z1961 37),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z346 79),Z4066,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1338 u122 122),Z2255,Z3335⟩,⟨⟨Z721,Z4153,Z721,Z721⟩,Z1541,Z2420,Z3593⟩,⟨Z968,Z1765,(R Z2646 u123 123),Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3992,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1182,(R u36 Z2016 36),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z434 65),Z4086,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1441 u76 76) u91 91),Z2325,Z3441⟩,⟨(R u79 Z812 79),(R u27 Z1571 27),Z2466,Z3649⟩,⟨(R Z1015 u28 28),(R u36 Z1821 36),Z2771,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4013,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1221 120),(R u57 Z2067 57),Z3194⟩,⟨⟨(R u27 (R u12 Z522 12) 27),(R Z4116 u106 106),(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,(R u85 Z1493 85),Z2348,Z3508⟩,⟨Z894,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2541,Z3690⟩,⟨(R u85 Z1061 85),(R u37 (R Z1888 u5 5) 37),Z2824,Z3876⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4032,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u121 Z1271 121),Z2181,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u79 Z647 79),Z4134,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1518,Z2388,Z3550⟩,⟨Z926,(R u101 (R u65 Z1692 65) 101),Z2601,Z3749⟩,⟨(R u21 Z1086 21),(R u37 Z1912 37),(R u120 Z2889 120),(R Z3907 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3955,Z35,Z35⟩,Z1154,(R u101 Z1985 101),(R u121 Z2944 121)⟩,⟨⟨Z372,Z4071,Z372,Z372⟩,(R u27 Z1353 27),Z2276,Z3341⟩,⟨⟨(R u79 Z764 79),Z4159,(R u79 Z764 79),(R u79 Z764 79)⟩,Z1545,(R u79 Z2426 79),Z3603⟩,⟨(R Z988 u91 91),(R u36 Z1774 36),(R u36 Z2663 36),Z3784⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,Z1194,Z2026,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z450 65),Z4090,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1449 21),Z2333,Z3449⟩,⟨Z819,(R u79 Z1587 79),Z2479,Z3654⟩,⟨Z1026,(R u36 Z1830 36),(R u120 Z2791 120),Z3833⟩⟩,⟨⟨⟨Z141,Z4017,Z141,Z141⟩,Z1225,(R u57 Z2080 57),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u79 Z556 79),(R (R Z4121 u60 60) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1503,Z2359,Z3514⟩,⟨Z899,Z1644,(R Z2562 u58 58),Z3710⟩,⟨(R u85 Z1068 85),(R u101 Z1894 101),(R u120 Z2837 120),Z3880⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4037,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1293,(R (R Z2194 u44 44) u59 59),Z3317⟩,⟨⟨(R u79 Z660 79),Z4139,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1524,(R Z2404 u15 15),Z3566⟩,⟨Z931,Z1712,(R Z2615 u59 59),Z3756⟩,⟨(R u85 Z1107 85),(R u101 Z1932 101),(R u120 (R Z2908 u116 116) 120),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3942,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1112 85),(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨⟨Z289,Z4043,Z289,Z289⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2205,Z3323⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R Z4145 u60 60),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,Z1532,(R u79 Z2412 79),Z3574⟩,⟨Z943,(R u36 Z1728 36),(R Z2620 u59 59),Z3762⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3982,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u85 Z1166 85),(R u101 Z1996 101),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z400,Z4077,Z400,Z400⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u37 Z2294 37),Z3401⟩,⟨⟨(R u79 Z774 79),Z4167,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1553,(R (R Z2456 u44 44) u64 64),Z3616⟩,⟨Z995,Z1809,(R u37 (R u21 Z2720 21) 37),Z3792⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4003,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1213,(R u120 Z2047 120),Z3178⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4098 u60 60),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,Z1470,Z2341,Z3458⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1601 u91 91),(R Z2486 u128 128),Z3663⟩,⟨(R Z1041 u116 116),(R (R u36 Z1840 36) u44 44),Z2796,Z3854⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4024,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1235,(R Z2112 u106 106),Z3231⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4126,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1511,Z2375,Z3522⟩,⟨Z906,(R Z1657 u128 128),(R (R Z2589 u116 116) u122 122),Z3718⟩,⟨(R u21 Z1077 21),Z1905,(R u120 Z2842 120),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1131 21),Z1958,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z334 79),Z4048,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1328,(R Z2220 u123 123),Z3331⟩,⟨⟨Z717,Z4149,Z717,Z717⟩,Z1538,Z2416,Z3579⟩,⟨(R u27 Z954 27),(R (R Z1759 u100 100) u106 106),(R (R Z2642 u116 116) u123 123),Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3988,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R u57 Z3111 57)⟩,⟨⟨Z405,Z4083,Z405,Z405⟩,Z1433,(R u101 Z2311 101),Z3436⟩,⟨(R u79 Z806 79),(R u27 Z1560 27),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3620⟩,⟨(R Z1011 u28 28),(R Z1814 u100 100),(R u101 (R u85 Z2746 85) 101),Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1218 120),(R u120 Z2057 120),(R Z3183 u58 58)⟩,⟨⟨(R u12 Z516 12),Z4102,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u85 Z1487 85),Z2345,Z3500⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1628 u28 28) u64 64),Z2511,Z3670⟩,⟨(R u21 Z1057 21),(R u37 Z1875 37),Z2804,Z3873⟩⟩,⟨⟨⟨Z173,Z4028,Z173,Z173⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2142 u10 10) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4131,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1515,Z2383,Z3545⟩,⟨Z923,(R u37 (R u1 Z1672 1) 37),Z2594,Z3724⟩,⟨(R u21 Z1081 21),(R u37 Z1909 37),Z2852,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R u121 Z2941 121)⟩,⟨⟨(R Z349 u69 69),(R Z4068 u106 106),(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1339 u122 122),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3336⟩,⟨⟨(R u79 Z751 79),(R Z4156 u60 60),(R u79 Z751 79),(R u79 Z751 79)⟩,Z1542,(R u79 Z2421 79),Z3598⟩,⟨Z969,(R u36 Z1770 36),(R u36 Z2650 36),Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3995 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1187,Z2020,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z437 65),Z4087,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1444 u76 76) u91 91),Z2329,Z3445⟩,⟨(R u79 Z813 79),(R Z1577 u15 15),Z2468,Z3651⟩,⟨Z1017,(R u36 Z1822 36),(R Z2776 u56 56),Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4014,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1222,(R u57 Z2070 57),Z3204⟩,⟨⟨(R u27 Z528 27),(R Z4117 u106 106),(R u27 Z528 27),(R u27 Z528 27)⟩,Z1496,Z2353,Z3509⟩,⟨Z896,Z1637,Z2551,Z3696⟩,⟨(R u85 Z1062 85),(R u101 Z1889 101),Z2826,Z3877⟩⟩,⟨⟨⟨Z258,Z4033,Z258,Z258⟩,(R u121 Z1280 121),Z2188,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u79 Z648 79),Z4135,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1519,Z2390,Z3551⟩,⟨Z927,(R u101 (R u65 Z1698 65) 101),Z2604,Z3752⟩,⟨(R u85 Z1103 85),(R u37 Z1913 37),(R u120 Z2895 120),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3958 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1156 85),(R u101 Z1986 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z381,Z4072,Z381,Z381⟩,(R u27 Z1355 27),(R u37 Z2278 37),Z3372⟩,⟨⟨(R u79 Z767 79),Z4160,(R u79 Z767 79),(R u79 Z767 79)⟩,Z1546,(R u79 Z2427 79),Z3610⟩,⟨Z989,(R u36 Z1775 36),Z2700,Z3786⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3999,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1196,(R u36 Z2029 36),(R u121 Z3144 121)⟩,⟨⟨Z455,Z4091,Z455,Z455⟩,(R u21 Z1452 21),Z2335,Z3451⟩,⟨Z823,Z1588,(R Z2482 u128 128),Z3656⟩,⟨Z1036,(R u36 Z1831 36),(R u120 Z2792 120),Z3835⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4019,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u120 Z1226 120),(R u57 Z2083 57),(R Z3209 u122 122)⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R Z4122 u106 106),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,Z1504,Z2365,Z3515⟩,⟨Z901,Z1653,(R Z2563 u58 58),Z3712⟩,⟨(R u85 Z1069 85),(R u101 Z1895 101),(R u120 Z2838 120),Z3881⟩⟩,⟨⟨⟨Z284,(R Z4039 u106 106),Z284,Z284⟩,(R (R Z1309 u10 10) u28 28),(R (R Z2195 u44 44) u59 59),Z3318⟩,⟨⟨(R Z669 u69 69),Z4140,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1525,(R Z2406 u15 15),Z3568⟩,⟨Z932,(R u36 Z1723 36),(R Z2616 u59 59),Z3758⟩,⟨(R u85 Z1108 85),(R u101 Z1933 101),(R (R u120 Z2909 120) u128 128),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3943,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨⟨Z290,Z4044,Z290,Z290⟩,Z1315,Z2211,Z3325⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4146,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,Z1533,Z2413,Z3575⟩,⟨(R u27 Z944 27),Z1729,Z2636,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3983,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1167 85),(R u101 Z1997 101),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z401,Z4078,Z401,Z401⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u37 Z2296 37),Z3432⟩,⟨(R u79 Z775 79),(R u27 Z1554 27),(R (R Z2457 u16 16) u44 44),Z3617⟩,⟨Z996,Z1810,(R u101 (R u85 Z2736 85) 101),Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4004,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1215 120),(R u120 Z2051 120),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4099,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,(R u85 Z1475 85),Z2342,Z3488⟩,⟨(R u21 (R u1 Z849 1) 21),Z1606,(R Z2487 u128 128),Z3665⟩,⟨(R u21 Z1046 21),(R (R u36 Z1842 36) u44 44),Z2797,Z3861⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4025,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2138 u44 44) u58 58),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),Z4127,(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1512,(R Z2376 u106 106),Z3524⟩,⟨Z908,(R Z1658 u128 128),(R (R Z2591 u116 116) u122 122),Z3719⟩,⟨(R u21 Z1078 21),(R u37 Z1906 37),Z2849,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),(R u37 Z1959 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z335 79),Z4049,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1336 u122 122),(R Z2221 u123 123),Z3333⟩,⟨⟨Z718,(R Z4151 u60 60),Z718,Z718⟩,Z1539,(R u79 Z2417 79),Z3589⟩,⟨(R u27 Z956 27),(R (R Z1760 u100 100) u106 106),(R (R Z2644 u116 116) u123 123),Z3775⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3989,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1171 85),Z2009,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z417 1),Z4084,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1435,(R u101 Z2320 101),Z3437⟩,⟨(R u79 Z807 79),Z1562,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3644⟩,⟨(R Z1013 u28 28),(R Z1815 u100 100),Z2753,Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4011 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1219,(R Z2059 u100 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u27 (R u12 Z520 12) 27),(R Z4114 u106 106),(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,(R u85 Z1488 85),Z2346,Z3501⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u121 Z2516 121),Z3672⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1879 37),Z2806,Z3874⟩⟩,⟨⟨⟨Z179,Z4029,Z179,Z179⟩,(R u57 (R u27 Z1251 27) 57),(R (R (R Z2143 u10 10) u44 44) u58 58),(R Z3237 u59 59)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4132,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1516,Z2385,Z3546⟩,⟨Z924,(R u37 (R u1 Z1677 1) 37),Z2598,Z3742⟩,⟨(R u21 Z1083 21),(R u37 Z1910 37),Z2858,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1143 21),(R u37 Z1970 37),(R u121 Z2942 121)⟩,⟨⟨Z353,Z4069,Z353,Z353⟩,(R Z1340 u122 122),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3337⟩,⟨⟨(R u79 Z756 79),(R Z4157 u60 60),(R u79 Z756 79),(R u79 Z756 79)⟩,Z1543,(R u79 Z2424 79),Z3601⟩,⟨Z972,(R u36 Z1771 36),Z2651,Z3782⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3996 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1190,(R u36 Z2022 36),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z443 65),Z4088,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1445 u76 76) u91 91),Z2330,Z3446⟩,⟨Z817,(R u79 Z1582 79),Z2472,Z3652⟩,⟨Z1020,(R u36 Z1825 36),(R Z2777 u56 56),Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4015,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1223 120),(R u57 Z2074 57),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u27 Z532 27),(R Z4118 u106 106),(R u27 Z532 27),(R u27 Z532 27)⟩,Z1500,Z2354,Z3510⟩,⟨Z897,Z1638,Z2554,Z3707⟩,⟨(R u85 Z1064 85),(R u101 Z1890 101),(R Z2829 u56 56),Z3878⟩⟩,⟨⟨⟨Z262,Z4035,Z262,Z262⟩,(R Z1282 u91 91),(R (R Z2191 u44 44) u59 59),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z651,Z4136,Z651,Z651⟩,Z1520,Z2394,Z3563⟩,⟨Z929,(R u101 (R u65 Z1703 65) 101),Z2607,Z3754⟩,⟨(R u85 Z1104 85),(R u37 Z1915 37),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3959,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z383,Z4073,Z383,Z383⟩,(R u27 Z1358 27),(R u37 Z2285 37),Z3375⟩,⟨⟨(R u79 Z771 79),Z4161,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1547,(R u79 Z2428 79),Z3613⟩,⟨Z990,Z1785,(R u37 (R u21 Z2710 21) 37),Z3787⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4000,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1199,(R Z2035 u56 56),(R u121 Z3150 121)⟩,⟨⟨Z491,Z4092,Z491,Z491⟩,(R u21 Z1456 21),Z2336,Z3452⟩,⟨Z830,(R u79 Z1589 79),Z2483,Z3658⟩,⟨(R Z1037 u116 116),(R u36 Z1834 36),(R u120 Z2793 120),Z3839⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4020,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u120 Z1227 120),(R u121 Z2102 121),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R Z4123 u106 106),(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44)⟩,Z1506,Z2369,Z3517⟩,⟨Z903,(R Z1654 u128 128),(R Z2565 u58 58),Z3713⟩,⟨(R u85 Z1073 85),(R u101 Z1896 101),(R u120 Z2839 120),Z3882⟩⟩,⟨⟨⟨Z285,Z4040,Z285,Z285⟩,(R (R Z1310 u28 28) u58 58),Z2197,Z3319⟩,⟨⟨Z671,Z4141,Z671,Z671⟩,Z1527,(R Z2408 u15 15),Z3569⟩,⟨Z934,(R u36 Z1724 36),Z2617,Z3759⟩,⟨(R u85 Z1109 85),(R u101 Z1934 101),(R (R u120 (R Z2910 u116 116) 120) u128 128),(R Z3915 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3944,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,(R u101 Z1940 101),(R u57 Z2926 57)⟩,⟨⟨(R Z298 u69 69),Z4045,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1316,(R Z2217 u123 123),Z3327⟩,⟨⟨Z706,Z4147,Z706,Z706⟩,Z1536,Z2414,Z3577⟩,⟨(R u27 Z945 27),Z1732,Z2639,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3984,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1168 85),(R u101 Z1998 101),Z3105⟩,⟨⟨Z403,(R Z4081 u106 106),Z403,Z403⟩,(R (R u27 Z1367 27) u59 59),(R u101 Z2304 101),Z3433⟩,⟨(R u79 Z776 79),Z1557,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3618⟩,⟨Z1001,Z1811,(R u101 (R u85 Z2742 85) 101),Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4006,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1216,Z2052,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z512,Z4100,Z512,Z512⟩,(R u85 Z1482 85),Z2343,Z3491⟩,⟨(R u85 (R u65 Z862 65) 85),Z1608,Z2488,Z3666⟩,⟨(R u21 Z1048 21),(R (R u36 Z1843 36) u44 44),Z2798,Z3866⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4026,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u57 Z1242 57),(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,Z1513,(R Z2377 u106 106),Z3525⟩,⟨Z920,Z1659,(R Z2592 u122 122),Z3721⟩,⟨(R u21 Z1079 21),(R u37 Z1907 37),Z2850,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3950 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1140 21),(R u37 Z1960 37),(R u121 Z2939 121)⟩,⟨⟨(R u79 Z343 79),Z4065,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1337 u122 122),(R Z2222 u123 123),Z3334⟩,⟨⟨Z720,Z4152,Z720,Z720⟩,Z1540,(R u79 Z2418 79),Z3591⟩,⟨Z959,(R (R Z1762 u100 100) u106 106),(R (R Z2645 u116 116) u123 123),Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3991,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1180,Z2011,(R u57 Z3117 57)⟩,⟨⟨(R Z429 u10 10),Z4085,(R Z429 u10 10),(R Z429 u10 10)⟩,Z1438,(R u101 Z2322 101),Z3439⟩,⟨(R u79 Z811 79),(R u27 Z1566 27),Z2462,Z3645⟩,⟨(R Z1014 u28 28),(R u36 Z1819 36),Z2770,Z3821⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4012 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1220,Z2064,Z3192⟩,⟨⟨(R u12 Z521 12),(R Z4115 u106 106),(R u12 Z521 12),(R u12 Z521 12)⟩,(R u85 Z1490 85),Z2347,Z3505⟩,⟨Z883,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2537,Z3689⟩,⟨(R u85 Z1060 85),(R u37 Z1880 37),Z2823,Z3875⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4031 u60 60),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u121 Z1268 121),Z2170,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u79 Z645 79),Z4133,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1517,Z2387,Z3547⟩,⟨Z925,(R u37 (R u1 Z1678 1) 37),Z2600,Z3746⟩,⟨(R u21 Z1085 21),(R u37 Z1911 37),(R u120 Z2888 120),Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3954,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1144 21),(R u37 Z1972 37),(R u121 Z2943 121)⟩,⟨⟨Z366,Z4070,Z366,Z366⟩,(R u27 Z1352 27),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3339⟩,⟨⟨(R u79 Z762 79),Z4158,(R u79 Z762 79),(R u79 Z762 79)⟩,Z1544,Z2425,Z3602⟩,⟨(R Z983 u91 91),(R u36 Z1773 36),(R u36 Z2657 36),Z3783⟩⟩,⟨⟨⟨Z87,Z3997,Z87,Z87⟩,Z1193,(R u36 Z2024 36),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z449 65),Z4089,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1447,Z2332,Z3447⟩,⟨Z818,Z1583,Z2474,Z3653⟩,⟨Z1023,(R u36 Z1828 36),(R u120 Z2790 120),Z3830⟩⟩,⟨⟨⟨Z139,Z4016,Z139,Z139⟩,(R u120 Z1224 120),(R u57 Z2076 57),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u79 Z551 79),(R Z4119 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1501,Z2358,Z3512⟩,⟨Z898,Z1643,Z2560,Z3708⟩,⟨(R u85 Z1066 85),(R u101 Z1892 101),(R Z2830 u56 56),Z3879⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4036,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1288,(R (R Z2193 u44 44) u59 59),(R Z3263 u123 123)⟩,⟨⟨(R u79 Z657 79),(R Z4138 u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1521,Z2399,Z3564⟩,⟨Z930,(R u101 (R u65 Z1704 65) 101),Z2613,Z3755⟩,⟨(R u85 Z1106 85),Z1931,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3960,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1158 85),(R u101 Z1988 101),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z392,Z4074,Z392,Z392⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u37 Z2287 37),Z3378⟩,⟨⟨(R u79 Z772 79),(R Z4165 u60 60),(R u79 Z772 79),(R u79 Z772 79)⟩,Z1549,Z2435,Z3614⟩,⟨Z992,Z1791,(R u37 (R u21 Z2716 21) 37),Z3789⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4001,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1205 u56 56),(R u120 Z2045 120),Z3155⟩,⟨⟨Z502,Z4093,Z502,Z502⟩,(R u21 Z1461 21),Z2339,Z3454⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1595 79),(R Z2484 u128 128),Z3660⟩,⟨(R Z1038 u116 116),(R u36 Z1837 36),(R u120 Z2794 120),Z3840⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4021,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u120 Z1228 120),(R u121 Z2106 121),Z3211⟩,⟨⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),Z4124,(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1507,Z2370,Z3519⟩,⟨Z904,(R Z1655 u128 128),(R Z2567 u58 58),Z3715⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1898 101),(R u120 Z2840 120),Z3883⟩⟩,⟨⟨⟨Z287,Z4041,Z287,Z287⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2198,Z3321⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4142,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,Z1529,Z2409,Z3570⟩,⟨Z936,(R u36 Z1726 36),(R Z2618 u59 59),Z3760⟩,⟨(R u85 Z1110 85),(R u101 Z1936 101),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
