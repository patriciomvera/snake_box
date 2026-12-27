import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2677677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597547) (lf 57349) (lf 57349)) (lf 26940786663461) (lf 15906611405) (lf 1024123)) (node (lf 92918464454791) (lf 4058562945784431820814) (lf 52232641372183) (lf 3326245)) (node (lf 10268876933) (lf 105015642742935) (lf 1013431976714764496) (lf 3342701)) (node (lf 999903581552459926) (lf 581699) (lf 68727060930637) (lf 1597475))) (node (node (node (lf 1089541) (lf 125359358771296) (lf 1089541) (lf 1089541)) (lf 128104984289417) (lf 16040730831) (lf 68726725247036)) (node (lf 13758472325) (lf 62125695639569) (lf 6376087579) (lf 3309873)) (node (lf 47832446984211) (lf 12685107355) (lf 59380406452260) (lf 9664380944)) (node (lf 29140078370853) (lf 1630279) (lf 62129856897071) (lf 16644333688))) (node (node (node (lf 13221798021) (lf 136354877866086) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 62127843418129) (lf 17249018081)) (node (lf 97316511015053) (lf 3691405331) (lf 15101305037) (lf 3227973)) (node (lf 18143619768341) (lf 12685058221) (lf 56631426072614) (lf 13087473688)) (node (lf 99517413499013) (lf 4698177544) (lf 508967238280806448) (lf 100067638165556))) (node (node (lf 13356032135) (lf 15906250925) (lf 1728659) (lf 3211543)) (node (lf 14161191059) (lf 29140413874196) (lf 6376054863) (lf 3277139)) (node (lf 155037179535378) (lf 12819292335) (lf 128108541542568) (lf 1597598)) (node (lf 56628540137479) (lf 1925339) (lf 2056371) (lf 125356540198966)))) (node (node (node (node (lf 286739) (lf 16643981379) (lf 286739) (lf 286739)) (lf 26391030841380) (lf 1695823) (lf 1007675)) (node (lf 92919001325701) (lf 16040468655) (lf 51682885550102) (lf 3260711)) (node (lf 10268876933) (lf 1107989974220161174) (lf 1153045214430691536) (lf 3309935)) (node (lf 158331889188880) (lf 1630403) (lf 68726792429613) (lf 1335382))) (node (node (node (lf 2483200005) (lf 15033303136) (lf 2483200005) (lf 2483200005)) (lf 1044928033423917192) (lf 13893165199) (lf 1139548160517701820)) (node (lf 87420906365063) (lf 97318524493969) (lf 9224371956933029675162) (lf 3178813)) (node (lf 10256777044238822162438) (lf 12550824091) (lf 130307497435301) (lf 9664552976)) (node (lf 55528894308389) (lf 5839052807) (lf 7449927727) (lf 100066832859176))) (node (node (node (lf 2617319431) (lf 16643981419) (lf 2617319431) (lf 2617319431)) (lf 1925295) (lf 62128917192721) (lf 3195139)) (node (lf 936845489248256140) (lf 12148170899) (lf 15101305037) (lf 3211591)) (node (lf 17593863946260) (lf 16980091053) (lf 127008828350631) (lf 126454038577176)) (node (lf 6641602578041397330052) (lf 876621) (lf 1007699) (lf 123157382692916))) (node (node (lf 22541666164743) (lf 12684992653) (lf 14161584277) (lf 3244315)) (node (lf 7748434236364146507923) (lf 103366241173652) (lf 123160269373646) (lf 3277149)) (node (lf 14698143899) (lf 105015642808479) (lf 893035) (lf 15436333158)) (node (lf 100617059377319) (lf 6241787981) (lf 1126035161941164210) (lf 12214730806)))) (node (node (node (node (lf 1335429) (lf 15033172054) (lf 1335429) (lf 1335429)) (lf 26391030824968) (lf 6375989319) (lf 1135045110511911098)) (node (lf 756688309476966532) (lf 16040583343) (lf 136904298930329) (lf 3195179)) (node (lf 1482901) (lf 1531963) (lf 15504023779) (lf 3219847)) (node (lf 319523) (lf 6778626117) (lf 139104127590605) (lf 15302156388))) (node (node (node (lf 10000343173) (lf 15301697636) (lf 10000343173) (lf 10000343173)) (lf 483373) (lf 1712209) (lf 7449862207)) (node (lf 96217938911367) (lf 11879686289) (lf 1567305453124927564) (lf 3162431)) (node (lf 100615985504407) (lf 68723570860085) (lf 1062975421309026468) (lf 138548129792016)) (node (lf 55528894275589) (lf 98531217821735768159698950) (lf 131407344877774) (lf 123156577386536))) (node (node (node (lf 4765048839) (lf 16643981424) (lf 4765048839) (lf 4765048839)) (lf 3288703013) (lf 123159329751244) (lf 3293443)) (node (lf 1543675923) (lf 6863008549520194945170) (lf 16980353229) (lf 3162443)) (node (lf 119307280507017) (lf 16980091061) (lf 9076843046387410583718) (lf 136349643374616)) (node (lf 30239724216359) (lf 1695949) (lf 679987) (lf 15772057652))) (node (node (lf 22541666164741) (lf 3288719399) (lf 120960776290500) (lf 3244321)) (node (lf 1243006692703223812) (lf 1499191) (lf 53332555735073) (lf 3318163)) (node (lf 103364428988556) (lf 12752224432) (lf 1941739) (lf 16644292728)) (node (lf 127005875314855) (lf 7315628109) (lf 2039929) (lf 1597526)))) (node (node (node (node (lf 1597575) (lf 1925206) (lf 1597575) (lf 1597575)) (lf 128104984289447) (lf 7449731087) (lf 68727664902236)) (node (lf 9731940485) (lf 62125695688745) (lf 6241869907) (lf 3326251)) (node (lf 47830433718291) (lf 8254890043) (lf 59930162274341) (lf 92368640737296)) (node (lf 1368227) (lf 15369609413) (lf 1135037413930401964) (lf 1335403))) (node (node (node (lf 11074117765) (lf 138553766936676) (lf 11074117765) (lf 11074117765)) (lf 483363) (lf 6510223437) (lf 7382745150)) (node (lf 927837191354310790) (lf 3691421747) (lf 15101305051) (lf 3326271)) (node (lf 711652314142883974) (lf 12685107381) (lf 56631493189671) (lf 92369177608216)) (node (lf 125905692598437) (lf 5436399625) (lf 62129856716849) (lf 15771959336))) (node (node (lf 13355786375) (lf 7315234853) (lf 5839151123) (lf 3178773)) (node (lf 5570224147) (lf 29140480991253) (lf 53332690001999) (lf 3293515)) (node (lf 118757524684936) (lf 4228309039) (lf 128108608659625) (lf 11275583528)) (node (lf 56628540153895) (lf 1695939) (lf 2023635) (lf 12214362166))) (node (node (lf 1677860873) (lf 3154436111) (lf 120960776175764) (lf 3178789)) (node (lf 10268876947) (lf 34088551858198) (lf 53332488618016) (lf 3309923)) (node (lf 120958896734348) (lf 17181425840) (lf 1941613) (lf 12080021539)) (node (lf 127005875298439) (lf 14027432077) (lf 140754200477912) (lf 15302418532))))) (node (node (node (node (node (lf 155653) (lf 1925315) (lf 155653) (lf 155653)) (lf 22542605918217) (lf 14832738445) (lf 8389615707)) (node (lf 92919001325703) (lf 11879702695) (lf 51682885648454) (lf 3162407)) (node (lf 12147957909) (lf 135801968320663) (lf 1153045214564942040) (lf 3211631)) (node (lf 999903581552459918) (lf 680003) (lf 68727060930605) (lf 1335363))) (node (node (node (lf 1409359877) (lf 126458870415456) (lf 1409359877) (lf 1409359877)) (lf 792726454291169416) (lf 14027448463) (lf 1153060609606910172)) (node (lf 13758734477) (lf 11215841098488869093392) (lf 4501428942933745877018) (lf 3326257)) (node (lf 47832446984199) (lf 16845873339) (lf 130307766132933) (lf 123154966773776)) (node (lf 24741763391493) (lf 5839118407) (lf 7584211023) (lf 16912449571))) (node (node (node (lf 7231862348606289805445) (lf 138553901154406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925293) (lf 7584096337) (lf 141304157634784)) (node (lf 97316510998665) (lf 92484965266054652776169490) (lf 16980386013) (lf 3293509)) (node (lf 13745439023113) (lf 1548469) (lf 60480052314150) (lf 10201251864)) (node (lf 125906229502117) (lf 5369282568) (lf 62129789599792) (lf 12080144436))) (node (node (lf 7305658333200028598407) (lf 12684992677) (lf 14832836819) (lf 3227927)) (node (lf 10403111059) (lf 32988905898004) (lf 12913153249393756520526) (lf 3178845)) (node (lf 155037179789339) (lf 12819292319) (lf 136355080093864) (lf 1294422)) (node (lf 88858040197222780681601030) (lf 1053962173398220994) (lf 1859795) (lf 126456051843126)))) (node (node (node (node (lf 9518817198302440767492) (lf 16644595832) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 216195324652584968) (lf 5436465223) (lf 16980599003)) (node (lf 92919001391241) (lf 12819226791) (lf 16711950553) (lf 3309863)) (node (lf 12147957909) (lf 1107986125593821334) (lf 1859683) (lf 3342703)) (node (lf 158336117121040) (lf 1728707) (lf 110016382146554406048989228) (lf 15033172003))) (node (node (node (lf 4630683653) (lf 136354475212896) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957384) (lf 16040845519) (lf 1153060608667254972)) (node (lf 113809185431687) (lf 11879702673) (lf 1810525) (lf 3244349)) (node (lf 87421443301523) (lf 16845856923) (lf 1062977070778040516) (lf 15771762704)) (node (lf 55528088969221) (lf 6912794631) (lf 7449731119) (lf 11274838056))) (node (node (node (lf 4764803079) (lf 16644923512) (lf 4764803079) (lf 4764803079)) (lf 1532067) (lf 101553901350691461298487312) (lf 3227907)) (node (lf 936845489248256136) (lf 12550856883) (lf 16980386013) (lf 3227975)) (node (lf 13745371906056) (lf 2072765) (lf 9076870068535266394310) (lf 10201423896)) (node (lf 8412490009117514285188) (lf 745551) (lf 1007667) (lf 125356405981236))) (node (node (lf 1677795335) (lf 15906349229) (lf 14832836805) (lf 3293467)) (node (lf 1220629) (lf 99517749035156) (lf 122610177917086) (lf 3293533)) (node (lf 12550627475) (lf 12819341489) (lf 909419) (lf 1294443)) (node (lf 96218610196615) (lf 7315529805) (lf 16712130791) (lf 136351656640566)))) (node (node (node (node (lf 1597573) (lf 15301640278) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 7449731143) (lf 2072701)) (node (lf 756688309946753158) (lf 16040452239) (lf 136354476007576) (lf 3244331)) (node (lf 12147925125) (lf 4228358203) (lf 1876069) (lf 83572547584016)) (node (lf 417827) (lf 5167947781) (lf 139104127590573) (lf 15435874339))) (node (node (node (lf 11074084997) (lf 15772450916) (lf 11074084997) (lf 11074084997)) (lf 385059) (lf 6510223439) (lf 8188182622)) (node (lf 113810124955783) (lf 11879653521) (lf 1567320846489067610) (lf 3211583)) (node (lf 100615582834823) (lf 68723570810925) (lf 1062977070777794724) (lf 10604445720)) (node (lf 88255274378863047984037892) (lf 127007486173319) (lf 131407344681134) (lf 125355600674856))) (node (node (node (lf 9597689991) (lf 16912449648) (lf 9597689991) (lf 9597689991)) (lf 4094042157) (lf 114912791199888) (lf 3326211)) (node (lf 3422724115) (lf 1482805) (lf 1826911) (lf 3195211)) (node (lf 84122707067016) (lf 16980091053) (lf 9076870068535266164902) (lf 138548666662936)) (node (lf 25841275035655) (lf 1679555) (lf 67076786634802) (lf 12080513076))) (node (node (lf 1677795333) (lf 4228259887) (lf 120960776290452) (lf 3277089)) (node (lf 1243022085866012676) (lf 34638307680279) (lf 53332622934096) (lf 3162467)) (node (lf 120956615032972) (lf 140750240579760) (lf 1958123) (lf 16912728188)) (node (lf 127004935774343) (lf 14027432133) (lf 141303956185305) (lf 15033172035)))) (node (node (node (node (lf 1335443) (lf 917590) (lf 1335443) (lf 1335443)) (lf 128104447402121) (lf 4058707078566841466894) (lf 68727664902204)) (node (lf 11611021453) (lf 26941055115281) (lf 8255152219) (lf 3178801)) (node (lf 30238247673863) (lf 4228341811) (lf 59380406698052) (lf 98965710602256)) (node (lf 1466531) (lf 13758931077) (lf 1957999) (lf 1925283))) (node (node (node (lf 13221601413) (lf 15435915366) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 7583965261) (lf 141304224751841)) (node (lf 1187857) (lf 3959857203) (lf 139103322218715) (lf 3350935)) (node (lf 819738705199775878) (lf 1548475) (lf 61029808136231) (lf 98966247473176)) (node (lf 99517145063557) (lf 5436383241) (lf 62129722499121) (lf 11275206696))) (node (node (lf 11208351879) (lf 7315365933) (lf 6107586579) (lf 3227925)) (node (lf 3025491222364862709779) (lf 33538661720085) (lf 6510338135) (lf 3342667)) (node (lf 118757524668552) (lf 1432179320012849198) (lf 136904835915945) (lf 12080889908)) (node (lf 56627600613383) (lf 1794255) (lf 2023603) (lf 13087719478))) (node (node (lf 2751602697) (lf 7449468967) (lf 52232641470535) (lf 3195173)) (node (lf 12147925139) (lf 30239925518358) (lf 123710025179345) (lf 3342691)) (node (lf 105014032031895) (lf 17181409456) (lf 68727060930661) (lf 12080930868)) (node (lf 6715398561535624495238) (lf 14832738501) (lf 136905708339416) (lf 15435874371))))) (node (node (node (node (node (lf 286725) (lf 917571) (lf 286725) (lf 286725)) (lf 26940786663433) (lf 15906480269) (lf 8389615675)) (node (lf 84122371432581) (lf 12819243183) (lf 51682885648406) (lf 3211559)) (node (lf 1253525) (lf 855784546461073558) (lf 1153045214564942032) (lf 3244399)) (node (lf 999903581552427150) (lf 811075) (lf 62129722466349) (lf 1597603))) (node (node (node (lf 2483101701) (lf 15033262176) (lf 2483101701) (lf 2483101701)) (lf 1044931881915957412) (lf 14966972615) (lf 1153060609606910140)) (node (lf 918828891648401540) (lf 11216124826914795126800) (lf 14832853147) (lf 3227955)) (node (lf 10256632912558071889926) (lf 12819325083) (lf 130307766132901) (lf 125353990062096)) (node (lf 55528357437477) (lf 6912860231) (lf 7584210991) (lf 16912769148))) (node (node (node (lf 1105927) (lf 917611) (lf 1105927) (lf 1105927)) (lf 1433763) (lf 6510223377) (lf 3162371)) (node (lf 792713258540826760) (lf 12282405043) (lf 1843421) (lf 3342661)) (node (lf 18143619768329) (lf 16980091061) (lf 135805324288167) (lf 123155503644696)) (node (lf 125905692565637) (lf 5369266184) (lf 62129655382064) (lf 13087703092))) (node (node (lf 1122313) (lf 11611185293) (lf 14564352197) (lf 3277079)) (node (lf 14161207443) (lf 103915996881045) (lf 123710025195679) (lf 3195229)) (node (lf 10671579283) (lf 12819226783) (lf 136355080077480) (lf 15033679968)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 1859763) (lf 12214689846)))) (node (node (node (node (lf 1106053) (lf 16912449603) (lf 1106053) (lf 1106053)) (lf 22542538801160) (lf 6376005711) (lf 16980598971)) (node (lf 684626317392527492) (lf 11745419407) (lf 15101272217) (lf 3326247)) (node (lf 12147925125) (lf 1107989974220062870) (lf 6913040483) (lf 3252619)) (node (lf 1335331) (lf 1859779) (lf 110016824881924623630434348) (lf 15033720928))) (node (node (node (lf 4630814725) (lf 138553498501216) (lf 4630814725) (lf 4630814725)) (lf 1044931881915941000) (lf 16040714383) (lf 8255299679)) (node (lf 96217938927759) (lf 11879686313) (lf 68725987057755) (lf 3277117)) (node (lf 100615582834835) (lf 9224227824150620029082) (lf 1062977070778040484) (lf 9664593936)) (node (lf 55528894341157) (lf 56630687948871) (lf 110620845065368920025317422) (lf 13087604776))) (node (node (node (lf 2617434119) (lf 16912449643) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 123709085573265) (lf 3252619)) (node (lf 936845489248239752) (lf 12282388627) (lf 1810637) (lf 3293511)) (node (lf 17593863946248) (lf 12685058221) (lf 9076870068535266394278) (lf 15771828248)) (node (lf 8412526040113556504708) (lf 876635) (lf 811091) (lf 126455917625396))) (node (node (lf 2751537159) (lf 15906218125) (lf 14832836757) (lf 3178785)) (node (lf 29138736029715) (lf 846776247694688404) (lf 1843297) (lf 3342685)) (node (lf 981886983952621714) (lf 17248542897) (lf 876643) (lf 1925278)) (node (lf 127005338443943) (lf 6241755205) (lf 16712130743) (lf 138550679928886)))) (node (node (node (node (lf 1204359) (lf 15435874390) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 5302181903) (lf 68727731888189)) (node (lf 756688309946753156) (lf 8781505959783715618958) (lf 1794139) (lf 3260715)) (node (lf 1237015) (lf 4094124083) (lf 59930162520133) (lf 10604380176)) (node (lf 811043) (lf 6778560517) (lf 130307497500845) (lf 15436374118))) (node (node (node (lf 13221568645) (lf 15301738596) (lf 13221568645) (lf 13221568645)) (lf 483375) (lf 7583965263) (lf 8188182590)) (node (lf 113811198828687) (lf 797232803100295312) (lf 1567320846287716428) (lf 3277119)) (node (lf 100615985488019) (lf 1423171021246464044) (lf 1892455) (lf 10200834072)) (node (lf 88255274414894044026257412) (lf 113263053914246) (lf 62129856946257) (lf 126455112319016))) (node (node (node (lf 10134560903) (lf 138555109113976) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 1728595) (lf 3350935)) (node (lf 5570207763) (lf 33538661834789) (lf 53332690034775) (lf 3244363)) (node (lf 972861642219094152) (lf 1564735) (lf 9076870067985174806694) (lf 1294371)) (node (lf 56628003282983) (lf 1794253) (lf 2056439) (lf 136351522422836))) (node (node (lf 2751537157) (lf 7449485359) (lf 118761350267028) (lf 3293473)) (node (lf 10268876947) (lf 34638307581975) (lf 53332622934048) (lf 3195235)) (node (lf 120958896783508) (lf 17181425852) (lf 1925347) (lf 11274616867)) (node (lf 127005875364007) (lf 14832771277) (lf 1153058410315186392) (lf 15033983072)))) (node (node (node (node (lf 1597587) (lf 16643981398) (lf 1597587) (lf 1597587)) (lf 128104984289445) (lf 14027448519) (lf 68727664771132)) (node (lf 13758505101) (lf 62125695672361) (lf 6241869851) (lf 3211569)) (node (lf 47830433718279) (lf 4501284810151336230938) (lf 59380406698020) (lf 100065222246416)) (node (lf 1859747) (lf 15369543813) (lf 7584211047) (lf 917539))) (node (node (node (lf 11074183301) (lf 15772467302) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 5436448785) (lf 17249050873)) (node (lf 26940249612297) (lf 3557187603) (lf 15101305051) (lf 3178821)) (node (lf 819742003734659206) (lf 16980091067) (lf 60480052543558) (lf 100065759117336)) (node (lf 125906229469349) (lf 5369282628) (lf 62129789829200) (lf 136350717116456))) (node (node (lf 11208417415) (lf 11879686309) (lf 12470404365078690807826) (lf 3277077)) (node (lf 10134659219) (lf 32988906012708) (lf 6510338127) (lf 3178833)) (node (lf 1269787) (lf 12819325111) (lf 136904835899561) (lf 12215107638)) (node (lf 30239724199943) (lf 1925327) (lf 2056419) (lf 12214517814))) (node (node (lf 2751668233) (lf 4228243471) (lf 52232641470487) (lf 3227941)) (node (lf 1220755) (lf 34088551759894) (lf 141302345490649) (lf 3178861)) (node (lf 105014032031887) (lf 1597507) (lf 62129722662989) (lf 12214255651)) (node (lf 8486285992611741450374) (lf 15906480325) (lf 140754200363224) (lf 15436636262))))) (node (node (node (node (node (lf 155655) (lf 1597552) (lf 155655) (lf 155655)) (lf 26940786647049) (lf 8707854109071898083468) (lf 1007707)) (node (lf 92918464454789) (lf 11879702671) (lf 47834259308566) (lf 3227943)) (node (lf 99516071190661) (lf 1107989974220161190) (lf 1153045214564909264) (lf 3285391)) (node (lf 53328528744465) (lf 1614019) (lf 68726792429645) (lf 704547))) (node (node (node (lf 4630585349) (lf 15772418144) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 16040714439) (lf 1153060609606779068)) (node (lf 1216014783430647814) (lf 11879702697) (lf 14967070875) (lf 3309875)) (node (lf 10256777027746147745798) (lf 16845889723) (lf 128108474179749) (lf 126453501706256)) (node (lf 29139809902597) (lf 6912925767) (lf 7449927759) (lf 98967321215016))) (node (node (node (lf 1543577607) (lf 1925232) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 7583965201) (lf 3187075)) (node (lf 936828446616682632) (lf 12550840499) (lf 139103322218701) (lf 3162439)) (node (lf 18143619751945) (lf 1548461) (lf 128108608413863) (lf 125354526933016)) (node (lf 125906229436549) (lf 745549) (lf 1007715) (lf 12080300084))) (node (node (lf 1140924423) (lf 15906218149) (lf 14564352149) (lf 3195163)) (node (lf 12013756563) (lf 103366241173668) (lf 123710025097375) (lf 3244381)) (node (lf 12550660251) (lf 105015911309471) (lf 1925227) (lf 15302115428)) (node (lf 88859811120685952352403462) (lf 5436448837) (lf 1728691) (lf 15772074038)))) (node (node (node (node (lf 1204357) (lf 16913031292) (lf 1204357) (lf 1204357)) (lf 26391030841352) (lf 7449747535) (lf 16846119099)) (node (lf 756683911430455428) (lf 16040452263) (lf 16711884953) (lf 3162411)) (node (lf 1220741) (lf 9076653868811560468630) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 303139) (lf 1613893) (lf 110016824868412175078228012) (lf 15301640227))) (node (node (node (lf 9463472261) (lf 126459138850916) (lf 9463472261) (lf 9463472261)) (lf 368675) (lf 8781650092566125265038) (lf 8255168575)) (node (lf 113810124972175) (lf 97318390276241) (lf 68725987057741) (lf 3309885)) (node (lf 87421443301511) (lf 1548349) (lf 1044961022799544484) (lf 136349106503696)) (node (lf 55528357404677) (lf 56630687883271) (lf 131407143362735) (lf 11274993704))) (node (node (node (lf 4764917767) (lf 16913358972) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 123709085556881) (lf 3260675)) (node (lf 1204243) (lf 12550824083) (lf 2072797) (lf 3342663)) (node (lf 17593863929864) (lf 139100905971885) (lf 8781695141208057757862) (lf 10201464856)) (node (lf 1368103) (lf 12175328519692063703106) (lf 811059) (lf 12080472116))) (node (node (lf 1140924421) (lf 1433647) (lf 14564237461) (lf 3211553)) (node (lf 29138736029701) (lf 103366241058964) (lf 53332690051105) (lf 3211615)) (node (lf 12684845197) (lf 17248526513) (lf 1007723) (lf 1294448)) (node (lf 100616656707719) (lf 7315497029) (lf 16577781943) (lf 704579)))) (node (node (node (node (lf 1335431) (lf 876630) (lf 1335431) (lf 1335431)) (lf 97318121824393) (lf 7449862223) (lf 68726792364093)) (node (lf 1155085) (lf 1450033) (lf 6376104027) (lf 3309867)) (node (lf 30238247673875) (lf 4094124059) (lf 55531981545509) (lf 10939924496)) (node (lf 1351843) (lf 11953940561512599404548) (lf 1067481769849749676) (lf 1925155))) (node (node (node (lf 10000375941) (lf 136354743648356) (lf 10000375941) (lf 10000375941)) (lf 876591) (lf 62128917192783) (lf 8188051518)) (node (lf 927837190414786694) (lf 1466419) (lf 1567320846489067596) (lf 3309887)) (node (lf 100615985488007) (lf 1423205656064114732) (lf 61029808365607) (lf 10939990040)) (node (lf 99517413531813) (lf 5436399685) (lf 62129856946225) (lf 11275165736))) (node (node (lf 11208302727) (lf 4094009381) (lf 6107619411) (lf 3211535)) (node (lf 3422740499) (lf 33538661834773) (lf 6510338139) (lf 3260747)) (node (lf 118757524684948) (lf 4228341815) (lf 136904835916005) (lf 1335454)) (node (lf 30239321546759) (lf 1925325) (lf 2023651) (lf 138550545711156))) (node (node (lf 22541666230281) (lf 4228243495) (lf 120960373522580) (lf 3326241)) (node (lf 99516071190675) (lf 34088551858214) (lf 53332622835744) (lf 3228003)) (node (lf 120958896783500) (lf 140750240579760) (lf 2056427) (lf 11275624488)) (node (lf 127005338427527) (lf 15906513101) (lf 140754200477928) (lf 15301640259)))) (node (node (node (node (lf 873787397950718084) (lf 16912449622) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104447385737) (lf 14966989007) (lf 563017030879117372)) (node (lf 11610988677) (lf 62125695672337) (lf 6376087635) (lf 3244337)) (node (lf 47832447000599) (lf 12819341499) (lf 55531914428452) (lf 13087408144)) (node (lf 1351717) (lf 1026932878448541828) (lf 62129856897103) (lf 1335408))) (node (node (node (lf 13221666949) (lf 15435956326) (lf 13221666949) (lf 13221666949)) (lf 1417379) (lf 62128917192781) (lf 17249050849)) (node (lf 2951695233922430500872) (lf 3959873587) (lf 1810651) (lf 3195205)) (node (lf 1253401) (lf 16980091067) (lf 60480052543526) (lf 10201096216)) (node (lf 125905424130181) (lf 43985163288584) (lf 62129789829168) (lf 138549740404776))) (node (node (lf 13355901063) (lf 11879686285) (lf 1794259) (lf 3162391)) (node (lf 10403094675) (lf 32988906012692) (lf 6376087639) (lf 3162451)) (node (lf 155035032051730) (lf 12819325087) (lf 136355080093924) (lf 1294403)) (node (lf 56628540203047) (lf 1794243) (lf 2056403) (lf 123157516910646))) (node (node (lf 84122371432583) (lf 7449600047) (lf 47834326425623) (lf 3309861)) (node (lf 12147925139) (lf 100617327796375) (lf 141302345441489) (lf 3309933)) (node (lf 855771350710796430) (lf 565315) (lf 62129722662957) (lf 12215148598)) (node (lf 1384489) (lf 13758931085) (lf 2056315) (lf 1925187))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x120a42bc3a70905 0x133c31444d989b2 0xc142ed830c90b3 0xc361628308860b) (w 0x216e08681bb05dd 0x5c242ec6010c6d 0x18da42fc26304ca 0xffc05248618b92)) (q (w 0x21961a182e890c7 0xbda433c3a70911 0x6cc11d835903a2 0x191c32686790d26) (w 0x21a600586450c96 0x21ae2ed85e50a99 0x5b2436c59d0c69 0xc860b981790642))) (q (q (w 0x1212437c5cb05f1 0x177c23948718ba2 0xbe243ac62310e7 0x4bc00f48778572) (w 0x1c1c34448798256 0x18f4320882c8d13 0xd7c1b2824c90f7 0x21fe286853c90fb)) (q (w 0x1ec2440c7110da5 0x18043194883891a 0x221e01182e0910b 0x120c444c5c90c65) (w 0x223630086349117 0x492333c7110ccd 0x176c17441258cc2 0x22460818152911f)))) (q (q (q (w 0xb82449c2ad0499 0x9401188958572 0x9f413c82f6912f 0x9f62bc862884f3) (w 0x1b6244cc59d0b85 0x8ec1e786970de2 0x22762f685f89137 0x227e07f82c905d1)) (q (w 0x222a450c0ff003d 0xbba20ac4150832 0xd143134419836e 0x8ec32a86989147) (w 0x229608281548d33 0x229e1b181ef0609 0x147a454c2cd0611 0x183412648ab8b9e))) (q (q (w 0x198e3868662915b 0x11ca457c59d0c71 0x97412648b1899e 0x1e84405801e9167) (w 0x7c42f785529017 0x22de1a882e8916b 0x22da45cc1e90609 0x22ee08888b7858a)) (q (w 0x15ec45ec59d0b79 0x65c0cc8228917f 0x230e2bc862a9183 0x18da462c6070c6d) (w 0x1a5c11d48c78b96 0x23260f9822a8d2f 0x232e15681b70459 0x7a466c8610909))))) (q (q (q (q (w 0x1d8a3b0c7570ec2 0x21e63c487f110f2 0x1872467c1131141 0x180430d48d18c02) (w 0xa2c141837091a7 0x235e080815a91ab 0x1094253c4a709d1 0x120a46cc18502fe)) (q (w 0x61439948db89b6 0xf3c440870291bb 0x1c3432548df8b5a 0x2372470c00b0d26) (w 0x122431b811506aa 0x166246ec60109b6 0x238e295852f04ce 0x166413082670459))) (q (q (w 0x18f446e8752845b 0xed421484250bee 0x17ac1d080610712 0x13ca46ec7430a8e) (w 0xe7447148e5895e 0x23a615c82dc91cf 0x186a475c5c70a39 0x5a425448ed865e)) (q (w 0x23c62e782f691df 0x932479c2b905ed 0x147a19fc33f06a6 0x195432943538352) (w 0xd9c131824c8ca7 0xb1418682eb05d2 0x23d616585e88cab 0x4ea47bc3630e65)))) (q (q (q (w 0x6a410440e381c6 0x23e6165824c8277 0x13ca47dc6010c31 0x6a429048fd8886) (w 0x24062f585f691ff 0x1222481c44309f1 0x241e26d8905823e 0xf0a484c5830c35)) (q (w 0xd1c43e490b80fa 0x1712486c37b06f2 0x112427b490f8886 0x244e2bc86189223) (w 0x192e326864b0015 0x1936145828306e5 0x53248ac1670301 0x136c3b1491780ee))) (q (q (w 0x246e03e83c09233 0x228248ec3ef0c31 0x23e418448a1807a 0xb9a47cc19903ea) (w 0xb2400f491f858a 0x932490c2e910b6 0x15ec3e9492383da 0x249e1aa8634924b)) (q (w 0x1f4494c4430785 0x24b60b381769257 0x8ea497c2b306e1 0xd0c46a48e191c2) (w 0x24ce0e1891e9263 0xef249ac38f0a5d 0x1a4c11d49378886 0x24e62e3851a8d27)))))) (q (q (q (q (q (w 0x93236ac6d5079d 0x248449dc34d0672 0x24f62f082ec9243 0xf4174493f9146) (w 0x250e13182e89283 0xb424a2c63d0bed 0x17ac4a240e781ce 0x5e24a3c54705a3)) (q (w 0x1e438c49498132 0x14b24a6c07d1297 0x1914005494f8b26 0x1f410646458c8e) (w 0x25461b183708c8f 0x24ec48f88a105d1 0x53a450c1f5058a 0x241c3f6495380fa))) (q (q (w 0x255e197837092ab 0x47c2434959852e 0x257608a848892b7 0x18044afc57b0c31) (w 0x22860cc88a092c3 0x24860cc892103f5 0xd6a4b1c11b0299 0x136c27a49658d66)) (q (w 0x25a608f87e892cf 0xbea4b5c3890769 0x12ac239496d8572 0xe3c1df496f81d6) (w 0x110c27b497188ee 0x4541aa88d892e7 0xed41ee892092eb 0x18446781f103da)))) (q (q (q (w 0xbea467c3890332 0x14ba490c4870ba2 0x17442434977873a 0x25ee1a1837092f3) (w 0x22824bec07d0299 0x24c40fd83b507ba 0x1840cc8389119e 0x233e08f89209143)) (q (w 0x832490c0ef029d 0xd541b849318352 0x25564aa881e92ff 0xbea4c0c06112d5) (w 0x5d24bac2f712ea 0x10a44ba498382ca 0xae448387631302 0xe840e788dd09da))) (q (q (w 0x236421483b492eb 0x21743ae811506aa 0x13b41d083890912 0x255403087dd09b6) (w 0x25d41d088dd128e 0x25d604d80c892ab 0x3224c2c5cb0c39 0x7c126809f0562)) (q (w 0x23640c1813502ce 0x5141e1498786c6 0x136c27949898912 0x1d8c4c387209317) (w 0x261e03081990712 0x9341a3809f02f1 0x60c00f8167021e 0xe844ae498d826a))))) (q (q (q (q (w 0x263e1b188d892bb 0x263c4c8c92b0eb1 0x261c26d83a112ba 0x10a420e8425030e) (w 0x1841c483b507ba 0x118c2f4498789da 0x59c17f898d0c22 0x1dbc1b18183131e)) (q (w 0xf6c0cc84ed130e 0xed4212842907ba 0x1eea17fc0610712 0x12ac27c446392fa) (w 0x6641c48443131a 0x13b44c7836300c2 0x10a421283dd03ea 0x118c0308389076a))) (q (q (w 0x7c4276898f022a 0x1841c483b50852 0x1dbc1d08990876b 0x17ac2fd82ff076a) (w 0x251c46e85490a8e 0xbfe4aa81f503e2 0x24c21dac39d08f1 0x136c3d7446380fa)) (q (w 0x118416685e88a93 0x259e2568966928f 0x3f44c3c16501d1 0x263e23082cd131b) (w 0xbfc3d3892b0fa5 0xbfe45088dd0742 0x38e0c180e30309 0x25543e389070f81)))) (q (q (q (w 0x23741d082ff03e2 0x180430f42ff9142 0x228608a81528c3f 0x5d246ec48f0bf5) (w 0x17ac46e495582d2 0xbea17fc2ff0a8e 0x12ac30c4991822a 0xcac19485e89327)) (q (w 0x160c199861a932b 0x26660328152932f 0x2204377499b822a 0xa3405b4881879e) (w 0x267e49d82e8933b 0x268619d83470499 0x14b24d1c5a50c65 0x11e24d2c52f07fa))) (q (q (w 0x15e429649a7871e 0x26ae09883089353 0xb844d6c5cf0a39 0x26c603e820e935f) (w 0x26ce00d80170271 0x26d624385cd0a79 0xde41ba82ab1275 0x178412e82e6936f)) (q (w 0xf0a4dcc2610c4a 0x167431949bb888e 0x26fe24585f8937b 0x14442a849c18c82) (w 0x247a4e1c5eb0aae 0x18624a0c2c51282 0x271e28d89c58b8e 0x27261a2884f1275))))))) (q (q (q (q (q (q (w 0x150a4e5c38f0a61 0x273e1d389cd8b3a 0x1afa4e8c50d0a7d 0x72c17346bf8e22) (w 0xc2a4e9c241058e 0xbba4eac05f00c2 0x109c2d949d7833e 0x169c2d4889a93b3)) (q (w 0x27762e6854093b7 0x150a4efc5110a99 0x278e2ce89e183b2 0x14fa4f2c05702b1) (w 0xcc17549e78b3a 0x14f24f4c10702b6 0xd844d049eb8b3a 0x16fa4f6c37906f6))) (q (q (w 0x12f428149ef8b3a 0x27ce2bd861a93e3 0x166c4fac3a10aa9 0x27e61aa885c93ef) (w 0xc2a4fdc57b0a41 0xc40ab49fd822a 0x12ac23c49ff82b2 0x17ac2ab85fa9403)) (q (w 0x281602f85549407 0x1ec503c4470789 0x282e14183789413 0x28361a0893b10fa) (w 0xdd41bd82b110f9 0x28460568294941f 0x24ec506887d0556 0x1542506ca0f0682)))) (q (q (q (w 0xc1a509c1cf0742 0x27742434a1583ea 0x28662658626942f 0xcb250dc35d0499) (w 0x59c0ba4a1d82ce 0x28861d3881a943f 0x22ca511c3a7090d 0x1642a848b3850a)) (q (w 0xbbc16388b2944b 0x612513c37b05d2 0x134c0c24a298162 0x28b608584749457) (w 0xb9a517c59d1109 0xe3c1e24a318bca 0x28d61fb85089467 0x14c2329c6530015))) (q (q (w 0x1ec1e24a3784c2 0x28ee43e875c9473 0x282e1b08a0b060d 0xc2a51ec1310ed9) (w 0xe9c2a14a3f83f2 0x290e0e382ea9483 0xc2a522c28f060d 0xa2e162830d0516)) (q (w 0x285244cc4471131 0x17bc1864a478bde 0x250e4a182ea9493 0x292e0e783550609) (w 0x6124ebc32f13ad 0x29361b48305051a 0x1502141c2830609 0x29461d38a4f8a1a))))) (q (q (q (q (w 0x294e2bc85ff0c51 0x295638982a10e9d 0x10ba52bc3a70781 0x190444e4a59815e) (w 0x1cc4150885294b7 0x20fc150872694bb 0x20d4150872494bf 0x298e43e837894c3)) (q (w 0xde2532c4c308e5 0x11d2141c3610506 0x29a60ad8a67806a 0xc12535c5d90212) (w 0x4c40ab4a6d86c6 0x17842b8862494df 0xd141ba82e9144e 0xb14164813c944f))) (q (q (w 0xe413281ca94e3 0x218e01d886294e7 0x29ca4cec05b1339 0x15dc3084a73832e) (w 0x16c62b985b08c23 0x7ea1cfc387073d 0x6640fe41fb8332 0x16ce2b985b283fb)) (q (w 0x16622cbc5710b2d 0x65c0e545998ae2 0x7260cb81c88397 0x39a0e6c1970399) (w 0x65c45940e78652 0x22ce2b989d88653 0x163a4ecc10310c9 0x15a42c6458f8ad2)))) (q (q (q (w 0x162e2b4858a8b1b 0x79a0f1c19103c5 0x6440f241e78322 0xb0e0c982c283cb) (w 0xe5a22ec38308b9 0xe041d8439786fe 0x16b62b585ac8763 0x6ca287c56d0a1d)) (q (w 0x63c0da41b3831e 0x229e09b88a6836b 0x26e24d5c5ed1355 0x17bc47c434f869e) (w 0x8b62b8822c91f3 0x1052125c24b13a5 0x15ac4ed441589c2 0x195614586549373))) (q (q (w 0x21a24e9c7e71475 0x19440054869831e 0x1926324800a8ca3 0x8ea005c64f0015) (w 0x1a4411d464f8d1e 0x8ee34a823a8d1f 0xb0a348c6a50585 0x1b441e742c38d4e)) (q (w 0x1a9636983ce8d2b 0xf3a353c6d7079d 0x1b6c1e746d18db2 0x1b4e370845c879f) (w 0x143a22ec6df08b9 0x1bec28746d78dee 0x1b6e37a850e8db3 0x143a36fc6f90a1d)))))) (q (q (q (q (q (w 0x1c3c358450f8de6 0x197e387865e8d63 0x1b1a341c70f0d05 0x1c3c32746c78e1e) (w 0x1a5638786948c9f 0x143a22ec70f08b9 0x1c4433d450f8e1e 0x1b8638886e48cf7)) (q (w 0x1a3a324c7110c91 0x1c44352468f8e22 0x1b6e38886da8d4b 0x19f232dc70d0cb5) (w 0x1c34343467d8e1a 0x1b0638686c08d0f 0x1a42365c70d0d95 0x1c3436b46918e1a))) (q (q (w 0x2e383800a8daf 0x1a9a11dc7070475 0x1bc433546a78e0e 0x19d637886748cd7) (w 0x1b32361c6f10d85 0x1bc437546cd8de2 0x194637886508dcb 0x1ae2368c6f10da1)) (q (w 0x1aec34046b98d76 0x1a3635d868c8d03 0x1a8a33bc6bb0ced 0x200c00f46a38d76) (w 0xf661ec801e8d77 0x7a1c5c38b003d 0x1e0400f4387870e 0x1bc6400801e8dd7)))) (q (q (q (w 0x7a1bec37d003d 0xe3400f43898712 0xf4e1e9801e871b 0x7a1efc3df003d) (w 0x1fe400f46f38f5a 0x1bde407801e8deb 0x7a37cc807003d 0x1f6c00f46fb8fe2)) (q (w 0x1c363fe801e8e0f 0x7a387c741003d 0x1f1400f47118fea 0x7e38f801e8e83) (w 0xf8a00ec01d07c5 0x4c1f1471f8f0a 0x6600c83e28027 0x1aea1f1c79b0e3d))) (q (q (w 0x66c07346bb8f36 0x1bae0c686ea81cf 0xdf2378c7990de1 0x6741c6437d8f06) (w 0x1b660ca86d8871b 0x143a36fc1950dbd 0x65436d450f832a 0x1b5e0ca86d68db7)) (q (w 0x1bd2379c7770de5 0x1e9437b46f58f22 0x1be63cf86f88def 0x1c1a37dc7890df5) (w 0x1e5438647078efe 0x1c3e39b870e8e1b 0x1d02388c78d0e21 0x1c5c00f471f8ef6))))) (q (q (q (q (w 0x1c5e47c8304803f 0x26ba3a0c77f13a5 0x15e429847818352 0x12ac2f186210f0b) (w 0xb723cdc47908ea 0x23823d6c1a91156 0x69c3e2c2bd0576 0x202a3edc2e305be)) (q (w 0x212c0098019003a 0x4cc09683868fe3 0x4cc096880a8feb 0x1ff603d82108ff3) (w 0x7c4400c5ef0aa1 0x165c13586269007 0x11e41fe85df100f 0x203e261887508e6))) (q (q (w 0xbaa43ac2b905bd 0x1f3247cc1bd0592 0xea432549af874e 0x276e242848908b2) (w 0x28ee3e9859d0f99 0x188a53ac1bb05d5 0x11841c34807900e 0x29e622385c494ef)) (q (w 0x84253dc1f10a99 0xb7253ec2a100ee 0xac450d4a7f8352 0x286e1bd83750556) (w 0xaac540c36106f1 0x11da541ca1b067e 0x172c53f4a85871e 0xadc17c4a8793e6)))) (q (q (q (w 0x2a2e01e82e69513 0x934125c24b058e 0xdec1ba834f050a 0x29cc0bc4a8d944e) (w 0x271428e4a8f85de 0x2a4622183c4938b 0xb9c20082670b2d 0x17542ed86250c4e)) (q (w 0x189c13088ac9527 0x76c47048ad8c56 0xd145464a9583aa 0xb1c12582e8951b) (w 0xac4155824c8497 0x2a6608b864a952f 0xf3a462c4d71189 0x128a54dc437087e))) (q (q (w 0x178431444a38c0e 0x2741768597153b 0x2a7e0bc8a730136 0x2742550c57d0b79) (w 0xb1c50e4aa383b2 0xbd41074aa58c1a 0x18c427b4aa7829a 0x15ac2df4aa98b86)) (q (w 0x63c1044aab8ad2 0x2a5c3974aad8322 0x2a9a425c7a11096 0x2c3324aa780fa) (w 0x1bfc2c746658252 0x1a4329458f8da2 0x168c1e74aaf80e2 0xafc08b82f89563)))))))) (q (q (q (q (q (q (q (w 0x75c0e886990ca6 0x84410781ab034a 0x2ad616082f89567 0x2abc5594ab7822e) (w 0xd8c1844aaf956e 0x2ae61b187629567 0x165a55dc5170ba5 0xbe2200c6250802)) (q (w 0x2bc0644abd8ba2 0x2b060548184957f 0x1c842678111153d 0x2b160ff81871587) (w 0x72a563c00b0cb9 0x1b8c25a4ac984ba 0x2b3624b8acb8d2a 0x2b3e0ff84491585))) (q (q (w 0x105c24b8aaf079d 0x17142e18aa907e2 0x2aac55684f909ee 0x204c3f78ac5159e) (w 0x2abe03e82109553 0x1f7448f8ac5833e 0x4442394aa99552 0x27aa568c4cf159f)) (q (w 0x14642e24ad38a1a 0x110c1e2821115ab 0xd445544ad780fa 0x294e52986329553) (w 0x172c17b4ad98b7a 0x2b760eb82fa95b7 0xd6a56fc5790b79 0x26c0624ae18c12)))) (q (q (q (w 0x15ac2de4ae38152 0x14743c74ae58ad2 0x2a62573c18f032a 0x7fc5614a998236) (w 0x2aa61a88aa90542 0x2034561c57b0a35 0x190c14b837a95d3 0xe1457487f695d7)) (q (w 0x186c4264ae986fe 0x27ca576c5690ade 0x1aa419a4aef8c02 0x15bc18c864f066b) (w 0xf1218cc6210c32 0xd541bb4af1840e 0xffc01d839e95e7 0x4440bc8af588ee))) (q (q (w 0x2be62b7861895ef 0x187257dc2bf0ba5 0xd0c5474afd8c0a 0xc64255811115ff) (w 0x7fc1698299053a 0x2b5c409857b0f0e 0x2aa65548813103e 0x2b5e13982750c69)) (q (w 0x2c0613982750c71 0x1632581c0eb029d 0x9542b486950dfa 0x9c456d8ad6960b) (w 0x193c34d4adb84e6 0xac29042a5854a 0x2c2634a86dc960f 0xba22c6c2550b19))))) (q (q (q (q (w 0xda45084b0b858a 0xe041bf891a9423 0x2c3e2b6851c961b 0xbda588c6a3079d) (w 0x15a457c4b1384e6 0x6440c7820c95f3 0x161c1f389c6962b 0x3ce56380f2938f)) (q (w 0x1472563c04f0a81 0x1345634b178a1a 0x2c66015851e958f 0x247a583c1ab160d) (w 0xfc42904b1b868a 0xd1449f4b1d87da 0x163434c8700963f 0x15ac319458d8ad2))) (q (q (w 0x1f458a4b218ade 0x2c9630486369647 0x18ca593c34305dd 0x2ca626e84f7081e) (w 0x186a587c569161d 0x186a595c58904a6 0x10cc1e149399272 0x2cbe06880f2965b)) (q (w 0x2caa598c041070d 0x832599c58911d6 0x10e41e74b358052 0x7400c86f4966f) (w 0x1c41084b398026 0x80c17d4b3b8356 0x2cfe08986f6967b 0x27225a0c19f0421)))) (q (q (q (w 0x21724e4c3450f4a 0x44423b4b4389a6 0x2d1e1aa8636968b 0x2c2a598c1971661) (w 0x1c142d64b498686 0x2d2e30486348e0b 0x162a5a6c1cf061d 0x16b25a7c6d10dfe)) (q (w 0x6437d4b518e16 0x2d4e40c801d0026 0x2c2a547c111151d 0x2aa440d4b558222) (w 0x2d561a18b549553 0x3225abc59b0c65 0xc8c1254b598132 0xfec1cf4b5b8c22))) (q (q (w 0x72a5aec47308ea 0x1b425afc91f1282 0x1b525b0c4dd09ae 0x17125b1c4dd09ae) (w 0xa4449d4b658af6 0x28365078a0d136e 0xb9a5b3c44509ed 0xec25b4c19b032e)) (q (w 0xbcc2e94b6b8d92 0x22fe22188be96db 0x2da24fcc9f906e1 0xf9c28d4b6f8686) (w 0x2dce301861896e3 0x15442a5828f03f5 0x2a2e54582e896eb 0x16fa5bbc59d0ed1)))))) (q (q (q (q (q (w 0x2de628e89d10402 0x3225bdc09d02f1 0xda450a4b7d815a 0x267e088899e942b) (w 0x2de25bfc0a90189 0x16ca5bcc50d0b3a 0x161c28d4b818842 0xff41cf4b838722)) (q (w 0x2e1e0f082fa970b 0x1a5c34986511532 0x2e2e1d083bc9713 0x2e361c0837f0779) (w 0x2d9a5c7c3270c21 0x4541824b67830e 0x2e4e31d85f89723 0x2e4a5cac57b0b7d))) (q (q (w 0x28fa5c9c4910bda 0x15c5124a3f8bde 0x2e5e01a86f2944b 0x17125ccc63d0bf1) (w 0x4bc0ac4b9b8892 0x14f25cfc07f173b 0x72a2cfc59f074a 0x56a5d0c0410a4e)) (q (w 0x56a5d1c15700aa 0x250c0e54ba5806a 0x2ea61308628974f 0x215a5d5c2b106e1) (w 0xc140e78bad93ba 0x2ebe4338355022a 0x2925d8c3a710ba 0xbfc2a64bb380fe)))) (q (q (q (w 0x2140a942ff8a96 0x14442954bb58202 0xa445224bb78aae 0x4d409b86f2948b) (w 0x2eee0fc89c29773 0x24325dec05d03f9 0xbfa5dfc33b152e 0x2f062f585570a22)) (q (w 0x17da5e1c11f0909 0x18ca5e2c5eb0aae 0x4743294bc78b46 0x1b541e789db0232) (w 0x105620a841a9793 0xdea20dc5a30746 0xe3c2384bcb952e 0x283e5df8a0e979b))) (q (q (w 0x1d625dfca9706e1 0x1e45034bcf86c6 0x2f4e261862a97a3 0x2f56182805b0309) (w 0x290a5ebc0791375 0x12bc4814bd9821a 0x6440c982f697b7 0xe0c1c0895a97bb)) (q (w 0xdd4192832897bf 0x18042e9432586f6 0x2f8e320850297c3 0x2f96238803f08e5) (w 0xbbc17482c91661 0xf025f4c47717cf 0x2f025f5c37f0702 0x12445f14bed8b36))))) (q (q (q (q (w 0x2fc646d87ee97df 0x2fce1c2838317c1 0x24da5efcbdf0fdd 0xbba49bc37f0702) (w 0xe0446d4bf5837a 0x10c42804bf78706 0x2fee03283c097f3 0x2ff61c18381090d)) (q (w 0x2fee1bf838117f5 0x6125ffc2130a99 0x300e2838c018846 0x1fca602c2670391) (w 0xe0c1c0848d17e2 0x301e1a5862a97e3 0x1cfa604c52908ed 0x12440ab4bdf97be))) (q (q (w 0x303604581529817 0x11d2607c5eb0be9 0xdda608c47307f6 0x19042fe4c13952e) (w 0x155c6074c158922 0x305e2608478981f 0x152c0fb842b0b65 0xe044f54c198aa2)) (q (w 0x1e40a649eb870a 0x3076041822a9837 0x22c2488c1871221 0x21f41b84c1f820a) (w 0x308e5fb87ee9843 0x18aa612c1f30a99 0x18fc2814c27946a 0x1fba615c4cb1853)))) (q (q (q (w 0x2292616c11517fa 0x13142394c2f97f6 0x30b424688a49863 0x167444648a597f6) (w 0x1fcc4528bde97f7 0x5d23ecc7d91846 0x4540c048a58686 0x308e230847297bf)) (q (w 0x14ba616c26d0b31 0x18fc4514c338a22 0x11c42ef8622986b 0x12a261bc3f307ee) (w 0x156c2fd44a9897a 0xe0c1c08482897b 0x30ee5fb87f29873 0x5c2355c65b0d55))) (q (q (w 0x40c0ba4c3d8132 0x31060e7820e987f 0x178c2978c050a55 0x310e098875e980b) (w 0x17e2622c4310a09 0x27ac4024c47891e 0x312632085f893d7 0x11c2625c5e70611)) (q (w 0x7c41854c4d8986 0x314608582ea989f 0xb7a5f8cbf1185d 0x310c5f84c2f856e) (w 0xb141754bf18fb2 0x314e34381e69887 0x1cfa621c1bd1885 0xbea586cbf1161a))))))) (q (q (q (q (q (q (w 0x2740b94c5590e2 0x16ca62cc4c918af 0xb1c1734c5b8512 0xa9c4494c5d837a) (w 0x317e2f783069127 0xf3a630c96b0a9d 0x23d2631c3f1092e 0xd6444d48f58bde)) (q (w 0x122c2fa4c6586ae 0x319e02081c88beb 0x14f42a0827b03c5 0x31ae288880298d3) (w 0x10ec30c83ed0779 0x1ab419b4c6d8b02 0x9fc189823b0d5b 0xf0c0a284f698df))) (q (q (w 0xb1408882ea98e3 0x6400e870e98e7 0xbe263ac74d0026 0x31e608f8c7790e2) (w 0x186c014865318c5 0x318e16e861d05be 0x31ee01e80310445 0x5523e2c7c505bd)) (q (w 0x18f45134c7d825e 0x31fe199861c944f 0x6ca635c55918d5 0x194433e812315ba) (w 0x1882640c6970d26 0x188619982dd04b2 0x48c17d8051090d 0x22447c86ea9907)))) (q (q (q (w 0xda43aa48f98106 0x1bac09b8754990b 0x322608686ea990f 0x322e3cb818d1275) (w 0x1502646c3630ea9 0x15060ca8191074e 0x28b2647c57b0a39 0xb144ec4c91891e)) (q (w 0x2ec626d8bb09927 0x279e3ce89e70f25 0x64459187750ab2 0x44c53a4c95832a) (w 0x1e4c2a0878694eb 0x2b9c2bd879c992f 0x1cd464a8c998f1e 0x22ec3d14c939926))) (q (q (w 0x4c43aa4c939926 0x7bc07d8c88992b 0x8a264dc2c50616 0x321e64381bb0062) (w 0xc0606e8c930602 0x322264ec57b1389 0x374180830700ba 0x321a180c2c51936)) (q (w 0xc0464980dd0606 0x136c0c384f68607 0xb1464582e6990f 0xc1414282249913) (w 0xc0c6498c8903d2 0x7a464283049913 0x7bc06f86ea990b 0x1d541b38305065a))))) (q (q (q (q (w 0xb940db8c85049a 0x17541818c89007a 0xb143cb818d0602 0x4d409b86ea85cb) (w 0x322c0f48369060a 0xb1417482eb0376 0x277a172c75505ca 0x12ac489430183ea)) (q (w 0xcb6646830c8607 0x325a489c5410f25 0xcb664a832d0bde 0x1cd2444c8890909) (w 0xb943ba832d1646 0xcb603b814e85cb 0x277e0c9819105f5 0x321626385970c49))) (q (q (w 0x4c00c801d0dd5 0x322e14b83769913 0xef2646c11f13bd 0x12ac2794c9387de) (w 0x1b4a64dc629192f 0x2a944494c9f8d4e 0xd143cb818d06e2 0x328614b8370954b)) (q (w 0x1d545528775155a 0x1df41a28bdd06aa 0x6546474aa585ca 0x2ab655287a3031e) (w 0x323e30084db1379 0x18cc4de8bed0f25 0x328e26d863297db 0x2ab43c74ca58c02)))) (q (q (q (w 0x329e044815a955b 0x64417d899b1629 0x40c172877d0326 0x32a6646877c962b) (w 0x2c5439a42e585ca 0x8b258ac78705ca 0x14b429788f907fa 0x1cd42ac81bd0206)) (q (w 0x144458a82e50eea 0x1e1c552879d155a 0x23e619c8c5c85cb 0x6540c882e513cd) (w 0x279e213896a85cb 0x20c0a94aa58a9a 0xb343754aad8266 0x2ab40a9830b0112))) (q (q (w 0x55a375c5ef03e2 0x64c0c8848f1322 0x2ab632183749323 0x55c2468bdd06aa) (w 0x184c4c889df022a 0x19410687749323 0x63c0c881530dd6 0x1df42a08793192a)) (q (w 0x41416e832f1322 0x64c1728779031e 0x136c5f6878e8323 0xe3c3c5851f0f3a) (w 0x63c2398475098a 0x2fb457346eb832a 0x110c26d84f30c2e 0x1bac245878b0f3a)))))) (q (q (q (q (q (w 0x63c17082dd01d6 0xb943bc85d308aa 0x3222375c193032a 0x1e763cb84cd097e) (w 0xc124c8c59b1949 0x8a4115832506da 0x25ac032817500be 0xe841c784270782)) (q (w 0x144463584770a9a 0x2a94401432583e2 0x1e3c542851e93bf 0x6540c78797064a) (w 0x2b9e2ac8c98864b 0x1e3c28f838f08e9 0x15323c7c195031e 0x1e3c2888c6b084e))) (q (q (w 0xc94262879d0926 0x1dd43c981f115ce 0x174c22a8b230a82 0xb7419780eb032a) (w 0x63c0c986eb05c2 0xb943bc81910e6a 0xc942f78912864b 0x18040c887351952)) (q (w 0xc961fb852a8323 0x174a2a0c2cb060d 0x17b42fd46eb8c2a 0x1dd619788c28e6b) (w 0x165e202826d0b2d 0x1de40c7819305c1 0x133c313478f85ca 0x1e762ef84768f27)))) (q (q (q (w 0x2e62461c0eb134d 0x1aac0784913891e 0x8bc0048005066e 0xb7417081910472) (w 0xb943bc818f0326 0x2620f8508800b 0x64c22b86070ba5 0xfa425a4195832a)) (q (w 0x11dc60988628d57 0x1df42ef826d06c6 0x3234313862b02ce 0x3ac1a5817902ea) (w 0x143cb818d0f1e 0x6443d184c30c7e 0xd6c430418d8eaa 0x50435484850d62))) (q (q (w 0x323416e84f5066e 0x6343c584db0f1e 0x8cc117818f0326 0xb943bc81910472) (w 0xd6c4664755800a 0x1b9435584f70282 0xcdc35486af0d62 0x64411c8233045e)) (q (w 0x172446d419189b6 0xb72117cb290816 0x1e3c0ca8c8d0322 0xb943bc818f0326) (w 0xc02002c755000a 0x6343c5418f8bde 0xb2c50e4005800a 0x12244fb8888831b))))) (q (q (q (q (w 0xc1418381150bca 0xdea0c8c4db0bde 0x143c34193865e 0x6562638c26800b) (w 0x39c0b486110bd1 0x12ac5f240e7932a 0x8e65f8873e8467 0x1b5a172c3850dbd)) (q (w 0xe1436c4301870a 0x143e1c2850e898f 0x30b236bc3850db5 0x17ac17f46d9880a) (w 0x1b6e2f78a1485ff 0x30fa36fc3f5186d 0x15a42c7473f8686 0xfe01f8ba48b1f))) (q (q (w 0x2cca3aac63f1505 0x138420d477984a2 0x24c00680948837 0x153c2eb85528127) (w 0x153e1f489c6812b 0x225220dc4350835 0x6dc58d45538352 0x1e1e28683528efb)) (q (w 0x18ac49f85df1811 0xd44267878b8c4e 0x1045c2478f8222 0x1e5e31585df08ee) (w 0x4441a888a3127e 0x165c0bc47a3899e 0x2382466c62b0b2f 0x9cc18980d1158e)))) (q (q (q (w 0xbec10482e105ba 0x140ec82b911e6 0x82412982dc91c3 0x221c0ec82b911c2) (w 0x15ac17887d90572 0x14340ec820d1546 0x238626385d2910f 0xe9c09082f30ca6)) (q (w 0x120c242885d0752 0x24fe00282f10fb2 0x17da4e3c1b105c1 0x76417d49f78bda) (w 0x2a0e1fe862a942b 0x47c551c07d0295 0x116408c848695cf 0x2ac2591c3a7162b))) (q (q (w 0x115c22c86330ca6 0xbda558c0050b92 0x14fa599c313062a 0x23c613a827311e2) (w 0x104293c527073d 0x2f761d3853c974b 0x11545424bed8a1a 0x52a542c483077a)) (q (w 0xa245c04bf1823e 0x2ce64198b389827 0x146a613c1190909 0x30b62e683910afa) (w 0x30de09082c105f5 0x112a0dac2510369 0x315214dc29d0536 0x2e9c6284c3f823e))))))))) (q (q (q (q (q (q (q (q (w 0x6ec5934ba78216 0x12340ad4c5d8216 0xdc443e87609913 0xba41648b69183a) (w 0x92408582ef036e 0xa445024c8d854e 0x30840a98371027a 0x2354646821f0abe)) (q (w 0x123c62e8249054e 0x176c5858b6917ea 0x6dc17482c90bca 0x4f6085834305de) (w 0x20c0a9812f0ed9 0x317409e824d0d76 0xba416382c916d2 0x42c1a182ef036e))) (q (q (w 0x87e2bd8a78827b 0x23ac4f9455f908e 0x4ac38848eb8af6 0x179c5ae4a05825e) (w 0x42c5fa82e9191b 0x317609e8c5d0686 0x1cc0a5802b0789 0x47c24483a31792)) (q (w 0x7400f4c95800a 0x326639580190026 0x18a2004c0090a05 0x127c2794ca98996) (w 0x9ec2e14cab8932 0x17245e34cad84e2 0x1b4e24f86d2978f 0x14741f7857f1135)))) (q (q (q (w 0x18ca657c0050a3e 0x226a658c60709be 0x32ce00284df09c2 0x32d6227844d0025) (w 0x13d265bc5e308ed 0x26e265cc4f707d2 0x143ed49b9800a 0x2a560028a948fb7)) (q (w 0x2a322c0050c89 0x14324400b800a 0x194e00286528c93 0x1942325c0050c95) (w 0x1434b4651800a 0x1a6600286988d2f 0x193a349c0050d25 0x14347464f800a))) (q (q (w 0x8ee002823a8d1f 0xc624edc00513b5 0x143324319800a 0x226e002889a8ccb) (w 0x3ca152c0050549 0x1459740f3800a 0x1636002858c965f 0x2e2254cc0051531)) (q (w 0x145e44b89800a 0x31be0028c6e9793 0x1f12632c00518c9 0x1463147c5800a) (w 0x160028c8098c7 0x1cd2640c4331135 0x123c3a14cbb8aba 0x17ec2f587e2997b))))) (q (q (q (q (w 0x169c41f4cbf8e6a 0x123c3a74cc18b46 0x194434581e49987 0x1aac35386e8998b) (w 0x1ba632886968d57 0x1532663c86b0615 0x332628881f10ab2 0x19fa665c08b0445)) (q (w 0x333e0d98ccd8ca2 0x18e2668c4430b85 0x643884cd389b6 0x3356413801d0026) (w 0x14fa66bc653079d 0x23ca66cc2fb0b9e 0x2a0a66dc1df06b2 0x6a417043fb87f6))) (q (q (w 0x8ac01982249507 0x9b4135817899bb 0x248e0cc892299bf 0x338634a86e30961) (w 0xa4667449d893a 0x16f2667c2dd05be 0x338e2d18633081a 0x339627083a30905)) (q (w 0x290a092c6490249 0x17bc6274ce7820e 0x33a60e789f4989f 0x33ae1b5811105dd) (w 0x7ec676c96b0aa9 0x15cc12181cb001a 0xf742f585750492 0x156c5af8ceb19df)))) (q (q (q (w 0xdb412185f7178a 0xbe25afc5eb06d6 0x33c615c8ceb823e 0x842679c3630ed9) (w 0x1ee403e8cf58352 0x240463a8b390ab6 0xf5c14b8c47178a 0x17ac1b683e107ba)) (q (w 0x15525afcb5f0fa2 0x15dc3124cf783e2 0x17bc6644cf98ae2 0x33f626d885c99f7) (w 0x110c4234cff86aa 0x340e07e86ba9a03 0xf7466a8cff16a5 0x33e442783e107ae))) (q (q (w 0x140a682c36d06d6 0x341e1aa8b43098a 0x3412684c05912d5 0xdac67c884f1a0e) (w 0xe3c5c54d0586da 0xbdc0e7852b012a 0xae453c857b1066 0x111c2ba85710ae6)) (q (w 0x1f9c2f78a7a9717 0x29ee2ba85731716 0x29ec2ac821f1671 0xacc64c8355052e) (w 0x211c1eb83e107ba 0x1896312884e843f 0xdac2b88577043e 0xdb467c421f86da)))))) (q (q (q (q (q (w 0x33fc66a4a7b86d6 0xf741eb848d1032 0x2d0c2824b8b87c2 0xf142188443104e) (w 0x20cc298838f08d6 0x1f4108819f0352 0xf741eb8b8b18ea 0xd542ba857107c2)) (q (w 0x1ee453d884f108e 0xdb414b8d05043e 0xadc67587e6843f 0x1ee253dc2e7123e) (w 0x52c04a807d043a 0xba44ad80eb0742 0xbf415b85d1039e 0x29ec2b9811f05f2))) (q (q (w 0x17bc23385e894f7 0x15d42bb82c51616 0x206453d8c749687 0xf841ee83d7091a) (w 0x2d0c3f383550926 0x2d7c1b5821f0fa2 0x8444cd82f894f7 0xba43dc819f056e)) (q (w 0x29ec085813d05de 0x2d0c3f38355052e 0x4f61b5821f0fa2 0xba45f385e71459) (w 0x2ffa516c10b1746 0x29ee2ba8573043a 0x2d0e2a680610a95 0x11d45988a7b1742)))) (q (q (q (w 0xba42ed85e70592 0x15d42b9824305de 0x15d42b98b4294f7 0x4f40888a7a9687) (w 0x4f610f87d106d6 0xa5c159855f1931 0x87e1f083dd07ae 0xbda2afc1d914a1)) (q (w 0x76417b4a518a6e 0x22644234a7b8572 0xf5c14b82b31932 0x56a5afc3e107ba) (w 0x1aea5c5c15901ba 0x33425d0c12d0266 0x2fec4234be78b3a 0x189409e883d06aa))) (q (q (w 0xdac1b685710aee 0xdae2ce8b94827b 0xf14312c19f1395 0x272e2ba85710422) (w 0x14b25ffc34b19f1 0x34162ba85710ac6 0x226a683c29719a1 0x4544da4d0b8b06)) (q (w 0x1f9c4e681cf060a 0x4f440c83a713c6 0x2736423859d0f72 0x33e2686c57117a5) (w 0x2ef41844cf98c7a 0x176c4ec4bbd860e 0x344603b820e9a1f 0x3222689c63105f9))))) (q (q (q (q (w 0xd2c67c4d158212 0x27365af89cc99f3 0x17e4320890f19a9 0xa5c5cc884f0af6) (w 0x155c59c88470bd6 0x20f41ee83d707c2 0xd0c1ba490f939a 0x17cc10881a90fa2)) (q (w 0x2ce43dc807d121e 0xf5c14b85570ab6 0x273441e83e107ba 0x2d0c4b5490f827a) (w 0xf742b9890f0a96 0x273441e85eb0aea 0xacc05b80e2921f 0x4f41ee824903f6))) (q (q (w 0x16c02e8184816f 0x134c3b680b701c7 0x1e4159872a816f 0x2d0e48583c30f72) (w 0x7c45afc9b10f71 0x15cc2f7854d039e 0x11640794d178aea 0x20640d4895b17e2)) (q (w 0xb41c785331672 0x8441e081d7033e 0xacc3dc807d1362 0x2d0c42384470e56) (w 0xf5c14b8d170fce 0x1ffc2b883e107ba 0x345e1d089cd107a 0x206408f80b718a9)))) (q (q (q (w 0x152c0e785ef0fce 0x20f42ba8d17012a 0x31d42b9813d139a 0x2de1eb83dd07c2) (w 0x7ec3b684d301c5 0x9240e7821918aa 0x38e3f3811f027a 0x1268bc5db05d5)) (q (w 0x28ca68cc0ed06ae 0x10f40f28a3380fa 0x13141e7868b08ee 0x3bc1ac86530ca2) (w 0x1ffc2b38cf101da 0x1e45f84d1b81d6 0x149a68dcd1b1a3b 0x3cc23b8d170042))) (q (q (w 0x3ac68d84c50fa2 0x1ffc1eb807917e2 0x315402885d9139a 0xe8c242845908ae) (w 0x2ac2293c11f0912 0x2fc4108843b0052 0x1594423807d1396 0x149c39582b30f72)) (q (w 0x3154244848500a2 0x243c3ff8567052e 0x31144e54527823e 0x31d42b2807d098a) (w 0x1ee41eb83dd07c2 0x134c48782970566 0x31d405b87e70a4e 0x2ac61eb83dd07c2))))))) (q (q (q (q (q (q (w 0xf7426284530a09 0x149c2698ab107ae 0x1f9c2ba80e30aaa 0x2dc2b989cd107a) (w 0xf5c1ee83e118ea 0x73c10c8b5e81c7 0xf840718b528a4f 0x149a071c3d707ba)) (q (w 0x38c2494ab1852e 0xf741f08c75121e 0x18941e040e387ae 0x18962b2807d0422) (w 0x111c39582b30f72 0xe845a1872b908e 0x15d42b8829701c6 0xf8463a890f016e))) (q (q (w 0x1caa071c3d707ba 0x2d0c2ba8571052e 0xf8463a890f016e 0x213a395c3d707ba) (w 0x2d7e25584c311f6 0x319434c858116a1 0x213c468888904b6 0x14245af84c30956)) (q (w 0x12141ab835908ae 0x1ffc2b384d318f2 0x272a5afc507023e 0x1ee42b289cb80fa) (w 0x2d7c21884530566 0xf741eb82970746 0x2d4c3f3890f139a 0xf8463a80b70e56)))) (q (q (q (w 0x38e07183d707ba 0x12ac2578623109d 0x159c68084f3192a 0x121422b87ff0ae2) (w 0x20642bb84db023e 0x31d43f380e319aa 0x38e1eb83dd07c2 0xc3a395c32f15dd)) (q (w 0x17bc2aa895d92ba 0x15c414b862496bf 0x15d455885550742 0x15cc4e6883d0bde) (w 0xf8463a87b9121e 0x38c05b83d707ba 0x2d0e2238b42988b 0x31141598c99108e))) (q (q (w 0x2dc55885550742 0xf5c1ee83e118ea 0x38c2f785750ae6 0x3262071c9cd107a) (w 0xf741eb82b31686 0x15c43124ab187c2 0x2ac4312c7b90aea 0x15cc14b85550742)) (q (w 0x31d448788470aea 0x17bc1eb83dd07c2 0xa5c29389cd107a 0xf5c1ee83e118ea) (w 0x6840d38d188a4f 0x1f446788bf10572 0x15542ed82e71032 0x8440cf86250742))))) (q (q (q (q (w 0x1f428981cf03a2 0xa5c3dc85651362 0x1ffc2ba85670ae6 0x38c4e6883d06de) (w 0x31d448785270fce 0x149e1eb83dd07c2 0x206466a84db16cd 0x2ce410f884f0c7e)) (q (w 0x149c15985591932 0xf741f08c7501c6 0x2dc4e6883d07ae 0x15d42b8852a816f) (w 0x15ec68085c481c7 0x18f4320884f19aa 0xf841ee83d7052e 0x273441e85eb188e))) (q (q (w 0x1ec67a421f816e 0x243e29688328a4f 0x15c4108819f0352 0x319c2954ab18aea) (w 0x15c41218b438a5a 0x84c2964c458aea 0x111c1de83a1012a 0x15c42b980e3071e)) (q (w 0x32644e6883d0aea 0xf5c1f083dd0566 0x54c07589c681c7 0x48c1ab86970ca2) (w 0x1ffc2b38819186e 0xae417d811505ee 0xae417b827f0427 0x73c0f882170fce)))) (q (q (q (w 0x170c05b89cd107a 0x326422385c50afe 0x38c59c82970566 0xf741eb83e1108e) (w 0x340e6822898cf 0x319c04a8c6100b2 0x15d41ee85730486 0xb4c07189cd107a)) (q (w 0x67c48740e3908e 0x15c40e782090276 0x3182114c5750f72 0x1941ee815300be) (w 0x3ac2b98575012a 0x31143f38b390aa6 0x2ac4114854d0bde 0x15cc14b80e30f72))) (q (q (w 0x15d41f083dd07ae 0xb4c05b89cd107a 0x8a622c85d281c7 0x1a6434b84c70ca2) (w 0x1d416e83330662 0xd5c65942038406 0x1164068893f05f2 0x243e30087ff0ace)) (q (w 0x14631835710b9 0x234430d83f1121e 0xae43ff856705b6 0x6a440c841b0c02) (w 0x75c0e881a70342 0x243c1a5884e921f 0xcbc16e8875108e 0x266c17d490f8572)))))) (q (q (q (q (q (w 0x21d4075890f041e 0x4f414b8375065e 0x2d4a487c2b9016e 0x11c1ab8869186e) (w 0xbec17b81a1034e 0xf5c104820f0276 0x1ffc2b383e107ba 0x340464d499b8572)) (q (w 0x15dc66a864309b6 0x15c41f083dd07ae 0x18041014ab186de 0x144c558863f109e) (w 0xae43ff85670aca 0x20640eb81d1121e 0x1ee414b89cd1336 0x2ac440c420381c6))) (q (q (w 0x2ac605b80eb1912 0x1214622c62f0ba5 0x1a4c180881908b2 0x159c08a82f906ae) (w 0x134c0ae818098c3 0x1164242876d01b6 0xf5c5588b530242 0x243c09e83e107ba)) (q (w 0x8440d481a118c2 0xae414b899b03a2 0x11f4369415d939a 0x182417c86370ba6) (w 0x2c43482e506ae 0x21435d46d38ca2 0x1b4c067815d00fe 0x8440d481a1034e)))) (q (q (q (w 0xa5c4cd81d70406 0xae44e687ff0ace 0x92412187b9056a 0x87c59c415d816e) (w 0xf841ee83d70aae 0x211c0ae89cd107a 0x28f4182415d81c6 0x2dc09e815d0fce)) (q (w 0x80e080815282bb 0x2e84454421f947a 0x87c05b46d38d76 0x73c3dc820f00ca) (w 0x15140fc86d3052e 0x38c4e6883d02ba 0x1f9a10fc13d016e 0x5740e7821f1336))) (q (q (w 0xbe20aec2970f72 0x3ac0a9811518de 0x87e15c889505ba 0x137c2a2c1210909) (w 0x1924352881908b2 0xf1403381e50d0a 0x84c10f81b10a32 0x1ffc2b385a50b46)) (q (w 0x15ec2bf857d088e 0x170c11081ff016e 0xacc64c84470b8a 0x156459c8847052e) (w 0xf5c1f080e302ba 0x84e4e6883d07ba 0xc142aa813312d5 0x86410987e70bde))))) (q (q (q (q (w 0xf742b980e302ba 0x273441e813d0aea 0x1ec10740e3816e 0x17bc51e830c82bb) (w 0x2dc4e6883d027a 0x25aa09ec0e30fa2 0x22443e8421387ba 0x16405b821f81c6)) (q (w 0x87a109c21300be 0x8640fd805d00ae 0x1f4468785550a96 0x9242b980e3027a) (w 0x273441e80b70aea 0x1744f240b78426 0x47c55e895a80bb 0x15cc2f78cf681c7))) (q (q (w 0x171c5ee413d8aea 0xc12109c59d10da 0x115c24142198262 0x95c12d851c843f) (w 0x92643088568443 0xde0bb803702e9 0x2a521ebc1d90275 0x2eb21f0c2bb057a)) (q (w 0x48c50b46d3874e 0x19f43494891875e 0x243e1aa8b909153 0x85e02b821703f9) (w 0x213a4cdc6990e15 0x6a458b49cd97fe 0x17f250bc57b13cb 0x323c40c4a95891e)))) (q (q (q (w 0x211c2ba82ff107a 0x26d24e6c9cd0ae6 0x209a558c3a70b3a 0x27362fe89cd0916) (w 0x12225c8c4430b79 0x2eb622183a718e2 0x20f431e8c8f109d 0x211c2ba857305fe)) (q (w 0x20644e68641104e 0x2ffe2ec8c1e939b 0x23f260fc4db12e5 0x33bc1774c6189b6) (w 0x144c5aa83430222 0x2a1a633c9cd0ab6 0x2dc63387d10326 0x2734423855b0f72))) (q (q (w 0x11ca0c9ccf9109e 0x319e08882e90bce 0xccc198841b1135 0x27cc1978c670fa2) (w 0x13cc25584ad095e 0x1ffc2b384db1346 0x11c2633c6010886 0x319c40c4c6f873e)) (q (w 0x273442381930be6 0x211a0c9ccf9109e 0x206430084db137a 0x20f467c884f18cf) (w 0xe9c56941938326 0x326605b8378992b 0x64e0c989c1104d 0x20f440c8c95108d)))))))) (q (q (q (q (q (q (q (w 0x273a0c9c1930bd6 0x33cc64c4c9b83b2 0x1ee440c8c9b0fce 0x155c41e88470aba) (w 0x32664e681931066 0x32643208c67104d 0x64c4198557107a 0x64e4e68cf9109e)) (q (w 0x1a5c1aa8b610c6d 0x2736197833106e2 0x226a633c10502ad 0x171264cc57f0afa) (w 0xd546784cef8876 0x33e654c869299ef 0x335a680c4ad09e5 0xaec16e4d0f81da))) (q (q (w 0x346636583b09a2f 0x18ca68dc2bf05ed 0xe5a68fc4dd0b4e 0x1ba2690c6530d8a) (w 0x137c66b46e98ef2 0x115c26f84829a47 0x112a693c3a71a4b 0x4d44c6444b9612)) (q (w 0x13e24c6c461059a 0x2c2621c83c507da 0x32a2694ca990291 0x32a62b8857706a2) (w 0x343631f834b1a19 0x27e619780b713f1 0x3434427860113e6 0x3382695c847104e)))) (q (q (q (w 0x153c6958d2d892e 0x338c3ff85670b8a 0x213c300857b0c32 0x34ae42388271a1a) (w 0x1a5c697c6750315 0x2174699c3131a63 0x213c30089f30ace 0xa6415088271a1a)) (q (w 0x211c3dc8d2b053a 0xf3c33b818a9a6b 0x34de3ff85670cef 0x1f4417b8b550fcd) (w 0x2b0c47f82010b9e 0x18c469b83ed163a 0x125c1508ce30b7a 0x213c300857b0c32))) (q (q (w 0x34de42388271a1a 0x16e444d83131119 0x34d424b8d370a9e 0x159c6958299053a) (w 0x186467189f30ffe 0x343442786010af6 0x34ae3dc8847104e 0x34c269ac9cb0e99)) (q (w 0x1f453c821104ae 0x34d42da861b0626 0x159c42e86330b4a 0x209c686884f0c02) (w 0x20cc3a687b9108e 0xb042e94d379a56 0x1b441e7865305ca 0x2fc426f847b0052))))) (q (q (q (q (w 0x15542f787e71032 0x14b431283a100a2 0x10ec0e78211033e 0x34d420689b100fa) (w 0x159c2b9883d1a6e 0x18043ff85750ae2 0x64c4138d0d109e 0x20cc3a687b9108e)) (q (w 0x2b1468246259a56 0x1ee40c986250a6a 0x189669588330e9a 0x242a562c5671a65) (w 0x131423b4d338822 0x20645f88d3581d6 0x15542ec85ef0fce 0x14c40cf820d039e))) (q (q (w 0x242c1e283a1071e 0x15c42b9883d00fa 0x20cc3a688270aea 0x34de1d3890a8aeb) (w 0x1ffc2b38d2d11a1 0x191e0ec86469a73 0xc4c34786b306b6 0x1ee40cf85671a72)) (q (w 0x16f42c08d051a66 0x14d42ce89bd17f6 0x343442786010aea 0x20cc3a68193104e) (w 0x189414e82991a56 0x186a2bac8470f72 0x16e42dd888d158a 0xa8414c829d0aea)))) (q (q (q (w 0x343442786010c4a 0x15d63dc8847104e 0x170a312c2771361 0x20ca562c40d0b46) (w 0x1d342bd85b51396 0xb6c59749cb908e 0x53c108804d0052 0x186c4d8807d029a)) (q (w 0x18043ff86331396 0x1d343dc8d0d109e 0x1ffc2b38d2c9a0b 0x1acc553835a9a57) (w 0xc4c31285670d1e 0x272c4468d2b11a2 0x343442785830b02 0x209c2ba8d05158a))) (q (q (w 0x189642387b90e9a 0x171424b83e919c1 0x341456286250c32 0x213c30087ff0ace) (w 0x15d442388271a1a 0x174c23d890a8aeb 0xc6c2718d3705ca 0x1b44352889b0dde)) (q (w 0x1ffc2b388d1092e 0x16042dd829d0532 0x16dc319888d0af6 0x343442786010aea) (w 0x211c3dc874d104e 0x22341aa80b712ae 0x343442785750b6e 0x18cc6998847104e)))))) (q (q (q (q (q (w 0x213c30085b70b76 0x1d3442388271a1a 0xf122bac7b90aea 0x27e430d462580fa) (w 0x1bbe686884f0c02 0x255e3ff856719c1 0x27e61f683e90c49 0x1864377849712ae)) (q (w 0x213c300857519c6 0x211c3a687b91a1a 0x9dc1074575904e 0x12ac1a586288ddf) (w 0x1a4c0eb864a92af 0x34161a58858954f 0x34ae42785710aee 0x211c31985b71395))) (q (q (w 0x136c40c45b78c02 0x21722dbc5b71397 0x184c32180b715e6 0x16dc30d832f09da) (w 0x34ac4e581930c02 0x18622bac7b90aea 0x194a2dbc603092e 0x186a579c119023a)) (q (w 0x226c696c6050662 0x34de2d286929a67 0x34e64278d0d104d 0x25aa69dc2531135) (w 0x7c409e830500be 0x28bc41e43dd87ba 0x211c69c857507ba 0x1a94616883287bb)))) (q (q (q (w 0x79404a86850ab2 0x15cc4de8bc7107a 0x7fc42387ff0ace 0x115c2e481cf0aea) (w 0x121413b80510742 0x1f9c08f8c550912 0xf763a6835507ba 0x20641ee885d1a71)) (q (w 0x12242218c7087bb 0x1d342ba813d0742 0x29b209ec84707ba 0x1db42b9c115039e) (w 0x16742e388890a7e 0x211c09e883d137a 0x170c12a85bc827b 0x4f609e88189a73))) (q (q (w 0x3194484c32f1211 0x13cc25684af06ee 0x190c31985a30886 0x2dc3ff85670c02) (w 0xf74695861309da 0x1f9c1aa8193108e 0x4f6695885d027a 0xef21eec3a90c95)) (q (w 0x67c4754d3d8722 0x310c175832f1066 0x34ac2ba82c51616 0x1a3c3424d3f908e) (w 0x319448483709a83 0x2dc3ff856706aa 0x24266958601108e 0xbf42d2805103c9))))) (q (q (q (q (w 0x24240718bfb111a 0x1ffc2b383cf0d1a 0x211c695857503fe 0x4f426f84e10e9a) (w 0xba41aa8a888aeb 0x44469f490986e2 0xcbc08889089513 0x18042ba85810c36)) (q (w 0x47c4238d2b016e 0x1f4454487e70e9a 0x160467045759032 0xcbc30d88d11213) (w 0x16f2544c36306e2 0x34fe2c0861907d2 0x18c469f899718c9 0x159c30084e109be))) (q (q (w 0x211c695813d0ffe 0x1d363f3874d19e2 0x138426f8a890ed9 0x2dc3ff85670c02) (w 0x211c6958819027a 0x15d640c85750e9a 0x30ba3a6cd4103c9 0xd8c1bc4a89865e)) (q (w 0x15d44e5813c985f 0x15d64e7883c827b 0x15d241ecca9109d 0xc3418285ef039e) (w 0x339c419430d908e 0xcbc5d0884713e6 0x2dc6798371061a 0x2064162813d0c02)))) (q (q (q (w 0x15d61aa897a861b 0x40c09e49cb816e 0x32a624681569743 0x27ca695cba1027a) (w 0x1ffc2b38caf13ae 0x9ec5218833108e 0x1aec15b85cf057e 0x4ac09782f905fa)) (q (w 0x137c5d08d2b022a 0x272c42e8635082e 0x1f9c09e86010eda 0xc3640c883d061a) (w 0x11e2419c4471959 0x132c603483d806a 0x123409e49cb8c7e 0x55c02e8d0293af))) (q (q (w 0x290e09e830513fe 0x290a1dac10f0769 0x4f467989d7147a 0x1b5453d8300947b) (w 0x24fc672849718ca 0x6a423984550ba6 0xae430087ff0ace 0x159e01480eb0956)) (q (w 0x56c09580890d75 0x159c3dc81571746 0x3ac12c83f113ae 0x187443a861b05ba) (w 0x1db415c8601027a 0xc343e88d0d109e 0x31f2186ca3d0fce 0x218c35d856780fe))))))) (q (q (q (q (q (q (w 0x5d40bc81650076 0x90c262810508f2 0xc3419789d7027a 0x4f641388190eda) (w 0x3182121c03b02f1 0x171c29f430d8956 0x1db62ce89bd0d77 0x1ee632786a9066d)) (q (w 0x15c42bb895718c1 0xde43218571827a 0x64c09e84ed016e 0x33fc2b8884e816f) (w 0x2de423813d016e 0x192a09ec0890405 0x78444841938246 0x9dc13f853e8407))) (q (q (w 0x15de15b8b4c8ae3 0x20623e8c25b0b89 0x4740a540b7816e 0x95c34b47e780d2) (w 0x194c1d784868fff 0x126c2e9481995e6 0x209e20988848937 0x209a423c4e10906)) (q (w 0xc6c16148278822 0x84413881e68587 0x17fc319484f841a 0x181430d48918c52) (w 0x255e2de8844927f 0x83a4ebc2530b89 0x5fa0dac20d036a 0xea43294a3d82ce)))) (q (q (q (w 0x94c3dc4a43879e 0xc4c13f835a969b 0xf3a5d0c88510ba 0x31f61c08af30746) (w 0xdea57fc10315fd 0x1a4a657c3450c7e 0x292c4574c5398a6 0x2d1c1844ce58eda)) (q (w 0x2cd2679c5d50bfe 0xa41084b358046 0x1fc0314cff8046 0x15b42e94d038152) (w 0x1a14427456f8ade 0x102c20985bc9a1b 0x34ae30383ce8817 0x350631c86370826))) (q (q (w 0xdd26a1c2550421 0xd5c5924d4586c6 0xae40d088689a8f 0x2a403148698352) (w 0x1cec45b873c80c7 0x182418986369a93 0x83c13d85c09a97 0x1b4417245c18532)) (q (w 0x353e1d183a71a9b 0x1a4a6a8c2e50ba5 0x345a6a9c29d0532 0x1a340f34d178662) (w 0x35561d183a7079e 0x17126abc05b03f9 0x356654d83cf07de 0xc1a6adc3ef0b1d))))) (q (q (q (q (w 0x36a6aec19b0332 0x18c42a14d5f8242 0x23826b0c1d914f6 0xbec17c81d90c5e) (w 0x11e02383c28c5f 0x23861d4806d0781 0x20b43ef8b1b0f91 0x18b42ce8d509ac7)) (q (w 0x2ad60908ab48c5b 0x9326a8c5930391 0x2dc43e424d816e 0x239e05b88e690fb) (w 0x195238bc0b70e2d 0x2dc4864655816e 0xcfe05b833e921b 0x238a49dc0b71275))) (q (q (w 0x2dc4d048e3816e 0x27b605b89ec9343 0x298a194c0b70651 0x2dc4db4a63816e) (w 0x4e05b8012936f 0x286a546c0b71519 0x2dc4564a1b816e 0x2a5e05b8a96915b)) (q (w 0x7200cc0b70031 0x2dc4cf401d816e 0x283605b8a0c933f 0x283a5dfc0b7177d) (w 0x2dc3aa4a0f816e 0x2f2e05b8bca8eab 0x32d2449c0b71125 0x2dc6104cb5816e)))) (q (q (q (w 0x2de05b89229843 0x492491c3e90779 0x121a092c23901a2 0x1bda6b2c1230752) (w 0x2a5c6104d678256 0x59c01c8265014a 0x2dbc39f817905de 0x181457d473f8686)) (q (w 0x2d265a487de95f7 0xc126b4c0130e3d 0x193c19a4d6b826e 0x35b61a588cc866b) (w 0x35be009801d0e0d 0x4c00e80190e19 0x320e15c8c829ae3 0x35a600e80191ad1))) (q (q (w 0xdc2033c0670785 0x224a6b9c87d1126 0x743794d75867a 0x18346424d778026) (w 0xd3c44988ad11f2 0xd3e1a28caf054e 0xdec1ba835d1125 0xcfc4498a80990b)) (q (w 0x31a2540cc85067a 0x15646194c69958e 0x32be15b85d29867 0x35e600d80110e0d) (w 0x594126809f0e0d 0x35e40bc817502ce 0x30ce0de8c329af3 0x26ce0cc89b30615)))))) (q (q (q (q (q (w 0x1c426bdc0ad0189 0x35e207ac0f50202 0x9326bcc77f067e 0x5e40ba809b02ce) (w 0xd9c1264d7d867e 0x35d4617436986d2 0x98e131862a985f 0x35d64118c6b1041)) (q (w 0x35da6bfc2cd189d 0x646b74d778032 0x36061ae824c9adf 0x9322d0c5a10b85) (w 0x79250fc33f143e 0x30dc55a8d8384ee 0x361e0f88c5e9b0b 0x5d46b9c1671ae5))) (q (q (w 0x362e1b882ad1b13 0xdc420182b30149 0x35cc43e8d8902e2 0xd3e31f834e8807) (w 0x35ce3ef88b71059 0x2a02617cc2f1909 0x1941114d898c7e 0x30be31f8c2e9b1b)) (q (w 0x4bc0a94d8f8eb6 0x7c410b4d918106 0x8641b8815303d2 0x21f210bc3630262) (w 0x8661ba837b055a 0xd2419e889314c5 0x365631f8d938432 0xd3a6c0c3611b01)))) (q (q (q (w 0x843294d9796d2 0x4d409b87109b33 0x36762d286349b37 0x33221f4c3e90789) (w 0x33262f78c6b1166 0x367e27284e71ad1 0x35e60f681f31af1 0x9326d0c25905b9)) (q (w 0x16fa48ac369122a 0xd2c6a24da38b4a 0x369e39b8d889b4b 0x26826d4c3551941) (w 0x321664289ed054e 0x202a32ac1310ca9 0x15426d5c137026a 0x36be2ad8dad954a))) (q (q (w 0x153249ac9350781 0x1b640214db19166 0x4c43ad4db38a66 0x8c0158a909b6b) (w 0x36e612d83349b6f 0x34241154dbb84fe 0x200c14888b29a13 0x1794182855b10d6)) (q (w 0x32126dec5ed0616 0x156c4804dbf8c7a 0x370e0dc894e9b83 0x202a6e2c0790e5d) (w 0x100a6e3c12b025e 0x10661a1885b0832 0x216e226844f0fe1 0xef26e4c4e70fe1))))) (q (q (q (q (w 0x2045714dcb87d6 0x37362c9824c95c7 0x2e726e7c12b0e0d 0x4ac3b34b9d8106) (w 0x28d43114dd18dea 0xaa41124a35900e 0x19044804dd383da 0x368a6ebc55b1bab)) (q (w 0x16946624dd995ae 0x365a6edc63500e6 0x17ac25e4d97868a 0xb1c0db824c897b) (w 0x24ec6eec2e905de 0xabe1578ae29bbf 0x1c7a571c5811a15 0xa5c44c4d0b8256))) (q (q (w 0x370631e8dc09bc3 0x33126f1ca0f0e35 0x4ac37c4de5995a 0x37a6035814a9bcf) (w 0x1dcc6b3c12f1acd 0x37b62cd80949bd7 0x373a6f7c1f11b5d 0x27541c44dcf825e)) (q (w 0x37ce0e782fa9be3 0x37d609a81370ded 0x5ee6c5817b02e9 0x17ea6c5c3a71369) (w 0xdb42a04df78aba 0x17b46f7436d9126 0x37be096830a8a83 0x7326fcc55d0bed)))) (q (q (q (w 0x17ac6d74dfb99ba 0x37f62ae85fc9b5f 0x20e26ffcde10e39 0xe846f64e01992a) (w 0x22a645481b29bdb 0x380e31f84db1055 0x5e2702c2b312a1 0x95c3dc4e07865e)) (q (w 0xf0a705c3131c13 0x22cc5e04e0d888a 0x141e24885069c1f 0xbfa708c87d06e9) (w 0x69c4344e1396ae 0x35866b0848290d3 0xdd4142c2851159 0x385e2ab88cc9c2b))) (q (q (w 0x141270cc4390789 0x27b270dc425083a 0x4546724e159c2a 0x17b43f14ce5890a) (w 0x28e2480c5f71202 0xd8c3b24e1d888a 0x38561a58e149c3f 0x24a2710c1a90a39)) (q (w 0x279c5ba4e2380f6 0x245e0c3891693cf 0xac430684011159 0x10061bb8a970556) (w 0x1dba196c1870659 0x283c3b34e259b4a 0x354a713c7910e4a 0x38a642782110d0e)))))))))) (q (q (q (q (q (q (w 0x286c1bc833d152d 0x59442f4e2b86c6 0xb8c3ba87809c5b 0x38be058824c8eeb) (w 0x1dc250cc34b1431 0xe3c5484e319a8a 0x14ac6a8852e9c67 0x38d61658c5e9aa3)) (q (w 0x230646088930455 0xc1414b81cf0415 0x4c4141420b86e2 0x36c66d885509c6f) (w 0x7c43be8d8118bd 0x1df46c04e39858a 0x208461787668efb 0x35761b18d5c9c77))) (q (q (w 0xdd2601c4e71805 0x38f61a281c31b02 0x1fc2663c5ef198d 0x5d40bc81690146) (w 0x6360c6824c8147 0x38fe5a1825d0a59 0x5c26f6c1cf1bd9 0x17fc709426d84da)) (q (w 0xda438b4e138bba 0x390e09881589c83 0x6326e6c60d1b99 0x636314859306d2) (w 0xda62c884d10c45 0x134631185dd1685 0x1f8a722c86905b9 0x391e2cd859d1782)))) (q (q (q (w 0x18aa034c0690299 0x373619f86271b9a 0x15342a581f912d5 0x98c4a74e498b66) (w 0x32d45ac42638b26 0x2d660988764929f 0xb7265ac09d080d 0x4044a44e4b8342)) (q (w 0x2c41498cec9293 0xb1453a40b1816a 0x339e1628ce699db 0x16326e7c1311b9d) (w 0xb046af458d84aa 0x26ce0cd89b29abf 0x353a6eecb691bb9 0x15a45714385870a))) (q (q (w 0x32662b48c9895c7 0x2c26a7c7911c75 0x77c47840b1851a 0x23c62f08cf2851b) (w 0x2d2a679c0071b09 0x6a44434d8586ae 0x35561d48d54910f 0x35e26a0c3811a81)) (q (w 0xdfc6ac4d7983e2 0x2fa40068b8486ff 0x18a42f384770a52 0xbbc26782e90bc2) (w 0xe7a5c2c3510222 0xff42fe852317ca 0x188c24585d908e2 0x18ec4df85d50986))))) (q (q (q (q (w 0x1e3e3c787a28c47 0xe123d1c4591abd 0xe046aa43858ada 0x2fa65908d408703) (w 0xdfa0c6c33f0319 0x40c39f437f9556 0x350620e854a8e7f 0x355621d807519ad)) (q (w 0x356630584bb1469 0x357e2ea85e1061d 0x16fa6e4c4e51b91 0x7e41c54e3b84b6) (w 0xef46aa83c09c9b 0x1ffe32887fe9aab 0x2a7a727c1a705c1 0x11342824a9f86a2))) (q (q (w 0x394e6e485049ca3 0x140a72ac0b503f5 0xc2225dc4bb09ca 0x18e22ebc5d70bca) (w 0x166c1878e5786aa 0x4542a880950bca 0x17bc46d84850742 0x17743134e5989b6)) (q (w 0x33261488cc89cb7 0x1632685c12f1a15 0x6a43ba458d8576 0x3f423089868eeb) (w 0x17bc18781f90de6 0x47424249879772 0x397e31d85f49cbb 0x2f32403c60b100d)))) (q (q (q (w 0x11342804e618bbe 0x3f423088b09cc7 0x216473083529ccb 0x133c3ba43538b9e) (w 0x254c0c3863d1c4e 0x1d6c715871a9c4f 0x18f403e814f030e 0x389e713877b0f82)) (q (w 0x188c3c684cf1c29 0x1b7c4038d6e9c2b 0x122c26185090012 0x184c43d8e150fbe) (w 0x38ac38c48079c4e 0x53c3ac80791adf 0x35bc3ac4e158eee 0x188c3d88e15030e))) (q (q (w 0x35be3bb87a90c7a 0x39245c08e3f157d 0x144411e85930136 0x201c2ab82d0957f) (w 0x369439948079ade 0x301e2678c069adf 0x201c39e863d1add 0x1d444a987bc900f)) (q (w 0xddc306884a9adf 0xd8c267834b0c4e 0x1d446b781870ee2 0xb842bc83529adf) (w 0x20dc0d484930f02 0xd4e1a584cf09da 0xe744bb803d08f1 0x7e455f854c807b)))))) (q (q (w 0xf46d5880b0e2e 0x399428884cf0bde 0x2afe2918470807b 0x357c18786290bce) (w 0xed46d5880b03f2 0xd4c2498e65007a 0x1dc41b184cf0696 0x380c42889110e5e)) (q (w 0x1d443ea84ed1ade 0x201c3f585ef0f7a 0xd4e3ba8836807b 0x35be1bb82ab1159) (w 0xda58696 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(4,1153045214430691535),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(27,120958896783493),(30,42041521049025602651962227180576358420),(31,118760477499525),(35,43985162919943),(46,118758464233607),(49,59847953106111429574983815),(51,43985162870791),(52,184665178586136583),(73,92369178460297),(74,1071984270166769830),(81,614084758006532751171282698360),(88,9076838540035581272207),(91,1040433780048076967),(113,391851654649405465),(115,623996137076612135549507199131),(121,2435204416456364179460),(122,1008890439170834528),(146,1992356458997481521156),(157,454892702644117542),(158,92919001432197),(174,26391030841361),(189,66497856815773727539257492),(198,626473226191728011716364353695),(199,8781695141208258961583),(200,8523251546599468048471),(201,119989097627488584571437060),(202,9445872500154570481852),(217,10773348923201055662084),(218,88255274414892394825711620),(228,810742502202318980),(229,1026915284316102788),(230,1026919682631049348),(241,10846928735012546469894),(242,10847144907794660253702),(243,10847144912193109417990),(253,819750800968704134),(254,1035923583082487942),(257,56630687752199),(261,57430913231707798522593288),(265,62129319895102),(267,6936800023366004318356),(268,1153024870042583199),(271,51683154124870),(272,55531914371117),(276,549493036447842323),(278,9298226493818341236872),(279,436896998047211552),(281,118761349750877),(284,548888),(285,1806001728584532012),(289,990900232534524037),(292,56631157776446),(293,1026924081684324520),(294,102266259734690),(305,77380587552798587014054061),(310,1067456477390913684),(316,30239925592079),(318,1139548159443697773),(321,140749770711190),(322,77380587498734498214191266),(325,1107986125795221654),(326,56628540219439),(333,831924723608170158329017245737),(338,33853833920188962826453008),(343,779215654939140231),(353,14905252968024146075666),(360,139104932921575),(370,222108194734179),(383,9187550532977523703905),(384,218259904036963),(385,130306959974522),(386,104465886920854),(390,121503618965591),(396,4612172457768168833068),(400,8117549264022321381516),(402,8560320698774741164228),(404,105015844151461),(406,436871705521192977),(410,3910984495093021786156),(415,139100905914530),(423,1139534412930949282),(425,5192923331156519553212107949678612),(436,1153060609606852813),(437,563012082741321776),(438,77682560532580239504883874),(446,80273342496835),(447,123314603001751481291939888),(448,262470492369517728868474404903),(450,3689794720588882346055),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(459,1459221259950268420),(463,125358017388676),(472,12027736550504854511622),(474,125908847100037),(487,15053020595190753755202),(489,923326993851793540),(491,3800484172986658979881),(492,932334193106534532),(494,14647106646730057334788),(495,986377388634980484),(496,2150190453584401461496005454520324),(497,119860593524899),(500,51132458631176),(509,1153060606586691772),(512,77380587534762745477218449),(513,56825859963046335435931780),(517,62129655373895),(522,4058707082415199346758),(524,815244452159545492),(525,7584014415),(549,2271892347914856037619194541916176),(558,1751949738842415122),(561,454892702174330905),(589,441403896880578610),(590,32040076413527476763377691),(593,423388948615282714),(595,123160269275291),(596,9224385468831423414426),(605,9445872500154771898527),(606,136904701575337),(611,224307217989731),(616,5192923327529889708908190853595304),(620,436896998114320454),(643,9445854485756463677593),(647,213861857525859),(659,454892702644117521),(672,9187519004478375534726),(674,423386199232012307),(676,92365487071272),(679,68726255394893),(681,454893802491289620),(687,463926292795285545),(691,7969709596305851031687),(695,7181320242),(696,56631426015279),(697,100615984570391),(698,12148146239),(699,9076653868809680478247),(709,13429734148748914294828),(710,307042983687456028572718080046),(711,307042076661112988414421516332),(715,1067478470777864340),(716,138554371571884),(719,62129319985231),(720,508963388110798895),(726,13503521126143398363182),(728,16040902862),(729,16040706222),(731,68726725271643),(736,4169450593401734242312),(747,124807321936022),(762,1153058410315186401),(776,138555311210682),(783,68726725247036),(784,563000534513369133),(785,16980582625),(786,43985028849689),(790,122105677245192745599516722),(791,1010189298707611369461237751830),(802,1751936540138848260),(803,463901000940683289),(804,1769950938648330244),(805,1787965337157812228),(806,140750106255527),(807,1751958533056086060),(808,1823994134176776196),(809,1842008532686258180),(810,74355690229871275607793812),(813,3252501),(815,3186967),(817,3252503),(818,25994340335139282386731012),(819,3219739),(821,3318043),(826,3318049),(827,262472305868936625203332784144),(829,3219749),(830,3252517),(832,3350821),(833,3186983),(835,3252519),(836,3285287),(838,3350823),(839,1769972931565568044),(840,14646976032994075500562),(841,1783483730447679532),(842,14352044320389790793794),(843,1819512527466643500),(844,1842030525603495980),(849,3350833),(850,14499618272979467206722),(851,14794766178158820032578),(853,307041169708493862060008505410),(854,1801508024763236396),(856,3187007),(860,3350847),(861,67627347927078),(863,3219781),(864,3252549),(865,3318085),(867,3187015),(869,3252551),(870,3318087),(872,14942340130748496445506),(873,56631157776422),(874,14610298737421724516418),(875,216060880781411),(876,16913375373),(877,1040432131183337631),(879,1153060607324987597),(880,3219805),(882,3318109),(884,20771337619641134942900394858547036164),(885,4612127422323664330802),(887,283753167957860360),(888,80273342496875),(889,756685010740740136),(890,1026900988382969956),(891,1134987379439861884),(892,80273342496880),(893,80273342496854),(898,14610325770565971460142),(899,819735405523927094),(902,1035908187637710950),(903,684627416702812184),(904,1008886589873487968),(907,1040435979809554582),(911,810728206269186100),(917,103912238358629),(922,136904768684215),(927,990904080355549337),(928,105015575674934),(934,262474118076930293647676858374),(938,1139534413065109649),(944,86871217586308),(950,62129319952422),(954,77380587498685011130130452),(956,68726255132717),(958,9334912789443322912930),(960,486444288650321940),(962,1031448572636463213),(963,463926291520200745),(965,77380587539282837779161236),(967,17181941941),(969,140754468946108),(971,633901773933497792719784026260),(973,69218973049173059629457468),(974,138003474841748),(977,391843405895991315),(982,454900949786730537),(988,4575269945379467411500),(994,2150098844208105591415719610859524),(1000,508950742452011053),(1004,1491011),(1005,2150098844208105591415721020260358),(1011,391835709247488007),(1016,1117012568181407864),(1018,7268841412844082880644),(1020,9150409303414520447096),(1022,26391030824977),(1023,2150098844510521513756265575137284),(1024,8560329705973257527462),(1025,8560329705973257527465),(1027,626472924033879932120999575572),(1029,1116972980930379896),(1031,9445872501804441993364),(1036,1012666085185398941849200246788),(1043,8389255239),(1049,62125561405457),(1054,990910675210543237),(1059,68725315878991),(1061,1116994974048518160),(1063,88859811120683203371794438),(1067,56631157776466),(1068,139105000063164),(1069,9150598490336890331256),(1070,8389378110),(1071,95118830026900),(1072,6308913214),(1073,108313439240333),(1074,12148162708),(1075,56631157776406),(1076,2150098843603716500108249126813702),(1077,1071984270166614182),(1078,67077793439806),(1079,67624126308374),(1080,51682885394454),(1081,138003475005588),(1082,32989040254996),(1083,34088551882774),(1084,84122774044758),(1085,141303955292256),(1086,105014904504479),(1087,60480052568134),(1088,12950091770787864870978),(1089,977373488384573480),(1090,8389509214),(1091,463926290647785513),(1092,60479448473622),(1093,60479448473670),(1094,8389509182),(1095,135802303979668),(1096,9335115471767988977758),(1097,102266461036706),(1098,30240126828564),(1099,30240126607365),(1100,62129319575569),(1101,262470492037476332793191841836),(1102,140754200232119),(1103,12617949331),(1104,84122572750871),(1105,1153060609606779061),(1106,120958427021460),(1107,100616656642183),(1108,262473513614020486333089488900),(1109,55529901023268),(1110,77380587498732848208527522),(1111,62129319952446),(1112,139102718148756),(1113,16040648878),(1114,8781695141206178586793),(1115,139100503318676),(1116,855784546259771542),(1117,16980041909),(1118,62129655570512),(1119,563012082741321825),(1120,1044937379474096264),(1121,120960775135253),(1122,6510305342),(1123,6308741171),(1124,8560329678483520290951),(1125,1044934630963486856),(1126,9445872501804106219668),(1127,391851654179504153),(1128,8389361724),(1129,8389492796),(1130,12617900199),(1131,118757524570245),(1132,8265037665812002029710),(1133,53332153090118),(1134,136905708339353),(1135,2271904730338006202848682145497134),(1136,47833319546887),(1137,9298203974172413624516),(1138,563003286044147789),(1139,9298203974172413624453),(1140,32989040255012),(1141,563012082606768164),(1142,103912238432364),(1143,9224371956933029675167),(1144,138000991436894),(1145,34088551882790),(1146,9224412492627606724791),(1147,105015642619928),(1148,125906632220841),(1149,8389492828),(1150,62128917299292),(1151,486444289657053225),(1152,1153058409374597174),(1153,62128917282848),(1154,423386198426705945),(1155,436896997308817433),(1156,2535581007852477025574502607208514),(1157,43985163067417),(1158,140749300842655),(1159,100616454529047),(1160,508960090515251217),(1161,139104933036185),(1162,67102135280663800927477910),(1163,436871705521209361),(1164,10603995231),(1165,38487470710809),(1166,563017029805252677),(1167,103366375415972),(1168,238708374114467845),(1169,51132458647620),(1170,810716659719118900),(1171,12818792558),(1172,62128917102600),(1173,508960088904769561),(1174,990895284665180300),(1175,104466222489745),(1176,454892702174330888),(1177,1031427681043259565),(1178,8560320698771720159240),(1179,7584096323),(1180,563009333827764284),(1181,103915996954786),(1182,1130506872711053460),(1183,68726724984891),(1184,103366375415941),(1185,99517749108884),(1186,139104933036264),(1187,1126035161940942995),(1188,990895282383364229),(1189,756683904920002569),(1190,92368640614409),(1191,8302016714654820188293),(1192,103366375375007),(1193,22542136057876),(1194,990912327162519700),(1195,60480388161616),(1196,12751183921),(1197,391858252256043033),(1198,609126650398519927660924878935),(1199,563017031214735452),(1200,68727060865116),(1201,247715573369208839),(1202,1765445692438265902),(1203,563003285842878496),(1204,819716710671261719),(1205,13826056326),(1206,30240126844950),(1207,118761349423125),(1208,8117513229723180253192),(1209,62128917299232),(1210,936845491127328910),(1211,1044961022799282309),(1212,47833453846550),(1213,12752167088),(1214,22542136057878),(1215,12617908287),(1216,13826056359),(1217,990895282786042003),(1218,68725651243059),(1219,571985728878587445970209898536),(1220,3468379743010139938841),(1221,53332488675408),(1222,12282224787),(1223,100615985479827),(1224,131400028921943),(1225,121504424476780),(1226,1108009767241474203),(1227,563017031214342189),(1228,84122707066889),(1229,1652879341253935148),(1230,113260906021007),(1231,99517749117090),(1232,12685000866),(1233,67077793366063),(1234,1044961022799618212),(1235,120960775782469),(1236,1044961022799282285),(1237,9187334333253817720985),(1238,59380406312996),(1239,1035926876180766772),(1240,26391030841369),(1241,1107986124587122840),(1242,495452589698629654),(1243,1153025970359517329),(1244,33551491928950896100589612),(1245,62127104729096),(1246,67077793439838),(1247,140754200477921),(1248,16712122593),(1249,1121523316177813670),(1250,563009333827960868),(1251,454892702778163205),(1252,103915996954748),(1253,16980476129),(1254,239579557974491261841817465982200379195436),(1255,62129319895078),(1256,60480052568102),(1257,860287595929944118),(1258,1107994922022486151),(1259,508966136889974829),(1260,12148162713),(1261,14647138180723541983236),(1262,56630419439654),(1263,609136625549358419928757354630),(1264,495452588557656105),(1265,508963387439767593),(1266,486445391383273513),(1267,609138741206458775315741474950),(1268,972877037260972165),(1269,843843),(1270,140749770719394),(1271,62129655570480),(1272,1153045214564933848),(1273,563017031214735420),(1274,9076870067985174544455),(1275,140754200363191),(1276,51132458410009),(1277,563012082606833700),(1278,1107986125593821207),(1279,118757524684933),(1280,118760410349661),(1281,136904701681880),(1282,8264857501485405077600),(1283,62126970511368),(1284,62126970707985),(1285,1153056756819443887),(1286,1153021021282099345),(1287,140748361293969),(1288,71937838568131166416920721),(1289,9076843046387409543207),(1290,463901001544704022),(1291,4612194981816908029993),(1292,140754468946145),(1293,1153024870982107281),(1294,9224227824150620029087),(1295,76472675441738631538270356),(1296,7517036615),(1297,56630687973398),(1298,9076843046387410083975),(1299,1139547607070425236),(1300,8191210148874180280455),(1301,855771350442295391),(1302,118759873749145),(1303,68727060881502),(1304,124807187701924),(1305,108307264380953),(1306,77380587633862830483800280),(1307,8449626707038779580580),(1308,43985028849681),(1309,126455917699124),(1310,855786744209129614),(1311,1040432131183132807),(1312,60480052453414),(1313,2150158273491163044394182490865668),(1314,1108016912255041711),(1315,1040435979809603759),(1316,1040435979809628310),(1317,100615380787239),(1318,999899734335545494),(1319,56631627399206),(1320,4095641109555126394930),(1321,9335043396576530505822),(1322,684626311486185496),(1323,56630687858696),(1324,71939277558301698171330705),(1325,136904298922167),(1326,1134986279256465449),(1327,1035907085977919529),(1328,1026899886588960809),(1329,1153018273174143135),(1330,1139534415280095380),(1331,972892978166177925),(1332,972892978501812357),(1333,135804182798469),(1334,100616455315606),(1335,972878135497531540),(1336,815249949449183366),(1337,125355601207437),(1338,99517749076101),(1339,950367834143244420),(1340,62129655119889),(1341,463904850171043881),(1342,508929300297359377),(1343,454896551270432809),(1344,1153060605110067362),(1345,454892702778335252),(1346,8117233976859939176518),(1347,4612194980714644938793),(1348,103915861745684),(1349,103366241173637),(1350,9445872501801488810146),(1351,1026941673937477800),(1352,62128917086216),(1353,9445872512250003554485),(1354,140754200363161),(1355,102266460979345),(1356,14647012062339038109700),(1357,123314603042287727034376258),(1358,1139540462862303411),(1359,76472970796814341955027089),(1360,508967237811044429),(1361,22541666271252),(1362,74357498236005667568926854),(1363,17613609726801645310645872814238875652),(1364,8412530502476195242009),(1365,7584178224),(1366,1135043460573151420),(1367,26391030824985),(1368,62129319895062),(1369,1107986125593763990),(1370,47832917008403),(1371,34088551653395),(1372,12819292246),(1373,4501460462632102674469),(1374,45633893752854),(1375,8744806155560351891666),(1376,8191210140077483237511),(1377,563012082607079492),(1378,62128782958640),(1379,56631425687559),(1380,1026918033095172228),(1381,37480611536681379444654146),(1382,37480611545690227966836802),(1383,120960776290485),(1384,139102718148789),(1385,62129320009798),(1386,4169419068205819101221),(1387,8187682863),(1388,76472675504756587238244432),(1389,3691388975),(1390,247725470047715335),(1391,130299712094288),(1392,1432212305697226798),(1393,309519165997544756919495245870),(1394,7584178256),(1395,391843406902665236),(1396,138553766846531),(1397,1135043460573134897),(1398,16912310332),(1399,68727060865084),(1400,360325356873654309),(1401,15089828501747556081668),(1402,1026941675413602445),(1403,1026941675413930165),(1404,8389484636),(1405,563003834994483255),(1406,68725651243067),(1407,1026941673467609241),(1408,6308634671),(1409,81915763957768),(1410,307042983687519092713074475057),(1411,486444287844851717),(1412,53331481591816),(1413,103366375415956),(1414,548905),(1415,7181475876),(1416,11252991316006586122306),(1417,247725470584791078),(1418,47833453633555),(1419,59380540940324),(1420,454917440850272261),(1421,139100503318692),(1422,55531578957860),(1423,9445872497403442266260),(1424,876638),(1425,56630687506451),(1426,6308741179),(1427,12148048020),(1428,67076719501344),(1429,563017030409003053),(1430,53331616120840),(1431,2435204417556077133828),(1432,108312969494662),(1433,33539064520742),(1434,22542538678277),(1435,123314344747334449559617602),(1436,1026940575633997924),(1437,454889953395154949),(1438,2029367050631890780169),(1439,9297974246605583335548),(1440,90712930852872),(1441,71335183677961894102401192),(1442,120960373522613),(1443,12818792542),(1444,1008905832266203190),(1445,7382483003),(1446,4575269945379467436078),(1447,2271899778577775274351287710793772),(1448,15053047628335000698926),(1449,119860593524822),(1450,1499317),(1451,16040018014),(1452,1008906932113825888),(1453,9298289542015040790696),(1454,1026939476390346884),(1455,4827785482278566801817606686490711),(1456,14942340134597927993410),(1457,14610298741271156064322),(1458,563012082606932016),(1459,53332622385169),(1460,12617949347),(1461,14462706768234515324934),(1462,4501446951832817950743),(1463,1482915),(1464,486444291670548557),(1465,68726725247067),(1466,609136625549358428175966994566),(1467,126454441320559),(1468,508966138433806377),(1469,990904630581035153),(1470,7674638264415529607308),(1471,6493970066010503446663),(1472,16040730798),(1473,68726255534157),(1474,2072757),(1475,463901001544548359),(1476,144296838723706290810476723457673614475268),(1477,118757524660360),(1478,655427),(1479,138555311210687),(1480,62129789829217),(1481,1139547610023387289),(1482,563012083211083824),(1483,7268773850052505419816),(1484,139104933036248),(1485,508966138030718993),(1486,972870438916137095),(1487,972864940955279495),(1488,1432213407289286710),(1489,118757524668551),(1490,128106796458149),(1491,8412530547011920011396),(1492,9335178522162772713645),(1493,104466222522513),(1494,4169428084752600719385),(1495,6751972253422200602687),(1496,824227458198544471),(1497,61661563169435711748235396),(1498,84122707042437),(1499,1121526065091354820),(1500,6752265023136403062824),(1501,9187519006128649724039),(1502,74357424264358147099312296),(1503,855787295776981137),(1504,1121527164602982497),(1505,423386199232012313),(1506,140754200355045),(1507,62128715882575),(1508,2150168177918503742550628370685956),(1509,1153024871183433873),(1510,120960776290373),(1511,105015642751016),(1512,62126970576913),(1513,1153060608667295932),(1514,8191210153272226791559),(1515,62127104794641),(1516,125906229543045),(1517,563012082338471968),(1518,60480052543575),(1519,999903581552459799),(1520,68726054076466),(1521,1121520017173348568),(1522,120960776290437),(1523,62129319977008),(1524,1837520330114523198),(1525,548872),(1526,60480052568151),(1527,1121520017173348505),(1528,391843405828882440),(1529,8389156914),(1530,1031427680908943508),(1531,6510272579),(1532,1013431976714764369),(1533,68727060881470),(1534,5839020054),(1535,139104798572697),(1536,8191295734861366812822),(1537,77379554463060768196911254),(1538,70126147096801536703266948),(1539,17181941996),(1540,8744788136213368578196),(1541,1121520012542263444),(1542,761192459732680849),(1543,1153058409308528856),(1544,118761350340756),(1545,16040730801),(1546,136904768757913),(1547,1013428677173084308),(1548,74357498236005669179801735),(1549,17593863946257),(1550,8560081976655523029127),(1551,62128917241888),(1552,846773498512949407),(1553,120960775782547),(1554,74357719601440902301950087),(1555,423386199231766547),(1556,1139534415682830552),(1557,139103322226904),(1558,62129185644621),(1559,9335065911829848146079),(1560,123709555359892),(1561,1040457421158785193),(1562,1139548159779504309),(1563,47832447107091),(1564,6308945987),(1565,15033098307),(1566,846761402274291845),(1567,423386197419933721),(1568,91812442480648),(1569,1031424932129874068),(1570,441404995788070962),(1571,140754200477849),(1572,136905708282072),(1573,1108001519562055830),(1574,1139534415280095428),(1575,1040432131183288470),(1576,99517749035161),(1577,262474118076966323544475885574),(1578,423386197419933718),(1579,990904628299333777),(1580,1013422626436186257),(1581,16040706225),(1582,12148088985),(1583,1040435979809603750),(1584,62128917282903),(1585,170161456337575601869779096912309474443270),(1586,262470492037476332793527459884),(1587,14496768150),(1588,88859848212345678522023959),(1589,1040457421293019305),(1590,563017031214538822),(1591,8412706208290927378564),(1592,3579091732649788776471),(1593,12282405028),(1594,981897982155882520),(1595,423386197889835030),(1596,423386197889835033),(1597,792726454291046533),(1598,262470492369517728866528059396),(1599,563017029805056045),(1600,2150175605558518084890695901233196),(1601,391858251249393671),(1602,140749770662050),(1603,436896997979660305),(1604,123705326993544),(1605,140750240579633),(1606,1026939474309972100),(1607,563012082741289047),(1608,1121511769090990233),(1609,59928753053766),(1610,62129320009815),(1611,121502545199184),(1612,279807395833728110513388732462),(1613,508963388580618281),(1614,563012082607030308),(1615,262470492332655769768214151186),(1616,12752224305),(1617,67077592064087),(1618,68726859505751),(1619,972870438513442949),(1620,123705327009940),(1621,53332421533776),(1622,62127776063527),(1623,98414478770258),(1624,7382720599),(1625,262472003526792244406432153644),(1626,8707854109071898083473),(1627,124809335308436),(1628,53332622811168),(1629,1121522215793647785),(1630,136903760986136),(1631,1121523865060425782),(1632,15435948111),(1633,136903761199128),(1634,252559716987521837668862312452),(1635,8781695141205171814550),(1636,8818584124653988929705),(1637,6494015113553259995281),(1638,1319590975911280644),(1639,2028404386586195586886435954900998),(1640,62129789739056),(1641,60479649800254),(1642,1008926177124515936),(1643,262470492037476332790507159556),(1644,495452587550883862),(1645,56628540252207),(1646,1044931881915957381),(1647,130306893258900),(1648,32040076413534073967444034),(1649,67077793480783),(1650,6752017294366746533970),(1651,1031424932129742981),(1652,9076870067985173766183),(1653,391847256133091353),(1654,100617462030469),(1655,62129655357488),(1656,391847256133115929),(1657,10847144930335655264275),(1658,454892702644117512),(1659,860235361274994713),(1660,2150098843603716468584700197396484),(1661,1071983720276615337),(1662,68725987008574),(1663,26391030702085),(1664,563003286044237904),(1665,59847953106113079178043527),(1666,16980590828),(1667,97314363261025),(1668,8560217101137689780390),(1669,6641544022998964535348),(1670,118478493701241618152095750),(1671,17614096554156082120614521895129235460),(1672,216195324652494865),(1673,499951789131743254),(1674,123705326895237),(1675,68723436593188),(1676,14647174208971610841094),(1677,34088820334630),(1678,391843405828882449),(1679,67077122302031),(1680,30225949706249592599789572),(1681,2150170652891555898194179481714692),(1682,6107619398),(1683,6912958551),(1684,119988322814685248619708420),(1685,15053097165180512075842),(1686,68726724976693),(1687,222657547345936),(1688,32040076255883895471611920),(1689,20771378196846996932004104412875571244),(1690,123709152591893),(1691,14610330274165867102252),(1692,62129789599789),(1693,2150158270771006118243477641109550),(1694,55530706542662),(1695,563017031214809165),(1696,74357719601440902302277839),(1697,490917101146767368),(1698,140750106321055),(1699,6308716599),(1700,9334737129807878193176),(1701,6308732987),(1702,262474119626695511910847709250),(1703,9335079422628729749600),(1704,626467786025566774630070681732),(1705,14610330271413866733609),(1706,18777495598732707489532599266479063046),(1707,1035923583082487951),(1708,9445872501804442018008),(1709,307042076661112988413951754284),(1710,135252212474015),(1711,1130507972356915350),(1712,31133049957879182753439785),(1713,8264880003536931700788),(1714,47834259185671),(1715,9297875169613139968124),(1716,981897982156111924),(1717,855784545655709831),(1718,1153060608130384020),(1719,77380587498733948458254481),(1720,1035947774888738918),(1721,8264956577926615924790),(1722,67707151633324070153257056),(1723,981897982156013608),(1724,626467483461813756522916905014),(1725,6494042131301458346120),(1726,76472675441733133778714769),(1727,1040432130579153043),(1728,105015642783906),(1729,10847144917140509089798),(1730,7382458423),(1731,1040435979809603753),(1732,1139534413065167010),(1733,60480052453398),(1734,792726454291169289),(1735,76472859949716163796418612),(1736,761195758468890759),(1737,1153060604170485919),(1738,1139534412125585567),(1739,139103321890985),(1740,1842045369547112454),(1741,8264965591174996852832),(1742,67077793103919),(1743,8302039248048468779060),(1744,490925348289396781),(1745,62129655119919),(1746,9445872497404046229649),(1747,9335065911829848064024),(1748,12616982577),(1749,9150409306713055330424),(1750,9076843046387410321542),(1751,9187519004477435986054),(1752,9076843046387410387110),(1753,623991905946860888497117528197),(1754,824257698124193844),(1755,62128916701189),(1756,4021867623168180912174),(1757,33551713361930227492012084),(1758,9187518980837935988886),(1759,1139547607204700322),(1760,139104932913321),(1761,9335097462319832473769),(1762,1116971880478351369),(1763,9150301217023463555192),(1764,9150598493085333971064),(1765,59928551669828),(1766,9445872502353861918882),(1767,716156463525953590),(1768,8412404431376664789092),(1769,8560329677933764706449),(1770,136904768807137),(1771,136904701649065),(1772,67077793480751),(1773,166076572471827638504313747347115205533702),(1774,846776247426293908),(1775,815247201408401556),(1776,97314363203601),(1777,9445543702743329701904),(1778,2292164849161604518157858751168516),(1779,5866753749204746666096),(1780,13745371906055),(1781,1134991228871409788),(1782,1044962114592628775),(1783,9076622340864584392851),(1784,74356280534697629862477956),(1785,91812912316438),(1786,9297983259302731743356),(1787,1121531562515169449),(1788,1153058410315161769),(1789,574473093641755076055350427813),(1790,1153058409174204585),(1791,6715412059136742711350),(1792,9298185902041959555159),(1793,9482766000939929952343),(1794,846777346602295441),(1795,120956212314173),(1796,4575269945379467411493),(1797,4575269946479180365861),(1798,53331011706888),(1799,9187519006128716759137),(1800,1153024870243909791),(1801,9261387048868261929054),(1803,633901773859733340472544297108),(1804,53331481886728),(1805,1153045214430617799),(1806,53330877685777),(1807,123158121603168),(1808,486444291670319145),(1809,508960088904769553),(1810,140754468397168),(1812,2292174759330715724226834555011078),(1814,779213455915909267),(1815,6862963503626974257287),(1816,1153057856666656888),(1817,108309479432200),(1818,1040435980078080166),(1819,1153022121666142361),(1820,9335092933428417732770),(1821,508967235126427693),(1822,77380587539262496344154274),(1824,8523220015354494574742),(1825,972878135497531528),(1826,17613609731754312494234035557071208454),(1827,75264081699513687138377782),(1829,270245118056177705),(1830,69823251432994492172615812),(1831,238718270792957957),(1832,9445746397716005118097),(1833,633900261816956547207403921528),(1834,62568626536596447358476422),(1835,12818694238),(1836,70126220757660543729983570),(1837,1153060608063275196),(1838,423386199231766535),(1839,1139547611433074913),(1841,8302034753247350743185),(1842,16980312211)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677677,get4 s2677677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x394c2aa841d0fe1 0x16440fa82890c16 0x272c6e683770c4e 0x1e843b883630696) (w 0x20ac31f84c30bde 0x130c3f583530a22 0x1ef401e882b0c7e 0x236a01ec8070faa)) (q (w 0x10cc1dc8bc908ae 0x53c65c84f700e6 0x1eac3db85490513 0x664185435392a6) (w 0x8bc27b48078336 0xb8c6a58e28845f 0x389e1f683969c2b 0xb82715cc611522))) (q (q (w 0x1542714ce290576 0x23642f38629157e 0x7e4054830f1abe 0x17bc28883b50df2) (w 0xadc1874abf931e 0x24c42bb82e09c7f 0x1cb455f88350352 0x39322bbc5ef0fa6)) (q (w 0x43c2f3830f0332 0x2a441c7847908e2 0x133c4c784930aee 0x61c2768115028a) (w 0xd2c1b185f10bde 0x15de551803d06a6 0x6a457986c51c55 0x136c0a28e15034e)))) (q (q (q (w 0x1dac3b78e159546 0x1f9c2bb875f0eb6 0x261a2bbc3530a6a 0x11e4238810f0bce) (w 0x110c24983c5071e 0xd8c26784ed028a 0x261e2f887bb0eb2 0x1ffe18980250ffd)) (q (w 0x218417082df0b4a 0x21c4444804b08b2 0x261c0a584850912 0x1edc3d385490f76) (w 0xd4c01e85770f56 0x1fa43f38e148aef 0x1f643d487c10fca 0xd4e29a83530aee))) (q (q (w 0xb7c6c081f51c7d 0x17bc1978349067e 0x261e0fa824c8aef 0x2244354827f0c9d) (w 0x15fc6a58337118e 0x1e0417182e10af2 0x390270ac6130352 0x7e46af88590b26)) (q (w 0x1cdc1b1898f0e1e 0x1d1c2498733076a 0x1d2c39c84ed1c2a 0x1cdc08a857709b6) (w 0x17c43a784cf0e76 0xf61a9873d007a 0x352c13f89db0d25 0x6840d3888910c2))))) (q (q (q (q (w 0x121443882e105be 0x1ce43a584db007a 0xf61a982390e76 0xd4e3ed83551b39) (w 0x1a0c4c7c1a7109d 0x1a0e337866d0c92 0x201e2f788071c81 0x38ae04c810f02f1)) (q (w 0x38fe27380af0309 0x32a720c9530f61 0x107e0578185083e 0x14d4341c6830315) (w 0x39263e487f30f62 0x189c45681f51abd 0x9bc0c64e4d86ee 0x73c3428d5f03ce))) (q (q (w 0x6a410786491042 0x20a471482a1034e 0x39040a28e49099e 0x45408c876506c6) (w 0x1f9c3c687f3104a 0xf43e485350f62 0x38a601e87b11546 0x189c72681991abd)) (q (w 0x66c0cc830e9c83 0x15de2f78e410aee 0x15e42c987810ecd 0x1d5c19f824d17a6) (w 0x15dc1b1836106ba 0x2a8c31f84c3022a 0xd8c1a58e409c93 0x18fc26181150eb6)))) (q (q (q (w 0x15da720ce491546 0x252a2bbc115179e 0x1ddc31f84c31ade 0x96412885c49297) (w 0xd8c1a5894a979f 0x1e9c2bb814b0eb2 0x38a431f84c31c82 0xdd4142837a8aef)) (q (w 0x18fc4a5c34b050b 0x1f7c720c4c31c53 0x15de01e85770efe 0x7d42d78e1b0aa9) (w 0x164c2c8824d18ea 0x183430587810e8e 0x2f4c72d86270af2 0x18fc2f787390e76))) (q (q (w 0xd2c3a284c30e6e 0xf601e85770e7a 0x36f22bbc55b13ed 0x17c4014c7583e2) (w 0x89a2a0c55b0a82 0x166c4444dbd98b6 0x7c42f789de9c37 0x130c08788cc93bf)) (q (w 0x393621d85bc9c93 0x88a2bbc63d0aed 0x124c23a80351662 0x179c165889318f6) (w 0x29b418381351b56 0x7c42f788a706c6 0x36242bb87710f42 0x1faa2bbc5770f42)))))) (q (q (q (q (q (w 0x15de01e85771b82 0x166c04a886b12b9 0x1724430863306aa 0x229e2f784db1cb2) (w 0x200c0cf84271b79 0xadc2f2886b05c2 0x304c04a495d83e2 0x134c1d082270a0a)) (q (w 0x52c438848700ca 0xfbc65942278ba2 0x231c6ce851f0a3a 0xb562e585cf05aa) (w 0x257428fca2513bd 0x200a4aec5ef0bca 0x33ea4efc38d0712 0xaec16a4b319992))) (q (q (w 0x128a16ac2e305c2 0x3932251c4df08ae 0x304e65883cf0afa 0x6c44e383951155) (w 0x1f142d28c129157 0xb8c15e81ad0ca6 0x30b436a4c7b85be 0x106c24289db08ae)) (q (w 0xe7a6dec4db1993 0x35744d94e4d87e6 0x209416a88289367 0xe8448c824f1aea) (w 0x121c1aa83631b02 0xcbc2e8887106e2 0x88c0cf82e305c2 0x2ff40328a8106da)))) (q (q (q (w 0x352c35642d58296 0x246416f824f0016 0x1d9415b8d811156 0x313c182875f0ece) (w 0x45408c811d14da 0x17bc29a861305aa 0x642005cd8903e2 0x2c3e4875b06c6)) (q (w 0x2e2ac81f11b12 0x1944ae89fd0295 0x17bc540836d0456 0x229c3e442d583e2) (w 0x2c6c481f105aa 0x2e01e85ef1366 0xb563bf8d950eb9 0x1ab63f287d91b79))) (q (q (w 0x2a441ad839117d1 0x31ec2d281451a96 0x106c609897318e2 0x1acc579844309b6) (w 0x47445581190c92 0xb543ef86ad114f 0x15643f487e11156 0x1c1a16ac7e50fb2)) (q (w 0x3f42cd86ad984a 0x17fc2cb810f0c6a 0x189c31583550baa 0x31ec19784011cb6) (w 0x18fc3f287d90fc2 0x10063f4877f0986 0xb8c05b819f044d 0x18fc197833d05be))))) (q (q (q (q (w 0x89c4e98376844f 0xacc20085111b86 0x106c03c80730e3a 0x130c31f82d500d6) (w 0x89e3f4814b0efe 0x166c2ea80fd0d59 0x396c3138e49119a 0x31ec579832f1826)) (q (w 0x1f943ec87e11156 0xcf63f4811d0986 0xd2c6e682a706ed 0x14446e1887d0efe) (w 0x18fc16a841b067a 0x89c3ae877f0986 0x9fc3ff42278fd2 0x218402582df05c2))) (q (q (w 0x1224438888908b2 0x1f640a584db090a 0x2894031433d8fca 0x14442ec81f300c7) (w 0xe843f084710e0e 0xf0c453838f1cca 0x17c42218a910926 0x1f7c16a87e50fb2)) (q (w 0x38ac267875d022a 0x51438e834b099e 0x89c3ef833d030e 0x1f7c26d82890fd2) (w 0x1f643e087e5044e 0x2e01e85770016 0x1214250866702c5 0xa2615d82de844f)))) (q (q (q (w 0xd542aa85e518bd 0x222443083a10b36 0xb562f784850912 0x7c46d3874509b6) (w 0x166c4fa8482867b 0x1cca200c63910c2 0x7c419e811514da 0x2e01e800b0e7a)) (q (w 0xbf455a8ddb17e1 0xbc43ec80e30752 0x1a1201ec11f10de 0x79422c87a3044e) (w 0x1ac0398313198a 0xbec5f8887504ee 0xbc43ec82b919e2 0x1dec6d24227823e))) (q (q (w 0xf43e9433d8c7e 0xf629a81ff044e 0x331219ec4c30679 0x315424284a188b2) (w 0xd6419e87c909b6 0x1e438d803d06aa 0x1f645f8806b00e6 0x7fc113811f05e2)) (q (w 0x222201ec5350016 0x241c62a833d9bda 0x225459e82268aef 0x1e9a333c11f0572) (w 0xf45f8866715ce 0x260a01ec00b0a6a 0xd64250466781fa 0x1f6463c8c55090a))))))) (q (q (q (q (q (q (w 0x15da250c11f05e2 0xa122bbc4db023e 0x1cec39b8875065e 0xf4005863f0986) (w 0x169465682808d5b 0x193c1ac827915b6 0x352c22183370d52 0x14424447a389b6)) (q (w 0x229e09182fb0fff 0x21d412b87a30e9d 0x184c3568745112a 0xf439d82b90e96) (w 0x98c268400b8016 0x109c00c896a807b 0x2dc1cc85510a9a 0x177c306860b08ee))) (q (q (w 0x98e2ac85110baa 0x17842ff8b5716bd 0x17fe2ff8b470bba 0x33ec1d0859b1115) (w 0x130c13146ad98d6 0x222e21d85c284c7 0x29422686251aed 0x164c28281790862)) (q (w 0xe1a4aec4c317a6 0xe641f18019003a 0xe445214983873a 0x2ff24e9c3c50786) (w 0x1c124fecbeb0286 0x122444489db0826 0x290e02f83048e0b 0x22c259ec06b0299)))) (q (q (q (w 0x26cc5404b478926 0x164c1314b5f8bde 0x98e4e58627119a 0x2d7c3ef834b099e) (w 0x11dc21d8a3296bf 0x276c22a84570daa 0x10ac2a54be9890a 0xe74291895d084a)) (q (w 0xfec24988cd1306 0x182c23b88b1071e 0x301c3138e5b0bbe 0x17bc5af834b099e) (w 0xd2c267828487f7 0x3ac1fd877f084b 0x192468643fb8016 0x189c2ef8b4692bb))) (q (q (w 0x12ac5f44b5f899e 0x25cc20d8c610282 0x2fae26d8b2101d6 0x13b4075834b16bd) (w 0x35ba1fdc00b07f6 0x5e466f88631b02 0x189c2ef84770696 0x30960bd8a6c96bf)) (q (w 0x31ee3c681f10eca 0xe8429181f900c5 0xe7c1c58d9b0e46 0xec42c8a090782) (w 0x177c2f1838f07fe 0x124c03e88b108f2 0x5e426785ef0f1a 0xd2c41487650cce))))) (q (q (q (q (w 0x133c63d87b1099e 0x2c07587df0696 0x3602031c3fb0c7e 0x26cc0c8885919be) (w 0xd2c26d81f10bfe 0xf122ffc5ef099e 0x25cc221838f028e 0x1eec075849308f2)) (q (w 0x2faa63dc4cf09b6 0x2fae26d80ef1872 0x165c6c08abf0edd 0x21642428cdf022a) (w 0x2d9c2ef84550e5a 0xd2c26d84931162 0x31ec5f5879f099e 0x17fe31f80eb0bfe))) (q (q (w 0x22c40a084550909 0x1fa4075849312e6 0x17fe26d863f0bfe 0xfb455fc6bd072d) (w 0x50431286451b7a 0x25cc2218c610752 0x2c8407680ef1256 0x17fc0314beb89b6)) (q (w 0x269a031c3fb0016 0xfee03e8a910926 0x1a22ffc1151495 0x47459e4069823a) (w 0x7c4612875a934f 0x133c1a5877b01d6 0x18fc5af89ca9497 0x1f224e5c4cf0696)))) (q (q (q (w 0x292c3d389cb07f6 0x2c07587d3099e 0x18e03187c10ef6 0x2224242827f10c1) (w 0x10c44b84a4b8e0a 0x2d1c31f84cb0a0a 0x14422a848909a6 0x7fc6628c830092)) (q (w 0x47c17d82f10fb2 0x12667883590572 0x160d481a10009 0x1c8a4b8c63f06e9) (w 0x8440b38077177e 0x21a4267829702ea 0x1e343b2837103ae 0xbc43ec87b1104a))) (q (q (w 0x2fac525407792e2 0x1dc26d88a70942 0xd541ab80490696 0x47c0758cf105f6) (w 0x3bc15c82f10fb2 0x18fc131407781da 0x241a131c4cf0696 0x47c62a84a100a2)) (q (w 0xaac6be497189b6 0x14d403b4b3d86e2 0x12825a3c00b00c6 0x128608f8c550ffe) (w 0x25c2131c0eb04c5 0x1f240ff85351b6e 0x3902131c7d304c6 0x133c59e47ff8ef6)))))) (q (q (q (q (q (w 0x31e438d83550696 0x47c07584db122e 0x1f224b8c75b0ef6 0x98c3d389710ffe) (w 0x18e0058063168e 0x303c40742639b82 0x10923ffc63b0916 0x10963ff863d0f1a)) (q (w 0xcfc1b984cf1159 0x17ac4d982d503ea 0x121443083550c7a 0x133c5f4437389b6) (w 0x2c845fb83730f52 0x136c44484890826 0x218413f8705084a 0x136c29a84851112))) (q (q (w 0x1fa21b9c42517ee 0xdcc0a08c1f1c4a 0x3ac212863d01de 0x98e131800b00c6) (w 0x337c43e8d6f10c5 0xd2c3c6876502f2 0x301c31385df08ee 0x3ac309887b0696)) (q (w 0x1ffc0058063099e 0xdce00580eb00c6 0xd2c31e8e170aed 0x18c1b980eb099e) (w 0x252a131c2630016 0x1dec1b9c4cf0c7a 0x12031c26300c6 0x1617887d90572)))) (q (q (q (w 0x19a131c11f0eb9 0x115c2424067888e 0x3902382c4df084b 0x22b603187450e6e) (w 0x8e4322865901e1 0x170c2c28d368cb3 0x1b546a9843b0b8a 0x196401482dc8b0b)) (q (w 0x34401186589297 0x11541c784851522 0x2a1423984790752 0x110c2498c610956) (w 0x25c626d84ed01d6 0x1d3a2a2c4590a89 0x18c00588ad12e2 0x49422c8484915b))) (q (q (w 0x34432c49718cb2 0x23342ab8e12967b 0x18f4267834b0c4e 0x3ac3ff874509b6) (w 0x2e45680630016 0x1ffe1ac81d111e5 0x35fa456c1050015 0x134c61448cd825a)) (q (w 0x11546548115090a 0x130c24688ad14ca 0x387c18248ad8016 0xb3470f830894cb) (w 0xa843914b478bde 0x2d7e0328085041e 0x54a0aec2a102b9 0x73c5a3871116be))))) (q (q (q (q (w 0x7e407a81f10f62 0x16125a3c82914ca 0x2d7e242845713b6 0x2c4568b59168d) (w 0xfcc2108018968f 0x18c44458c6497d3 0x9dc34c488b89be 0x30dc55a85450c5e)) (q (w 0x154c43484590242 0x225443a82570572 0x2b760918adc97ef 0x11da5fbc2b917ee) (w 0xf14388838f08c2 0x1c8c0328089088e 0x18b2603cc0d02a6 0x2ad40eb847d0ca2))) (q (q (w 0x2ccc5a58d4b05f2 0x154c0d38bf706ae 0x1512612c2b9112a 0x21f450f80b51456) (w 0x28404f8cd50cb2 0x5d438881690042 0xcbc61281790cce 0x1d943c688250472)) (q (w 0x18b205ac2b915ba 0x2d2c17c863708fa 0x21a432883570c12 0x222a316c2b915ba) (w 0x2ad42a282018402 0xa40d0862d186e 0x287e53f887505ba 0x8e460387b1016a)))) (q (q (q (w 0x106c15c8825027e 0x29e205ac105099e 0x224c391860d04fa 0x9f614b878d0566) (w 0x183644586311c75 0x2d7c24483a91989 0x3284306488b8a8a 0x9f2515c355065e)) (q (w 0x1e346c9822306de 0x8060d0820084fb 0x80444184cf04f9 0x222c51582dd033e) (w 0xd641ab81cf0042 0x54417c82fb0e22 0x106c05a81150256 0x209409f82390a6a))) (q (q (w 0x319c05ac7650572 0x2d3430642019052 0x4fc11c841b1116 0xd5c1ac82fb104a) (w 0x184c13ec2b905f2 0x18bc2a2460d8042 0x684002869908b2 0xb7465387b114fe)) (q (w 0xd641ab80210c1a 0x45409582f90e22 0x209429a80b50402 0x20a408287650572) (w 0x9f40908658816b 0x1c8a100c13f0c26 0x281c0e783a11a06 0xac0118b350782)))))))) (q (q (q (q (q (q (q (w 0x4fc11c8c250402 0x1d940978045104a 0x4fc11c841b143e 0x36443d882b9104a) (w 0x1f7c3b28105016a 0x14d445687c91052 0xb8a05acb470016 0x2d42100c7ad1186)) (q (w 0x360438b427d8d32 0x18be4a588748c1b 0x29fa3d6c39f1899 0x3e437c48838572) (w 0x22b615c8a149117 0x252e2ec85e7060d 0x34f250fc11f1159 0x129c0c24a2b8872))) (q (q (w 0x107e056841f02fe 0x244a253c1b705cd 0x1e4a5a3c48f17fe 0x37cc2a847938696) (w 0x2d7e1c788fe96a3 0x1d225ffc10b05d1 0xd141734c0797da 0x1eb2612c1970336)) (q (w 0x233a3d6c4c317ca 0xe9c4674c2983b2 0xe1c2384c7b83b2 0x3e436f83e30032) (w 0x14246ac85df0212 0x130c2468a35101e 0x1dd40758d6c901f 0x182c3c94cfb906a)))) (q (q (q (w 0x340e24680088c17 0x164c3cf8e110edd 0x1dba69bc34b17a6 0x17841734c2f985e) (w 0x228e1a288a3037a 0x203e2618d03101d 0x142436f860b0fe1 0x34f6261848d1a06)) (q (w 0x177c3d686df0a11 0x31323d6c4c3146a 0x175472f4a358bbe 0x189c2918a349ab3) (w 0xe2a51ac4c317a6 0xda400c8d5d87c6 0x313473283b50bbe 0x35621b4c4c31306))) (q (q (w 0x122c2618627146a 0xe9c4ee8d60946b 0xd5c34b49dd83b2 0x215c17a88609ab3) (w 0x33fa6b0c6d310ce 0x15145a6c659169a 0x2b7426d87ff1a96 0xd5c7224d758572)) (q (w 0x35fe15c8add0a8a 0xb7456e8b2510d1 0x2c8415c85451afe 0x35fe2a28658964b) (w 0x2b864578ae11379 0x29b26d3c1f50321 0x17246724a6d8262 0x172442b4ce5937a))))) (q (q (q (q (w 0x307c3dd4dbd937a 0x22dc4b4814c9b87 0x22de03e895301d6 0x2c946a58d7517ed) (w 0x1ae4570496989b6 0x2da43bd4b259536 0x1956085865496d3 0x5e442c85df15e9)) (q (w 0x133c0828af58b2e 0x1a2435a4d758696 0x9dc08f8ae103c6 0x27444578889075e) (w 0x2162344c59d15a6 0x5e42cb8a73127a 0x1ed4005893d8222 0xd2c6ba87390d12))) (q (q (w 0x1ecc2a487bb099e 0x274603f81528d13 0x2b4e03a83951521 0x165e267859710b1) (w 0x2482570c07115e5 0xeb443f407180e2 0x2a7e0888a9e9bb7 0x6ac59d8b050a41)) (q (w 0x6ae61c8bc9072a 0x376a54fc4cf153d 0x2a7c005883f1982 0x1d3c11781870e5a) (w 0x1e1c1f78b16960b 0x2c3e9883f0352 0x32e40c3872d153e 0x1e1e6ba874f0d12)))) (q (q (q (w 0x14ec2e9858d0275 0x20fc0d4850d162e 0x1fa45aa800b0fa6 0x236c242827f023e) (w 0x115c30388c51962 0x1d3c58287870356 0x2c843448d750c26 0xd2c267893c8357)) (q (w 0x16745298b788b1b 0xd2c2c6800b0e92 0x2b2c6304787899e 0x6ac5908c390c26) (w 0x182432786e2927b 0x18cc25a8299053a 0x10dc2d184f30b86 0x2c843448613127a))) (q (q (w 0x2fac70a44378356 0x2c51d84cf0696 0x16346588b211872 0x1a246ba81ab0f0e) (w 0x13cc1f68624896b 0x1e1c25a8437087e 0x6ae3448d750356 0x32c456c81d51649)) (q (w 0x20bc2ce8a1f0eda 0xd2c2c6800b0f96 0x20c441a8747099e 0x1a246ba8c390356) (w 0x174453f41ab89b6 0x12d617a8888886f 0x1a26319827f0b59 0x25a43b7873f0fa5)))))) (q (q (q (q (q (w 0x1c5c3f4473f827e 0x5e404e809b0e7e 0x22dc005473f820a 0x20fc1a5873f0e9e) (w 0x110c22288570e5a 0x45446283550956 0x8bc3558457090a 0x370c27b84f51642)) (q (w 0x11e2117c6131872 0x136c11746ab820a 0x8bc26d8cb8845f 0x2b40fb8294845f) (w 0x25246be8a970de6 0xd2c0ba81670eee 0xa7c03780be8e7f 0x195c3498651014e))) (q (q (w 0x174c36b830105ca 0x29e2a282b906ae 0x1ea44788da70319 0x199c39f8719014e) (w 0x12141aa81150eb2 0x144c22b8607118a 0x1edc3bb813f0472 0x36f43da84430836)) (q (w 0x12ac0bc80970a92 0xd2c08287bb18c2 0x218204bcb850f4e 0x1212053c34b12fe) (w 0xa5c03280a71142 0xfc41f685c51522 0x16941d480971596 0x41456c8a850b36)))) (q (q (q (w 0x106c22184ab0696 0x1edc2a487bb18c2 0x4fc11c81ab0c26 0x54c061872c812f) (w 0xe743fa83711c3a 0x218423b8355071e 0x2eca053c79f08aa 0xbc37c85930b22)) (q (w 0x23c40a989470c52 0x20fc08a85110bde 0x1fa40538857090a 0x2e140bc87d312d2) (w 0x184c267834b020a 0xbe590813f0472 0x844427829d18c9 0x194c03a8a91005a))) (q (q (w 0xf3c6de845910c2 0x622053c6d10d16 0x282403a864b0ce2 0x2b2c1f688e11522) (w 0x2fe11c845708b2 0x1a3c03a829d041d 0x5740c4418d8c92 0xbd41ab818d0cde)) (q (w 0x174a0aec2390a8a 0x1b5c358835b0636 0x4fc0c4866f0cda 0x14cc2888562831b) (w 0xe3c2bc819f0a62 0x1ec51c85c50422 0x4140a9429f8542 0x2b2c1f68a9100ca))))) (q (q (q (q (w 0x2fc24281150472 0x2c8422184f30836 0x63232bc613027e 0x2314658827f02ba) (w 0xea414f86570c0e 0x36f405f8483090a 0xbc22184f30836 0x144c2f886131642)) (q (w 0x25c09f822f0356 0x19b40c4402f89b6 0x192c33840978d2a 0x63603a820c82bb) (w 0xe9c22a8bcd0781 0x11545e1465790ae 0x2d5456887e90d63 0x133c32b883f0016))) (q (q (w 0x1eec3a784db00fa 0x13b42f8802f0926 0x2b4435887a88caf 0x2eb43da800b16aa) (w 0x11c2358c7390a92 0x110c22a80bf1466 0x148c42c40bf8956 0x17642ef84790a96)) (q (w 0x2b6456881110b36 0x1d241a585110016 0xed40888c048a47 0x44400546d78ac6) (w 0xfec1c784710dae 0x120c1d085230c4a 0x12ac20d8dbd017e 0x110c3098b2109e6)))) (q (q (q (w 0x13b42f884930d62 0x8bc0d5865709b6 0x31a4244402f805e 0x2fe42b83a70b9a) (w 0x222a0d5c1c50a61 0x454433422f8212 0x1a1c68f86d487f7 0x215c05f85c908ae)) (q (w 0x36dc32c40bf9642 0x199c09e86f88a47 0x4141a5817b1b22 0x195e3cf876f099e) (w 0x21d444a82570f45 0x184c59086570a46 0x229c0178545027e 0x4f438f46578572))) (q (q (w 0x3644267817b0cce 0xd2c5fa8b690eb6 0xbc6ba8657020a 0x2fc21c8a84827b) (w 0x414356883f074e 0xbc0ff87e9099e 0x4f46ba813f0472 0x31ac10b876882f7)) (q (w 0x15646bc8094842f 0x166c10b875d0fc6 0xe841d3834b15b2 0x13cc2558105150a) (w 0x4f46ba817b0886 0x332c00f413d805e 0x4400b81970332 0x4840c9417b8036))))))) (q (q (q (q (q (q (w 0x15a42b589568327 0xef40138396842f 0x136c09e40278786 0x3bc0768652827b) (w 0x1a940158e188caf 0x794039868517e2 0x1f641d383a3198a 0x18ba356c05105e2)) (q (w 0x2e1439d462f8572 0x167425a88ae8d63 0x2c3a4874f0eda 0x1ac409e84db05a6) (w 0x44420c44b5827a 0x9dc22b86ac8833 0x31542a28489090a 0xbc0ff8c791642))) (q (q (w 0x12d626d84b5023e 0xc12356cce50e9d 0x1d2438781ef07f6 0x38e43be8ced01fe) (w 0x136c39b873b1a92 0x4f425a873d005e 0x2c356874887f7 0x1cf426d83fb05a6)) (q (w 0x14f21fdc4b5027a 0x2fa356c5cd08f6 0x30e425a802f03fe 0x25cc41f40bf9972) (w 0x136c09e800b017e 0xabc61040bf970a 0x38ac33382b30e0e 0xd2c3ae871d099e)))) (q (q (q (w 0x61c25a802f0efe 0x1cb2157c3fb017e 0xbc1a5876f1c0a 0xabc1fd80bf030e) (w 0x381225ac2af19ca 0x12d439387690696 0x4f4017800b09b6 0xabc1fd80bf030e)) (q (w 0x1d22017c2af1176 0x3b402440bf8016 0x14aa024c0eb01de 0x38d209ec3f707e6) (w 0x246a157c8c106ba 0x73c182435d874e 0xd8c4da8543022a 0x1ec43e489dd0fbe))) (q (q (w 0xbc3b2859d074e 0x12d664a882087f7 0x3fc6cd8bd50e21 0x1f7c6b983630226) (w 0x134c3b283fb13c2 0x1ec43098dbd0b3a 0x208c414802f074e 0x32543d943fb805e)) (q (w 0x134c6de46b18f76 0x10c456f803c8daf 0x134c5ee85050a16 0x1ac401ecdbd0b3a) (w 0x158c3da87bb0c7e 0x1ac61fd84c30be2 0x203c3a78c950e8d 0x1db667d87d28e7f))))) (q (q (q (q (w 0x1db46de84d30a09 0xe9c39f890b0862 0x272c3f1473f8986 0x1dd405f80eb00ee) (w 0x1e543e6882f101e 0xfec26185f10e7e 0x1154626473f8d62 0x134c1de8857071e)) (q (w 0x123428485030862 0x1d3a3b6c3a70986 0xf6261876d007a 0x76c1e78d991aa1) (w 0x2f742a1856d0a16 0x242c1c783e70836 0x2c341d3835d1646 0xf469b859d1962))) (q (q (w 0x35c425d8768807b 0x340c24685090dbe 0x1dc57341db8986 0x134203bc0bf0be2) (w 0x16442038bd304d2 0xda44c18d7109f6 0x9a626184e709ca 0x10c414f8da50e4d)) (q (w 0x9a441f87950a0a 0x1f8c3b484c306c6 0xf43e681db00ee 0xfec2f885630e7e) (w 0x1e3c1fd863f0d62 0x140201ec3fb0c7e 0x18fc4074077891a 0xd7609b830e84d3)))) (q (q (q (w 0xda601784b51051 0x11042de426984d2 0x1d3c2ce8c0687f7 0x1dea134c2690e8e) (w 0x18c44334441984a 0x12d608f8cf117da 0x12ee6c48c950fd1 0x12ea268cc950f3d)) (q (w 0x1f4a25ac4d1096a 0x12d4268834f192a 0x47c4da434f86d2 0x16741d38d4f0fc2) (w 0xf4017834f106a 0x2af4511426984d2 0xda612889ee869f 0x26d225ac459184d))) (q (q (w 0x150a1d7c11d075e 0x167425dc9b505ea 0x73c53244d19052 0x16744da8543022a) (w 0x13ee01783a71052 0x1f7c26882131051 0x84e01783a709f6 0x1cca268c63f0ed9)) (q (w 0x84c26887371b2a 0x18fc4514213807a 0x14e423d8c4489a3 0xbec2ce84bb1112) (w 0x13ee08f8cf10572 0x288c2b9c5730a85 0x33943568765074e 0x20a427d87df0b3a)))))) (q (q (q (q (q (w 0x73c6c644fb805e 0x3ac1d388cf17e2 0xd146b1889317ea 0x13ec3e481bd11f2) (w 0x13ee017878d0c26 0x1ac643386311369 0x1b7e1d3811f19e2 0x1cfe3cf8c2f0fd1)) (q (w 0x192421d80730785 0x9dc0f186850d4a 0x150c2e3856d0c6a 0x106c1d78cb117ba) (w 0x27ac36f873f0b3a 0x13ec0ff83a71646 0x47c35880e283c7 0x13446c787c08dbf))) (q (q (w 0x130c1d386df0882 0x9a410981e309f6 0x18fc0ed41e3807a 0x78c3a4802f1046) (w 0x17c4024822683b7 0x1f8a024c13f03fe 0x1263ca80491b12 0xf40248d970f99)) (q (w 0x76c0f1802f1046 0xbc6ba8744807b 0x4fc5c280628093 0x1532024c03d0092) (w 0xf20edc54b1302 0x30d2017c02f016a 0x18fc1a28b1f0f2e 0x444024802f0986)))) (q (q (q (w 0x9ec0f3403d805e 0x2d60fc835c8093 0x17842f38c090c51 0x78e1a28bff05de) (w 0x18a40f3c52905d9 0x11cc23c85df0bce 0x133c1a281e30926 0x444017803d0be2)) (q (w 0x18fc3c541e3805e 0x78c01784c306a2 0xbe0178111007a 0x21044288e031b79) (w 0x36f4428403d8c7a 0x20ac42081e389b6 0x84e017803d152a 0x1ed42a48dbd0f75))) (q (q (w 0x158410942698f62 0x136c6de874e8427 0x35b21a2cc7b0e8a 0x1106075835d899e) (w 0x9a41a2874915ce 0x84e017803d0426 0x36f20f1c02f03c5 0xd163f4826989b6)) (q (w 0xf40f1856113ee 0x17da0f1c213005e 0x20ac3ef85ed0ac2 0x84c017803d03c6) (w 0x21042b0890083c7 0x84c017803d03c6 0x78e327869a807b 0x2142109c48b0f59))))) (q (q (q (q (w 0x188c0178837192a 0x18ec10944d1807a 0xbc26888410427 0x35d4005403d807a) (w 0x379a268c03d0b1a 0x8bc0ad8157010a 0x2e8c5cb422f973e 0x388441844fb82b6)) (q (w 0x211422182168a53 0x15b42b5853e8b1b 0x18ee1978da88c53 0x1cfe2b6856b0a79) (w 0x2a9a3b6c0ef0c95 0x12e4280477583a2 0x139c731477d89ca 0x139c60085008eff))) (q (q (w 0x1e2e1f7858a8f0f 0x3bc3ba8a9905f5 0x7ea3c7c2b901da 0x1862a6854b00c2) (w 0x7ee1e183a313a5 0x1d423cbc079029d 0x182a3d1c63f1a7a 0x2a04546460b8c7e)) (q (w 0x203c005803c901f 0x203e31f8a18807b 0xcfa445ce3d1635 0x18fc2f085d51416) (w 0xddc6f0872e9143 0x21044288d811ade 0x22843158a350b26 0x222c005802f0986)))) (q (q (q (w 0x2a0401e880f0c7e 0x188c3d0403d8c7e 0x84201ec03d005e 0x6a403e893104e2) (w 0xf43c48e408c57 0x3374046822a807b 0x15540cc8986901f 0x38dc275488b8a22)) (q (w 0x14242298195067e 0x182c31f85030012 0x1e220cac03d0eaa 0x12343d18195005e) (w 0x132c01e8b93027e 0x13742d18638807b 0x160c2bd8cce832b 0x6be0d7851c8997))) (q (q (w 0x13ae4c184c108e1 0x25c2305c3331c95 0x2db424247559afe 0x2b8c34984990602) (w 0x26f46a385a304fe 0x160c300888510ba 0x2bec23e82f88f47 0x2fec1808697057e)) (q (w 0x319436a86d11b3a 0x18043d184e1092e 0xf3a3d1c58307e2 0x138467048a1895a) (w 0x22be223829e9147 0x14ba21fc43f1541 0x180c57148b78aae 0x26841ba48bb8c0a))))))))) (q (q (q (q (q (q (q (q (w 0x8b601a822c919f 0x270a480c02f0f8d 0x91612281991c1e 0x6740cc80171b59) (w 0x24f626285009263 0x120a4abc4c508e1 0x248a4b4c457092e 0x2204271492387da)) (q (w 0x11e4255861e89c7 0xe7a30fc38f0a32 0x104444d48819822 0x7841d5854292e3) (w 0x4400d86fa83c3 0x194706497f802e 0x6c6068153003e 0x295a4c0c0170022))) (q (q (w 0x55423c8065071e 0x26024c3c48d098a 0x1bca4c0c737074e 0x261c3c6898113ba) (w 0x5c008801b020a 0xe9c35849818e6e 0x260408a82b905f2 0x2b8c2de46b192fe)) (q (w 0x26066e7876092ff 0x16745fd890f1369 0x261e1b18760921f 0x272e00b80110036) (w 0x1c1c4e589810609 0x5c008801b0d62 0x3142358c7370332 0x1cdc3bd819b032e)))) (q (q (q (w 0x171c68f46b18d62 0x14f62d383a50a7a 0x16640ce81971349 0x9a438649818a5a) (w 0x66c00d8c5f134b 0x1e240cc80170022 0x27861d1848893bb 0x6c383898713b9)) (q (w 0x33224c3c0170022 0x1e824eec7990f06 0x5c01784d11b5e 0x1e92505c19d0332) (w 0xe543ca8a0b1586 0x12244ee85cd074e 0x1c324eec513090a 0x4400d824510ce))) (q (q (w 0x282e4ee8791002e 0x6740cb823f1301 0x156405386f2833b 0xe8c1d484af033a) (w 0x1e5422b848909e6 0x1e0c3098867090a 0x6c00884430f32 0x29e4ee8791002e)) (q (w 0x202c053802f0f49 0x5c008801b1416 0x370412284d0814f 0x1c7a122c02f0f42) (w 0x1bd43798aff0aa6 0x1e4600b80110036 0x1c7c05e88ab03f5 0xa5c3c88c5d02f6))))) (q (q (q (q (w 0x1e0c37a857b0b8a 0x5c00d80110f32 0x21d415c86ea817b 0x2a1438f847f070a) (w 0x41405e851313b2 0x12ac25784ad0a46 0x9143d2897309e6 0x48439b86b10f2a)) (q (w 0x6c053811f0246 0x110c00b80110336 0x78c15140a7930e 0x4405386fa817b) (w 0x1bea053c0170036 0x5c008801b09b6 0x12b45b940a7814e 0x6c44d689c682f7))) (q (q (w 0x1e2464a870c83c7 0x4400d89bf0bd6 0x1904053878d002e 0x6c37a80a70f1a) (w 0x11e20fdc0170022 0x188c3c64245898a 0x17b44d94523814e 0x1bcc3c48c7b0e0e)) (q (w 0x4fc291819d0aba 0x440fd870d0d62 0x24c20cec01b002e 0x7ec0ce85eb0aae) (w 0x7ee1fa8502833b 0x194422b84df1cb9 0x1b9407780ed0962 0x6640cd8c5e87eb)))) (q (q (q (w 0x44383819b9396 0x243a281c0170036 0x1c1c281870d074e 0x27cc30e861b0f46) (w 0x18043cc87830332 0x674405802f0f4a 0x66600b801b0022 0xffc431877f07c5)) (q (w 0x1cdc0b4848d08f2 0x3ac3c7817902ea 0x8fc3ff8bf70d26 0x1d5c26287990f06) (w 0x11e4045886287c7 0x4142468c8902f2 0x34fa11fc4c5047e 0x3bc2508cb30c62))) (q (q (w 0x1c3c678822706b2 0x1c1c1f18777047e 0x18043cc87830336 0x6641988333065e) (w 0xbc3d28b6f0e3e 0x6c00b819d1016 0x1e54053878d0022 0x32cc13b8a40814f)) (q (w 0x16745fd8a2f1a7e 0xccc19880a70337 0x1e643c186010332 0xbc3d28b6f0e3e) (w 0x6c008819d1016 0x381c30d40a7802e 0x1bea0ccc5790db2 0x5c00d8011014e)))))) (q (q (q (q (q (w 0x5e2c086188023 0x15442a5828f0b65 0x6763c28b38814f 0xdea11fc0ad1341) (w 0x28021f1c3750652 0x15ec3c0450381d6 0x1ac62558b448a47 0x11d2375cb5b0bd1)) (q (w 0x156c05347578222 0xe241c687838bd6 0x238a3c2c01107b2 0x1e144d247918aba) (w 0xf7c1e983d916a6 0x122c3ab47858022 0xe2c1c3878519aa 0x441ef83d307b2))) (q (q (w 0x18441238bbc8f2b 0x17b416285e9171e 0xe3429a8c7b0e0e 0x280c37547998de6) (w 0x1c1a375c5eb058a 0x1e6438686eb15ce 0x122c626847501d6 0x1c3c3ca86f3071a)) (q (w 0x2d4c1c3838b1922 0x441ef83d307b2 0x7c50687608dd7 0x47c3ab85f3122e) (w 0xe241c6870716ea 0x324438787950de6 0x33545a983870716 0xf7c1e983d90dd6)))) (q (q (q (w 0x72a3abc5eb0022 0x250c1238a451116 0x17ac0888c73133e 0x1e541c48757058a) (w 0x1bac66a89a50022 0xf7c1e983d916a6 0x166429841cb8022 0x97451b46eb8392)) (q (w 0x1d5e3c1870c84bb 0x17ac005855b11b9 0x33542458c4c8f07 0x1e6624589568f2b) (w 0xe1c2ce8ca519aa 0xf4c1ec8b530716 0x1d5c37b801107be 0x441ec8389071a))) (q (q (w 0x1d5c3c287948eaf 0xf4c1ec838707be 0x1e623abc0110716 0x1e16008838b070e) (w 0x7c1978a1b0e0d 0x1c3c53e8a8715ce 0x11dc24785f301d6 0x1bdc27984ab08e2)) (q (w 0x155c37a84d10352 0x136c38685eb014e 0xe241c3838d04d2 0x1bcc0e5871f0716) (w 0x33542218b530eae 0xf7c1e983d90f0a 0xc3423841cb8022 0xe2c1c38cd50926))))) (q (q (q (q (w 0xf7c1e983d916a6 0x6723abc1cb0022 0xb8c4f9861b033e 0x1e162ce8bdc833b) (w 0xdb42d9836106e1 0x32140f885ef0aaa 0xe3438682270e0e 0xf645a986f30712)) (q (w 0x66c00883df07a6 0x265c0ce832f0662 0x131423b80eb0c02 0xe1c1be86f1071a) (w 0x2d4c01786f70716 0x441ef83d307b2 0x1d5c38781cb1016 0xd5418287068337))) (q (q (w 0x2fec36f8115039e 0x26f43568a230a86 0x1bdc30083a70b3a 0x2d4c0e5880b005e) (w 0x441ef83d307b2 0x1bd4358895e86fb 0x18041be870d1866 0xbc37b838b070e)) (q (w 0xf7c1e983d916a6 0x1c7c0e5880b0022 0x66e38786f30336 0xddc04d84ff0199) (w 0x1bac457825d003e 0x1d8459c832f06c6 0x44438f8523033a 0x1314238847701d6)))) (q (q (q (w 0x1bdc1c58387071a 0xf4c1ec8b53005e 0x202c0ff801107be 0x7fc04887570396) (w 0xbc37b86010336 0xf645a981cb1016 0x7e00883df07a6 0x7c3838d3515cd)) (q (w 0xe2c1c387570336 0xf7c1e983d916a6 0x120a00fc70f0022 0x1aaa0cdc4570b6e) (w 0x13ca0ceccd5091a 0x2d4a0e5c44309aa 0xf7c1e983d918c2 0x41423b425d8022))) (q (q (w 0xe2c1c3825d0956 0x67412ec01f0022 0xf7c1e983d9003e 0x33542628011070e) (w 0xf7c1e983d904ba 0x1234122401f8022 0x9162e48486833b 0x238a12ec1ef0445)) (q (w 0x4cc37d4325864a 0x1fc37d437d825a 0x22437d407f810a 0x3b432443d38106) (w 0x30445d284748a47 0x261453f46ab85de 0x123c4408c908d5b 0x1bae04088c88d63))))))) (q (q (q (q (q (q (w 0x13e2378c3a30da1 0x312379c439095e 0x2682062c0cd0846 0x268449744238556) (w 0x1ac026814c8deb 0x1c3e076876c8e0f 0x133425f80c50025 0x133425f80128eaf)) (q (w 0x1db603589628ec3 0x7c446082cb1b0d 0x5b6252816c8f2b 0x3bc252c3310ee9) (w 0x2254474860b01da 0x2ab2433c2b905f6 0xf9c1cb48818686 0x22de28888b687cf))) (q (q (w 0x672460c4bf08e5 0x123c0ab419d820a 0x94c12882e29193 0x11cc01a8a7684a3) (w 0x13140ce8ba302b6 0x12443d2810512af 0x284c24449638c46 0x305a4c0c11f187e)) (q (w 0x23b41bd49858732 0x18042bd836b052e 0x113c2268d6886d7 0xdae320836a91db) (w 0x35a24c3c2a114f1 0x76462a44c98992 0x2c2ab88dc934b 0x1f4c13487cd0bd6)))) (q (q (q (w 0x9a43e649ad8fae 0x1e0e3eb87830fa6 0x1f5c3c189ad09a1 0x188c3eb47838f8e) (w 0x378a3c1c7830f92 0x249c1bc82971132 0x1804320877b0eb6 0x1e0c3e687d31476)) (q (w 0x26ce2bd8b78935b 0x243e2a181cf121d 0x272e57184b10c31 0x14b429783fd0459) (w 0x7d4508422d837e 0x2a5c5df83fd9342 0x18dc2cd835b0622 0x268c1b18601194a))) (q (q (w 0x9a43e686010ef6 0x1d6c3e087830fa6 0x282e15f877493bb 0x3442509c6031791) (w 0x32943e34a198542 0x28ec3ea87831467 0x346c44d4a358a6a 0x15ec28e81a518ca)) (q (w 0x1f0c36887090b5a 0x1f2c3c18b830f9e 0xa742e24a378b46 0x18c44728c649473) (w 0x1f0c51b85cf05ee 0x28e42d285a30f9e 0x1e0c3e5857b0886 0x12b426b84f2946f))))) (q (q (q (q (w 0x1f4c2218783146e 0x1f5451a87cd1406 0x110c10283c2946f 0x280c3e5857b0b8a) (w 0x1f4c2218a370f06 0xe843ea8a350f9a 0x290626d87c6840b 0x12ac238838f0a35)) (q (w 0x178c2858a4109e6 0x110c0e782050aaa 0x166c3e9857b146e 0x1f3450187cb0bd6) (w 0x8163ea8783146a 0x280c3e589250f05 0x24945c887d2924b 0x1f5451a87cd040a))) (q (q (w 0x1e0c51d8ca4840b 0x1c7c1198c60924b 0x179c166892503f2 0x1f542f68ab3060a) (w 0x8143e083630f8e 0x249620d86d08467 0x277425784ad0d6e 0x1c6c3e787c318c2)) (q (w 0x1f1c26d8115122e 0x4c439d87d50f06 0x8143e0875b0466 0x28ec5c842058fa6) (w 0x1e0c3e5857b097a 0x81610287a70faa 0x8145018a3b1465 0x8163e987d50f06)))) (q (q (q (w 0x15da119c1690305 0x2d9c38d8a0f0be6 0x1cec26d82690f9a 0x8143bd848f0f8e) (w 0x28ce3e987d50eb6 0x106c36886b713b9 0x1cec5b3871b1466 0x12b43e78205091e)) (q (w 0x1f4c63084af0f86 0x1f543c187c709b6 0x27b42118a1a840b 0x277625588fa8847) (w 0x26b450dc5eb1381 0x8163ea82050f92 0x11da167c2cf01d1 0x1ac32549ad81fa))) (q (q (w 0x8fc0c14a3380e6 0x1a146c14a3586e2 0x1f2251bc2fb05f2 0x10c43e3898b098a) (w 0x1b040134a418956 0x295e5638b8694a7 0x1c5a53bc5a50d2d 0x13745654a819756)) (q (w 0x18de3448636951b 0x10cc31984130779 0x12c1d8468989ba 0x13ca54ac3bd078a) (w 0x221254fc4dd0866 0x234418986191b76 0x1d6a550c60110ba 0x56a553c1051b22)))))) (q (q (q (q (q (w 0x1f4a55ec48d020a 0x35464f4ac398c2 0x11844d6449f893e 0x299e0848a66935b) (w 0x81241ec1091079 0x95c2904ac78be2 0x1b4435b8ba095a3 0x23be25f88ee8d6f)) (q (w 0x32256cc1871835 0x26844964adf8152 0x1322496c2ab152e 0x1ec0c444c98972) (w 0x2c5e14885b2960b 0xc1a291c0ef0a45 0x11646aa4b1b8bc2 0x9444a4b1f88ae))) (q (q (w 0x28f2490c92101de 0x15921afca9706be 0x73c04a85550a22 0xf042dc83a1041e) (w 0x16e603e81ff0c4a 0x59c187899d02fd 0x25340a5499d8596 0x23ec0cd8ce0947b)) (q (w 0x352c13f899a964b 0x137c658885d0c6e 0x1734634499b8c02 0x12ca59cc4890906) (w 0x532259c4b7078e 0x12de08c84b509de 0xc3a5a2c02f1019 0x17bc0fa818f0522)))) (q (q (q (w 0xb1418f82e8831f 0x2d6c0728a4896b7 0x37452440e181c2 0x17a419183271616) (w 0xb1428885ef01c2 0x9ac07d82ec81c3 0x7d412681c30a5a 0x38400d82c50a22)) (q (w 0x6c55288008037 0x5628885ef002a 0x6e2978977070d 0x6a070c2c5133d) (w 0x152c0fc8389038e 0x24c400a85110a9a 0x7c37c40e58bde 0x6e00d81c701f7))) (q (q (w 0x200402f818f1165 0xb14288801b03f2 0x3942f78931002a 0x46008879e802b) (w 0x275418583630271 0x6e16285ef18be 0xb146738def1be1 0x317c1b0893a81cb)) (q (w 0x6e162801b113e 0xe5c000802d109d 0x1a9434a86850d7a 0x151c072801a8273) (w 0x562f780150022 0x24ec00dca451115 0x17bc58589430672 0x39600a8011058a))))) (q (q (q (q (w 0x63e30883db0b65 0x24ca05ac5ef0169 0xa44176cd811276 0x17bc0fc85550022) (w 0x7e418380150a22 0x28fa193c2c50bde 0xa2c17643878266 0xa2e00885ef1492)) (q (w 0xce449d83410035 0xa2c06e80fb1516 0xb142f780e5064e 0x14aa00ac0150022) (w 0x4241ec401b9306 0x13046bb40e581f2 0xc4c6dc428b8972 0xce609789d0864f))) (q (q (w 0x71c17482c9003d 0x17446b2438985de 0x13dc2568c808a8f 0xbea2f4ccb909ea) (w 0x372a37cc2f91b06 0x248c32888fb0726 0xe4e2d489b90d2e 0x11f415f8a5115f5)) (q (w 0x2ad41a784df0726 0xbc43ec856b10ba 0xe4a1a7c203074e 0x18c42a2885708ae) (w 0xe9c101834f06ae 0xd3e17887d90ad6 0x103c2c583950779 0xe4e2b586d10836)))) (q (q (q (w 0x248c47d83eb1925 0x103c023864a877b 0x115c22c889b0726 0x1c0444284890906) (w 0x1a5c34c86931966 0x217413f8884808f 0x1e7e0b381828727 0x22e2400c92d0199)) (q (w 0x3094513484f86c2 0x129e1a084a69173 0x23ba498c5ed1565 0xd8417648ef88be) (w 0x24ce01e885285db 0xc9a445c5ef1115 0x15ac13e43278ad2 0x1ac608586b084fb))) (q (q (w 0x33224a1cc3913b5 0x2c8435b499f9872 0x22be0ff88ae8d6f 0x33406382870171) (w 0x31e6c08d868173 0x128a143c01301f5 0x35342e9415f82be 0x137c31b44a38ade)) (q (w 0x15be695870b079e 0xccc469825911d1 0x1b8c30089ca93a3 0x338447d49cb8d2a) (w 0x180c24b861c93ab 0x289e589820893b7 0x291618a831305f1 0x5da083c10705dd)))))))) (q (q (q (q (q (q (w 0x21f44d08a518136 0x3f46114a8b86ca 0x2bee1f68016954b 0x1036207840d1109) (w 0x2162585ccb70a5d 0xbc3df433f867e 0x9dc13f85429627 0xf0c1f383c096b7)) (q (w 0x27c627289f096d3 0x27da5b6c9310ee5 0x1d4c08f87ed10f6 0x2dbe40f84ed182a) (w 0x15744218e0110a5 0x207c3df8b6f0ab6 0x16746c5881e96df 0x122c42984bd1086))) (q (q (w 0x207a5b7cb6f0f7e 0x2dbc4b1875318f6 0x13b443d85f896df 0x122c5b788430bd6) (w 0x122c43d889c96df 0x22762768b6f0fda 0x2db25b7c96b014d 0x37d43b94b6d822a)) (q (w 0x12a60b484a896e7 0x6f447c88930449 0x2de60c3873096eb 0x2da5c3c53b1111) (w 0x26aa05bc22b1196 0x2cc43ca48cb859a 0x25ac02f88d88f2b 0x22cc21380b10522)))) (q (q (q (w 0x47c26d89a4884f 0x26961b189aa91b3 0x18e24d5c1a70ca5 0x179c4f44b318b36) (w 0x272448f49e994ce 0x1ac42f38ba6923f 0x1e944ab46b19406 0x299e416848d0216)) (q (w 0x55c0ad89e91bd5 0x27d44214b8f8216 0x9240e7859b11b6 0xd5417b8cd310c2) (w 0xadc2f2888109b6 0x299c27689d90bb6 0x21865c7881f091e 0x1fb43d286550ee5))) (q (q (w 0x2ebc124488190c2 0x210c124c3a709b6 0x1fb440f88810bde 0x972430ca6710c2) (w 0x97642786f700aa 0x53a157c1f1055d 0x234a427c14915c2 0x2a82110c5890442)) (q (w 0xe4a440c4db095a 0x112464349f589b6 0x299e3e3871b0893 0x1a44278cff0ca5) (w 0x12d42e284f11536 0x220426d8ae31542 0x1e9c68385a50b46 0x1f3c1888a670566))))) (q (q (q (q (w 0x24043eb87c70f86 0xc4639d8297040a 0x47408c8cff01e5 0x1e9c38d8917065a) (w 0x1cec1888893152e 0xa5c3e387c30ef6 0x171422187d28623 0x24043ea4a678fa6)) (q (w 0x2523c1c7d70f06 0x2b861d083b91882 0x2c1c3e18069165d 0x254c03e814d0af6) (w 0x274a597c7c70f06 0x17041d18319096e 0x110c4958ad31472 0x5ec3e187cf00fa))) (q (q (w 0x12de3e387830af6 0x1222e0ca1312bd 0x47c328820f0d16 0x66c242804f028a) (w 0x103c2e08ce10932 0x2cec5ca85c50a9e 0x12dc2bd87c30f9e 0x2cbc3e38783096a)) (q (w 0x2bbc6a583348093 0x12414c829d081f 0x12639d87830f9e 0x2c742a78afb15e1) (w 0x180447d84e119c2 0x15ec2db87c30f9e 0x12dc3e385c18f06 0x2c92509c0490e76)))) (q (q (q (w 0x7fc289856515c2 0x153c5ca859b0be2 0x284c562857b0b8a 0x1cec3e384b70092) (w 0x8143e687c30f9e 0x277428040498f06 0x134c22187c9091a 0x1e0c21880490af6)) (q (w 0x6941c789fa840b 0x368c6a58335033a 0x81453387c915de 0x1e0c2bd87cf0b8a) (w 0x25843c141a58092 0x81c2058928840b 0x171c302851d1136 0xa7414c87c30f9e))) (q (q (w 0x12bc2bd817b034a 0x352a102c783040a 0x8144f9833509b6 0x69414e82990f9e) (w 0x103a102c7830f8e 0xa743e382050b82 0x1e0c3e781a50532 0x6944d98782834b)) (q (w 0x66e0cd8cd6834b 0x8161c8854f0789 0xbe2103c3a31659 0xe6c23c440f92f2) (w 0x12de4d386528737 0x1adc31b85b511a5 0x12b426d8601194a 0x2ca43688709095e)))))) (q (q (q (q (q (w 0xbc43e187cf09ee 0x12b426d86010a6a 0x4fc00587d7095e 0x18722a7c4db09ea) (w 0xc9e30088fb064e 0xc9c27888271311 0x153c26d89f510ba 0x13c609f800b0fae)) (q (w 0xc4432183fd06ed 0xd8c2768ac70ef6 0x2c3eb8ca50b36 0xc4427888de8623) (w 0x217419384ad095e 0x1c6c3ad8ca513ea 0x1f3c26d854f030e 0x2c3eb85350f86))) (q (q (w 0x147c3ca4311827e 0xff62f785110ab2 0xdb41b883630eb5 0x1f2c4f9832f190a) (w 0x18042f7877b07fa 0x2c3eb83fd83e2 0x1a42278c7d3027e 0x128c0a5831b01a6)) (q (w 0x34fc23d84810daa 0x166c4428cb10c6a 0x1f0c3e783a10aaa 0x2c3eb86010a6a) (w 0x34e3e58511027e 0x246c1de8d250271 0x33340da431b80fa 0x22142cd85b9005a)))) (q (q (q (w 0x14d402487c3096a 0x2c3eb807d041a 0x19fa28fcac7027e 0x52c59a81b51a5e) (w 0x73c28f8481029a 0x22bc18d83a901a6 0x1e9c03e80490f96 0x1f0c3e7841b09e2)) (q (w 0x1f5c2f7853505e2 0x1f4c563813f0016 0x1c7a024c7c70622 0x27fc18280f903f2) (w 0x1234098836314de 0x1f24024873b0eb6 0x6d641e8d1481a7 0xe7423b84ab1585))) (q (q (w 0x179c0fc871f0212 0xd544a38309060a 0x136c2f7885d11e2 0x24043eb80d30f8e) (w 0x2b1c3ea80490e76 0x352c13e43118a22 0x1a2218dca9f11a2 0x12bc23b88df071e)) (q (w 0x1c7c084831b0956 0x27d42f382cd03f2 0xd541848305194a 0x1f2c0d2888110ba) (w 0x1dec306824f0622 0x17bc29a87c30f9e 0x180406987c709b6 0x2b1c3ea89010fae))))) (w 0x1cec6da80490e76 0x498092 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(4,1153045214430691535),(5,1139537711398584407),(8,163),(9,119860593524869),(10,127008962437301),(11,563017031214661709),(12,119860593524871),(13,8707908163813708087502),(14,119860593524883),(15,80273342496881),(19,1459221260218761286),(23,16979533911),(27,120958896783493),(30,16980385975),(31,118760477499525),(35,20771398479255693815495819495978942508),(36,1040432131316547625),(46,118758464233607),(48,609138438975003871658447847592),(49,9335092931777203462169),(51,62127104729095),(52,391835709717291015),(56,238713322386694149),(59,1013431976714698905),(63,689131017068421206),(73,92369178460297),(74,1071984270166769830),(75,262470492037476332791513939984),(81,614084758006532751171282698360),(83,9076843046387410649286),(88,9076838540035581272207),(90,8523251546600273862791),(91,70126220771179594251575432),(92,62871743390167550533894278),(94,32038674262801896899411984),(95,9334863232799689334808),(98,932341889620869256),(99,8523220018653700628642),(112,100617462071458),(113,391851654649405465),(114,932334193576419462),(115,623996137076612135549507199131),(121,2435204416456364179460),(122,1008890439170834528),(125,9798992004),(131,846776246755074181),(146,1992356458997481521156),(156,144296673259887979334946466304429822124040),(157,454892702644117542),(158,1044961022799651021),(174,1301576577401798660),(175,10404378038771523207186),(182,995397782834733202),(189,68726725288027),(198,22542538801157),(199,1135045110847193262),(200,8523251546599468048471),(201,14647106643980540108804),(202,62128917176382),(204,9298226487217513013370),(205,170159130188563171226741929090170740588548),(206,15101100185),(213,8707894651363544899717),(215,486444291670253573),(217,10773348923201055662084),(218,1013430876934185093),(228,810742502202318980),(229,508960090381574231),(230,1026919682631049348),(237,9076870068535266394318),(240,60480052191239),(241,486444288650149893),(242,10847144907794660253702),(243,71637304308265030409142420),(253,9445746397715736699085),(254,1035923583082487942),(256,66498889527140998405496868),(257,56630687752199),(258,68726255362056),(259,53332153065480),(261,57430913231707798522593288),(265,139104932888801),(267,876624),(268,1153024870042583199),(271,51683154124870),(272,68726255534125),(275,30830818381368988665061396),(276,549493036447842323),(278,9298203974172413337733),(279,972864940955279472),(281,999919526551478414),(284,548888),(285,1806001728584532012),(287,851269400686370959),(289,990900232534524037),(290,67625804152854),(292,100612226949207),(293,1026924081684324520),(294,102266259734690),(296,29140346839060),(302,5111620359373792580683309211746428),(305,819741999438700567),(308,62129319977047),(310,1067456477390913684),(316,30239925592079),(318,33854018585804027250196524),(321,140749770711190),(322,1153060607593250978),(323,981897982155833478),(324,32989308690452),(325,1013431426019033128),(326,56628540219439),(333,831924723608170158329017245737),(335,74961850181559632980680721),(338,33853833920188962826453008),(343,1044962119425269896),(353,14905252968024146075666),(359,7748474768760792842387),(360,139104932921575),(362,8523220012051395698710),(370,222108194734179),(374,1031429330310701218),(383,9187550532977523703905),(384,218259904036963),(385,130306959974522),(386,104465886920854),(390,121503618965591),(396,4612172457768168833068),(400,8117549264022321381516),(402,9298203974172413665476),(403,563000535184474158),(404,105015844151461),(406,436871705521192977),(410,3910984495093021786156),(412,716156463324733575),(414,70126220356796744439488534),(415,1139548160517324962),(418,819711763540533302),(423,4612185974616713781292),(425,259996001346707454503537113305056985382918),(430,140754468765844),(431,6530877072654057218190),(436,508966138433347621),(437,9187491927350575947877),(438,77682560532580239504883874),(441,16980582562),(446,824242854582845526),(447,123314603001751481291939888),(448,262470492369517728868474404903),(450,3689794720588882346055),(451,1040432131183157383),(452,8449455562004655816817),(453,950348591616016516),(454,124804368744580),(457,8389378095),(459,1459221259950268420),(461,990910679035838597),(463,125358017388676),(471,495452589698260999),(472,12027736550504854511622),(474,125908847100037),(478,8389238854),(487,15053020595190753755202),(489,761192459464155222),(491,3800484172986658979881),(492,932334193106534532),(494,14647106646730057334788),(495,986377388634980484),(496,2150190453584401461496005454520324),(497,140750106345637),(499,1459221260285812740),(500,51132458631176),(506,8214613602077204696530230297436181),(509,508967238280781841),(510,69822218401816662583943220),(512,74357461319966529617059902),(513,56825859963046335435931780),(517,62129655373895),(518,8389271631),(519,391851654649405462),(522,4058707082415199346758),(524,99517145039007),(525,7584014415),(527,554654568070324189342400127112),(529,140749770604689),(530,51683154124822),(531,74357756490422701180641439),(539,454909196123938857),(543,508967237811183693),(544,140754468765717),(548,508960090045489169),(549,2271892347914856037619194541916176),(558,1751949738842415122),(561,454892702174330905),(589,441403896880578610),(590,32040076413527476763377691),(591,262472003489930288054682533909),(592,30831076779902308186267652),(593,2474706541639984282934696663859250),(594,170158797070203461017491916287379673071620),(595,99517749108905),(596,9224385468831423414431),(601,191323345518685),(602,51682885181459),(603,123615875086319827846053892),(605,4058747614811174461495),(606,136904701575337),(611,224307217989731),(612,1013431426019131444),(613,20771479616315401206964439781539463174),(616,139103523110999),(620,436896998114320454),(625,262472306053458114634320543810),(629,69219305189674169667272909),(637,65289263033043876968546344),(641,118760409899029),(643,9445854485756463677593),(647,213861857525859),(657,14499438108649850052614),(659,454892702644117521),(660,8412201745201760739369),(670,6913007695),(672,9187519004478375534743),(674,51682885427219),(675,47832447213575),(676,92365487071272),(681,454893802491289620),(687,463926292795285545),(691,7969709596305851031687),(695,1010192925890988672556984795202),(696,56631426015279),(697,6752224463798500114455),(698,12148146239),(699,8560329635047307403289),(706,980482667179540401472563265577),(709,13429734148748914294828),(710,876641),(711,307042076661112988414421516332),(715,1139548159980568724),(716,138554371571884),(719,62129319985231),(720,508963388110798895),(726,13503521126143398363182),(728,16040902862),(729,16040706222),(731,68726725271643),(747,124807321936022),(756,2535563673064706714421764238442528),(762,1153058410315186401),(767,100609542119447),(773,562979093835259945),(774,1040432130780577942),(776,138555311210682),(783,65287455058441276850929701),(784,563000534513369133),(785,16980582625),(786,43985028849689),(788,7181492262),(789,454892702577008665),(790,153825244147664717502069400768077677871108),(791,2213857015963320467462),(795,13503566162689428013134),(797,4228358193),(802,1751936540138848260),(803,463901000940683289),(804,1769950938648330244),(805,1787965337157812228),(806,140750106255527),(807,1751958533056086060),(808,1823994134176776196),(809,1842008532686258180),(810,9076622342513583448217),(811,15089733919008555704326),(812,108097937136992260),(813,3252501),(815,3186967),(817,3252503),(818,25994340335139282386731012),(819,120958896824467),(821,3318043),(826,3318049),(827,262472305868936625203332784144),(829,3219749),(830,3252517),(832,3350821),(833,138851157778465059468564646103657614475270),(835,3252519),(836,67076719501380),(838,3350823),(839,1769972931565568044),(841,1783483730447679532),(842,14352044320389790793794),(843,1819512527466643500),(844,1842030525603495980),(849,3350833),(850,14499618272979467206722),(851,14794766178158820032578),(853,8597155631329501946004),(854,4612140932571314167849),(856,75264155639649756528189572),(859,309513422898871268334912380982),(860,3350847),(861,67627347927078),(863,3219781),(864,3252549),(865,3318085),(867,3187015),(869,3252551),(870,3318087),(872,14942340130748496445506),(873,56631157776422),(874,14610298737421724516418),(875,122603130642519),(876,16913375373),(877,1040432131183337631),(879,463918595073040409),(880,3219805),(882,3318109),(884,20771337619641134942900394858547036164),(885,8560329678483520364679),(887,283753167957860360),(888,122407650351096630683951170),(889,68725986926624),(890,855779598054736017),(891,1134987379439861884),(892,88859811125191751070040070),(893,80273342496854),(898,6107619350),(899,21442624430087),(902,1035908187637710950),(903,14647012061239526465542),(904,1008886589873487968),(907,1040435979809554582),(911,810728206269186100),(917,103912238358629),(922,136904768684215),(927,7181492294),(928,105015575674934),(934,262474118076930293647676858374),(938,3468379712220525805572),(939,8154253593838028390533),(944,14832746629),(950,30238717452295),(954,2150098843603716459575852614696964),(956,68726255132717),(958,1013430327178821791),(959,8302025743848468373649),(960,486444288650321940),(961,12080611380),(962,62129319985239),(963,68010194893606654997422230),(965,13429734148748914237484),(967,65965089389670053909351535265074847765),(968,76171514145718918536790185),(969,17181942010),(971,17593863929873),(972,136904298873028),(973,69218973049173059629457468),(974,138003474841748),(975,999903583431549070),(977,2535581007852477043588900915265591),(982,1153060608130425048),(988,4575269945379467411500),(994,2150098844208105591415719610859524),(1000,508950742452011053),(1004,1491011),(1005,2150098844208105591415721020260358),(1011,391835709247488007),(1016,1117012568181407864),(1018,7268841412844082880644),(1020,9150409303414520447096),(1022,26391030824977),(1023,30240126918697),(1024,66498594654009828322672776),(1025,8560329705973257527465),(1027,1040432130780553366),(1029,1116972980930379896),(1031,70124191552762044587573382),(1036,1012666085185398941849200246788),(1043,8389255239),(1049,62125561405457),(1054,990910675546087557),(1059,68725315878991),(1061,1116994974048518160),(1063,123615875086324776118198292),(1067,56631157776466),(1068,139105000063164),(1069,9150598490336890331256),(1070,8389378110),(1071,95118830026900),(1072,138550613057660),(1073,108313439240333),(1074,12148162708),(1075,2535563663694092707814497113546774),(1076,2150098843603716500108249126813702),(1077,1071984270166614182),(1078,67077793439806),(1079,67624126308374),(1080,51682885394454),(1081,138003475005588),(1082,32989040254996),(1083,34088551882774),(1084,84122774044758),(1085,141303955292256),(1086,105014904504479),(1087,60480052568134),(1088,4612163453320310743092),(1089,454896551404675113),(1090,8389509214),(1091,463926290647785513),(1092,60479448473622),(1093,71939609694265668510605484),(1094,8389509182),(1095,135802303979668),(1096,9335115471767988977758),(1097,102266461036706),(1098,30240126828564),(1099,30240126607365),(1100,62129319575569),(1101,262470492037476332793191841836),(1102,138555177050236),(1103,12617949331),(1104,1010196854899879905402200621122),(1105,262472306053471627632829890626),(1106,120958427021460),(1107,423386197420032007),(1108,262473513614020486333089488900),(1109,55528894136325),(1110,463901001746030614),(1111,1117018609252900881),(1112,139102718148756),(1113,16040648878),(1114,8781695141206178586793),(1115,1121523316177797284),(1116,139104932503700),(1117,37783470270965980770877486),(1118,62129655570512),(1119,563012082741321825),(1120,120411020476564),(1121,120960775135253),(1122,6510305342),(1123,6308741171),(1124,136899466543252),(1125,9187334333252542603411),(1126,1040432130579177619),(1127,140750240465058),(1128,8389361724),(1129,8389492796),(1130,12617900199),(1131,118757524570245),(1132,3800466176180469702681),(1133,53332153090118),(1134,136905708339353),(1135,2271904730338006202848682145497134),(1136,47833319546887),(1137,9298203974172413624516),(1138,563003286044147789),(1139,9298203974172413624453),(1140,32989040255012),(1141,563012082606768164),(1142,8302016732799110881332),(1143,137453853434015),(1145,34088551882790),(1146,9224412492627606724791),(1147,105015642619928),(1148,125906632220841),(1149,8389492828),(1150,62128917299292),(1151,486444289657053225),(1152,139100301500468),(1153,62128917282848),(1154,423386198426705945),(1155,436896997308817433),(1156,2535581007852477025574502607208514),(1157,43985163067417),(1158,140749300842655),(1159,55312968442354950076031046),(1160,508960090515251217),(1161,139104933036185),(1162,67102135280663800927477910),(1163,436871705521209361),(1164,10603995231),(1165,38487470710809),(1166,563017029805252677),(1167,824258249289400444),(1168,247727118711201797),(1169,6241755206),(1170,122407908677572906661281858),(1171,12818792558),(1173,508960088904769561),(1174,8117364618637360636044),(1175,104466222489745),(1176,1121496924475875478),(1177,123707340062832),(1178,8560320698771720159240),(1179,7584096323),(1180,563009333827764284),(1181,103915996954786),(1182,123709958062288),(1183,68726724984891),(1184,103366375415941),(1185,1787980734951243780),(1186,139104933036264),(1187,1126035161940942995),(1188,990895282383364229),(1189,116011228913830),(1190,92368640614409),(1191,8302016714654820188293),(1192,103366375375007),(1193,22542136057876),(1194,990912327162519700),(1195,1013428674287050900),(1196,12751183921),(1197,391858252256043033),(1198,2068969203979667413389927084244996),(1199,563017031214735452),(1200,68727060865116),(1201,136904298406012),(1202,1765445692438265902),(1203,563003285842878496),(1204,51133398310982),(1205,13826056326),(1206,30240126844950),(1207,118761349423125),(1208,2150170653798176453410861072367660),(1209,62128917299232),(1210,936845491127328910),(1211,1044961022799282309),(1213,12752167088),(1214,22542136057878),(1215,2535581008154118112601959209320494),(1216,609136625549358370994986082329),(1217,125908712800453),(1218,1031448024223162516),(1219,62129655062545),(1221,53332488675408),(1222,12282224787),(1223,727939572700690847966047551493),(1224,131400028921943),(1225,121504424476780),(1226,1108009767241474203),(1227,563017031214342189),(1228,84122707066889),(1229,2535578531065556493629093774336044),(1230,609128766018722270408799862928),(1231,34156065568772145859969028),(1232,12685000866),(1233,67077793366063),(1234,1121496924475875481),(1236,1044961022799282285),(1237,123615100264526885496700934),(1238,14765555859),(1239,1035926876180766772),(1240,26391030841369),(1242,495452589698629654),(1243,1153025970359517329),(1244,33551491928950896100589612),(1245,62127104729096),(1246,67077793439838),(1247,140754200477921),(1248,16712122593),(1249,1121523316177813670),(1250,563009333827960868),(1251,454892702778163205),(1252,103915996954748),(1253,20771479608896829021816516559608692782),(1254,239579557974491261841817465982200379195436),(1255,62129319895078),(1256,68723168157741),(1257,17614319690375608294463698737041571844),(1258,309517654729616802386408996930),(1259,508966136889974829),(1260,12148162713),(1261,68725852823612),(1263,574474000446768720772995268740),(1264,51682885623830),(1265,508963387439767593),(1266,486445391383273513),(1267,609138741206458775315741474950),(1268,972877035583119493),(1269,843843),(1270,140749770719394),(1271,62129655570480),(1272,1153045214363582623),(1273,563017031214735420),(1274,68725987008559),(1275,140754200363191),(1276,51132458410009),(1277,563012082606833700),(1278,47833252306965),(1279,118757524684933),(1280,118760410349661),(1281,136904701681880),(1282,8264857501485405077600),(1283,62126970511368),(1284,62126970707985),(1285,2150098842696874520912291057254404),(1286,1153021021282099345),(1287,140748361293969),(1288,71937838568131166416920721),(1290,463901001544704022),(1291,4612194981816908029993),(1292,508929300431577105),(1293,16711999713),(1294,9224227824150620029087),(1295,3800421122591875735577),(1296,7517036615),(1297,56630687973398),(1298,9076843046387410083975),(1299,2029367053930694230052),(1300,8191210148874180280455),(1301,55531847393350),(1302,118759873749145),(1303,68727060881502),(1304,124807187701924),(1305,1787965337627672585),(1306,67102393544082534356435089),(1307,118478493705750165850341382),(1308,508966136889843753),(1309,126455917699124),(1310,756683903913345044),(1311,1040432131183132807),(1312,121510062096436),(1313,896320791733649543),(1314,33539064520726),(1315,1040435979809603759),(1316,1040435979809628310),(1317,33853686508386851798302724),(1318,999899734335545494),(1319,56631627399206),(1320,990895283725615249),(1321,1787984033016807494),(1322,684626311486185496),(1323,463924641380319239),(1324,71939277558301698171330705),(1325,136904298922167),(1326,1134986279256465449),(1327,1035907085977919529),(1328,1026899886588960809),(1329,1153018273174143135),(1330,1008906932986232928),(1332,972892978501812357),(1333,135804182798469),(1334,100616455315609),(1335,972878135497531540),(1336,815249949449183366),(1337,125355601207437),(1338,99517749076101),(1339,14905478179345219928108),(1340,62129655119889),(1341,463904850171043881),(1342,508929300297359377),(1343,454896551270432809),(1344,8523251549349388402833),(1345,454892702778335252),(1346,8117233976859939176518),(1347,4612194980714644938793),(1348,103915861745684),(1349,8117427669032143896721),(1350,307041169856090339245696843842),(1351,1026941673937477800),(1352,62128917086216),(1353,9445872512250003554485),(1354,12027736550504988786756),(1355,102266460979345),(1356,14647012062339038109700),(1357,123314603042287727034376258),(1358,1139540462862303411),(1360,563008233846571060),(1361,22541666271252),(1362,14765719699),(1363,810740851927998516),(1364,8412530502476195242009),(1365,7584178224),(1366,1135043460573151420),(1367,26391030824985),(1368,62129319895062),(1369,1107986125593763990),(1370,47832917008403),(1371,34088551653395),(1372,12819292246),(1373,4501460462632102674469),(1374,15100747912),(1375,1747451636101980164),(1376,8191210140077483237511),(1379,16711581748),(1380,1026918033095172228),(1381,37480611536681379444654146),(1382,37480611545690227966836802),(1383,120960776290485),(1384,486444289657118765),(1386,4169419068205819101221),(1387,8187682863),(1388,53327991848977),(1389,3691388975),(1390,391843407506776071),(1391,7674638255618497020039),(1393,309519165997544756919495245870),(1394,7584178256),(1395,391843406902665236),(1396,138553766846531),(1397,1135043460573134897),(1398,16912310332),(1399,68727060865084),(1401,15089828501747556081668),(1402,1139536064815792276),(1403,1026941675413930165),(1404,8389484636),(1405,563017031214538821),(1406,68725651243067),(1407,1026941673467609241),(1408,6308634671),(1409,81915763957768),(1410,1297059234885861385),(1411,486444287844851717),(1412,53331481591816),(1413,8560320695475333529748),(1414,548905),(1415,7181475876),(1416,11252991316006586122306),(1417,756672915240050728),(1418,47833453633555),(1419,16040706239),(1420,454917440850272261),(1421,1130538759152394406),(1422,55531578957860),(1423,18777495591306578706251749383349805062),(1424,876638),(1425,56630687506451),(1427,12148048020),(1428,67076719501344),(1429,563017030409003053),(1432,16039788606),(1433,33539064520742),(1434,22542538678277),(1435,123314344747334449559617602),(1436,88859848194340626935234600),(1438,108099036849946628),(1439,9297974246605583335548),(1440,90712930852872),(1441,71335183677961894102401192),(1442,68177841807427),(1443,16980582553),(1444,1008905832266203190),(1445,7382483003),(1446,20605184021130399021559869065257959430),(1447,2271899778577775274351287710793772),(1448,609136625549358428167443202070),(1449,119860593524822),(1450,1499317),(1451,16040018014),(1452,1008906932113825888),(1453,56629546967087),(1454,1026939476390346884),(1455,887268506998317097),(1456,14942340134597927993410),(1457,14610298741271156064322),(1458,563012082606932016),(1459,53332622385169),(1460,1459221259547115524),(1461,14462706768234515324934),(1462,9298280510074089603095),(1463,9076843046387410649222),(1464,486444291670548557),(1465,1135007721545826428),(1466,8560320674033044865186),(1467,126454441320559),(1468,9297807599672186118169),(1469,990904630581035153),(1470,7674638264415529607308),(1471,6493970066010503446663),(1472,16040730798),(1473,68726255534157),(1474,2072757),(1475,3800452665382661316630),(1476,144296838723706290810476723457673614475268),(1477,118757524660360),(1478,655427),(1480,62129789829217),(1482,563012083211083824),(1484,139104933036248),(1485,508966138030718993),(1486,972870438916137095),(1487,972864940955279495),(1489,118757524668551),(1492,9335178522162772713645),(1496,824227458198544471),(1498,84122707042437),(1499,1121526065091354820),(1500,6752265023136403062824),(1501,9187519006128649724039),(1503,855787295776981137),(1504,1121527164602982497),(1506,140754200355045),(1507,62128715882575),(1508,2150168177918503742550628370685956),(1509,1153024871183433873),(1511,62127776047141),(1512,62126970576913),(1515,62127104794641),(1516,125906229543045),(1517,563012082338471968),(1519,999903581552459799),(1520,68726054076466),(1521,1121520017173348568),(1522,120960776290437),(1523,62129319977008),(1524,1076480171736342663),(1527,1121520017173348505),(1529,8389156914),(1532,1013431976714764369),(1533,68727060881470),(1534,5839020054),(1535,103366241173657),(1537,77379554463060768196911254),(1541,1121520012542263444),(1543,1153058409308528856),(1545,1010193228270035550899649757250),(1546,136904768757913),(1548,74357498236005669179801735),(1550,8560081976655523029127),(1551,62128917241888),(1552,846773498512949407),(1556,3800421130838347161625),(1557,139103322226904),(1558,62129185644621),(1560,123709555359892),(1563,47832447107091),(1565,15033098307),(1566,846761402274291845),(1567,423386197419933721),(1569,1031424932129874068),(1571,140754200477849),(1572,136905708282072),(1573,1108001519562055830),(1575,1040432131183288470),(1577,262474118076966323544475885574),(1578,423386197419933718),(1579,990904628299333777),(1580,1013422626436186257),(1581,16040706225),(1582,12148088985),(1583,1040435979809603750),(1584,62128917282903),(1585,170161456337575601869779096912309474443270),(1586,262470492037476332793527459884),(1587,14496768150),(1590,563017031214538822),(1591,8412706208290927378564),(1592,3579091732649788776471),(1594,1121523313090568342),(1595,423386197889835030),(1596,423386197889835033),(1597,463918594066292761),(1598,262470492369517728866528059396),(1599,563017029805056045),(1601,391858251249393671),(1604,123705326993544),(1605,140750240579633),(1606,1026939474309972100),(1607,563012082741289047),(1610,62129320009815),(1611,121502545199184),(1612,279807395833728110513388732462),(1613,508963388580618281),(1614,563012082607030308),(1616,12752224305),(1617,67077592064087),(1618,68726859505751),(1619,972870438513442949),(1620,123705327009940),(1621,53332421533776),(1622,62127776063527),(1623,98414478770258),(1624,7382720599),(1625,262472003526792244406432153644),(1626,8707854109071898083473),(1627,124809335308436),(1628,53332622811168),(1629,1121522215793647785),(1630,136903760986136),(1631,1121523865060425782),(1632,15435948111),(1633,136903761199128),(1634,252559716987521837668862312452),(1635,8781695141205171814550),(1639,2028404386586195586886435954900998),(1640,62129789739056),(1644,495452587550883862),(1645,56628540252207),(1646,1044931881915957381),(1647,130306893258900),(1648,32040076413534073967444034),(1649,67077793480783),(1652,9076870067985173766183),(1653,391847256133091353),(1654,100617462030469),(1655,62129655357488),(1656,391847256133115929),(1657,10847144930335655264275),(1658,454892702644117512),(1659,860235361274994713),(1660,2150098843603716468584700197396484),(1662,68725987008574),(1663,26391030702085),(1664,563003286044237904),(1666,16980590828),(1668,8560217101137689780390),(1669,6641544022998964535348),(1670,118478493701241618152095750),(1671,17614096554156082120614521895129235460),(1673,499951789131743254),(1674,123705326895237),(1675,68723436593188),(1676,14647174208971610841094),(1678,391843405828882449),(1679,67077122302031),(1680,30225949706249592599789572),(1681,2150170652891555898194179481714692),(1683,6912958551),(1684,119988322814685248619708420),(1686,68726724976693),(1687,222657547345936),(1688,32040076255883895471611920),(1689,20771378196846996932004104412875571244),(1692,62129789599789),(1693,2150158270771006118243477641109550),(1695,563017031214809165),(1696,74357719601440902302277839),(1697,490917101146767368),(1698,140750106321055),(1699,6308716599),(1701,6308732987),(1705,14610330271413866733609),(1706,18777495598732707489532599266479063046),(1707,1035923583082487951),(1708,14905446627756126617644),(1709,307042076661112988413951754284),(1710,65894242622850078675615876),(1711,1130507972356915350),(1712,56631157776439),(1715,9297875169613139968124),(1717,855784545655709831),(1720,1035947774888738918),(1725,6494042131301458346120),(1726,76472675441733133778714769),(1728,105015642783906),(1729,10847144917140509089798),(1730,7382458423),(1737,1153060604170485919),(1741,8264965591174996852832),(1742,67077793103919),(1743,8302039248048468779060),(1744,490925348289396781),(1749,9150409306713055330424),(1752,9076843046387410387110),(1753,623991905946860888497117528197),(1758,62129319952471),(1759,1139547607204700322),(1762,1116971880478351369),(1763,9150301217023463555192),(1764,9150598493085333971064),(1766,9445872502353861918882),(1767,716156463525953590),(1768,8412404431376664789092),(1769,8560329677933764706449),(1770,136904768807137),(1771,136904701649065),(1772,67077793480751),(1774,846776247426293908),(1775,815247201408401556),(1778,2292164849161604518157858751168516),(1780,13745371906055),(1782,1044962114592628775),(1785,91812912316438),(1787,1121531562515169449),(1788,1153058410315161769),(1789,574473093641755076055350427813),(1790,1153058409174204585),(1791,6715412059136742711350),(1795,120956212314173),(1796,4575269945379467411493),(1797,4575269946479180365861),(1798,53331011706888),(1805,131397948465174),(1809,508960088904769553),(1811,1459221261091119108),(1812,139103322210466),(1813,120958896709765),(1814,779213455915909267),(1815,6862963503626974257287),(1816,1153057856666656888),(1817,108309479432200),(1819,1153022121666142361),(1821,508967235126427693),(1823,8301967182756440096913),(1825,972878135497531528),(1827,75264081699513687138377782),(1830,125358352932996),(1831,238718270792957957),(1832,9445746397716005118097),(1833,633900261816956547207403921528),(1834,62568626536596447358476422),(1835,12818694238),(1842,16980312211)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677677 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1243d383fd0fa5 0x2b1c3ea89010fae 0x13cc1f586188093 0x15cc3ad40d3895e) (w 0x28ec3e389af136a 0x2212024c0490f9a 0x160c51c41a596c2 0x234a188cc65049f)) (q (w 0x34c5718c6513ae 0x22041ab83590836 0x1f3c3e9844310ba 0x1f0430084db0f86) (w 0x1f1c48087d70092 0xc6e56387d50f92 0xc6a1fec47f0ba5 0x46c6f444f1891a))) (q (q (w 0x170c12a80bc8a3f 0x13c463340bd8b7a 0x45408f873b09e3 0x272c22b84850a9f) (w 0x134c6cf8d4707ca 0x169427687c30f9e 0x1f043ad831b0b46 0x1e0c3e987c70092)) (q (w 0x22bc5cf871a8ae7 0x2b1c3ad8aa70f4e 0x4240aa45b98fa6 0x3e40ab4155810a) (w 0x5560aa871f0b83 0x42465388af0f4d 0x55438d85c10e3e 0x5563e98ac70b72)))) (q (q (q (w 0x17642178e550aa9 0x11e423a8a410992 0x4bc0848ca7073a 0x1d6c2cd81551a16) (w 0x144418d80490ae6 0x2b9c0758c3082ab 0x2542ec85590f4e 0x144418d859b0aaa)) (q (w 0x132602487c10f8e 0x73c2dccd13187d 0x55439d811f0992 0x55602487c10f8e) (w 0x260a264c11f0b71 0x23bc23b88ed14b2 0x22bc075871b098a 0x17642ac87a715ce))) (q (q (w 0x73c2aa80950baa 0x554246873b0992 0x1d6c18d859b0a22 0x1243e085730f8e) (w 0x256a0aacac70fa6 0x17342e28521076e 0xcd4110877904ae 0x123439d811f148a)) (q (w 0x1f3c2bd8aef0636 0xede02487c10fa6 0x2cac19a854f1489 0xedc28084310b8a) (w 0x2bbc2bd895f0956 0x1f3c2b981550f96 0x1e0c30080490f82 0xc6c3e387d30b4a))))) (q (q (q (q (w 0x13842c189d482ab 0xede3e38cb31962 0x34fc1ab8359110a 0x1f0c3e78155111a) (w 0xc6c27680490f82 0x5563c186010fa6 0x13b43e187cf076d 0x180469f83b78636)) (q (w 0x2214446835906ae 0x1243e08a3b0fa6 0x13c20aac78302aa 0x38c207873b022a) (w 0x1f040aa83a10f8e 0x87c3e3440f8092 0x1f0c3e783bd1396 0x5541d0831b09da))) (q (q (w 0xd5c3e985a30b4a 0x1243e0840f0c62 0x1f4c1db888482ab 0x223469f835706b2) (w 0x1243e0860102aa 0xba2024c7830fa6 0x289a07bc2c901ee 0xd943b1415583a2)) (q (w 0xc6e1f6891c843f 0x9721dbc7891341 0x310c676891f01fe 0x9763d288f91126) (w 0x210c207c3a70dbd 0x1d4c3d28b750ab2 0x7ac37b44f190c2 0xbac53a89c901fe)))) (q (q (q (w 0x73c17d82b705ce 0x21843a9811f09e2 0x2cfa0f5c1bd005e 0x1e9449d8ddf113e) (w 0x153e5aa87ec89e3 0x6f40f5825d0fd9 0x2dcc18241eb805e 0xb1467684a71b02)) (q (w 0x1fb212ec02f0f4a 0x210c1d3825d0dbe 0x97601788610ea6 0x377c39880eb1a39) (w 0x1d4c3d282a70566 0x15ce017857510c2 0x326466283950a35 0xea42e782bf1b3a))) (q (q (w 0x38c17e82f910de 0x20e42b98c95156a 0x1d4c406811f03d6 0x137c0ff802f10c2) (w 0x7ae017885309c2 0x129e16284a7018d 0xbc3d281111bbd 0x47c2ba8c768a37)) (q (w 0xa9c0f588610ea6 0x1e9425387ed0a36 0x132466c41eb805e 0x1d4c08f81cf1086) (w 0x7ac12e802f10c2 0x7a40f784f0894f 0x7ac12e84a70fda 0x44443241e9805e)))))) (q (q (q (q (q (w 0x24ec0e182ee83d7 0x207a12ec36510fa 0xd54430875319d6 0x7ae2a781eb056e) (w 0x1cc2253c64b0b09 0xdc454b885314fa 0x67c43087530f4a 0x44417482ef058e)) (q (w 0x7ae3df81eb0686 0x182415f83570639 0x146e2a38adc89e3 0x2a3a2a3c5570aed) (w 0x1d522a7c343061a 0x24b46bd4573914e 0x12fc4aa45759342 0x181618d889a8b73))) (q (q (w 0x2a5c158887d0f3d 0x1b7e07c80fa8d23 0x282a384c4c10735 0x161c4e6471b8582) (w 0x220c66d829704aa 0xf5e30083d713ca 0x1dba38fc3430091 0x241a39dc1151262)) (q (w 0x3f407d475b8a76 0x50c1064779821e 0x45c08d8869112a 0x76447988ad06ae) (w 0x12a627284a88ef7 0x274442e80d318c9 0xa3414047838c02 0xd6413c85a903be)))) (q (q (q (w 0x1e564908a9883bf 0x2bf2140cadb0501 0x6a4433479f8662 0x291413b8e088f4f) (w 0x11e23e0c2fb05f2 0x185e255861716be 0x8a2141c283119d 0x32cc42e4229857a)) (q (w 0x15c02a83048f87 0x1f265aa80488f8f 0xccc469825905c5 0x207c0f481ea8f97) (w 0x7060e0810683d3 0x20423e6c02f1029 0xbc40947cf805e 0x1f5634789648fa7))) (q (q (w 0x391c65147d790ba 0x1fa43f687df0c02 0x2f143ee863d0c82 0x14b41cc8598901b) (w 0x7242ab8511116e 0x16cc216897490cb 0x9b2433c23d1702 0x9ae42f852d04d6)) (q (w 0x343a136c05f0309 0x264417f485f81de 0x2eea437c5570a22 0x333a440c1f91486) (w 0x31d2453c2df01da 0x63c4a345418a82 0x90411e85110bd6 0x2d0a0c7c01510ca))))) (q (q (q (q (w 0x14442a045998b32 0x239c0c783d891db 0x16cc45983d11776 0x18f400885570a22) (w 0x22044b5418f978a 0x7d42d782911386 0x345b7418f831e 0x238c13381c907a2)) (q (w 0x14442f58bb7116e 0x18444a343d98aae 0x166407d83db0482 0xe641ce81f912d6) (w 0x63c1ec854d0a96 0x542ab85110bd6 0x20b20c7cbc50c7a 0x63c4064241913a))) (q (q (w 0x15020c7c80d11da 0x7c42f583070bca 0x442f5836c87b3 0xdb62ad89f703e2) (w 0x37722a0c2650191 0x150412681cd063e 0x15404689df01ba 0xdb466e82250456)) (q (w 0x10b45c081f10022 0x200c2f28c4f162e 0x63c1ec82911166 0x54415740558ab6) (w 0x17946278055011b 0x1cd414888b31006 0x31a02ac3d90ab6 0xdb4112880f0a82)))) (q (q (q (w 0x10740f88011011a 0x156c39a896b0852 0x22d4663886b00be 0x1562ad81f100aa) (w 0x15400884190eb9 0x38ac333801e811b 0x7b46fd8dd2818f 0x1bac06383471342)) (q (w 0x5462ad80110566 0x307c0c3871d0eba 0x1cf422184f30956 0x63c2ad85eb11ba) (w 0x1f7c26d808d0fd2 0x15602a87dd00aa 0x23607780ed096d 0x1520f1c0ef03c5))) (q (q (w 0x14d465f40558916 0x185a02ac0550ab6 0x6a44e2878101d6 0xa464d1889a8457) (w 0xe2a157ca6916b9 0x56c5d1871d010a 0x12ac23c838f1412 0x123c22184db09e6)) (q (w 0x1f7408282af08c2 0x1ea40c78011091e 0xc7e3f487df00aa 0x12bc31283951791) (w 0x136c20d84f3095a 0x1f943ec84d10fda 0x1f743d484430fc2 0x1fa43ef831f0e7a))))))) (q (q (q (q (q (q (w 0x17ac4e0818f00aa 0xdb62458a5a863f 0x8021eccb1d19c1 0x12ac35642018352) (w 0x4dc51f42018402 0x24ec4a0889f01f6 0x10a616280110db6 0x291a216c36d063d)) (q (w 0x4407084b786c2 0x43c61e40e1858a 0x2d45df80fb02ce 0x1cb43b78363131a) (w 0x12dc00889a1030e 0x20a439d807d029a 0x1543dd831f085a 0x1d3c4d2876e8a83))) (q (q (w 0x213a2a0c31f0a82 0x10cc1e7808d811a 0x13d427b8cb9095a 0x2efc5b3872c8a97) (w 0x441b182dd065e 0x1eec0d4876f09b6 0x179c08282ae8b33 0x20d42cc874f1986)) (q (w 0x20a42a082cb056e 0xc7c21680e10092 0x38640d818f00aa 0x314a157caa90091) (w 0x118c108827100a2 0x6a4221807d0786 0x14d425681388a83 0x106c22184af0c4a)))) (q (q (q (w 0x20c43fb898b00fa 0xb4c09f80631072 0x63c40980e10886 0xcc419985408273) (w 0x110c29a8217150e 0x148c686421781c2 0x1f40d4892b0752 0x110c29a8b8d0296)) (q (w 0x1104551454180fa 0x85c2a0881f0c7a 0x11060c780e10272 0x3ac40f863d06b9) (w 0xd8c1a3820a86bb 0xd7403187730c1a 0x1f409f82d30022 0xadc541420b822a))) (q (q (w 0x4fc169806316da 0xd246a2876286bb 0xd7440f860d0c7a 0x4422081150416) (w 0x4e410b81a9063e 0x21400f4139831e 0x23240ad8ba3025a 0x1d8a042c105091e)) (q (w 0x8ac543420b8262 0x207c1aec57b042f 0x11063a18cbd1226 0x1a5c25784ad1249) (w 0x110c30089a309e6 0xccc19889190a83 0x8e43b9876b150e 0x136c59085408b33))))) (q (q (q (q (w 0x8e454383330662 0xc140fc801e8a83 0x123c09888cb13fe 0x16641b185410ea6) (w 0x11062f5844109a2 0xad22a0c3631ad5 0xdc4715817904be 0x97e08780111342)) (q (w 0xc7c07081390881 0x27fa220c18f00aa 0xd1c00f83750be6 0x175c30681f905fe) (w 0xd8c09888cb060a 0x1d1c442859b0ece 0x134441c881309b6 0x63c09c84411026))) (q (q (w 0x38418f80550022 0x4e626887ae803f 0x41455284fb08f1 0x123c2a484f30956) (w 0x12ac12f42ff8886 0x2a0412384f31772 0x1d642a48363177e 0x1ce400881870e32)) (q (w 0x110c2a484f68883 0xbfc577832f0882 0x4e43df831f0886 0x63c00f87b301c2) (w 0x7e18f87c900aa 0x20f209cc4290ec9 0x56c04786190956 0x123c04281051746)))) (q (q (q (w 0x1344120857b0c02 0xc7c07088211022 0x7c216818f00aa 0x24c412f8d9a810b) (w 0x179c25b876506c6 0x6a44fd838f08ee 0x1e0425580eb0f62 0x1243d881a9138a)) (q (w 0x15ec02a831f0272 0x63c00f882101c2 0x2c4084055885a 0x4e40428055105a) (w 0x7e216801f063e 0x109202ac3a3008d 0xa9c112408589aa 0x44459340e183da))) (q (q (w 0x5320c7c0490273 0x17ac4c0425f823e 0x27845e442ff803e 0xe6a18fc57b03c6) (w 0x12221cdc0130ec2 0x2f02214c1230752 0x18042bd874716ae 0x10b6300861b09b6)) (q (w 0x1f64220c41b18c9 0x12bc42e874b05e2 0x136c00f84f3095a 0x10b621683330886) (w 0x13ee39b84190e65 0x122c3a2842d0e85 0x2c3a9874f097a 0x10b63a184fb0092)))))) (q (q (q (q (q (w 0x168c27dc9971a65 0x12b42578ca50b4a 0xbc43ec844309e6 0x15ec26d8601003e) (w 0x17ac46e842c8b33 0x3054408442d8ab6 0x19245b546178e86 0x17d632085f48d5b)) (q (w 0x1b6e2fa88dd0e89 0x1cd64148cc31891 0x1cde2bd82170f61 0x1ac408589e902b5) (w 0x123c39b80490217 0x1cd450d87451042 0x10b42f586db0aae 0x1b6c2ab82128e6b))) (q (q (w 0x1cd412089130e8a 0x7ec28342138bd6 0xccc25241fb8922 0xb74252c2f10fb2) (w 0x1b6e4bd80488a0f 0x359c39ac30d1079 0x319c082815b0ee6 0x123c5cc881f10a6)) (q (w 0x13ea39bc2130bd6 0x15ac2d185a50c02 0x1cee17887d9194a 0x414358803f08f1) (w 0x12b4257873b0092 0x7c26d84f30956 0x15ec1098443085a 0x12201fc737091e)))) (q (q (q (w 0xfc3d7810b042e 0x1cdc247842d0af6 0x55c39a8dd0807f 0x204c082815b1746) (w 0x84c2478a03007e 0x23c0108a4a807f 0x41408a812f02b6 0x136c3b7822f18ce)) (q (w 0x14d4247803f1036 0x10b400f82f10fb2 0x179c355403f8426 0x42e1a1811105d2) (w 0xb443a9886f0425 0x1d3a10bc03f0aae 0x1d4c109874b0b32 0x85c3a3804909a2))) (q (q (w 0x1d3a117c42d007e 0x10b410b822f0a9e 0xfc3a18213007e 0x84e22f88c0807f) (w 0x15ec49c861f11d5 0x8be1748048842f 0x13da081c1030091 0xa4c06442d1959a)) (q (w 0x1d8a216cc5b0b66 0x4c6ae44d1823e 0x179c23481e68027 0xa1e00c828683cf) (w 0x1242f5810b0bf5 0x7600e82868217 0x182143c43d079d 0x2d42030c54d11aa))))) (q (q (q (q (w 0xbc420c8061084e 0x1d941a1811f0022 0xadc00f803f0bd6 0x4441a182e90bca) (w 0x29f439140618092 0x156c2f987b11796 0x20a4008803f00c2 0xb1c09c819f0216)) (q (w 0x124088834305d2 0x10661ca852080c3 0x11a62a884270a99 0x44c07f81f301f5) (w 0x28c40088ddf1b62 0x3fe00880e11276 0x2b9a030c0611021 0x122c030411381d6))) (q (q (w 0x135c4bf40618216 0x3614442835909ba 0x206c30084430c6a 0x2f0431e859b03d6) (w 0x1f640ff8aa9178a 0x18401f801f05e2 0x224a0f5c7af0092 0x153e43e8371143a)) (q (w 0xa9c2f28a25016d 0x377c17480fb048e 0x441a18111113e 0x17ac2ad80ff0376) (w 0x3fe02481eb016f 0x3fa05bc0b70091 0x7c01f80610aee 0x4e412583e280c3)))) (q (q (q (w 0x1842ab85f30686 0x1860858049016e 0x4a05bc4d51a01 0x168c57140138032) (w 0x3fe3c483728033 0x4fc03082d300c6 0xa3c684410b807e 0x4e62d98c5b014e)) (q (w 0x1b5434985ab0c71 0x3bc54141eb96c6 0xae428382fa8497 0x12940768a82851f) (w 0xa9c6fd80e085d3 0x1e02070c23d03da 0x1314726847901d6 0x117c1cd43439026))) (q (q (w 0x15ec1a18be5021e 0x243d7881b1026 0x122c25e8c0f0a12 0x42c40f8061098a) (w 0x25f43d743438c82 0x11ac3334373807e 0x7cc3c889a10df6 0x4e423483d10b5e)) (q (w 0x42c2f584bd045a 0x2f042ab85110f12 0x61209cc3431022 0x18042cd842b124e) (w 0xdcc08a810b103e 0x1d8c09c89e700b6 0xd0c4088bc10aae 0x17ac00f82f10a22)))))))) (q (q (q (q (q (q (q (w 0x4e44f381f70b66 0x20445e085570ec6 0x7c17885110686 0x17ac3b184690bd6) (w 0x16e1a185570a22 0x3064432869110cd 0x279c00680a9084e 0x61c3b187210272)) (q (w 0xfc00f82f10bd6 0x1e24085806105a6 0x20445e085570a22 0x54202dc05b0686) (w 0xb4c23187af1326 0x1843b186010af6 0x204c40d810b103e 0x20440c3872100b6))) (q (q (w 0x73209cc03f0686 0x894236838d1c5a 0x11a40a886eb19ba 0x17ac2ad84bd0566) (w 0x206c030876305a6 0x20440c3872100b6 0x4e40e7803f0686 0x1ebc1748a8682a3)) (q (w 0x205c15c813902a2 0x42c40f857b03c6 0x206c00f805b1026 0x7aa09cc03f00c2) (w 0x240c1ac84ad095e 0x1f6419983310d2e 0x1944325861b05e2 0x78c17887d901da)))) (q (q (q (w 0x36720a8c6010af6 0x34a434941cd86b2 0x54430d83330662 0x7340f182f10fb2) (w 0x4e43b6857b0c02 0x42c40f801f00c2 0xd0c408803f102e 0x16e02d88131036)) (q (w 0x4e602d856b1949 0x28da0a8c11f12f9 0x52403581cd8a46 0xae417887d9029a) (w 0x16c29a8151023e 0x546030801f007e 0x15da0f1c5571ba9 0x7ae01f801f0ab6))) (q (q (w 0x1f64349878f15cd 0x47c17d81d105e2 0xd5c67841f78572 0xba634a8abe844b) (w 0xae4305822503ed 0x2e440f18824844b 0x8942b4856b1062 0x18402d803f003e)) (q (w 0x16c2a3801e844b 0xd544974343807e 0x156c0708cfd1342 0x61c1a187b30e4a) (w 0x544008806105a6 0x546112803f00b6 0x38432089a10431 0x1d9c2ad806105a6))))) (q (q (q (q (w 0x8943d988210022 0x9ac201421982a2 0x11844d080e701fa 0x11a40f981ed01f6) (w 0x37e4320822d0eca 0x18416982f10bd6 0x1444008801f0216 0x78c3d840e78aae)) (q (w 0x8940a8821901ce 0x3846f98db081cf 0x18415c82d30bd6 0xfc02d801f023e) (w 0x1662070c0e70a26 0x4e602d80610272 0x37543d8854905fd 0x38602d803f01c2))) (q (q (w 0x1820a8c4af063d 0x1edc073805b0b32 0x78c2fa87b083c7 0x8666eb81e38bd6) (w 0x153c1568cf706e1 0x2bbc3b28011065e 0xfc02d8061003e 0x86407085e50bba)) (q (w 0x38607381e30272 0x2423c83f30039 0x3ac26289f10a12 0x742278a3c8273) (w 0x13144f885090012 0x122c3ac8139023e 0xfc02d801f0c82 0x13ca09cc0e10ab6)))) (q (q (q (w 0x110c05b84db02a2 0x156c3db81390f62 0x47c17887d901c2 0xfc02d8061003e) (w 0x12c457c40e181ce 0x3b458787748273 0x182c1258a830662 0x3840d48a8708c6)) (q (w 0xae417887d901ce 0x386030801f007e 0x92c0d480ed051d 0x47c15c80e79506) (w 0x3841a1824082a3 0x7ac12041e38216 0x7ae02d810b01c2 0x192c0428d470b09))) (q (q (w 0x1f6426d846303ae 0x81c125884d05e2 0x1efc54180ed00fa 0x20e402d811f03d6) (w 0x42c070824103c6 0xfc030801f0572 0x384085885281c3 0x20d41258a4a8217)) (q (w 0x1f6429a85770aae 0x38408f82b905e2 0xfc030805b09b6 0x156c3dd41e3803e) (w 0x368430d41eb81c2 0x7ac2bb42198666 0x16c01f801f03c6 0x896070884483c7)))))) (q (q (q (q (q (w 0x7de15c860b03ed 0x182c43a878f0d25 0x8b615c82f10fb2 0x78c0708dd51051) (w 0x7ac073883483c7 0xae411281e30aae 0xfc02d811f00c2 0x7e08580e1003e)) (q (w 0x1c6201fc4c51549 0x283c3dd82971132 0x7c3da8777121a 0x2ed202dc6410eb2) (w 0xc8c30840618262 0x26262800881c3 0x39e145898308e1 0x7c3da82690f5d))) (q (q (w 0x16e3dd805b0f62 0x42e2bd8581004d 0x78e0e1834105cd 0x52a0f5ca2d0091) (w 0x2582112c07301de 0xd644e5424b99c2 0x22346c28d3f09c2 0xb9e3008cb1110a)) (q (w 0xbfe2d28b010b85 0x66a18fc63f0f59 0x1cc03583b9162a 0x44608880488337) (w 0x122191c1050e71 0x174410c42c98592 0x123408487088683 0x267c26f824a8687)))) (q (q (q (w 0x2bec1d48d210836 0x18042238bd10786 0xef41258b6886e7 0x148c4a183a909be) (w 0x62c33786710d7e 0x3b43dd841b06e6 0x1edc3d5814b01de 0xcc453b437389da)) (q (w 0x18044cb89f31826 0x137c69f83ce871b 0x345c34b83930b4a 0x194433f838d0366) (w 0x265c08e811915e6 0x19bc0c5438d8c02 0x34fc2e186a5088e 0xe4c2d28ad709be))) (q (q (w 0x32ca1cdc6010836 0xd6c42e8481077a 0x132a201c23b0d6a 0x100c198893f0576) (w 0xe34039814f0736 0x47c300841b132e 0x1ed21cdc11d0232 0xc1452481cf139e)) (q (w 0xe34077839a8807 0x1d641b184030092 0x1eac08a811f0f52 0x348a1c6c41b0f6e) (w 0xe6e1de8489162a 0x109e2d28ad70b85 0xcc415d8aef114d 0x36a236c601132e))))) (q (q (q (q (w 0x11ec15e80ed02c6 0x250c325866b09be 0x109c23686930d2e 0x18044cb839b0772) (w 0x58e20d8bfd00d6 0x27ba25ec02f1099 0x5f454544cb84b2 0x5f643e82b112ea)) (q (w 0x226c4e58443049d 0xc6c21d83c48563 0x128c06b848689ab 0xeec3258b5b163e) (w 0x161469f8b950772 0x169456b8d9d084e 0x1b420d8601046e 0x35e03e823900ea))) (q (q (w 0x10c426980771049 0x1d2c5728b210b1a 0x131c114407780fa 0x28e419a869911fe) (w 0xc6c69f843b0b3a 0x1dc2c282b10c96 0x2b8c46988fb0956 0x1b420d860101ae)) (q (w 0x1b603e823900ea 0x8ec0c986b506b5 0x12141dc824f0d26 0x137c241885d0726) (w 0x1d403683cd08ae 0x672036c07d0472 0x187419784c50486 0x21e40ab40778212)))) (q (q (q (w 0x6740bc803b01af 0xcbc2468105098a 0x30ac26f881f13b6 0x12211bc48d09a6) (w 0x6dc0244243869a 0xac64ec8048836f 0x122175c2eb0091 0x43402442ef85de)) (q (w 0x6ee0dd8048821b 0x122162c2c50091 0x6f402442c7858e 0x70e0e18048837b) (w 0x7220e3c1c70091 0xd4402441c985a6 0xd464db8048869b 0x1221ddca930091))) (q (q (w 0x2bdc024448394e2 0x141e506804889e7 0x1222a3c8a50091 0x22e4024454f97b2) (w 0x156e62e80488aaf 0x1222cccaff0091 0x2d2402445ab964e 0x17ae44780488bbb)) (q (w 0x1222fac89f0091 0x377402445fb970a 0x187e5ff80488c37 0x2fa031c2d300c5) (w 0xb4c00540bf85a6 0xb4e35580488017 0x122176c2ed0091 0xe2402446398caa))))))) (q (q (q (q (q (q (w 0x5600a80488713 0x12232ac8610091 0x7a40244107820e 0x97612e804883d3) (w 0x1220e0c1c10091 0x79c02440f781ee 0x19ae567804883cf 0x1220f1c1e30091)) (q (w 0x209c1e140498806 0x2a640a54403881a 0x1a462f888ae8cff 0x1aae1078ce90785) (w 0xb8a358c2970db5 0x4d437d46bf8342 0x87c1db4135826e 0x7210fc37906f6))) (q (q (w 0x33e21dbc4bf099a 0x12fe15c82fb0ffe 0x393a36dc35710d1 0xd5c25f46eb81de) (w 0x205c0d381a111e6 0x7c40a81d90fde 0x7c3238814897f 0x17407244bf897e)) (q (w 0x1da072c157060a 0x424644883d0956 0x18043c480e506fa 0x204403bc03d103e) (w 0x396408848d1572 0x205446683d31579 0x84a1e9c81b0b3a 0x272c1f28b53020a)))) (q (q (q (w 0x204424687ef102e 0x1872109c5a50b46 0x84c1988d2d1212 0x168c3f7881701ca) (w 0x18042ce8815002a 0x204401e881f1036 0x11c41be8c4a81cb 0x1dc00e89830686)) (q (w 0x125411b885d06aa 0x207c24684c501ca 0x167440a85ef007a 0x1f2203bc8111036) (w 0x204c2bd8aef0456 0x206c1e987af00ee 0x204401e881f091a 0x338c2db824a80ef))) (q (q (w 0x34ea072c6010af6 0x16fc2db831315ae 0x221444688d319c6 0x1bea109c6011a7e) (w 0x6144ff80f900a6 0x12340988e4314de 0x22141aa84d30ec6 0xf440f8077111a)) (q (w 0x2e8c37d40779022 0x11e4239839d08c2 0x21d407584c5091a 0x8de27680770fba) (w 0x204c10b831f103d 0x1f7443a80eb091a 0x1d0c11b84ed00ee 0x8dc0818956846f))))) (q (q (q (q (w 0x8de3a1848d0f12 0x122218fc48d12ad 0xb9a19ecc55067a 0x31944464343994a) (w 0x82412a88d287a7 0x1b52104c1a10666 0x3bc0a0864b1972 0x7e407c86f684ab)) (q (w 0x1fb46e783051952 0xc144ff805d03fa 0x1fb43a9848d0262 0x176017882d0ee6) (w 0x207c408803d0fb9 0x1bde4d88b128b7f 0x170c22386f50e61 0x1bdc02e46f58f4a))) (q (q (w 0x24cc2df802f0dea 0x16fc01787ed105a 0xd64139827704fe 0xbaa02ec35504de) (w 0x12ac2cc42738bb6 0x6860d08d4285d7 0x220a2dfc91910b9 0x206a37accf512b2)) (q (w 0x204c37bc5f1115e 0x207a37ac3550dea 0xfc42c547098bf6 0x1cde5b085e88e6b) (w 0x1ff2155c2ab06e1 0x67c40d873b8542 0x1c223b0c10305de 0x32241aa88110b7e)))) (q (q (q (w 0x1c8403f83390556 0xb1c37d824d0ec2 0x8bc2fa81c70386 0x1ebc081878905de) (w 0x55a155c71f0ab6 0x1bd4390420b8416 0x454032807f10ee 0x329c0ab815b0f5e)) (q (w 0xaac007820b0fba 0xcc298420b81ae 0x110c2de815b0af2 0x190440d859d1022) (w 0x207400f8c47102a 0x11d42ec85e30416 0x17e206bc0d7073a 0x454456420b84e6))) (q (q (w 0x190460587dd0416 0xcc04487af00ee 0x205440884910062 0x124446b420b803e) (w 0x258a105c4ed0416 0x7c40a881b06d6 0x83a23ac81d1026 0x21e414b815900ca)) (q (w 0x180431a835506f2 0x764320820b0922 0x1ebc27680770fba 0x258c00f88150b3a) (w 0x185a105c81d1036 0x13b423a820b0aba 0x204a105c81d027e 0x114405c4475917e)))))) (q (q (q (q (q (w 0x26419083db07aa 0x3c006810100c2 0x207409f8cbc801f 0x18465d847480c3) (w 0x1e2440d8dbf103e 0x82c408801f102a 0x31945fd4061903a 0x160c2c084d709ba)) (q (w 0x206c22188bd145e 0x82c40887ef102e 0x7c40a80610fba 0x22fc40d4061903a) (w 0x364c3b141019022 0x1e24030881f0c7a 0x40c2ab4061903a 0x2f9c4084451903a))) (q (q (w 0x7c40a881b0416 0x87e10f8297103a 0x4fc65e810501ad 0x207c1eb8813103a) (w 0x1fbc40b821f0c7a 0x1843d7820b1022 0x35e40e801f102a 0xc145268d570309)) (q (w 0x134c48c83630262 0x18400f8815145e 0x82c408881b103a 0xdd448c8e5680c3) (w 0x207c31e834b1a8a 0x82c408859d00c2 0x207400f88151036 0x134c12e8a2880c3)))) (q (q (q (w 0x934517876310f2 0x204c1c481c70386 0x7c40a8789117e 0xb1c40d820b1022) (w 0x40c177881d0562 0x35c228881f0e3e 0x23ca030c0610fba 0x170c06bc27b04fe)) (q (w 0x6a439a420b8532 0x87e1188d171a5a 0x1f7213fc2990b41 0x1d4a131c26309a2) (w 0x117c009438996f2 0x2e1c250401388c2 0x136c08f8c3f120e 0x1ada228c0ef07af))) (q (q (w 0xbb4182447581a6 0x136c2ce88888923 0x155e26d888889a3 0x1d645dc80490f75) (w 0x1ddc16282ed0a9e 0x1ea43d187ba8093 0x234c300861d0092 0x1ecc58987ab0f6e)) (q (w 0x1d64273893c85db 0x19464445a1889a 0x4140ce838f140e 0x2f44461814a8b7f) (w 0x16fc39c894d071a 0x1ebc58984ed0f76 0x168626285a10e32 0x13243188ab51989))))) (q (q (q (q (w 0x1243d482e70942 0x43423883a71c9a 0x1cc03581630736 0x1eac3db838d0296) (w 0x106c2d0828b09da 0x2c4c30087bb084e 0xc8c07584310f5e 0x1eea024c5a10026)) (q (w 0x12422787190b7e 0x1ce41c68a3c821b 0x3ac024844f021a 0x1ebc58987bb09da) (w 0x43600984728093 0xa2c024847907e6 0x381c10b40498b42 0x4c4c183ff0f66))) (q (q (w 0xa2c23c847308be 0x1ebc58987bb0b42 0x4141c68738842f 0x92c0728457090a) (w 0x106c27687ab0f6e 0x85c3d78b130f76 0x134c1c684848647 0x13b408285010e72)) (q (w 0xc8c3d980e708aa 0x168414583e507aa 0x1243d78b130f76 0x1df43ac40e7842e) (w 0x1242d080e7003a 0x10ec0cd814c8093 0x19d453c85c50316 0x1d3434582530b06)))) (q (q (q (w 0xb9c2d284c903ca 0x47c522840f0836 0x13b43d587b70f76 0x1ce43d787a91626) (w 0x2752073c049091a 0x137c2708c6504b6 0xea421483bd01c6 0x1eac3db87a901ce)) (q (w 0x124246873909da 0x532071c7af1626 0x1edc3dd816306e6 0x1eea073cb13044a) (w 0x13b43e480e7071a 0x123439c87af1626 0xd6a071c0e30092 0x115c35c8485023e))) (q (q (w 0x272a073c8df0ade 0x2214073838d084a 0xe8c3db87ab1626 0x276c670419b874e) (w 0x18741f8819b042f 0x1ce407188d30c02 0x1eac2768b13091a 0x1ebc02483a30f6e)) (q (w 0x11b457782ec8337 0x123439c80e30f76 0x1ebc1d487ab1626 0x85c1c940498092) (w 0xfc41d180490336 0x38c46986010c3a 0x1eac27687af1626 0x1edc45140498f6e))))))))) (q (q (q (q (q (q (q (q (w 0x33820cdc4ed0f56 0x13b43d587b70836 0x18744b488d307e2 0x1ebc589860101c6) (w 0x66a024c0490f76 0xfc4024885d13b6 0x180407188d30c3a 0x1f22024c7af1626)) (q (w 0xb43d4835b1a2e 0x1acc6c18a91187e 0x1a945e486871466 0x1edc63084ad0daa) (w 0x217425a89f50f56 0x1ec426d860101a6 0x1872071cb130092 0x12b407383270662))) (q (q (w 0xe9c1d480e311be 0x27d465287ab0f6e 0x136c30080d310ba 0x1243d88b13104e) (w 0x1adc12a82de81c7 0x66c2198c708337 0x174422b811d0f92 0x241c46d84890f52)) (q (w 0x136c25a80d301c6 0x2c4c3d587b70c02 0x2ab2071c0490f62 0x136c42e83550e3e) (w 0x1ec40178b130be2 0x4c4141419b8092 0x106c32187830f52 0x17c43d587770f6e)))) (q (q (q (w 0x152442e83550e72 0x31842568b130f62 0x38c0178b130f76 0x1d6402487b10336) (w 0x38e06b86348093 0x2dea024c0490f5d 0xd2c715419b899a 0x135c5464217899e)) (q (w 0x16c3de42559612 0x1b2454a40498092 0x109c65686ba80b7 0x9c435d42838b3a) (w 0x77419a427195ae 0x77608d8a4505fa 0xa2e479804d10ed 0x2b4202dc6a500b5))) (q (q (w 0x139c72842e784b6 0xbf6028806685db 0xc8e3f8801f1ae1 0xdce26180111c51) (w 0xbba1c6c4211a81 0x177c458439b8376 0x38e1ac80e287e7 0xf6e1ed83d508a5)) (q (w 0xa7e0ff85f1053d 0x109636a844b14a5 0x10342d384e10829 0x10ce1de8b60882b) (w 0x1912225c96f0c39 0x356208dc1170236 0x206a261c35913a2 0x1326155881312c2))))) (q (q (q (q (w 0x13242ad82ab05d5 0x179411742ab8e12 0x6f60de804885d7 0x702264c1030b55) (w 0x71c08341c18486 0xdd41638328820f 0x71e26482b106f6 0x187c163864307c5)) (q (w 0x20ac2fd84ed05de 0x1642aa88228487 0x54c2af859b039e 0x1c44097888d05ee) (w 0xb2467e87df1042 0xaac17585eb056e 0xd540e181c112a2 0x30840db804906e2))) (q (q (w 0xbc32a82ef032e 0xbbc1558ac90c3e 0xdd401786428387 0xaac0e1825d0593) (w 0x70e2ad82ef032e 0x70c0e0887d0591 0x90c17781970556 0x5c40b685988383)) (q (w 0x237424782d282db 0x5c630f85e70bd6 0x30720e1cdf70091 0x3ec46a8ba30be6) (w 0x65c1cd861b1126 0xb1c07b81c705de 0x29cc0b64197845e 0x123c5d1416d85de)))) (q (q (q (w 0x65c0b6810701f6 0x190c11780f7058e 0xac207bc5fb038e 0x12345d181570906) (w 0x12340f540f781ee 0x41c0b881c0820f 0x103454240f781ee 0x15ec410410789c2)) (q (w 0x5b6150869114f2 0x3de081871f01ed 0x122081c0830091 0x1f8a0b8c2b9142a) (w 0xdac3b7419784d2 0x70600f87690eca 0x210c0e3c26910a5 0x9042f88061003e))) (q (q (w 0x9a403041eb968e 0x97664d80608487 0x70460a855d0ecd 0x32940ac812f0eca) (w 0x42407d80610106 0x123c0f585f101f2 0x2d743208dfc8107 0x3ec09584610eca)) (q (w 0x123c6538ba302ae 0x70426d80608383 0x167451785f10106 0x1f1c07a408383d6) (w 0x1f7c3b28a6f1c86 0x373c60142ab891e 0x29ac3ae84b9003a 0x26fc1b68bef03f6)))))) (q (q (q (q (q (w 0xd5426982ab0c82 0x123c0f58bfb145e 0x7ee225887483d7 0x1242f8825d03d5) (w 0x17c412140838106 0x325c41e40838106 0x4ac030870d09b6 0x56c63384430be2)) (q (w 0x7c04181051746 0x20c00f8769091e 0x7045ce86de83d7 0x123c32089bf14d6) (w 0x2427583228383 0x1da44f881c10ac2 0x305432089bf0bb2 0x7c04181eb1046))) (q (q (w 0x20fa004c48f0be2 0x1dba041c009003e 0x329c0b841c18012 0x4ac09787e901f6) (w 0x319c08281150262 0x20c004848f01ee 0x41418f40098382 0xf9c23f8d548107)) (q (w 0x82c35e896d086a 0x6a40028645094a 0x116415c8add034e 0xf02095c33108ae) (w 0x1d401584d50de2 0x22540aa86590d2e 0x115c31783310256 0x2b7411c85c908b2)))) (q (q (q (w 0x1b42095c2b90c16 0xe8c21d85d30c06 0xf041e289fb098e 0x1d459a802b03b2) (w 0x257c2db83d8825f 0x18042e984c70af6 0x15142438a230822 0x1a64097864b0326)) (q (w 0x55468b86930d2e 0xae43058add112a 0x1a4c1808be0825f 0x2d2a0aac1a90572) (w 0x105c13e41718626 0x7ae02e8d9c8383 0x2cf2105c5811179 0x2052121c28b0052))) (q (q (w 0x1fd40ce425d803e 0x41e1d181068557 0x58a158c02f0fb9 0x814240816380e6) (w 0x18a072c0e5077a 0xe0c24f4063827e 0xb4e2b588de8593 0x1d5a175c569169d)) (q (w 0x9d413842ef8132 0x662d2801884e3 0x105213ac3671339 0x69c00242f7875a) (w 0x6663098198800b 0x80218fc3cb1335 0xab402442018456 0x6de0db80488457))))) (q (q (q (q (w 0x122153c2a70091 0x157402442ad8566 0xc8e2ac80488567 0x122154c2a90091) (w 0x22c024421d843a 0x22604480488117 0x122043c0870091 0x6ec02440818102)) (q (w 0x86e10d80488377 0x1220f6c1ed0091 0x7c402441f383e6 0x6e60dc804883e3) (w 0x1220dfc1bf0091 0x7bc0244215842a 0x126111804883df 0x7220fec1ff03f9))) (q (q (w 0x7fc04941c983fe 0x88e0ff82b48127 0x158a15ac1ff0ac9 0x7fc2b0432983fe) (w 0x23e0ff808e86cf 0x234a048c1ff0121 0x14ba0d0c3330342 0x99c0e441ff837a)) (q (w 0x1542133c52b0a5e 0x2d8431b436b83e2 0xdae2f7836a86f7 0x33d468b804d0dd1) (w 0x1f40d484630c56 0xe6e0f883048707 0xeb62a981410f4d 0xf2e2cd84ef1109)))) (q (q (q (w 0xb7c3e2811d10e1 0x351c20980e687b3 0x27d4652890701a6 0x39e30084db19fa) (w 0x68c557829d0c6d 0x17241d38c651b06 0x31542448c791286 0x1b5434384850852)) (q (w 0xbc43ec86a50e06 0x33120d1c11f0e0a 0xf8e02883a7044a 0x1d220c1c0ad0305) (w 0x33d21f3c01f0012 0x1c5a208c07b0542 0xdac6c0896b00be 0x142c3c2881c80bf))) (q (q (w 0x1cbc6e289ba86d7 0x105628587848827 0x21041ea83d10036 0x122c2028851103a) (w 0x122c1b58850882f 0x6e4531877086d7 0x1e841b58531043a 0x122c20283991082)) (q (w 0x2f7c558436b882e 0x6e443e837102de 0x105c3d08531043a 0x1014428877109fa) (w 0xdac1cc881d1082 0x207442084150916 0x60210ec48b10a2 0xdae3d0887d0dae))))))) (q (q (q (q (q (q (w 0x21c04089ad01f5 0xe64156844f019a 0xe9c20944158982 0x87420344179082) (w 0x105a10ec3990982 0x1d441ea821d10b6 0x122c428881d091a 0x1b6420a8416843b)) (q (w 0x2074428821d0b22 0x876245848d0ea2 0x61424880a903f9 0x13f43b88dab149a) (w 0x1e8416283510a9e 0x12343a88c7b0fd6 0x2e2162c48b1082 0x24406f80dd06d6))) (q (q (w 0x24b456f409181f6 0x32dc048877101bb 0x24640e87a104ce 0xc601980311615) (w 0x3401888010171 0x1e846c082c50122 0x12343a88c7b0fd6 0x104c245881d1082)) (q (w 0x1b642ca88510652 0xf41d383d107ee 0x1d4410e8c7b0fd6 0xe6440e8841091a) (w 0x2142019c48b0982 0x12343a883a70826 0xf6245881d1082 0xcc01e844f1969)))) (q (q (q (w 0x2da2019c4c10732 0x10d4013403d8d8a 0x28cc32986d50d8a 0x2df2013c07300d6) (w 0x97c3f540918552 0x1f440e8033002a 0x56245848d0ea2 0x14e06680530191)) (q (w 0x1d4403e825f1039 0x13f464589b08173 0xcac6af8181039e 0x37e1b180e10c22) (w 0x119c0b38c5704e9 0x3862f783d111ea 0x38412685950355 0xe640fc81f501f6))) (q (q (w 0x14442f789470f42 0x179c581847681c3 0xd8c06f80e1061e 0x17bc03e81150ee2) (w 0x5403180b90fd6 0xe6440e848d0ea2 0x122c1ea80330982 0x2f2423d8b68802b)) (q (w 0x1b0403e86eb0946 0x540a640b98daa 0x122c246875100fa 0x5e419788e8802b) (w 0x17c3f5889501d6 0x164436c8595033e 0xc8c00d81ff0a5e 0xe643d083d1002a))))) (q (q (q (q (w 0x14441ea848b0982 0xe5c1e040158066 0x194c2a886c50742 0x11841c5804503e6) (w 0x3bc07684770bb2 0x1e8444a80eb028e 0x17c3f540df9012 0x16540cf81bf01be)) (q (w 0xc8c00d81ff0a5e 0xe6428983e507a2 0x6e28883d50f42 0x37e4c680dd01f5) (w 0x212c4ca833b02ed 0x119c07e80fb00a6 0xc8205dc0bb0916 0x251c2f3838b016a))) (q (q (w 0x17bc3d0879d08ee 0x2ec4c3872e81c3 0x15e42ca8d8101c2 0x214428887a1080e) (w 0x1d4400a801b07aa 0x122c2608399091a 0x72205dc0330bde 0x2ec202853104ca)) (q (w 0xcc00a801b0a22 0xe64245848d0ea2 0xe429840bb8982 0x43c02140e1880a) (w 0x10b444540438126 0x16541e88e2b0676 0x130428880e1080e 0x149405340938732)))) (q (q (q (w 0x38420380930086 0xf4405d800d12d6 0x1d4400a801b0a22 0x122c2608399091a) (w 0x2d02006c0330bde 0xfdc39785310542 0x1444006804390b6 0x6c03e83d510a2)) (q (w 0xe642468751002a 0x3624580330982 0x10e03e83d50085 0x101c13280390391) (w 0xcbc46940398a62 0x1b642bc885502f2 0x1fac02180390226 0x144440e8063001a))) (q (q (w 0xcc00a801b10a2 0x12343a884c10732 0x1c7c0bc400d8916 0x164436c80398222) (w 0x1cba021c4c1001a 0x6c428809d14fa 0x122c2468751002a 0xcc2888531033e)) (q (w 0xe642608043080e 0x541fc8038802b 0x25b2006c4c1001a 0x173408f895b0a72) (w 0xa8c2c08cee802b 0x193c376869b0962 0x58c19a401b8d32 0x17143128a4504a6)))))) (q (q (q (q (q (w 0x10ec1f684d511a6 0x168c3008ce10b02 0xce38283430b4a 0x234447d8a450031) (w 0x1dbc1a187050066 0x1d743ec87730ed6 0x98c3b1863f09da 0x174c28983008033)) (q (w 0xffc01d8455073e 0xcc40bc84730d26 0x1b41914033865e 0xf14288852d09e2) (w 0x16d43b3819f093a 0x234457788e90b02 0x6643b4803311a6 0xe3c20d80e30b3a))) (q (q (w 0x131408289d10686 0x1dbc300848d033a 0xae427687730ed6 0x1ccc07b87630073) (w 0x1d7400c87d90c7e 0x10e0448d148033 0x2e2c0ac813301f5 0x1f1c075835280c7)) (q (w 0x8e40228ba30206 0x4b42e04093827e 0x18c04980fa8177 0x24e24680bb036a) (w 0x319c0ad80350555 0x386246819d020a 0x6600c81138022 0x11c2e7833118c5)))) (q (q (q (w 0x265c10983af1a7e 0x167451783a70f0a 0x1dbc591860105ee 0x27ac39987730ed6) (w 0x1dbc0728766808f 0xc8c5f987330ed6 0x179416a8db10ee6 0xc1462f8115056e)) (q (w 0x2ddc3b740e58bde 0xe9c5ad412d911a 0x4ce31f8047111a 0x643b9859d0ec6) (w 0x4ca0bbc7690c7e 0x206c41f80470b52 0x6431f877302ee 0x3bc3ed846c8033))) (q (q (w 0x174a099c3310002 0xfd467082e508ae 0x4cc57783d90b02 0xcc415d8d2d11a2) (w 0x265c1c9885d0faa 0x1f40b141778c02 0x18041de84d50902 0x4cc05c81b282c7)) (q (w 0x11c65982bb1a2e 0x24641258601132e 0x1dcc0b183cf0d02 0x1dac20d8733005e) (w 0x392023c4df0ebe 0xab41bc801903e2 0x9dc22389b10e2a 0x3674213875d06aa))))) (q (q (q (q (w 0x11c13780e315ae 0x180439989190eca 0x226a00cc02f0ee6 0x18044cb8bc90266) (w 0x1f403c801a808f 0x34c26a86191a5a 0x265c20d80470b02 0x1f5200dc3930c02)) (q (w 0x16d46804047932e 0x68c0238d2d02ee 0xe4c42e801b078e 0x106c00c8dbd110a) (w 0x1dcc3b5875f0c02 0x1d4a00cc02f0e66 0x1794200401b805e 0x454182830b06aa))) (q (q (w 0x11e2f781f105aa 0x2ec031810301f5 0x1d94031c48d0086 0x1f0a05cc0471232) (w 0x180403687d509aa 0x190c21187148177 0x12ac3b38093115e 0x442f888d115de)) (q (w 0x1dcc30089970ed6 0x3844fa87648127 0x265c04983310176 0xbc3b9876b0c02) (w 0x8e400882f10172 0x12b43c14093827e 0xe43b284db18c2 0xbc3b9876b0eba)))) (q (q (q (w 0x106c00c813f0472 0x2e62468c668073 0x1da400c80930071 0x150c2ff812c8033) (w 0xbc3b983a7136a 0xe400c859d0a6a 0xe601481b28033 0xcc415d8d1705be)) (q (w 0x2572049c67b0d1e 0x52c15e83e1009a 0x1f40d48a831156 0x144485404d88c6) (w 0xf8428e895d0b76 0x3b4231807d0b9e 0x2abc14e804d01de 0x16dc42e404d8352))) (q (q (w 0xddc67184fb06aa 0x190c300857b09aa 0x29fc19787cf105a 0x18ac5578297009a) (w 0x17c441287f300fa 0x52a026c1a91052 0x5d2025c04b009e 0x5ac16740bb865e)) (q (w 0x13341cc847881c3 0x14440df897681cb 0x38bc07d412d8646 0x6040c2816502ce) (w 0xd3c25d888c82c7 0x20b43ef89d1074e 0x3dc004882b0f9e 0x86c10a893482d7)))))))) (q (q (q (q (q (q (w 0x3d4410815300ca 0xc140e781ef149e 0x1d941b181310bae 0x2da20b5c16b074e) (w 0xc1403281cf149e 0x1d941b1813102a6 0xef469386d50d82 0x1f3c41682f7074e)) (q (w 0x20943f980091056 0x75414d889a80cb 0x345c10683c30422 0x1a5436e81a700ea) (w 0x1920bbc7f3104a 0x349c1de8177020a 0x1f3c41682f7074e 0x3dc004882b02d6))) (q (q (w 0x1b6c0c6865080cb 0x80c53d8c370986 0x5ac03287df03b2 0x20b441287f301ee) (w 0x196004882b0f9e 0x208c0f88b5914c9 0x18e43b2416b80ca 0x19441185ef0f1a)) (q (w 0x83407a899882ef 0x4c453281cf03f2 0x6a403288230eca 0x11da0b5c16b02ee) (w 0x3d41ce85310606 0x179c1668711038a 0x14443e7882d0c02 0x7e4403816b1042)))) (q (q (q (w 0x20ac3b2813114ca 0x2acc03288230012 0x208c2f787650262 0x2ad463140f580ca) (w 0x18046a383570662 0x4ac2e9416b8572 0x106c0b58699098e 0x20943f9851b1052)) (q (w 0xae44e88065027e 0x180407a87df01c6 0x2441587cf105a 0x934058817e82d7) (w 0x3a413585db10fa 0x1c44230816501c2 0x281408281530206 0x1e340b58323025a))) (q (q (w 0x208c28885130eca 0x1062058c0f700ca 0x208467986510362 0x1a5c03287f30162) (w 0x180407186930d0e 0x3d43ef89d1104a 0x2441587cf105a 0x2c74659875481c3)) (q (w 0x3842a981a9160e 0x1804071813f0c32 0x20843f989d1104a 0x1f7c3e7882d0162) (w 0x386004882b01ea 0x161c2bd8cb30c6d 0x3a634c870b0c02 0x27c1b882a70499))))) (q (q (q (q (w 0x5e4388835502ce 0x2b7408286670176 0xcbc07080450516 0x3a430c88d30956) (w 0x20843b288250f1a 0x38c15c89d10162 0x20b403287f30c02 0x1f7c004882b0f9e)) (q (w 0x6c458c406581ea 0x17342448193138e 0x19442384e1104e 0x2c441088250d26) (w 0x180407182b913a2 0x20b407a87df0fe6 0x196004882b0f9e 0x138455a828b18c5))) (q (q (w 0x1946a383570662 0x180441287f30572 0x1f3c41680f50fbe 0x19607b80091056) (w 0xa645ca827b0275 0xb401588948163 0x386095812e8177 0x225443a83310009)) (q (w 0x3d6198828881d3 0x160468b89ab079d 0x1b041cb412f95c6 0x1b5400088e10277) (w 0x4be2bd8581025e 0x2dfa0b5c193133d 0x2c8c51941778102 0x22142b8897082ff)))) (q (q (q (w 0x14344dc863510fe 0x6b428e41818c02 0x31ec3f441858b12 0x115c3758bc8831b) (w 0x720d1c8570ba2 0x14b20d5c9f109ce 0x22407d41b18372 0x19440840898206)) (q (w 0x40e12987d080cb 0x720dac4990935 0x14c065809d0156 0x113c226801c80a7) (w 0x281a029c0530157 0x225c548406f80de 0x1e540a440cb8176 0x26a20dcc2f10fb2))) (q (q (w 0xab41b841c58a16 0xde415388ce8393 0x3d419988a883f3 0x1d120ffc875112a) (w 0x110c6f2420380ca 0x84617887d90196 0x253a10ac3a900cd 0xad46f6421b952e)) (q (w 0x1a444d8890b0b86 0x8762f882a1088e 0x2c42bd840b09f5 0x32b405b838084bf) (w 0x196407440b78886 0x128a131c2b915ba 0x1c6c1f788bb08b2 0x33fc079820703a2)))))) (q (q (q (q (w 0x18941278b650b8a 0x2b9c03e851b1362 0x3ce08f80850886 0x9962058ce10c31) (w 0xbea133c0f70e79 0x182a13ac2c101a2 0x96c30c427b8572 0x19fc349425b8c3a)) (q (w 0x20404380fa8513 0x23cc14582108103 0x188444d429b956e 0xb4427c429d99c2) (w 0xaae54c896c8553 0xb0611882eb1a59 0xb1644a8e0910e9 0xd543188ca10b85))) (q (q (w 0x131c28b8a94859b 0x1a342e982e10d9a 0x79406c80d10d16 0x18246c2859d0422) (w 0xa6a108ccad0572 0xb3e6c283570b3a 0x2ea2168c1710f71 0x334216ac3710bc2)) (q (w 0xb82181c5a50532 0x1a22185c2df1c16 0x69c17586c3072e 0x87c68b8a7f0dfe) (w 0x8c415d8d2d0662 0x8c625684af0c02 0xc3e1d885230d91 0x3ea190c3230a59)))) (q (q (w 0x20406280530132 0x33404e801c818b 0x316040885b018a 0xd84313864d1635) (w 0x18f41a580cd9b9a 0x18f4066432b8022 0xccc35f40cd8022 0xe941d5885e86a3)) (q (w 0xd86016839686a7 0x1dc44888a0f0e5d 0x15d21b5c0110ea2 0x447158099010e) (w 0x10f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2150150837085366486082543937691666),(4,2039961),(5,1139537709519003701),(6,1031448024290271352),(7,67707963290054520166482053),(8,163),(9,14161658060),(10,3800475183379724541977),(11,563017031214661709),(12,711635269162033205),(13,684615321202122776),(14,14631420108),(15,2040039),(19,18777495623495135274068984734681284617),(23,16979533911),(24,8560320695475333308549),(25,20098056261948454819824772326552314738069614215212),(27,120958896783493),(28,10773348923201055662101),(30,1837523628246237188),(31,15101264019),(33,123705326870568),(35,1040432125545472040),(36,792724804889280552),(37,39034340671495),(38,554633711332568383831270563865),(41,8302016714654820139143),(42,20771398479255693926203305536000475180),(45,2150187984959095424155178775380034),(46,558512880690389039),(47,574474002033355355844846567464),(48,10268639318),(49,123707340300328),(50,15033639008),(51,62127104729095),(52,391835709717291015),(54,4612194973017929228297),(55,62126970511365),(56,238713322386694149),(59,100615582384214),(63,689131017068421206),(64,80274080735272),(65,15100821657),(66,53332421566486),(67,990879338927792168),(68,84122438541352),(69,84122371432488),(70,123615875086331373792002073),(71,648593671881523241),(72,7674633752018869649448),(73,973058653721331985961728704552),(74,1071984270166769830),(75,262470492037476332791513939984),(81,614084758006532751171282698360),(83,9076843046387410649286),(85,123709689569425),(88,4612194980714175127593),(90,8523251546600273862791),(91,2535581006945450578928460183814183),(92,15100747926),(93,37936842579973),(94,279807698249605407915045617680),(95,9334737104521325355032),(98,614086269606475069186905145384),(99,8117414156583054655601),(101,508960087898234885),(102,76473745677185419836883127),(105,563017030140936269),(107,61026586763311),(110,66498594654009828322672775),(111,544756488180425283210935632004),(112,170159960956082822439583722504833359708184),(113,67073900716079),(114,125908578574484),(115,2535578531065556520650690733203481),(116,2535563670040953260794049395326994),(121,1393950400152352200647839816880103736371126297),(122,68723436593172),(123,1253428),(125,9798992004),(127,16980582486),(128,1008875042920767574),(129,62127776178221),(131,990873290271285327),(133,11954053171846933250118),(134,990910679103406228),(136,1220660),(137,15100993689),(141,14351864157159685283844),(146,1992356458997481521156),(149,2535581006945081626021041403142168),(150,127008962027560),(151,1393950400650893811374437768676801238945570834),(153,20771479608887760934358667785970851845),(154,824246153117728854),(156,12839496884085584511052),(157,1787984032748314628),(158,1044961022799651021),(168,309517050082199002694948298777),(170,170158797800422201137370229743438962958373),(174,1301576577401798660),(175,10404378038771523207186),(177,67102393526068135846920324),(181,8052396419138852539725946580033540),(182,67704458129435344933036049),(184,7382474811),(187,6493970066010503438376),(189,68726725288027),(190,8117504246168929165457),(191,14647178713120188342281),(192,2535563674878353806357027938058284),(193,8191210148874180313233),(194,563005485335617581),(198,6715119302619229921305),(199,1343540),(200,8523251546599468048471),(201,14647106643980540108804),(202,62128917176382),(203,8486321991167492415542),(204,1067474067898998906),(205,112712559526033),(206,15101100185),(208,562979093499682824),(209,17614360265098335838291605338993270809),(210,122408351417453870964113474),(213,9445746398265492471967),(215,486444291670253573),(216,8707908163813707718696),(217,10773348923201055662084),(218,53882311630898),(219,95118829191208),(220,14646962521644095184916),(221,90718635196456),(222,125905154768936),(223,125905155432488),(224,33854018585813373099032620),(225,1121531562515169320),(226,1044961018638082147),(227,1134975282731294807),(228,104466222293032),(229,508960090381574231),(230,16948995721480942823127809714049687558),(237,9076870068535266394318),(238,262462028929455148593148272647),(239,56628540227631),(240,60480052191239),(241,125906028175412),(242,10847144907794660253702),(243,8744788131264694026292),(244,138546787590196),(245,4575342035962545569839),(246,127005338427432),(247,100616522227752),(248,127005875298344),(249,127004801294376),(251,309517049565559564241887109145),(252,140750240366632),(253,65289742454717961103401013),(254,1035923583015108649),(255,2535563673969962174541594146013188),(256,7969556449176353939497),(257,15033171992),(258,68726255362056),(259,53332153065480),(260,562979093499682854),(261,563012082741149773),(264,1260124147566169272213209452841357175012122630),(265,4612194985665668923458),(266,62128245579783),(267,16979730565),(268,563017027187785773),(269,68010120971497629306437765),(270,8522940759733883314193),(271,110016861775403971802210345),(272,68726255534125),(273,797232803100098601),(274,29138736037893),(275,30830818381368988665061396),(276,549493036447866899),(277,11879686184),(278,2535563661880814667870792604524569),(279,103366039601204),(280,309518863323381499694514872361),(281,999919526551478414),(283,1013372044337184792),(284,548888),(285,1806001728584532012),(287,851269400686370959),(288,138555176222816),(289,18740379584585983085174805),(290,67625804152854),(292,100612226949207),(293,2535581006945598193421143557898306),(294,102266259734690),(295,563012081197359145),(296,29140346839060),(298,307041169856090339244085870600),(301,68727664771117),(302,16710942806),(303,170161456479579710728414046813134543822889),(305,20771337584975489112424852646787170308),(306,20771662167918049804681382670233034818),(307,100059182432280),(308,62129319977047),(309,8560320698772324827284),(310,8191250689517163757703),(312,6912614447),(313,135800693096500),(314,30239120072723),(316,30239925592079),(317,562980193548214313),(318,33854018585804027250196524),(319,508963388110790697),(320,4058562949632722518030),(321,62129319837743),(322,1153060607593250978),(323,123314344715804304164274193),(324,17613609726801645310645864016870703108),(325,34088551882759),(326,56628540219439),(327,2535563660369472862852026797801476),(328,20273019110476881106567781597416210476),(333,279805280065843718887833927705),(334,170158797678747556601492693161788345565230),(335,8449153783441662484497),(338,33853833920188962826453008),(339,11879702568),(340,307041169856022777004009472032),(341,119988322814696794364256260),(342,11879456808),(343,8412152194057900466201),(344,139100435718198),(345,136904835899432),(346,136355080077353),(352,2535578529251724983796537707946037),(353,14905252968024146075666),(354,37480611379036149355233300),(355,12550823988),(356,32040039488516880866050069),(358,846738858728620095),(359,34155733338206191980183577),(360,4575287984517189845036),(361,277332120254960645426268094510),(362,9335043397681277198509),(370,222108194734179),(371,55529901105197),(372,262473514794756239832709087236),(373,277331515718263861816842534956),(374,9445746396615620681873),(375,995392284404023429),(379,68726389661775),(382,62125024354311),(383,62128715857967),(384,218259904036963),(385,62128916914217),(386,104465886920854),(389,37480611401553047779131412),(390,121503618965591),(391,2069018728835900686060352086122502),(392,170159960956067965043934930056443020632105),(396,4612172457768168833068),(397,68727664648261),(399,309518863655463439163707596844),(400,8707903660214080274472),(401,128108608659496),(402,9298203974172413665476),(403,563000535184474158),(404,136355080093737),(405,9335174032859548319927),(406,436871705521192977),(410,3910984495093021786156),(412,716156463324733575),(414,8560329633398039961622),(415,1139548160517324962),(416,563017029201076269),(417,37783101322572059034271799),(418,819711763540533302),(422,16980090932),(423,4612185974616713781292),(424,562979093499682836),(425,2150190460838805019495259122638869),(430,7969556451925133008937),(431,6530877072654057218190),(432,1459221259950268453),(435,128108541542441),(436,508966138433347621),(437,77380402725009948760875102),(438,16711950519),(441,2072801),(445,67299590950617525996881557932907003970),(446,824242854582845526),(447,123314603001751481291939888),(448,262470492369517728868474404903),(449,20771337619641134758396913779896107012),(450,3689794720588882346055),(451,1040432131183157383),(452,9297843639466133823521),(454,9076843046387410673871),(457,8389378095),(459,1459221259950268420),(461,1040435979809374248),(470,2535563674272599466825920662478873),(471,495452589698260999),(472,12027736550504854511622),(474,125908847100037),(475,1810638),(477,9445872512250003554356),(478,8389238854),(485,1076429036928606241),(487,15053020595190753755202),(489,2535573579304956571697381873475628),(491,3579060193706488569860),(493,14698553488),(494,14647106646730057334788),(495,986377388634980484),(497,14456794668666924536489712367167520786),(499,16710942744),(500,51132458631176),(505,139105067008148),(506,8214613602077204696530230297436181),(509,508967238280781841),(510,4501446954582133850135),(513,8389255176),(518,8389271631),(519,56630687752217),(520,508962286787174417),(525,7584014415),(527,554654568070324189342400127112),(529,140749770604689),(530,18611342124023834695230299157373141008),(531,67077793251375),(532,51682885427207),(537,122408351399434524518039618),(539,454909196123938857),(543,508967237811183693),(544,2292174755705008275632159694708780),(548,508960090045489169),(552,29319661106850702196678677),(558,1751949738842415122),(564,74357498236005669246648479),(566,309519164410985141246384873478),(570,2535603287145963954687948525903926),(592,30831076779902308186267652),(593,2474706541639984282934696663859250),(595,18777495598732707341913596935089995780),(596,1126023616599310495),(601,191323345518685),(602,51682885181459),(603,127005875388591),(605,4058747614811174461495),(606,68177841971287),(607,9186865888515437436953),(609,14905532219789083598901),(611,224307217989731),(613,508963385963290661),(616,508963389251969046),(618,563017031214538760),(620,436896998114320454),(625,262472306053458114634320543810),(633,1026941675413930036),(637,170161456479584663999728471862468642512942),(641,118760409899029),(643,1153010575720194100),(647,213861857525859),(653,47832447131655),(655,30238247649287),(659,454892702644117521),(660,8412201745201760739369),(670,6913007695),(672,100616455315591),(674,51682885427219),(675,120956615032884),(677,20771337609746078179342376382230691865),(681,454893802491289620),(683,60479649800214),(691,7969709596305851031687),(696,56631426015279),(697,28412966742138079974432772),(699,8560329635047307403289),(706,980482667179540401472563265577),(709,13429734148748914294828),(710,876641),(711,307042076661112988414421516332),(715,1139548159980568724),(719,62129319985231),(726,13503521126143398363182),(728,16040902862),(729,16040706222),(731,68726725271643),(732,120409141010580),(747,124807321936022),(750,1008887686834339892),(756,2535563673064706714421764238442528),(765,2072628),(770,20771662150581448055358514477337526316),(773,562979093835259945),(774,1040432130780577942),(784,563000534513369133),(785,16980582625),(786,43985028849689),(788,7181492262),(790,153825244147664717502069400768077677871108),(791,2213857015963320467462),(795,13503566162689428013134),(797,4228358193),(802,1751936540138848260),(803,463901000940683289),(804,1769950938648330244),(805,1787965337157812228),(807,1751958533056086060),(808,1823994134176776196),(809,1842008532686258180),(811,15089733919008555704326),(812,108097937136992260),(813,3252501),(815,3186967),(817,3252503),(818,25994340335139282386731012),(819,120958896824467),(821,120960776290356),(826,3318049),(827,262472305868936625203332784144),(829,3219749),(830,3252517),(832,3350821),(833,138851157778465059468564646103657614475270),(835,3252519),(839,1769972931565568044),(840,1031390842704961553),(841,1783483730447679532),(843,1819512527466643500),(844,1842030525603495980),(849,3350833),(850,14499618272979467206722),(851,14794766178158820032578),(853,609138438938087785239549386760),(854,252565762797351157964002607108),(856,12751110193),(864,3252549),(865,3318085),(867,3187015),(869,3252551),(872,14942340130748496445506),(873,56631157776422),(874,14610298737421724516418),(877,2150098845114873774626535595196422),(880,3219805),(882,3318109),(885,238718270792998917),(887,283753167957860360),(889,68725986926624),(891,1031390840893022225),(892,88859811125191751070040070),(893,80273342496854),(898,6107619350),(899,21442624430087),(903,14647012061239526465542),(911,1548340),(917,103912238358629),(923,67294702850284430108386867537387028512),(925,62125158727697),(927,7181492294),(928,105015575674934),(934,262474118076930293647676858374),(941,33551491960482140067782681),(950,30238717452295),(956,1220742),(957,32040334546334672830668825),(958,1013430327178821791),(959,8302025743848468373649),(961,2535563673064706822519151753879605),(962,62129319985239),(963,68010194893606654997422230),(965,13429734148748914237484),(967,65965089389670053909351535265074847765),(969,17181942010),(971,17593863929873),(972,136904298873028),(973,69218973049173059629457468),(974,138003474841748),(975,68725651234869),(988,4575269945379467411500),(992,37480611392546948035944470),(996,1499188),(997,68723033874452),(998,139103656943718),(999,139103254290528),(1001,139103522725988),(1002,3910993502292410744876),(1003,37782842996071042568798252),(1004,1491011),(1005,2150098844208105591415721020260358),(1011,391835709247488007),(1016,1117012568181407864),(1020,9150409303414520447096),(1023,30240126918697),(1029,1116972980930379896),(1036,1012666085185398941849200246788),(1043,8389255239),(1049,62125561405457),(1054,990910675546087557),(1059,68725315878991),(1067,56631157776466),(1068,139105000063164),(1069,9150598490336890331256),(1070,8389378110),(1073,108313439240333),(1078,67077793439806),(1081,138003475005588),(1082,32989040254996),(1083,34088551882774),(1084,84122774044758),(1085,141303955292256),(1086,105014904504479),(1089,454896551404675113),(1090,8389509214),(1091,463926290647785513),(1092,60479448473622),(1094,8389509182),(1096,9335115471767988977758),(1098,30240126828564),(1100,62129319575569),(1101,262470492037476332793191841836),(1102,138555177050236),(1104,1010196854899879905402200621122),(1107,2028404386586195586886435954958342),(1108,262473513614020486333089488900),(1109,55528894136325),(1110,463901001746030614),(1111,1117018609252900881),(1112,139102718148756),(1118,62129655570512),(1119,563012082741321825),(1122,6510305342),(1123,6308741171),(1128,8389361724),(1129,8389492796),(1132,3800466176180469702681),(1133,53332153090118),(1136,47833319546887),(1137,9298203974172413624516),(1138,563003286044147789),(1140,32989040255012),(1147,105015642619928),(1149,8389492828),(1150,62128917299292),(1153,62128917282848),(1154,423386198426705945),(1155,436896997308817433),(1156,2535581007852477025574502607208514),(1157,43985163067417),(1158,140749300842655),(1159,55312968442354950076031046),(1160,508960090515251217),(1162,67102135280663800927477910),(1163,436871705521209361),(1165,38487470710809),(1168,247727118711201797),(1169,6241755206),(1173,508960088904769561),(1174,8117364618637360636044),(1176,1121496924475875478),(1179,7584096323),(1186,139104933036264),(1188,990895282383364229),(1189,116011228913830),(1193,22542136057876),(1197,391858252256043033),(1198,2068969203979667413389927084244996),(1199,563017031214735452),(1200,68727060865116),(1203,563003285842878496),(1205,13826056326),(1206,30240126844950),(1209,62128917299232),(1214,22542136057878),(1217,125908712800453),(1218,1031448024223162516),(1222,12282224787),(1223,727939572700690847966047551493),(1227,563017031214342189),(1231,34156065568772145859969028),(1232,12685000866),(1240,26391030841369),(1242,495452589698629654),(1244,33551491928950896100589612),(1246,67077793439838),(1247,140754200477921),(1251,454892702778163205),(1253,20771479608896829021816516559608692782),(1256,68723168157741),(1257,17614319690375608294463698737041571844),(1261,68725852823612),(1265,508963387439767593),(1269,843843),(1270,140749770719394),(1274,68725987008559),(1276,51132458410009),(1277,563012082606833700),(1278,47833252306965),(1280,118760410349661),(1283,62126970511368),(1284,62126970707985),(1287,140748361293969),(1288,71937838568131166416920721),(1291,4612194981816908029993),(1292,508929300431577105),(1295,3800421122591875735577),(1296,7517036615),(1301,55531847393350),(1303,68727060881502),(1305,1787965337627672585),(1306,67102393544082534356435089),(1314,33539064520726),(1317,33853686508386851798302724),(1320,990895283725615249),(1322,684626311486185496),(1323,463924641380319239),(1326,1134986279256465449),(1327,1035907085977919529),(1328,1026899886588960809),(1329,1153018273174143135),(1334,100616455315609),(1340,62129655119889),(1341,463904850171043881),(1342,508929300297359377),(1343,454896551270432809),(1347,4612194980714644938793),(1348,103915861745684),(1352,62128917086216),(1354,12027736550504988786756),(1355,102266460979345),(1356,14647012062339038109700),(1357,123314603042287727034376258),(1358,1139540462862303411),(1360,563008233846571060),(1365,7584178224),(1366,1135043460573151420),(1367,26391030824985),(1368,62129319895062),(1371,34088551653395),(1373,4501460462632102674469),(1376,8191210140077483237511),(1381,37480611536681379444654146),(1386,4169419068205819101221),(1387,8187682863),(1388,53327991848977),(1390,391843407506776071),(1393,309519165997544756919495245870),(1394,7584178256),(1395,391843406902665236),(1396,138553766846531),(1397,1135043460573134897),(1398,16912310332),(1399,68727060865084),(1401,15089828501747556081668),(1402,1139536064815792276),(1404,8389484636),(1410,1297059234885861385),(1412,53331481591816),(1414,548905),(1416,11252991316006586122306),(1419,16040706239),(1422,55531578957860),(1424,876638),(1425,56630687506451),(1428,67076719501344),(1432,16039788606),(1433,33539064520742),(1434,22542538678277),(1435,123314344747334449559617602),(1436,88859848194340626935234600),(1438,108099036849946628),(1442,68177841807427),(1446,20605184021130399021559869065257959430),(1453,56629546967087),(1456,14942340134597927993410),(1457,14610298741271156064322),(1458,563012082606932016),(1460,1459221259547115524),(1464,486444291670548557),(1473,68726255534157),(1476,144296838723706290810476723457673614475268),(1480,62129789829217),(1485,508966138030718993),(1496,824227458198544471),(1498,84122707042437),(1503,855787295776981137),(1507,62128715882575),(1508,2150168177918503742550628370685956),(1511,62127776047141),(1512,62126970576913),(1515,62127104794641),(1517,563012082338471968),(1521,1121520017173348568),(1522,120960776290437),(1523,62129319977008),(1524,1076480171736342663),(1532,1013431976714764369),(1533,68727060881470),(1534,5839020054),(1552,846773498512949407),(1556,3800421130838347161625),(1558,62129185644621),(1565,15033098307),(1578,423386197419933718),(1580,1013422626436186257),(1583,1040435979809603750),(1584,62128917282903),(1585,170161456337575601869779096912309474443270),(1586,262470492037476332793527459884),(1590,563017031214538822),(1591,8412706208290927378564),(1597,463918594066292761),(1598,262470492369517728866528059396),(1599,563017029805056045),(1601,391858251249393671),(1606,1026939474309972100),(1607,563012082741289047),(1610,62129320009815),(1612,279807395833728110513388732462),(1613,508963388580618281),(1614,563012082607030308),(1616,12752224305),(1618,68726859505751),(1621,53332421533776),(1622,62127776063527),(1623,98414478770258),(1625,262472003526792244406432153644),(1632,15435948111),(1634,252559716987521837668862312452),(1640,62129789739056),(1645,56628540252207),(1647,130306893258900),(1648,32040076413534073967444034),(1649,67077793480783),(1656,391847256133115929),(1657,10847144930335655264275),(1662,68725987008574),(1663,26391030702085),(1664,563003286044237904),(1666,16980590828),(1675,68723436593188),(1676,14647174208971610841094),(1679,67077122302031),(1683,6912958551),(1686,68726724976693),(1687,222657547345936),(1688,32040076255883895471611920),(1692,62129789599789),(1695,563017031214809165),(1698,140750106321055),(1699,6308716599),(1701,6308732987),(1705,14610330271413866733609),(1709,307042076661112988413951754284),(1712,56631157776439),(1715,9297875169613139968124),(1726,76472675441733133778714769),(1728,105015642783906),(1730,7382458423),(1742,67077793103919),(1749,9150409306713055330424),(1752,9076843046387410387110),(1753,623991905946860888497117528197),(1758,62129319952471),(1762,1116971880478351369),(1763,9150301217023463555192),(1764,9150598493085333971064),(1772,67077793480751),(1791,6715412059136742711350),(1796,4575269945379467411493),(1798,53331011706888),(1805,131397948465174),(1809,508960088904769553),(1811,1459221261091119108),(1813,120958896709765),(1816,1153057856666656888),(1817,108309479432200),(1819,1153022121666142361),(1821,508967235126427693),(1823,8301967182756440096913),(1830,125358352932996),(1833,633900261816956547207403921528),(1842,16980312211)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2677677 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8204cc34714a1 0xde61cb836101de 0x5f41b8823f0191 0x3602064c011125a) (w 0x8fe00889ed0456 0xa021c5ca090e5d 0x9e61ac8279195a 0xa0619883330d25)) (q (w 0x30405783b71259 0xf0a060c01106be 0x44126435f80a2 0xe5e008887c849b) (w 0x26821cfc0111219 0x4453143a18022 0xf1e0088a96876f 0x2efa1e8c01107bd))) (q (q (w 0x4450743d98022 0xf860088c2087bf 0x24521f2c0111b01 0x446be43f78022) (w 0xa16008828487f3 0x108a1ffc0110c19 0x4451a44018022 0xcfe008833e880b)) (q (w 0x141a0bec01102f9 0x4404144078022 0x58e00881628107 0x7e202fc01100bd) (w 0x4406f41f98022 0x37600880dc81bf 0x222008c0110435 0xe5c1ba40f981f2)))) (q (q (q (w 0xe7c153822b0742 0x56407c81568437 0xce45da880a81f3 0xce61988ae282af) (w 0x7560ea8271041d 0x82a0fcc23f03f1 0x8fe26b8b611536 0x7b40568e1b0529)) (q (w 0x1cbc15683770742 0x21743b883551222 0x9a442084db023e 0x1faa138c851103a) (w 0x21543218271008e 0x9a426d88410016 0x1d4440e885109da 0x47c558884084e3))) (q (q (w 0x9b44b54375903a 0x29c58b85b30526 0x199a053c38d03b6 0x7cc0f6880b0742) (w 0x4b4210841d012a 0x12a44c141db8646 0x141405381db0baa 0x218a0edc3230a22)) (q (w 0x5cc1cb83a10306 0x6c20f6c26b02ea 0x10bc2d7824d19be 0x3ec3f883b30166) (w 0x7b40b2816702d2 0x11bc23281db09fe 0xc8c00688e31b92 0x2ce1b98511025a))))) (q (q (q (q (w 0x183c1cb81830499 0x114c25481690132 0x2666e48e530fe2 0x21741aa872b06ed) (w 0x1cbc6e28a0682d3 0x338426f84a08307 0x20740c183ed072a 0xdd429a88091092)) (q (w 0x2620c1c81d0836 0x1414055844f08be 0x1dc4176816909a6 0xab4428837310aa) (w 0x31405482328133 0x5a64288667018e 0x3240b7c16f0809 0x13f427f817d02d2))) (q (q (w 0x20dc0c182ad0132 0x1dc425583750166 0x1d4442882711056 0x2fa420e80948133) (w 0xc9409e83db08a6 0x134c19e40958a22 0x3ec08f80950a02 0x29a04ac3b5007e)) (q (w 0x1df422f84a90baa 0x25415680c509ca 0x144419180fb03e6 0x12ac1da8375007e) (w 0x214441583730ee2 0x59462c403f903a 0x25606287f101fa 0x2541ea845f18dd)))) (q (q (q (w 0x60c15680870efe 0x214441587710956 0x1d4404c803f106e 0x1674487403f84e2) (w 0x16bc02f4095874e 0x7c46d8854d047a 0x17e28883230bde 0x207402f80951081)) (q (w 0x9c4415837310aa 0xdbc024409990a2 0x10401d803502f2 0x36ac0fc877908ee) (w 0xd8c2a0894b060a 0x325442081f10ee2 0xfc3f58099106e 0xd6255881d10a2))) (q (q (w 0xdcc42082691055 0x3382005c81d0016 0x125c49188491012 0x210413483a71b7a) (w 0xdaa01fc81d0836 0x2c27684db0c86 0x3382020c851103a 0x47c4fc80498e0a)) (q (w 0x36ac56040998836 0x38ac1b18dc9018e 0x2ce1f683e8814f 0x111c442859b0d55) (w 0x36aa062c07d0542 0x2bc71f833b0022 0x461b187f1014e 0x39404e80dd0ef1)))))) (q (q (q (q (q (w 0x1cbc42d8011001a 0x137c24a84ab018a 0x1fac2f780b319c2 0x106c04c882b0a22) (w 0x212440e885100fa 0xfc02087711012 0xd4428800b10aa 0x12bc148400d8ea2)) (q (w 0x4630084db095a 0x38ac053809d01bd 0x1cbc42d8771007f 0x2cc670849514fa) (w 0xcc419980111056 0x54454387eb065e 0x106c00688370352 0xd403e800b10aa))) (q (q (w 0x21443a888491012 0xda006c4ab103a 0xfdc1268dab02ce 0xd8c1d083710456) (w 0x21440058854806b 0x21d407a835a8017 0xe4c42e8bc901de 0x187201bc6a70d6a)) (q (w 0x1060058601001a 0x11415c811f0df1 0x4b402f80fb0fd6 0x26c204cc841103a) (w 0x1cba04ec29903a2 0x10c4223803f807e 0xa6404e87eb0b86 0x1a1c26286670132)))) (q (q (q (w 0x1b5441587710b4a 0x202427084db1966 0x20dc428881d1092 0x106c1c9889a8133) (w 0x207442488090132 0x3194678409990a2 0x26204ec33309c2 0x1d441998331065e)) (q (w 0x344af80410016 0x5c005860110a2 0x2c3008851001a 0x10608f8704802f) (w 0x137c42e83930fa9 0x1e7c63f80410133 0x180400687511092 0x5e40e80170016))) (q (q (w 0x274571843b1179 0xcc427084df19b6 0x2264218803e8083 0x9bc01a827f0532) (w 0x13146de877109a6 0x21b201ac2691056 0x207201fc6010faa 0x1043f5803f006a)) (q (w 0x234419783310666 0x207442488091b7a 0x2c00680170ea2 0xb6c557400b90a2) (w 0xc82006c07d0296 0xdc200bc5790a22 0xc8c19e40358742 0x10640e82691082))))) (q (q (q (q (w 0x173466281af0e99 0x15146a385a51932 0x222462a8705090a 0xe8c1d48041106e) (w 0x9a426d88491012 0x136c2448851103a 0x7c45364041903a 0x210400580410fd6)) (q (w 0x1dc4428881d04d2 0x151436d88e88083 0x136c15c83a905f2 0x12244048849103a) (w 0x106020881d09b6 0x17841b88261067d 0xffc0fa83090692 0xc1413488410bde))) (q (q (w 0x1043f5813106c6 0x214442a800b103a 0x4246e340418ee2 0x1dc204ec15902b6) (w 0x13b430986430436 0x2ce115824c814f 0x11dc0b9834710c5 0x3160b284610cce)) (q (w 0x340425789970881 0x136c300885d11fa 0x20243f580c98886 0xe8206ec81d1092) (w 0x1dc406fcd451c6e 0x2c32180dd01fb 0x10442884ed0c26 0x37604481528083)))) (q (q (q (w 0xd2c26781050cce 0x215408a800b0ee2 0x22c06241098082 0x12ac08281530112) (w 0x45408488d10016 0x2822044c7710082 0x8432286bd1c4e 0x16442c980a48117)) (q (w 0x2164719879c814b 0x104441b808b014a 0x484404872f00f6 0x4140bc80890246) (w 0xd2c005881d0082 0xfe2044c855099e 0x199c0ab40c5883e 0x4541a581050112))) (q (q (w 0x2c020877110aa 0x207426d88fd0956 0xb54184408990a2 0xffc1a485ef06c6) (w 0x207413488410ee2 0x1fac267811510a2 0x10602088550112 0x214442488090191)) (q (w 0x3f2044c041103a 0x184c276800b0c86 0x10602080890fd6 0x1cba044c1030f71) (w 0x12ac40489490116 0x3f639d872e8117 0x252404584110e5d 0x12ac020832f0016))))))) (q (q (q (q (q (q (w 0x2846e381628117 0x102427480a30fe2 0x2124404835518ca 0x12b4257885d02f2) (w 0x16e419984db0956 0x1dc4197800b020a 0x165a050c81d09da 0x5e4096803b0f3a)) (q (w 0x199c6e380dc8147 0x414051800b020a 0xcbc0058771099e 0x214413488410082) (w 0x29c42a4109903a 0xe3c1c540a78212 0x11546e3847702ae 0x151421484850116))) (q (q (w 0x2c333810509b6 0xcbc25580a70ee2 0x1552084c81d0082 0x38242ea83131662) (w 0x144405280fd10b2 0x16402b8411106e 0x54c045872f011e 0x454090812302ae)) (q (w 0x41433381790212 0x10419788490956 0x1ffc005877109b6 0x20741348841014e) (w 0x15e40e8c6110aa 0x214402b80a118c1 0xe1a02bc81d0082 0x27c04d808f153a)))) (q (q (q (w 0x5e41ff815319be 0x179c25b822280b3 0xec1f2847706e2 0x1643fc8949013e) (w 0x2c255810502f2 0x1fac0538041065e 0x2144134884100ae 0x2144630881d10aa)) (q (w 0x190c718403b903a 0x104197803b0c26 0xee02b87eb09da 0x10604d83e506e1) (w 0x414098898d01b9 0x16626783f880af 0x2a045c1ef0609 0x23e01d882b0172))) (q (q (w 0x1234262883d0139 0x371c01d882b0016 0x2e047800b0ee2 0x1cb439382690e45) (w 0x1843a1403b8e42 0x167425d8bfa80c3 0x276004874e811f 0x207a04fc5ed0385)) (q (w 0x86c3b440a181fe 0x29600f88430c7a 0x21ec1a584cf0509 0x29405082690482) (w 0x18f414240a58016 0x7c421834b099e 0x9a43ef40a78016 0xd9c2fb40b998f6))))) (q (q (q (q (w 0x175405c80cd01fb 0xd2c267863d0f26 0x9a412040b9803e 0x2c05280a10172) (w 0x9a410140a5814e 0x2c05080a7014a 0x29e10d876e814b 0xcac07e40b98c7a)) (q (w 0x175405c8c7b0fd2 0x214c267863d0f26 0x7c052883f013a 0x2272052c00b0142) (w 0x29600580a50c46 0x137427d833910e9 0x336c221820b09ae 0x42a05cca2f0c02))) (q (q (w 0x2d8c1a988bd0d82 0x28bc221820b09ae 0x205c3f780b98172 0x2c00f8815014a) (w 0x14cc0df8134819b 0x22f447185790bae 0x3f630984cd08d6 0x6fc1ce80311b65)) (q (w 0x22c37d4031821e 0x263407e8031026a 0x1d8c04f82b306c6 0x29430988bf1026) (w 0x110c005801f102a 0xc640880cd0fba 0x1084215816f0121 0xbec0e782950b62)))) (q (q (q (w 0xab40e48035015a 0x2b643b483550e4e 0xd615c811f19fa 0x263407d81ef0a81) (w 0x21c04082ee8117 0x112401d4087855a 0x1da44c6808b010e 0x7c41180350fc6)) (q (w 0xd605280310016 0xee4c680870115 0x1f7a043c3a7011d 0xd41348087012a) (w 0x22a018c0a50062 0x1224579876f0042 0x1fa43008d1f079e 0x20144228967120a))) (q (q (w 0x7c41f84f5095e 0x241c3f4403589b6 0x61c3b7872d0076 0x20fc0528a21006a) (w 0x20a440d800b003e 0xd4c3ed40318062 0x9fc30084d7132e 0x2f6c01ac3ab0886)) (q (w 0x1fbc40b801f102a 0x1a5a043c00b014a 0xcc41998699047e 0x7c40a844304fe) (w 0x2c05287ef102e 0x24404383c28123 0x110c27b807d0886 0x13743cf889a810f)))))) (q (q (q (q (q (w 0x82c13f84ef09ae 0x28bc2218601132e 0x205c3f780a5010e 0x21e005801f102a) (w 0x20ec3fd80c90fc5 0x195c0a54091803e 0x11fc6578930813f 0xf3c1c2809f022a)) (q (w 0x24449583a900fa 0x20ec3fd8a871a02 0x1804472801f0ed2 0x4463040918886) (w 0x106c4cb80910662 0x7c41d87fb0c02 0x24600580a509b6 0x304183813703f9))) (q (q (w 0xf641b882470596 0x27e00f85ed06c6 0xc404382690121 0x7c04a8822810f) (w 0x7c4118c7b0fbe 0x29401880871022 0x23459b40878016 0x1b4a048c4f712ce)) (q (w 0xe841b78a11039e 0x61c396809f0802 0x32942cd8cc10122 0x1fa426d8845100a) (w 0x7c41f876f1852 0x7c41f80a51442 0x21c414881b0016 0x9a43a440318062)))) (q (q (q (w 0x24613483e6810f 0x80c030801f010d 0x2c004800b0062 0xc6018800b013a) (w 0x1314005848b17c5 0xacc2fe40878062 0x1e645f28e4c813f 0x190428489bf0bb2)) (q (w 0x190404f84c50916 0x2c018809f8916 0x33625f800a8193 0x297c075800d10e9) (w 0x13940d580ab130a 0x20bc08f80870ed2 0x294066883b02a2 0x7c32085090192))) (q (q (w 0xc4005848b098a 0x3606480cd143e 0x1f8a043c36d0fb9 0x2f8a052c01f06da) (w 0x122c2628dbd09a6 0x2c0188087014a 0x326c1f3400d801a 0x241b6873c810f)) (q (w 0x3240068061010e 0x27a004c0310016 0x20fc04e836d031a 0x206c0058031003e) (w 0x1d6c62a40098012 0x124a005c4db0aae 0x1e4a006c0090be2 0x34075881f07e6))))) (q (q (q (q (w 0x11a2018c2b905be 0x1d8c37d85d903e6 0x4b42888e651162 0x124c40a87d30646) (w 0xb7c07585f10c86 0x22a2043c0090572 0xa6c4e8809f86b2 0x29641a8821059e)) (q (w 0x1d243a3801711a5 0x274403588a6802f 0xbc43ec881b1522 0x23a40cf879b071e) (w 0x204415c82df01d6 0x23a40cf8017001a 0x5c05280870062 0x21c018861315da))) (q (q (w 0x23a416f819f0052 0xc34416400d8572 0x11540fd847310a6 0x33140288c83048a) (w 0x33c424982fb04ee 0x144c006802f023e 0xa417887d90be2 0xb7c07680eb11d2)) (q (w 0x2082018c0090572 0x23a4014800d07ae 0xc601882b905be 0x28cc325835f05f5) (w 0xa6c1ac86931532 0x1f6415c82cf0886 0x163440d808785e2 0xae416f80ed0052)))) (q (q (q (w 0xa41eb88e9035a 0x23a401882b905be 0x2bbc3e7882c814b 0x2401880a51052) (w 0x3400b801a8063 0xc400488e9033e 0x29600d8742801b 0xc43a7800d15de)) (q (w 0xb3c04f400d8012 0x163440d829b0196 0xc615c82e104ae 0x3bc2218103010d) (w 0x206c2c6808781da 0x114411340318062 0x2ae0288b68813f 0x2042018c09f0061))) (q (q (w 0x18c41a140c9844e 0x1f3c67884a1105a 0x209406480ef1022 0xbc43ec80311052) (w 0x79459940318012 0x192419b8685046a 0x1f0408d81170d52 0x32612b82f10fb2)) (q (w 0xa04066c74d0555 0x324300833101c6 0x147c17089c704ae 0x32617887d90572) (w 0x27c06480871035 0x1a4a043c0310b1a 0x27e17887d9019a 0x1db417d82fd0315)))))))) (q (q (q (q (q (q (q (w 0x8ec04f8a990ce6 0x180419880e30502 0x3bc3e7882d13a2 0x21c41488250192) (w 0xbc43ec82b90062 0x6c54a40318012 0x2e442d285a30502 0x19f42bc838f0d8e)) (q (w 0x6cc296852f0cf2 0x110c081874b033e 0x1d1c28883230012 0x11643a140878e92) (w 0x196c18080f10ba6 0x29430080e30502 0x1d2c15c8087112a 0x243a2874f0196))) (q (q (w 0xae406b8278810f 0x12b467186d0814b 0x25842bd8697095e 0x842064c6010662) (w 0x291459981950516 0x32400d87b90626 0x110c0818087014a 0xc43a7874b0e8a)) (q (w 0x2417887d9001a 0x167469c8b88801b 0xbc43ec8443059e 0x3b4474802903be) (w 0x19a2018c2b905be 0x135c43b81611532 0x18246a38357063a 0x23a401482f10fb2)))) (q (q (q (w 0x21e15c82df01da 0x103c2c680311035 0x110c16780888063 0x77c17887d90172) (w 0x2c245b140a58572 0x29440d40b99532 0xc62c68031081e 0x29606b828d19a1)) (q (w 0x3b45c4825906d1 0xae447482df0052 0xb12066c2f10fb2 0x16746c282b903be) (w 0x15ec1bc8bd081af 0x1804109818b1a7e 0xbc43ec81b901ae 0x1a5c33a86930d82))) (q (q (w 0xae40ef859d1b0a 0xbc43ec86930e1e 0x36140f082b903be 0x94c71d40d78b3a) (w 0x361406680d701fb 0x20a4412859d03be 0xc600682b90062 0x2d84267834b1121)) (q (w 0x6cc577857d0ea6 0x1d2c17887d911d2 0x8fc51740cd8af2 0x32c3dc80cc81ff) (w 0x1a4c33e86970b7a 0x1d2c6c284431a72 0x361434b869901fe 0x110c2ce80a51a72))))) (q (q (q (q (w 0xc43a7874b0e8a 0x3617887d9001a 0x52c1e1804b0251 0xaf44638a3309b6) (w 0x198c221893705be 0x296151837e8063 0x28cc5848a91030e 0x654368803101da)) (q (w 0x193c3ea869b118a 0x24dc34986970d32 0x2b6415185c48063 0x110c54a86650a32) (w 0x33632486c90d3a 0x136c3f680471085 0x229a084c009005e 0xb740148937019a))) (q (q (w 0x1172085c2df01da 0x19e428785d31956 0x32ac588410f8366 0x145c2e285d30546) (w 0x13c56c83910a32 0x42c0358a910786 0xa4076810f126e 0x182415d82dd05be)) (q (w 0x18ca085c4430062 0xda08bc5a309ba 0x31840848d01095e 0x182408b810b09b6) (w 0xde22189370062 0x194c453843f079d 0xb7c07682dd0052 0x2a4428c8d5a8217)))) (q (q (q (w 0x180416e810b00d6 0x2e4426b84dd0b96 0xdc2d282ff084e 0x204a01bc443126e) (w 0x46e40a87dd00be 0x42408d857f0a39 0xb742e585cf132e 0xde2218037179e)) (q (w 0x6cc1d886c70cf1 0x240c15480731246 0x48e2218937029e 0xb6039802d1521) (w 0x1a7c0c380a51529 0x1a0433e81230d8e 0x43c0d980070cf2 0xb42d185a50886))) (q (q (w 0x1a8c367400785c2 0x28ac2e283b10546 0x24dc3cb82a90afa 0x1ce2d185a50886) (w 0x52c54880d91575 0xa8c56a8a94814b 0x1b4436a86a10d96 0x2940a280db185a)) (q (w 0x24dc0668073030e 0xb42d185a50886 0x12c1e1407385c2 0x1cc003404b80d6) (w 0xc4c18a8317118a 0x40c08487b90c12 0x1694221804b006e 0x33f43028a94800f)))))) (q (q (q (q (q (w 0xa043ea86cb118a 0x168c00386010662 0xdc08189370b4a 0x1b1c54a40078886) (w 0x163c0d983ef0cf2 0x10fc28c805a8097 0x172c170802d0096 0xbfc21384d709ba)) (q (w 0x40c49b81090f72 0xb60b88b910886 0x180444684270fa9 0x1c0b8802d0097) (w 0x1e22180370206 0x28cc2e2869f0545 0xaa458483f100f2 0xb622189371206))) (q (q (w 0x174c15185150b89 0xe4436882c90d42 0x51c0c3811b1522 0xc4c6a588c5005a) (w 0x24dc08487b90c12 0xb5c07684430206 0x168c2d28037000e 0x231426a889a805b)) (q (w 0xcc414087d51466 0x16942d1802d0c02 0x110c01b8103126e 0x2a52003c00701da) (w 0x13745b086c707de 0xcdc17f86a90d5e 0x40c49b81090f72 0x2e440b8804b0886)))) (q (q (q (w 0x110c01b8103000e 0x184c32180a6800f 0x206a016c0090be2 0x34003802d0212) (w 0x1ac1e140078b1a 0x135c085402d8756 0x182415d89bd1a3e 0x167469c82830062)) (q (w 0x1ee2016c443005a 0x34e40168171007e 0xb6221859d0506 0xb43f482491035) (w 0x3400389eb0b1a 0xb63e78008800f 0xb4321821b0ec9 0x1e00380090be2))) (q (q (w 0x1d0a016c02d1059 0x7c43a288f70322 0x1d2400680070e7a 0x9a43a1400d800e) (w 0x1d3c3a2800d0063 0x2e44b94007800e 0x3603e8b0d12fa 0xb341458ab70d59)) (q (w 0x3ac23c403789ba 0x23f46a384ab058a 0xbc249834b006e 0x2a441c7892b0be2) (w 0x2c34181844300fa 0xde004858d0196 0x190c3b983df0711 0x32c00685f1006e))))) (q (q (q (q (w 0xde00480070b1a 0xa0201fc0870459 0x13541d6803f0276 0x32c00680370c02) (w 0x1f4548858d161a 0x22006c0070606 0x87438e40378562 0x1d7401b864307be)) (q (w 0x1c2f8800d0fc6 0x954481400d8012 0xde03e8b0d12e6 0x3ec23885e70169) (w 0xd8c4c684cf042e 0x124c40a87630e42 0x2a441c785f1005e 0x163401b818700fa))) (q (q (w 0xadc18540378012 0x3ac3bc88c5016a 0x12ac1f684791596 0x124c40f841b18c2) (w 0xdc3b9884306c6 0xe3c2c68b0d0be2 0x1c181807d1522 0xba201bc00d0012)) (q (w 0x1f5412f804b8266 0x2c3447e885d095a 0x110c12783031522 0x209c300807d09aa) (w 0x12c44d405b9256 0x209c02d84d704be 0xdc300824f09aa 0x1634586800d05e2)))) (q (q (q (w 0x1f454884431256 0xc3a006c0070606 0xbc40d4037809e 0x13e00488530097) (w 0xa04396878f0659 0x274401f83df0662 0x152a01fc7e90ffe 0x1634586881b09b6)) (q (w 0x7d41e5829480b7 0xcbc1d088d1015a 0x292a039c36306ee 0x4540d3881b09b6) (w 0x1cc14b80c1155e 0xfc02d81870e5a 0x13c30986430ede 0x2c342f8800d107e))) (q (q (w 0x3600480070b1a 0x26f447e86071595 0xfbc586892b074a 0x1f4548859d1722) (w 0xaec0b88a7e807f 0xfc26b889b0b1e 0x16745c88d3907de 0x110c13f8a91161a)) (q (w 0x163449583a500fa 0x1f541898034807f 0x1dec5fd8a2f0416 0x110c127827f1256) (w 0x342c6803f161a 0x12c0044035800e 0x136c1de81a2807f 0xfc429881b1442))))))) (q (q (q (q (q (q (w 0x163400680350a7a 0xb4006c007161a 0xd61ef8764805b 0xe0c41088af0e46) (w 0x1c44a9814d01da 0x209403e8b0d0be2 0x1a44391403f8012 0x2c341d680351042)) (q (w 0xd601f8009104a 0x19bc1d0826f0d1d 0xd8c060818b06ee 0x2094300899701ea) (w 0x832025c7231052 0xb6c36186510156 0x2c343cf861d0d2e 0xa643778d9c80b7))) (q (q (w 0x21e07a8d3080e7 0x1f40a581150095 0x504024805a8097 0x6402580ef01da) (w 0x1340b688110836 0x2c3401f80350fbe 0x1cc41284d5132e 0x2403e88290c02)) (q (w 0x3401686130c86 0x3600480070be2 0x343a980bf0e85 0x345c2bd8360805b) (w 0x1b2c34b84fb152a 0x2d8426b84db0d82 0x110c379897316c6 0xa7c3a340358c02)))) (q (q (q (w 0x2452a871316ca 0x1cca01fc74f0886 0x184c321803f07be 0x1c3a285f1005a) (w 0x1d14018800d0012 0x1c9a003c00d0e9e 0x1f34421400d8076 0x3d4281879e805b)) (q (w 0xc09482248063 0x47c3b681cc807f 0x62a024c2b9044e 0x10d4485404b82ba) (w 0x31b4632404d8746 0x9142cf8457132e 0x47c678801512b6 0x12b40e54015874e))) (q (q (w 0x3b403586ac814b 0x29e1128149029a 0xee40538037029d 0xdcc40f4037886a) (w 0x27a055c007014f 0x1db449080e308da 0x2ba2056c601132e 0x1bc0c540b580be)) (q (w 0x1a5c04f86750176 0x38c4e880f50a3e 0x19c697406f8c02 0xbe466284c300a2) (w 0x3bc076814112da 0xae430080e300de 0xcbc6508a7880cf 0xd8c577857b0e42))))) (q (q (q (q (w 0x1d8c3ee811b0076 0x27e3f780ad00df 0x27c3f7806700dd 0x1be055800709da) (w 0x1b6a04fc0f50511 0x25b417c828f03ae 0x1bac04f80ed0282 0xb640da409f8572)) (q (w 0x2da402884b1041a 0x1b04180864b0dca 0x1f458686930d2e 0x13544cb805b01da) (w 0x1892028c0ed00fa 0x14c41c7891b006e 0x345c696819f0af2 0xe0c40980510a22))) (q (q (w 0x1c44a9814d01da 0xde40a807d161a 0x2212038c9971a61 0x209c2da804518c6) (w 0xe7448d86250df6 0x204c2888531071e 0x345c6968a87033e 0x66403883310576)) (q (w 0x263404380eb01da 0x27c3ee821d0ec6 0x18044cb8073006e 0x2440a8b0d00fa) (w 0x1c276806f098a 0x18ec44640378156 0xdc2b58aed1556 0xb8a01bc0ab0c26)))) (q (q (q (w 0x1be07e82510996 0x1f5414183b916b5 0x2fec07a814f01ae 0xf0a038c601132e) (w 0x138c1a9840d004e 0x15ec3008d3f145e 0x21e076859d0426 0xeac1dc86650299)) (q (w 0xcc43ea828316b6 0x3b406b808713b6 0x28bc5fd807101de 0x6ca038c601132e) (w 0x19b433d865f007e 0xeac0c582e10cde 0x15c45ad84470b9e 0x2fec06b87d50506))) (q (q (w 0x84c2bd8601132e 0xfe07a80710b3a 0x2d6c22383ab0095 0x276c19887d50506) (w 0xfc07780ed010e 0x18044cb807101ae 0x2ac4f58bfb145e 0xfe01b800709da)) (q (w 0x1f52025c59d00dd 0x125c02d406f81ea 0x1bc07780ed010e 0x1dec300899700e6) (w 0x1f45868bfb145e 0x13b401f80ab142e 0xde40b8037000e 0x1e419783d90e61)))))) (q (q (q (q (q (w 0xadc165814b05be 0xd8c1cd8c5f022a 0xb411387ed03e2 0x2401b802f0032) (w 0x1a1c4c7864a807f 0x46410e868280df 0x254c57387e70296 0x13b4016803f00fa)) (q (w 0x2401b8b45000e 0x18d40b887d4807f 0x173c2e382df03d6 0x103c2ce87850096) (w 0x1c27684bd007e 0x234a01fc009006e 0x12e20d88d11212 0x840a584d518f9))) (q (q (w 0x34045807917ae 0x1f8c30087cb0132 0x992006c22701ea 0x2f5c21384d515c6) (w 0x86300844700f2 0x26c27287410465 0x204054817700a6 0x199c38e82ad018e)) (q (w 0xa9c0594053898a 0xc1c1b882cb00e3 0x17bc0f8808186c6 0x12c197802100a6) (w 0x13b420d87cb0132 0x2d43ec402181ea 0x89c309800d0042 0x8600c8008801b)))) (q (q (q (w 0xcbc040400d801a 0x1f9457685ef03e2 0x184c010800d1076 0x20cc4d8400d844e) (w 0x19c43498d530316 0xf241e681388097 0x1bc373804b00a7 0x2b9c3f3814b0232)) (q (w 0x2c3403e895306a2 0x3607a84ed001a 0x1cfc08f8bfd0029 0x2d6c3ea4015874e) (w 0x1cfc07a8bfb0f96 0xfc0068015074e 0x19da006c037000e 0xf8c1e182150876))) (q (q (w 0x25b402e8147198a 0x47c67880490e0a 0x2d1425e80ed01de 0x274a00ac0090836) (w 0x11c223807909be 0x17c01d88390e62 0x3b407780150fda 0x6420d8b45097a)) (q (w 0x129a00ac009005a 0x33c428d870506ae 0x106c07680ef023e 0x2da41978436807f) (w 0x4741d480c7090e 0x3bc360806f008a 0x1612025c07d01da 0xff202ec66902be))))) (q (q (q (q (w 0x1b140d48b69098e 0x53430482bb12ba 0x12cc02e8069011a 0x12c33886e70316) (w 0x1f401f821d0e62 0x12f407680ef002a 0xb400c841b168a 0x13b401784c50012)) (q (w 0x2401b8007001a 0x195c0a1803c802b 0x167464a83af136a 0xdc5a28015074e) (w 0x5600680ef0012 0xf0201ec0670091 0xfe17486d507ba 0x1c1404c811d08d9))) (q (q (w 0xfa024c601132e 0x16046ec404b89aa 0x28cc23686d50d26 0x176300899700d6) (w 0x17426a824b0095 0x106c300803d0092 0xaec17281b4807b 0x16c025805107ea)) (q (w 0x265c20d80ed01de 0x180403e84d500e6 0x267c2db84fa8093 0x1354024857b0706) (w 0x3bc01e807d00e6 0x27f420d860101da 0x31c0228644807b 0x12ac19786e30e52)))) (q (q (q (w 0x2be45768053088e 0x3bc00c803d15ca 0x244fe861301da 0x3400a800709da) (w 0x9c025403d806e 0x106c64a8d27077a 0xf41d3873f0c02 0x3bc076801513fa)) (q (w 0x2232006c037001a 0x563ea885d0382 0xd8c0408a8918bd 0x1fa42f781f10ede) (w 0xefa013c83f044e 0x19d418d818b087a 0x86426183571966 0x1224122806b0e0e))) (q (q (w 0x25b413b83e3198a 0x13b415c811f19e2 0xbc4298845100a 0x9c07680ef0012) (w 0x23441028ce0804f 0x204396832f00f2 0x138426f876f0076 0x7c402f8047106a)) (q (w 0x13b401387e90bde 0x214c41f8845100a 0x206c0038009005e 0x1c0410f4027801a) (w 0x146c0fb86570f3e 0xef436a403795ce 0x2641c984e10902 0x52c08c806f0d26))))))))) (q (q (q (q (q (q (q (q (w 0x1f43f380f506a2 0x240178853006e 0x318a01dc805108a 0x83c16d82d903a6) (w 0xe4c56b84e1155e 0xf630080ed00fa 0x87c1f883f50dfd 0x1f402d80151a5a)) (q (w 0x180407680ef006e 0x32cc5254015807a 0x6a41c182051a2e 0x1f401e81a1002a) (w 0x13b401d80ed01de 0x2114004802f10a6 0x1c40d8027100a 0x3440d4015801a))) (q (q (w 0x226c5ad888c804f 0x349c1de87cb1372 0xde07a83a705ee 0x17443cf86210301) (w 0x5fc40c8ce1007e 0xdc36a83cf01de 0xe9c17b8d27077a 0x9c01788531646)) (q (w 0x2114402800709da 0x360048015001a 0x1d0a00ac3730ea5 0x11fc1e04027801a) (w 0x2ec01285d30df2 0xae40ff83010002 0x21d41408687112a 0x267c31882f88077)))) (q (q (q (w 0xa0401d88ab0326 0xae41a1887501c6 0x1cac3a3403b8c02 0x17bc0f8805f0102) (w 0x6401d803d8e7a 0x1d3c0048239004e 0x1c00a87490e96 0x67c00b403b801a)) (q (w 0x13544e5401791d2 0x3c42e9802308ae 0xcc4140865b0602 0x24c3428cf3002e) (w 0xec3a5823909da 0xae43a789970836 0x54300802701c6 0x5aa00bc00d000e))) (q (q (w 0x148458e80bb1966 0x258419882db0502 0x38c00b8aef0af6 0x265c01d874b0472) (w 0x9c00380150c02 0x6401e800d0e9e 0x1c00a87490e9e 0x5e004800d004e)) (q (w 0x560068015000d 0xe9c04780950e79 0x3400b874f0036 0x55200bc0270012) (w 0x9ec44a80f50256 0x1c14251403b8ffe 0x18b422c8121007b 0x234c4748581034e))))) (q (q (q (q (w 0x38201fc6010572 0xfa022c23905b6 0x106c01d8045150e 0xf1c389403b8472) (w 0x13b401d873c807f 0x1c00b874b0e9e 0x3401380bf0ea6 0x1cc65987d6800f)) (q (w 0x18044cb806d09aa 0x49422c803c808b 0x14c41c788e10cb2 0x15e42c087470a22) (w 0x34b4543819f034e 0xcc415d80f51a2e 0x8e420d8601008a 0x1d2400b874b0e9e))) (q (q (w 0xbc401380bf0ea6 0x4ba003c00d000e 0x84c4da8b5b01a2 0x349c01b859d17f6) (w 0x5401383a70836 0x1d2c3a78239000e 0x14a2003c017001a 0xf4a006c5690ada)) (q (w 0x2ca431b85ad09ae 0x1e7a00ac6010de6 0x329441240178462 0x116c0c040278ad6) (w 0xf615887ec806f 0xf14413839106f5 0x12622286011c1a 0x25b429d84390349)))) (q (q (q (w 0x12e09383c1078a 0xc00080bb004a 0xdc32840258472 0x143452b8b830ba6) (w 0x1a5c330802503fe 0x8e444a80f50d1e 0x963008cdb0572 0xc05d80230095)) (q (w 0x10cc44240038472 0x3542e985370a72 0x8e15c860104ea 0x8c07880010005) (w 0x8e411d86970cba 0x90c17c400199b6 0xe15c83571a2e 0xc34786610001))) (q (q (w 0x14340c24001804a 0xbdc1a783d28047 0x9669383a7077a 0xde300834111b5) (w 0x540c4807b0091 0x1a3c34b866f0e06 0x6a468b82390ffe 0x81c3378b04802b)) (q (w 0x5c2f4827d0d1e 0x8e44fa84db194a 0x27d400b86968093 0x1ec0ea889a8097) (w 0x1461de84250582 0x1440d48d170301 0xbdc1de86d10096 0x1092025c3a71a4e)))))) (q (q (q (q (q (w 0x8c0d0803700f6 0x349c17b83bd0096 0xe443a4023874e 0x32641fd403991d2) (w 0xb242e9404b9136 0x12e02586070c66 0x16f2028c0a71021 0x205a029c57d16e2)) (q (w 0xbc028405b897a 0x17e25788a080bb 0x265c54380b10191 0x2f1c42340678c02) (w 0x172c4cb406989c2 0x19e401c406b8c16 0xe66c282d10c9e 0x1c0328083000d))) (q (q (w 0x18e031800680df 0x1d8a03cc0f9000d 0x20e3ee808180ae 0x1c390810500b1) (w 0x1c09f857280b3 0xae416f82dd0052 0xd541978aac8053 0x13b42f8885d0052)) (q (w 0x86a014c00909b6 0x13b42f880878c86 0xbc03780290ee6 0x86c00c408b8012) (w 0x190c02380090fd2 0x2401784ed0be2 0x66045806f09b6 0x17c4321821b0ec5)))) (q (q (q (w 0x6403784ed0012 0x59406e40478c26 0x5d4003876310f2 0x207c267834b0146) (w 0x1c08280470032 0x1f8c02b87688033 0x1dca023c019000e 0x24017800700ae)) (q (w 0x54c007837c80af 0x1a92007c105099e 0xef459c86851a4e 0x1f9444283a70b4e) (w 0x8e426d80290fc6 0x1bc00c8007027e 0x3582014c009005e 0x359c03c406f89b6))) (q (q (w 0x1bc032848d0086 0xa4016803d0ee6 0x240178019000e 0xa417880468053) (w 0x2ec40318064805b 0x15c0038029005a 0x4fc00040298052 0x274466d8817000e)) (q (w 0x600c8029102a 0x1234021887900f1 0x1c01480011022 0x601480070106) (w 0x1434029859f0095 0x4fc11c8039058a 0x361415c81df000e 0x361469c80bd0b3a))))) (q (q (q (q (w 0xae40ef859d0886 0x205440b80511036 0x6601480010032 0x400c80810079) (w 0x60048029000e 0xd5c522828b1679 0x4fc44185530112 0x6600087ff000e)) (q (w 0x243b1802f0ee5 0x1c84333807e8053 0x1c004802f099e 0x23a45a68894805b) (w 0x136c6a38545000a 0x16c003813f15ba 0x43ff82b90012 0x31201cc81b000b))) (q (q (w 0xf1c1b2821710f2 0x59c02c8721005a 0x133c3e981750dee 0x13b400c81050696) (w 0xe40658443000e 0x16c0148005103e 0x2401e80090002 0xe741e88982800b)) (q (w 0x220c3178839019e 0x159c3bf80c7065e 0x13141c78a090e62 0x123409f8105033a) (w 0x415c8add000e 0x1c032802910a6 0x14004805100ba 0xf12002c009007a)))) (q (q (q (w 0x23ec2c5878b07d6 0x4fc11c840300be 0x1bcc39b4019800e 0x1bf400c807b0312) (w 0x1a5c32786990cea 0x1c09f8239002e 0x62401a40178002 0x1a5c34c867501fe)) (q (w 0x66003813f0472 0x1c09f800301e9 0x5c44380148007 0x1ffc13d8007027e) (w 0xa7c00c40158002 0x19c08b84431026 0x1ffc3008003002a 0x9ec003813f0472))) (q (q (w 0x5640b80090002 0x21424488270f05 0x3a43258b3505ea 0x9c00185450d26) (w 0x8e43ff8cfd09b6 0x13b413d8007027e 0x5400082b915ba 0xd543c38762802b)) (q (w 0x4c4568a7b022a 0x67426284730066 0x8dc1ae881301ca 0x4fc3ff86011036) (w 0x194246827b0572 0x40828817002a 0xa1c1524013800e 0x1d467f8403078a))))))) (q (q (q (q (q (q (w 0x3a413184570176 0x1a6418082290ba6 0x1ffc15c80030d26 0x413d80250c02) (w 0xe003813f0472 0xc7c2c380550539 0x6a444182011a2e 0x4fc11c80250006)) (q (w 0x194246827b0572 0x43ff8007002a 0xea001c8450026 0x9ec09f8239004a) (w 0x2fe200bc0070002 0x2c8457284ab09a6 0x1234001801715f2 0x4c003801500ca))) (q (q (w 0x12b41c04003800a 0x12401b820918fe 0x1c09f82390046 0x34c4fa86010002) (w 0xc3f4401389b6 0x34c04b8034802b 0x27d426d8c8f022e 0x1c09f82390c02)) (q (w 0x22bc00080a500d6 0x42f887e1002f 0x543ee87e5000a 0x1c001800900ca) (w 0x173426c889a8033 0x14741c8861504be 0x27ec64e8d1702f6 0x6a4543857b0162)))) (q (q (q (w 0x4fc11c80650032 0xc3ee87e5000e 0x4002801500d6 0x8601087dc8033) (w 0x12ac1cc877f0219 0x3d43cf803101d6 0x840228007091a 0xd743f088af0e3a)) (q (w 0x1f7400a8019091a 0x8e400280030fca 0x42f88007027e 0x30c02040038012) (w 0x1c841a5800f02f2 0x400185f1115e 0x133c00381050012 0xd2c57a4005903e))) (q (q (w 0x1c08284cf000a 0x16053881b103e 0x1d8a007c6430801 0x242f8864301be) (w 0x143098003000e 0x142768076800b 0x72002c003000e 0x4a00ac5b90336)) (q (w 0x1400182f10c02 0x1940278005004e 0x22bc3984013800e 0x1401780010be2) (w 0x16342f880170012 0x5e0048001000a 0x3e00185f1001d 0x5c0048005005e))))) (q (q (q (q (w 0x5e00380650026 0x297439885271071 0x2dc10740198002 0x2e6c711807b0b02) (w 0xc178872514c2 0x360008005001a 0x2a1c5b2832f15d5 0x42f88019001a)) (q (w 0x1c03284430012 0x400780088003 0x1401780170026 0x44c00140018012) (w 0x3dc000c0070002 0x40de818e8007 0x1e00081e8800b 0x17ea004c0010bf6))) (q (q (w 0x79c23c400d8002 0x4441a688b11a0a 0x4444398001099e 0xdcc2498001099e) (w 0x26004800310aa 0x210c12081c70141 0x42fd8009003e 0x407b87428013)) (q (w 0x59c5cd803e801f 0xddc0ba8ae3052e 0x44438f84ab095a 0x190c6a38355064e) (w 0x136c67e89f5022e 0xbc43ec861309da 0x3dc3a787330c02 0x16741a140138002)))) (q (q (q (w 0x5200bc2f10fb2 0x128a00ac0010e3e 0x272c15f82f908fa 0x137c30082f10fb2) (w 0x1204522806c8033 0x160463684d511a6 0x5c300885d0032 0x1f641a185a50836)) (q (w 0xc046a9401985e2 0xbd4179820f0ba6 0x13544e584570e0a 0x169400c835700da) (w 0x4c00b841b0686 0x3dc3a5800f0e9e 0xbc43ec8513000a 0x5e00080090c02))) (q (q (w 0x39a00cc001031d 0x47c17887d90016 0x84c0e2853e8017 0x191c2ce8629033e) (w 0x205417887d903b2 0x1440d80090652 0x34645b1401d802e 0x2344550832703ba)) (q (w 0x8600082f10fb2 0xe3c01081111401 0x24ac5488493049e 0x100c09f84ed0886) (w 0x1f430084d500e6 0x932010c001102e 0xecc04d842f0b5e 0x139c22680af02ce)))))) (q (q (q (q (q (w 0x542a380c702f2 0x4088871f098a 0x844088763002b 0x22bc00e85350e42) (w 0x5c002881b0012 0x13b4013800a803b 0x338418d83e88017 0x1892011c3270043)) (q (w 0x96c17583eb0636 0x82012c60111f6 0x100c0058025108a 0xbc43ec851300fa) (w 0x2408f87050c02 0x110c2c683108017 0x8617887d919fa 0x19bc37081390d49))) (q (q (w 0x53426a80210316 0x2c034807d115e 0xbc43ec86010e0a 0x5c00e811f000a) (w 0x160418c400b8012 0x11e414c82e90956 0x93c079838f0056 0x110c2c68a910926)) (q (w 0xbc43ec84ed010a 0x31ec03e811f027e 0x457380eb009a 0x40058266802f) (w 0x8600087c8803b 0x2c3ee401d803a 0xb0c42b84a2804b 0x44423986d108aa)))) (q (q (q (w 0x12d406984ab095a 0x180426d8cfd1542 0x1f943ec80090a26 0x124c03e82070002) (w 0x1f7c0128005027e 0x2fea013c00b003a 0x43008d270046 0x1f8c00a875c8047)) (q (w 0x1f6430080730046 0x13403e84ed0fca 0x143f488af0e3a 0x24012801d004e) (w 0x182005c0210016 0x9ca00ac00b0be2 0x2c0de81c30222 0x1ac45f3401d8002))) (q (q (w 0x18042ce863506aa 0x286439040238002 0x8c4088641080e 0x206c0ec80090ec6) (w 0x4005801f102a 0x5600a80050fba 0x176400084c50cd5 0xf9c134809c8047)) (q (w 0x31ec012c00b002a 0xf62013c005002a 0x44438f822f058e 0x33f448b83550e4e) (w 0x9c000801f023e 0x2c0048025000a 0x278c00e4009802a 0x80c04e83a70916))))) (q (q (q (q (w 0x17e200ec00b07ce 0x8e24586410046 0x1400a8c7b0039 0x8c41140058012) (w 0x2c00f8009000a 0x1f8c1a28014800b 0x260058005003e 0x1d742038dff076d)) (q (w 0x1fa42fc85db03c6 0x243ef848b0c82 0x2c00f80050fc6 0x1600087c90002) (w 0x8ba004c0010e3d 0x4088400b8002 0x7600082c6802b 0x13ca011c0010775))) (q (q (w 0x415740258002 0xa600085dc804f 0xc9a015c0010669 0x4335402d8002) (w 0xce00081ba8063 0x99a01ac001036d 0x2400540018002 0xde12e881c8017)) (q (w 0x1dca01cc00907c1 0x34043403b801a 0x54005403b8076 0x1d8c01380868017) (w 0x34002800f1022 0xdc0808812801f 0x1400785f10142 0x9e1b38944801f)))) (q (q (q (w 0x215200dc01b0ea1 0xf43f54007800e 0x3400340378042 0x2c0198c8c807b) (w 0x124c0028019002a 0x215c16940338006 0x540188455020e 0xb425584ad0926)) (q (w 0x32944fa885d01a6 0x180400184db1876 0x241a016c00f007a 0x27400f883f1442) (w 0x1f82016c00f005a 0x1fa2018c0050042 0x11d2016c02d0042 0x2ba46718aef02f6))) (q (q (w 0x15ec300861309b6 0x34421403d800a 0xec00f8269007f 0x15da01dc02d001e) (w 0x1c0178841056a 0xc00d803b11b2 0xe01b8005001e 0x7c01d88d9007d)) (q (w 0x3c01680030122 0x6e01087ec800f 0xd2c31e8023004d 0xc00f80070036) (w 0x2001c0050076 0x42000c0210026 0x338c2b585cd0442 0x136c442848511f6)))))))) (q (q (q (w 0xd5c00b857b0c02 0x47c3ec803319fa 0xb4001800105e2 0xf40184001801e) (w 0xc016800f0002 0xe426887688003 0x2c01a801d00e2 0x24408f801f0032)) (q (w 0x2c00e83d8800f 0x245c1aa87270012 0x47c00388d919fa 0x65a003c091003e) (w 0x4003801f0042 0x6016800f0006 0xe000800d1059 0xaa003c0011051))) (q (q (w 0x29144e5831b05ce 0x1fcc101811f0e0a 0x37645778ce3104a 0x2084003800f0af6) (w 0x1400186010002 0x600080150052 0x131400585e70049 0x80050012)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h58 h59 h63 h64 h78 h80 h92 h96 h100 h106 h107 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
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
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2677677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4093,(R u1 Z3 1),(R u1 Z3 1)⟩,Z990,(R u101 Z1939 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z173,(R Z1154 u151 151),Z2188,Z3496⟩,⟨(R u78 Z496 78),Z1384,(R Z2483 u80 80),Z3817⟩,⟨(R Z773 u80 80),(R u37 (R u1 Z1672 1) 37),Z2767,Z3990⟩⟩,⟨⟨⟨Z35,Z4133,Z35,Z35⟩,Z1034,(R u101 Z1987 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z291 78),Z1201,(R u37 Z2291 37),Z3550⟩,⟨Z528,(R u85 Z1481 85),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3908 u107 107)⟩,⟨Z894,Z1765,Z2813,Z4012⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4151,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),Z2027,(R u96 Z3309 96)⟩,⟨Z382,(R u57 Z1251 57),(R u106 Z2366 106),Z3635⟩,⟨Z566,(R u96 Z1537 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3927⟩,⟨Z926,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R Z2882 u52 52) u184 184),Z4034⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1106 85),(R u121 (R u106 Z2100 106) 121),Z3424⟩,⟨(R u65 Z441 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u63 Z2399 63),Z3703⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u96 Z1584 96),(R (R Z2696 u100 100) u120 120),(R Z3968 u15 15)⟩,⟨Z956,(R u101 Z1901 101),(R u121 Z2941 121),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4097,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1958,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z181,(R u85 Z1159 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3503⟩,⟨(R u106 Z500 106),(R Z1390 u92 92),(R Z2487 u80 80),Z3824⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u101 (R u65 Z1698 65) 101),Z2771,(R Z3998 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4137 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1039 u92 92),(R u101 Z1997 101),(R Z3209 u122 122)⟩,⟨Z331,Z1214,Z2325,Z3598⟩,⟨(R Z538 u15 15),(R u85 Z1490 85),Z2586,Z3912⟩,⟨Z898,(R u36 Z1774 36),(R u63 Z2824 63),Z4018⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4156,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1068 85),Z2031,Z3319⟩,⟨(R Z403 u80 80),(R u121 Z1271 121),(R u78 Z2370 78),Z3644⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u96 Z1541 96),Z2636,Z3933⟩,⟨Z930,(R u37 Z1876 37),(R u57 Z2924 57),Z4041⟩⟩,⟨⟨Z149,(R u85 Z1110 85),(R u106 Z2152 106),Z3445⟩,⟨Z455,(R (R Z1337 u92 92) u122 122),(R (R Z2429 u107 107) u127 127),Z3746⟩,⟨(R u78 Z648 78),Z1596,(R u37 (R u21 Z2710 21) 37),(R Z3974 u15 15)⟩,⟨Z967,(R u37 Z1907 37),(R (R u121 Z2945 121) u122 122),(R Z4061 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4124 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R Z3155 u127 127)⟩,⟨(R Z191 u100 100),(R u85 Z1170 85),Z2268,Z3519⟩,⟨(R u106 (R u78 Z504 78) 106),Z1447,(R u121 Z2516 121),Z3868⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1724 36),Z2796,Z4002⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4142,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1046 21),Z2011,(R u63 Z3231 63)⟩,⟨Z343,(R u96 Z1222 96),(R (R Z2351 u14 14) u42 42),Z3606⟩,⟨Z544,Z1507,(R Z2592 u122 122),Z3916⟩,⟨Z903,Z1791,(R (R Z2853 u120 120) u127 127),Z4025⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4162 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1077 21),(R (R Z2058 u100 100) u120 120),Z3325⟩,⟨(R u1 Z408 1),Z1282,(R u78 Z2375 78),Z3661⟩,⟨Z600,(R u78 Z1545 78),Z2644,Z3937⟩,⟨Z941,(R u101 Z1889 101),(R u57 Z2928 57),Z4045⟩⟩,⟨⟨Z155,(R u21 Z1130 21),(R (R u106 Z2164 106) u122 122),Z3471⟩,⟨(R (R Z481 u14 14) u42 42),Z1341,Z2450,Z3756⟩,⟨(R (R u78 Z718 78) u80 80),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u101 (R u85 Z2736 85) 101),(R Z3978 u15 15)⟩,⟨Z971,(R u37 Z1913 37),Z3052,(R Z4084 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4128 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1022,(R u37 Z1974 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z284 78),Z1189,(R u37 Z2281 37),Z3525⟩,⟨Z516,(R u21 Z1456 21),Z2560,Z3900⟩,⟨(R u85 (R u65 Z868 65) 85),(R u106 Z1755 106),(R Z2803 u120 120),Z4007⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4146,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1053 21),(R u36 Z2022 36),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z352 u69 69),(R u57 Z1239 57),(R u106 Z2356 106),Z3612⟩,⟨(R Z560 u107 107),(R u96 Z1527 96),Z2610,Z3922⟩,⟨Z922,(R u36 Z1825 36),Z2869,Z4029⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1083 21),(R u57 Z2080 57),Z3412⟩,⟨(R u1 Z421 1),Z1296,Z2387,Z3668⟩,⟨(R (R Z616 u80 80) u92 92),(R u63 Z1571 63),Z2677,(R Z3963 u15 15)⟩,⟨Z945,(R u101 Z1894 101),(R u121 Z2937 121),Z4051⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1141 21),(R (R u106 Z2169 106) u122 122),Z3488⟩,⟨(R u106 Z489 106),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3773⟩,⟨(R (R u78 Z723 78) u80 80),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2753,Z3983⟩,⟨Z982,(R u101 Z1935 101),(R (R Z3101 u92 92) u122 122),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4094,(R u1 Z5 1),(R u1 Z5 1)⟩,Z992,(R u101 Z1940 101),(R u57 Z3111 57)⟩,⟨Z175,(R u85 Z1156 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3498⟩,⟨(R u78 Z497 78),Z1387,(R Z2484 u80 80),Z3820⟩,⟨(R Z774 u80 80),(R u37 (R u1 Z1677 1) 37),Z2768,Z3991⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4134,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1036 u92 92),(R u101 Z1988 101),(R Z3205 u122 122)⟩,⟨(R u78 Z293 78),(R Z1203 u32 32),(R Z2299 u173 173),Z3551⟩,⟨Z532,(R u85 Z1482 85),Z2579,Z3909⟩,⟨Z895,(R u36 Z1770 36),(R u63 Z2814 63),Z4013⟩⟩,⟨⟨⟨Z87,Z4152,Z87,Z87⟩,(R u85 Z1064 85),(R u36 Z2028 36),(R (R Z3311 u120 120) u127 127)⟩,⟨Z391,Z1256,(R u106 Z2367 106),Z3639⟩,⟨Z567,(R u96 (R u78 Z1538 78) 96),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3930 u107 107)⟩,⟨Z927,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4036⟩⟩,⟨⟨Z139,(R u85 Z1107 85),(R u106 Z2144 106),Z3425⟩,⟨(R u65 Z443 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2404 u15 15),Z3742⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 Z1585 96),(R (R Z2698 u100 100) u120 120),(R (R Z3971 u15 15) u107 107)⟩,⟨Z957,(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121),Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4098,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1012 u52 52) u148 148),(R u37 Z1959 37),(R u121 Z3137 121)⟩,⟨Z184,(R u85 Z1166 85),(R u106 Z2261 106),Z3505⟩,⟨(R u106 Z501 106),(R Z1391 u92 92),Z2488,Z3825⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 (R u65 Z1703 65) 101),Z2776,Z3999⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4138,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1040 u92 92),(R u101 Z1998 101),(R Z3210 u122 122)⟩,⟨Z333,(R u96 Z1216 96),Z2329,Z3601⟩,⟨Z539,(R u85 Z1493 85),(R Z2588 u122 122),Z3913⟩,⟨Z899,(R u36 Z1775 36),(R u63 Z2826 63),Z4020⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4157,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1069 85),Z2035,Z3321⟩,⟨(R Z404 u80 80),(R u121 Z1274 121),(R u78 Z2371 78),Z3645⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u96 (R u78 Z1542 78) 96),Z2641,Z3934⟩,⟨Z932,(R u37 Z1879 37),(R u57 Z2925 57),Z4042⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1111 85),(R u106 Z2154 106),Z3447⟩,⟨Z459,(R (R Z1338 u92 92) u122 122),(R (R Z2434 u107 107) u127 127),Z3747⟩,⟨(R u78 Z650 78),(R u96 Z1634 96),(R u37 (R u21 Z2716 21) 37),(R Z3975 u15 15)⟩,⟨Z968,(R u37 Z1908 37),(R u121 Z3027 121),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4125 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1016,(R u37 Z1970 37),Z3158⟩,⟨(R Z192 u100 100),(R u85 Z1171 85),(R (R Z2274 u100 100) u107 107),Z3521⟩,⟨(R u106 Z505 106),(R u21 Z1449 21),Z2541,Z3895⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1725 36),Z2797,Z4003⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4143,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1049 21),(R u36 Z2016 36),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z344,(R u96 Z1225 96),(R (R Z2352 u14 14) u42 42),Z3608⟩,⟨Z546,Z1518,(R Z2593 u122 122),(R Z3919 u15 15)⟩,⟨Z906,Z1810,(R (R Z2856 u120 120) u127 127),Z4026⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4163 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1078 21),(R (R Z2060 u100 100) u120 120),Z3327⟩,⟨(R u1 Z414 1),Z1288,Z2382,Z3663⟩,⟨(R (R Z612 u80 80) u92 92),(R u78 Z1546 78),Z2645,Z3938⟩,⟨Z942,(R u101 Z1890 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4046 u120 120)⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1131 21),(R (R u106 Z2166 106) u122 122),Z3472⟩,⟨(R (R Z484 u14 14) u42 42),Z1353,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3765⟩,⟨(R (R u78 Z719 78) u80 80),(R u96 (R Z1654 u92 92) 96),(R u101 (R u85 Z2742 85) 101),(R Z3979 u15 15)⟩,⟨Z972,(R u101 Z1932 101),Z3095,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4129 u107 107) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,(R Z1983 u167 167),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z287 78),Z1194,(R u37 Z2284 37),Z3545⟩,⟨Z520,(R u21 Z1458 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3901⟩,⟨(R u85 (R u65 Z873 65) 85),(R u106 Z1756 106),Z2806,Z4008⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4148,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2023 36),Z3302⟩,⟨Z353,(R u57 Z1242 57),Z2358,Z3613⟩,⟨(R Z562 u107 107),(R u96 (R u78 Z1529 78) 96),Z2613,Z3923⟩,⟨Z923,(R u36 Z1831 36),Z2875,(R Z4030 u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1085 21),(R u57 Z2083 57),Z3415⟩,⟨(R Z429 u137 137),Z1305,(R u63 Z2388 63),Z3670⟩,⟨(R (R Z617 u80 80) u92 92),(R (R Z1574 u15 15) u32 32),Z2682,(R Z3964 u15 15)⟩,⟨Z946,(R u101 Z1895 101),(R u121 Z2938 121),Z4052⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1142 21),Z2181,Z3489⟩,⟨(R u78 Z491 78),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2466,Z3774⟩,⟨Z762,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2764,Z3984⟩,⟨Z983,(R u101 Z1936 101),(R (R Z3102 u92 92) u122 122),Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4095 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,Z995,(R u101 Z1941 101),(R u57 Z3112 57)⟩,⟨Z178,(R u85 Z1157 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3500⟩,⟨(R u106 (R u78 Z498 78) 106),(R Z1388 u92 92),(R Z2485 u80 80),Z3821⟩,⟨(R Z775 u80 80),(R u37 (R u1 Z1678 1) 37),Z2769,Z3992⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4135,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1037 u92 92),(R u101 Z1995 101),(R Z3206 u122 122)⟩,⟨(R Z296 u69 69),(R Z1206 u32 32),(R u101 Z2311 101),Z3557⟩,⟨(R Z533 u15 15),(R u85 Z1487 85),Z2580,Z3910⟩,⟨Z896,(R u36 Z1771 36),(R u63 Z2815 63),Z4014⟩⟩,⟨⟨⟨Z88,(R Z4154 u120 120),Z88,Z88⟩,(R u85 Z1065 85),(R u36 Z2029 36),Z3317⟩,⟨(R Z400 u80 80),(R u121 Z1265 121),(R u106 (R u78 Z2368 78) 106),Z3641⟩,⟨Z570,(R u96 Z1539 96),Z2629,Z3931⟩,⟨Z928,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4037⟩⟩,⟨⟨Z141,(R u85 Z1108 85),(R u106 Z2145 106),Z3427⟩,⟨(R u65 Z447 65),Z1331,Z2412,Z3743⟩,⟨(R u78 Z645 78),(R u96 Z1587 96),(R (R Z2699 u100 100) u120 120),(R Z3972 u15 15)⟩,⟨Z959,Z1905,(R u121 Z2943 121),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4099,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1960 37),(R u121 Z3138 121)⟩,⟨(R Z189 u100 100),(R u85 Z1167 85),(R u106 Z2262 106),Z3506⟩,⟨(R u78 Z502 78),(R Z1392 u92 92),(R u57 Z2490 57),Z3854⟩,⟨Z830,(R u101 (R u65 Z1704 65) 101),Z2777,Z4000⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4139,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1041 u92 92),(R u101 Z2000 101),(R u63 Z3225 63)⟩,⟨Z334,(R u96 Z1219 96),Z2332,Z3602⟩,⟨Z541,Z1496,(R Z2589 u122 122),(R Z3914 u120 120)⟩,⟨Z901,Z1782,Z2829,Z4021⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4158,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2046,Z3322⟩,⟨(R Z405 u80 80),(R u121 Z1277 121),(R u106 (R u78 Z2373 78) 106),Z3649⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u78 Z1543 78),Z2642,Z3935⟩,⟨Z934,(R u37 Z1885 37),(R u57 Z2926 57),Z4043⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1112 85),(R u106 Z2156 106),Z3469⟩,⟨Z462,(R Z1339 u122 122),Z2435,Z3749⟩,⟨(R Z670 u69 69),(R u96 Z1641 96),(R u37 (R u21 Z2719 21) 37),(R Z3976 u15 15)⟩,⟨Z969,(R u37 Z1910 37),(R u121 Z3029 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4126 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1018,(R u37 Z1971 37),Z3168⟩,⟨(R Z193 u100 100),Z1180,Z2276,Z3522⟩,⟨Z512,(R u21 Z1452 21),Z2547,(R Z3897 u15 15)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1728 36),Z2798,Z4004⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4144 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1050 21),(R u36 Z2017 36),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z346,(R Z1231 u120 120),(R (R Z2354 u14 14) u42 42),Z3610⟩,⟨Z550,(R (R Z1521 u14 14) u32 32),Z2594,Z3920⟩,⟨Z908,(R (R Z1813 u100 100) u107 107),Z2862,Z4027⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4165,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1080 21),Z2064,Z3328⟩,⟨(R u1 Z415 1),Z1293,Z2383,Z3665⟩,⟨(R Z613 u80 80),Z1553,Z2646,(R Z3961 u15 15)⟩,⟨Z943,(R u101 Z1891 101),(R u121 Z2935 121),Z4047⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1133 21),(R (R u106 Z2167 106) u122 122),Z3473⟩,⟨(R u78 Z486 78),Z1358,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3767⟩,⟨(R (R u78 Z720 78) u80 80),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u101 (R u85 Z2745 85) 101),Z3981⟩,⟨Z980,(R u101 Z1933 101),(R Z3099 u122 122),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4130 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1028,(R u101 Z1985 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z288 78),Z1195,(R u37 Z2285 37),Z3546⟩,⟨Z521,(R Z1470 u157 157),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3902⟩,⟨(R u85 (R u65 Z875 65) 85),(R u106 Z1758 106),(R u63 Z2811 63),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4149,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),(R u36 Z2024 36),(R u96 Z3303 96)⟩,⟨Z370,(R u57 Z1245 57),(R u78 Z2359 78),Z3632⟩,⟨(R Z564 u107 107),(R u96 Z1530 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3924⟩,⟨Z924,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4031⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1103 85),(R Z2086 u42 42),Z3417⟩,⟨(R u65 Z434 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u63 Z2390 63),Z3689⟩,⟨Z618,(R u96 Z1580 96),Z2688,(R Z3965 u15 15)⟩,⟨Z953,(R u101 Z1896 101),(R u121 Z2939 121),(R Z4055 u107 107)⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1143 21),Z2183,Z3491⟩,⟨(R u106 (R u78 Z492 78) 106),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2467,Z3810⟩,⟨Z764,Z1659,Z2765,Z3985⟩,⟨Z985,(R u101 Z1937 101),(R (R Z3104 u92 92) u122 122),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4096 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1001,Z1957,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z179,(R u85 Z1158 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3501⟩,⟨Z499,(R Z1389 u92 92),(R Z2486 u80 80),Z3823⟩,⟨Z795,(R u101 (R u65 Z1692 65) 101),Z2770,(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4136,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1038,(R u101 Z1996 101),(R Z3207 u122 122)⟩,⟨(R (R Z326 u5 5) u15 15),(R u96 Z1213 96),(R u101 Z2317 101),Z3560⟩,⟨(R Z534 u15 15),(R u85 Z1488 85),Z2583,Z3911⟩,⟨Z897,(R u36 Z1773 36),(R u63 Z2823 63),Z4017⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4155 u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),(R u36 Z2030 36),Z3318⟩,⟨(R Z401 u80 80),(R u121 Z1268 121),Z2369,Z3642⟩,⟨Z576,(R u96 (R u78 Z1540 78) 96),Z2630,Z3932⟩,⟨Z929,(R u37 Z1875 37),(R u57 Z2923 57),(R Z4040 u107 107)⟩⟩,⟨⟨(R u36 Z148 36),(R u85 Z1109 85),(R u106 Z2147 106),Z3443⟩,⟨(R u65 Z449 65),(R (R Z1336 u92 92) u122 122),Z2417,Z3745⟩,⟨(R u78 Z647 78),Z1591,Z2700,(R Z3973 u15 15)⟩,⟨Z962,(R u37 Z1906 37),(R u121 Z2944 121),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4100,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R u121 Z3150 121)⟩,⟨(R Z190 u100 100),(R u85 Z1168 85),(R u106 Z2265 106),Z3517⟩,⟨(R u106 (R u78 Z503 78) 106),Z1393,Z2511,Z3866⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,Z2778,Z4001⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4141,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1045 21),Z2009,(R u63 Z3227 63)⟩,⟨Z335,Z1220,Z2343,Z3603⟩,⟨Z543,Z1500,(R Z2591 u122 122),Z3915⟩,⟨Z902,Z1785,Z2851,(R Z4024 u107 107)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4159,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,Z2052,Z3323⟩,⟨Z406,(R u121 Z1280 121),(R u106 (R u78 Z2374 78) 106),Z3651⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1544,Z2643,(R Z3936 u120 120)⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),Z4044⟩⟩,⟨⟨(R u36 Z154 36),Z1129,(R u106 Z2158 106),Z3470⟩,⟨Z473,(R (R Z1340 u92 92) u122 122),Z2439,Z3752⟩,⟨(R u78 Z705 78),(R u96 Z1647 96),(R u37 (R u21 Z2720 21) 37),(R (R Z3977 u15 15) u120 120)⟩,⟨Z970,(R u37 Z1911 37),(R u121 Z3040 121),(R Z4083 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4127 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1021,(R u37 Z1972 37),Z3178⟩,⟨Z247,Z1182,(R u37 Z2278 37),Z3524⟩,⟨Z515,(R u21 Z1455 21),Z2551,Z3899⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1737 u42 42),(R Z2802 u120 120),Z4006⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4145,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1052 21),Z2019,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z349 u69 69),Z1235,(R (R Z2355 u14 14) u42 42),Z3611⟩,⟨Z555,(R (R Z1524 u14 14) u32 32),Z2607,Z3921⟩,⟨Z920,(R u36 Z1819 36),Z2863,Z4028⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1081 21),(R u57 Z2076 57),Z3384⟩,⟨(R u1 Z420 1),Z1294,(R u63 Z2385 63),Z3666⟩,⟨(R (R Z614 u80 80) u92 92),(R u63 Z1566 63),Z2675,(R Z3962 u15 15)⟩,⟨Z944,(R u101 Z1892 101),(R u121 Z2936 121),Z4048⟩⟩,⟨⟨Z158,(R u21 Z1140 21),(R (R u106 Z2168 106) u122 122),Z3475⟩,⟨Z488,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3769⟩,⟨(R (R u78 Z721 78) u80 80),(R u96 (R Z1656 u80 80) 96),(R u101 (R u85 Z2746 85) 101),Z3982⟩,⟨Z981,(R u101 Z1934 101),(R (R Z3100 u92 92) u122 122),Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4131 u107 107),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1031,(R u101 Z1986 101),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u78 Z290 78),Z1198,(R u37 Z2287 37),Z3547⟩,⟨Z522,(R u85 Z1475 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3905⟩,⟨Z883,(R Z1761 u100 100),Z2812,(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4150 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1061 85),Z2025,(R u96 Z3306 96)⟩,⟨(R Z376 u136 136),(R u57 Z1248 57),(R u106 (R u78 Z2362 78) 106),Z3633⟩,⟨Z565,(R u78 Z1536 78),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3926⟩,⟨Z925,(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4032⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1105 85),(R u121 (R u106 Z2096 106) 121),Z3422⟩,⟨(R u65 Z437 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u63 Z2394 63),Z3697⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u96 Z1582 96),(R (R Z2694 u100 100) u120 120),(R Z3967 u15 15)⟩,⟨Z954,(R u101 Z1898 101),(R u121 Z2940 121),Z4056⟩⟩,⟨⟨Z172,(R u21 Z1144 21),Z2185,Z3495⟩,⟨(R u106 Z495 106),Z1381,Z2478,Z3816⟩,⟨(R Z771 u80 80),(R u37 (R u1 Z1666 1) 37),Z2766,Z3986⟩,⟨Z989,(R u101 Z1938 101),Z3105,Z4092⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
