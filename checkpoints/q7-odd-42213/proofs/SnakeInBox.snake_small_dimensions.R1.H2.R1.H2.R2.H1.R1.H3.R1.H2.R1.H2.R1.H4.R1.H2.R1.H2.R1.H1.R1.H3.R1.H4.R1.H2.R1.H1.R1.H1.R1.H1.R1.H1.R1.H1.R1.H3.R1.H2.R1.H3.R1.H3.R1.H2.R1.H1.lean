import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2540741 : Store4 := (node (node (node (node (node (lf 57349) (lf 12685107355) (lf 876643) (lf 3506547)) (node (lf 82209907429028706310520840) (lf 1477224662940811272) (lf 2007251) (lf 16644751446)) (node (lf 122608365592731) (lf 14295916691) (lf 17248952545) (lf 122608365592731)) (node (lf 4228259887) (lf 6376087639) (lf 3342663) (lf 4228259887))) (node (node (lf 4630683653) (lf 1564735) (lf 110016824868412175078228012) (lf 3473791)) (node (lf 46732801122323) (lf 14027432133) (lf 16980549813) (lf 46732801122323)) (node (lf 55528894308389) (lf 1098997070629994644) (lf 3383707) (lf 55528894308389)) (node (lf 26941189333009) (lf 123710025179345) (lf 3473749) (lf 26941189333009))) (node (node (lf 9597689991) (lf 811075) (lf 7584211023) (lf 15436284006)) (node (lf 1252047976952643590) (lf 14027448463) (lf 1007675) (lf 1252047976952643590)) (node (lf 783718705347707014) (lf 9076798001593970114710) (lf 3375401) (lf 783718705347707014)) (node (lf 3959857203) (lf 130307766132933) (lf 3473761) (lf 3959857203))) (node (node (lf 1155085) (lf 954875284410613892) (lf 132507192107185) (lf 1925283)) (node (lf 1269787) (lf 123709085573265) (lf 8255299647) (lf 1269787)) (node (lf 3288703013) (lf 16846119067) (lf 3473717) (lf 3288703013)) (node (lf 4228177943) (lf 9076870068535266394310) (lf 3539303) (lf 4228177943)))) (node (node (node (lf 1204357) (lf 1548349) (lf 2056427) (lf 3219847)) (node (lf 936845489248256140) (lf 12175328519692063703106) (lf 2023635) (lf 131956428636256)) (node (lf 999903581552459918) (lf 1744981) (lf 3195139) (lf 999903581552459918)) (node (lf 4228243471) (lf 123710025162959) (lf 3457353) (lf 4228243471))) (node (node (lf 13221601413) (lf 12819226783) (lf 139104396091597) (lf 16644177936)) (node (lf 10268876947) (lf 15906480269) (lf 16712130775) (lf 10268876947)) (node (lf 125906229436549) (lf 1540282755446358086) (lf 3227925) (lf 125906229436549)) (node (lf 62125695639569) (lf 1153045214564909264) (lf 3408215) (lf 62125695639569))) (node (node (lf 13355835527) (lf 1613893) (lf 110620845065368920025317422) (lf 2031768)) (node (lf 118208171548823) (lf 16040845519) (lf 2072701) (lf 118208171548823)) (node (lf 10920688686960707141640) (lf 136904298930391) (lf 3506473) (lf 10920688686960707141640)) (node (lf 837768498751226002) (lf 8707908163813707907236) (lf 3228003) (lf 837768498751226002))) (node (node (lf 11610988677) (lf 6912925767) (lf 9445818464106941382832) (lf 16644472884)) (node (lf 12550660251) (lf 132505178579089) (lf 210014908956734) (lf 12550660251)) (node (lf 7315234853) (lf 68725718605909) (lf 3408183) (lf 7315234853)) (node (lf 170428463366166) (lf 9076870068535266164902) (lf 3211631) (lf 170428463366166)))) (node (node (node (lf 1335431) (lf 1548475) (lf 62129722662957) (lf 3441021)) (node (lf 1812111379) (lf 1794243) (lf 1859763) (lf 16644866148)) (node (lf 811043) (lf 1531270608053633044) (lf 3293443) (lf 811043)) (node (lf 11879702671) (lf 122609976598687) (lf 3195211) (lf 11879702671))) (node (node (lf 7231862348606289805445) (lf 2105535) (lf 139104127393965) (lf 11275534376)) (node (lf 14295441557) (lf 7449731143) (lf 17249018073) (lf 14295441557)) (node (lf 3154452519) (lf 122610110881991) (lf 3293467) (lf 3154452519)) (node (lf 16174686383) (lf 106993846205060452603936802) (lf 3539287) (lf 16174686383))) (node (node (lf 7305658333200028598407) (lf 6778691653) (lf 1080995317913600174) (lf 15302115428)) (node (lf 963853893275631750) (lf 6510223439) (lf 1711436586065559612) (lf 963853893275631750)) (node (lf 1333091880732491784) (lf 123709622493337) (lf 3244331) (lf 1333091880732491784)) (node (lf 33538661720085) (lf 1892455) (lf 3391845) (lf 33538661720085))) (node (node (lf 1216014783430647814) (lf 98531217821735768159698950) (lf 1007667) (lf 2031683)) (node (lf 12684845197) (lf 1728595) (lf 141304224751841) (lf 12684845197)) (node (lf 12684992677) (lf 68725718556749) (lf 3522871) (lf 12684992677)) (node (lf 2039977) (lf 136905372803303) (lf 3375473) (lf 2039977)))) (node (node (node (lf 873787397950718084) (lf 16980091053) (lf 68726792429645) (lf 3359103)) (node (lf 12013756563) (lf 7315529805) (lf 16712114389) (lf 16644964464)) (node (lf 1859747) (lf 1098997070630109380) (lf 3449251) (lf 1859747)) (node (lf 16040452263) (lf 1585320401457348640) (lf 3359055) (lf 16040452263))) (node (node (lf 4764803079) (lf 140750240579760) (lf 1957999) (lf 14228324436)) (node (lf 7822230218758660702340) (lf 100949364644900102929432590) (lf 1024123) (lf 7822230218758660702340)) (node (lf 56627600613383) (lf 8191327264458147414166) (lf 3293473) (lf 56627600613383)) (node (lf 16174686381) (lf 1603340847750594628) (lf 3318163) (lf 16174686381))) (node (node (lf 2751537157) (lf 125908377247941) (lf 1657386792662171696) (lf 1597603)) (node (lf 10268876937) (lf 7584096337) (lf 1153060609606975676) (lf 10268876937)) (node (lf 1532077) (lf 1008925627905638552) (lf 3178801) (lf 1532077)) (node (lf 1387141674136010772) (lf 1612349146650951718) (lf 3359079) (lf 1387141674136010772))) (node (node (lf 113810124972175) (lf 963883583311200390) (lf 1666398938913718322) (lf 126458065109076)) (node (lf 12617728140) (lf 6107619411) (lf 17249050849) (lf 12617728140)) (node (lf 15906349229) (lf 6510338139) (lf 3350935) (lf 15906349229)) (node (lf 4094124083) (lf 1117024664621465768) (lf 3482023) (lf 4094124083))))) (node (node (node (node (lf 548869) (lf 12550824091) (lf 1007723) (lf 3252619)) (node (lf 97316511015053) (lf 180324605132808) (lf 2007219) (lf 125359358771296)) (node (lf 855771350710796430) (lf 14698602707) (lf 1157563659344281824) (lf 855771350710796430)) (node (lf 7449485359) (lf 6376054863) (lf 3375433) (lf 7449485359))) (node (node (lf 9463472261) (lf 516155) (lf 139104396091621) (lf 3506559)) (node (lf 46732801122309) (lf 15906513101) (lf 16443547861) (lf 46732801122309)) (node (lf 55528088969221) (lf 1761367) (lf 3211535) (lf 55528088969221)) (node (lf 62125695688745) (lf 123709958062288) (lf 3490133) (lf 62125695688745))) (node (node (lf 10134560903) (lf 1614019) (lf 7584210991) (lf 1245291)) (node (lf 87421443301523) (lf 14966972615) (lf 16980599003) (lf 87421443301523)) (node (lf 1384489) (lf 123709622509781) (lf 3408169) (lf 1384489)) (node (lf 3557187603) (lf 130307497435301) (lf 3490145) (lf 3557187603))) (node (node (lf 9731940485) (lf 1026932878448541828) (lf 132507057856689) (lf 2031651)) (node (lf 155035032051730) (lf 132505178595473) (lf 7449862207) (lf 155035032051730)) (node (lf 4094042157) (lf 1126021967331868826) (lf 3506485) (lf 4094042157)) (node (lf 170428463464486) (lf 9076870068535266394278) (lf 3178861) (lf 170428463464486)))) (node (node (node (lf 1335429) (lf 68723570860085) (lf 1941613) (lf 3375485)) (node (lf 936845489248256136) (lf 1695949) (lf 2056419) (lf 16644833376)) (node (lf 999903581552427150) (lf 51132995510293) (lf 3227907) (lf 999903581552427150)) (node (lf 7449600047) (lf 123710025162911) (lf 3490121) (lf 7449600047))) (node (node (lf 11074183301) (lf 105015844126878) (lf 139104396091565) (lf 1294488)) (node (lf 117108257235091) (lf 1695823) (lf 16577781975) (lf 117108257235091)) (node (lf 6641602578041397330052) (lf 1540282755446358038) (lf 3211543) (lf 6641602578041397330052)) (node (lf 11216124826914795126800) (lf 140752589619408) (lf 3424599) (lf 11216124826914795126800))) (node (node (lf 11208417415) (lf 5704884293) (lf 132507192058063) (lf 16912679036)) (node (lf 118207768879239) (lf 16040714383) (lf 68726792364093) (lf 118207768879239)) (node (lf 1333091880732508196) (lf 123709622509721) (lf 3522857) (lf 1333091880732508196)) (node (lf 1482805) (lf 9003056068993060733092) (lf 3309923) (lf 1482805))) (node (node (lf 13758472325) (lf 5839052807) (lf 9445818463007429755056) (lf 15033983072)) (node (lf 14698143899) (lf 1080987069898670284) (lf 210014103650366) (lf 14698143899)) (node (lf 7315365933) (lf 53332555767885) (lf 3424567) (lf 7315365933)) (node (lf 1482905) (lf 132506789404901) (lf 3285391) (lf 1482905)))) (node (node (node (lf 1597575) (lf 16980091067) (lf 68727060930637) (lf 3473789)) (node (lf 1812127763) (lf 1053962173398220994) (lf 9224480056518695862450) (lf 16644882534)) (node (lf 1351843) (lf 1531274456545656852) (lf 3326211) (lf 1351843)) (node (lf 16040468655) (lf 1008928926708973774) (lf 3244363) (lf 16040468655))) (node (node (lf 1105927) (lf 1548465) (lf 8855504637150434525356) (lf 12080840756)) (node (lf 117108257235077) (lf 5302181903) (lf 16712016089) (lf 117108257235077)) (node (lf 56628003282983) (lf 119311441649815) (lf 3326235) (lf 56628003282983)) (node (lf 132503030849681) (lf 15504023779) (lf 3391835) (lf 132503030849681))) (node (node (lf 1122313) (lf 5704818693) (lf 1076488969238724782) (lf 15436333158)) (node (lf 963857191810515078) (lf 7583965263) (lf 1711436585126035516) (lf 963857191810515078)) (node (lf 11879653543) (lf 136903762026649) (lf 3309867) (lf 11879653543)) (node (lf 1387141674136125476) (lf 1612349146651181126) (lf 3424613) (lf 1387141674136125476))) (node (node (lf 87420906365063) (lf 127008023109831) (lf 811091) (lf 2031811)) (node (lf 103364428988556) (lf 5839167571) (lf 17249050873) (lf 103364428988556)) (node (lf 11611185293) (lf 12839492372788973043788) (lf 3359035) (lf 11611185293)) (node (lf 2039961) (lf 136905372803301) (lf 3408241) (lf 2039961)))) (node (node (node (lf 1089541) (lf 2072765) (lf 68726792429613) (lf 3383707)) (node (lf 14161240211) (lf 6241755205) (lf 16712114357) (lf 16913465468)) (node (lf 1351717) (lf 972894631594852500) (lf 3482023) (lf 1351717)) (node (lf 12819226767) (lf 12986944728738600452128) (lf 3375445) (lf 12819226767))) (node (node (lf 2617434119) (lf 565315) (lf 7584211047) (lf 14362542166)) (node (lf 1237015) (lf 14027448519) (lf 8389615707) (lf 1237015)) (node (lf 6912598055) (lf 9076798002144061571222) (lf 3326241) (lf 6912598055)) (node (lf 16174686377) (lf 1603340847750594596) (lf 3375457) (lf 16174686377))) (node (node (lf 2751602697) (lf 117111747289221) (lf 1657386792661942320) (lf 15033720928)) (node (lf 14563877013) (lf 6510223377) (lf 1153060609606910140) (lf 14563877013)) (node (lf 1532079) (lf 104576584825608357357961242) (lf 3375413) (lf 1532079)) (node (lf 12685058213) (lf 128108608413863) (lf 3424615) (lf 12685058213))) (node (node (lf 96217938911367) (lf 1035941177349128326) (lf 2023669) (lf 131955623329876)) (node (lf 12617678988) (lf 5839151123) (lf 141303956250849) (lf 12617678988)) (node (lf 15906218125) (lf 53332690001999) (lf 3178821) (lf 15906218125)) (node (lf 8254890043) (lf 1117024664621449384) (lf 3539313) (lf 8254890043))))) (node (node (node (node (lf 9518817198302440767492) (lf 16845856923) (lf 1941739) (lf 3449251)) (node (lf 792713258540826760) (lf 180325276237832) (lf 2056439) (lf 126458870415456)) (node (lf 999886538786652302) (lf 14430134419) (lf 3162371) (lf 999886538786652302)) (node (lf 3154436111) (lf 123710025195735) (lf 3408201) (lf 3154436111))) (node (node (lf 13221568645) (lf 516143) (lf 132507057823949) (lf 3539327)) (node (lf 1243022085866012676) (lf 15906480325) (lf 16443547829) (lf 1243022085866012676)) (node (lf 88255274378863047984037892) (lf 47834326425623) (lf 3490065) (lf 88255274378863047984037892)) (node (lf 26941055115281) (lf 140752589668568) (lf 3539285) (lf 26941055115281))) (node (node (lf 11208302727) (lf 1630403) (lf 7449927759) (lf 1925272)) (node (lf 118207768879251) (lf 16040714439) (lf 16980598971) (lf 118207768879251)) (node (lf 26940786663461) (lf 136903762043093) (lf 3424553) (lf 26940786663461)) (node (lf 483379) (lf 9003074085041039229124) (lf 3514795) (lf 483379))) (node (node (lf 11611021453) (lf 1630279) (lf 9445818464107210014896) (lf 2031779)) (node (lf 155037179535378) (lf 132506252353741) (lf 210014909087838) (lf 155037179535378)) (node (lf 7315267629) (lf 53332555817045) (lf 3522869) (lf 7315267629)) (node (lf 170428463464470) (lf 8781695141208057757862) (lf 3309933) (lf 170428463464470)))) (node (node (node (lf 1597573) (lf 68723570810925) (lf 68727060930661) (lf 3391869)) (node (lf 936845489248239752) (lf 1794253) (lf 2056403) (lf 138553498501216)) (node (lf 19327623184) (lf 1531274456545771588) (lf 3252619) (lf 19327623184)) (node (lf 91277957943850287122137102) (lf 123710025097375) (lf 3539273) (lf 91277957943850287122137102))) (node (node (lf 13221666949) (lf 1564861) (lf 139104127590605) (lf 1245219)) (node (lf 14295408787) (lf 6376005711) (lf 16712130777) (lf 14295408787)) (node (lf 8412490009117514285188) (lf 1540278906820018198) (lf 3277079) (lf 8412490009117514285188)) (node (lf 11879702697) (lf 1859683) (lf 3473751) (lf 11879702697))) (node (node (lf 13355901063) (lf 6778626117) (lf 132507192058031) (lf 11275583528)) (node (lf 118208171532435) (lf 8781650092566125265038) (lf 1711436586065690716) (lf 118208171532435)) (node (lf 1333088032240467976) (lf 136903762043033) (lf 3162411) (lf 1333088032240467976)) (node (lf 33538661834773) (lf 9003074083391570215076) (lf 3342691) (lf 33538661834773))) (node (node (lf 13758734477) (lf 6912794631) (lf 1007715) (lf 15302418532)) (node (lf 981886983952621714) (lf 1080987069898670224) (lf 1720442135247568958) (lf 981886983952621714)) (node (lf 11879686309) (lf 68725987057749) (lf 3473719) (lf 11879686309)) (node (lf 2039989) (lf 136904835916005) (lf 3309935) (lf 2039989)))) (node (node (node (lf 1335443) (lf 16980091061) (lf 68727060930605) (lf 3506557)) (node (lf 10134659219) (lf 1679437) (lf 16980582645) (lf 2031723)) (node (lf 1368227) (lf 119311307530437) (lf 3350935) (lf 1368227)) (node (lf 12819226791) (lf 1843297) (lf 3293515) (lf 12819226791))) (node (node (lf 1543577607) (lf 2105533) (lf 9298240007368015970476) (lf 1245251)) (node (lf 14295408773) (lf 7449862223) (lf 9445854497302812360920) (lf 14295408773)) (node (lf 2751782919) (lf 118211661586583) (lf 3178785) (lf 2751782919)) (node (lf 11879686313) (lf 1876069) (lf 3440987) (lf 11879686313))) (node (node (lf 2751537159) (lf 6778560517) (lf 1974385) (lf 2031774)) (node (lf 10268893333) (lf 6510223437) (lf 1153060609606975724) (lf 10268893333)) (node (lf 10994736881380318609442) (lf 136904298930329) (lf 3326251) (lf 10994736881380318609442)) (node (lf 1387141674136125460) (lf 1612349146651181094) (lf 3457381) (lf 1387141674136125460))) (node (node (lf 113809185431687) (lf 118211393151111) (lf 811059) (lf 117661971955796)) (node (lf 10335977612) (lf 6107603027) (lf 141304224686305) (lf 10335977612)) (node (lf 15906218149) (lf 1826911) (lf 3391803) (lf 15906218149)) (node (lf 136351522816152) (lf 136905372803241) (lf 3441009) (lf 136351522816152)))) (node (node (node (lf 1409359877) (lf 16980091061) (lf 110016382146554406048989228) (lf 3408255)) (node (lf 7748434236364146507923) (lf 7315497029) (lf 16980549861) (lf 7748434236364146507923)) (node (lf 29140078370853) (lf 1098997070630109332) (lf 3514795) (lf 29140078370853)) (node (lf 8781505959783715618958) (lf 1585320401457250336) (lf 3391829) (lf 8781505959783715618958))) (node (node (lf 4764917767) (lf 581699) (lf 62129856897103) (lf 15033630816)) (node (lf 5838659603) (lf 14966989007) (lf 8389615675) (lf 5838659603)) (node (lf 6912532487) (lf 9076770979996205891734) (lf 3178789) (lf 6912532487)) (node (lf 16174686353) (lf 1603336999258325028) (lf 3408225) (lf 16174686353))) (node (node (lf 84122371432583) (lf 125907840311429) (lf 1657386792527724592) (lf 15302156388)) (node (lf 14563877001) (lf 7583965201) (lf 1139548161054703804) (lf 14563877001)) (node (lf 1053944579064430754) (lf 14967070875) (lf 3391797) (lf 1053944579064430754)) (node (lf 9002857884217955877012) (lf 127008828350631) (lf 3457383) (lf 9002857884217955877012))) (node (node (lf 113810124955783) (lf 4765294601) (lf 2056437) (lf 16644735060)) (node (lf 87421577519247) (lf 14430150867) (lf 17249018097) (lf 87421577519247)) (node (lf 8707709976289488437388) (lf 6510338135) (lf 3162439) (lf 8707709976289488437388)) (node (lf 94905178124558541550665754) (lf 893035) (lf 3359091) (lf 94905178124558541550665754))))) (node (node (node (node (lf 1106053) (lf 9224227824150620029082) (lf 1958123) (lf 3187075)) (node (lf 936828446616682632) (lf 180325276221448) (lf 2023651) (lf 15772418144)) (node (lf 999903581552459926) (lf 8043744303020015894674) (lf 3187075) (lf 999903581552459926)) (node (lf 7449468967) (lf 123710025195679) (lf 3424585) (lf 7449468967))) (node (node (lf 11074117765) (lf 12819325087) (lf 132507057823917) (lf 10201726992)) (node (lf 1243039678052057092) (lf 13758931085) (lf 16712130791) (lf 1243039678052057092)) (node (lf 125905424130181) (lf 52232641372183) (lf 3178773) (lf 125905424130181)) (node (lf 62125695672361) (lf 140752589668560) (lf 3359063) (lf 62125695672361))) (node (node (lf 13355786375) (lf 1728707) (lf 7449927727) (lf 16107372656)) (node (lf 87421443301511) (lf 13893165199) (lf 1135045110511911098) (lf 87421443301511)) (node (lf 26940786647049) (lf 119311441764505) (lf 3457321) (lf 26940786647049)) (node (lf 417811) (lf 9003074085041039229092) (lf 3539297) (lf 417811))) (node (node (lf 13758505101) (lf 5839118407) (lf 9445818464107209818288) (lf 16644374568)) (node (lf 10671579283) (lf 123709085556881) (lf 210014909087806) (lf 10671579283)) (node (lf 4094009381) (lf 68725987057755) (lf 3359031) (lf 4094009381)) (node (lf 170427658059798) (lf 9076843046387410583718) (lf 3342701) (lf 170427658059798)))) (node (node (node (lf 1204359) (lf 1423205656064114732) (lf 62129722662989) (lf 3416479)) (node (lf 1543675923) (lf 1794255) (lf 2056371) (lf 15772450916)) (node (lf 303139) (lf 1531274456545771540) (lf 3260675) (lf 303139)) (node (lf 11879702695) (lf 122610245099679) (lf 3162443) (lf 11879702695))) (node (node (lf 13221798021) (lf 1564849) (lf 139104127590573) (lf 1335448)) (node (lf 10268876933) (lf 7449747535) (lf 16712114393) (lf 10268876933)) (node (lf 1368103) (lf 1540282755446259734) (lf 3244315) (lf 1368103)) (node (lf 11879702673) (lf 6913040483) (lf 3490135) (lf 11879702673))) (node (node (lf 13356032135) (lf 5167947781) (lf 131407143362735) (lf 15033679968)) (node (lf 118208171532423) (lf 1712209) (lf 1711436586065690684) (lf 118208171532423)) (node (lf 1333091880732508168) (lf 136904298930389) (lf 3195179) (lf 1333091880732508168)) (node (lf 29140480991253) (lf 9003074085041038983332) (lf 3375461) (lf 29140480991253))) (node (node (lf 918828891648401540) (lf 56630687883271) (lf 1007699) (lf 15435874371)) (node (lf 10403094669) (lf 1080987069898653840) (lf 141304224751857) (lf 10403094669)) (node (lf 15906250925) (lf 68725987057741) (lf 3506487) (lf 15906250925)) (node (lf 1384601) (lf 128108608659625) (lf 3342703) (lf 1384601)))) (node (node (node (lf 1597587) (lf 1548461) (lf 62129722466349) (lf 3539325)) (node (lf 10403111059) (lf 5436448837) (lf 16712114405) (lf 2031851)) (node (lf 1466531) (lf 119311307415701) (lf 3416479) (lf 1466531)) (node (lf 11745419407) (lf 1585320401457348688) (lf 3342667) (lf 11745419407))) (node (node (lf 2617319431) (lf 2105521) (lf 9298226494919463764140) (lf 1597592)) (node (lf 14295670933) (lf 7449731087) (lf 2056315) (lf 14295670933)) (node (lf 6912548903) (lf 9076798002144061571270) (lf 3211553) (lf 6912548903)) (node (lf 11879686289) (lf 59930162520133) (lf 3178845) (lf 11879686289))) (node (node (lf 1140924421) (lf 97926681115943859833552900) (lf 1657386792662171728) (lf 11275624488)) (node (lf 14563877015) (lf 7583965261) (lf 9445872513900345131196) (lf 14563877015)) (node (lf 1433773) (lf 1117015867454570708) (lf 3457327) (lf 1433773)) (node (lf 1387137825643986964) (lf 1612345298024710182) (lf 3539301) (lf 1387137825643986964))) (node (node (lf 96217938927759) (lf 127008023044231) (lf 679987) (lf 125358553464916)) (node (lf 12617728148) (lf 5704933395) (lf 17249050865) (lf 12617728148)) (node (lf 12684992653) (lf 53332690034775) (lf 3178813) (lf 12684992653)) (node (lf 4228358203) (lf 1080992019110461608) (lf 3457393) (lf 4228358203)))) (node (node (node (lf 2483200005) (lf 16980091053) (lf 110016824881924623630434348) (lf 3441023)) (node (lf 1220629) (lf 7315628109) (lf 16980549845) (lf 1220629)) (node (lf 29139809902597) (lf 1098995421161226388) (lf 3547567) (lf 29139809902597)) (node (lf 1450033) (lf 1585320401323032608) (lf 3424597) (lf 1450033))) (node (node (lf 4765048839) (lf 680003) (lf 62129856897071) (lf 15302066276)) (node (lf 5838659591) (lf 16040730831) (lf 1007707) (lf 5838659591)) (node (lf 127005338427527) (lf 9076798002144061472918) (lf 3227941) (lf 127005338427527)) (node (lf 434227) (lf 1603340847750348836) (lf 3440993) (lf 434227))) (node (node (lf 84122371432581) (lf 125908377182341) (lf 132507192107241) (lf 15436374118)) (node (lf 972861642219094152) (lf 132506252353743) (lf 1153060609204256956) (lf 972861642219094152)) (node (lf 1417261) (lf 14698569883) (lf 3424565) (lf 1417261)) (node (lf 4228276247) (lf 131407143297191) (lf 3506535) (lf 4228276247))) (node (node (lf 113811198828687) (lf 180325276237892) (lf 2007267) (lf 138552693194836)) (node (lf 122606218076303) (lf 14698586323) (lf 17249018081) (lf 122606218076303)) (node (lf 3288719399) (lf 6510338127) (lf 3211591) (lf 3288719399)) (node (lf 12819341499) (lf 909419) (lf 3391859) (lf 12819341499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13a234ec2690651 0xbcc195469f8972 0x1334237830c8d43 0x146c30885a10d47) (w 0xefc2e985d50a32 0x13a2352c40d04a2 0x183c2e846a788de 0x1aae153806e8d53)) (q (w 0x136e26f847d09b5 0x160c26fc61b0b4d 0xf5c23a81e68d5b 0x146c28e85dd0ade) (w 0x4dc19785ad0b5e 0x186c2b3451b84d2 0x1ac6307860c8d5f 0x1ad626686b38b7a))) (q (q (w 0x11fc1e746b78732 0x4c40f143c98792 0x15440928155044a 0x142c283850d0a7a) (w 0x139a1e7c0050a0a 0xb4131453d8876 0x135418c831d0846 0x1ae617f849f0986)) (q (w 0x3d407d820101d9 0x13a423881e48403 0x147430f856f0d77 0x1af62d585af0a32) (w 0x6235fc4770655 0xc6418e802d015a 0xc84240831a8d83 0xc86246831c8637)))) (q (q (q (w 0x1862361c49f09aa 0x122419f46c58c36 0x1ac42f943398672 0x1b1e22b84cd067f) (w 0x19ec33f84230ced 0x13cc27f868c8cef 0x89c114815c8cf7 0x1a3630485908cff)) (q (w 0x403882890a46 0x7bc33340018006 0x186c2dd400383e6 0xe740f7c61900e3) (w 0x14842fe84788a47 0x1b2624a84b48bfb 0x157a365c4990969 0x17e42d646cd8c0a))) (q (q (w 0x11cc1de46cf8bba 0x1b4e307859c8da3 0x1c42d346d58b7a 0x170e2e285c280e3) (w 0x1b5e31881f10c91 0x12e427246d98006 0x1b7600e81d68db7 0x168c28e856303ad)) (q (w 0x1b8623784e48dbf 0x12e427346e38652 0x14ae29580c08dcb 0x78a0dac1b502b9) (w 0x78a0c2c189030a 0x186c2f841898ace 0x1ba621184da8dcf 0x1bae24a849f0cf9))))) (q (q (q (q (w 0xa242a985b90b29 0xadc37146ed82aa 0x85426c42b38566 0x82426c42158942) (w 0x55428a8554856f 0x1b8e05880de8aab 0x572377c4750779 0x127c18e46f1898a)) (q (w 0x1bd6307855c8de7 0x19ce33286730031 0x158a37bc42909b5 0xc4237cc5a30b8a) (w 0x17e42d046df8dbe 0xef418886fb8baa 0x1bfe206863e8dfb 0x192a380c5c50b45))) (q (q (w 0x102c26d470386da 0x1c1e1c583388e0b 0x13a2384c61b0bb1 0x4bc028470b897e) (w 0x154e2a981548e1b 0x116c30cc6e70c31 0x5040ad81c88dcf 0x1c3e08a81f103da)) (q (w 0x1842366c6cd0c21 0xbf436047118c0a 0x157430785428e27 0xd761ae83928abb) (w 0x1c5608581030586 0x169c38bc37d0651 0x11dc0ea47198a42 0x1c76085862a8e37)))) (q (q (q (w 0x1124144868d0bd1 0x42c07680f68bd3 0xc0400c80d1016a 0xa3c13982c30d82) (w 0x1c4c13c40d1848a 0x3b60278115048a 0x8d4118815b01a1 0x12d402781150282)) (q (w 0x3b416383db094e 0x189a068c1430932 0x34436c40ed8116 0x16ae30285aa81a3) (w 0x161a346c3290c3e 0x1c4e2df86c18c0a 0x15ae30f86050ad5 0x3b238fc4e903c6))) (q (q (w 0x160c142805300b6 0x79c05d871c81db 0xb6407685210ace 0x63c0df84690c8e) (w 0x7b40a08633032a 0x45425886d90286 0x16c31340ed825e 0x159e301850a8963)) (q (w 0x1bfa390c0050aa2 0xf1431f46ff878a 0xf2c0ba84348e47 0x18142a24725878a) (w 0x1c9e0a585458bea 0xa2400285670b25 0x1ca627e86468acf 0xb1c15d82c301d9)))))) (q (q (q (q (q (w 0x3441a2824504f2 0xf6c132804f07be 0x3b635a839681a3 0x74a359c6b309a1) (w 0x1c642cd46b5837e 0x18fc1b68251061a 0xbcc24a84970c96 0x94420587228e57)) (q (w 0x182c18684cd0492 0xca42d385210b36 0xdb4179837d0972 0x167430785848e47) (w 0x1cac391864a8e5b 0xf6c27982650c72 0x622391c0d107ba 0x3ac1b141898a42))) (q (q (w 0x1cae23a81e286c7 0x572397c1bf03c5 0xef2109c213043e 0x1454289421f8242) (w 0xc3423983b88a27 0x145628b859d0ba2 0x1c3c2498361098d 0x4240858097066a)) (q (w 0x170c1cb4097809e 0x25c31543358c46 0x129c0ad8197032a 0x13cc31d864507ba) (w 0x13c08a81410e46 0x1a94394409783e2 0x125c319863f0242 0x7c431880970936)))) (q (q (q (w 0x18e4279864b06da 0x102c37f409781a2 0xd862e285ae82b7 0x4840a545af8ade) (w 0x18c409086a48ba3 0x192c0f886330c7e 0x18e424a849b092e 0x1a9627e864701a2)) (q (w 0x9240ad84b90999 0xf6c132864b04fe 0x16f428b860d07ba 0xe5c2df85190b0e) (w 0xdd427e864705b2 0x25e27986a5012e 0x25c1b684f30c95 0x12d204bc0d10c72))) (q (q (w 0xf6c1ca84a706b2 0x56e0688323012e 0xc340e683b708f1 0x12e426884cd061e) (w 0x125c325863f06da 0x182c2cd815b092a 0x145c2ff85a70a42 0x9941be83290b52)) (q (w 0x56e068863905e6 0x56c1dbc1ed0c65 0xf7609083be82b7 0x5040cb81950e39) (w 0xccc027811503e2 0x56c31d84b50662 0x56e04b83db094e 0xc34239821f0db1))))) (q (q (q (q (w 0x184428c859f0ba6 0x125c31f836d04a2 0x1254325849b0c66 0x65e068863902b6) (w 0x11940c781bb0281 0x1334205840d0c8e 0xf6c0278197022a 0xdb425c809707be)) (q (w 0x125432584970c7e 0x25e068863902b6 0x12d2068c2f30651 0x5020adc499068a) (w 0x79a0a9c18f02a6 0x17142c541978b5e 0xc321edc5490663 0x11bc18743df84a2))) (q (q (w 0x147430885a309a2 0x126e2af85630a32 0x142e286850b0009 0x11dc28c859f061d) (w 0x126c26881d50c22 0x146624b83c48a1b 0x6560ca818f0471 0x119423482a3086d)) (q (w 0x147628f854a886f 0xa12290c51f0ae1 0x3a407c454b85b2 0x147e28f85648abf) (w 0x7522b2c72102a9 0x9fa24dc4710936 0x15440aa457185b2 0x164e2c982888aa3)))) (q (q (q (w 0x1834186846f09a1 0x17da28bc5170b3a 0x167e2e0859d8bf2 0x7722d1c25104fd) (w 0x123e10a81dd891e 0x16222d3c6a90a85 0x2640e445898bf2 0x72603180fa8133)) (q (w 0xf1a2d7c21b0329 0x13cc25a45f7885e 0x1a961b5830c8c1b 0x141628385050009) (w 0x16ea283c5f90a8d 0x65c19645478e32 0x54e08a81528dff 0x79a13cc24504f1))) (q (q (w 0x97c1e5470f837e 0x1c86090814c8e33 0x3da391c3750675 0x1a407d472981ce) (w 0xcbc038839c80d3 0x1cc612f831a80e3 0x11a204bc1f3012d 0x3ac07b446989de)) (q (w 0x1cd620684cc8e67 0x81610282030925 0x1cde20a820d099d 0x57239ac6150e69) (w 0x1162108c211042e 0x68c39cc4e50c32 0x15140a7473b8886 0x1cf623a83ba8a8b))))))) (q (q (q (q (q (q (w 0x11cc1e9473f83ae 0x10ec2724741865a 0x1b9e37384e48e87 0xf9a3a2c6050c3d) (w 0x1d1e25383ed0766 0xa1a3a4c06501f5 0x1c442e9474b8e5a 0xc0c1c283368e23)) (q (w 0x1d3e23684cc8e9b 0xf623a8c5c50bbd 0x1d442c547538876 0x1d4616284508b17) (w 0x1bb23aac17301f5 0xf5a3abc445088e 0x18142fa475988e6 0x8941c086ec8eb7))) (q (q (w 0xab414c84150446 0x116c22c84e709ca 0x186c30285f10c3e 0x4dc1ec85d90bb6) (w 0x116a156c43b0972 0x10ec22c45d98be2 0x174e30285d288b3 0x176a37dc6fb0771)) (q (w 0x12e437347458e8a 0x17762fc85dc8dcf 0xea23aec38b0751 0xe923afc2df0712) (w 0x17e42ea4761870a 0x161e3ad85868bab 0x16c16e828708ba 0x81e07482068eb7)))) (q (q (q (w 0x135a3b1c0e901ed 0x11c1f347658846 0x1da621d86e68ecf 0x1dae266833f08b9) (w 0x123b6c2a30755 0x12e43b545138a26 0x1dbe02d82868ed7 0xa123b8c0730115)) (q (w 0xb7421d845b0b0e 0x1dce1d783d48b0f 0x26004800701a5 0x34e13483af07ad) (w 0x1dd631381a90c8d 0xf822edc6050bb5 0xf0426a46058766 0x1de624583cc8eef))) (q (q (w 0x5cc096477b89aa 0xa4355412d804e 0x4b6089812c8d57 0x114a204c409098d) (w 0x91413d4453880e 0xc1e123830684f7 0x98a130c24304c1 0x4540a042638486)) (q (w 0x114620384508283 0x10d2219c4050865 0x44c0954405880a 0x4ae254815a8227) (w 0x1d4204cc2030131 0xff4210415b880e 0x101e1fe841e8407 0x95a20ec3fd0839))))) (q (q (q (q (w 0x8f413842578476 0x107e1ff844884e3 0x4921d8c4010761 0x12742fb4125821e) (w 0x10d625187188843 0x1ae2224c49d0ef5 0xe0c15942918522 0x131e0d4875a8567)) (q (w 0xf3a2fbc3ff0ead 0x1444002410f821e 0x14262848004879f 0x552002c50f0009) (w 0x153c0aa450f8a9a 0x6362ab818c82ab 0x7f2288c57303f9 0x163c14441fd8aea))) (q (q (w 0x153e2c882888a9b 0xa222abc5950511 0x166415c42898b2e 0x15ce2d9835a8573) (w 0xec21adc5b506b5 0x17341d845758b92 0xec62e583b08b1f 0x11e22c8c5ff08f1)) (q (w 0x186c28844798c02 0xae630d82b88a23 0x15ca0fec60f03f9 0x183c2c845738c1e) (w 0x6362fc818c8b23 0x15f2292c5c50a49 0x181c287457d8c0e 0x1536303854c8a1f)))) (q (q (q (w 0x552284c6090a11 0x18242a741558c12 0x14a630185288a9f 0x15d229fc6030a7d) (w 0x17ac00245758c06 0x14c62dc8530800b 0xf3a29cc5b90a71 0x16e42ab43cf8b72)) (q (w 0x14ce2bc85328aaf 0x6229dc5790a75 0x90c00c4247848e 0x91612280188487) (w 0x622bcc66d0031 0x19ac00c45958c6e 0x5e00b82928033 0xa4a2cbc6590525))) (q (q (w 0x4c149400d801a 0xa4e33085968027 0x163a04cc1170131 0x4441d841178222) (w 0x44608885748763 0x16522bac65d0af1 0x196c00c45798c5e 0xa4614682908033)) (q (w 0x74a2c7c1210e7d 0x15922cac1210dde 0x16522cbc1c30382 0x19ca2cac6f50d52) (w 0x1a5c0068013002e 0x174c39e81d28b33 0x133c30b86110a3e 0x7922d9c121081a)))))) (q (q (q (q (q (w 0x16e631285b58a42 0x1716219817909b1 0xc7418d82a5091a 0x142a2e4c6c3093e) (w 0xcac19782fb04d6 0x17162e284d48b97 0xeea2e6c6bd0d41 0x74c23685610baa)) (q (w 0x11c420681210b66 0x1d3c1dd44718b66 0x159a2d9c6a90d62 0xa1a2b3c2f705ea) (w 0x5bc37845eb85b2 0x14320b7c4db09b2 0x4e42b2449b8936 0x6bc0ae450d8266))) (q (q (w 0xde438541b7836e 0x24e04980e48bf3 0xd8a072c1370ee5 0x17fe261838f0606) (w 0x27618280cd0139 0x199434b81b70c51 0x155c2f282028c03 0x181e14e83128c07)) (q (w 0xdca304c1c703c9 0xf5a1b9c54d0b6e 0xe3c2cc45b7826e 0x4d40f3460f8722) (w 0x21603280848c37 0x16ec29086c50d75 0x88411c46378b8e 0xa9c01482628cb3)))) (q (q (q (w 0x1332330c31f0cb7 0x12f4268466b8806 0x33406786728cdb 0x6ac28785588d73) (w 0x156601083be8357 0xf5a203c165080d 0x6040f146bb88ea 0x19ae1fe866a8d87)) (q (w 0x1dca01ec03d07ad 0xf20bfc18302fe 0x48c2ac403d8076 0x100c1ff84e48ab3) (w 0x1bc626084e88ddf 0xa12247c4a1091d 0x4c2ba44a185a2 0x139a2bac00d002e))) (q (q (w 0x9cc166470b8982 0xe4403c82e30896 0x155c2f2841c85c7 0x1c662f7841e8bcb) (w 0xc32389c713050d 0x183c19c473d85ea 0x169c0a646b98d72 0x169e1d78137077a)) (q (w 0xee239fc1b10471 0x6f411c47118e22 0x1d4611285528e9f 0xce23abc43909c9) (w 0x5723adc0bb04ca 0x13141f383e10332 0x136c26c842b0916 0x1df626284d68ef7))))) (q (q (q (q (w 0x17823bfc6d10619 0xde42ab47818a42 0xde42c9478386fe 0x6242a0478586fe) (w 0xbf41a2831c8313 0x1e26206845c8f0f 0x6e60dc81b102b9 0x1452389c713072d)) (q (w 0xee228ac36d081a 0x3ac079478b8d52 0xf840cc81408f1b 0xc14123478f87ce) (w 0xe640f784e4860b 0x1e4603380fa8733 0x6ce0d980770111 0xee23c9c1ef0d3d))) (q (q (w 0x98a20cc24d0832 0x8ec13f4795854a 0xa842cc4797847a 0x10ec25c86c68f33) (w 0x10ec25c87388f37 0x1e7621184d48e73 0x161a3cfc59d08b5 0x11c13d458784d2)) (q (w 0x11602287668f43 0x40a3b3c46f0655 0xb0c13d47a380ee 0x167c1cf47a58676) (w 0x1d6434e459f88b6 0xf8404b83e28eb3 0xfb41d985188f4f 0x1eae17e833c8f53)))) (q (q (q (w 0x129c1f683b30f4d 0x1ebe22084e48f5b 0x110413382b30571 0xf4a159c6c509be) (w 0x186422b42b98d9e 0x137c38487408c33 0x1ec62c182848e83 0xeea3d9c74509cd)) (q (w 0x6fc0ea47b5875e 0x1ee627f83a48f6f 0x1eee18c802d0639 0x17741eb47bd8932) (w 0x1be40ea47bf8ada 0x1f0603f810a8df3 0xcf2160c2c10215 0x5d408947c38956))) (q (q (w 0x1f1e10d84da8f8b 0x1f021e1c3c3063d 0x127c26e47c9871a 0x16d62da85b08f97) (w 0x2bc07d802301bd 0x1f3617083a88047 0xcf23e7c51f0bad 0xcea3e8c33b0586)) (q (w 0x7523e9c4a9068a 0x1f5e2fe87d58ab6 0x5423ecc4a70969 0xcc43cb47db8a86) (w 0x1642198c3d30bbe 0xfc425a45df837e 0x13ec1d44797894e 0x1f661f687d88753)))))))) (q (q (q (q (q (q (q (w 0x1f7619b804d0675 0xce23efc0b10639 0x1f86067827584ea 0x12a417e83450fb9) (w 0x1f9606783408fc7 0x12a41a484fb0969 0x1fa621183c68fcf 0x1f7a0edc1db078d)) (q (w 0x1f7e17e8347093e 0x1e723f5c4610471 0x1db426d479d893a 0x1fbe27c83a48fdb) (w 0x1df23f8c3010639 0x32c13a477d8846 0x1d9624e876484eb 0x135237cc6f90621))) (q (q (w 0xa841518319091a 0x8f419847f3893e 0xcc6337843b0482 0x232291c52309d5) (w 0x1fd6174866f80ce 0x18d633881f30c69 0x1ba23fbc3030675 0x127c18c47f989ea)) (q (w 0x5ce0b981128ff7 0xc123fec6bf03cd 0x12ac19c833b04ee 0xcee03380f4860b) (w 0x1bb20d6c1ad0369 0x1b2a0dac223044a 0x12e435b46cb869e 0xbc08946b786da)))) (q (q (q (w 0xf1c28c81710fff 0x108c37484d50916 0x13dc26d480189de 0x28c28948038436) (w 0xdb428b48058142 0x4c00b85788a2f 0x572403c645001a 0x165c0ea41ff83fe)) (q (w 0x202610684d08b2f 0x14fc05f861b0249 0x4962a98551079e 0x8340e9816909a5) (w 0xef20b4c6b10dea 0x1b8419544d384a2 0x65e0cb832a8a7f 0x982370c56b09cd))) (q (q (w 0x1c241ea480b854a 0x12e41be84e4901b 0x20461628278901f 0x824382481387c6) (w 0xaa40bd84328e0b 0x20561be83968867 0xc7a316c1f30c59 0xaf41d54817891a)) (q (w 0x11ac15f84529033 0xbc130445388ca 0x1bde10d86f688cb 0x3ec18d84a30cb5) (w 0x1024249465b863a 0x266102809901d6 0xec2204c62d0cc5 0x90408843b18482))))) (q (q (q (q (w 0x45e12081168223 0x1f4a249c4990f0d 0x13dc37b462d85fa 0x1bde25387a68cc7) (w 0x180a3bec49d0ef9 0x125c400460387fa 0xace1c182b28f0f 0xbb6177828b05d9)) (q (w 0xbbe1f2848707d1 0xaca1f2c3f30f0d 0xdac14442b385a6 0xebc10f43e986ca) (w 0x123c24683c2843f 0x2dc10e84d909b6 0xc7c01787948787 0x85424784db091a))) (q (q (w 0x85624f80b7043a 0x136c10ec43301f5 0x23c01e85648867 0x75c0e9818103ee) (w 0x147c39781e70296 0x4dc0df85210a3a 0x58c0e944878812 0x147428f84870296)) (q (w 0x52a243c137037e 0x4dc0bf818b0312 0x23c1e7417f81ca 0xef40f38021007a) (w 0x1bd435486af03ae 0x18d40df85430a82 0x102409b8121075e 0x147c36e8486807b)))) (q (q (q (w 0xef20c4c635037e 0x6260c485d704fa 0xf5c2a9803d029a 0x6fc0bf83af026e) (w 0x102407283ff0242 0x3941ff8188807b 0xebc09b83d7029a 0x15442fb811081cb)) (q (w 0x13940b5818b03ee 0x188c33584cd0d3e 0xd8435885910ae6 0x2f404886a10b52) (w 0x10241798635038e 0x62c0fb85508123 0x133434f84e502d6 0xd8435886230cd6))) (q (q (w 0x9ac05f832d0b52 0x18d429385290a0a 0x7dc3a8417f8812 0x19ac266869f02d6) (w 0x16a41b086b10c46 0x5ac2a841898812 0x187430586ef099a 0x7dc11285910bfa)) (q (w 0x292243c40903be 0x13a430e8591039a 0xca41348117090e 0x142c1e785130312) (w 0x10240bf8635017e 0x155c071835a814b 0x143c2f1841d0882 0x13940b581f7044a)))))) (q (q (q (q (q (w 0x14c433584cd0d3e 0x16ac0c486b10c46 0x29435085a906c2 0x94417986350122) (w 0x246204824b04a6 0x77c28981170bf9 0x1a7c1358269017a 0x137c36283290656)) (q (w 0xc3a052c4090c6a 0x182c2cd84d10122 0xbcc1288253014a 0x45c206841e8123) (w 0x5ac23c85550bde 0x9a40ef81f7044a 0x1bbc26684d104ce 0xca4195869f09ca))) (q (q (w 0x1c0426f86c50c2a 0xbcc048830d0b36 0x1d2c18640918812 0x38e1798251014b) (w 0x136a0bfc4ef0dd1 0x137c3fe4189854a 0x20141f441cd8d5e 0x77e20483df0622)) (q (w 0xa960eb87cf0779 0xd6e0fb81f903c5 0x604243c72b07a9 0x9a41e941818306) (w 0x123e347857487a7 0xee2294c21b0865 0xee6239824d081e 0xe9a298c8190749)))) (q (q (q (w 0x11bc3d7456585ca 0x15d6354858e8ae7 0x115c22d81650c05 0x66c0bb81fe8bef) (w 0x41c08280f501ee 0x78c01d80c0820b 0x11c19c40c183ca 0xe0427240438086)) (q (w 0xe0c3764047897e 0x320bbc4090702 0x1b220cdc2e705c2 0xab20ffc4a909de) (w 0x102428642ad8812 0x141620485048a1b 0x1422002c4090009 0x10242b345098812))) (q (q (w 0x144e20485128acf 0xf3a285c4090a15 0x10242a943cf8812 0x155620485548aa7) (w 0x143a2a8c4090aa1 0x10240aa450f8812 0x172e20485ca82ab 0x6aa301c4090dd9)) (q (w 0x10240da41ab8812 0x165e2048596836b 0x49230ac4091009 0xb3c23541258812) (w 0x19241a386808813 0xd141a9863a8cd7 0xd3431c43538cd6 0x2bc339466b8cea))))) (q (q (q (q (w 0x9b41eb46758152 0x19ae1a9866a87af 0x62347c2d908b5 0x1a1c00b800d0026) (w 0x1a1e28982888033 0x1b26168826704fd 0x111c11286e10e5d 0x4840eb46dd8276)) (q (w 0x1bb636c81bf0dc3 0x3ea395c34b0755 0x37a0bcc17b02f2 0x45a021c0cb0086) (w 0x5ee134826b0c2a 0x1a1a3a5c2a30745 0x11941e347518496 0x4840a84465878a))) (q (q (w 0x1e9e13b87e48f0f 0x1ebe25c837d0121 0x14f23e9c1370e5d 0x1054301453d8972) (w 0x88c0b5803c8fcb 0x1bd40df87d303a6 0xeec2a087090d5e 0xebc09085430d52)) (q (w 0x74a3fec14b007b 0x4840df81510aba 0xf1c3ff83c48abb 0x200605e832a8fff) (w 0xeea402c34904f1 0x1ff240cc16702d6 0x16023fec1370242 0x94410f45818a26)))) (q (q (q (w 0x14ae284852a9037 0x78a3acc2690eb1 0x148438486bb8d76 0xcf43d080de903b) (w 0x137c38487588f43 0x207e21f86028eb3 0x176c3da814507a9 0xb6440a41458d52)) (q (w 0x208608d81508f6b 0x16e635e86bf0b71 0xf4a346c68d0e85 0x1a3430f84730bb6) (w 0xf4e134843b0e86 0xf62346c12103a5 0x12413d46bf8f02 0x19160f986449047))) (q (q (w 0x3ea412c02b0225 0x7040e94827846a 0xdfc22284e49053 0x9441b4873c9057) (w 0xbe41c083288e7b 0x143c2f1482d84d2 0x20c616c8396905f 0x20ce2a881350a15)) (q (w 0x1a5a41ac4c10c05 0x82c26746458c8a 0x154234bc603097a 0x12e43a148378886) (w 0x116c0b284569073 0x20ee14f845682cb 0x1f1a012c0250635 0x2d4398483d89f2))))))) (q (q (q (q (q (q (w 0x20fe01480fa8e63 0x1d0c420c46d07a9 0x15dc10748438876 0x4dc3ac48458a1e) (w 0x211e05f850a8eb3 0x1606080050a59 0x1b42060c16b08b9 0x142a1efc3df04a2)) (q (w 0x12fc2fe452d8146 0x212607481028da3 0x13e4425c21b0471 0x94c1338686909b) (w 0x7ee0fd85fc8d0f 0x7e00e801f02a1 0x213e039805d00a1 0x100e20184010bf9))) (q (q (w 0xa22428c1a10aa1 0x13ac27482b1097e 0x16540b5820e90a7 0x1b422cac6a9077e) (w 0x944125868702f6 0x1bc20bdc0a105e6 0x47408746d18446 0x142087c121037e)) (q (w 0x7dc27446f180e6 0x58c0a548558982 0xec242bc1e1041e 0x99c13483b18aae) (w 0x69c0d1855090b3 0xdc41b4859290b7 0x21460d2885090bb 0x1a1a414c20b1051)))) (q (q (q (w 0x5ca42fc24b04d6 0x138c1ec4173804e 0xa12430c1370fa6 0x4dc1ec4863806a) (w 0x182605e860890cb 0x572433c42f0225 0x191433f415d8c8a 0x10de32284368cff)) (q (w 0x1c92109c6450425 0x191410847258c8a 0x36322800c8423 0x6da0b7c64502dd) (w 0x191400941b78c8a 0x5e32280168027 0x6e23bdc6450ef5 0x19140d641b98c8a))) (q (q (w 0x66e322819a835b 0x17f2082c6450209 0x7140fd4645838a 0x2fc135832c83f7) (w 0x12f625e864490d3 0xefa196c2650659 0x3a40ae4645881a 0x84c07d80f700ca)) (q (w 0x21b60b884da90d7 0x116a437c0e70209 0x30c4374871887e 0x1d46129875090df) (w 0xe9a437c01510dd 0x217a439c4f505be 0x6e411c487586ca 0x204e40983e690ef))))) (q (q (q (q (w 0x17aa43cc15b07c5 0x1d141ec487b8042 0x136229ec43b0a7a 0x31c339487d89e2) (w 0x11341f140c38186 0xcb626f832c818f 0x21ca43fc38d0b31 0x99c3d84881871a)) (q (w 0x13d43ce48838566 0x221e217815c910b 0x13523d7c36d0f5d 0xf8a3b6c5c50eda) (w 0x151c3da48898872 0xf1c016880a8a8f 0x104c3f2402d8796 0x1bee37d830c8fcb))) (q (q (w 0x1bec380846d0e69 0x1b2239ac40d061a 0x139a364c2b30b06 0x3ac2cc4187830e) (w 0x222e17786929017 0x1bea446c2610e49 0x10e417746fb84a2 0x168e2c285a285df)) (q (w 0x180a3b9c7b30ee5 0x1cd23d9c37106d2 0x50c36c473584a2 0x20be417841c911f) (w 0x9a434e846d0571 0x10ec1be82b987a6 0xe7402b810c9123 0x1b4c2c485bd0bd6)))) (q (q (q (w 0x185428983110b42 0xd941f486870a76 0xb6431a82f306d6 0x1b541cb405784ce) (w 0xb941d54687861e 0xe1c1c685990dab 0xdb439a4893874a 0x10262058408912b)) (q (w 0xa12177c26505dd 0x16b437f8589006e 0x1a8201bc86904d6 0xdf434545b58b6a) (w 0x202c083489789f2 0x226e30e84e89133 0x4f609e826f0dfd 0x7dc137c1671089))) (q (q (w 0x227e135827e913b 0x2940bdc17b0b75 0x220c1f487b50a8e 0x15c3da48a180a6) (w 0x1b4c26f85bd01a2 0x17c422b40578b36 0x10ec15c48a38566 0x162444f81de8573)) (q (w 0xbcc2d485ad0da6 0x144c08b489f84a2 0x1f5c1298251114b 0xadc0ea47d78df2) (w 0x1d5e3ab86f6856f 0x43a453c70901c9 0x2fc09e410f823e 0x1c244308328827b)))))) (q (q (q (q (q (w 0x1b7a430c6af09be 0x1c5a454c12104a2 0x156c25f84df10be 0xbcc0ea86f90fae) (w 0xc3c43a8310897f 0x158c26f87010e2e 0x43a37cc2f30ab6 0x16942cd852103f6)) (q (w 0x11e41b0832883f7 0x83c1b284c110be 0x15dc0fd830f0622 0x47c2898505022e) (w 0x12fc37c81d702ce 0x22a41be80bd017e 0x75a0b3c2f3037e 0x16c428f81d504de))) (q (q (w 0x16d43508223044a 0x59e1be81bf02ce 0x75c08f88a503f5 0x6fc2d2851f03aa) (w 0x21a402b81de83f7 0x94416c86c9113e 0xfb41f8863f0c8e 0xe541be8359096a)) (q (w 0x18d417983230612 0x12cc1f1420f894e 0x201c0ca8531089e 0x130c26282a902ba) (w 0x21f40bc80fb0916 0x86c107863d107a 0x18bc24a809f0142 0x83e0f98641094e)))) (q (q (q (w 0x574227819507c5 0x10b426184c5100e 0x125441e887d085e 0xecc1f684a70c5e) (w 0x4d413586fe832b 0x4bc13286fe86b3 0x18fa1b0c3e307c2 0x6fc32088a9032a)) (q (w 0xcb43a3419585e6 0x84c0ea81990ab6 0x18bc1b081950412 0x18fc1d983ed094e) (w 0x190417981bf1152 0xb0c15d83a6832b 0x1c3c78805065b 0x14641e5842f0226))) (q (q (w 0x2fc0fd83110492 0xecc25a8195017a 0x59c31f863d07da 0x1904253820f1152) (w 0x7c424a84c905e6 0x1b640df81cb0c6a 0x215c0e9419583e6 0x147c3e98223021e)) (q (w 0x7ee0df85210a3a 0x20f421d84230c8d 0x178438b863d07b2 0x14142bb81fb0b62) (w 0x4f431a84c90146 0x4dc0df86ff017a 0x21842e7881b0c7e 0x14c209ec2f304d2))))) (q (q (q (q (w 0xf2c403863d0966 0x191c24584c31122 0x11241f284d9085a 0xc44104811b0492) (w 0x18fc09e81d503ae 0x156c2cd85cf1036 0x7cc0ca826910c2 0x7c424a82f30db2)) (q (w 0x165209ec1bf0396 0x141411185a90aee 0xbcc1ac85b50d42 0x48405080a3037e) (w 0x12413c419584a2 0xfa42de87b48093 0x9ac0ef86150da6 0xb64364889f0e2e))) (q (q (w 0x1dba0fdc25105e6 0x1474453420f85b6 0x4841dd85d70b9e 0x16c2a54311875e) (w 0xede0f983b68893 0x20443c7413d827a 0x4f6279813c88f3 0x22a425fc4750df9)) (q (w 0x1d422bbc12104a2 0x27c294423b8476 0x1aa4205858e8a53 0x16c42d484db0a3e) (w 0x163a2cac2f30656 0x190a2c7c1d90e0a 0x4f609e85e183e6 0xeb426b846106c1)))) (q (q (q (w 0x6e42a98819098a 0x1aa411c83cf03a6 0x4d405180a10a3e 0x16a41108223044a) (w 0x16d40cb85950b62 0x6fc179837d0d42 0x1ab406844d78242 0x9943bd40d18506)) (q (w 0x2ec06f805301a2 0xe541be84d706ae 0x27c12883230612 0x223c33385770436) (w 0x19940f5866905e6 0x1664161887289af 0x1a2c26c877b0986 0x18d410d866309ae))) (q (q (w 0x1faa161c6490cca 0xdf42da88030442 0xd8610d82f306c2 0x8e4103c2070371) (w 0xa0c39681de89af 0x1e3c13c82650556 0x2fc06f8053008a 0xe541b083570176)) (q (w 0x9440df83230612 0x223c3338577013e 0xa0e0f5866905e6 0x3dc32a88811015) (w 0x86c33182830d16 0xb0c23f8577013e 0x7ac334863505e6 0xa0e44786670c92))))))))) (q (q (q (q (q (q (q (q (w 0x17540a8840707b9 0x16942d082d50a3a 0x99c1f481df01c6 0x185402985e701a2) (w 0x65405d80bf01be 0xc241ca837d06ae 0x27c12881210646 0xbcc44786670aee)) (q (w 0x8e433f865481a3 0x20f4231842b01c7 0x1a2a0cac21b0cca 0x1154141819501a2) (w 0x7ac33486350992 0x15da068c13d0c92 0x77e179819583f6 0x199c17985290aed))) (q (q (w 0x19240f58669111e 0x4f434980d1076a 0x1ee03d815c81a3 0x13e434c81950d15) (w 0x18d417980d109ee 0x7ac334888f0cce 0x1192068c13d0c92 0x127421183eb0cc6)) (q (w 0x138434741958766 0x45c42d859d0bbe 0x142c11185a90b5a 0xdc2e6832b0c2a) (w 0x28c1be81bf05e6 0x228201bc2d90142 0x2ec05f80df0c2a 0x65434c82d9006e)))) (q (q (q (w 0xc240b38357013e 0x1a4c31a84c905e6 0x6fc191888f0cce 0x1a4432481eb0cd2) (w 0x6561ca813d01a2 0x151c3da817b0619 0x1854029888307d2 0x2ec05f80df00ae)) (q (w 0xd5c04f80a1006e 0x42a01bc16705b2 0x644298838d01ae 0x19fc0ae85990472) (w 0x10b421784c3098a 0x199410d883d09b2 0x195402bc4f9093a 0x34434881950d16))) (q (q (w 0x1362068c13d0c92 0x121423d81678436 0x15c34540d181a2 0x199c31a81de80af) (w 0x5ee09e868b111e 0x65605f8135032d 0x1a64345817b006d 0x34427b84f9112e)) (q (w 0xc240f58669037e 0x18d426482f30646 0x4f444786670c92 0xf1443383ca806f) (w 0x12c1f340d1893a 0x77e24e87e882f7 0xda0fdc5bd072d 0x210a01bc13d0d2a))))) (q (q (q (q (w 0x1b1442142838c4a 0x224402b42c38e12 0x173c40d86910caa 0x15e179826910c2) (w 0x1a4402b86e90d31 0xbcc43085cf1036 0x223c333405784d2 0x192401b805706af)) (q (w 0x7ac3344057827a 0x86c09e864900ae 0x1a64448868a80af 0xbcc02b84f709f2) (w 0xf9a01bc037027a 0x1274348405790f2 0xd8633f8876827b 0x5721f4c77d0371))) (q (q (w 0x1bdc226844b0526 0x10ac24584c3098a 0x10ac0ae44078852 0x3ac036859888c7) (w 0xf1a036c0f701f6 0xbba0b6c7ff02da 0x12dc3ab42ef825e 0x131444344658916)) (q (w 0x151e21684d489c3 0x10e421d87ad0c81 0x135424587fe8aef 0xa8e15185c48b2b) (w 0x84c26c84e109b5 0xa8e15184d489c3 0x1c068c26101a1 0x10bc43684208b43)))) (q (q (q (w 0x16d60b883cc8843 0x17622e2c0550a95 0x173616982b30882 0x207a1edc3db0bd5) (w 0x4740e945d9887a 0x72605781c88d43 0x26e04d835f060d 0xd62183c05d0ce5)) (q (w 0x125c3ec4359817e 0xf0e25283c286bf 0x159a252c49d0a8d 0xfc42034547847e) (w 0x138624e84e0880f 0x1f92120c24110b1 0xffc2ec456787fa 0x24625c80908bb3))) (q (q (w 0x220a0c0c13b0301 0x48407246ad85a6 0x1b2611e885281cb 0x90210ac3c30429) (w 0x2a443742418802 0xf0e37786c88153 0x136426d84c508c5 0x130c3b644018426)) (q (w 0x1c2428380e488c7 0x1bbe1c3887e8d93 0x166e2d2881d0b35 0x1d4a2d2c0eb020d) (w 0x54237cc269026e 0x17c06f43db87b6 0xe9e37783a68e0b 0x16b429085dd0d75)))))) (q (q (q (q (q (w 0x16742b646bb8b62 0x1d1e27787968e5b 0x13623a8c3870749 0x163a3a9c48b08fe) (w 0x163e09086f50d52 0x163c26c861d08c9 0x15d637a85748b1f 0x1d5e05683010de5)) (q (w 0xc6a3bec1bd1095 0xae12f84350056 0x5be11c81af02dd 0x1cfe10d873f0801) (w 0x3ea12bc29b04ad 0x21a3ebc063016a 0x21e07580fd0336 0x3f61c680790215))) (q (q (w 0x1e408582bd0115 0x66e20384d880f3 0x10d2203c2d708ad 0x21a093c3b3024e) (w 0xee42c9408780c6 0xacc19585cb05f2 0x14fa1dcc4df06fa 0x2b439442ef85de)) (q (w 0xeac3f98806886b 0x1ca631587510a62 0xdc31c84f1069e 0xca428983c28fb3) (w 0xa9426f824d04aa 0x1eb40eb863f0ab6 0x13040ca8439021e 0x1a9c275860908da)))) (q (q (q (w 0x6fc321863509d2 0x119415b419586fa 0x127c370863f07da 0x11cc12a82a4849b) (w 0x137c1be832b0772 0xade2b085d50ab6 0x1c8442d80590a15 0x2fc05e81e10ba2)) (q (w 0x141c0df8635056e 0xade09082230ac2 0x11341dd83ad0ded 0x163c26a82130816) (w 0x11941f8812109e6 0x18bc15b864707e2 0x9342b085d50c86 0x13cc24f81f10c62))) (q (q (w 0xdc31c81bf06fa 0x1ed441d85f6856f 0x191c02382d90566 0x18fc3d683e50872) (w 0x16742ad86350992 0x9342b185c30ac2 0xdf427981f10c62 0x6fc32487d90c7a)) (q (w 0x11e31980370c72 0x11c35782b70329 0xdf40df824d0ab6 0x7c431887d90c7a) (w 0x18e432484f30c66 0x10842ca4047806e 0xb6422b840b032b 0x1eb41f284390c8e))))) (q (q (q (q (w 0x1b8431f83b307da 0x1894310851f0b3a 0x7c42798631008e 0x18e424f8633037e) (w 0x19243ec863d006e 0x4c00b8242808f 0x93612f82590526 0x8f611e823f0651)) (q (w 0x496090811d0249 0x13c41a7835f0b91 0x86c0cd8802847f 0x8fa0cdc4ef092a) (w 0x8fe24a834f0e8e 0x49631a81bf0249 0xe0415bc2f90655 0x141429380a68773))) (q (q (w 0x105c41b40a78c6a 0x216c16b845d08b6 0xbec40042d78b26 0x10cc1f68464882f) (w 0x13cc24f821b09b2 0x8fc31e837d0d8a 0x108601b809f0c72 0x10cc205857708ad)) (q (w 0x10842f8821b0f8e 0x8fc31e82d909e6 0x191c04f80370c72 0x1cba210c649008e) (w 0x1082219c2250262 0x192411f863d0336 0x11c04f80370c72 0x8fe2718416808f)))) (q (q (q (w 0x1fea210c0bf0c35 0x5c14982470486 0xa441728013001a 0x13d41a883ab0a62) (w 0x13ae2aa87188523 0x136c262842b06c1 0x98c3fd436189b2 0x149e0df868c8a27)) (q (w 0xc622bbc5210fa5 0xd822c7c49f05fe 0xd740854595893e 0xd7603b80790206) (w 0x19942cac21b0b29 0x1e5418c45f78caa 0x135624f84d50f7a 0x1942304c49f02cd))) (q (q (w 0x102c32686530622 0x1c5a30dc19b1006 0xf9430d464d88ee 0x1974188865e8c37) (w 0x200c1b0840b0cae 0x186c24f819b0436 0x12b426a419b87ca 0x1efa1b0c4850912)) (q (w 0x12b637f81e708e6 0xc6226ac24907b9 0x209418f461b891a 0x4dc0694653879a) (w 0x48c12a83bc81a7 0x127c3dd85128247 0x4c1218318877b 0x2cc05587f30526))))))) (q (q (q (q (q (q (w 0x17241d58463091a 0x118e24f83510eda 0x14c2289c4c30c11 0x122418f45c986a2) (w 0x118e2e484628913 0x1ba41f2848b03b5 0x76e1f984230f3a 0xf961a781f30e51)) (q (w 0x10a4304c48d0779 0x127c10d84db09b2 0xef43f983aa8853 0x127c214876d091a) (w 0xa8c3f98608877b 0x1ddc2c742a3893e 0x91a214c49f0986 0x129400982938526))) (q (q (w 0x1fec3ab8731091a 0x105c05344a5849a 0xf4c23782b8814f 0x127c30d84d88573) (w 0x163e0cf865887a7 0x1982161c1370585 0x87407d87cb091a 0x182610d849f0162)) (q (w 0x87409681dd0f95 0x86c24f80b701f6 0x13940c5841e816f 0xf241d983f8825b) (w 0x924205811b079a 0x16c3b7845d02a2 0x14d408641dd8352 0x2f4423421d8a9a)))) (q (q (q (w 0x107e27b859487f3 0x118a272c5b50ca5 0xb94403446389f2 0x1d040f083d88b2b) (w 0xae22dac2690e12 0x13dc3498699112e 0xae434c461b89e6 0x1a2c349837d0bee)) (q (w 0x191a329c61b03e6 0x18f41be82b90336 0x186c32986410c92 0xae20cdc6530c66) (w 0xf94324465386fa 0x12d2148c4f50522 0x1924278834f06c2 0x127c14883f708c6))) (q (q (w 0xd3c1de419b8336 0x8540cd429189e2 0x1824023419b8c36 0x66c2fb821506c3) (w 0x66c05b8360842b 0x11a05bc21509ee 0x66c05b81ed03e6 0x66e1288514816f)) (q (w 0x94415284770df9 0x112c30242158242 0xef641f831a86c3 0x20ca1f2c71b061d) (w 0xb041d144638262 0xa7420e42c1871a 0x89409d8772853b 0xf84027814088ef))))) (q (q (q (q (w 0x94c36f414187c6 0x86426d4253823e 0x1baa215c42b0433 0x119a27ac681006e) (w 0x4842d342c5858a 0x169e10d87ec8a2b 0xe1429881f30b32 0x17de27c834b074a)) (q (w 0xf82302c3890f99 0x182625383b307da 0x1ce430e81450c3d 0x10341d788390876) (w 0x186e0f98668828b 0x1a8232bc24d0631 0x91c19b4659841a 0xb740ee465d848a))) (q (q (w 0x15542f3820283bb 0x197e1f683ca8407 0xf9a330c5d908ad 0x1462334c1150232) (w 0xfcc24b83cb0f8a 0x1f4c3c080d28a33 0x1a8617383a281a7 0x46408a80111025)) (q (w 0x2840518004822b 0x2842964005837e 0x14b615d827a8233 0x2c31781f30ce5) (w 0x7ea005c011002a 0x4616c836d0336 0x15e200ac2230e15 0x104c35141fb83e6)))) (q (q (q (w 0x1b242b045798496 0xa8c1d546a38ab6 0xcb619682788547 0x1b261a580c90e0d) (w 0x11421b8c3710af1 0x6661f383e10332 0x15b429085dd0505 0xf9e1b683968507)) (q (w 0x1d522bcc5030471 0x5c60bc83cd02e2 0x5e616c819b0b45 0x19ca0cdc3510635) (w 0xe143ee41fb83f6 0x11bc23686fa870b 0x1aa43bf45a3899a 0x9cc1b046e98da6))) (q (q (w 0x1bee09b870e86c3 0x12b237ec38f0fed 0x1c237fc13704d2 0x1e3a038c37b05a2) (w 0xebc152417b82f6 0xebe105846286f7 0xea21bdc12106f5 0xecc32f43a985be)) (q (w 0xe3c126465f892e 0x6fc351868c8e0f 0x66e058819a8d47 0x1c541ae818f0de1) (w 0x125409e418f80e6 0x17cc236878a827b 0x1bc620684570d8e 0xc1406780cd0cb9)))))) (q (q (q (q (q (w 0x19761788722819b 0xc643dd87950f8d 0x1c3e279834505fa 0x121e29085db090d) (w 0x208a30dc61b0c65 0x162c1ec4633858e 0x1c5e35983968b17 0x12d238cc1c508c5)) (q (w 0x1ffa25ac4fd07e6 0x1b1e36381570816 0x139c31284870c3d 0x48e0918546890f) (w 0x84410b844d086d 0x16e62dc869e8a8f 0x117238dc2090e9d 0x11cc3884723834e))) (q (q (w 0xf8c027832c8e23 0x129c1f683b30c12 0xf8c0278152865b 0x26c04c404f87c2) (w 0x6c410983e88137 0x84e255836082a7 0xa84131c4a304c5 0xcda150c31b063a)) (q (w 0xd86254834505fa 0x1a920a9c4f702a5 0xfac10943e98496 0x4b609684e88427) (w 0x9fc143803904e1 0xdfc168839684e3 0x182613b87c289d3 0x912012c0b30049)))) (q (q (q (w 0xd843f1862d012a 0x91628086d4812b 0x157a316c21101ed 0x6be0d781b70422) (w 0xd143de80950925 0x16c086409585fa 0x1a961a9831c8abf 0x1ca601482a704c1)) (q (w 0x6de0db82271091 0xa92113c12f1111 0xdc31d42a588e6 0xdc34047318c72) (w 0xa9c3d447398cfa 0x10c410c42a98552 0x107412a827e8433 0xffc2ab82b3055e))) (q (q (w 0xabc431850a84ab 0xbe417d860304aa 0x179c36d832f0652 0x154c2aa855102ee) (w 0x1b6a0bbc6c509be 0x2320c5c69f0316 0x125427a4255835e 0x49e1f78126855f)) (q (w 0x12d2159c3030709 0xd4437142f9892e 0xca627b840085f7 0x80a0edc49703b5) (w 0x12ac066420387fa 0xe161ff84ea819b 0x1ba2038c26700e1 0x126438743ef84a2))))) (q (q (q (q (w 0x8f611e85ca8863 0x65225ac4f70e7d 0x19a43bd4195893a 0x13d63e887a089d7) (w 0x94a272c4a309c9 0x18d400242538146 0x7760a181dc800b 0x39c2e5c00d03f5)) (q (w 0xec42c8466981d6 0x5841dd43b18806 0x167430885d308ba 0x52a0b0c4730c26) (w 0x7dc0f2414b8d86 0x2b43f841f983f2 0x100e1f987e68777 0x192a2e9c20308ad))) (q (q (w 0x12fc36f461183e6 0x1b0e308869a897f 0x1e3c14580071119 0x1e3a0ccc3b30332) (w 0xbdc11d46e384f2 0x1ba6189830f05ea 0x48e23984190245 0xf520c5c37d0315)) (q (w 0x12821eac43f0266 0x96c18d441984ce 0x100e24b840284b7 0x133221fc0af0e09) (w 0xa661b783970532 0x52a250c4150e45 0x52e09885210a3a 0x1d82387c36f0ed5)))) (q (q (q (w 0x88c0fe47238686 0x123a0e2c4c1038a 0x8420fec391071e 0x842078c0f10f46) (w 0x15cc0da448f8452 0x32c30444c18d4e 0x71e0e387188ae7 0x135e241847d09ad)) (q (w 0x19fc114842708a5 0x8cc2a3422f845e 0x5b6230816c8467 0x20220bfc21b02fd) (w 0xd8a213c6590d9a 0x6040c64363870e 0x8940c284470276 0x60610587b68277))) (q (q (w 0x61626584d50635 0x6c40dc82110ec5 0xf1c12c8404831b 0xfb41d984970cbe) (w 0x5ec30441b98226 0x7b4023417b84ee 0xf1c09487fe88a7 0xa2c392840504c2)) (q (w 0xf840ab813f04f2 0x4a61d9814107c6 0x74a026c04d0215 0x187c28f85ab0c9a) (w 0xaa0e9c80f0c4a 0xbaa13cc3ed0766 0xd243b042bf857e 0x97400642eb89e2)))))))) (q (q (q (q (q (q (q (w 0x1f5c21a81fa84bb 0xdd41788336878f 0x5e4008873504ca 0x27c0c2417986da) (w 0x48435485b30aea 0xcde39d8602830b 0x18221f0c2e70755 0x186440743e3819e)) (q (w 0x12c43ba8786880b 0x17541b683de88c3 0xf7e2b187010ac2 0x1c4226ac05507b5) (w 0xdb42d1889504a2 0x11cc25f44f1881a 0x11044514215842a 0x154c1b783670aae))) (q (q (w 0xb6425c873b01da 0xa1c02a8122897f 0x48e12885890baa 0x85612881210429) (w 0x84143819f0811 0x7600e801f0ab2 0x7e13085191119 0x154a130c2a901e5)) (q (w 0x147c0a584bd0cb2 0x6fc26985d70b9e 0xa2c2d0414b8242 0xecc0ad84510f1e) (w 0x10fc02e8246850f 0xddc15b440981be 0xdde27e8796856f 0x1b8425ec7cf0c89)))) (q (q (q (w 0xd1418c44d38242 0x322a3c49905fa 0x12ec38b455984b6 0x1cdc34b44bb86ce) (w 0x17f40b084c08aeb 0xeb42ba860b0d8a 0x10e422184410dee 0x3b41b3836f080a)) (q (w 0x12e40df863505b2 0x18ea0b0c40d06fa 0xec00244c183e6 0x160df81e503c6) (w 0x216a0f1c0cb03f5 0x1c842e880550232 0x147c32c882908c6 0x28405185d70a3a))) (q (q (w 0x18d420684d3077e 0xefe0908251037e 0x1d7c269c5950755 0x18fc3b083bf0c8e) (w 0x13fc0f6835f0c36 0x7cc32186310c7a 0xd2431e457583e2 0x18f21a6c575069a)) (q (w 0xefc30d457583e6 0x7cc0f686d90c86 0x112c36a80128b2b 0x135c114814108f2) (w 0x1204119862b06c6 0xfc41bb847d08fe 0x129c0f9862f0c8e 0xed40f884ff0992))))) (q (q (q (q (w 0xd8e2ba834d0b2a 0x12bc119809b01ed 0xf3c0a583ad0c56 0x94c1ac809f0142) (w 0x7b430d81bf042a 0x132431a84a707e2 0x190c1da84ff0612 0xbcc31781f10c62)) (q (w 0xeda0a5c3550c76 0x18c43218647077e 0xd341b183550296 0x8020a5c1f10aea) (w 0xa3415480f50136 0x3c00380b9111a 0xfb409481ed08f2 0xd5431f84970766))) (q (q (w 0x7c418484c9094e 0x185442e86e88253 0x1b4c2ef81170222 0xc9c34f41118c6a) (w 0x7cc31f4201850a 0x2e4130801e851b 0x113400780070422 0x18ac04d832d08f2)) (q (w 0x7c427f83090992 0x4540f983b3092e 0x4a40f684a707da 0x13fc0a5828d06be) (w 0x18e2007c34d0aea 0x15d427f81f30d96 0x26e0f98646803f 0xb3c34f858f08b9)))) (q (q (q (w 0x18741d283ab06ea 0x11c410481850be6 0xd3c0f88631081a 0x18fc27f81ed0c36) (w 0x15d41f681f30c72 0x3c00f83f10136 0xb9c230400f894e 0x141c29883ab100e)) (q (w 0x18fc29486ed0ac2 0xbac30d835f06ee 0xc2439881ed0692 0x2e60f88631092a) (w 0x7c31c83ed0521 0x19ec0f9863d0172 0x3e253800f0c22 0x18d40f281c703d1))) (q (q (w 0x2e60f18304803f 0x13c0a08157086d 0x4561be84be809f 0x4a631a820d075d) (w 0x2e605c80c50609 0x50610783ef0b09 0x168c15a81230c25 0x94400888950de2)) (q (w 0x4616c836d081a 0x834105840d0229 0x192c321863508e2 0x18c40f6861b008e) (w 0x12641bb864703e2 0x1c7208ac1f3001e 0x15c16482cb0096 0x11e4118815708a2)))))) (q (q (q (q (q (w 0x1eb413c835f0372 0x45431f83b307da 0x129c1bb81ed008e 0x3c19181f303e2) (w 0xafc3b840478932 0x1dd43d482590c56 0x1014373840b033e 0x11421c839506fa)) (q (w 0xecc19187ad08f2 0xb6422a84a707da 0x3c0f881f30c62 0x18ac04c862c808b) (w 0x14642268317062a 0x192c022864703da 0x1eb423c800708a6 0x7c425383b307da))) (q (q (w 0x3c19181f30c5e 0x29a022c0470932 0x16ac36086ed003a 0x187c28e851f0d52) (w 0x81a00ec6250c3a 0x88402782390922 0x203c232869f0872 0xdf432581f1094e)) (q (w 0x18bc27e8233001e 0x1484210404b83e6 0x18ac0258625003a 0x6fc05b800f06fa) (w 0x18c4022863f0c36 0x7cc31c84fd03e2 0x740b08646803b 0x2dc325800f0c86)))) (q (q (q (w 0x18e4022863f0c36 0x11c25981f103e6 0x760f681f30c72 0x7401b87af0c95) (w 0xf1a00ec1f3001e 0x11743ba862b07c6 0x11c410481850be6 0x19ac17e81ed0c36)) (q (w 0x190c20680110c72 0x3c16c801d0c76 0x7c40f986310c8e 0x74218863a8023) (w 0x1160f9864b076a 0x7b430d85290429 0x13cc1da81f10c62 0x4402286390c96))) (q (q (w 0x113c143401183e6 0x56a022c3ed094e 0x66425c836d0d8e 0x191c21c83b30c96) (w 0x3406840478c72 0x11426c842d0986 0x11c279821b032a 0x125c0f981f1094e)) (q (w 0x3c3d683ed0766 0xeec0bd8242808b 0xd4c17e85470056 0xecc24b81f1094e) (w 0x18bc0f6804507da 0x191c16c801d0c76 0x3c0f980110c7e 0x81404c822a8023))))) (q (q (q (q (w 0x3e40b9802c8057 0xec088402d81ee 0x79439784e905e2 0xb429085c30056) (w 0x139c312861d0c46 0xdb410882390442 0x10e4226864b0972 0xecc3d6816d03b6)) (q (w 0x190c1e883b5092e 0x186c0df81f10c5e 0x4ac31c84a703da 0x18ec00883f109fa) (w 0xae00781f3003a 0x10cc10781ab0ba1 0x15a42a185850252 0x109c1f785271052))) (q (q (w 0x6fc25c836d07be 0x28c05082510242 0x25c063402d842a 0x86c27584010ea6) (w 0x13f41f884a7092a 0xec016864a8077 0x18c4321802b0c7e 0x7b430d84550c5e)) (q (w 0x13f4095863903e2 0x7431d801107e2 0x4a2007c00f03e6 0x1ba2008c0a10146) (w 0xbfc18e401d826a 0x3600682928057 0x5e00b80130b95 0xb61f087610c0a)))) (q (q (q (w 0x3201dc4410a45 0x11042b3400d8026 0x1c09386e2808b 0xa9436f40478766) (w 0xf7414b845c8097 0x15e22081b4809f 0x18c204bc4a90e99 0xcd441c409983e6)) (q (w 0x31e1268546814f 0x205a068c1bd0cdd 0x3ac08140f988fa 0x4561c483a88207) (w 0x42c35080730cd1 0x1de207ec0fd020e 0x2cc12d412388fa 0x13dc215412786a2))) (q (q (w 0x55e0f5861a8297 0x44a0adc1cb03e9 0x72c27241138396 0x19f4007867882c3) (w 0x5ce08e81d882db 0x5a0bdc223021d 0x61627c87ed0a62 0xcba0cac2c30b75)) (q (w 0x1b1426f81cd05de 0x6e60f9867c8333 0xfba0e3c0370d85 0x180404241cb8242) (w 0xf92042c1590c52 0x1a020acc6f50da6 0x177442041db8982 0x4dc3e9856d090e))))))) (q (q (q (q (q (q (w 0x11d41ea859683c7 0x7640ea811d023e 0x7ae0d1887083d3 0x3618082ff0019) (w 0x4be09781371115 0x1b1426f837d0a7d 0x26604c866683db 0x8a0fac2d907cd)) (q (w 0x32405c83a5046a 0xb4c22b40b98716 0x25c159827a840b 0x9fa04bc4a90692) (w 0x25a103c24b05aa 0x1ba204bc00f051e 0x28c2c040338066 0x17ac13882f70072))) (q (q (w 0x92c1f482070626 0x464374403985b2 0x8ce01b81da8457 0x192427c834f0a61) (w 0xf62121c4f90b92 0x1abc38481e70eb6 0x1dd421d814f0a82 0x4dc1c484030c8e)) (q (w 0x1814258800f0c82 0x14520f3c4f90692 0x12c40f3863f04a2 0xd2432086050db2) (w 0x1cc431c8649001e 0x79e12181bf09f2 0x79c2fb81f30e71 0x7c404c41e78486)))) (q (q (q (w 0xdc0dc87308487 0x130c1268160806f 0x1fe4442848b091a 0x76c01b80b70846) (w 0x107c32a403783ce 0x7c40b0c7390cca 0x19fc4264037806e 0x56a0dcc14b0cca)) (q (w 0x17dc32a81b90376 0xbac269415b806e 0xdc2fb815b0692 0x38a01bc1e709f2) (w 0xd3c34080b7035a 0x62421684c507a6 0x127c00584db09b2 0x2de10d84f90432))) (q (q (w 0x13e405b8513002d 0x129415140b783ce 0x13e405b83430ec2 0x5a01bc03703ce) (w 0xd2417580b78b4e 0x1cc40f384f90c92 0xd4433e4037806e 0x136426181f3030a)) (q (w 0x17dc11984f9055e 0x55c01bc21b006e 0xde01b83b70c92 0x1cba071c26910c9) (w 0x89435786c5030e 0x6163d781c682b7 0x47c0f4850d07ad 0x76423a81c10386))))) (q (q (q (q (w 0x39c04e418783aa 0x6263c085b6813b 0x31606280cb0ce5 0x2192065c2510281) (w 0x50621d88390e8a 0x3920d6c1210195 0x206c01e85cf0e12 0x6e6172872a81cb)) (q (w 0x661c8838f0031 0x6ee209836f0f35 0x3ea091c12309b9 0xc4c104809f0e52) (w 0xe443f041c18a2e 0x661c580188387 0x34205ac0b50ab1 0xff441740d185d2))) (q (q (w 0x24604881c683cf 0x17a20f4c44708ed 0xff42f241f187fe 0x3c624780f08433) (w 0x492022c4430089 0x103c0274125823e 0x8ce31a852a809f 0x44a04cc3f50131)) (q (w 0x50c1fd41138286 0x50e0a183f684b7 0x135a0eec45503b9 0x5d408942618cfe) (w 0x59a0bac3cb078a 0x1dc08441678986 0x3c0f986408213 0x23c000850a84f3)))) (q (q (q (w 0x7e42fc8785026a 0x21140fb885506b6 0x13c21984110882 0x2043c4845d0d1e) (w 0x1b8404f80fb00c2 0x1abc36285250bf6 0x147410486f50d52 0x15742a185410a92)) (q (w 0x19c434a81a90f0e 0x616d805b037e 0x812027c3490229 0x1040444061887a) (w 0x9c0894041811a 0x23610480f68103 0x502047c7a50f55 0x33c1ba833d04ca))) (q (q (w 0x33e17e84a90fc6 0x193c00c82590a8d 0x45613286be8033 0x5340b5805b0355) (w 0x1a8c3fe8311007a 0x42a01ec1370242 0x1f4a09ac3390c66 0xbf404741898312)) (q (w 0x3a403d81fa811f 0x1ee083810b01ce 0xb120fcc1f30d15 0x147c29342058576) (w 0xbe0178112850f 0x5a071c0e30c81 0x1d7c39181138daa 0xe3400b428f8686)))))) (q (q (q (q (q (w 0x6e400b42918ea2 0x3020dcc75f0ec2 0x9240e040c182c6 0x5a0b1c36d0da6) (w 0x104045806700ea 0xb9c17080168083 0x1982020c04100eb 0x22e1b3836f0996)) (q (w 0x17120e0c1f90c79 0x17642e941f984da 0xa5e08c85968527 0x8ea01ac0350465) (w 0x6fc32c423380aa 0xa96105866c8547 0x9ea07fc0ff01e5 0x61a026c633009a))) (q (q (w 0x60416c84a10116 0xe41bc821c8117 0xf44274839f072e 0x204091403985b2) (w 0x3ec245872902e2 0xa12040c49d09ba 0x5320b8c27f0466 0xec202ac0550272)) (q (w 0x4740e781a1106a 0xfc086814d029e 0x153411d827d0a6a 0xbc41f4830d061e) (w 0xe7c0b882650682 0xdd40e584e90da6 0x42a01fc2db06f2 0x3243c880170722)))) (q (q (q (w 0x2c2ff886b00ee 0x79a0e7c21b02e3 0x1a3a10ec6590d1a 0x75a119c4430346) (w 0xea13dc1d5113a 0x594149403b86fe 0x60e0c1838484fb 0xbf4055857303f5)) (q (w 0xa4e04c81fe84ff 0x32418e847b09e9 0xc8c32483530162 0x2740fd42a985fa) (w 0x1f4437e80b50906 0x2c40648573063a 0xbf4191864906a6 0x32432a409d8956))) (q (q (w 0xaa604e82a8816b 0xf12157c3910e0d 0x1e7424581df005e 0x13bc24a83f30846) (w 0x77e14385d6805f 0x102c0b683110ced 0x132422a88030862 0x5b60ff83f30526)) (q (w 0x3c143c0e50c81 0x194433181fc8567 0xfcc149816d0566 0xdec13c41fd83fe) (w 0x4ac04c81bf0c7e 0x92404f82f909fa 0x18e425485470926 0xad61b6863c8133))))) (q (q (q (q (w 0x7f404c82bb8c96 0xb2425984688133 0x198c0b38017057a 0x2c24a83290362) (w 0x19aa0fec09909ee 0x7f431e87030646 0x16bc0ce40998132 0x59c22f801700fe)) (q (w 0xca40d888030cc6 0x1944005814b0cfe 0x7fc1f9816d0566 0x1fe24a84f70526) (w 0x2c04c80950c71 0x1fe03f864b056a 0x2c0a5867f0969 0x26414386508133))) (q (q (w 0x52c0178495001e 0x1fc191866b0486 0xbc15d866a805f 0x10c2017c32300fe) (w 0x13cc3e3812b0782 0xccc166407f8a8e 0x64c17683910216 0x8e40b780170322)) (q (w 0x138426d8229085a 0x5b6005821b02ce 0x5be21d822103c5 0x69c08e872708b1) (w 0x10ec09b81e3036a 0x10b400b82ab0486 0x190c00786410c6a 0x136c205849502ce)))) (q (q (q (w 0x19020b3c4f30436 0x90c31f800f0622 0x86c26d840b02ce 0x18e4323836506d6) (w 0x18f4017807f09e6 0x59e14186fa80ff 0x147c2ed859d0115 0x20e4312861f0c42)) (q (w 0x1904321864b0c8e 0xbc03f800f0c6a 0x124c04f809506ea 0x64341408b8016) (w 0x1a143088689028a 0xdd403f800f0116 0x90c005802f012a 0xbe38186388033))) (q (q (w 0x167409d801504f9 0x158435787090d8a 0x5ca00ac43b0ab6 0xbc31e408b841a) (w 0xd0200cc07f0032 0x64324402f840a 0x86c13080988033 0x13dc32a800b0296)) (q (w 0x1b6c02b869e80ff 0x16ec35886c50e6e 0x3d202bc4b90b7a 0x2b4073843501e2) (w 0x12ac3d340958016 0x18439d87b28133 0x22c0c081870996 0x188428f85db0b3a)))))))))) (q (q (q (q (w 0x12e43a186250c3e 0x1fbc1c480b680c3 0x22e27f834905d6 0x190432387750ed1) (w 0xb41d58375059e 0x13fc04586110f72 0x1b5c3248349001e 0x25c089402d8032)) (q (w 0xb427d8349009e 0xc00cc0190c92 0x1ae40b7804c805b 0x1a6434981c3055e) (w 0x195412c832306a6 0x1a4c0df837b0d22 0x2ac13f824903f6 0x1a943dd8319013e))) (q (q (w 0x19f437582fd06a6 0x13e34d80190646 0x204314840b098d 0x9ec04f830b039e) (w 0x1a5431a82d9002a 0x86c1b583650612 0x8840df83b50032 0x1a6421d81e3044a)) (q (w 0x1a2c016869b009e 0x183c3e080168117 0x3a4216842f02ba 0x8c406d80f70102) (w 0x642ff80c90436 0x5e24e816d0016 0x137433a848d07c5 0x334307842d0102)))) (w 0x22c34980170046 0x13c10d83090192 0x1a6c24e8019005a 0xbc6550016)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74957570235184559425921041),(1,1253416),(2,11437368682001281228821),(4,117658348609669),(5,163),(6,117112150016204),(7,2040039),(8,309517049491786097645614063637),(9,119860593524871),(10,51343946635788810806147318684878127154),(11,614090803484343204381775863861),(12,118207701295157),(14,841831266642862133019123441684),(15,93695662009124756369096708),(17,972880883873923205),(18,972894627769163909),(21,1098998720098902164),(22,118203741544488),(23,42540285934638239994079430685012394134),(25,102763675765575525170003988),(26,387322213545615364),(27,2072801),(28,32156827594452463557239438722455131478171702435856),(29,4169401053807980822560),(30,277330609134629143886459945001),(31,11513504858514226023099177902932001020822747447098256323192619320358354961),(32,8302016714654820139143),(33,8191327264454321799303),(34,37783101327077308130410554),(35,609136625549371947773022814341),(36,117661570228367),(37,30528513198035832360173588),(38,8486502186286723874975),(39,614090802967383943282277392425),(42,1333122117302255623),(43,7160000109254926541966853192302645),(48,170159960956100155716750161449399771013140),(52,103365704056965),(54,9150512905448880070804),(56,436896997912608790),(58,123709689569425),(60,62568921720526025079791752),(61,67102393526068135846920324),(63,16980574449),(66,1116987824874258448),(67,68007944116079295816859781),(70,10335977533),(71,74357424381469331945603206),(72,51683221233749),(73,155037179535383),(74,959354141871857809),(75,136904298946775),(76,8523395679382683246727),(77,16712073328),(78,1117019715611041951),(82,3394583760616229994504),(83,37783101291041914310328400),(84,122056462246035),(90,136353871503511),(92,69823768090473732022460569),(96,1657386790648520749),(97,1116980129031184516),(98,1117010915356762244),(99,9187509992883222126798),(101,30528956027997584028368913),(102,69823657410009289765150852),(103,41376602901658493364223234684073336873),(104,132504909652104),(105,3800484190579449045033),(113,13208904668260600569897),(114,463926292661051433),(118,37783433354953239219109968),(124,138003005079700),(126,68010268680573601906344081),(127,8228094621025513365644),(129,986392782670315662),(130,8191084039288185340052),(132,8191210148874180313233),(135,6287809440369762416709180925820934),(136,567611759686275942132553391360188931809286),(138,1400728892902006822),(139,224307217989731),(140,14647097636781151133702),(145,76473561164708684857049252),(146,6287809446716622969688733140688914),(147,1013427027905290373),(148,309517048606306346713332465668),(149,1153058409375523029),(150,115465919339359775612452942),(151,9150657044827888492583),(154,69521425955105634350522518),(158,16980549732),(160,4612194981816438407209),(161,1080992019110461481),(169,1139543212245262498),(170,1769972931565568044),(171,1253428),(172,15384998935372755279892),(173,227057338851375),(174,102266259734690),(176,139104865886422),(177,15385539428905053331541),(178,1657386792661942317),(179,34155954856759963135819798),(180,15385147558008279416877),(182,5192923329948036496044830062469279),(184,626462646651816217578115858577),(186,604184865318429929678664278057),(187,4605550354733372429246883586282656626857328684),(188,609131789255329249003517517909),(189,6287809440369946884149918021337094),(191,139104932995301),(193,33854018585804027250221100),(194,6510272597),(196,3800470670434718097449),(197,1720443783642538031),(198,1085464827848286356),(199,4543789646985221825997339110736007),(202,1589832797781737513),(203,3468379744108309430294),(204,15238055566997541543958),(205,123709353918617),(213,33853833920188962826453008),(214,30528956027997584833716241),(215,797226205157925004),(217,8892267488468435869836),(218,32039854985043497655459884),(219,6530877072654057218190),(220,9445818456959042117785),(221,4612194981816639815757),(224,1835104),(225,972895730904850567),(226,229252201406490),(227,8322211925),(228,103364361855109),(229,15385039471619370033193),(230,1860038328989302806),(231,76472491046348341051031697),(233,309518258860444672981253660708),(237,1753174),(238,7464738912279247261020251908022289),(239,1607840596335435817),(241,495452588020768809),(243,33853944789819433645621292),(244,67077122334767),(245,13577312601638340780073),(246,1860047125753815062),(247,3137889),(248,277332120254960645426268094510),(250,12987070839973862948949),(252,12101573075742717452295),(253,9798992004),(256,945885326543316805194851999752),(257,37480722248663321169739820),(259,1477234009796354118),(263,1477234008655208465),(264,12685000866),(265,1085494519158989007),(266,454910295165706260),(268,277331515718263861816842534956),(270,419248647505930095806747381927993737068585),(271,13134545706772720951337),(275,9076843046387409870887),(277,8052958443916356020440079561826310),(279,633898146455071686178555314335),(281,1657386791789256745),(285,32039855016569794759639046),(286,14648255077280829849604),(287,1540292101295038483),(288,3689794720588882346055),(289,2039848),(290,132506252411085),(291,950348591616016516),(294,1031444175731146949),(297,3136315816840482070533),(298,7674575205223713833096),(299,11953940570859454898180),(301,1117024664621449257),(302,1031444175261311109),(305,1103499020385951876),(311,4575269945379467411493),(312,99143944944950097314693188),(314,8191327264457945718919),(316,2039910),(317,762608544811195802385639653396),(324,15053020595190753755202),(326,16711975012),(327,1153054010859249877),(328,9445746398265492471967),(331,540419576098433886984191124404908700254212),(332,114860939934234693262360653),(334,13429734148748914237484),(336,7969952822025904095364),(337,1387177408263987241),(338,1711436584052023349),(340,136353871995039),(342,2535581006945671939854045827956777),(345,9187163151381758910505),(347,1540284404982276118),(348,62129319952471),(352,8302007724501015715990),(363,8032745361071041046989189721571369),(369,8892371093253319286929),(381,1013427024415604872),(386,69823657410009289765077124),(387,9150274191577006022788),(392,486445391383273513),(397,118761551593620),(400,1130537661385842836),(408,126451421151299),(411,1360499282686944387093446715847649129130197033),(412,999917878962077846),(413,112710277824657),(415,3121521),(425,14564368470),(427,2031656),(428,391858250913751047),(430,4543789646985258791548028705710216),(432,1121518367436087494),(440,14021056788619625930829),(441,307041169708493863709275947074),(450,33854018585804027250196524),(460,4501501003276764282912),(467,9445849982155896750239),(475,2039860),(476,188022595969046),(478,972894630118064261),(479,37783101304554911611396137),(481,15054263590886797008958),(483,959370085394423942),(484,1062977070777794724),(487,1823994134176776196),(493,34155733378734739530481672),(508,1787976885251268612),(513,1121528813736173783),(514,37783101322573159217160272),(515,1657386792662171725),(516,534853873785703163543575216273),(523,188022797295635),(524,1477234009930588168),(526,13429734148748914294828),(527,1139543211171397791),(531,37783433282871452972195881),(532,77380587557302186171629781),(536,1139547610224976085),(537,170427859460137),(538,117110606127251),(543,972861642219069573),(548,12101573072442370629649),(561,262463237744544753136515039236),(580,1112523262674894996),(583,105016045355167),(589,4612100396326377136148),(592,13577366650331427348521),(598,3800421130838011592726),(605,4612122919274396909628),(606,11400650849635109732388),(608,16711860310),(611,508966136084504593),(618,34155733378734739530481671),(621,140754468831420),(623,3383639),(628,193520556802127),(632,563012082607071317),(642,1751936540138848260),(643,3481897),(644,1769950938648330244),(647,1751958533056086060),(648,124826092160020613624643610),(653,463922444504473622),(654,3547433),(655,3547445),(656,3547447),(659,1387164214594281513),(662,126457864577158),(664,140752589619407),(665,3350811),(668,3318049),(669,3350817),(670,4612194981814827728934),(674,1661854653530554376),(677,1477242806694625288),(679,14499618272979467206722),(680,1783483730447679532),(681,1819512527466643500),(682,1842030525603495980),(683,14942340130748496445506),(686,3726512548007251353608),(687,158332426133513),(690,1153054010859307213),(691,309519165997544756919495245870),(693,3137847),(696,1477242806694625348),(699,1950115267661439017),(700,76171477301769266567545008),(702,3187015),(707,4169428079251954999304),(708,3481929),(709,1481744757457207334),(712,1878068121400131634),(713,14610298737421724516418),(716,136354073264332),(717,1535784102480298022),(718,3481969),(719,34156213124709237045723168),(722,999919526551478422),(730,1860047126156468287),(732,563001636306796566),(737,3514721),(740,1153045213960855705),(742,62128246087728),(752,2039915),(757,1477242806694608904),(763,139103322169497),(764,210013231210558),(767,139102919516319),(768,136351925542928),(769,262470492037476332793191841836),(771,12544276913065118244884),(772,8523368657784918950023),(774,9335174032860555051224),(775,1117015317564457119),(776,16913473660),(794,67),(795,194070111043606),(809,62129319977047),(811,73752924587181618950193358),(813,972894631594786964),(814,9076770979992178516051),(817,16980517069),(820,927853684095934598),(825,136349240836228),(826,136349710721158),(831,105014904504479),(835,29319919527918515348176916),(838,11363649245956354228265),(839,1657386792662081584),(846,1540287703718486098),(847,210015110283326),(849,463926290983329833),(850,1098995421160833110),(851,210013029818430),(853,108313439240333),(854,62128246087688),(855,3383607),(856,3416445),(857,1589839396126556220),(858,169328817643556),(859,4612172460519766794272),(861,1544791301735039014),(862,188572552904726),(864,3449161),(866,3383679),(868,1013428126947205273),(871,2941271),(872,25636356155),(873,3416405),(874,1153054010859258061),(878,67077121941551),(882,210015110414398),(883,4612194985664729186352),(885,16980549716),(887,1117016417612955807),(889,1139529467276443796),(890,3416373),(892,1612350795918532649),(893,1396172512890789910),(894,9076784491345179041942),(895,463918593730748438),(896,3514709),(898,7969682573058819367045),(900,3383655),(901,210014103388219),(902,7305586271207541497895),(903,37783101313559911507533872),(905,3579091739247529984008),(906,67707742001203571594543246),(909,1153054008509866045),(911,549490835746865190),(918,3023159),(919,170428463489062),(921,120409141010580),(923,14020088513050473570349),(924,139104865665236),(926,1531292599561445461),(932,103365704056977),(933,1067476821644869837),(935,1153054008510218385),(936,1153045214363582623),(940,1860043277261791273),(942,9445746394417134698655),(946,9445872513900143747260),(947,1540298698834763798),(954,1080947483116707881),(958,1153060609002553489),(961,14942340134597927993410),(962,14610298741271156064322),(966,986391683158671500),(969,194072191680574),(972,1117012568382750917),(973,4612194984565821636688),(975,1914091971422060592),(984,226504764604424),(986,1585329197751697495),(996,8301967182757513912470),(997,1139548160517644476),(1000,9076770979996205965462),(1001,1396172513494868009),(1002,1855516035382657044),(1005,1873523836016951304),(1007,139102651064473),(1018,1085480221950484616),(1022,463926290513526825),(1030,1860047126156558374),(1034,1585320401323090000),(1040,1333156202632519688),(1043,17248190604),(1045,1720442134777831503),(1046,188023401308247),(1048,1585329197751713884),(1058,4575269945379467411500),(1063,59847953106113079178043527),(1064,14610298719827592028177),(1069,14610330271413866733609),(1070,119688268305299409180672066),(1077,9334836216703308955793),(1085,12101573072439082024965),(1097,9445849990953130721439),(1100,74961592098329422049042582),(1101,228706606628926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2540741,get4 s2540741 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2540741 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x27c0b8822910d5 0x6fc000804b0c52 0x944090821b0d32 0x1a6c32a800b0032) (w 0xb402780170d22 0x5e34d807f0d16 0xc4410f84cb03bd 0x13e04e86548097)) (q (w 0x1a44016804b0d26 0x1a9418d84a30492 0x19f417e83530162 0xc8c345801706da) (w 0x14040dc40178032 0x48425e404b8696 0x128c10486910d1a 0x66c352865b0492))) (q (q (w 0x1a6c19182fd0162 0xd2c0df802d0bee 0x6400b804b0d32 0xce4026865480ff) (w 0x78c1ba822104ea 0x18d4349843b00c2 0xd2c2fb869b0d2a 0x19d404f807f0cfa)) (q (w 0x12c34c80af018a 0xb60168019002e 0xb413b86c90ca9 0xb600c8675002e) (w 0x1b241d180430a59 0xb41a586550716 0x2e2016c019002e 0x10e32a800b0696)))) (q (q (q (w 0x7cc00c8017005a 0x9ec35340178032 0x16ec0ad851f0d8a 0x1a1c1cb846f0b8e) (w 0x8342a84019837e 0x20c0d7402d8416 0x53a026c00b036e 0x92c10c40618356)) (q (w 0xc3c18984cd05ea 0x203203fc6d30d62 0x2c0ae408188e6 0x22e005867e8107) (w 0x91a055c00b0421 0x2c18240ad8016 0x2e60058104816f 0x107a062c00b10d5))) (q (q (w 0x2c06640f18016 0x3d60058254819b 0x54a082c00b036d 0x2c11741138016) (w 0x516005818c8277 0x123a0a5c00b0811 0x2c03d41538016 0x4dc2a2868e8017)) (q (w 0x1bf432b407b8876 0xe5a0aec2fd0fa2 0x1cb4119416f832a 0x6541cd41738866) (w 0x2d605a86488303 0x54380860708ad 0x5641bc85630be6 0x6fc21d801903aa))))) (q (q (q (q (w 0x16c0d4807a82b3 0x86c06d817080f7 0x61c0558578830f 0x1ec314860100ee) (w 0xdd4085810701d2 0x5c0f1816f0442 0x2d4324843b05b2 0x1a4c1ab86990d16)) (q (w 0xde414a8014816b 0x6413d81c30026 0x19f404f867501ca 0x13243ef85ff039e) (w 0xb6434a8671002e 0x78c1108173037e 0x192403d86290876 0x4340c040138d32))) (q (q (w 0x5542a985370f06 0x1a6c25c81bb084e 0x5cc03d82230026 0x5c05a81bf03c6) (w 0x1a2c16c86950ce2 0xd5c34986990876 0xcc33a40138caa 0x13a200ac695013e)) (q (w 0xba019c82b03de 0x183c2cc8485091a 0x17fc08984230eca 0xbe27b821b0cc6) (w 0x74401680550455 0x1ac403f850709a2 0xb62b4856d0da6 0x83c05280810b05)))) (q (q (q (w 0x16c27187830496 0xa74076405585b6 0x16c16d80550e26 0x183c44c40558972) (w 0x6f43fa807900ff 0x143c2f180550c52 0x1f4c11082230aa6 0x109c01986dd005a)) (q (w 0x1a44017869b0972 0x37409b81bf01ca 0x115434a8671002e 0x192406483470cfa) (w 0x1e632a83570d26 0x1072040c2a90ca9 0xdd430786b7052a 0x178c02a810d026a))) (q (q (w 0x5542a9850f0a6e 0xb43e982210446 0x12e421386dd0066 0x5c064802f0d36) (w 0x4dc22a86950ce2 0x20433e80e50d22 0x1e41ab8693037e 0x1a2c00986550c92)) (q (w 0x1e603380f48027 0x1954064838b0269 0x1a6421d81e30442 0x1924009834b0096) (w 0x1822009c69306ae 0x27c33a830f05e2 0x1400e872e8097 0x171c2de85210da6)))))) (q (q (q (q (q (w 0x7616c803b073e 0x27c00a837f0031 0x92c13840158d2a 0x14dc29a854f0afa) (w 0x77427485f9021a 0x16142de85f30c3a 0x166201dc2d90a86 0xf341a0842d04e6)) (q (w 0xdd408d824905e2 0x640eb8313061e 0x19f42558695002e 0x13240df8649068e) (w 0x20624e80130766 0x16742e181dd0071 0x15b42b785070b12 0x1b4c0408039800a))) (q (q (w 0x19c424e803b0dea 0x7416c801307a2 0x1a5432483470cfa 0x12040c323002e) (w 0x1a440e582150ad2 0x19f400b83230102 0xfa040c649068e 0x17c42fa851d0d82)) (q (w 0xe5c271868f0bf6 0x77201fc1a905b2 0x170428e86c10b3a 0x18a401f85c70b7e) (w 0x540508171007f 0x5c37a86d304f6 0x12ac1e886950ce2 0xd1c33e82d90026)))) (q (q (q (w 0x13240b981bf0c92 0x17fc04082210436 0x18a200ac49d0d32 0x16142f981dd030e) (w 0x192424e80150a86 0x1a642ff80810442 0x18a404f81ce802b 0x543488001042a)) (q (w 0x1a642ff80810442 0x5632483470cfa 0x180a040c79303e9 0x1b4c35882a506e2) (w 0x9941038602814b 0x120424d83410416 0x15a42c2803b000a 0xdd41bf8379014a))) (q (q (w 0x5cc191801d0102 0x2060df84b9084e 0xbd43c1805703e9 0x1b4c358859106e2) (w 0x1e0a052c4b9037e 0x13a40fa82710496 0x45c05285850b7a 0x5542a985550afe)) (q (w 0x109c34880810446 0x5434d84b909e2 0x5c19181bf02e6 0x12ac1e886950ce2) (w 0x19f434c82d90026 0x3243458649068e 0x561ab86490caa 0xc3a027c04f0025))))) (q (q (q (q (w 0x4f401c80190cba 0xc8c36981cb0d22 0x12ac34a8671002e 0x132406482d90026) (w 0x4f401d40198c92 0x15a400282150d22 0x5c191801d0032 0x4c1e886950ce2)) (q (w 0x2840e7803e8033 0x9ec0258691027a 0x5c37a86d30396 0x12ac1e886950ce2) (w 0x132406481bf0026 0x64110864902e6 0x8c06640198d32 0x642de839706ea))) (q (q (w 0xb6400980170436 0x6632480c90d32 0x154c2aa81170149 0x1ac40b482a502e6) (w 0xf4434a8671002e 0x4c2558179037e 0x9942248628803b 0x33419c80af0e0a)) (q (w 0x16142de81f506ea 0x4c00c869b003a 0x195432480c90d32 0x54345804f0cfa) (w 0x32c314401586ae 0x166434882e30242 0x5c33185ff005e 0x6632480c90026)))) (q (q (q (w 0x18940a481830dc9 0x15b4290837f0a0e 0x75c00880050e3e 0x133420583c90236) (w 0x1ac40b184d1054a 0x12e40df84270dea 0x1cbc11386e4800b 0xecc00285690c3a)) (q (w 0x1622a83d107d6 0x3b2008c0c900fd 0x4414a81e70f06 0x88411282230aa6) (w 0x6b43488213000a 0x19c4191805b05b6 0x1a2c00984ab0d2a 0x19f4324801508aa))) (q (q (w 0x12e41ab81bf084e 0x1e32002c0170d36 0x22c04c80650cea 0x1664008830302a6) (w 0x3743fa40118c1e 0x7617181bd0022 0x74002c0050c51 0x19241a3867d0032)) (q (w 0x541ab868b0026 0x1f7c00c867c803b 0x2ac07f40198c92 0x1740d980890cea) (w 0x2dc3fa82e900ce 0xb8c0de843f0022 0x6404e80050192 0xd5c3458013003a))))))) (q (q (q (q (q (q (w 0x1632a8649002a 0x192400280430025 0x1512008c243000b 0x4e0f581a30266) (w 0x21142b0859d02c9 0x78c0b9822304f6 0x10ec16c81bf02b2 0x19042648643042a)) (q (w 0xb641988639001e 0x1c2c42d4015801e 0x7e411c81190442 0x16fc0cf86c50d82) (w 0xb641cf859f0b76 0x18fa00cc43b0c86 0x13cc072862b02da 0xd2424a800f0c82))) (q (q (w 0x167a00ec3450c72 0x180c0d180130abe 0x14dc16c849b0416 0x10ec32183310a9e) (w 0xde425c80330376 0xb64053879b082a 0x4e42c540138c82 0x4c08c826d03f2)) (q (w 0x4e05381bb0f0a 0x190421d801d0c96 0x3c16c83310c86 0x18f432383450c72) (w 0x1400b80110692 0x8e0a1860c803b 0x2ec1b081150df5 0x18ac063815d0722)))) (q (q (q (w 0x13cc09581370852 0x191c21d84a90932 0x12a4011800f0c82 0x59a011c499001e) (w 0x154c04787830176 0x78c3158223019e 0x18d4254813702e6 0x19040dd843b0c86)) (q (w 0x1e6c20a82d9001e 0x191c16c800f0c82 0x1352011c0230c96 0x1424125819f023a) (w 0x14ec144823902aa 0xde411082230a6e 0x5bc0f1810d06fe 0x86c00c807b02e6))) (q (q (w 0x5405080a309e6 0x190432186350876 0x18e432382d9001e 0x10ec00940158046) (w 0xb6432086430c6a 0x8c31c80150c96 0x3c00b80110c8e 0x15b2009c01d000a)) (q (w 0x2ec3ba86fb0f3e 0x1d7409a82cf00ea 0x78c110862b0716 0x10ec31e809709fe) (w 0x7400786410c8e 0x7cc00280110026 0x10c43254013800a 0x7a401e4015800a))))) (q (q (q (q (w 0xff435184b90416 0x9e400a863f0622 0x4c00283f308aa 0x39431c40158022) (w 0x5400cc2790c7e 0x4c00283f30022 0x179c02a8626802b 0x82c2a985550e9e)) (q (w 0x7632184550412 0xd428e805500c1 0x28405186170bce 0x126c26885530aaa) (w 0x1f4c37d801d0446 0x1b74019813b005a 0x192c25c862b084e 0x190431c813702fe))) (q (q (w 0x3c19183b50c86 0x6fc27e812b08aa 0x13f409580190c6a 0x4c0088017002a) (w 0x13f41474015800a 0x5e1f980190c7a 0x18e420182b30c7d 0x5400b812b0c7a)) (q (w 0x44009800509fa 0x624236871e8023 0x140f980108027 0xd9c1b78336800b) (w 0xc82008c4b906fa 0xb7c1d3401588fa 0x137c1dc40178516 0x1c5416380488033)))) (q (q (q (w 0x105c3688462803b 0x1f5426f86c5039a 0xdf40df811d023e 0x69c14d81b48047) (w 0x8f402c81510bd6 0xee436887b505ae 0x16242ce85c303ca 0x1abc26f86c50a0e)) (q (w 0x7642ad85610ac6 0xdf40df82670046 0x147c01181d8805b 0xdf4016832f0b62) (w 0x30c09f884e8047 0x86c0e483c7018a 0x160c2f881dd0c52 0x21ea016c09f0a82))) (q (q (w 0x167416b823d00b2 0x5ec35a85610b12 0x7941dc84170da2 0xb435784df0d8a) (w 0x1ce4132826704d6 0x1bfc34981c70dd6 0x1924011837d037e 0x1a5400286810d36)) (q (w 0x35c18d402f8ce2 0x8842b8801d0492 0x137c35e8589005a 0x1ce4017832f0b5a) (w 0x1bfc34981c70dd6 0x8c04f837d037e 0x1a0434d83950c92 0x8e3388695000a)))))) (q (q (q (q (q (w 0x96c29381990ab5 0x1a641be80230d22 0x1a040df86ff0d26 0x8e32a8357000a) (w 0x12b2016c00502c1 0x8a017c1bf026e 0x1342011c69b005a 0x16ec35884df0ece)) (q (w 0x1282016c8310b7a 0x74a019c737067e 0x99c35685cd028e 0xdbc01981b50882) (w 0x12e42dc802d0976 0x1d22016c2d906fa 0x19c40164035845a 0x1a6400286810d2a))) (q (q (w 0x872016c3570046 0x156c2dd84cf0532 0xdbc21340398c16 0xcbc15881f1070a) (w 0xe426f81ed056e 0x12e42dc82250446 0xdf422a8671037e 0x1434081bf0dfe)) (q (w 0x8e0118357005a 0x15ec2058257098d 0x9c12f85050246 0x10bc03740278036) (w 0x714101402d885a 0x131c0af8585053e 0x3e412486ab0bd6 0x1a44013802d0f96)))) (q (q (q (w 0x19c4314805b0002 0x71c37580bf017a 0x38407d835702e6 0x1a0401180b101ee) (w 0x1439c821b0c92 0xd74062403b8d36 0x7140878150807b 0x171c2de85210a3a)) (q (w 0xec02d81a90f6a 0x2f434a86710c52 0x3dc0708357017e 0x192434080230162) (w 0x1a6c00287390436 0x314114835c8077 0xe54058803b009a 0x192401186550176))) (q (q (w 0x1a64002869b0e72 0x17402f80ac807f 0x36418e83010076 0x1ce4324803f01ba) (w 0x1a040e3869b0dd6 0x4a01dc699000a 0x4e0df8269026e 0x1434d80f10e71)) (q (w 0x187201dc6550076 0x14cc34f8093038a 0xfe14481b50c06 0x1ab401f84130e1d) (w 0xdf425d805b0352 0x164356404385b2 0xdbc29b803f0a12 0x2f41ce8815021a))))) (q (q (q (q (w 0x1261be82d9017e 0x15c358836f09a1 0xcc02180490b7a 0xdf425c81730976) (w 0x1a54338869905b2 0x1a0401d802306ae 0x1d643d84043800a 0x12616d805b04d2)) (q (w 0x16442f6861d0259 0x99c19282410aae 0x133c36881e68097 0x1ac4362815b0546) (w 0x16342c285830a3e 0x12e40df804b050a 0x162420c803e809f 0x15742b081a50342))) (q (q (w 0x12ec02d804f0a4e 0xfe1be804905b6 0x47c11281f103a5 0x164c09783f90e3e) (w 0x1a5433882ab0896 0x1a041be8455037e 0x13e34984b9000a 0x128c12f8489008d)) (q (w 0x19c41b7803e808f 0x1434084550d2a 0xfc3598814807f 0x12e4002868105b6) (w 0x156c362812c807f 0x12c2ab85270bda 0x40a025c1bf04ce 0x5d40fd824d00e6)))) (q (q (q (w 0x2ec00e804f008e 0x192405883950caa 0x11541be84b90096 0x19f425186710d2a) (w 0xecc0028681030a 0x22a023c69307d6 0x106c0bb4035806a 0x162430b86d1099e)) (q (w 0x158428f86c502b6 0x11c34885270ab6 0x115434a86710096 0x12e4002868106fa) (w 0x1b741118038808f 0xdf40df87590026 0xd402340138972 0xd9c1b780b1012a))) (q (q (w 0x61433e86550176 0x1154009803f0c52 0xe600286810c92 0x1b1435a86d1021d) (w 0x185c30585210a3e 0xdf425c803909a2 0x2fc05e86950ce2 0xd5c02180050d02)) (q (w 0x2112011c03b0046 0xe62ce82230182 0x31201dc5ad0d7a 0x1f40288629027e) (w 0xa7c0fd8599098e 0x3741248029054e 0x99c379831f06e6 0xcac19782f104ca)))))))) (q (q (q (q (q (q (q (w 0x10d407d803b056e 0x1a5433880b10e66 0x19f41be80230412 0xc0b982d90caa) (w 0x1bac34c86530d26 0x1a0432481850d36 0xe431b403b800a 0x30a01cc37d0b82)) (q (w 0xec06b80d5077a 0x82434a80390f6a 0x19540c2867d0046 0x5cc16c80050d02) (w 0xe632480030d32 0x112008c4cb0021 0x1ed407685bb0032 0x67c2e686e70022))) (q (q (w 0x16e428182210472 0x132425c820b041a 0x82434a86710072 0x1a041ca837d0046) (w 0xc34c82d9000a 0x9c31440198c92 0x1bac33e86710392 0x92407c40278d22)) (q (w 0x16c0d487cb07b6 0x18a201cc629005a 0x3ec0e480270002 0x824324867d0162) (w 0x1f438640278046 0x93406e801d0e3e 0x3e400a823103ee 0x1f2c26d826f096e)))) (q (q (q (w 0x4348802d0072 0x2ec0df837d0c52 0x7ec05880fb0e66 0x2f405f869b004e) (w 0x1a640b984350032 0xe5400186550d2a 0x61433e80230412 0x600286810c92)) (q (w 0x13401a805d0079 0x10d401381fb0002 0x19f401182090162 0x1a641ca8655030a) (w 0x2fc05e80bb0006 0x1434086490032 0x7841e140018d36 0x1c4c0a6854b049e))) (q (q (w 0x154c09283cf00b2 0x167436880c10aaa 0x148428e86c50d82 0x171c2dd85bf0b82) (w 0x5cc16c837d0f6a 0x101200ac0bf017a 0x83426580110882 0x6400a80010416)) (q (w 0x1a54338869905b2 0xc00286810046 0x3c433e40018c92 0x143408655030a) (w 0x30c00540118002 0xe4c036859900d6 0x19c411081b50556 0xa0200ac0fb0d2a))))) (q (q (q (q (w 0x75c13382d10042 0x1b043018059023e 0x187c09881290a3e 0x1a7c38f80bd0c4a) (w 0xd9c1b780150b72 0x6fc1be86950ce2 0x1ccc106820b0972 0x19f410486490162)) (q (w 0x1a041ca8655030a 0x10640964015800a 0x16ec2df86c50d82 0x146c02d82db102a) (w 0xe141cc401986fa 0x14e400c810d00e2 0x8942aa85530bde 0xdf434a851b0b72))) (q (q (w 0x7bc09640198972 0xdf416d8049102a 0x1740c78082803b 0x74314803500ca) (w 0x17bc1e7801b03f6 0x1a5433885550aa6 0x61433e80b1072a 0x15ac219401d8d02)) (q (w 0x22c00540218316 0xaac1c9806d0017 0x3ec07b80e9003a 0x2c43998395086a) (w 0x6c34081850cfa 0x19c434a8553079e 0x2ec05e80bf0042 0x82c10680150032)))) (q (q (q (w 0x1154008869b0972 0x192400186550002 0x1434080230412 0x53c09881248003) (w 0xe02d81a902a2 0x1e62008c05f060d 0x563a883ab0a62 0x1aaa00cc0eb0171)) (q (w 0x1b407d84350296 0x8c411a82c10cb6 0xd440cd80b1002a 0x6d4088889a8037) (w 0x16c16e86ad0066 0xae41df82f30972 0x41200ec09106d2 0x74314804100e6))) (q (q (w 0xdd43778387052a 0x1a6c32a86950ce2 0xbcc1ac8699006e 0x1a04000868b037e) (w 0x2082010c357000a 0x8dc088817d0a86 0x1d2c1d286ad0b0e 0x1664077805b0352)) (q (w 0x1694083807d0c52 0xefc25c810b01fa 0x6fc17983590d2a 0x84005821701b6) (w 0x195405780d90cea 0x1a641ab80370d36 0x1a2c32480050d02 0x8c41d240238002)))))) (q (q (q (q (q (w 0x19d406d80210046 0x4345864901b2 0x46c08887da8043 0x6a401886ad0b0e) (w 0x19a4314806b00b6 0x20c3e4807704ba 0x1694083810b01d2 0xd6432a84b90016)) (q (w 0x1434081bf05e6 0x1a6c34a83bf0d22 0x1a64000868b006e 0x1e4314402386ae) (w 0x1bbc1d08295003a 0x195434a867106ea 0xbcc1ac80370d36 0x1a04000868b037e))) (q (q (w 0x19ca00ec357000a 0x8c073821700d2 0x37c00e8655020e 0x7a011c6990c92) (w 0x15a42c2861d0402 0xb7435685870222 0xefc25c805b0352 0x6fc179825306b2)) (q (w 0x7c3a48628803f 0x884116808b02be 0x1a6c32a86950046 0xd5c000868b006e) (w 0x8400286810d32 0x8fc00140238cfa 0x16a42f9822308b6 0x44400f85690a86)))) (q (q (q (w 0x6a416e85870066 0xbcc1ac83bf0972 0x2a2001c6ad037e 0x44073833b0dde) (w 0x1a5402980030c52 0x1954000868b0c92 0x14340869906ae 0xe02d80028023)) (q (w 0x85c036807d010a 0x8c00e80070016 0x19f4010801101be 0x195432486950036) (w 0x434580370d36 0x14340869906ae 0xe940148826800f 0x49c05986ef0336))) (q (q (w 0x4345864906a2 0x54c08480aa8017 0x21c19d80f30dde 0x18a4057805f00c6) (w 0x30c005867d0006 0xd5c34086950caa 0xdc34d8649000a 0x1c34c80010d16)) (q (w 0xeac00682a08007 0x9428082450b92 0x1a2c1a882fb0162 0xaa003c6490002) (w 0x542cc800904c6 0xd4428082450b92 0x1400380b10336 0x1924000868b0006))))) (q (q (q (q (w 0x1bbc00c8598800f 0x154410482968013 0xa8c11082230472 0x16c4290851f03ca) (w 0x6fc0cb832b0262 0x1892005c1c705e6 0xfac27686930aee 0x1094233846b0872)) (q (w 0x434582e506ae 0x1c0439e8092801b 0x1a342ad85630a22 0x12e4111800d0d22) (w 0xdd400583f90a5e 0xd640e385010aca 0xbcc12986710d2a 0x1a2c1ab80050d02))) (q (q (w 0x1502008c1bf0002 0xfac0a786930b6a 0x119c23581e10872 0x143408425001a) (w 0x434582e506ae 0x342ae8690801b 0x16c25c801110a2 0x15941ba800b07f2)) (q (w 0x1a541ac81c70a02 0x1a0417982530ce2 0x43458357000a 0x40411c400b837e) (w 0x15940058209011a 0x140400b81450012 0x8ea005c0010d16 0x166c35d830d105a)))) (q (q (q (w 0x18a2006c26905e6 0x5c005800901a2 0x1a2c28080dd01b6 0x224c06b86490002) (w 0xc32486550a02 0x1c33e80010d16 0xe0f986388003 0x2003c2430001)) (q (w 0x194c0e0400984f2 0x1400084c10012 0x1842004c0010136 0x260008009006e) (w 0x6d42b385f1080d 0xe0c38481a70446 0x1be4156853d0702 0x12e421d81410dba))) (q (q (w 0x18aa005c269026e 0x18d4005401183e6 0x2e0ed82790bc2 0x2a001c0030001) (w 0x1c0048001000a 0xa42004c0010136 0x2e1a783a50daa 0x5ac11182250355)) (q (w 0x12418880d30ffa 0x178400484550d46 0x76c1be800104f2 0x4ec3be4015800a) (w 0x5e1f984fd001e 0x1844009813b0e35 0xfcc0248627002e 0x3c27e8015051a))))))) (q (q (q (w 0xdf413c800908aa 0x7cc00281db0002 0x1c00080110002 0x13ec00580108027) (w 0x4c0e080090002 0x1b3c07140038006 0x261c184450d3a 0x88c11284270aa5)) (q (w 0x12e4004885d001a 0x4dc2f081c7001e 0xbc05e83cf07f2 0x94c000827904d2) (w 0xbcc0df83590c6a 0x1c00281db0006 0x1922000c00103e6 0x41db800102ae))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h27 h28 h36 h44 h52 h58 h59 h63 h64 h78 h80 h92 h96 h100 h110 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2540741 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1481 85),(R u37 (R u21 Z2719 21) 37),Z3840⟩,⟨Z376,(R (R u36 Z1840 36) u44 44),(R u121 Z2933 121),(R Z4130 u60 60)⟩,⟨Z766,(R u121 Z2100 121),(R u96 Z3310 96),Z766⟩,⟨(R u21 Z1131 21),(R u63 Z2394 63),Z3651,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z44 1),Z1553,Z2778,Z3884⟩,⟨Z469,(R u101 Z1932 101),(R u121 Z2979 121),Z469⟩,⟨Z898,(R Z2169 u110 110),Z3341,Z898⟩,⟨Z1188,Z2466,Z3712,Z1188⟩⟩,⟨⟨(R u65 Z115 65),(R u37 (R u1 Z1678 1) 37),(R u63 Z2814 63),(R Z3933 u12 12)⟩,⟨(R (R Z534 u12 12) u15 15),(R u101 Z1988 101),(R u63 (R u57 Z3118 57) 63),(R (R Z534 u12 12) u15 15)⟩,⟨(R Z983 u91 91),Z2222,Z3508,(R Z983 u91 91)⟩,⟨(R u57 Z1242 57),Z2579,Z3761,(R u57 Z1242 57)⟩⟩,⟨⟨Z247,(R Z1760 u100 100),Z2889,Z4008⟩,⟨Z618,Z2046,(R u63 Z3226 63),Z618⟩,⟨(R u21 Z1077 21),(R u101 Z2322 101),Z3568,(R u21 Z1077 21)⟩,⟨(R u27 Z1358 27),Z2641,Z3792,(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1500,(R u101 (R u85 Z2746 85) 101),Z3868⟩,⟨(R Z403 u80 80),(R u37 (R Z1888 u5 5) 37),(R u121 Z2937 121),Z4137⟩,⟨(R Z774 u80 80),Z2117,Z3319,(R Z774 u80 80)⟩,⟨(R u21 Z1143 21),Z2413,Z3656,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1587 96),Z2793,(R Z3915 u60 60)⟩,⟨(R u78 Z486 78),(R u101 Z1941 101),(R u121 Z3028 121),(R u78 Z486 78)⟩,⟨Z929,(R (R Z2191 u44 44) u59 59),Z3415,Z929⟩,⟨Z1201,(R Z2486 u80 80),Z3718,Z1201⟩⟩,⟨⟨(R u65 Z127 65),Z1712,Z2829,(R (R Z3937 u12 12) u60 60)⟩,⟨Z545,(R u101 Z1998 101),Z3158,Z545⟩,⟨(R Z1010 u28 28),Z2255,Z3514,(R Z1010 u28 28)⟩,⟨(R Z1282 u91 91),Z2590,Z3769,(R Z1282 u91 91)⟩⟩,⟨⟨(R u78 Z290 78),(R u36 Z1773 36),Z2910,(R Z4047 u60 60)⟩,⟨(R u78 Z647 78),Z2053,(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u78 Z647 78)⟩,⟨(R u21 Z1083 21),Z2335,Z3574,(R u21 Z1083 21)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z2645,Z3820,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 (R u78 Z1529 78) 96),Z2766,Z3876⟩,⟨(R u1 Z411 1),(R u101 Z1898 101),(R u121 Z2943 121),(R Z4145 u60 60)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2141 u44 44) u58 58),Z3325,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1158 85),Z2426,Z3663,(R u85 Z1158 85)⟩⟩,⟨⟨Z87,(R u96 (R u92 Z1639 92) 96),Z2799,(R Z3922 u12 12)⟩,⟨(R u78 Z498 78),(R u37 Z1970 37),(R u92 Z3097 92),(R u78 Z498 78)⟩,⟨(R u27 Z941 27),Z2201,Z3447,(R u27 Z941 27)⟩,⟨(R u96 Z1217 96),Z2511,Z3724,(R u96 Z1217 96)⟩⟩,⟨⟨Z139,(R u36 Z1726 36),(R Z2856 u127 127),(R Z3973 u15 15)⟩,⟨(R Z562 u91 91),(R u36 Z2016 36),(R (R Z3181 u58 58) u64 64),(R Z562 u91 91)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2262,Z3521,(R (R Z1015 u28 28) u52 52)⟩,⟨Z1305,Z2594,Z3776,Z1305⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1791,(R u57 Z2925 57),(R Z4097 u60 60)⟩,⟨(R u78 Z705 78),Z2064,Z3302,(R u78 Z705 78)⟩,⟨(R u85 Z1107 85),Z2346,Z3579,(R u85 Z1107 85)⟩,⟨(R u96 (R u92 Z1438 92) 96),Z2678,Z3826,(R u96 (R u92 Z1438 92) 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1541 96),Z2770,Z3880⟩,⟨(R u65 Z449 65),(R u37 Z1908 37),(R u121 Z2975 121),(R Z4162 u60 60)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2164 u110 110),Z3333,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1168 85),(R (R Z2458 u44 44) u64 64),Z3680,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 (R Z1656 u80 80) 96),Z2806,(R Z3929 u12 12)⟩,⟨Z509,Z1983,(R u63 (R u57 Z3106 57) 63),Z509⟩,⟨Z946,Z2218,Z3473,Z946⟩,⟨(R u96 Z1223 96),(R (R Z2562 u52 52) u58 58),Z3756,(R u96 Z1223 96)⟩⟩,⟨⟨(R u36 Z157 36),Z1755,(R (R Z2881 u52 52) u64 64),Z3992⟩,⟨(R u92 Z605 92),(R u36 Z2028 36),(R Z3207 u110 110),(R u92 Z605 92)⟩,⟨(R u85 Z1062 85),(R Z2271 u100 100),Z3545,(R u85 Z1062 85)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2619 u52 52) u59 59),Z3784,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z335,(R Z1813 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4117⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R u57 Z2076 57),(R u96 Z3306 96),(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨(R u85 Z1111 85),(R u63 Z2385 63),Z3613,(R u85 Z1111 85)⟩,⟨(R u21 Z1452 21),(R Z2698 u100 100),Z3830,(R u21 Z1452 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1490 85),(R u37 (R u21 Z2720 21) 37),Z3854⟩,⟨Z382,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2934 121),Z4133⟩,⟨(R Z771 u80 80),(R u121 Z2102 121),(R Z3311 u127 127),(R Z771 u80 80)⟩,⟨(R u21 Z1133 21),(R u63 Z2399 63),Z3652,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z62 65),(R u63 (R u27 Z1566 27) 63),Z2790,Z3885⟩,⟨Z479,(R u101 Z1934 101),(R u121 Z2980 121),Z479⟩,⟨Z899,Z2170,Z3384,Z899⟩,⟨Z1189,(R (R Z2483 u80 80) u110 110),Z3713,Z1189⟩⟩,⟨⟨(R u65 Z116 65),(R u101 (R u65 Z1692 65) 101),(R u63 Z2815 63),(R Z3934 u12 12)⟩,⟨Z539,(R u101 Z1995 101),(R u121 Z3137 121),Z539⟩,⟨Z989,Z2250,Z3509,Z989⟩,⟨(R u57 Z1245 57),Z2586,Z3762,(R u57 Z1245 57)⟩⟩,⟨⟨(R u78 Z284 78),(R Z1761 u100 100),Z2898,(R Z4011 u60 60)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z2047,(R u63 Z3231 63),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1078 21),(R Z2325 u110 110),Z3569,(R u21 Z1078 21)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2642,Z3810,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1507,Z2753,Z3873⟩,⟨(R Z404 u80 80),(R u101 Z1889 101),(R u121 Z2939 121),(R Z4138 u60 60)⟩,⟨(R Z775 u80 80),Z2135,Z3321,(R Z775 u80 80)⟩,⟨(R u21 Z1144 21),Z2415,Z3658,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1605 u91 91) u127 127),Z2794,(R (R Z3919 u12 12) u15 15)⟩,⟨Z489,Z1958,(R u121 Z3039 121),Z489⟩,⟨Z930,(R (R Z2193 u44 44) u59 59),Z3424,Z930⟩,⟨(R Z1206 u32 32),(R (R Z2487 u80 80) u110 110),Z3719,(R Z1206 u32 32)⟩⟩,⟨⟨(R u65 Z128 65),(R u36 Z1723 36),Z2838,(R Z3938 u12 12)⟩,⟨Z547,(R u101 Z2000 101),Z3178,Z547⟩,⟨(R (R Z1011 u28 28) u52 52),Z2256,Z3515,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1288,Z2591,Z3773,Z1288⟩⟩,⟨⟨(R u78 Z291 78),(R u36 Z1774 36),Z2911,Z4086⟩,⟨(R u78 Z648 78),(R Z2058 u100 100),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u78 Z648 78)⟩,⟨(R u21 Z1085 21),Z2340,Z3575,(R u21 Z1085 21)⟩,⟨(R u96 (R u92 Z1432 92) 96),Z2674,Z3823,(R u96 (R u92 Z1432 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u78 Z1536 78),Z2767,Z3877⟩,⟨(R u1 Z417 1),(R u101 (R Z1904 u69 69) 101),(R u121 Z2945 121),(R Z4151 u60 60)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2143 u44 44) u58 58),Z3327,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1159 85),(R Z2429 u127 127),Z3665,(R u85 Z1159 85)⟩⟩,⟨⟨Z88,(R u96 (R u92 Z1643 92) 96),Z2802,(R Z3923 u12 12)⟩,⟨Z500,(R u37 Z1971 37),(R u92 Z3098 92),Z500⟩,⟨Z943,Z2205,Z3449,Z943⟩,⟨Z1218,(R u121 Z2516 121),Z3735,Z1218⟩⟩,⟨⟨Z141,(R u36 Z1727 36),(R Z2858 u127 127),(R Z3974 u15 15)⟩,⟨(R Z564 u91 91),(R u36 Z2017 36),(R (R Z3184 u58 58) u64 64),(R Z564 u91 91)⟩,⟨(R u92 Z1020 92),Z2265,Z3524,(R u92 Z1020 92)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z2615 u52 52) u59 59),Z3778,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z331,Z1808,(R u57 Z2926 57),(R Z4098 u60 60)⟩,⟨(R (R u78 Z718 78) u80 80),(R u57 Z2067 57),(R u96 Z3303 96),(R (R u78 Z718 78) u80 80)⟩,⟨(R u85 Z1108 85),(R Z2354 u14 14),Z3589,(R u85 Z1108 85)⟩,⟨(R u96 (R u92 Z1439 92) 96),Z2684,Z3827,(R u96 (R u92 Z1439 92) 96)⟩⟩⟩,⟨⟨⟨Z35,(R u96 (R u78 Z1542 78) 96),Z2771,Z3881⟩,⟨(R u65 Z450 65),(R u37 Z1910 37),(R u121 Z2976 121),(R Z4165 u60 60)⟩,⟨Z883,(R Z2165 u110 110),Z3335,Z883⟩,⟨(R u85 Z1169 85),(R Z2459 u64 64),Z3707,(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u37 (R u1 Z1666 1) 37),(R u63 Z2811 63),(R Z3930 u12 12)⟩,⟨Z512,(R u101 Z1985 101),(R u57 Z3111 57),Z512⟩,⟨(R u27 Z954 27),Z2219,Z3475,(R u27 Z954 27)⟩,⟨(R u96 Z1226 96),(R (R Z2563 u52 52) u58 58),Z3758,(R u96 Z1226 96)⟩⟩,⟨⟨(R u36 Z160 36),Z1756,(R (R Z2884 u52 52) u64 64),Z4000⟩,⟨(R u92 Z607 92),(R u36 Z2029 36),(R Z3208 u110 110),(R u92 Z607 92)⟩,⟨(R u85 Z1066 85),Z2299,Z3563,(R u85 Z1066 85)⟩,⟨(R u92 Z1325 92),Z2630,Z3787,(R u92 Z1325 92)⟩⟩,⟨⟨Z343,(R Z1814 u100 100),(R u121 Z2930 121),Z4120⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R u57 Z2080 57),Z3307,(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨(R u85 Z1112 85),Z2387,Z3632,(R u85 Z1112 85)⟩,⟨(R u21 Z1456 21),(R Z2699 u100 100),Z3832,(R u21 Z1456 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1493 85),(R u101 (R u85 Z2736 85) 101),Z3861⟩,⟨(R Z400 u80 80),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2935 121),Z4134⟩,⟨(R Z772 u80 80),(R u121 Z2106 121),Z3317,(R Z772 u80 80)⟩,⟨(R u21 Z1141 21),Z2409,Z3653,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u63 (R u27 Z1571 27) 63),Z2791,Z3886⟩,⟨(R (R Z480 u12 12) u14 14),(R u101 Z1937 101),(R u121 Z2981 121),(R (R Z480 u12 12) u14 14)⟩,⟨Z906,Z2185,Z3397,Z906⟩,⟨Z1194,(R (R Z2484 u80 80) u110 110),Z3715,Z1194⟩⟩,⟨⟨(R u65 Z117 65),(R u101 (R u65 Z1698 65) 101),(R u63 Z2823 63),(R Z3935 u12 12)⟩,⟨Z542,(R u101 Z1996 101),(R u121 Z3138 121),Z542⟩,⟨Z990,Z2252,Z3510,Z990⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2588,Z3763,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u78 Z287 78),Z1765,Z2907,(R Z4012 u60 60)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z2051,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1080 21),Z2330,Z3570,(R u21 Z1080 21)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z2643,Z3816,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1518,Z2764,Z3874⟩,⟨(R Z405 u80 80),(R u101 Z1891 101),(R u121 Z2940 121),Z4139⟩,⟨(R (R (R (R Z798 u12 12) u14 14) u15 15) u32 32),(R (R Z2138 u44 44) u58 58),Z3322,(R (R (R (R Z798 u12 12) u14 14) u15 15) u32 32)⟩,⟨Z1154,Z2417,Z3660,Z1154⟩⟩,⟨⟨(R u65 Z70 65),(R u96 (R u92 Z1633 92) 96),Z2796,(R Z3920 u12 12)⟩,⟨(R u78 Z492 78),(R u37 Z1960 37),(R u92 Z3088 92),(R u78 Z492 78)⟩,⟨Z932,(R (R Z2194 u44 44) u59 59),Z3427,Z932⟩,⟨(R u96 Z1213 96),Z2488,Z3721,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z1724 36),Z2839,(R Z3963 u15 15)⟩,⟨Z551,Z2009,(R (R Z3179 u58 58) u64 64),Z551⟩,⟨(R (R Z1013 u28 28) u52 52),Z2259,Z3517,(R (R Z1013 u28 28) u52 52)⟩,⟨Z1294,Z2592,Z3774,Z1294⟩⟩,⟨⟨(R u78 Z293 78),(R u36 Z1775 36),(R u57 Z2923 57),Z4088⟩,⟨(R Z670 u69 69),(R Z2062 u100 100),(R u63 (R Z3237 u59 59) 63),(R Z670 u69 69)⟩,⟨(R u85 Z1103 85),Z2341,Z3577,(R u85 Z1103 85)⟩,⟨(R u96 (R u92 Z1433 92) 96),Z2675,Z3824,(R u96 (R u92 Z1433 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1539 96),Z2768,Z3878⟩,⟨(R u65 Z434 65),Z1905,(R u121 Z2973 121),(R Z4156 u60 60)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2145,Z3328,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1166 85),Z2435,Z3668,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u96 (R u92 Z1645 92) 96),Z2803,(R Z3926 u12 12)⟩,⟨(R u78 Z503 78),(R u37 Z1972 37),Z3099,(R u78 Z503 78)⟩,⟨(R u27 Z944 27),Z2211,Z3469,(R u27 Z944 27)⟩,⟨(R u96 Z1219 96),Z2541,Z3737,(R u96 Z1219 96)⟩⟩,⟨⟨(R u36 Z151 36),(R u36 Z1728 36),Z2859,(R (R Z3978 u15 15) u60 60)⟩,⟨(R u92 Z594 92),(R u36 Z2022 36),(R Z3205 u110 110),(R u92 Z594 92)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2268,Z3525,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z2616 u52 52) u59 59),Z3780,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z333,Z1809,(R u57 Z2927 57),Z4114⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R u57 Z2070 57),Z3304,(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R u85 Z1109 85),Z2382,Z3591,(R u85 Z1109 85)⟩,⟨(R u92 (R Z1444 u91 91) 92),Z2691,Z3828,(R u92 (R Z1444 u91 91) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u78 Z1545 78),Z2776,Z3882⟩,⟨Z455,(R u37 Z1911 37),(R u121 Z2977 121),Z455⟩,⟨Z894,(R Z2166 u110 110),Z3337,Z894⟩,⟨Z1180,(R (R Z2460 u44 44) u64 64),Z3708,Z1180⟩⟩,⟨⟨(R u1 Z103 1),(R u37 (R u1 Z1672 1) 37),Z2812,(R Z3931 u12 12)⟩,⟨(R u27 Z528 27),(R u101 Z1986 101),(R u57 Z3112 57),(R u27 Z528 27)⟩,⟨(R u27 Z956 27),Z2220,Z3488,(R u27 Z956 27)⟩,⟨(R u96 Z1228 96),(R (R Z2565 u52 52) u58 58),Z3759,(R u96 Z1228 96)⟩⟩,⟨⟨Z172,Z1757,(R (R Z2885 u52 52) u64 64),Z4002⟩,⟨(R u92 Z611 92),(R u36 Z2030 36),(R Z3209 u110 110),(R u92 Z611 92)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2317 101),Z3564,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1339,Z2636,Z3789,Z1339⟩⟩,⟨⟨Z344,(R u36 Z1822 36),(R u121 Z2931 121),(R Z4121 u60 60)⟩,⟨Z761,(R u121 Z2093 121),(R u96 Z3308 96),Z761⟩,⟨Z1128,(R u63 Z2388 63),Z3642,Z1128⟩,⟨Z1470,(R u37 (R u21 Z2710 21) 37),Z3833,Z1470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1496,(R u101 (R u85 Z2742 85) 101),Z3866⟩,⟨(R Z401 u80 80),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2936 121),Z4136⟩,⟨(R Z773 u80 80),Z2112,Z3318,(R Z773 u80 80)⟩,⟨(R u21 Z1142 21),Z2412,Z3654,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1582 96),Z2792,(R Z3895 u12 12)⟩,⟨(R (R Z481 u12 12) u14 14),(R u101 Z1938 101),(R u121 Z3027 121),(R (R Z481 u12 12) u14 14)⟩,⟨Z925,Z2188,Z3412,Z925⟩,⟨Z1195,(R (R Z2485 u80 80) u110 110),Z3716,Z1195⟩⟩,⟨⟨(R u65 Z118 65),(R u101 (R u65 Z1703 65) 101),(R u63 Z2824 63),(R Z3936 u12 12)⟩,⟨Z543,(R u101 Z1997 101),(R Z3155 u127 127),Z543⟩,⟨Z1001,Z2253,Z3512,Z1001⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2589,Z3764,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u78 Z288 78),(R u36 Z1770 36),Z2909,(R Z4031 u60 60)⟩,⟨(R u78 Z645 78),Z2052,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u78 Z645 78)⟩,⟨(R u21 Z1081 21),Z2332,Z3572,(R u21 Z1081 21)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2644,Z3817,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1524 u14 14) u32 32),Z2765,Z3875⟩,⟨(R u1 Z408 1),(R u101 Z1895 101),(R u121 Z2941 121),Z4143⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2140 u44 44) u58 58),Z3323,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1156 85),Z2421,Z3661,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 (R u92 Z1637 92) 96),Z2797,(R Z3921 u12 12)⟩,⟨(R u78 Z496 78),(R u37 Z1961 37),(R u92 Z3094 92),(R u78 Z496 78)⟩,⟨Z936,(R (R Z2195 u44 44) u59 59),Z3445,Z936⟩,⟨(R u96 Z1216 96),(R u57 Z2490 57),Z3722,(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z1725 36),Z2851,(R Z3972 u15 15)⟩,⟨Z556,Z2011,(R (R Z3180 u58 58) u64 64),Z556⟩,⟨(R (R Z1014 u28 28) u52 52),Z2261,Z3519,(R (R Z1014 u28 28) u52 52)⟩,⟨Z1296,Z2593,Z3775,Z1296⟩⟩,⟨⟨(R Z296 u69 69),Z1785,(R u57 Z2924 57),Z4089⟩,⟨(R u78 Z702 78),(R Z2063 u100 100),Z3301,(R u78 Z702 78)⟩,⟨(R u85 Z1106 85),Z2343,Z3578,(R u85 Z1106 85)⟩,⟨(R u96 (R u92 Z1437 92) 96),Z2677,Z3825,(R u96 (R u92 Z1437 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 (R u78 Z1540 78) 96),Z2769,Z3879⟩,⟨(R u65 Z443 65),(R u37 Z1906 37),(R u121 Z2974 121),(R Z4157 u60 60)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2158,Z3331,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1167 85),(R (R Z2456 u44 44) u64 64),Z3670,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u96 (R u92 Z1650 92) 96),Z2804,(R Z3927 u12 12)⟩,⟨(R u78 Z504 78),(R u37 Z1974 37),Z3105,(R u78 Z504 78)⟩,⟨(R u27 Z945 27),Z2217,Z3470,(R u27 Z945 27)⟩,⟨(R u96 Z1222 96),Z2547,Z3742,(R u96 Z1222 96)⟩⟩,⟨⟨(R u36 Z154 36),Z1737,(R (R Z2880 u52 52) u64 64),Z3982⟩,⟨(R u92 Z601 92),(R u36 Z2023 36),Z3206,(R u92 Z601 92)⟩,⟨(R u85 Z1060 85),(R Z2270 u100 100),Z3540,(R u85 Z1060 85)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2618 u52 52) u59 59),Z3783,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z334,Z1811,(R u57 Z2928 57),Z4116⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R u57 Z2074 57),(R u96 Z3305 96),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R u85 Z1110 85),Z2383,Z3598,(R u85 Z1110 85)⟩,⟨(R u21 Z1449 21),(R Z2696 u100 100),Z3829,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u78 Z1546 78),Z2777,Z3883⟩,⟨Z459,(R u37 Z1913 37),(R u121 Z2978 121),Z459⟩,⟨Z897,(R Z2168 u110 110),Z3339,Z897⟩,⟨Z1182,(R (R Z2461 u44 44) u64 64),Z3710,Z1182⟩⟩,⟨⟨(R u1 Z104 1),(R u37 (R u1 Z1677 1) 37),Z2813,(R Z3932 u12 12)⟩,⟨(R u27 Z532 27),(R u101 Z1987 101),(R u63 (R u57 Z3117 57) 63),(R u27 Z532 27)⟩,⟨Z981,Z2221,Z3491,Z981⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z2567 u52 52) u58 58),Z3760,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z178,Z1758,Z2886,Z4004⟩,⟨(R Z613 u80 80),Z2045,(R Z3210 u110 110),(R Z613 u80 80)⟩,⟨Z1076,(R u101 Z2320 101),Z3566,Z1076⟩,⟨(R u27 Z1353 27),Z2639,Z3791,(R u27 Z1353 27)⟩⟩,⟨⟨Z346,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2932 121),Z4122⟩,⟨Z765,(R u121 Z2096 121),(R u96 Z3309 96),Z765⟩,⟨(R u21 Z1130 21),(R u63 Z2390 63),Z3644,(R u21 Z1130 21)⟩,⟨(R u85 Z1475 85),(R u37 (R u21 Z2716 21) 37),Z3835,(R u85 Z1475 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
