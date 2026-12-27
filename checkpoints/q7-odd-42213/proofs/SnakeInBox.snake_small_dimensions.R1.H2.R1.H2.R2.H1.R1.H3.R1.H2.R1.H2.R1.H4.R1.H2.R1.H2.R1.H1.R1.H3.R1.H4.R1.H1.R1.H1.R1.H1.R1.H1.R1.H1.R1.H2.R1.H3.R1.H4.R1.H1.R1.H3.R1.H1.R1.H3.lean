import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s2755182 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040452263) (lf 9076798002144061571222) (lf 3195139)) (node (lf 9731956871) (lf 136352328261800) (lf 53332690051105) (lf 3244397)) (node (lf 990895282853200020) (lf 106115691421881) (lf 893035) (lf 126455917625396)) (node (lf 1035923583015338118) (lf 6241755149) (lf 1859795) (lf 1035923583015338118))) (node (node (lf 162140582506987525) (lf 12953460911) (lf 9224371956933029675162) (lf 3227941)) (node (lf 1543675923) (lf 68723839311925) (lf 1013431976714698912) (lf 9664225296)) (node (lf 1318945) (lf 1614019) (lf 1135037413930401964) (lf 14362001475)) (node (lf 128105521225897) (lf 16040730831) (lf 136904835801273) (lf 128105521225897))) (node (node (lf 13355835527) (lf 417811) (lf 16980353229) (lf 3244337)) (node (lf 434197) (lf 12953559213) (lf 495453140528414758) (lf 1597603)) (node (lf 303139) (lf 118211393151111) (lf 16040960233) (lf 123159664394326)) (node (lf 1532067) (lf 15101206735) (lf 17114816731) (lf 1532067))) (node (node (lf 2751602697) (lf 9002857884217955877012) (lf 123710025162959) (lf 3342663)) (node (lf 2214780949) (lf 12953575611) (lf 8121032807) (lf 105564391079976)) (node (lf 88253503491431971867082756) (lf 745551) (lf 811091) (lf 138553901154406)) (node (lf 15906218149) (lf 6241804309) (lf 1139544861982818492) (lf 15906218149)))) (node (node (node (lf 1204357) (lf 1450033) (lf 136904298930391) (lf 3293443)) (node (lf 13892968591) (lf 8254890043) (lf 436900847076114464) (lf 3285391)) (node (lf 10805797015) (lf 106115691323553) (lf 1941739) (lf 138550545711156)) (node (lf 26940786647049) (lf 14832738445) (lf 16980582645) (lf 26940786647049))) (node (node (lf 11074183301) (lf 106114751766673) (lf 8389369947) (lf 3227943)) (node (lf 10134659219) (lf 11658900736126696767532) (lf 843875) (lf 15771762704)) (node (lf 53330676293649) (lf 13222035588) (lf 69826438094895) (lf 15435874371)) (node (lf 8560118009301034123400) (lf 13893165199) (lf 1121531562716496056) (lf 8560118009301034123400))) (node (node (lf 7305658333200028598407) (lf 1482805) (lf 69825498701915) (lf 3244349)) (node (lf 98966046916740) (lf 139100905971885) (lf 131407277777095) (lf 15033720928)) (node (lf 1351843) (lf 1035941177349128326) (lf 15906709713) (lf 136353804124246)) (node (lf 3288703013) (lf 123709085556881) (lf 68727732019261) (lf 3288703013))) (node (node (lf 79174032212100) (lf 4228177943) (lf 15101321423) (lf 3260747)) (node (lf 2147663892) (lf 17114341567) (lf 66527500754985) (lf 123156577386536)) (node (lf 774711505958748292) (lf 1679555) (lf 2023669) (lf 16912449643)) (node (lf 1433647) (lf 753684) (lf 69827176546398) (lf 1433647)))) (node (node (node (lf 1597575) (lf 35737416605713) (lf 6376104027) (lf 3195149)) (node (lf 44533509529617) (lf 12819341499) (lf 123710025212121) (lf 3187075)) (node (lf 12819062935) (lf 869299194305118368) (lf 1941613) (lf 117660629778496)) (node (lf 468400752277356552) (lf 5436465223) (lf 16712130791) (lf 468400752277356552))) (node (node (lf 4764803079) (lf 12953460905) (lf 8389369933) (lf 3162411)) (node (lf 12013756563) (lf 12953559227) (lf 6980124708) (lf 11274616867)) (node (lf 1843361) (lf 5302181895) (lf 16040911055) (lf 1597547)) (node (lf 876591) (lf 6510223439) (lf 8389615707) (lf 876591))) (node (node (lf 2751537159) (lf 32988906012692) (lf 69825364451415) (lf 3211583)) (node (lf 188423) (lf 4362592315) (lf 131407143297191) (lf 1925283)) (node (lf 1351717) (lf 5369282568) (lf 130857723297968) (lf 15033262176)) (node (lf 7315234853) (lf 1728595) (lf 68727664902204) (lf 7315234853))) (node (node (lf 9731940485) (lf 4161060886) (lf 17114587355) (lf 3211601)) (node (lf 155037179535378) (lf 1581121) (lf 860201) (lf 136350717116456)) (node (lf 2751782919) (lf 1925327) (lf 2007219) (lf 138555109113976)) (node (lf 4228243495) (lf 51682885648406) (lf 1148555360443678942) (lf 4228243495)))) (node (node (node (lf 1089541) (lf 106114751783081) (lf 6376087579) (lf 3277083)) (node (lf 6493974569610265067656) (lf 35738222026805) (lf 123709890896033) (lf 10939924496)) (node (lf 999903581619568790) (lf 1597507) (lf 16980484301) (lf 15772155968)) (node (lf 128104984289447) (lf 7449731143) (lf 16577781975) (lf 128104984289447))) (node (node (lf 11208302727) (lf 1466419) (lf 16980353243) (lf 3309867)) (node (lf 172051) (lf 16980091067) (lf 57731273252903) (lf 12885426211)) (node (lf 12953329809) (lf 56630687948871) (lf 16040714415) (lf 16912449603)) (node (lf 1532077) (lf 5436448785) (lf 114248139091603012690067514) (lf 1532077))) (node (node (lf 73733) (lf 6936804533563976614036) (lf 12913288357382577635406) (lf 3211591)) (node (lf 5838659591) (lf 69823350956079) (lf 9076843046387410583718) (lf 16912769148)) (node (lf 3557105701) (lf 647245) (lf 129757943038128) (lf 139653010145376)) (node (lf 11879686285) (lf 6107619411) (lf 1139548161054703804) (lf 11879686285))) (node (node (lf 13758472325) (lf 136902151184553) (lf 17114587343) (lf 3277151)) (node (lf 1794203) (lf 35738289143856) (lf 136904835915945) (lf 12080144436)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 2023603) (lf 88859811084653856798556166)) (node (lf 12819243183) (lf 122610110881991) (lf 1148553160883421374) (lf 12819243183))))) (node (node (node (node (lf 155655) (lf 12819226767) (lf 9076770979996205891734) (lf 3227907)) (node (lf 11745239183) (lf 1531963) (lf 53332689952801) (lf 3342701)) (node (lf 990895282853200012) (lf 106115691421873) (lf 909419) (lf 12080472116)) (node (lf 1384489) (lf 14832771277) (lf 1859763) (lf 1384489))) (node (node (lf 11074084997) (lf 11879702673) (lf 1810525) (lf 3309861)) (node (lf 5570207763) (lf 68723839311917) (lf 1013431976446263456) (lf 13087408144)) (node (lf 4362346513) (lf 1630403) (lf 1957999) (lf 14362894422)) (node (lf 8560118009301034123428) (lf 14027448463) (lf 1121531563521933528) (lf 8560118009301034123428))) (node (node (lf 11208417415) (lf 12550840499) (lf 1135030266232520908) (lf 3309873)) (node (lf 3556941829) (lf 139101174472877) (lf 4058752127208773959718) (lf 14362001443)) (node (lf 319523) (lf 127007486173319) (lf 16040960177) (lf 126458199326806)) (node (lf 1925307) (lf 123709085573265) (lf 17114816699) (lf 1925307))) (node (node (lf 335881) (lf 9002857885867424645268) (lf 140202833862871) (lf 3162443)) (node (lf 1543675913) (lf 140200686117051) (lf 860263) (lf 11274838056)) (node (lf 99517413531813) (lf 745539) (lf 811059) (lf 139653412798566)) (node (lf 15906349229) (lf 753746) (lf 2089087) (lf 15906349229)))) (node (node (node (lf 1335429) (lf 35737416622121) (lf 15034163414) (lf 3326211)) (node (lf 927837190414786694) (lf 4228341787) (lf 53332622934048) (lf 3309935)) (node (lf 14966595739) (lf 106115557171377) (lf 1958123) (lf 139650057355316)) (node (lf 468400752277372964) (lf 15906480269) (lf 16712114357) (lf 468400752277372964))) (node (node (lf 1105927) (lf 12953460909) (lf 6510321741) (lf 3260711)) (node (lf 10403094675) (lf 11658900734477227950124) (lf 7315677221) (lf 136349106503696)) (node (lf 1297089473536073744) (lf 1630279) (lf 13503516619794991923246) (lf 15436636262)) (node (lf 8560118009301034107016) (lf 16040845519) (lf 1121530463204868280) (lf 8560118009301034107016))) (node (node (lf 1122313) (lf 29140480991253) (lf 53332690001999) (lf 3277117)) (node (lf 1237015) (lf 16980091061) (lf 128108608413863) (lf 15435874339)) (node (lf 1368227) (lf 5436399625) (lf 15906513073) (lf 138552827412566)) (node (lf 4094042157) (lf 14027432081) (lf 68727731888189) (lf 4094042157))) (node (node (lf 92368171745412) (lf 4161159206) (lf 17114603743) (lf 3293515)) (node (lf 1476558856) (lf 17114325179) (lf 7047274537) (lf 126455112319016)) (node (lf 810742502000967812) (lf 1925325) (lf 2056437) (lf 16913358972)) (node (lf 3288719399) (lf 1761367) (lf 69827176546366) (lf 3288719399)))) (node (node (node (lf 1335443) (lf 35737416572945) (lf 8255152219) (lf 3211535)) (node (lf 2951623176328392572936) (lf 12819325083) (lf 123710025179345) (lf 3219847)) (node (lf 12819062927) (lf 869299194305052832) (lf 8389501005) (lf 123158187999296)) (node (lf 97318121824421) (lf 6376005711) (lf 16712130775) (lf 97318121824421))) (node (node (lf 2617434119) (lf 11879653521) (lf 12839492374438441861196) (lf 3195179)) (node (lf 7748434236364146507923) (lf 139101174472891) (lf 7248560164) (lf 11275624488)) (node (lf 12953329809) (lf 6912925767) (lf 16040911023) (lf 1925315)) (node (lf 876603) (lf 5436465169) (lf 8389615675) (lf 876603))) (node (node (lf 1140924421) (lf 29140413874196) (lf 69825364418639) (lf 3244351)) (node (lf 5838659591) (lf 69823350956091) (lf 9076870068535266394310) (lf 16643981347)) (node (lf 29140078370853) (lf 6979895304) (lf 1071986469257216176) (lf 15772418144)) (node (lf 7315365933) (lf 712787) (lf 68727664771132) (lf 7315365933))) (node (node (lf 11611021453) (lf 106115288703145) (lf 140202699579599) (lf 3277149)) (node (lf 155037179789339) (lf 35738356260913) (lf 8121032745) (lf 138549740404776)) (node (lf 6912548903) (lf 1794243) (lf 2056439) (lf 139654620758136)) (node (lf 7449468967) (lf 47834259308566) (lf 1148555360443678910) (lf 7449468967)))) (node (node (node (lf 1409359877) (lf 97318524493969) (lf 14967087323) (lf 3326235)) (node (lf 7674638256168252850316) (lf 68723839311931) (lf 1013431976714764496) (lf 92368640737296)) (node (lf 999903581619568782) (lf 581699) (lf 16980484269) (lf 136352327729216)) (node (lf 101716705222821) (lf 7449862223) (lf 2039929) (lf 101716705222821))) (node (node (lf 13355786375) (lf 434227) (lf 139103322218701) (lf 3326251)) (node (lf 3556941843) (lf 106115557138605) (lf 56631493189671) (lf 12886237248)) (node (lf 15100813457) (lf 56630687883271) (lf 140203773452495) (lf 16913031292)) (node (lf 1925293) (lf 53331750395921) (lf 17114833147) (lf 1925293))) (node (node (lf 2751537157) (lf 9002857885867424759972) (lf 123710025195735) (lf 3227975)) (node (lf 14429642899) (lf 8523341883) (lf 9076870068535266164902) (lf 17046683683)) (node (lf 2751766533) (lf 630851) (lf 1007715) (lf 15435915366)) (node (lf 15906250925) (lf 5839151123) (lf 1139548161054572732) (lf 15906250925))) (node (node (lf 13758734477) (lf 105565532881064) (lf 9371954918371161194702) (lf 3318163)) (node (lf 14698373275) (lf 35738289143840) (lf 16712016041) (lf 13087703092)) (node (lf 127005338443943) (lf 6241787981) (lf 2056419) (lf 127005338443943)) (node (lf 16040468655) (lf 119311441649815) (lf 9408965512754617893054) (lf 16040468655))))) (node (node (node (node (lf 9518817198302440767492) (lf 16040583343) (lf 9076798002144061472918) (lf 3252619)) (node (lf 13892722831) (lf 4228358203) (lf 53332555735073) (lf 3211631)) (node (lf 990895282450497676) (lf 106115691389105) (lf 876643) (lf 15772057652)) (node (lf 26940786663461) (lf 15906513101) (lf 1728691) (lf 26940786663461))) (node (node (lf 10000375941) (lf 106114751766697) (lf 6510321755) (lf 3326245)) (node (lf 1812127763) (lf 68723570810925) (lf 1013430876934635680) (lf 117657408552976)) (node (lf 6509830161) (lf 1728707) (lf 69826438291535) (lf 15033172035)) (node (lf 8560081976655523119240) (lf 14966972615) (lf 1121531563521933496) (lf 8560081976655523119240))) (node (node (lf 13355901063) (lf 12148170899) (lf 1826911) (lf 3326257)) (node (lf 12147925139) (lf 16980123837) (lf 468430992672604198) (lf 14362632278)) (node (lf 417827) (lf 127008023044231) (lf 16040927441) (lf 14362173526)) (node (lf 1053944579064430754) (lf 14027448465) (lf 2072701) (lf 1053944579064430754))) (node (node (lf 92918464454791) (lf 4228276247) (lf 15101321431) (lf 3195211)) (node (lf 2214780937) (lf 12953575599) (lf 7047274537) (lf 13087604776)) (node (lf 99517145063557) (lf 12175328519692063703106) (lf 679987) (lf 16643981419)) (node (lf 15906218125) (lf 6174687252) (lf 69827243532351) (lf 15906218125)))) (node (node (node (lf 1597573) (lf 35737416622097) (lf 16644776150) (lf 3350935)) (node (lf 44532435656713) (lf 8254906427) (lf 53332622835744) (lf 3342703)) (node (lf 12819112087) (lf 7121298999747529801888) (lf 1925347) (lf 12885450816)) (node (lf 468396903785332744) (lf 8707854109071898083468) (lf 16980549813) (lf 468396903785332744))) (node (node (lf 1543577607) (lf 11879686289) (lf 8389402717) (lf 3309863)) (node (lf 14161191059) (lf 11658900736126696718380) (lf 7248609378) (lf 138548129792016)) (node (lf 1319057) (lf 5839118407) (lf 13503584176538449985582) (lf 876611)) (node (lf 385069) (lf 8781650092566125265038) (lf 2056315) (lf 385069))) (node (node (lf 2751537159) (lf 33538661720085) (lf 69825498701911) (lf 3309885)) (node (lf 188435) (lf 16980091053) (lf 131407143526567) (lf 15436374118)) (node (lf 1466531) (lf 7047012361) (lf 15638077617) (lf 139652339056726)) (node (lf 7315267629) (lf 15101206673) (lf 68726792364093) (lf 7315267629))) (node (node (lf 1207006484530069517) (lf 4161159190) (lf 140202699612375) (lf 3342667)) (node (lf 2147663880) (lf 17114325167) (lf 991337) (lf 11275165736)) (node (lf 1368103) (lf 1695939) (lf 2007267) (lf 17046683755)) (node (lf 4228259887) (lf 52232641372183) (lf 69827176415294) (lf 4228259887)))) (node (node (node (lf 1597587) (lf 11215841098488869093392) (lf 6376087635) (lf 3195163)) (node (lf 114908697059469) (lf 9224227824150620029082) (lf 123709890961617) (lf 3277179)) (node (lf 14966546575) (lf 869299194036617376) (lf 8389500973) (lf 126456722931776)) (node (lf 101716705222823) (lf 7449747535) (lf 17114783975) (lf 101716705222823))) (node (node (lf 4764917767) (lf 12953460881) (lf 139103322218715) (lf 3244331)) (node (lf 1220629) (lf 12685107381) (lf 7248609316) (lf 12080021539)) (node (lf 15100813457) (lf 5839052807) (lf 17114718415) (lf 16643981379)) (node (lf 10994736881380318609442) (lf 53331750412305) (lf 8523833435) (lf 10994736881380318609442))) (node (node (lf 1140924421) (lf 32988905898004) (lf 12913153249393756520526) (lf 3277119)) (node (lf 712727) (lf 4362592303) (lf 9076870068535266394278) (lf 16644333688)) (node (lf 3020234789) (lf 57179973926920) (lf 130857723101360) (lf 136354475212896)) (node (lf 11879686309) (lf 745555) (lf 68726725247036) (lf 11879686309))) (node (node (lf 13758505101) (lf 136902151184565) (lf 14967038159) (lf 3211615)) (node (lf 1269907) (lf 35738356260897) (lf 16712016103) (lf 139649252048936)) (node (lf 6912598055) (lf 1925339) (lf 2023651) (lf 139654889193596)) (node (lf 7449600047) (lf 51682885550102) (lf 1148555360443547838) (lf 7449600047)))) (node (node (node (lf 2483101701) (lf 11879702697) (lf 14832853203) (lf 3293473)) (node (lf 7674638256168252850312) (lf 68723570860085) (lf 8302034753247350751392) (lf 98965710602256)) (node (lf 999903581619536014) (lf 680003) (lf 15906480301) (lf 138551351017536)) (node (lf 128104984289445) (lf 14027448519) (lf 136905775325369) (lf 128104984289445))) (node (node (lf 10134610055) (lf 3959857203) (lf 15101305037) (lf 3178801)) (node (lf 3556941829) (lf 12953559221) (lf 61029808136231) (lf 548899)) (node (lf 15101075617) (lf 98531217821735768159698950) (lf 140203773452463) (lf 17046683715)) (node (lf 1532079) (lf 6510223377) (lf 16980599003) (lf 1532079))) (node (node (lf 2751602697) (lf 9002857885867424759956) (lf 140202833862875) (lf 3260743)) (node (lf 14429642887) (lf 8523341871) (lf 9076870067985174806694) (lf 17046986878)) (node (lf 3557138469) (lf 745549) (lf 1007699) (lf 15772467302)) (node (lf 12684992677) (lf 14698602707) (lf 1139548160517701820) (lf 12684992677))) (node (node (lf 918828891648401540) (lf 136352328261812) (lf 1843297) (lf 3178861)) (node (lf 14832328845) (lf 35738289045536) (lf 136355080093864) (lf 117659824472116)) (node (lf 127004935774343) (lf 7315529805) (lf 2056403) (lf 127004935774343)) (node (lf 12819226791) (lf 9076798002144061571270) (lf 3162371) (lf 12819226791))))) (node (node (node (node (lf 1106053) (lf 8781505959783715618958) (lf 9076798001593970114710) (lf 3260675)) (node (lf 13892706439) (lf 4094124083) (lf 53332622934096) (lf 3244399)) (node (lf 990895282853150860) (lf 106115691389089) (lf 1007723) (lf 136351522422836)) (node (lf 26940786663433) (lf 15906611405) (lf 9224480056518695862450) (lf 26940786663433))) (node (node (lf 11074117765) (lf 11879686313) (lf 68725987057755) (lf 3211559)) (node (lf 3025491222364862709779) (lf 11658630518499585720364) (lf 1859683) (lf 123154966773776)) (node (lf 6510092321) (lf 1859779) (lf 69826438291503) (lf 15033983072)) (node (lf 8560118005452542083208) (lf 16040714439) (lf 1121531563521802424) (lf 8560118005452542083208))) (node (node (lf 13356032135) (lf 837768498751226002) (lf 53332690034775) (lf 3178813)) (node (lf 12147925125) (lf 12685058221) (lf 495453140528185382) (lf 15033172003)) (node (lf 811043) (lf 963883583311200390) (lf 16040927409) (lf 15772336214)) (node (lf 1417261) (lf 15101206733) (lf 68727732019293) (lf 1417261))) (node (node (lf 92918464454789) (lf 3422871575) (lf 140202833862863) (lf 3244363)) (node (lf 2214764553) (lf 140200686117039) (lf 8121032807) (lf 117659019165736)) (node (lf 99517413499013) (lf 1695949) (lf 67076786634802) (lf 16644923512)) (node (lf 8707709976289488437388) (lf 671764) (lf 69826438225983) (lf 8707709976289488437388)))) (node (node (node (lf 1335431) (lf 35737416605737) (lf 16644833497) (lf 3178765)) (node (lf 44533509398537) (lf 4501284810151336230938) (lf 53332488618016) (lf 3252619)) (node (lf 10403111055) (lf 869299194305118384) (lf 2056427) (lf 13087801408)) (node (lf 468400752277372936) (lf 1695823) (lf 17114800375) (lf 468400752277372936))) (node (node (lf 2617319431) (lf 106114751733905) (lf 68725987057741) (lf 3326247)) (node (lf 10403111059) (lf 106115557187765) (lf 59380608024612) (lf 139647641436176)) (node (lf 1581217) (lf 6912860231) (lf 17114718439) (lf 1925187)) (node (lf 483375) (lf 1712209) (lf 8523849851) (lf 483375))) (node (node (lf 73735) (lf 32988906012708) (lf 69825498701903) (lf 3326269)) (node (lf 5838659603) (lf 1564735) (lf 127008828350631) (lf 1335403)) (node (lf 1859747) (lf 6979977286) (lf 130857723298000) (lf 126458870415456)) (node (lf 4094009381) (lf 1008921229322190992) (lf 68727664902236) (lf 4094009381))) (node (node (lf 1207006484530044932) (lf 3355754518) (lf 14967070935) (lf 3178833)) (node (lf 2147647496) (lf 1144019871287689390) (lf 8121032745) (lf 15771959336)) (node (lf 3154452519) (lf 1794255) (lf 2007251) (lf 17047576702)) (node (lf 7449485359) (lf 51682885648454) (lf 69826371108926) (lf 7449485359)))) (node (node (node (lf 873787397950718084) (lf 11215908654132681342992) (lf 8255168603) (lf 3244315)) (node (lf 114908697059465) (lf 1548349) (lf 123709890961569) (lf 3342715)) (node (lf 999887088542466190) (lf 869298094524989600) (lf 13429788191944845393964) (lf 12885778496)) (node (lf 97318121824393) (lf 6375989319) (lf 17114783959) (lf 97318121824393))) (node (node (lf 4765048839) (lf 7084346957107568115856) (lf 15101305051) (lf 3260715)) (node (lf 3556941843) (lf 139100906021045) (lf 1892455) (lf 12080930868)) (node (lf 15101075617) (lf 6912794631) (lf 17114718383) (lf 16644595832)) (node (lf 1433773) (lf 6510223437) (lf 8523833403) (lf 1433773))) (node (node (lf 2751537157) (lf 103916265447603) (lf 12913288357932669026382) (lf 3350935)) (node (lf 5838659603) (lf 8523358271) (lf 8781695141208057757862) (lf 16912449571)) (node (lf 29139809902597) (lf 6979977224) (lf 130857454665904) (lf 138553498501216)) (node (lf 12685025453) (lf 679955) (lf 1139548161054703836) (lf 12685025453))) (node (node (lf 11610988677) (lf 136901614280873) (lf 17114587351) (lf 3244383)) (node (lf 1532059) (lf 35738356162593) (lf 15638257833) (lf 105565196386356)) (node (lf 6912532487) (lf 1053962173398220994) (lf 2023635) (lf 6912532487)) (node (lf 11879702695) (lf 119311441748167) (lf 1148555359906676926) (lf 11879702695)))) (node (node (node (lf 2483200005) (lf 106114751783057) (lf 14832853147) (lf 3178789)) (node (lf 7674638256168252833928) (lf 35738221977645) (lf 1013431976714764448) (lf 105562780467216)) (node (lf 999903581216882830) (lf 811075) (lf 139104127393965) (lf 139650862661696)) (node (lf 101716168319113) (lf 14966989007) (lf 136905641238745) (lf 101716168319113))) (node (node (lf 11208351879) (lf 483379) (lf 16980386013) (lf 3211569)) (node (lf 172037) (lf 139101174472885) (lf 495453140528414790) (lf 1335363)) (node (lf 123708011454609) (lf 127008023109831) (lf 9372022478413690945710) (lf 17047249022)) (node (lf 1925295) (lf 12396644407632502292496) (lf 16980598971) (lf 1925295))) (node (node (lf 139273) (lf 9002839869819446395028) (lf 15101321435) (lf 3293511)) (node (lf 117657878806662) (lf 11732696719620923932718) (lf 1908841) (lf 98967321215016)) (node (lf 3557072901) (lf 647235) (lf 1007667) (lf 136354877866086)) (node (lf 11611185293) (lf 14430134419) (lf 9335178535360133824700) (lf 11611185293))) (node (node (lf 1216014783430647814) (lf 136351858458792) (lf 53332690051153) (lf 3195245)) (node (lf 846764701211852940) (lf 35738154827808) (lf 1925227) (lf 123157382692916)) (node (lf 783718705347707014) (lf 7315628109) (lf 2056371) (lf 783718705347707014)) (node (lf 11745419407) (lf 8191327264458147414166) (lf 3187075) (lf 11745419407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfba2dcc5070b71 0x30407447778666 0x9642b882628ef3 0x31c0b382c704b3) (w 0x31c0b282588ef7 0x1dfe2d785ec8efb 0xf8a3c0c3d307e1 0x1e162e787838aba)) (q (w 0xb8e17182e70389 0x17723c3c55d0bd9 0x9422eec5e10ad6 0x1e2611d85e18182) (w 0x1e2e2cb847307f9 0x3a23c6c33307e9 0x15f42f8478f81aa 0x17c07647918aee))) (q (q (w 0x1e562af826c8f27 0x1e5e234845f06ed 0x9b23ccc56507e1 0x16ec2eb479b8476) (w 0x1e7e1e983e48f3b 0x9723d0c5970801 0x10120cfc261033e 0x18aa1ffc3ff0aee)) (q (w 0x16243ce44058d12 0x162c2c687708aef 0x1d5c09b871c8c57 0xb8417281c48f3b) (w 0x1e9625484be8f47 0x1c6a3d3c5bb0bb5 0xfba3d4c755026e 0x15a42d447ab87a6)))) (q (q (q (w 0x1a4c33245a98b56 0x1eb62c687a68b57 0x11ac24f47af857e 0xbb40e247b1826e) (w 0x1ed62b084b08f67 0x10023dbc5890b4d 0x15742f447b988ca 0x1ef62dd85d88f77)) (q (w 0x18523dfc2d70bd9 0x15e412e46158d26 0x1f0e11281c48f83 0x94a3e2c231062d) (w 0x164c3a647c78476 0x162438447c98b1e 0x8c42a847cb8b16 0x18e433d866a8f9b))) (q (q (w 0x169a3e7c1b506ca 0x91412e47d18b26 0x1f56118830e8fa7 0x1f5e2c682bf0bb5) (w 0x18ee0da860d0c75 0xfba3ecc56f0805 0x158c25847db8f0e 0xb2c2c685da8fbb)) (q (w 0x1f8616782fc8fbf 0x5a3f1c1d50389 0x176a39bc6d50e6e 0x14642ee47e58ade) (w 0x1f7a3f4c4410fcf 0x163c2d247eb8b76 0x1fbe13b85a48fdb 0xf9a3f8c5110bb9))))) (q (q (q (q (w 0x11941ff47f387a6 0x1fde2da85ec8feb 0xdda3fcc5bd0841 0x15941f347fb8872) (w 0x18e631c81b48ffb 0x1f7a3ffc17d0351 0x3e408b4801887e 0x201616b82709007)) (q (w 0x174a403c23b04a1 0xb5c17e48098b5e 0x203616b826a9017 0xfba407c2cf04d5) (w 0x16ac3424811889a 0x2056295881386ca 0x203440bc55f0f7d 0x206e094848c9033))) (q (q (w 0x17c240ec1950aad 0x7dc2ab481f8b76 0x208e34786029043 0x712412c0050c6a) (w 0x199a413c2b70592 0x208e1b280051046 0x93a414c12d0239 0x156c257482b8476)) (q (w 0x20be21683e2905b 0x6aa408c3d31021 0x10e4210483180ce 0x8ec135483381f2) (w 0xae416681c4906b 0x1fee22087fa8573 0x47408b829305dd 0x182e306860a906f)))) (q (q (q (w 0x173a306c0b507d1 0x158425648398a22 0x37a41ec3e31077 0x3143e9483f815e) (w 0x21060ac818a8fa7 0x161a421c2d71069 0x147c0e248458b7a 0x176c2de85bf06ee)) (q (w 0x147e3fd82b90bba 0x1542423c12f0625 0x16bc2e788498a22 0x21362af826a9097) (w 0x1f32427c2a10ba5 0x11dc2f847cd8a22 0x1bdc093848a90a3 0x10b42d2827704f2))) (q (q (w 0x1eac37e4853888a 0x162c23b84450656 0x5fc265859110a6 0x214e023814b03fa) (w 0x10b41f2856504d5 0x5b442980c1059e 0x215606083e490a7 0x102a42bc2970625)) (q (w 0x17cc2b585a307f2 0x132c23e859110a6 0x14741bb485389a2 0xc8c2ab8551073a) (w 0x5fc0e2819510b3 0x17042e181fd0b4a 0x17c42fc850f0ad6 0x11c0a5859110a6)))))) (q (q (q (q (q (w 0x153a429c4d10996 0x17c242dc55703b6 0x16a42b5885d87f2 0x15ac2d1485f8b4a) (w 0x21862fc85f307f2 0x218e2a7885b0a41 0x17c41d2c3a5068d 0x219e0ca817e90cb)) (q (w 0xe942fc486983ee 0x21ae20585a8874b 0x155a436c5c30389 0x2086410814b10ce) (w 0x219e1a3839d0aad 0x1e8a437c2391019 0x4bc18b83150582 0x21ce278818c90e3))) (q (q (w 0x202a43ac15900c6 0x1bdc1048877824e 0x16bc2e787cd1092 0x1344265858b0e16) (w 0xebc24747cd885a 0x21e62d785ce9093 0x9dc0ca884b0e15 0x132c2c887cd0b4a)) (q (w 0x1fba3e6c42d09a2 0xa843c447ef8b16 0x213a43dc71f1097 0xc4243ec5af085a) (w 0x3041f4487f825e 0x12441c42d1103 0x1f32301c6050c06 0x52c0bf46059106)))) (q (q (q (w 0x221609c83ce8f9b 0xc4a443c3cf0a9d 0x153a444c1fd03ee 0xe14290488b875e) (w 0x7dc446c5510aae 0x22462788352911f 0x223e0bf81b7111d 0x224e2e2814b0dde)) (q (w 0x224c448c0631121 0x225607b81189127 0x132c023832b1125 0x1816429860509a2) (w 0x3b2429c2970ba5 0x32c138489380ba 0x22661958890912f 0x180244dc63b0d19))) (q (q (w 0x14ac00286850d26 0x514068844f0a06 0x9ac13887bf0bd6 0x227e0f782fc913b) (w 0x712450c063031d 0x3043e348a382f6 0x209641281b4914b 0x942453c3bd091d)) (q (w 0x213c15080c10abe 0x18d631a81b4909f 0x173a454c56304d5 0x156c25648ab8abe) (w 0x199e3338364915b 0x712157c2af0389 0x174a457c2c7056a 0x22ce1f188b18aba))))) (q (q (q (q (w 0x168a45ac8810e11 0x21762c485bb10ba 0x7f40bf87ef116a 0x22d6023814b10c2) (w 0x1c7c28f82c51111 0x1dbc0a58121024e 0x123c1d78820916f 0x1dd42c485a5116e)) (q (w 0x22d60238323116a 0x147c0bd88910de9 0xc8c3ba876f0b12 0x108245bc14b0656) (w 0xf742e0847101f2 0x5fc0ca888d10b2 0x218442e81fd0ed6 0x52c2c888b710be))) (q (q (w 0xcfc26884cb008e 0x132c2c888b50846 0x94a42ec33f09a2 0x1c6428f48b58182) (w 0x210c2c4814b0646 0x181442e817b02da 0x1c1428f4843867e 0xcfc0a583231086)) (q (w 0x169228fc17b0b12 0x147a421c58904f2 0x164426588430fde 0x2c605882468a3f) (w 0x1a6a123c1270919 0x47a421c06300be 0x168a058c2750162 0x16442d2411f87ee)))) (q (q (q (w 0x2c245cc589116f 0x5fc0fe81ff037a 0x176a058c0470296 0x2c413d82570ff6) (w 0x14641bb85bd0b0e 0xc8c1fc83fb0aa2 0x162419f84d10b22 0x52c0bf81f7037e)) (q (w 0x133c28f88b9008e 0x157c2f640b18996 0x168a0ffc80d037b 0x162426585910162) (w 0x132c2c88589023e 0x2fc02c80ee8163 0x47c44f889c823f 0x20342af82410bd6))) (q (q (w 0x49c39c816d096e 0x17f4002411f85ae 0x47c42e42578bfe 0x1f2c06080ee823f) (w 0x9e40bf43fb80c6 0x8d44468871036e 0x1dac0a581250d5a 0x147444283168a3f)) (q (w 0x15442ab888d03c6 0xfec37982790462 0xfee3b5847d0a3e 0xfec2d28279111d) (w 0x132c023814b0b22 0x1c743b5833f09a2 0x3d408c411f823e 0x1814058811e87f7))))))) (q (q (q (q (q (q (w 0x47e06a83f28163 0x1d2c1e9851f8656 0x49c3c745fd8162 0xf4c08f45ff8182) (w 0x2176287886c8ff7 0x21b60a081451169 0x3b2442c05d0d49 0x18142fe488f81a2)) (q (w 0x18162dd85f28bfb 0x168a434c14b10d1 0x17f42c4889d8816 0x11f405884cb0b22) (w 0x17f61e983f28163 0x226a1a3c323068d 0x17b40fa852b05a6 0x8ec137489b8bd2))) (q (q (w 0x21ce0ac8872913f 0xfcc45cc56504dd 0x22f603180ec9177 0x100245fc0bd01dd) (w 0x11c1a348c1888a 0x2316039809a9187 0x206a463c3bd0919 0x18c077481b877a)) (q (w 0x1b9c22686f49193 0x46c41f811c9197 0x233617585fa907f 0x174a467c23904bd) (w 0x16ac33a48d1885a 0x116622c85ab86ca 0xaba466c5c31199 0x21841d242af8576)))) (q (q (q (w 0xc8c0a5817f03fa 0x216442e43a5808e 0x52c430c50f0b82 0x235623585f091a7) (w 0x21a41d2817b11a6 0x11c26885910996 0x235c3d5874091af 0xcac46985f1088a)) (q (w 0xe940bd804710d2 0x164426584d10162 0x11dc43085f08f57 0xe940bd87ab0296) (w 0x132c023859110d2 0x15ac43243a589a2 0x16441d285a510be 0x134426580470646))) (q (q (w 0x1bd413c887a874b 0x168c2c487751122 0x1eae19585910b52 0x102442fc7fb0e99) (w 0x219a3d5c32b0f56 0x5fc2d181f70812 0x1eac38587ef0b16 0x11c3ac83230296)) (q (w 0x132c26880b1074a 0x15741f343a58b22 0x155c1c285508997 0x1eae19f840a89a3) (w 0x21861f98561097d 0xc54188821f055d 0x1f4620487d090cb 0x17642bf81d504b5))))) (q (q (q (q (w 0x88418a41db83b6 0x164427a85a490cf 0x235e29e81c491a7 0xff246cc58b0fa1) (w 0x116c1fe48db88c2 0x1ed41f348dd87ba 0xac416081c491bf 0x238e23585f491c3)) (q (w 0x96a472c22b062d 0x239e0dc824302d2 0x962474c13d062d 0x149c3e748eb82a2) (w 0x158426248ed8a4a 0x23c627a85a891df 0x1e5a472c2bb11c9 0x1e8a3cbc6fb0e0a))) (q (q (w 0x23ce18883170456 0x128a47ac4650945 0x129247bc3c108c2 0x23ee1e388f9887a) (w 0x23f622d8437093d 0x129247fc32b09b9 0x7dc18a4901875e 0x240e15d82af0f46)) (q (w 0xc4418b82290f45 0x87c0418206920b 0xaec15789030f46 0x15fc12e4207920a) (w 0x23be47783f29207 0x23aa14ac0f70529 0x10c0bf48eb816a 0xccc1f9417f83fa)))) (q (q (q (w 0x241e05a825883fb 0x13623f1c1f90fc5 0x90c3f149098076 0x98e18b825d04c6) (w 0x219a485c57b0be5 0x14bc2f8486785c6 0x243e2cc84dc921b 0x1352305c60b0009)) (q (w 0x118c1ff49118b2a 0x245603083569227 0x1e8248bc4a90981 0xf3404f491988c6) (w 0x247625484c49237 0x2141d6491f8666 0x248e42e85f29243 0x249609b87a30629))) (q (q (w 0x712493c3330bf9 0x17aa159c2c30566 0x14dc42e49298b5e 0xdda495c5f90bea) (w 0x15ec2e084dd0e56 0x24aa496c5f10a1e 0x165429788cd0f66 0x71417585f48f67)) (q (w 0x14242ec492f90ba 0xc4412e82630afe 0x15cc2fc4263857e 0x77c0b445f78bee) (w 0x52c0bf41df804e 0x77e0a481de82ff 0xd2229fc50b0a7d 0xc8419443498646)))))) (q (q (q (q (q (w 0x6060a581808643 0x5a2194c5090a41 0x5240b541698292 0x14860a487e282d7) (w 0x5e228bc5010a2d 0xc6c19e41798286 0x5860a08160867b 0x14aa296c5030a59)) (q (w 0x138c48f452b8a06 0x76e16481da8bf3 0x239a3f1c1bb10b1 0x4cc48241c18382) (w 0x239e28188ec90b3 0x12103c133040d 0x180400246098c12 0x1630380048c03))) (q (q (w 0x6d2303c6310369 0x18dc0da46318c66 0x18ce3318364836b 0xd9231bc66506c9) (w 0x19ac1b246638cd2 0xd9633683648ccb 0x16e2334c6950b71 0x1a4430345b98d2e)) (q (w 0x18ce34886328c0f 0x19fa308c6930c21 0x1a4c300466b8d26 0x18c634986308c03) (w 0x188231bc6930c6d 0x1a3c31446218d1e 0x196e347865a8c53 0x1232ec6890cb9)))) (q (q (q (w 0x1a240da40058d12 0x198e3448662836b 0x197a30ec67b0c39 0x19ec304465f8cf6) (w 0x199633d86648c13 0x186a312c6570c49 0x195c317461b8cae 0x193e32b864e8c5f)) (q (w 0x5a322c6570c89 0xdb400b46578e66 0xc96192801686db 0x5a336c731002d) (w 0xc8c00b43198632 0xc9e19380168647 0x5a1b4c369002d 0x1b9400b437386e6))) (q (q (w 0x19fe38780168cf7 0x5a344c73b002d 0x1c8c00b468f8e7e 0x1a4e39580168d23) (w 0x5a34ac727002d 0x1a8c00b46978df6 0x5600a8376802f 0xdda351c6c106ed)) (q (w 0x441bb400d801a 0xdde36886a28023 0x19b232bc6d10cad 0x1afc18c466d8d9e) (w 0xc9e0a783268633 0x19fa33dc6b30cf5 0x1b64344467f8d76 0x1a3e36e868e8d13))))) (q (q (q (q (w 0x1a4a348c6c50d21 0x1b2434a46938d9a 0x1a5e35b86968d2b 0x76a00bc699002d) (w 0x56425a41db8b1a 0x1a8e3ee824e8d33 0x5439b46c182b2 0x1b963b3800d0022)) (q (w 0x180a37dc3330e01 0xfc41fa83db066a 0x1c8e1e0849a8e1f 0x96a393c29705fd) (w 0x704121872b8052 0x76c0fc81c50383 0x98e13183170622 0x208a398c1df020d))) (q (q (w 0x12c2399c3d707aa 0x158412c873b82a2 0x1cfe1f483e3016a 0x98a476c5bb0be9) (w 0x5a2131c2bf0b1a 0x96c12e802903c2 0x24162ee85db0afe 0x70612181c104b9)) (q (w 0x87e114821f0389 0x1302114c0cd0c05 0x11243fb491f82e6 0x29605280f08fef) (w 0x24c6075818704e1 0xa52499c173122d 0x87c2df89358486 0x9a40c7421f8626)))) (q (q (q (w 0x8fc412493781da 0x50c0a0818a9273 0x11bc1ee88329277 0x36c05948338b7a) (w 0x31407a824507be 0x24f6070826c8167 0x1ccc1f1493f87ca 0x2e4068860a9283)) (q (w 0x250e07780ed017e 0x251606680b901d1 0x251e02b804d0c15 0x9b24a4c9451286) (w 0x18ec305823f019a 0x56c0aa817102de 0x9b24a5c191031e 0x253e066894d8482))) (q (q (w 0x251e4a789471295 0xf8a4a5c0b507cd 0x11242454951884a 0x11dc4764953884a) (w 0x165c47649558b2e 0x256621187f092af 0xf944adc56504d9 0xf9c47584b092bb)) (q (w 0xaac0da864a91d7 0x257e040811c8557 0x258623b82e912ad 0x1b924b1c1730989) (w 0x19fa4b2c47508de 0x259e0068011002a 0x6324b4c071013d 0x5140a0826f01ca)))))))) (q (q (q (q (q (q (q (w 0x18c1ab496b8286 0x25be0b8826e92db 0x9b405f81711271 0x24c64a7893104e2) (w 0x1dbc00680110d1d 0x25c621183e49273 0x12ba4b9c2e90625 0x8a24bac141028e)) (q (w 0x10b4247422981a2 0x141c2e8876892ef 0x191c15349798a02 0xa244bec60712f7) (w 0x260605c860292ff 0xf9431a8171017e 0x157c2ae85b304de 0x174c142897c9307))) (q (q (w 0x19524c1c9311306 0x261614282df036a 0x17542e7850712fd 0x261e28385ce92ff) (w 0x174a4c4c23f0acd 0x37439b498b8b66 0xb6c318498d81b6 0x140410b89310c7e)) (q (w 0x7bc2f54931839a 0xc741f1498f83da 0x7b40f785ee9323 0x157c2ae893e9327) (w 0x26562918554927f 0x25241b249978bd6 0x98405a80ee9293 0x266e14082589333)))) (q (q (q (w 0x13407680330319 0x267e0978972933b 0x85c28b866b0c7d 0x26860e6837d0cd7) (w 0x9c44d1c0e107d1 0x20f44d081ed03d6 0x2696092812712da 0x269e319867d0a2d)) (q (w 0x26a628081cd06fa 0x26a44d5c3d507c5 0x123c24583931322 0x269a4d2c9a5107a) (w 0x26a60e689a78a02 0x7b40f5884d131d 0x85c303863c909b 0x19be319866e935b))) (q (q (w 0x145a4d7c2db04d5 0x8fc4d749b1839a 0x19f42588607030a 0x269c28b86bd063e) (w 0xc6c44849af8a02 0x14bc49987149367 0x1c7c2cb881f0a46 0x26de29585ea936b)) (q (w 0xd924dcc5630989 0x140428982170c8a 0x113c2e7898f0396 0x26ee2d788090892) (w 0x26f60f681eb04e1 0x26440e689a31306 0x24fc0f6897e9307 0x24fe2ea85cf0396))))) (q (q (q (q (w 0x25ac49f85011305 0x159a49fc1270492 0x1cb418f89ad050e 0x263c0e5831d0d7a) (w 0x260e2d788091376 0x38406880210c05 0x9b403684ab01ca 0x190414386110ace)) (q (w 0x85c4d6894f0c7e 0x1922010c1cd130a 0x174c0ad82a70c06 0x394068855f031a) (w 0x261a036c27104d6 0xbcc4cb46118a02 0x632179c5af0412 0x260a320c1430282))) (q (q (w 0x173c28882f3077a 0x123c1d785af1012 0x14540e585d485e7 0x18444d584588c93) (w 0x260e4c8848f0726 0x260c4c3c5131079 0x268e14d898a9307 0x19844dfc33d1121)) (q (w 0x144429785549383 0x1cf426184ad0e52 0x260a261c31b063e 0xbce4d2893f05e6) (w 0x264c142896b1359 0x1c7a394c8090efe 0x5444cd493f88ee 0x253c261806c9307)))) (q (q (q (w 0x6bc0f681ef03d6 0x12c2036c6490412 0x26142b0826b030a 0x8fc4d985d30042) (w 0x1b44bf89ad0b66 0x49409386490c22 0x1ca44b58987075e 0x122c2438127024a)) (q (w 0x2694308864905e6 0xd426240218492 0x7bc0f5891680db 0x17dc297876083d7) (w 0x130e4da871c85e7 0x15c394c0bf01dd 0x269625484ae92ff 0x26b61cb839b097d))) (q (q (w 0x182a4dac33d06a9 0x56c07780ed0142 0xcc03649c38312 0x271623b877480db) (w 0x12b24e3c52f0aad 0xdfc4d349c98952 0x27361bf84b49397 0x19aa4c0c9810ccd)) (q (w 0x334300466b839a 0x3b431f89cf81a2 0x7240c4815b042e 0x26a425a49d18282) (w 0xe0403749d3939a 0x184c307807f0126 0x344066860104ae 0x6240ad89d101da)))))) (q (q (q (q (q (w 0x113c4e981410392 0x1be240847f0822 0x9bc2b189310959 0x85c31f89cf030a) (w 0x26d203fc1c902b6 0x24e295868b0cbe 0x5c4049839906a9 0x632049c26f030e)) (q (w 0x17a404980e504d2 0x12bc2b1855b0bda 0x1fc4e6866b134a 0x2134092848512d6) (w 0x26844e884b480ff 0x24e24683bd109a 0x1fe010848100fd 0xc7c1ad866b0959))) (q (q (w 0x494240899300fe 0x2134037407f8042 0x9842bf85da80df 0x183e2c682bf0703) (w 0x1fc010806f0125 0x12b415f87f080df 0xc7c39c870d00ff 0x1be010842300de)) (q (w 0x26da049c37f1351 0x1f3c31b82d30d0a 0x12bc4d2855b0a0a 0xa044674613939a) (w 0x614077880d016a 0x25d430981510312 0x60c208844f0126 0x82c09382f10042)))) (q (q (q (w 0x197e2c6806f041e 0x14044d8863b0d05 0x141c28185e88cd7 0x10941d887ce8fe3) (w 0x266c14b82fb05a6 0x5040c480ef016a 0x82c178818302a2 0x49c246837b041e)) (q (w 0xb4c3fb48cf8fe2 0x226a498c66b0126 0x24c425789a50ab6 0x19ac25749318fe2) (w 0x17bc2f482d30ab6 0x19ae1bd8931072a 0x19ac0a181451019 0x8432f848d119e))) (q (q (w 0x1bc107820b024e 0x184c0c483568cbf 0x11fc208844f0126 0x184e36b820f0416) (w 0x24c616985b70bd9 0x184c24688cf0cd5 0x49c010865f0dae 0x184e037820f0416)) (q (w 0xd6c1b189af0959 0x83c309835f063e 0x25b2037c06f0416 0xd7e010835b890a) (w 0xd921b1c37f0959 0x182c309c4250856 0x197e07680cd01a2 0x17da1c0c58d0701))))) (q (q (q (q (w 0x1d844e2866b8a5e 0x24fc26148cf8eea 0x17dc29189328987 0x1dd44e282e9119e) (w 0x3bc05a84c30c1e 0x130e21181510312 0x180c34089b10969 0x22f406689cd133a)) (q (w 0xd7c26188cf92fe 0x1ae21afc02100de 0x130e36b86db0f5e 0x1ce438687af0e79) (w 0x8421184c306be 0xb2c130435f80de 0x1ebe254806c8987 0xbea4c9c2cb0701))) (q (q (w 0x25543b6499d852e 0xb3c16886350ed2 0x180c12c829705f6 0x3bc06680d1016a) (w 0x5440c4815b01da 0xa04467820f0416 0xbc403780210306 0x175a1afc35f024e)) (q (w 0x233e2c685bb0a22 0x1b5e36b86db12ea 0x1ce439e88cf0959 0x1bc36b835f063e) (w 0xd52037c0210846 0x145425a435f80c6 0x12341ca85e88daf 0x72c2e848cf889e)))) (q (q (q (w 0xb4c17d49758a2a 0x22b645685d09343 0xd5a4d4c5cd0969 0x20b44ba49af877a) (w 0x10b4037482d8a2a 0x146c0b440218042 0x25d61f0856680df 0xd924d8c04d111d)) (q (w 0x14bc2fd49b5876e 0x56c02b8190936f 0xbf40318936939f 0x1fc39c49d18042) (w 0x1fac38f407f863e 0x2d44c147eb8e3a 0x12324c1c0ef0322 0x1fac333844f0762))) (q (q (w 0x108c38687170c06 0x41a3f5c93b1362 0xa3c31a49d3825e 0x145c256855b0a0a) (w 0x5bc13380f1055a 0x3b40c8818f02aa 0x192c3408063126e 0x1fc00286030c32)) (q (w 0x25fc4a2893b0fd6 0x10b421584251362 0x108c010824913a2 0x1fe398899a800b) (w 0xffa002c35b0009 0x60c4c140f18196 0x186638c8966855b 0x20f2398c1510969))))))) (q (q (q (q (q (q (w 0xcc39947eb86fa 0x63c4c883e30a02 0x1fac1d8883d01da 0x50407780bf06ae) (w 0x1401080630322 0x24ee343852a926f 0x1fac1d880371045 0x25b41a983d507ae)) (q (w 0x208e031818f07c6 0x9b24a2c44f0bd9 0x14044114967850a 0x12b2411c83d1322) (w 0x17aa4c1c5010a0a 0x14d440f49d18b6e 0x275e28d87bc93ab 0x712164c58d0592))) (q (q (w 0x273c41149d98382 0x45c07e809a9047 0x2040088475078a 0xf1404d40fd81ba) (w 0xcfc1d649db810a 0x11d404283c50a62 0x24dc4b58822875b 0xc4a002c021000a)) (q (w 0xba4097892b0456 0x208e346852a8043 0x1e8c039851b03cd 0x162798004926f) (w 0xf8a4b5c5b10ba5 0xd4c01a87330cbe 0x25fc4b683b1076e 0x1b0c277806301da)))) (q (q (q (w 0x197e00287450e42 0x18e24d0c29b1341 0xbf24eec20b041e 0x4434849df85b2) (w 0x27863a38015001a 0x251c4f1c2db054d 0x26ec33283650c9a 0x144c404844f0892)) (q (w 0x16bc27785cf0a2a 0xb6c16e897c9377 0x173c28a89bb0efe 0x9242d7842d1012) (w 0x1d343a287210d86 0x1a9411a82bd133e 0x25f60938711024a 0x27842f583c51329))) (q (q (w 0x176422084390b5a 0xb3c3d1851b0bba 0x25f43a5858d043e 0xaf411a899f0e9a) (w 0x49c09287110d4a 0x1d1c362865f0242 0x1740c74005800a 0x197e28985ce843f)) (q (w 0x3fa4bec3b7091d 0xa5c39f4995818e 0xedc22c85b10ba6 0x1cd43b2848f0726) (w 0x1421681830502 0x279616a82fc9377 0x279e14d82d105f5 0x279417f82a30c71))))) (q (q (q (q (w 0xec433289e713ba 0x1b4c2178427091a 0x26ec24587350eca 0x1f3a4ddc0050e36) (w 0xbf4105820f0cbe 0xb5c2d7844f0892 0x16bc21687bf1346 0x1cd43b286d31376)) (q (w 0x17ea32fc0050e36 0x13c432f49bb8af6 0xab639382ac8cbf 0x1004393c3d107c5) (w 0x24c43e749e7881e 0x276641389d893d3 0x14642aa83830bad 0x11b423981f90dca))) (q (q (w 0x276429b881f0be6 0x1b542cb85bb0592 0x276631587710ece 0x11fc4f5c4f112d9) (w 0x13c4165873e93db 0x60c140877113da 0x83c10589e893db 0x1cd43b286d3084a)) (q (w 0xab40c189d90ee6 0x13c4246837b0762 0xa044f6871b00c6 0x1d244f6848b0306) (w 0x1b92156c0050cbe 0x9b232fc4410872 0x24cc3af4817902e 0xba42fb85230a5e)))) (q (q (q (w 0x27a6171892a93b3 0x2766278847713b1 0x8ac11082e31245 0x1d244ec87729247) (w 0x12c24ecc2ad000a 0xedc4a449ed8952 0x1124216848f1293 0x1cd43b286d3089e)) (q (w 0x122a4f7c9d9000a 0x27be4f789f1885a 0x1e8c0e28221108d 0x17742ed851b0b7e) (w 0x27ce3b386d50846 0x1dc431582bf091e 0x27d600282ad13de 0x13f4264840f07f9))) (q (q (w 0x15642aa85730afa 0xc4c3d1851b0bb2 0xebc1de86ab0266 0x60c23e820913ea) (w 0x18ac3a487670daa 0xab44f78771057e 0x251a4fac005088a 0x8d40998313059e)) (q (w 0xef41db86ab06ca 0x11244f989f5091e 0x1cd43b286d3089e 0xafc31589d909e2) (w 0x1415689ef0ee2 0x14c422086e493b3 0x15642aa85bd09fa 0x1e8c28d85d90bba)))))) (q (q (q (q (q (w 0x1aac11a81330626 0x27cc24483af077a 0x1dc431582bf13b2 0x1d9c36a818313de) (w 0x173a156c2ad000a 0x4cc189437d86fa 0xe642624489846a 0x5cc25484e51266)) (q (w 0x134c10081c493b3 0x146c2bd85bf09b2 0x26a100c5dd0bb6 0xe0c04d49ef80e2) (w 0x41c20f810f0886 0x2634063807101fe 0x11f42e2842d13ce 0x1fa4372410f857a))) (q (q (w 0x43c3b8883313cf 0x8d415e8599075a 0x15e4306826093e7 0xaf4216810f0ad2) (w 0x1dc449b8312821f 0x1d7c4f68151021e 0xaf43b386d513e6 0x1aa087c4f1046a)) (q (w 0x27c0408115132a 0x259403a83cb0136 0x8d415e8183021e 0x49c092871b0d56) (w 0x143a482ad0242 0x1ae1c9848a800b 0x255c40f8205125d 0xb5c3bf410f8592)))) (q (q (q (w 0xab629984da822b 0x176249bc5111079 0x25960e288270a36 0x135236bc1550dad) (w 0x13d429785f10af6 0x17c42bd84d2932b 0x265429780b113e7 0x148c48b499589ea)) (q (w 0x27de176892a93eb 0x19924fcc2c7115e 0x6324fdc44f0892 0x251e4a389b11386) (w 0x199a4e1c20b13c9 0xd924f2c44f0892 0xedc1ab4947928e 0x11244a384f113fb))) (q (q (w 0x7fc16b84f1089e 0x3b24a3c2d703ff 0x196c4df49ff8452 0x13c44fe844f13ca) (w 0x26fe4a3817102e6 0x8242ab85230bdd 0x26fc24683af05fa 0x182436b8638937f)) (q (w 0x13c407780b9017e 0x17dc4fa87608daf 0x27d62c9899512ae 0x8041de8423091d) (w 0x13d41d6833f0d5e 0x27f63b786dd0b26 0x554500c9ff0c69 0x1d8c501c9ed02b6))))) (q (q (q (q (w 0x20cc3f4893913fa 0x27d43ba82cb0166 0xb3c278858b0dae 0x27d616a82d105ae) (w 0x27d24a8c3d512a1 0x265436549f59362 0x28160a086db13da 0x260c50289b313e9)) (q (w 0x27d6278859305ae 0x270c21689a30dad 0x1d74366810e8daf 0x8fc1354a058ec2) (w 0x56c4ff8635140f 0x28124ffc4f113da 0x24e2502c593132a 0xb2c05989fd0fd2))) (q (q (w 0x28143ba87631066 0xbf410786d713fe 0x9c4068858b1386 0x27b40aa89fe93fb) (w 0x82c0c749ff89e2 0x25f24ffc4f113fe 0x7fc4fe497d8856 0x26cc278898313ea)) (q (w 0x27d613480ec83ff 0x1b5e27886410dad 0x1fdc1ab83b11291 0x27f627886411293) (w 0x16f449cc0151271 0x1b7410087df067e 0x282616587e90ede 0x250249cc76f1271)))) (q (q (q (w 0x3bc1d883b7017e 0x13d4504842306ae 0x28144fe87750ec6 0x5cc2c9858b0dae) (w 0x19040ff89f502e2 0x13c44c189b309e2 0xb1c4cc41ff800a 0x1aec2fa892b0afe)) (q (w 0xec41db89409333 0x43c38e842d06ae 0x2664167827101a2 0x1c544f6815102b6) (w 0x1ae42c9858b132a 0x1c6435d87170e1a 0x26c44a0499989e2 0x3bc1d883b7017e))) (q (q (w 0x2816278842d06ae 0x28261d689af0d3d 0x18645048a030e29 0x1c7416588330fd2) (w 0x1ae416d82dd140a 0x252427887170e1a 0x1c3435c89990e3e 0x25224ccc4f10e2e)) (q (w 0x1c544ca871f13ea 0x1c5c278899902e6 0x164c0ff86b90e1a 0x27020ffc063000a) (w 0x19044d889439286 0x11dc3b6494989e2 0x13c43208a009333 0x270416889fe9383))))))))) (q (q (q (q (q (q (q (q (w 0x27b40ad81551332 0x270c32083b11292 0x11144d984f1091a 0x12341d889428c83) (w 0x252623b873c9287 0x5c40b981431285 0x190632084451292 0x27f24a1c4451031)) (q (w 0xb5c27889b31306 0xb2c3f446418c82 0x25244f8871c9293 0x111423784750c32) (w 0x7fe03181ff0c82 0x81c4328205055d 0x712103c13310b2 0x96a320c22b0442))) (q (q (w 0x3ba432c14d0292 0xc5a483c151120e 0x27b24ccc641025e 0x18c4cc875d120e) (w 0xaf40c181c110ca 0x9d42d284f509be 0x142c9858b03fe 0x241e16482e283ff)) (q (w 0xcf24ccc57f04bd 0xcac20349b38cb2 0x160426c49f58196 0x120c1ab49fd880e) (w 0x22ca4ffc06309e2 0x17b2500c73f052e 0xf541b2864f13c6 0x20f41d883e30a2a)))) (q (q (q (w 0xcdc4a0464f9166 0x22441d88941876e 0x27b40ad842d12da 0x43c38a871d09e2) (w 0x164c38f893f132a 0x1aec38b870d0d72 0x193a49fc1270e32 0x16bc4ff8487130e)) (q (w 0x193e2788127085a 0x22421adc4f106b5 0x56c1ad896d1282 0xe3c1d6871513da) (w 0x1c7441989490c32 0x1c3435c82490c9e 0x494093869f0e2e 0xc5a1adc93f09e2))) (q (q (w 0x8d4354464f846a 0x219418b88f3127f 0x25060928121057a 0x162c0ff835b04ea) (w 0xb5c40b41ff800a 0x1cae395825c86b7 0x1f7a40bc89707fd 0xf7c19248978846)) (q (w 0x278e2d785e887bf 0x17ca431c53510c5 0x11f420549ff8a6e 0x162c2d181ff1407) (w 0x26a502c0050b1e 0x17ca04dc2230106 0x9c2504c53705da 0x3440aa89c105a2))))) (q (q (q (q (w 0x5cc36b89ed0002 0x1d14390874b1386 0x1c442788063024e 0x281400284f50e86) (w 0x15042f946d783fe 0x259441382eb0f7a 0x162c36b85bb1412 0x28142c786c50e8e)) (q (w 0x26fa2a0c00503fe 0x18c3a287210d86 0x15043a682d7024e 0x251a36bc1ff0e22) (w 0x1b5c27a874302e6 0x1d1439086c3000a 0x15043a68063024e 0x168a2a0c1ff0e22))) (q (q (w 0x81c35246d78b1e 0x1b143a3848f077a 0x9d44a08275085a 0x142c581ff0a82) (w 0x1cac037825a840f 0x1be2b985790bb2 0xafc037840b0b4d 0x60c23e82070e96)) (q (w 0x150413a81ff0b16 0x198419e4005800a 0x81e02f89ae83ff 0x25061a783970919) (w 0x25024a3c62502c1 0x7ac17e49418762 0x144c25649af85aa 0x7c3108160937f)))) (q (q (q (w 0x89c10e81c49383 0x17ea4e1c553119a 0x13c19e4a0588ee 0xcbc1a74a0b869e) (w 0x282e5058356941b 0x270a4d6c9ad0919 0x144c3c249c38a5e 0x1ae035848e8f0b)) (q (w 0x9aa394c0530e51 0x9ba507c2d502ea 0x18241148a1182ee 0x12fa509c6390c6a) (w 0x26b450ac3950722 0x270e27b89c2935b 0xbfa50bc6850a59 0x11b41fe4a198422))) (q (q (w 0x28760e881609437 0x135250fc0bf07d1 0x163c2f184d3074a 0x288615085d0874b) (w 0x1324511c3a70691 0x231e09288c68993 0x46408b82030115 0x165429789228407)) (q (w 0x242601c8908944b 0x12a4513c5110959 0xc3c2a187bc9453 0x150e30285370566) (w 0x1bca515c51b0bb9 0xb8c1884a2d885a 0x2c426a4a2f91ca 0xf4c3bb40b189a6)))))) (q (q (q (q (q (w 0x150e48385428eef 0x182a518c1d1134d 0xd9438780cf01a6 0x18843334a338cce) (w 0x28de2c788ec946b 0x122a51cc83b07cd 0xbfa51dc427088e 0xf9251ec2a30c92)) (q (w 0x1a8220ac411082a 0xebc1e6835100be 0xc6c08f46a18636 0x3041f34a3f863a) (w 0x12ca521c31d1483 0xe042ee81510a22 0x9cc3e24a45863e 0x119435084a08f8b))) (q (q (w 0x1ce42168725027a 0x108c05a82bd148a 0x28fc390899107ce 0x291652186f9063a) (w 0x2642523c17304dd 0x49c0744a49885a 0x293629b85f69497 0x26da527c3cd0941)) (q (w 0x165448649b78b2a 0xc741448988921b 0x8ec2b3431f863e 0x270e2ca89c294a3) (w 0x294e29a84670bed 0xc6c52ac4f306a5 0x296616285dc94af 0x17da52bc06314ad)))) (q (q (q (w 0x11e42fb4a5b88d6 0x108c2504a5d8a6a 0x119409886a11322 0xaaa350ca3f0e42) (w 0xbec426831f0396 0x16ec504431f85fa 0x298616b82f894bf 0x128a531c05f01dd)) (q (w 0x10243dc4a658786 0x299e16b82fa8f73 0xbf2534c22709a1 0x13d42d14a6b8426) (w 0x1282537c59114db 0x1142004a71827a 0x3742034a7387fa 0x164c20485a294eb))) (q (q (w 0x29e61e384a494ef 0x127a4cac5911329 0x14bc1d24a7b8262 0x9b253ec56d074b) (w 0xd042034a7f81aa 0x1f962be87e48683 0xc7a540c2970fd1 0xc7e16b872d0d7a)) (q (w 0x1af62b9857d14e5 0x1cb609e82bd0201 0x3ba3e2c2bf0f89 0x7e42aa4a8380ba) (w 0x1fe622d87f8950b 0x2a1e22e85c10841 0x2a261cf83a10bed 0x126a545c4fb0b51))))) (q (q (q (q (w 0xb5c1364a8d887a 0x2a4609884a2951f 0x1082549c3dd14e5 0x10b44274a95886e) (w 0xf2c03a809e909f 0x162c13a85a4952f 0xb2c3d6873c9533 0x49c4c8831f0846)) (q (w 0x1a843928a490e72 0x1c3218fca430df2 0x297a18fc31f148a 0x60c27e46a18b2e) (w 0x290e1a483fc9323 0x1002522c7cd09a9 0xebc2504a4987ba 0x2a760f9852c9537))) (q (q (w 0x169254fc5890b49 0x13d454f4a7d94fa 0x2a8e23185f09543 0xbea4eac46713a9) (w 0xf044314aa58542 0x1e64137486386ce 0x24d61758934954f 0x88c0e2885d115e)) (q (w 0xd141ef4aa9845a 0xf7e2cc83ff0802 0x9bc16880a11049 0x1f0a555c26b141e) (w 0x8742a847c38432 0x2ab62ee82b90a66 0xd92557c59509a5 0x136a558c37f0822)))) (q (q (q (w 0x1f3a559c52f0b2a 0x25ca55ac2db05ba 0x30c3054973826e 0x10b44594ab78176) (w 0x10d41ee87f89573 0x3543cc826c8ff3 0x78c14881c49577 0x286a55ec5db0bae)) (q (w 0xfca50dc59707ba 0x2afe06c826f006e 0x1e02560c0d504dd 0x13d454c4ac3889a) (w 0x51c0a084b0958b 0x1eee3dd83f08283 0x23b2563c5190f79 0x1692564c59708c6))) (q (q (w 0x3543c04acb89f6 0x5140a18ac0959b 0x14bc2ca86049583 0x2b4627a8a76959f) (w 0xcac4894ad38b16 0x203426280cb0db6 0x51c0a2814304de 0x2b4c36585a309be)) (q (w 0x1ae42c9858b0812 0x1504363414384ea 0x9dc13a86b10286 0x15f4203414387d6) (w 0x1ac20a3c5fb028b 0x162c2d284fb000a 0x15060a1859307d6 0x50c2a087d10d8d))))))) (q (q (q (q (q (q (w 0x35456141438b16 0x50c56086c28a83 0x1ac62768a008287 0x5040a184ed0da5) (w 0x50e0bd82ac8283 0xaba156c0cb080d 0xabe51788e510ce 0x1ae626a83a7068d)) (q (w 0x5060a0886d0d69 0x176a35ac42d07c9 0x14dc15946c3887e 0x1b1e27a8a7c8567) (w 0xe92365c12705fd 0xa5c4ac43a589ea 0x1b6e1e688f48da7 0x1ef2433c2c50fd1))) (q (q (w 0x1654363486d8b12 0x244e270891c8d8f 0x1eba48ec4e1122d 0x164405847af89c2) (w 0x1ee62c987b88163 0x2ac24acc58f0be9 0x13dc0a14a2f8a02 0x1e1621887848287)) (q (w 0x1ba431c37110c5 0x1634482406f8ad2 0x29f60918a6a920b 0x24ca4b2c58d12c9) (w 0x13944f6493389ca 0x20b60e4882c9563 0x3f2556c4f71559 0x15d426d40fd825a)))) (q (q (q (w 0x10c44c344d789ae 0x1fae1bd87ea89b7 0x150a087c597021d 0x5643e345438b1a) (w 0xf8c3698698930f 0x2092369c4ed0d82 0x7b414280a100da 0x9bc0c58253049e)) (q (w 0x5040b9823b106a 0x62c0e5824e904b 0x20960b9823b104a 0x8ec412801b04a5) (w 0x5cc272818d063e 0x94a412c1590952 0xf4c1f14ac182be 0x25c64b885d695a7))) (q (q (w 0x163c1648a5f125d 0x1aec222844d0e3e 0x4c40834ad58e32 0x10e43ef41df83be) (w 0x2b545664ad78b7a 0x13c451485dc95ab 0xe741a1882095b3 0x2b6438a820109aa)) (q (w 0x14e42c487190d76 0x1c521a1c2770dc2 0x1b841a184f515b2 0x13ec54f434384ee) (w 0x7141a189051043 0x15cc2bd85bf0a36 0x1c6435d87df0bba 0x137c39f43438596))))) (q (q (q (q (w 0x2b543884ad98596 0x162456c85a50b26 0x9dc00286e095b3 0x108c21f871315b2) (w 0x2b5c4a486190686 0xd0c21f871315aa 0xd0e56b89490c32 0x1fea56ac1730bf1)) (q (w 0x18c0754ad98666 0x2adc3094adb81aa 0x2b760a083e307ce 0x2b7e1ed80cf07e5) (w 0x103424f4ae18666 0xa14143826a95c7 0x22a645484c095cb 0x3aa25fc333097d))) (q (q (w 0x16ec4db4ae781aa 0x2bae06783f095d3 0x2bb631b867508ad 0x101a577c73d0eda) (w 0x9ba578c59707ba 0xf8a579c0d70482 0x3545534af58862 0x2be629e85fa95ef)) (q (w 0x165426e850b11ad 0x2bee02c835691af 0x3541fa832d1466 0x74428b4a338282) (w 0x2bf62b084b1095a 0x440068015002d 0x10b42434aff8d52 0x2c0e21f85de9603)))) (q (q (q (w 0x2c162cb8463080d 0x2c1e1e3843d0941 0x174a584c2e911c5 0x48c50c4b0b8546) (w 0x10c02383fe9433 0x2c3e3ca85ea961b 0x50422884530f9d 0x2c4e276834e9623)) (q (w 0x2c56246837b0915 0x226a58bc4e11079 0x504473489b8282 0x95e0a0825691cf) (w 0x1cca300c1410c01 0x50430547338282 0x180e0a086028c17 0x18e2304c1410c11))) (q (q (w 0x50431d46398282 0x18d60a086348c77 0x18c2303c1410c0d 0x5040da46318282) (w 0x1c3e0a0870e836b 0x27723e7c1410f9d 0x50415549dd8282 0x26060a089808557)) (q (w 0x8a24c2c1411309 0x50450942298282 0x2aae0a08aaa9427 0x2ada55ac1411569) (w 0x18b40bc41418282 0x182431c462d8c12 0x2c660ac86e6956f 0x1eda58dc58f103d)))))) (q (q (q (q (q (w 0x16443b14b1d8812 0x4434a4b1f8b1e 0x2c863a98015001a 0xd3a591c60b06c9) (w 0x23a2592c3b1065a 0x158c26048e991c2 0xb7441a4b2784de 0x42c0834b2982ea)) (q (w 0xacc3024105820a 0x16c428987ce8217 0xace2e985d50b66 0x8e0d480230345) (w 0x41a595c5690bad 0x228a0f1c1e503c6 0x93425a48a38296 0x93a596c4ed07ce))) (q (q (w 0xd1426c4b2f82ba 0x14aa598c59902fa 0x5b447f41ef83de 0x2b162c88ac491ff) (w 0x2902599c23b14fd 0x13d40584b3587a6 0x1d1a59bc50d0a16 0x2cdc3a98409166a)) (q (w 0xc144788ac50e0a 0x2ce6030893e966f 0x56427682090322 0x2cf611886ee9677) (w 0x2cee59b87671676 0x2cf259fc16d09b9 0x11343bf4b4189e6 0x24fe1de893e9687)))) (q (q (q (w 0x29fa5a2c2cf1665 0x2d1e12d8a7f8472 0x135c031819d0ddd 0x47c05a832b01d6) (w 0x8e42b2816d04ba 0x142c06a826d04e2 0x11c269419d968e 0x2d1e286850b09aa)) (q (w 0xcac1a287fb0e8d 0x27843ec825a9693 0x9c40c580d502a2 0x5b40cc817f0dde) (w 0x142c1048b4909ba 0x14341ba837106d6 0x1f665a384df059e 0x15940a8894b04b1))) (q (q (w 0x664377826b0316 0x137c382820902da 0x13741a2840c9693 0x142c5a387d91692) (w 0x1f6638282cf0a1a 0x10b43a98a9b069d 0x16343b586b10846 0xd1c1fc83f70b0e)) (q (w 0x137c28683710a1e 0x24041a743f78656 0x1ac4211842d0ea6 0x1d9c195858d0ed6) (w 0x2b432b43f989be 0x143c395825d0b0e 0x6643e640ad8a1a 0x142c1fc84dd1537))))) (q (q (q (q (w 0x1f321fcc50d037e 0xfe426a8b498462 0xc1428681bf0a16 0x2cdc59d87050612) (w 0x13541fb84dc87f3 0xfe45a4850d0a16 0xc243ec80ad037e 0x2cec38283050606)) (q (w 0x1d1a056cb370ece 0x2b42b48599033a 0x1c141818305059e 0xd1453a40ad9676) (w 0x11140ce89e10613 0xdd41b8836b0efe 0xba43b7419d859e 0x1c142c28305033a))) (q (q (w 0x15c42ec876b1676 0x15e4284850f0606 0x7cc295419d815a 0x1dbc3bf89290736) (w 0x9b411482e90d0e 0x12dc167872f04d6 0x15c42ec876b0472 0x64284850f0606)) (q (w 0x2b4122819d0cae 0x1caa056cb3b0e0a 0x9aa0cec5690af2 0x5cc0c7424582e6) (w 0x91611d82448607 0xdac2858235110d 0x63a1fbc50906e2 0x8240b983f99672)))) (q (q (q (w 0x8c437780ad0eba 0x1f642728b3c8fb3 0x2bda056c0ad0eba 0x139418147d982e6) (w 0x221c59c86ee910f 0x201a53ac6ef0412 0x8c453a4b37853a 0x21a643485a894eb)) (q (w 0x2ce653a84f50eb9 0xd1c3a9840910d1 0x13542698b470162 0x14341b8850b1672) (w 0x21a653a875d0b22 0x20fa59cc5950be5 0x6fc3e6822f0116 0x472045c0ad06e2))) (q (q (w 0x4dc045803f0086 0xcac26b408b888a 0x17c11786a8907f 0x2d041af83550dde) (w 0x2a9a59dc8690ece 0x16643a380d50116 0x143426b84d302da 0x142c0568a750eba)) (q (w 0x222c59d408b87ee 0xfde195850b0a12 0x22a445c8a10ddd 0xfac206408b87ee) (w 0x66444543f790d2 0x27842cc84dd02da 0x1d74286820907ee 0x22c26f850b14ea)))))))) (q (q (q (q (q (q (q (w 0xfde1b5837106ea 0x5b40cc83f90ddd 0x1bba1fcc4df0412 0x21a619582311122) (w 0x18ec41143f787ee 0x35422287809117 0x3b402f8afe967b 0xdc41b58121027e)) (q (w 0x2cf42514aff86ea 0x15362a680d515fe 0x119426e8b0d1535 0x21a42a689e10b32) (w 0x29d43ae850d037e 0xdc41ba808b0a16 0x2cea1fbc3f706d6 0x166426e832b127e))) (q (q (w 0x29d43ae850d0a16 0x10bc2eb876a8a9b 0x24fc2438a330846 0xf64397850909fe) (w 0x1dbc22680d507e2 0x2b453a875d1672 0x13742b4850f0a16 0x35422683f50656)) (q (w 0x2c841fc854d0e8e 0x2ce43b7850d07ee 0x142c0568a750eba 0xdac1b883750a1e) (w 0x1f32045c08b09be 0xa5c13040ad8086 0x153a1fcc2f907ef 0x2c43a9854d879a)))) (q (q (q (w 0x21a628685090a16 0x24fe0228041106d 0x1536284850b0a99 0x22c0df81bb046e) (w 0x29d627988a09467 0x11ec021803f1051 0x2abc2cc82ef0f9a 0x70c28584d309ae)) (q (w 0x28cc286837506e2 0x22c0df81bb046e 0xd6e06a835a807f 0x1c645198753089a) (w 0x29121bac08b0ede 0xdd43a38599068a 0xfc28681bf0a16 0x13540b68a74807f))) (q (q (w 0x21a43b3803f0b2a 0x1bbc104850d0a16 0x6fc04581bb046e 0x10441c98b22807f) (w 0xfcc1a780a106f6 0xf4c1f383e307de 0x1bba1bac72f09fe 0x2d41fc447b80c6)) (q (w 0x15e43b783e705ae 0x235c38287330ad2 0x5641c887eb09ba 0x5b40b8815102b6) (w 0x63c0c8835306ae 0x70c368850b08f6 0x824397850d09fe 0xfc377871909be))))) (q (q (q (q (w 0x1bbc44c808b0376 0x1aa21fcc4f7007f 0xbf223dc1290466 0x21dc3b74829824e) (w 0x22c38c87530412 0x235e0de826a90d3 0x16542fd82cf1051 0x142c287875310d2)) (q (w 0x21a604587190412 0x96406380c50cad 0x17ec16782f9052e 0x824285850f0b2a) (w 0x6540be808b0e32 0xc8a32bc03f0326 0x46426980ab018e 0x32c12c825b0ad2))) (q (q (w 0x9c414b82390242 0xb5c530880d05fa 0x64c32b876f05de 0x142c0b6817d032a) (w 0x14340e181bf0da2 0x22c38c803f0412 0x6564ad811e8157 0x1d1c16b81c381aa)) (q (w 0x16542cc832b0ede 0x142c05584d509ae 0x2ae04587190a1a 0x1dac26a85691605) (w 0x20d414b82a102da 0x1424285850f05f2 0x22c38c82090a1a 0x1dbc2ca85fa85df)))) (q (q (q (w 0x142c28782cf05ae 0x2ac17787048caf 0x22c38c865710d2 0x1f6a055c03f09ee) (w 0x13542ca876f05ae 0x11c1a2874707f2 0x22c38c850d0a16 0x11e19580ab088a)) (q (w 0x1dba177c4770155 0x1c6417786579032 0x5b405584450116 0x1664285850d09aa) (w 0xdc4023834707f2 0x142c1fc84d6808f 0x664557865685df 0x143428582ef02da))) (q (q (w 0x111401f808b0e32 0x1aa201fc0470156 0xbf4023c2330246 0x1c6410482d70157) (w 0x1c62177c08b0333 0x11e17f808b008e 0x2d412e819b04c1 0xa5c17a80d501d2)) (q (w 0x11c1fcc08b0e32 0x165c3a385790412 0x22c38c82ef0ede 0x1c6410480ab0ad2) (w 0x1204159450d8116 0xce420b866908ae 0xf6c1f983f10ace 0x1cbc13781770c06)))))) (q (q (q (q (q (w 0x19d40da86350952 0x2aaa159c4ff0c62 0x57c15980d904d2 0x93c12882d102ba) (w 0x1cbc27f82f905fe 0x1d7411d8a0f0412 0x9a60458719007e 0xf4c159c42307c5)) (q (w 0xa843b585df0caf 0x14242878269052e 0x1434382808b0e32 0xbbc3b785970e8e) (w 0x108c2ee42698ad2 0x1424258824d07d2 0xfc3ae84a909c2 0x1c64150876b052e))) (q (q (w 0x10fc2ee450d8116 0xb5c502876e8cd3 0x22c16b87188da3 0x1f6c2f9876e8fb7) (w 0x1f6e285850f059e 0xa5c15086690ed5 0x82428487db05f2 0xbf2334c08b0e32)) (q (w 0x1434365447b88f6 0x1c6410486690ea6 0x11a286c2690116 0x11e04587190412) (w 0x1efc49485271621 0x1cbc27f85af05ae 0xfc3ae808b0e32 0x244c1f682708cd3)))) (q (q (q (w 0x10b421484568fb7 0x99c1f983e30672 0x99e01f875d0ace 0x99c2e485cb162d) (w 0x1f6c0ba86310cea 0xfc3ae84a909fe 0x22c38c829b0546 0x27c43a942679576)) (q (w 0xbd42fd844508d6 0x142c2878267059e 0x19a43b7808b0e32 0x1dac151829b09b6) (w 0x22c38c858d07a6 0xfc3ae84e10e0a 0x8241fc80aa84cf 0x5821fcc08b0e32))) (q (q (w 0x270407445c9803e 0x9b416882f50c6a 0x60c27f81cf01aa 0x11ac24687528cd3) (w 0xbd43b785fb088a 0x142c28782cf05ae 0x99c53f83f89033 0x14343828747008e)) (q (w 0x285450b486984d2 0xb5c40c81d30c62 0x19a443484af05a2 0xfe411c8a0f097e) (w 0x13fc3a3804704ce 0x12a4134808b0e32 0x1d74286870509c2 0xb3c3684047807e))))) (q (q (q (q (w 0x12ba133c50b0a1e 0x2aa1fcc1cf03a6 0x22c38c820904ce 0x1dba023c04704d2) (w 0x99e13382d70b2e 0x142c28785971545 0x12be093877884d3 0x11dc3a985ff0e8d)) (q (w 0x1fbc2d187050922 0x143c2c4881f0bae 0x22c38c85090a16 0xa8417c44918b1e) (w 0x17cc38282cf097f 0x824285850f0fde 0x1dac04587190b1e 0x11e02387670922))) (q (q (w 0x9608180250201 0x22c02381990edd 0xf3443b8752808f 0x824284850b0a9e) (w 0x22c0dd82370e32 0xc0a0ccc047037e 0x13a4248c20900c6 0x5cc4dc880c8a1b)) (q (w 0x17fe15187ce8b47 0xfc3ae850d0ddd 0x99c414450d808e 0x99e04587190412) (w 0x19a619d80d911dd 0x18d409381cf05fd 0xb4416a86690c06 0x99c3a38af31052)))) (q (q (q (w 0x1d74104872f09fe 0x740458719007e 0x11141d7824684cf 0x1d9c2c785f10a9e) (w 0x1dbc2a687530a1a 0x6ec02382370332 0x14240df850b0a1e 0x62a023c08b0e32)) (q (w 0x8240b9830304ce 0x11c26f803f0eba 0x11143bb87468333 0x6ee2f985f70b2e) (w 0xfc3ae850b0a1e 0x6fc167847a837f 0x1bbc04587190412 0x188431a41998332))) (q (q (w 0x10a42e741bf82c2 0x12443ae42378b62 0xb3c52d4247807e 0x9aa23dc50b04cf) (w 0x1bba248c1731372 0x1f6c3ec4247848e 0x1d1c01f875d02e6 0x11ee377847b04d2)) (q (w 0xcc1a9805506e9 0x1aa419985f903fa 0x137c23d83d30466 0x1d4c1348747008e) (w 0x15601f875d0332 0x1543b3858f11a9 0x142c28781990ea6 0x66606587f480ab))))))) (q (q (q (q (q (q (w 0x13ec02384df048d 0xbbc3b74247808e 0xcac2d142ef80aa 0xfc3ae804709be) (w 0x1bbc38c80550ede 0x15e412d43758116 0x15bc12d447b8ad2 0x54423d84070472)) (q (w 0x9140c582970e0a 0x8241ba8a61101a 0x1dbc16b804709be 0x5cc045871900aa) (w 0xfc3ae82ef0dde 0x143622288d686eb 0xbbc377817306ea 0x1dbc16b803f0eba))) (q (q (w 0xbbe045871900aa 0x1bba1bac17304e1 0xbbc06583750156 0xb5c01f875d0412) (w 0x22c38c80550ede 0x2ac0d082808157 0x11e0458247008e 0x70a055c0630321)) (q (w 0x11c3a3875d0666 0x1543b782d7007e 0x1a3201fc08b0e32 0x16bc2e840478c76) (w 0x1424285855080ab 0xa84415408b807e 0x1bbc1d789ea8343 0x13ec177c555048f)))) (q (q (q (w 0x22c01f85090a16 0xdd615e83168117 0x202a2a6c15b0961 0xd222d8c2130246) (w 0xba459c45f98082 0x2202368c50b0a1e 0xb142ee87778846 0xf3c09c83748fb3)) (q (w 0xdd601f837106d6 0x9a41aa83330e8d 0xdac35483cf00be 0x6ea134c3af06e2) (w 0x1d74285850f05d2 0x13dc12341bb8da2 0x142c01f85510aaa 0x9cc1ba42478a12))) (q (q (w 0x1b4628487d886eb 0x27941aa80590451 0x24a43c3826d097a 0x8ec39784ff106a) (w 0x2f405b8a128e8f 0xc4c14b8251165e 0x4cc3a382cf05b6 0x16bc4df8b290ace)) (q (w 0x1c1411d86d10ed6 0x1cbc27f84a906ea 0x1dbc26f83cf075e 0x15443ae87530376) (w 0x1424285855506e2 0x1bba0ddc36b007e 0x15541d781bb12da 0x142c01f855109be))))) (q (q (q (q (w 0x18d20ddc7190a12 0x137c1ab436b8452 0x1aa402f83af0aa2 0x14242858555079a) (w 0x6ee12381bb007e 0x12b2123c0cd01d1 0x93a1b8c4b1143a 0x20b455b4375847a)) (q (w 0x24a417e894f0a4e 0x268439784ff05ae 0xf3e1ab8059009e 0x26aa368c62302c1) (w 0x83c0c847058852 0x19bc1df471982aa 0x1d1e05c80ea8cdf 0x48c3a983cd0d51))) (q (q (w 0x137c4b647d9824e 0x142c2aa83af0aa2 0x1dba3edc03f0a12 0xebc1e68269079e) (w 0x13dc3ae84df0fb2 0x15442aa87db0dde 0x9a6284850b007e 0x1f6413489770ea5)) (q (w 0x14242858555075e 0xbba134c1bb007e 0xbbe01f85090a16 0x284301801f0961) (w 0x1cbc07680ef0f5e 0x22e254808b0ece 0x13fc39980b907cd 0x16402786030e5e)))) (q (q (q (w 0x1cbc27f89e50116 0xedc1b1848e8143 0x122c20987be879f 0x260411480e88ddf) (w 0x199c0458059009e 0x26b41e780a10dde 0x49c39784ff0952 0x13c300863e8117)) (q (w 0xd5a050c21500b2 0xebc1e686a900be 0x1114595881e879f 0x123c246876f0846) (w 0x1d741e787530116 0x137c27b83af0fb2 0x1dac17785510aaa 0x142c28781bb04d2))) (q (q (w 0x274201fc03f0a12 0x10c42e7408b85a6 0x18d40b886028377 0x33c069860a84d3) (w 0x16cc14e85d0819f 0xb4e0938aa481a7 0x22ea177c22904d9 0xf3e06a8031005e)) (q (w 0x13fe0bc86310c4d 0x2962284c3d315e9 0x5b4138450b887e 0x18fe0bb86688a1f) (w 0x19a60f881f50981 0x12c2354c7b507c5 0xf8c1f48561049a 0x1cbe06186028ddf)))))) (q (q (q (q (q (w 0x33c305833b07e5 0x1d7620889aa8ea7 0xf8a3b3c2cb0d85 0x10fc4c9476b86c6) (w 0x1ed61cc89e28edf 0x10ce33186730865 0x25aa331c46b149d 0x10444c046738852)) (q (w 0xf8c19a87eb1306 0xe5c05f83d313d6 0x1f6e3f5848e8fb3 0x1fe165843f00fd) (w 0x1fa3fac70506c9 0x1fe178859b0262 0x17423fac60b0fe9 0xbdc0c748198a2a))) (q (q (w 0x26c40b8804d04e2 0x1f663ec87f2809b 0x1e041e9811f147e 0x1fc379482d81aa) (w 0x184c1b286e909b6 0x28fc30583e30822 0x1e041e9811f072e 0x2e405f80b501aa)) (q (w 0xcd441686ed0fe6 0x186203fc3d3023e 0x24a2434c437087a 0x194416f4877859e) (w 0xf4c3ec811e91ab 0x7123ecc0d50f02 0x18e40e3885d052a 0x7ec291891702ea)))) (q (q (q (w 0x8fc17483130bee 0x159c37a813d0472 0x111c20b84510dd2 0xcec3b583650c12) (w 0x1bb437184a90ea6 0xf4c08f83970d66 0xfc06a8781088a 0x4f421f8ae2882f)) (q (w 0x232c1748ae88ea7 0x11141f587530dd2 0x232e2ca80208ed7 0x114455a83f91031) (w 0x23bc46586f491df 0xdc2af856304e2 0xe5c35987f5157e 0x1bcc22283d3023e))) (q (q (w 0x2e420b86eb0ed6 0x1b8c37687f3017e 0x136c2cd80d50f02 0x105c375876b0de6) (w 0x1fcc05f80b9057a 0x20b437080d50f02 0x174203fc59b00fe 0x184c1f144178b66)) (q (w 0x1fd616b85ea8ed7 0x1c5a416c4bd04e1 0x232e28085071442 0x6d615481b50c95) (w 0x24aa325c2c50625 0x1f62010c0210582 0x1a723ecc0c10df2 0x4c457148ef949e))))) (q (q (q (q (w 0x114c284836492b7 0x1f643f9450988a2 0x49c24747d980fe 0xf4c52086de92d7) (w 0x1fe03f87d91327 0x181240cc2a31031 0x26e62ca853d05da 0xc5a20bc29b082d)) (q (w 0x144439849c1857e 0x642398c5dd0702 0xd5a502c01b003e 0xb2c3984a178cde) (w 0x141c2828566943b 0x54c14f82549443 0x6460e6819084ab 0x17b2024c0810091))) (q (q (w 0x199a519c5b7050a 0x1c4a522c4310852 0xa741ba4a61887e 0x104c14485b886eb) (w 0x30c0ab87c68827 0x29fe2ca8b088b73 0x1d42146c28d0acd 0x35c0534a9b887e)) (q (w 0x2a8e2978b38814f 0x2aae19a805106a5 0x207a574c173098d 0x253257fc5950a7a) (w 0x203c2fb494d81ae 0x2ba426285230ac6 0xfc1714ae982e6 0x71601f81c485c7)))) (q (w 0x21c23d1c03f0f45 0xfc4464871807e 0xae601f82b8911b 0x2382457c03f115d) (w 0xfc47948e1807e 0x1ece01f87b291e7 0x2162290c03f0a41 0x859807e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,99512312578089),(6,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(16,9408947485158948716706),(17,8560118009301034123397),(18,990895282853200005),(31,235),(35,1652879341253935148),(36,7305658333200229924999),(38,468410098126077959),(42,69827377856572),(53,53332488609824),(54,468430992672219143),(55,9335164993771436155048),(63,92367097757783),(69,69826370871355),(73,37480722217145821701881905),(77,936844940499099788),(80,163422896224259110650398244873),(82,155037179535383),(83,3210102791484442050579),(85,57177826205732),(86,95668787273879),(88,9187550532977523703905),(89,14429888659),(103,1842020080779714564),(105,68726724976693),(120,999917878962077719),(126,579422739580840479133940195463),(130,1004423675800354956),(133,631425893670486598187381924002),(135,77078356106898279945904290),(138,69827377741889),(143,5839142982),(160,1842008535035191302),(161,1108012515215138985),(162,9261373532570748764310),(163,631423777755100336306609701014),(176,10773132750418941878276),(180,94569275629700),(181,98967590576260),(188,10847144907794660253702),(191,105014636109975),(192,126455515504774),(200,4021858607171692167176),(202,47833453936662),(204,1013428677844189207),(206,1112492474403037317),(207,73751411787513494880026761),(208,68723839246372),(218,37480611406061045989883948),(221,68727664902221),(222,69825297104947),(223,262460819671553603842240454660),(224,9002857887516893552808),(225,5839044670),(226,102266259734690),(237,1139511872942645421),(239,8302025728452688388244),(241,1067474069577007252),(245,57181517258799),(247,1648378493358686257),(254,56630687973398),(255,15053002578593220976646),(256,42041825443645932683549921937397874850),(257,67102983767830900373586054),(259,6980116497),(271,468400752277372945),(276,218257487486980),(283,8389492827),(290,56629010014249),(291,2147647507),(298,292763115857453076),(299,1751936540138848260),(300,846777897163456660),(305,626468389160121849206078193824),(307,140203706294335),(308,2150098843603384418182525842767876),(326,441397847687389234),(330,1126004373065261234),(341,37480611392548597437677612),(342,9076798001593970114583),(343,77077654945955001257967776),(345,1810514),(348,139100905914530),(356,140204712566957),(361,563003284097843253),(369,1148524020670759074),(375,1787965340110962692),(377,9408974506756511072358),(385,468430989316923400),(388,9076838537839242788999),(396,80273342496835),(399,67),(400,1613956),(401,896305396087570564),(402,950348591616016516),(403,124804368744580),(404,138554371571884),(414,12027736550504854511622),(416,74357129229057803783684231),(417,1139547607808778304),(419,117661570228358),(420,126457663250566),(429,69825297309761),(431,57179973926953),(433,57181182074957),(434,15053020595190753755202),(436,923326993851793540),(437,32038969451239472898433028),(438,932334193106534532),(440,10773366967287184424964),(441,986377388634980484),(442,68723436593188),(443,119860593524899),(446,563017029805285453),(448,9335043396581295685780),(466,140204444541154),(470,127008023109777),(487,5838544903),(495,69823657410009289765077124),(507,9002826357370357186621),(508,57181181812781),(509,999903581619536019),(511,999917878962077846),(514,3285287),(521,15053110685878018875453),(522,6376087572),(523,68726725025851),(537,307041169819187842248950251586),(556,311992929939422362203222278210),(573,1112492474403037348),(580,106115624304785),(584,468430990793490473),(599,53330676457494),(607,562985691710398512),(609,9335151479123860553876),(612,131407277514886),(613,1007636),(616,130857454641328),(619,1071984270166769830),(621,8389460045),(639,262474118076930293647676858374),(644,123315119636695131959779394),(645,139104060448961),(646,122604069830694),(647,11207688214),(651,1639378441399271468),(655,13355376722),(656,105015844151461),(661,1648378493358686254),(662,1648386740299874350),(671,1144045712428351662),(672,8523620439),(673,631425893670486598186979205282),(678,57181181648901),(699,1148557009912430812),(721,4685941425713019625513),(724,136904768684216),(725,12950091770787864870978),(728,69823350775825),(732,3557105669),(740,10773132750418941878293),(750,139104060407996),(752,4026966066),(763,140203706269886),(764,126457663250575),(766,5839044630),(767,20771337592410081520240230993746149422),(768,1769950938648330244),(769,1787965337157812228),(770,1148557009711120574),(771,1751958533056086060),(772,1823994134176776196),(773,1842008532686258180),(774,1220700),(775,9335043399330074755220),(776,8389484636),(777,15053020599040051101762),(778,3219739),(780,981897982156210240),(781,3350811),(782,3318049),(784,3252517),(786,3350821),(788,3252519),(789,134702322122872),(790,252559716987521837668862312452),(791,3350823),(792,1769972931565568044),(793,14352044320389790793794),(794,1783483730447679532),(795,14499618272979467206722),(796,1819512527466643500),(797,1842030525603495980),(799,57181517570055),(800,1053948428160475298),(802,3350833),(804,68725651152941),(805,1139516821348941984),(807,869298094524858513),(811,1810519),(813,3252551),(814,3285319),(815,1139547059999326328),(817,1148541614802862225),(818,14942340130748496445506),(819,14610298737421724516418),(820,468430992672546863),(821,140203236507838),(822,80273342496875),(823,262472305868950137102397882384),(825,8389353532),(829,756685010740740136),(831,864771401797632064),(836,1134987379439861884),(839,1143994578694602878),(840,963850593599782998),(841,1035908187637710950),(842,1008886589873487968),(843,810728206269186100),(844,59380607655977),(848,140204712845487),(849,57178631610404),(852,6980075556),(856,828761845628084316),(858,68725986967572),(860,609136625549358436973200851078),(862,1130525566757953671),(864,57178631610409),(865,1139548161054613692),(867,140204444541112),(869,53330676514864),(872,14905203422929881440260),(873,1139477231681577001),(875,1148554810553598168),(877,1013428677843878033),(882,1117012568181407864),(887,57180779159605),(893,1035926876180766772),(898,1024091),(903,14647138180723541983236),(908,468410098394669064),(913,1013431976714764495),(915,1728604),(916,2147622917),(917,9002857885867424759941),(918,8302025731202339782804),(919,14647012061239258005510),(920,9335043396581295554664),(921,32039596730626465721270276),(923,1116972980930379896),(925,11073814626),(927,846777897162965084),(931,1476550664),(937,9335169517714579046593),(942,778331),(947,1139548161054613685),(949,15053020599039312904258),(951,1139534412930908308),(955,1810485),(956,3557031958),(957,101167217877125),(958,846777897163497605),(959,69827377741886),(960,6308945942),(961,1007708),(962,1024077),(963,69825297276990),(964,491573),(965,9408812373322977894598),(966,56631157776406),(967,5838733332),(968,140203706269907),(969,2147663889),(970,8254898198),(971,1013432525396541492),(972,51682885394454),(973,4161183766),(974,1134995625105686592),(975,6174728212),(976,9408839395470833500310),(977,106115691282594),(978,60480119693382),(979,1148557009576755388),(980,1116981226327769152),(981,1040454673789214919),(982,1148557007965880501),(983,66527365881863),(984,1148541614803321025),(985,1148544913472061602),(986,572025878461669447),(987,1139547611432943800),(988,1121520016703504534),(989,572017632124526614),(990,1148557009576886460),(991,69827176415297),(992,9113790554088039424148),(993,8633945523490613698722),(994,1139516820744904864),(995,3557064724),(996,136905774579798),(997,136905640345652),(998,95668787273862),(999,262470492037476332793191841836),(1000,1121530462735098040),(1001,1098981675520925843),(1002,869299194305118377),(1003,1139548159443738805),(1004,756671264831758377),(1005,468427693735125024),(1006,6979739684),(1007,139104999932085),(1008,105007722922016),(1009,8781695134059420057773),(1010,139102986592444),(1011,139102986543292),(1012,16980222140),(1013,6979985485),(1014,1148554810553598136),(1015,1121531562716209321),(1016,8523702366),(1017,712724),(1018,69827176546369),(1019,69825498669118),(1020,1139534415481462938),(1021,712774),(1022,417812),(1023,70126220762169645747732615),(1024,139104999973045),(1025,999919524538138766),(1026,69823350751254),(1027,4026966036),(1028,69827377725500),(1029,69823350833184),(1030,69823350849574),(1031,12818202662),(1032,69825498636358),(1033,13540387581146570522690),(1034,274854729019115366590001463342),(1035,8191327264457340993574),(1036,68727664549933),(1037,53332622712849),(1038,8781695128560922337447),(1039,1148557009711120606),(1040,1139547611432681641),(1041,1837529677708247086),(1042,58281028919337),(1043,9335106447525834768546),(1044,53330676531248),(1045,4026966052),(1046,499956188252192790),(1047,8389402706),(1048,70124486732194071404748933),(1049,16980336855),(1050,4161183782),(1051,76774980764684476340158606),(1052,130300517498972),(1053,7248609363),(1054,7248609372),(1055,1071984270166507591),(1056,468403501526229030),(1057,11275468809),(1058,76473634987712128990462130),(1059,106115624304816),(1060,114905475416096),(1061,8389140533),(1062,8523227183),(1063,68725986828341),(1064,1148555360443678935),(1065,103912238432348),(1066,6174687285),(1067,869299193499615293),(1068,869298094524874897),(1069,130857454665901),(1070,1148555905367113890),(1071,139652339056710),(1072,4058752127208035762198),(1073,1148556459015676111),(1074,1098981675520925859),(1075,16980222145),(1076,1013431426019229760),(1077,1121523865598214328),(1078,1148557009912430780),(1079,98414814044198),(1080,106115221553314),(1081,29139809910792),(1082,3557105702),(1083,105011884302446),(1084,69827377856604),(1085,1144019866925113397),(1086,572025878662881333),(1087,106115624304824),(1088,753717),(1089,8389402677),(1090,963849490866184201),(1091,56628070391816),(1092,869298093920936096),(1093,33551602663459632861003820),(1094,1135037963551768748),(1095,2147549191),(1096,573481),(1097,22542136033297),(1098,999903583431557270),(1099,139104999612509),(1100,1630249),(1101,314473646127153998484904353836),(1102,9187586568371679527126),(1103,3557081110),(1104,57177826205734),(1105,8634116660276118233255),(1106,434212),(1107,53332488224785),(1108,495453140528119846),(1109,68726725247027),(1110,68726725345340),(1111,103915996954786),(1112,68725651431484),(1113,8389361724),(1114,3557179428),(1115,1121530463204991160),(1116,5570347030),(1117,47833453740054),(1118,2751725590),(1119,29139205685253),(1120,9076770979996205498463),(1121,117661570228391),(1122,7674638263316085088398),(1123,6510329873),(1124,2751725588),(1125,105561505751093),(1126,1148553160883421371),(1127,572024229395554336),(1128,68727664812092),(1129,136905574113464),(1130,14462814842529937571886),(1131,69825297104934),(1132,1121520016703291573),(1133,74357239914028594649227462),(1134,9076811514592278274246),(1135,6979616788),(1136,106115557081250),(1137,1148555360443572414),(1138,869295895300382880),(1139,314470321470415540720478142508),(1140,70730462351584870983385250),(1141,6936804533559010017362),(1142,1148557009710989502),(1143,68010268698582502923993104),(1144,136904701575352),(1145,869298094524874912),(1146,1013428677844271264),(1147,1013428677844263072),(1148,1013428677374484640),(1149,123709555318944),(1150,1013430327178879136),(1151,9076870067985173766183),(1152,1013430876934242385),(1153,9261364506677715837076),(1154,9335043396581497151656),(1155,77078356106882335416688802),(1156,9076843046387410083975),(1157,1148553160883462334),(1158,140204511650014),(1159,8781690634858913120422),(1160,9408911461862038323366),(1161,66527366266918),(1162,57179973689361),(1163,60480119693350),(1164,9408852906269715611798),(1165,8301827554674377588872),(1166,66527836299302),(1167,495453140528414761),(1168,8781650092566125265041),(1169,77078097870502242115002530),(1170,70730462351584870983368866),(1171,6912925718),(1172,69827377872958),(1173,9408947485158747242658),(1174,5172623587369781914494649096257638),(1175,77078097852481245260644514),(1176,69825297129531),(1177,7382818857),(1178,1148555356550946997),(1179,15905652828),(1180,1144034165945630846),(1181,1783486482179801134),(1182,34088216174613),(1183,76774980796219570276008071),(1184,57181114851360),(1185,122604069855270),(1186,572024229395554366),(1187,15089670863666976956420),(1188,16980222133),(1189,1220690),(1190,5838979091),(1191,507923),(1192,794715),(1193,69825498669088),(1194,140204712845502),(1195,1148557008100319422),(1196,1148555360644874430),(1197,1117016417545978070),(1198,50581695807508),(1199,8191210140627239051399),(1200,140204712845505),(1201,468430992672604201),(1202,76473782516606729610182818),(1203,33539064479766),(1204,7674638256168252801157),(1205,53332488618049),(1206,6979977257),(1207,27490542338055),(1208,9335178535360132694036),(1209,1148541612991152304),(1210,549493036850495509),(1211,68725986951200),(1212,16912310332),(1213,14314961665113761153068),(1214,6510190624),(1215,2751725573),(1216,262470492037476332790708486148),(1217,876648),(1218,38085074315869460290191404),(1219,3557105684),(1220,67076786634811),(1221,68725651243067),(1222,1117010915222388856),(1223,69827176046639),(1224,136355080093737),(1225,98967321501736),(1226,1148554809681100897),(1227,8707800048278948495422),(1228,9261364504478491115668),(1229,74960485212607560323203220),(1230,103908211408928),(1231,140200686092464),(1232,572025876515348512),(1233,68725651284027),(1234,59380608065572),(1235,37480722203628425615786028),(1236,563007134267580452),(1237,753755),(1238,3837386691975785865248),(1239,468430990457823264),(1240,2751725575),(1241,14462706768234515324934),(1242,123314344747334449559617602),(1243,1148555359436914878),(1244,140204712976559),(1245,9408947493957323702462),(1246,3288719382),(1247,68726456860749),(1248,9334921797192333525152),(1249,631420755293017883389604470946),(1250,1135029716073300092),(1251,1148545463832150192),(1252,7248609383),(1253,37480722217145821701881900),(1254,57180846399524),(1255,57177826205701),(1256,69826370846779),(1257,990898033511268492),(1258,1148557009711014095),(1259,1148557009576493229),(1260,6912860201),(1261,932341890627543180),(1262,14905446628855839596585),(1263,571992890025566240),(1264,981902380337037398),(1265,69827377872990),(1266,119688342092277903713206338),(1267,9335169513865214394488),(1268,77078097852481246535712930),(1269,655401),(1270,6980165668),(1271,7674638256168252850309),(1272,68725987065888),(1273,77078097870501145153880262),(1274,9076798001593969074199),(1275,9408947485157740609698),(1276,77078097852481246267351202),(1277,122408425186410819356295234),(1278,609136625549340423124380074134),(1279,1148555360443285679),(1280,828761845627945052),(1281,14564376673),(1282,468400752277233669),(1283,4161232934),(1284,140204511772847),(1285,12027745566500739219534),(1286,57181517512783),(1287,56629211316271),(1288,56628204453895),(1289,2150190453584585924434242635448324),(1290,468430992672694351),(1291,2150192938532788860042512372465672),(1292,35738154803217),(1293,1148538315999994054),(1294,1139531664151707752),(1295,753669),(1296,7181320242),(1297,131407076188294),(1298,9408893446911222489250),(1299,15905652834),(1300,15905652839),(1301,139102986404013),(1302,1134999471584419880),(1303,15053034108739421585474),(1304,37480722203628425615786021),(1305,69825297096763),(1306,10810269458237556883522),(1307,1148557009912316094),(1308,7248609300),(1309,563003285842878496),(1310,563000535318634528),(1311,712771),(1312,671797),(1313,609136020754362200886062203014),(1314,14610384314611744227394),(1315,56628204609558),(1316,9076798003793396162710),(1317,53330676203540),(1318,140202632265903),(1319,1013431976714305681),(1320,67076786634805),(1321,140202833731774),(1322,66525151436808),(1323,8120721449),(1324,139104060408001),(1325,140203706294462),(1326,17114456254),(1327,140204713099439),(1328,1139532214645293120),(1329,2147647505),(1330,8302034751047723122833),(1331,69823350931488),(1332,1071984268421734569),(1333,292768063391268881),(1334,1121531563521925336),(1335,136905574113496),(1336,1013431976714698945),(1337,9076798002144061571207),(1338,66523675041830),(1339,1121530463204942039),(1340,1013430876934611104),(1341,123709958095064),(1342,35738288988177),(1343,1148555359436939457),(1344,16980222013),(1345,22542136016913),(1346,1071986467646464175),(1347,9408852908469007302810),(1348,140201759989950),(1349,136903694680233),(1350,1013431976446263501),(1351,69823350849558),(1352,123709958062288),(1353,9076798003793396162695),(1354,9224385468831423414426),(1355,923334691372802184),(1356,1121531562716307637),(1357,139103052849248),(1358,1648386740299874343),(1359,1139547611433074872),(1360,1139547611433066680),(1361,140204511649982),(1362,562985691710398496),(1363,51682885287958),(1364,9408893419422357930129),(1365,57180443451399),(1366,76473266007797407371567266),(1367,9408911461862038323398),(1368,6912548900),(1369,1148545463832068262),(1370,314468809833471633322033012780),(1371,262463237744553761983627837444),(1372,8389402684),(1373,6308945982),(1374,626473226745193404664540151970),(1375,47834259144711),(1376,29140413743109),(1377,69825498636310),(1378,136904701386933),(1379,1148557009576632508),(1380,1148557008301646014),(1381,1121531563521540265),(1382,770135),(1383,140204712976574),(1384,1121530463137833175),(1385,753751),(1386,6912925737),(1387,16980336821),(1388,843863),(1389,5838807060),(1390,32040113257476027610210310),(1391,5839044627),(1392,6912925715),(1393,9150598492536652349600),(1394,4094124070),(1395,5838635016),(1396,9408839333890665005097),(1397,51682885648403),(1398,311992929976338370547801489474),(1399,76771438557433324471173196),(1400,9408839397120100843670),(1401,5838782483),(1402,8389279821),(1403,6308945958),(1404,77078245480481981489201327),(1405,6979977221),(1406,1639378441063784524),(1407,1148557008704356527),(1408,68725987065936),(1410,9408852905719624155286),(1411,123709957972128),(1412,1148555360443572417),(1413,563017029805154349),(1415,69826370846742),(1416,2576128491667288936085707345477676),(1417,8120827974),(1418,53332622811168),(1420,963862685005815845),(1421,1148557009912447198),(1422,9335174032859279843512),(1423,136905774579814),(1424,1008926177124515936),(1426,57181114916943),(1427,495453140527923222),(1430,544994934043156533),(1431,32988906012717),(1432,8560329705974398263431),(1433,5838979125),(1434,712757),(1435,68723436593172),(1436,1148555359906750654),(1439,9076870067985174806567),(1441,572025878663061566),(1442,12818505781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755182,get4 s2755182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209a492c03f1249 0xfc4974827807e 0x3601f800c925f 0x42131c03f04c5) (w 0xfc00a4011807e 0x43e01f810e802b 0x248a100c03f0401 0xfc4b24923807e)) (q (w 0x3f601f80fc92cb 0x27e24f4c03f13d1 0xfc2a149f9807e 0x270e01f89c28a87) (w 0xaba320c03f0c81 0xfc48342af807e 0x289601f8a24920f 0x1f0a55ec03f1579))) (q (q (w 0xfc55647c3807e 0x2aa601f8aa8955b 0x228a474c03f11d1 0xfc08548a3807e) (w 0x42e3088768807f 0x23ca4c4c5b31311 0x3434b4b03857a 0x2c5e16a8638961b)) (q (w 0x2c8e0f981f11251 0xc424bdc60712f5 0x2ad45764b29857a 0x2cee09a8a4e9657) (w 0x1a4a59ec0150d11 0x2d0600680150022 0x17c23ecc1830fb1 0x9cc5814b478af6)))) (q (q (q (w 0x5dc2634b49826e 0x13dc559433b8676 0x2afe11d8abe9697 0x2d361cb8393069d) (w 0x239611888e51249 0x17dc4cf853711c1 0x2c325a7c2e90462 0x2d4600a8b0d8022)) (q (w 0xc325a9c7530dfd 0x1f523e1c7a30f86 0x163415f8865120e 0x3400a867a8fab) (w 0x241e504892e8cf7 0x712526c2ed1499 0x15a43e04b5585da 0x2d5e1cb811e8f83))) (q (q (w 0x2cf600680111679 0x18e225dc4bb02f1 0x1c225acc299053e 0x30437f4b5b8182) (w 0x1e9454e891296bb 0x2d7e19a83f2953b 0x2d860a6814904bd 0x256a5b1c2ed0bed)) (q (w 0x256e222859b07d6 0x2be62ca82ed15f1 0x26025afc0d916bd 0x2d9605f80ed079e) (w 0x1204208831f01aa 0x1fcc569844b0856 0xf4c5ab8aec96cf 0x2b4c218831f0822))))) (q (q (q (q (w 0x1d5c211895a96af 0x2b4a4adcad316ae 0x2d9c4ad85bb112e 0x10b42188aec92b7) (w 0x1fec1cb8ad30822 0x10ac5b287f295db 0xe5c06a84110902 0x4c437f4b578ff6)) (q (w 0x2b8c56986f916ae 0x166c1f58b570dfe 0x1be45698423088a 0x20c04c495b92b6) (w 0x87411381c496af 0x256e59a895a96cb 0x2bb225dc4bb0acd 0x1c2a576c95b0e7a))) (q (q (w 0x1fcc05a80c1143a 0x2bb43ba8ad30846 0x15fc3b3495b92b6 0x2bb61188312943b) (w 0x15524adc95b1599 0xadc4138b650a6e 0x14642eb85d90706 0xd5a5b3c58d0b76)) (q (w 0x8243f04b69875e 0x2dae14f8b2e8fc3 0x19ea5b6ca4507c5 0x7c40bc467b8022) (w 0x33c1c8836496df 0x2fc2468953162a 0x2dc618d844d01c2 0x1f0a5b9c54112b5)))) (q (q (q (w 0x2dd608087c381ee 0x2e405f83350c15 0xf4c3f98b77823e 0x14264ad8a3f0a12) (w 0xc341c4822f00f9 0x1f0c3d18b7501fe 0x9640a4816302ca 0xe2605a82bd025e)) (q (w 0x1f0e1658a1d04b9 0xe24389871d0b1a 0x2dcc28487f3016a 0x2d4c384438980fe) (w 0xfac1c48a1d8dee 0x14242228b730b36 0x1f41e1809c8713 0x12ea0cdc1630336))) (q (q (w 0x9b413785e505ba 0x9840cf819a8787 0x4404383c30472 0x18041b2862706f2) (w 0xc7c33f802b0c16 0xb3c08e408784e6 0x71411c808904da 0x1dc06f8261001a)) (q (w 0x21c003816500f2 0x40407b80f901ea 0xb2c5308131020e 0x2d405c80bf0b1a) (w 0x1fcc38986bb0e3a 0xfac13980d50ff6 0x114422287d907a6 0xe2450e895b08a6)))))) (q (q (q (q (q (w 0x166c1f584450a12 0x1f5a03fcb7300fe 0x21e2c682bf1206 0x1e8a03fc07f1599) (w 0x10a440a4089844a 0x5e4317882281bf 0x12f40f9803701eb 0xf4c1f98b0f04e2)) (q (w 0x1f644ad82d708a6 0xf9c00d83528337 0x12f40f980f4844b 0xb5c2f788d70732) (w 0xf4c1f780350fb2 0x182a07ac95b0f02 0x66a1c4c0b9017e 0x7d4295419b81aa))) (q (q (w 0x1fc0cd80f48977 0x3d60e8824e80ff 0x66e2f581ef05f1 0x21c2284c3c10941) (w 0x2cb459745e58462 0x7c416d8631145e 0x9bc13686270c5e 0x8ec1e983ed0786)) (q (w 0xd3a1e1c453063e 0x35c305836506f6 0x1f641e183f3044a 0x1fc18f83d3157e) (w 0x2b344ad845308a2 0x1fe03f83d310aa 0x239206bc6410625 0x260c03f4225826e)))) (q (q (q (w 0x141c1e98a5080ff 0x7f4380437b8a0a 0x13e435c84d88787 0x1e045b883ee87db) (w 0x74c4bd46b987a6 0x208e49387008fb3 0x22da472c07701fd 0x7f43af48b789f2)) (q (w 0x240e03f83d309ee 0x13524adc12301d9 0x10dc3724a1d8a66 0x127c58383c1145f) (w 0x1cec0d14a3f8946 0x1b54457821d1206 0xf4c475473b80fe 0x9c42b1816d0e76))) (q (q (w 0x1cee16b80d504da 0x892475c5410ea9 0x1cec38d88eb0daa 0x103451f422580fe) (w 0x1dcc1f5813108d6 0x217449a473b80fe 0x89439d48eb838a 0x4a609488a6844b)) (q (w 0x1d5439dc42d1401 0x1292112c22500fe 0x11a44f344a5879a 0x11a437249038b7a) (w 0x1d9c4818ae2926b 0x4c43b882cb0c56 0x240e23485088ecf 0x1d9a1c2c3850941))))) (q (q (q (q (w 0xfac3aa8767887e 0x1b924f3c07f0ee2 0x11145264a0188e2 0x225c24582cb11d6) (w 0x16ec09386d50592 0x3545618773112f 0x279e03f877113ce 0x298638d87a90f89)) (q (w 0x1c6c3ea8ac30ee5 0x279c06a877114c2 0x472112c07f044a 0x163c565411d83f2) (w 0x29861db8a3093cf 0x2afe11284fb0fdd 0x1fca565c0d503f9 0x2afc2bc825f016a))) (q (q (w 0xd92596c2250b16 0x2d7c3164b2f8712 0x8e412e88af03d2 0x3541e9827104da) (w 0x1f0415e871505ae 0xf9c05a80b9017e 0xf4c06a8927163e 0x16440a4858b063e)) (q (w 0x89455f8b2d0306 0x9762058a8a844b 0x1f0e2c580b50f85 0x1c0255fc5731041) (w 0x3544024b2d874a 0x201411886f6900b 0x69e0d381ab02da 0x13540d481fb127d)))) (q (q (q (w 0x111409883ed09b2 0xbc4402811502da 0x1c2c2b6856907d6 0x24940ee831683f7) (w 0x1c0b541dd826e 0x7740c981d507da 0x249c38081fb0dee 0x35435b83eb034e)) (q (w 0x1e385856d0ad2 0x12b421885151621 0x64e3808ad302ea 0x8fc0c9890907d9) (w 0x4540b6826d0ac6 0xc7c1f582d7100a 0x1fc38380d509f6 0x21c20c9c56d0ad2))) (q (q (w 0xf0c48483ed032e 0x1c2c00381930dee 0x35427d86b707d6 0xf4c112807f0e0e) (w 0x2cb2003c56d0ad2 0x1c2b680d5124e 0x1fc11287070dfe 0x10dc21e8014800f)) (q (w 0x249c46987008327 0x89403f870701aa 0x20bc1128709000e 0x1e112870907a6) (w 0x25620cbc0d51045 0x65a0d3c44505d2 0x1c1c0038589116e 0x1bda003c07f044a))))))) (q (q (q (q (q (q (w 0x4c451f4197858a 0x1e0422283eb081a 0x1c13b807f01aa 0x1fc00382770eaa) (w 0x7ee2168ad283ab 0x225c3b8422583aa 0x7545618773044a 0x9dc06a82730e36)) (q (w 0x1e4a0eac07f000e 0xf3434e42258246 0x48409188ee8787 0x201659d869c87db) (w 0x11141f680ed00be 0x1bfc13c86f701aa 0x1c0ea84230e0e 0xfb65698acd00fe))) (q (q (w 0x176a411c43f14f5 0x1f2c38485bb133a 0x1c2c0938423085a 0x9e437b83ed1586) (w 0x1fc00380d50e0e 0x27dc497482f83aa 0x20be4178ad2912f 0x176c477ca5f0571)) (q (w 0x10b43e587090b76 0x24262c786b70846 0x148c31c833b0c11 0x24ac2fb8701038e) (w 0x1ad405c80bf132a 0x122c2228a370e12 0xb3c16882d51212 0x49c385858f105e)))) (q (q (q (w 0x35437b83ed1586 0x75438386b704f2 0x1fc1e9831f000e 0x14ec2ca881e800f) (w 0xcee21e8a2e83ab 0x1e8a1f6c4791401 0x14dc44646b58a36 0x2c32417c8e10582)) (q (w 0xd52484c4370326 0x129c256493f80be 0x7144518a1c92b3 0x23ba4cec57b0b7e) (w 0x10ec5a848ef8b1e 0x8ec54749f7886a 0x28be22981149403 0x135a51bc04f01d5))) (q (q (w 0x5b41374a3f8a46 0x10c421487ce961b 0x2cb617588949623 0x28025a9c2970f11) (w 0xbd45994b7181aa 0x2dce06a87890ef2 0x29ea5bac4f90b51 0x52c0d14b7988d6)) (q (w 0x8c0b54b7b8292 0x5ae2b683a48047 0x1a51fc32b147d 0x10ec3724b7d966a) (w 0x146c0e24b7f886a 0x2c5e1688b169703 0xc425c1c1cf0369 0x2241884b858f46))))) (q (q (q (q (w 0x1e3a044c12f10e2 0x304566879f0902 0x11145a285f48f3f 0x2d162dd858f0f02) (w 0x21542118b530bb5 0xb14361485587a6 0x1774288869896a7 0x9e01380fe8d33)) (q (w 0x248a48ac3bd1229 0xeac47645478a8e 0x2412491c5bb0be6 0x125e15f8263092e) (w 0x270418881db0f45 0x27061a186f683b7 0x224a541c1251505 0xfac44e4893824a))) (q (q (w 0x2e260ac88a4970f 0x1eda5c5c0c115b5 0x1ede37f840b04ea 0x78c0e288891439) (w 0x4f4285857b0b7e 0x1adc16286c3087e 0x2d42c482750b42 0x1624536858911a6)) (q (w 0x125e24b85a683c7 0x1c020f1c1e315b5 0x9d43e1450b9596 0x78c56d83d30a16) (w 0x1b0e59a83eb0f6e 0x1acc3748275092d 0x2cd42c486c30dbe 0x1ba24bcb7d0a82)))) (q (q (q (w 0x2152037c275057e 0x1b0e24b85730b12 0x16441e9806f0a15 0x1be361849716fa) (w 0x22940b781531309 0x8ec137826d0f12 0x2d1224bc06f01aa 0x125c37a850b81aa)) (q (w 0x98a24bc06f16fa 0x1c2c36e8275025e 0x16ec0d3878084c7 0x125c0378b7d04c6) (w 0x16245a9406f81aa 0x125e59a89c084c7 0x142c3b6406f80de 0x150a285c06f1586))) (q (q (w 0x1db4285870304ea 0x1bc38b86cf1586 0x2a6c043450b81aa 0xf4c13a83e7016a) (w 0x21c1bd8702810f 0x21e03787170a16 0x1b3c3c781211709 0x1f0423d80b503c2)) (q (w 0x1c0c15f85d904ea 0x141c2c483d314a2 0x1c5c04385730a0a 0x11f45c3406f80de) (w 0xdee28d82e2810f 0x21a285c5bd0bb5 0x21e03784df0b12 0x1bfc36f81e30e01)))))) (q (q (q (q (q (w 0x169413c8a99166a 0x1bc26f8589010e 0x1bda043c3d31596 0x13c437087ef1482) (w 0x1bc04384df07a6 0x78e2a08b1e810f 0x15cc0f182630e9d 0x1bc27180870b22)) (q (w 0xa54320406f892e 0xcac1a940878626 0x2b3c1bd855083c7 0x1542131ca250a5e) (w 0x13bc374437b8a46 0x1b0e29e84d4892f 0x1d523c7c4ef0dbd 0x2b34222844d0ea6))) (q (q (w 0x1f523a9c06f07d6 0x13b403f47b784e6 0xf8c21187308fab 0x1cc61e983e7016a) (w 0x1c1a3a9c7d50ea5 0x13c43984855966a 0x1bc2398c855057e 0x1dcc42a87310f6e)) (q (w 0x1cc63ea875300de 0x1cc403787d50e35 0x71445186c280df 0x14642ac46c38b2a) (w 0x3e403d86e48e63 0x108203dc101020e 0x3ee2b7856b01f6 0x177a080c4e51349)))) (q (q (q (w 0x28fa210c5bd0872 0x14644b8475382da 0x22261758b548f6f 0x1542451c4f10d81) (w 0x10fc3d34971944e 0x261614b88a28f4f 0x1c024d2c27b11a5 0x2e2c4d289c195aa)) (q (w 0x264c2c4806f05e2 0x2c945558adc9327 0x1cd43b284f107a6 0x13c44c28698934b) (w 0x1bc44d28755087e 0x3ba34cc9930e0e 0x2d624c9c05d0246 0x11042eb49a58c12))) (q (q (w 0x238e16788e2947f 0x93a536c1271191 0x1440c74a9b82a6 0x2aae2c48ac680a3) (w 0x2c72565c46d15e1 0x172c2094add8b26 0x172e09a86628827 0x43a18ec31d0e65)) (q (w 0x13a4181410f88ee 0x198e2cc89fc8607 0x23aa053c241014d 0x5240ee4733915e) (w 0x86174802083bb 0x226a475c2db13a1 0xf6c053489b8fe2 0x20be162882e814f))))) (q (q (q (q (w 0x2af24e8c5911541 0x2592476c8ed15fe 0xedc4d342eb85d6 0x2a8656c86ea93fb) (w 0x2e02578cb350e15 0xae42ed85dd0b7e 0x298e0918a6295ff 0x24d258ec9d10e01)) (q (w 0x17143b3493588be 0xbac567476787d6 0x94a175c5bb1372 0x1744ad49b982ae) (w 0x2b0c0fe876280bb 0x16241e98a6f01aa 0x1d3a4adc3eb0816 0x16241e98a6f03fa))) (q (q (w 0xfac205895b01aa 0x83c51982aa92b7 0x49c41482fb0416 0x1d9435c87f29467) (w 0x256c3aa8773089a 0x14dc1bb892e92b7 0x24be2c7881f0a6a 0x24bc399847906ed)) (q (w 0x2b5c164858f14be 0x148c499492f9292 0x256c497869894bf 0x163415b81c0925f) (w 0x1ef40f08258856f 0x16345b08827038a 0x67415b892305da 0x2b5c0b482810dca)))) (q (q (q (w 0xb2c4cd82c90fd2 0x2d434c806f05e2 0x1be497895b0fe6 0x1b5439983ed16c5) (w 0xe020cec65f0a6a 0x77e21f82cb03be 0x1bc3f982b7816a 0x47441b406f8d32)) (q (w 0x4c449a84a0823b 0x241c23c8b5087db 0x21b455584390a36 0x30435b88ef15fe) (w 0x16ec3f985891412 0x2d742a08af10b1e 0x29bc380465f8fe6 0x1bc381800709c6))) (q (q (w 0x147c0a146998b12 0x2c743808aff0b3a 0x10fc1e9869909c6 0x1bc38180070d6e) (w 0x1fcc06085890cbe 0x9dc1f5825c8a3f 0x1fca12ec06f0a3e 0x97428f82770f86)) (q (w 0x147e42a825d80de 0x1eb41648b670339 0x1b542a082cb0ee6 0x147c12e875500de) (w 0x1bc12e876680df 0x1b0a037c7d50a3e 0x1c020cecb650fc6 0x14bc488425d89ce)))))))) (q (q (q (q (q (q (q (w 0xb260a5814f0dba 0x4400a800d064d 0x167627886de8a3f 0xb1457f82210625) (w 0x1a6610589de8cbf 0x22da0fcc1f90389 0x53c55e46c384f2 0x1f7456047678af6)) (q (w 0x11ac47647ad82be 0x3ca3dec5bb0b2a 0x942079c4190c2a 0x20fc0e1423d847a) (w 0x143c06a8b0f0a46 0x3cc1f8441981aa 0x5e41ed80a70c4e 0x13c02c82850c5a))) (q (q (w 0x9bc573880703e2 0x35418f823b1666 0x143e1ed862c81e7 0x204455387530f75) (w 0xfc416e850e8c2b 0x35418f8abb154e 0x113406a86148a1f 0x1f0e01b83f48c2b)) (q (w 0xbea3eec2350aad 0xe6449d483f824e 0x1c3e1fa87bb0e1e 0x1eec1f881f50f0d) (w 0x1f0c287470f8e1e 0x1e8a287c0d5154e 0x1f0e09c8305118a 0x114442ac3d907e1)))) (q (q (q (w 0xf6e1ed8aea90db 0x22de16e816f1069 0x291a476c0d912dd 0x17c35548ef8476) (w 0xb0c171803e920f 0xb8e29a8b1a807f 0x153222ec45d1219 0xba452e491189e2)) (q (w 0xafc139825a9247 0xc92497c149029a 0x119c0ea493b86ee 0x256e16d863883ab) (w 0x14b24b7c1f30f9d 0x14b6342893313b2 0x1ada0cbc2cb032d 0x1fc43b6486590ca))) (q (q (w 0x12ee25d85e89337 0xd4a17fc08f05fd 0x19d430089df80b2 0xfd41ec839b08ae) (w 0x18fc08f831f10c2 0x115e570833301aa 0x18fe26988c309a9 0x1aea20cc2d70831)) (q (w 0x181c31e4675925e 0xb6c2f6463d842a 0x13d436b48618b6e 0x102436b416b82d6) (w 0x230e0608a6c8daf 0x141428184e90981 0x28262b783fc925f 0x16a2523c349080d))))) (q (q (q (q (w 0x5bc1344a5d89be 0x8b611681c484d3 0x2f4134822904dd 0x245a536c23b016e) (w 0x15e414a491782ea 0x138c4e445798ae6 0x2b0e21a8a7a9557 0xd52573ca730691)) (q (w 0x2c221aac0ed13ea 0x53c2c34aeb8b2e 0xb0c5154587829a 0x28ae03786fc8587) (w 0x1552578c06f0d89 0x119425043a7874e 0xf9c288883a9613 0x20ee3c482970bba))) (q (q (w 0x207a58dc06f13c1 0x441a44b1d8b2e 0xf1c5a84b1f873a 0x29962308a64964b) (w 0x2822561c45b1585 0xcfc5574a098ad2 0x6c0744b458a76 0x268c31a401b81da)) (q (w 0xa9454d4b53947a 0x267627b899c9537 0x3b401780310989 0x268c2ff4b558f5e) (w 0x26f417e45ff9166 0x8fc0178ab696bb 0x9b4138801b01da 0xff25aec94f16ba)))) (q (q (q (w 0x1c425b0c323064a 0x10245454b6380fe 0x2df600286e696cf 0x25b25c2c9950ee9) (w 0x13625c3c6df0b3a 0x2d4226cc14b029e 0xdda5c6c47308da 0x8c45bd4b8f886e)) (q (w 0x4040e6818a96f7 0x52c487410182aa 0x10f45c7418b829e 0x16ae2d58454921f) (w 0x2c3a5c7c4631639 0x28545064b9185ae 0x28561cb87ce941b 0x131a397c0bb0e5d))) (q (q (w 0xf925c9c177066e 0x291a5cac0bb07ae 0x17d42fb857d0a6a 0xe741a44a478b2e) (w 0xafc2c68864972f 0xcb41fa48658d6e 0x30426186b69733 0x130e0a4814d016a)) (q (w 0x304261858d0d6d 0x2e6e09b88f48987 0xff25cec383093d 0x18225cfc5930812) (w 0x2e7a5d0c0b9017e 0x11845394ba388c6 0x29ce22d8a72974b 0x17042e1819d155d)))))) (q (q (q (q (q (w 0x243429784f70af6 0x2abe2ae83f2833b 0x1dd25d3c0b70c01 0x1943ff4ba9885a) (w 0xedc217848e8fff 0x179613c85e49757 0x3b21d5c3ab07f9 0xd52019c04f0066)) (q (w 0xcfc46d435580c6 0x49445348db8b32 0x223e027888e975b 0x2a605480af01fd) (w 0x2aa057c29d04d1 0x116c52440ab89e6 0xe7c1c18b50975f 0x245434e439f8836))) (q (q (w 0x1c243508a2a9763 0x2e341718b509767 0x2ecc55e84410872 0x28ac2dd87cb0d6e) (w 0x10e45a842e38e12 0x28ac1718954971b 0x1bc38442e38e12 0x13441e28b509767)) (q (w 0xf2c04d4bb58aae 0x4b429c8b5100ea 0x11d4042883680eb 0x4b45da80750a7e) (w 0x138c10348378466 0x12dc41988370d3a 0x1c2427d82e305e2 0x2ed2103cbb30dfa)))) (q (q (q (w 0x1e4c34e407580ea 0x108c57f821d00ea 0x32c41984fb0d6e 0x49c38487cb040e) (w 0x1e4e0948bb30dfa 0x2ed403a89db0a7d 0x1a74119812d00e2 0x36c06e86970f26)) (q (w 0x13ec25b8833040e 0xb8c5d986fd0e12 0x14fe1e58730840f 0x1bdc398c2791041) (w 0x1bf42c98709040e 0x36c5b042079766 0x2d421efc3df01ba 0x14fe11983ad0a7e))) (q (q (w 0x2fc068862d15c9 0x3b4108820d0556 0x20a417d894f14c6 0x20cc29f869d00be) (w 0x60c38487030df2 0x1bdc09382d70e02 0x81c38086c309f2 0x1bf4171870b0f96)) (q (w 0x14444ac42079766 0x84627a854f0162 0x14cc57f84411719 0x84229fc6b70a62) (w 0x1b7c031859d16d2 0x1c243e5853f040e 0x14fe3ee869c8423 0x1b7c5c38915075e))))) (q (q (q (q (w 0x1b7c27589330a46 0x81c10887010b42 0x2ec409c864e8f27 0x13ac37b81970f26) (w 0x81c36f82110e02 0xe24077464f8e12 0xedc19b895306ca 0x1e4e5c388910762)) (q (w 0x1be4031864f024e 0x1c04171870b0e06 0x193e10386df0422 0x18c38186f90f25) (w 0xb8c38581270dbe 0xb8e1088701040e 0x1e4e25484eb0989 0x2d423eec6b70d69))) (q (q (w 0x10842aa857d0756 0x8d418987dd0bb2 0x24541d7869d0272 0x5cc3c9832b170e) (w 0xb8c37b819710ce 0x84438084eb0c9e 0x1bf42c982070dbe 0x4e63e587091766)) (q (w 0x23dc4fb8a7916a1 0xf0459242079586 0x102409882068423 0x4e437f87091456) (w 0x2e7c5cb84a28273 0x10242c98461174a 0x2c1c484849e85c7 0x119409883ab91ee)))) (q (q (q (w 0x193e13c8b748843 0xd4a210c4090841 0x4cc18a47dd866e 0x21fe174887e906f) (w 0x15ac2c782e713fd 0xb9c470887e85cf 0x21c2173c7070d6e 0x1c1c2c786b70a8e)) (q (w 0xb9c383858f0b4a 0x163c48580b085cf 0x21fe11f82688a8f 0x289427a882f133d) (w 0x9e436f89c10d6e 0xb9e38386fd05ce 0x163c417c4770041 0xb9e38382e70d6e))) (q (q (w 0x242617385410e15 0x242e16d82dd12f5 0x173c2e985150efe 0xbc42d78703122b) (w 0xb9c38587070272 0x2706216813892b3 0x28224ffca6f0e0d 0x256422289ff1132)) (q (w 0x1b7c48486fd1382 0x205a4ffc70704f2 0x13142f38a798656 0x5cc27284a91266) (w 0x256422289ff0e02 0x1b7c48486fd1382 0x1c1c173870b04f2 0x32c45c83e28bcf))))))) (q (q (q (q (q (q (w 0x10b4262832b0806 0x5cc2c985a70ade 0x1bf245cc4a90272 0x179c38388b915aa) (w 0x22e447887009173 0x1c1c52e85e70e0e 0x2a2c36f48b98bce 0x179e38385e71172)) (q (w 0x238416085331119 0xebc1de853e8583 0x4e44f185231602 0x1c2c38385e70b42) (w 0x3e408d453f85ce 0x122447080750106 0x1d635b82350266 0x1d603a81250d39))) (q (q (w 0x229c34e88530911 0x16bc29f844500ea 0x1c2c2f385a1085a 0x1d6383813905ce) (w 0x2d42099c51106f5 0x44c07c87c30796 0x1adc3d1807313b6 0x3fa089c307060a)) (q (w 0xc0403981130c1a 0x1d435b87a3060e 0x1d63838139085a 0x10b403a8bad0d39) (w 0x238203ac7070272 0x4bc089c8f30442 0x1d435b822190e2 0x1d421086fe80eb)))) (q (q (q (w 0x2ddc56d40758e0e 0x1be4569843106ca 0x114c22881390e06 0x1d437e8acd07a6) (w 0x1d638382e70e16 0x1adc03a85e50dbd 0x13cc03f40758e0e 0x9c2180c07505cf)) (q (w 0x1adc41742ad855a 0xc0437e870b0b2e 0xc1e07b80fe8603 0xd221bdc12501dd) (w 0x1a5a29fca1b1526 0x2c7c1ff45e781b6 0x16402786028f87 0x19c117809890a7))) (q (q (w 0x3741b6827f00e2 0x216420783ff01b6 0x49437b869d032e 0x1bfc1cf86b7024e) (w 0x166c1d1839d0242 0x125424c8206832f 0xebc0cb848e840f 0x65e515847d0846)) (q (w 0x28ac0cb82070dfd 0x21220cbc383171a 0xe8e37f82078846 0x1c2c43c81331251) (w 0x4ce26f82cf05d2 0xf940d285651619 0x3fc06480b50052 0x20c06588e10152))))) (q (q (q (q (w 0x46c08c8095012e 0x137c35b822f0266 0x49434e81270dee 0x110c20f83a30242) (w 0x1c24211839f0706 0xa63c786ff032e 0xa601484370421 0x16641fe832b127d)) (q (w 0x1a7420e807f0dfa 0xebc24a83cd0422 0x1bda04ac029073e 0xcac1a7409792d6) (w 0x1074207859907fa 0x166c1d7839f0052 0x2540cb83830886 0x2a603f86fc812b))) (q (q (w 0x45a04ac029012a 0x1165cb80450102 0x3fc48580b512b9 0x21e4038829703a6) (w 0x37438583731012 0xffc50d80cb01b6 0x2d4420f840f008a 0x494093869d078a)) (q (w 0xe0c1cf86b70e06 0x123c090847d0b36 0xebc0cb8709012a 0x12641d540458846) (w 0xe7c02286ff092a 0x2563c8878a808b 0x2a2064c2d71215 0x1bfa014c029008a)))) (q (q (q (w 0x11637f8211086e 0x2561d0839d0129 0x11206dc12712ed 0x1d437b8127040e) (w 0x2842014c029008a 0x3ec5c0404580da 0x2d4421c8aff0bba 0x1b635b82b90fd2)) (q (w 0x28ac4ab8b1d040a 0x46657e83e681f7 0x2c7204bc7eb012d 0x18ea099c53508e6) (w 0x29642db86f705b2 0x108c1cc85ef0bd2 0xec43418487069e 0x1be44d38517089e))) (q (q (w 0x65e28885c50e06 0xd3a103c4bb0bd9 0x113c1d885e90732 0x65c1bc8b8c85b3) (w 0x20f4354895103a2 0x27dc37f80fb0e16 0x4e438384ed0846 0x25c0cb439f8b8a)) (q (w 0x1aa428881d114b2 0x4e438384ed107a 0x121407640978b8a 0x13c1a98357006a) (w 0x2fc2ad82d91302 0x1be40cb8a39095a 0x1c1c27689510e06 0x65e21585c50272)))))) (q (q (q (q (q (w 0x14ac1ab847f0bd1 0x18dc4c08685009e 0x12b405f855b05b2 0x1c0c37c8a391392) (w 0x4e438384ed12a2 0x1bda1d0c42b0b8a 0x74c0e68a590d96 0x65c0d683a10a22)) (q (w 0x3ec3858951012e 0xec42434097873e 0x24521cfc44f01f7 0x19c4b443a38b5e) (w 0x2fc18e83e28757 0x107e2cb89e8883b 0x11dc06e82e912bd 0x110e09081250d3a))) (q (q (w 0xe8a24ac12714cd 0x3742f34499824e 0x179e0e784b48977 0x25ba1d1c1150745) (w 0x24a41368271047e 0xe8e1d18449156a 0x122a24ec1350939 0x17c1e144998932)) (q (w 0x8b21e1c3af06ae 0x26e03889ef0136 0x1254116c1cb05f9 0x17a609382d716ba) (w 0x2d72341c597105d 0x81440f478b8396 0x8162dd85f5157a 0x7e2424c0bd174d)))) (q (q (q (w 0x1f1a0ebc29103ae 0x22fc0fcc0bd003a 0x229e42180ea90b3 0x211245cc06314a9) (w 0x1bc373484587ba 0x2a60548706917f 0x1f62478c06f0e91 0x173c2e98285850a)) (q (w 0x2bdc1f881f10aba 0x29a3ecc0d51576 0x39c32982df0516 0x2dbc2478629024e) (w 0x25340f88ae10696 0x29e1ed844d15e6 0x76a145c13f14c9 0x204a0edc137057e))) (q (q (w 0x20242e8819b06fe 0x16bc2e984110b5e 0x66e494877f0736 0x1aca1a5c56516bd) (w 0x62c27b832b1122 0xdda0c5c2c90a5e 0x161c42283d10f6e 0x1bc348814f029a)) (q (w 0x53e009800b001e 0xf6e1f484231075 0x53c2c686b709da 0x1a442cb81330986) (w 0x2c00985bb00de 0x62c366414f801e 0xefc1ab418b8bc6 0xfa41eb842d10a6))))) (q (q (q (q (w 0xcdc1c48a6307ce 0x18dc3388685153a 0x12a4506866706ca 0x13b40c584db0e0a) (w 0x62e2f186bf0d9e 0x1b622c3c4631675 0x1b120c5c14f0316 0x1aec276818b00fe)) (q (w 0x9b45b7826e8317 0x2e841eb83e68c53 0x187c31182570ca7 0xfa235fc04f00b2) (w 0x2fc301441d883a 0x11a366ca450172 0x1742023c1ef109a 0x73615182f9039a))) (q (q (w 0x1b3e3bf81f513c5 0x1b0a3dbc0f70235 0x162453746c38b12 0x19d62c686749027) (w 0x1d9a46cc27511b1 0x10fc59d456d8ada 0x24261ee8a728ecf 0xd4a04ac4730129)) (q (w 0x15cc4ce490b89da 0xf7e2cc83de922b 0x222a142c5010509 0x1394080488b8a06) (w 0x80626c82008203 0x2d5226cc61116a5 0x30441d493f89c2 0x11762e0845c9077)))) (q (q (q (w 0x28624a6c43714e1 0x11ac0ce49598546 0x21740fb84d492bb 0x200a0fbc5950af6) (w 0x1061a380110082 0xd1e0908423093d 0xd3422280ed07c6 0xf4c08f80d5159a)) (q (w 0x166c1f5840d00fe 0x1540e8882a9007 0x3441c4482b854a 0x214c4afc0ef01da) (w 0x25a622789e506ca 0x13c11489811495 0x199c1b2895f00b2 0x25ae2158425024e))) (q (q (w 0x13c3058389048d 0x1c42123c95f00b2 0x259a4b7c71b1006 0x9d45944287850e) (w 0x12e625c811e92cf 0x15e02b80bf01d5 0x23d62328b9d11e9 0x1d9a4cec43f0949)) (q (w 0x1bc3a149ef88ca 0x1c8e230872293ff 0x15cc1b386bd1485 0x14245a04a118afa) (w 0x27fc419843f078e 0x4c4232843f0942 0xe5c3da4a1993fe 0xe541c989e2872f))))))))) (q (q (q (q (q (q (q (q (w 0x286e09087788f6b 0x29241ee8109150d 0x126c04a8593167a 0x17d2084c40908c6) (w 0xffc5d1857d021a 0x290e23184090b26 0x102436b85451519 0x151623185930be2)) (q (w 0x15142b7810d1231 0x118c2c985f50812 0x132408685f68a8b 0x15f435e86d71232) (w 0x102452185450ad6 0x25454844c988c6 0x118c2048437167a 0x1514084849e8a8b))) (q (q (w 0x128a084c4630812 0x132424fc49f0706 0x42620484630212 0x199c18e88530fb9) (w 0x13261ea83d7141a 0x15162cd862b16b5 0xb8c2328ae71411 0x102425b856f0ad2)) (q (w 0x1f2c50d89270e96 0x1dd450087ca85c7 0x193c38e462b8212 0x1d2a315c4090c56) (w 0xb8c3b0862b0fe6 0x1fca171c6f30a8a 0x1ee43a5454596b6 0xb8c065856f01aa)))) (q (q (q (w 0x18ae06a874a85c7 0xf4c46981fd0ec1 0x2d9c315874b05c6 0x13ec53b41fd8de6) (w 0x1b5e37982e30c57 0x9dc36b85450e95 0x1dd20fec6f303fa 0xd6e222846b06b6)) (q (w 0x9c411f871904d1 0x2e42a2c4f104da 0x3540318adb017e 0x7f439c876905ae) (w 0x71c29e885c8daf 0xb3c58b85f50bee 0x1d842a283350c12 0x2b6c08f80bf0172))) (q (q (w 0x1da406a8ad500c6 0xd6c0fe86d90e72 0xf4c36b87750b1e 0xcac232881686b7) (w 0x29bc3b081730f26 0x1dd416b840903fa 0x4261ad874b0212 0x4241adcb890f95)) (q (w 0x23d43e1410983fa 0x2ebc3ce84651736 0x9bc38e847d0196 0x102446c87090476) (w 0x1c7456a874b0b26 0x7f40b984b70212 0x1f2c13a85a68a7b 0x42438e8b890272))))) (q (q (q (q (w 0x7f429e87610b22 0x70429082588a7b 0xaf409e8967062e 0x4e413a8adb016a) (w 0x10243a5835b1716 0x60c084871d0a7a 0xa344a7410983fa 0x181c12b823f0146)) (q (w 0x7c0e883710c3e 0x28e25489ed1392 0x1eea0e0c0f91529 0x72c41f41fd897a) (w 0x200c3b8428d9052 0x1da435c435b8212 0x14f61ad8757089a 0xd41c884251301))) (q (q (w 0x2c5424687810916 0xf4c39c876907de 0xfbe05f835b0eae 0x33c076834d0bf9) (w 0xfbc225876b00fe 0x1ce43b487f3017e 0x1dc41ad875707a6 0x13442388b3c819f)) (q (w 0x248c4708537149a 0xba436c8489046a 0x1c7409286ad09be 0xd6c3ab80cf024e) (w 0x1fca067c77100fe 0x33e06787750a7a 0x1d5c222844d1709 0x1d8456680cf06b6)))) (q (q (q (w 0xd3456a86f2869b 0xfbe2978546869b 0x279c2b581a7019d 0xd6c3ab844d0eea) (w 0xd345b9871d04f2 0xf4c06a83f1019e 0x279c2a08774834f 0x69c09c87cb04ee)) (q (w 0xd6c3ab80cf069a 0x20f44fe848e819f 0xd362b58998834f 0x2692029c0530429) (w 0x7ba1adc31f10b2 0x25140bc862f0d1a 0xaac1448ae50116 0xa6c4a280468117))) (q (q (w 0x72c16b85af1252 0x3441ad81cb0116 0x202c426831f0bd2 0x49c24a82d7129e) (w 0x7be27089c88117 0x97c2f98239101d 0x5cc5588151069a 0xf9c1bf831c84bf)) (q (w 0x2d44e4834d87d2 0xcdc197825f02b6 0x2e243c986fd1562 0x178c3e481730e8a) (w 0x167c2d084eb14be 0x97e0c184b709fa 0x1e921adc7450699 0x12562788525065e)))))) (q (q (q (q (q (w 0x1254278835b1391 0x12564d384ac86b7 0xd6c3a6825f0fd9 0x1bf42c584f10a9a) (w 0xcdc254840d1712 0x162c46987431122 0x97e2068b890dfa 0x28e21adc54d0639)) (q (w 0xb2c2ee851109e2 0x1d2c21f8b890dfa 0x10c433744eb8816 0x19c402e83be89fb) (w 0xe4452286370452 0x153421889eb1122 0xfa41f387050ac2 0x1c843a2847d09e2))) (q (q (w 0x13f621484fc8a7b 0x13ae275853d0815 0x13ac388827504bd 0x97e5c486fd081a) (w 0x7244de8091042d 0x91c0b8818f031a 0xd9430182290c8a 0x27ac44883910cce)) (q (w 0x77c3a584db0e0a 0x1d1439080050e82 0x2d403184f10306 0x30437e80b9017e) (w 0x3b401a8388842f 0xd9433781231326 0x136c38289eb0722 0x13ae03184f11172)))) (q (q (q (w 0x14f64ee82691141 0x2e403180e10a89 0x1c140524547817e 0x180c30b854701da) (w 0x1c6458b80bf0172 0xa3c5d084f100c6 0x2c5c29e85b3047e 0x13c403187190e8a)) (q (w 0x1c845d080bf0172 0x151c14d853c8a8f 0x1c643a287211742 0x2fc05c84f100c6) (w 0x14f4068804c8a7b 0x11a44f0404d89e2 0x129421e84370946 0x264c09086a5079a))) (q (q (w 0x18c026825f01de 0x2e2437e80050e82 0x4844ce86a4809b 0x18c12f80ef1326) (w 0x2e2437e80050e82 0x1d2c15b804d0e96 0x143a08183009a 0x27aa026cb890dfa)) (q (w 0xfa4211813d1202 0x2e2437e80050e82 0x97e026871104be 0x13c42b089bf06b5) (w 0x1360268216856f 0x97a0ffc38903fd 0xe2c194404d809a 0xfe402a41e583ca))))) (q (q (q (q (w 0xba433542178a2a 0x165c35b802084bf 0xe2e2328b9e86b7 0x6ea1fcc4210df9) (w 0x2cfc0c641bb8a26 0x13c4488815b094e 0x148c2d787f482b7 0xcac5a584d70e16)) (q (w 0x1d437b813907e6 0x63606a816d0b36 0x4d41e686570941 0x17422286ff0d3a) (w 0x1b1c3858115089a 0x1bdc09c8ad50e02 0x1d40c1827b01aa 0x12e413844218b36))) (q (q (w 0x129616b80d507a6 0xf4c27d818d04e1 0x129438082d701aa 0x1d437b8703000e) (w 0x12dc37d40078b36 0x2d2c249881c831b 0x674363816b0a5e 0x1adc195818d0e02)) (q (w 0x1c38587fb09f6 0x1c21086de800f 0x63609888f8800f 0xfe2210c56b0be1) (w 0x2e8431c4007800e 0x124e123836487f3 0x129600389c10dfd 0x1ac24987050271)))) (q (q (q (w 0x1be438184a50f0a 0x1bdc00386ff024e 0x1e09c859b00ea 0x81a03ac85301d9) (w 0x174a09cc6650d16 0xa162d78879050a 0x10cc2da84111135 0x19841c8833c894b)) (q (w 0x38c1c4835306ae 0x1afc2b083708713 0x12e607783e700b2 0x56a29ec05b06a5) (w 0x16e29e805b0656 0x7ba29ec5e30601 0x10fc2ee85478a22 0xdc22c7c0070e0e))) (q (q (w 0xdf4243459f8d7e 0xb14479437d885e 0x1c35b827f085f 0x8a41d145a7825e) (w 0x126422486f90cce 0xedc4b643a38e06 0x113c50f83a28bd3 0xe8e21687030932)) (q (w 0x15941f480c91279 0x10b43818bab15ea 0x173c0e983a303a6 0x10b41d1c5af0ba6) (w 0x1c2c2d387090bfb 0x14f637f86df0a7a 0x1c383878f0151 0x9bc4fa84c48153))))))) (q (q (q (q (q (q (w 0xf8c2b283d10ac2 0x1f3a262c42d02e6 0x9ac16a82f51282 0x2c2c3c2805b04d2) (w 0x15741ea83d71162 0x1c0429783e30aca 0x165c23b859d098a 0x2a437c87030e16)) (q (w 0x1bdc36f842d1346 0x253c4b4405b8bfa 0x1c0c0938a330bd2 0xb5c3fb84f30df2) (w 0xbd636f80070e0e 0x4cc350847700d9 0x16c38482f50e16 0x1bfc29e86f70152))) (q (q (w 0x2a61cb881480b7 0x1bfa17ac1730201 0x24f40d343a38746 0x1aa41f181d10aca) (w 0x1c1c37c84ed07d2 0x1bfc3fb839f000e 0x13b438341a78746 0x69c41e83a3800e)) (q (w 0x287c0e881be834f 0x60c381883d0d52 0x13b416e82db00b6 0x69e0038707034e) (w 0x1bdc093894112d5 0x1c2437c870314b2 0x69c211842d0746 0x6b40cb41bf8dfe)))) (q (q (q (w 0x10b438485110742 0x65e37f81a7037e 0x1bfc22580d51731 0x182c0538ade834f) (w 0x35407683cf0036 0x29e5a786f68037 0x1be4381801b1369 0x28ec0d3805b0306)) (q (w 0xfac51587090dfe 0x120c09387d88037 0x1c2437f87030036 0x29a00dc3eb1456) (w 0x121c2478445024e 0x1c2c02d86b70036 0x1c2421686ff032e 0x6e37f83eb1456))) (q (q (w 0x1c2a053c3fb0d2d 0x6c37e819712c2 0xeac25d80a6834f 0xebc34e82e9045e) (w 0x121c09081250886 0x1c2421689f108ee 0x1c2c02d86ff034e 0x29e00d86fd032e)) (q (w 0x122c24683b112d5 0x1bdc09386f90e06 0x24fa053c6ff014e 0x136450986030ac6) (w 0x2e405f8a3d1346 0x139c0f5412587d2 0x1c0409282d505fa 0x116411b85111386))))) (q (q (q (q (w 0x2eac06d83af0726 0x1be438186b7085a 0x6c0cb870b00b6 0x1bdc09380a7088a) (w 0x16e00387070dfe 0x65c3858133012d 0x29c222801b0dfa 0x16e02d87090dfe)) (q (w 0x1c2c00d835b0df9 0x16c0538445032e 0x1be438184ea8037 0x1c1c36f86f708fa) (w 0x107202dc01b000e 0x15140688395094a 0xb5c4a7852302b6 0x1e0c2f5409780c6))) (q (q (w 0x1c6404b8391094a 0x22645c3890b0fd6 0x1c0c380859900b6 0x1bf416b847d0df2) (w 0x13cc37b801b1006 0x1b7c03180070e0e 0x18d42a68228812f 0x7241058563047e)) (q (w 0x2ac4181880d04e2 0x13cc031809702e6 0x1b7c16b86f90e06 0x25e00387070dee) (w 0x5cc2748a790b45 0x2e3c51540a785ae 0x99c00d41258036 0x49402d870882b7)))) (q (q (q (w 0x16e04b870b0a5e 0x258c37e832b1609 0x9c42b180cb01aa 0x13a40ad879104d6) (w 0x5cc23580070e0e 0x15f447141258036 0x1bf41358597160a 0x32c06a832b0ac6)) (q (w 0x148c59384c70982 0x13a40b9801b024a 0x16c38080070e0e 0x16e36f80970e16) (w 0x14d429b806d0e11 0x2012036c01b08c6 0x28c20e8a630846 0x26fc3d28175065e))) (q (q (w 0x1be438184a9123a 0x6c231805b0306 0x1c1c12e8b930dee 0x60204bc701000e) (w 0x148c04b40398072 0x97422b406d80da 0x1bf4380801b08fa 0x1b404bc0070e0e)) (q (w 0x178c04b406d8bc6 0x155412e8a28812f 0x170c2e08b650422 0x25c23185970be2) (w 0x1c1c00d86b700da 0x1b6380805b000e 0x272428883c30aa9 0x97438080978036)))))) (q (q (q (q (q (w 0x1a72092c0070e0e 0x824119880b0246 0x4940adc6f700b6 0x70a092c06d0e16) (w 0x3841f34181905a 0x17ac14b855d05f6 0x24a4384858f1722 0x1c2c16b81250a46)) (q (w 0x1bdc00d870100da 0x3441c484ca80db 0x49616b8b910bd6 0x49429183c30aad) (w 0x1be4037815b09da 0x1b427b84b70036 0x1c38386f700b6 0x9c407087fc824b))) (q (q (w 0x11c0f9880b101a 0x11e1cd82d71116 0x6bc4d1843101bd 0x7343bf839b008e) (w 0x49438485af1252 0x1bdc37c870305ae 0x1c2a023c06d096e 0x16c036804712ba)) (q (w 0x2baa023c01b0d6e 0x6c02382110b82 0x10742118a7080b7 0x12a44df87a5065e) (w 0x9745c9801b0e06 0x1c2438080070e0e 0xa4291853513ee 0x1bf423186b7033a)))) (q (q (q (w 0x1c2c00387071006 0x6c02383010dbe 0x6743808231012e 0x1c1c40186fd08c6) (w 0x1b7c38586b7000e 0x1b600d80470602 0xe8c036805b14e1 0x1c2c40186fd08c6)) (q (w 0x1c383801b008e 0x6c538804680b7 0x2a2036c01b08ca 0x1e34367837907b2) (w 0x1e5c1f883f513c6 0x1c2409b84a1088a 0x1b437e8a2b01aa 0x6c02386f90e06))) (q (q (w 0xe8c00d83c300b6 0x25e0688a3680db 0x2a6036843f0035 0x1554189852310ed) (w 0x21e413f85110462 0x16bc2e9829711e6 0x1adc09b80a90e12 0x108c02d801b008e)) (q (w 0x1e003806d0052 0x17e200dc31d07cd 0x119c28440298752 0x8d44428302808f) (w 0x2c6445a405b8412 0x1ad42ee406d8476 0xb1411883130d8a 0x1b9a036c77700da))))) (q (q (q (q (w 0x37e3e280a9809a 0x2782092cacf0e85 0x1a0adc4350876 0x1b144704197857e) (w 0x8fc16d828e833b 0xd2c47641a78b6e 0x6fe0a881e6835b 0x21c20f5c24110fd)) (q (w 0x33c3a541138226 0x15c42b580868423 0x8be18582c0810f 0x8a20e0c45f0381) (w 0xa744c5423590b2 0xa1c0f88b828483 0x292212ec26f04da 0xca2133c59708da))) (q (q (w 0x200c3a64287870e 0xafe40189e0851f 0x1a160c8030e85 0x1bc3a0430192ca) (w 0xc2e2048ac28607 0x18ea194c1090ead 0x2e2445f434b8546 0xcfc23a840686b7)) (q (w 0xe5600280068713 0xe8621e84370019 0xe8e297857b1671 0x88e0db82231119) (w 0x1fba1d4c84f0729 0x1a1d5c4f90b22 0xf0e3a683ab166a 0x2b4a1e7c335165d)))) (q (q (q (w 0xcb419a8603148a 0x2b6c08f80bf0172 0xf662c58a6e823f 0xfee218842915dd) (w 0x33c1fd8ad30e99 0x11f43a6832d00de 0x1e041ec885f0816 0x1d321fdc74d01aa)) (q (w 0x1bd41fd80071716 0x102432743c38786 0x1b0c441877487f7 0x20cc1d689388887) (w 0x1fa4077805f0d5e 0x1dd43c480c1052e 0x1c7c1e1884f024e 0x110e5c486f50886))) (q (q (w 0xfec409887b05c5 0x110c3ac84090c56 0xb8e1e18b890dea 0x1c2c58ad10785) (w 0xfac00243fb85c6 0x1d6417180070786 0x1fbc00343c387f6 0x13e42c882e307f7)) (q (w 0x2152171c3c30dea 0x8640d143c3888e 0xcd41fa444382f6 0x11dc1ef40d981b2) (w 0x111e13b88d287bf 0x9c20b5c16b05c5 0x7ae18f826d03d6 0x2be18f82a5015d)))))))) (q (q (q (q (q (q (q (w 0x1cfc003424f849e 0x2ec06180ae8897 0x119e0ac86a888af 0xb8a241c4711329) (w 0xbb408d44a587de 0x1cc39940838106 0x2c5a07fc08301fe 0x64c191411b9742)) (q (w 0x3449d41938742 0x12ee23c85f085db 0x1d021ecc3d9000d 0xf2424e44c196fa) (w 0x13161cd85aa8793 0x1fdc245844f0925 0x1c42263c42d0f0a 0x24dc2ec44cb80de))) (q (q (w 0x80426984230af6 0x2b5c59087ab0a62 0x1ba427882cb1292 0x164427a89d104ee) (w 0xf6420480070b16 0x2b44a1840689d7 0x5b426784cd0446 0x164426b84d30b02)) (q (w 0x1fd429181e309ea 0x1a9c03184f10b5e 0x102419486e90246 0x11dc5a340ad87b2) (w 0xb8c0f1c3a50a5e 0x78a056c591015a 0x160415641e38b22 0x88e26b84d302da)))) (q (q (q (w 0x253c4d8897f156d 0xb5c18f89a10d32 0x78c17185af1032 0x10243a886e9015a) (w 0x298a056c32907b2 0x160c353819f016a 0x5f459887ff0352 0xa5c3e9877d0d2a)) (q (w 0xb5c17e82fb0412 0x1a540b28830833f 0x1a9c05982330ffe 0x1b1c171819f0246) (w 0x162c27a80ad04ee 0x2b61ec8409000e 0x2b20cfc4f90fdd 0xf64204871309d6))) (q (q (w 0x1fcc36683e2815b 0x6a619a832d07a6 0x6a20f1c16d1565 0xf4c06a83f3063e) (w 0x2d40a883f68353 0x1fcc25989790472 0x141c28083d30ace 0x1c2c581a90a0a)) (q (w 0xeac00341a98b8a 0x13422386e6855b 0x6a6003858b0352 0x1bc026819f0dcd) (w 0x1c2c881a90652 0x102438840ad815a 0x11cc40f419f8e26 0x22bc00341a98a76))))) (q (q (q (q (w 0x1c56280ac865b 0xcd65628006815b 0xeae003858b11a5 0x16841f7861505c5) (w 0xeae05683d90756 0x131a1f9c4f50949 0x1bb4379812705ae 0x1c18f80050dc2)) (q (w 0xfde1d58335015a 0xe3c123897d06c9 0xb5c33d86ed0fee 0x252456b8127000a) (w 0x1c18f83f70686 0xfcc19a83ab015a 0x13021d5c2ad015a 0x11f40038abb08ee))) (q (q (w 0x111415683ab059e 0x121f9c0ad132a 0x1b841a1871d1686 0xb3c0568007024e) (w 0x44176434385c6 0x1437684c685db 0xd0c1678007063e 0xb8c19a83ab055a)) (q (w 0x1bca19ac0ad07e6 0x2b41568007000a 0x11d41114335866a 0x1433d87ab0a62) (w 0xcd44a48ad70816 0x11f41ec80070b22 0xab427a82cf015a 0x113455d40058756)))) (q (q (q (w 0xb3c1f982e3000a 0x18d2002c0ad0756 0x117c02040ad841a 0x240c28c814313c2) (w 0x10fc0988aad15fe 0x1b0c0cf8a010196 0x1644501874106b6 0x1403786c50b12)) (q (w 0x7540ad87bc8083 0x162402082e30816 0x1a6a020c06f0d8a 0x19ec1d6884306f6) (w 0x1045c4883310ce 0x50e36180050182 0x50c0adcb890dd1 0x10420480050d86))) (q (q (w 0x1eac1bb89148287 0x8042de851b0a32 0x108c14b85db0bba 0x30411d83e904a2) (w 0x10420485890b22 0x9240a1827b09ea 0x17ba020c9d1000a 0x279433386350a52)) (q (w 0xc7c1148a008287 0x1060208812833f 0x9ba0eac46f1641 0x50a100c23b049e) (w 0x1fdc2158299053e 0xb5c0cf83e90bc2 0x49c42c80c1063e 0x27142f8419f8476)))))) (q (q (q (q (q (w 0x13e42c880b10af6 0x67c1718b890de6 0x14bc00280410ed2 0x1da438e819f05c6) (w 0x1bcc2f28041000a 0x1402086d91712 0x2c444180048163 0x86401184428163)) (q (w 0x21ca011c1b702f6 0x2dc05e88a3015e 0x229a057c063130e 0x2e24002419f8516) (w 0xcfc078819e841b 0x83447d867b08c2 0x14060813d11fa 0x3c6002815b0812))) (q (q (w 0x2dec01188e10111 0x92407884f904f2 0xd1c5524089800a 0x3c615082d71012) (w 0x236c078886914f5 0x14537856f08ca 0x22402083290812 0x1c4a078c40902d6)) (q (w 0x10419480051096 0x226058808901e2 0x9e4011823111d1 0x92402686e709f2) (w 0x8e04480050d8a 0x14011884b0e21 0x8e02080890e96 0x222413d8a690a3d)))) (q (q (q (w 0xfbc24182e908f2 0xe94363852f132a 0x1d0436280050492 0x2c627a80890046) (w 0x88413c80af0dcd 0x2c4171887d0e22 0x1b14020874b000a 0x22401187410e8a)) (q (w 0x10605b80e88047 0xc7c31a8a6d15b5 0x8ec06a826f02de 0xa9407a85d08113) (w 0x3043f98022815f 0x2a6c0444005800a 0x9dc00340238476 0x2c62c988dc8113))) (q (q (w 0x1a078c10f000d 0x11b433d40f5857a 0x56e13a82ae821f 0x14442e685dd0de5) (w 0xfa44e482970846 0x5ae06084e30f12 0x8820cfc275000d 0x23dc33d420d8d66)) (q (w 0x88e42183568433 0x5ae002816b0dd5 0x8361068275000e 0xaf412182e10529) (w 0x10e4099867a849f 0x27a213ac8bf0882 0x4cc28d8519021e 0xb1435982750bba))))) (q (q (q (q (w 0x20e2087c8bf0b2e 0x17c42aa82758b5a 0x165c359802084ef 0x1a145c47704f7) (w 0xa5614b82bd0f12 0x9fa145c28b0de9 0x19044cf82ad857a 0x4bc10686b30226)) (q (w 0x18a2157c2830227 0x195431b84050672 0xdf415782df0ca2 0xfc401b81f10aba) (w 0xf0c1fa8aa70f32 0x1b9c17886ed0dc6 0x1bd408786f30516 0x1b9c06a879904da))) (q (q (w 0xac42bc410f8516 0xba435981130042 0x8608786f5088a 0x267a087c72b000d) (w 0x2f407541138c82 0xab418a428b80b2 0x5dc1fc42ad8626 0x118c13d42af82ea)) (q (w 0x83437888030dce 0x8637a80210dd2 0xf9a13dc8330cf5 0x2e5a158c0c10ac2) (w 0x1cc46280990076 0x1fc373403b8052 0xec423f81388133 0x1bac00286f08273)))) (q (q (q (w 0xb7e09386e0857b 0x11841e0843f14e1 0x14dc54285f285c3 0x1ac447841c85c7) (w 0x1b84093842d0dda 0x28d41b8406b841a 0x225a19ac705143e 0x83416f433988ee)) (q (w 0x25f403586f285bf 0x11b429f406b85be 0x2b4c37342df86de 0x1e8c3254343945a) (w 0xb1e1638006868f 0x1a0b3c167000d 0x96c003416382c6 0xd6e3bd800684b7))) (q (q (w 0x1a15dc2bb000d 0x964003426184c2 0x31e063800684b3 0x1a062c0c5000d) (w 0x1634003437b8b16 0x9ce139800686fb 0x1a0b2c165000d 0xad400342438486)) (q (w 0x9fe124827e856b 0x1a124c24904f9 0x1f7c003427d8596 0xe9641380068597) (w 0x1a059c0b3000d 0x27e400343ab9292 0xf6630780068787 0x1a1c0c381000d))))))) (q (q (q (q (q (w 0x150c00343ef9002 0xfce482800687e3 0x1a1fac72d000d 0x2aa400343f78fae) (w 0x101656b800687f3 0x1a21cc6b1000d 0x1dbc003444388f6 0x11be3998006888f)) (q (w 0x1a23cc7c5000d 0x1f04003447b9692 0x77e0ef80068907 0x1a175c2eb000d) (w 0x2c0c00344a58cea 0x131e46c80068967 0x1a0edc1db000d 0x37c00344cd9532))) (q (q (w 0x133e39d800681bf 0x1a07fc0ff000d 0x56c00344c18982 0x1e127800682b7) (w 0x9fa127c7fd1581 0x1b406f44d78306 0x1e143e7406d826e 0x1dfc0f9839b082a)) (q (w 0xc4c16788350bd6 0x16bc39087450462 0xa7414b80c1026e 0x1b41088789054a) (w 0xa3c1748aec81bf 0x4dc3c4829701be 0x1dfa06fc6c508f6 0x11ee2d785eb098a)))) (q (q (q (w 0x27841e3840d0319 0x166c571846908be 0xbba22fc423026e 0xfa42b28677017e) (w 0xbbe1ae8af508aa 0x11f417789ab08f5 0xe6c22f87210e8a 0x8442d785eb0efe)) (q (w 0x9fc18842ef80da 0xbbc16780c906bb 0x37c09b87450b36 0x174c43c81d3052e) (w 0x1b410885af08be 0x117e11480ea85df 0xa3c36282830225 0x25ea141c29705de))) (q (q (w 0x74c141874505e2 0x11a606f86e702de 0x115c3e381570451 0x1b4108872108d2) (w 0x37c373816f0c6a 0x115e14181d30e8a 0x5bc22b879b12f5 0x37c373874505e2)) (q (w 0xa9a0b7c1d30506 0xf940688ba10c9a 0x20d413582710aca 0x1c8417881d302de) (w 0x29fc3a1416f8506 0x22ac2d6826b02e6 0x1b4108816f0b9e 0xbbc14780df0dce))))) (q (q (q (w 0x108c20687b082df 0xbbc147859b02de 0x11ac596811282df 0xbbc14781370d8a) (w 0x7aa089c0f50196 0x1e542e880570a2a 0x1d140b788a30226 0x37c373806d0422)) (q (w 0x289402d874280af 0x4dc362831300b7 0xbbc14780df0dce 0x1b607a8057059e) (w 0x1b42cd829506b9 0x4dc06f8057059e 0x1b620a85aa80af 0xdaa06fc1c703d5))) (q (w 0x44e11d826f116e 0x1d0c373817310e9 0x5be0cf8279000a 0x44a141c0bd1371) (w 0x55c0a9883505b6 0x5bc36282208227 0xa9e51485d882af 0xad612182b504c1)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2040039),(3,137451907014708),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,3911061066180143923204),(16,106114147401768),(17,4612163447820537733161),(18,990895282853200005),(19,6936718953624573739141),(20,15436669071),(25,2617507847),(28,126455515504777),(29,8486398587000874860689),(31,9408979023550479835298),(32,29139205799955),(34,468430992672440327),(35,1148541614803247264),(36,7305658333200229924999),(38,14362001449),(40,468400752277372935),(41,91880170278820815613009925),(42,69827377856572),(43,1013427576855535702),(45,631414104688133761513894363177),(46,35736879546385),(53,1135044006570106920),(54,262472306053440095837630251028),(55,2072663),(58,1787965338097467410),(61,614084758006532751171349807224),(63,8121024599),(65,9408839372927153684625),(67,9039773895311985229984),(68,136901614182452),(69,4685950432364330491944),(73,37480722217145821701881905),(74,1148536666665394383),(75,163847),(76,963862687355043880),(77,62871005538427247334113413),(80,163422896224259110650398244873),(81,2150192940647523483542490638884870),(82,155037179535383),(83,549710667369640007405794762793),(84,14362673238),(85,66523675041828),(86,119687567144357779625836561),(87,563017027187785773),(88,9187491979034535583942),(89,14429610036),(98,10000425012),(99,10000310324),(100,4685950410921437724716),(103,16912449623),(105,68726724976693),(107,7121298999747663904928),(108,6308945927),(109,68725986951233),(111,6383050865151618236420),(120,1148557007630123060),(121,459414994304696340),(122,12953559092),(125,53332622934095),(126,66801195282510481150058631),(127,5172564151134109654576670102921268),(128,56627869065254),(130,1004423675800354956),(132,138555177050236),(133,16912310364),(135,9002857885867223064628),(137,38387305779774817938227237),(138,69827377741889),(140,1639378441063727124),(141,32038969482774016138846214),(142,76774980764686125607600270),(143,4612163447822148452393),(146,9408979005958091751510),(148,53332488495121),(153,140204712845519),(156,21103969149531304502127684517634867266),(160,1842008535035191302),(161,65799361919845607571264806948335730732),(162,9261373532570748764310),(163,631423777755100336306609701014),(167,140204712419449),(171,136903560536150),(173,9408960980012831604788),(176,10773132750418941878276),(177,95119098552372),(178,92919806599220),(179,95118829854772),(180,94569275629700),(181,136900472381480),(183,1121513967912951894),(188,10847144907794660253702),(191,105014636109975),(192,499956189325934614),(197,140200618778745),(198,123709555343565),(200,4021858607171692167176),(201,8302030241950000758918),(202,47833453936662),(203,139101174472756),(204,1013428677844189207),(205,314474552821518694062750154812),(206,963876435814367318),(207,136902151184436),(208,68723839246372),(211,69823015378970),(212,9408979023553030185167),(214,5838807047),(218,37480611406061045989883948),(221,8389607501),(222,69825297104947),(223,8707709976289488240677),(224,137454054760658),(225,5839044670),(226,102266259734690),(230,563017027993190445),(234,8265145765950108827744),(235,105016045478050),(237,9335065917328412917812),(238,1013416031379914917),(239,1139534412058361908),(241,1148545463832068135),(242,16913375373),(245,3910988990995329368068),(247,8121057383),(251,631425288912419899384035377314),(252,3556843525),(253,8389402711),(254,38387195225429858958237718),(255,30830781591473530024927238),(256,309517048311104395588531273732),(257,67102983767830900373586054),(258,77078356160953570572337314),(259,13503588686185123004494),(262,136902151045160),(264,16913186940),(267,572025879132913709),(268,557138912105551946918499975208),(271,468400752277372945),(272,12953518242),(273,92368641261648),(274,4362256401),(276,218257487486980),(278,292768064733552672),(279,76170886965409468718194850),(282,1787965339506835479),(283,8389492827),(286,32989308690452),(288,68725651234869),(289,12550823988),(290,56629010014249),(291,27448066080),(292,136352328261685),(295,3556933637),(298,292763115857453076),(299,1751936540138848260),(300,846777896022474804),(301,9002857885867223318580),(302,37480611406061045452939286),(303,140203236507841),(304,9002857882567748780084),(305,9408979015856448610466),(307,1148538315999994006),(308,262463237744544753136515039236),(313,106115288604724),(314,138004615110748),(315,631423777755100332456842076252),(317,9335020888480307019816),(318,16980090932),(319,136351858360373),(321,29140413915141),(322,38388006873149258003284014),(323,138554371711148),(325,3556950021),(326,53330676531245),(327,1144038014772559993),(330,1581245),(339,9335178535356911648871),(341,37480611392548597437677612),(342,9150454359753437282464),(343,32040334546336321494114325),(344,811061),(345,1810514),(346,1098981124422664244),(347,4612163445622856556550),(348,139100905914530),(349,106115557072948),(350,92367030632488),(351,8302016735549635264633),(352,1035951623715627110),(353,139102986444973),(355,12684992564),(356,127558852305022),(357,139104999931956),(361,563003284097843253),(364,572024229865463887),(367,9408947489558740271319),(368,1139534415212961985),(369,9408965512754483560623),(371,8120885289),(373,1148557008703864884),(374,981900731069595794),(377,9408974506756511072358),(378,6912581673),(383,2988665306904222900233),(384,9335178503470135394356),(385,139103255052384),(387,846779545021481100),(388,9076838537839242788999),(389,1139547610023682263),(396,80273342496835),(398,3911083585281550499844),(399,67),(400,1613956),(401,896305396087570564),(402,950348591616016516),(403,124804368744580),(404,138555176222816),(406,103915527094324),(410,20771337627078447839678811438678704168),(412,1148553159339507874),(413,1117016417478754424),(414,12027736550504854511622),(416,74357129229057803783684231),(417,1135024765116620840),(419,9334921792793682919584),(420,126457663250566),(421,123617277219031559224901678),(422,4021867632511479234564),(426,609133602644441471966393999392),(429,101166680678452),(431,57179973926953),(433,57181182074957),(434,15053020595190753755202),(436,923326993851793540),(438,932334193106534532),(440,10773366967287184424964),(441,986377388634980484),(442,68723436593188),(443,119860593524899),(445,16712114228),(446,16980549684),(448,9335043396580154703924),(450,8744770122915042140320),(452,9076838533990616522902),(453,1121520016703504582),(458,53332085735465),(459,69827377619015),(463,69825498677327),(464,123709890871429),(465,140203236548798),(466,1139514621251829812),(467,1062963875161890992),(468,563003285507153961),(469,16980222004),(470,127008023109777),(481,9408947485158680051764),(484,8302034753247350726801),(487,262470492369526738817649229845),(492,9335043399328933773364),(493,139095200669716),(495,9408879927867479441540),(502,9150598491436335333496),(503,139104999972916),(504,77078356160925530475216948),(505,9335043396581497045044),(506,8302025731200527794228),(507,1139548159443738676),(508,1148515222631358516),(509,1121531562716110900),(511,999917878962077846),(514,16980336692),(521,1837537925454864445),(523,68726725025851),(524,1044962115666501697),(526,477432143271264262),(527,9408839394919600980130),(528,1148553161353314526),(535,1139516820946174112),(537,307041169819187842248950251586),(540,828731059033833524),(545,1112492474402897972),(547,1139534411789926452),(549,846777891995484212),(556,311992929939422362203222278210),(558,140203236532443),(559,1787965337292046340),(563,57180779094057),(567,1148513574035144756),(572,1139516819939524660),(573,2576175536713659888931101622157374),(577,1112492474402766900),(580,106115624304785),(584,468430990793490473),(585,3911115110478942584864),(586,307040565430051493833114927148),(587,1008898683628757088),(588,38388006936217796809031732),(590,8302034753247350751377),(591,1013431976446238880),(594,1139503625396551732),(599,53330676457494),(601,869295894025207860),(604,3837220033496980127764),(605,1148555360443678927),(607,562985691710398512),(608,1008923975550156852),(609,16979877909),(611,1121520016703365172),(612,262474724200281276219640004612),(613,139102583783488),(614,1121531562716307508),(615,828731057893023796),(616,130857454641328),(619,136351857418281),(620,14610384306913283522592),(621,8389460045),(638,309517049897758597850946093072),(639,262474118076930293647676858374),(644,1013431976714690720),(645,1139544860909068476),(646,122604069830694),(647,4685932413567103205380),(651,1639378441399271468),(656,105015844151461),(661,1648378493358686254),(662,1765480330074374185),(672,8523620439),(675,15905792103),(694,1139535515060002990),(699,1148557009912430812),(707,1148541614803312785),(719,31435687169084971007680516),(724,136904768684216),(725,262472306053458114634320543810),(728,69823350775825),(732,3557105669),(740,10773132750418941878293),(741,140202833838225),(750,139104060407996),(752,4026966066),(754,136902151053474),(755,59380607721517),(763,140203706269886),(767,2535563671553401920003980569092142),(768,1769950938648330244),(769,1787965337157812228),(770,1148557009711120574),(772,1823994134176776196),(773,1842008532686258180),(774,1220700),(776,8389484636),(777,15053020599040051101762),(780,981897982156210240),(781,3350811),(782,3318049),(784,3252517),(786,3350821),(789,1121530462735098025),(790,252559716987521837668862312452),(792,1769972931565568044),(793,14352044320389790793794),(794,1783483730447679532),(795,14499618272979467206722),(796,1819512527466643500),(798,32038674262801896899411984),(799,74357719601440902302318798),(800,106115355779234),(804,68725651152941),(809,222655533965318),(813,3252551),(814,3285319),(815,76473561092631299206955168),(817,70126220933327874010955926),(818,14942340130748496445506),(819,14610298737421724516418),(820,468430992672546863),(821,140203236507838),(822,80273342496875),(823,262472305868950137102397882384),(825,8389353532),(829,981897982156013608),(831,864771401797632064),(833,140202162528418),(836,1134987379439861884),(839,1143994578694602878),(840,963850593599782998),(841,1035908187637710950),(842,1008886589873487968),(848,140204712845487),(849,57178631610404),(852,6980075556),(862,1130525566757953671),(863,19663437833),(864,57178631610409),(869,53330676514864),(872,14905203422929881440260),(873,1139477231681577001),(877,1013428677843878033),(882,1117012568181407864),(887,57180779159605),(898,1024091),(903,38387158331941711203450884),(913,1013430876934693071),(915,1728604),(916,2147622917),(919,1787965339506745350),(920,1139547611432755369),(923,1116972980930379896),(931,1476550664),(937,1044962114592628775),(942,778331),(947,139103322226833),(955,1810485),(956,3557031958),(959,69827377741886),(960,6308945942),(962,1024077),(963,69825297276990),(964,491573),(965,262463238002880245957528911894),(968,140203706269907),(969,56629546786854),(974,1134995625105686592),(975,6510272565),(976,9408839395470833500310),(977,106115691282594),(978,60480119693382),(979,1148557009576796348),(980,1116981226327769152),(982,57178161577989),(983,66527365881863),(985,1148544913472061602),(986,69827377635407),(987,999903583431557262),(991,69827176415297),(995,3557064724),(998,95668787273862),(999,262470492037476332793191841836),(1000,1121530462735098040),(1002,991319),(1005,468427693735125024),(1008,105015239254048),(1009,8781695134059420057773),(1010,139102986592444),(1011,139102986543292),(1012,16980222140),(1013,6979985485),(1014,1148554810553598136),(1016,8523702366),(1018,69827176546369),(1019,69825498669118),(1020,1139534415481462938),(1021,712774),(1025,15100485719),(1027,4026966036),(1028,69827377725500),(1029,69823350833184),(1030,69823350849574),(1032,69825498636358),(1034,274854729019115366590001463342),(1036,68727664549933),(1037,53332622712849),(1039,1148557009711120606),(1040,1139547611432681641),(1041,139103322226904),(1042,58281028919337),(1044,53330676531248),(1045,69827377405997),(1046,499956188252192790),(1047,1148553159339679906),(1049,16980336855),(1050,4161183782),(1051,869299194036617361),(1053,139102985715765),(1054,7248609372),(1056,468403501526229030),(1058,76473634987712128990503090),(1059,106115624304816),(1060,1769950940997263366),(1061,8389140533),(1062,8523227183),(1063,68725986828341),(1064,1148555360443678935),(1067,869299193499615293),(1068,3557031941),(1069,130857454665901),(1070,1148555905367113890),(1072,8523595835),(1073,1148556459015676111),(1074,1139516820946182196),(1075,16980222145),(1077,1121523865598214328),(1078,69825095983126),(1079,98414814044198),(1080,106115221553314),(1084,69827377856604),(1088,753717),(1089,8389402677),(1091,56628070391816),(1092,140200551743650),(1093,4095636594410358423596),(1095,262151),(1096,573481),(1097,53329065590801),(1098,999903583431557270),(1102,9187586568371679527126),(1103,3557081110),(1104,57177826205734),(1106,434212),(1108,495453140528119846),(1110,68726725345340),(1113,8389361724),(1114,3557179428),(1115,69822545518633),(1116,8120746025),(1117,47833453740054),(1118,2751725590),(1119,139102583586856),(1120,9076770979996205498463),(1121,53330676457513),(1123,6510329873),(1124,2751725588),(1125,105561505751093),(1126,1148553160883421371),(1127,572024229395554336),(1128,68727664812092),(1130,14462814842529937571886),(1131,69825297104934),(1135,6979616788),(1138,6936754982421592703109),(1139,314470321470415540720478142508),(1141,8523726907),(1143,56628405936150),(1144,139104865665144),(1147,1013428677844263072),(1151,9076870067985173766183),(1153,123709823770784),(1155,136349106503689),(1156,9076811514592278274183),(1157,8120745992),(1158,140204511650014),(1159,123709890871459),(1161,66527366266918),(1163,60480119693359),(1165,8301827554674377588872),(1167,495453140528414761),(1168,8781650092566125265041),(1170,8301904129064263057570),(1171,6912925718),(1172,69827377872958),(1173,9408947485158747242658),(1174,5172623587369781914494649096257638),(1175,544994385696464934),(1176,69825297129531),(1177,7382818857),(1178,1117016417612955768),(1183,544992186337591303),(1184,57181114851360),(1186,572024229395554366),(1187,15089670863666976956420),(1189,1220690),(1190,1013431976647590081),(1191,507923),(1192,794715),(1193,69825498669088),(1194,140204712845502),(1195,1148557008100319422),(1196,68723839180817),(1197,14905541226988338266156),(1199,224854557327368),(1200,140204712845505),(1206,6979977257),(1207,1117016417008877632),(1208,1071984266475012194),(1209,1148541612991152304),(1210,549493036850495509),(1211,68725986951200),(1212,16912310332),(1214,6510190624),(1217,876648),(1218,12684009513),(1219,3557105684),(1220,68726054076475),(1222,1117010915222388856),(1223,69827176046639),(1224,136355080093737),(1225,35736879530001),(1227,8707800048278948495422),(1229,17046528094),(1232,572025876515348512),(1233,68725651284027),(1235,37480722203628425615786028),(1236,563007134267580452),(1237,753755),(1238,3837386691975785865248),(1239,468430990457823264),(1240,2751725575),(1241,14462706768234515324934),(1243,1148555359436914878),(1245,9408947493957323702462),(1247,68726456860749),(1250,1135029716073300092),(1251,1148545463832150192),(1252,7248609383),(1253,37480722217145821701881900),(1254,57180846399524),(1255,57177826205701),(1257,990898033511268492),(1258,1148557009711014095),(1259,1148557009576493229),(1260,6912860201),(1261,932341890627543180),(1262,14905446628855839596585),(1263,6979895301),(1264,981902380337037398),(1265,69827377872990),(1266,119688342092277903713206338),(1269,655401),(1270,6980165668),(1271,139103322169489),(1273,77078097870501145153880262),(1277,122408425186410819356295234),(1279,139103657705574),(1282,468400752277233669),(1283,4161232934),(1285,12027745566500739219534),(1286,57181517660239),(1287,56629211316271),(1288,9261301474976778084557),(1289,2150190453584585924434242635448324),(1290,2150170653798176453410861072367660),(1291,2150192938532788860042512372465672),(1292,139103657795686),(1294,9076843046387410395302),(1295,753669),(1296,7181320242),(1297,131407076188294),(1298,1148544911525945506),(1299,15905652834),(1303,572025877991907393),(1304,37480722203628425615786021),(1310,563000535318634528),(1311,1139548161054703821),(1312,671797),(1314,14610384314611744227394),(1315,77077507502623843809411206),(1316,9076798003793396162710),(1317,53330676203540),(1318,17114579119),(1319,1013431976714305681),(1320,67076786634805),(1321,140202833731774),(1323,8120721449),(1325,140203706294462),(1328,307042076550432525621565866021),(1329,4362240017),(1333,292768063391268881),(1336,1013431976714698945),(1338,66523675041830),(1339,1121530463204942039),(1342,35738288988177),(1344,16980222013),(1345,53329065574417),(1348,140201759989950),(1351,69823350849558),(1355,923334691372802184),(1357,562979093835259945),(1359,1139547611433074872),(1360,126455112196136),(1361,140204511649982),(1365,884839),(1367,67625804152854),(1368,6912548900),(1370,314468809833471633322033012780),(1372,8389402684),(1375,1139548711145636009),(1376,29140413743109),(1379,1148557009576632508),(1380,1148557008301646014),(1381,1148538315932745878),(1382,770135),(1383,140204712976574),(1386,6912925737),(1388,843863),(1389,5838807060),(1390,1139547610023649464),(1394,4094124070),(1396,9408839333890665005097),(1400,16980295843),(1402,8389279821),(1403,6308945958),(1404,1148555359436914863),(1405,6979977221),(1407,1139544860908699810),(1410,9408852905719624155286),(1411,123709957972128),(1412,1013430876867526816),(1415,69826370846742),(1416,309517049787010571166598676524),(1417,8120827974),(1418,53332622811168),(1419,1819512527936544812),(1421,1139530566855147724),(1423,1035947775090065607),(1424,1008926177124515936),(1425,69827377356839),(1429,2150173131189928839054456693186604),(1433,5838979125),(1434,712757),(1435,68723436593172),(1437,123709958094993),(1438,1135026966690889852),(1440,1035947774888738918),(1442,9408884439714182652111),(1446,6980100175),(1451,6494042131851214160008),(1452,14905446628856040955950),(1454,32038969482773466383122454),(1457,963875881494577216),(1461,35737685082157),(1462,14610384314611006029890),(1464,69824827367477),(1465,5839003701),(1468,140202833838296),(1469,1044941228771451043),(1471,9335169517714511872120),(1476,434217),(1477,5838905385),(1479,1148557009174143191),(1480,69826370871318),(1481,60480119693319),(1482,6174449683),(1487,9187491980683735875782),(1488,222655533981702),(1492,1144052852273717341),(1493,68725986926624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb2177c29b0695 0x1822041c0ff0106 0x1822028c26900a2 0x5dc11f863913be) (w 0x149c138826d097a 0x3fe273894f1252 0x24a21a5c131160d 0x11b42f8435d956a)) (q (w 0x199a1b5c5970b82 0x2f40708603162a 0x33e03780ce87cb 0x1aa20a9c1530321) (w 0x138c26741919352 0x18140eb8550882b 0x7cc0fa883483af 0xdd60ac837483eb))) (q (q (w 0xc4a22bc31d1481 0x676174812f033a 0x11a629b87110462 0x27820cec5370339) (w 0x1344262ca8908e2 0x1312275c5f70aae 0x151c2aa43cb8796 0x111446386a50796)) (q (w 0x13ac27b87430bee 0x11a402b874105d2 0x20da1e5c7110462 0x1302234c59b04fe) (w 0x109c1f244c188fa 0x224c1da874b016e 0x11a435282c51506 0xc3c37387210e8a)))) (q (q (q (w 0x122c260859b04fe 0x26c42fb8445091a 0x48415643e58dce 0xab62cd82e907ca) (w 0xba41568a5b0e81 0x1b9c362805a855b 0x16c0ce82ad00b7 0x1d2202dc7110796)) (q (w 0x16e388805b02ae 0x143a0cec1370965 0x35457b881103fa 0x26ea0fec0bd089a) (w 0x6043fa42ad8aea 0x6062d780d505ae 0x59e163816704c1 0x8f20fac1f50bd5))) (q (q (w 0xf04538423d8532 0x834378809908c2 0x8360608a628133 0xf2e03880c7020d) (w 0xd221f2c6591415 0x164c20480b11212 0xd261db834e8163 0x2c7a116c22d05f5)) (q (w 0x15f41fe849b1422 0x1bc40028aa0876f 0x141b780b0884f 0xdbe30682608163) (w 0x77a003c5bf000d 0x242a226c0b50182 0x18dc1f244698656 0x30e061824e87cb))))) (q (q (q (q (w 0x1a8419c82b913ad 0x1acc03585890b2e 0x1acc1668338849f 0x1fa413d42cd8b2e) (w 0x3ea13dc133059a 0x58430f8633169a 0xfa435482a3003e 0x10b44278ab90f0a)) (q (w 0x13b44a8827b0de6 0x84370824f0de2 0x8637186ed0bc6 0xd9400f824d128d) (w 0x1454354895107d2 0x20241cf84ed0a26 0x1ac21686f110f2 0x1ae37186ed0de6))) (q (q (w 0x187c1ab803104ad 0x269c0b087eb0692 0x74c07dc01f07ae 0x20f41cf86a907c6) (w 0x172425a424f92a2 0x10ac30989a70c4a 0x156c51385de84f7 0x74c2f342cd8b5a)) (q (w 0x9ec33e81188693 0x10ac16682d90c66 0xa5c4a885c50846 0xfa208cc37d0692) (w 0x4662e28119049e 0x12c44d3855b05b1 0xb6424a424f896a 0x9341f3855d0ac2)))) (q (q (q (w 0x464377842b049e 0x4664a885c50692 0x19642ad81391415 0x269c31b89c9095a) (w 0x1cbc340424f8856 0xd3c25683310a2e 0x93c16c83b10ab6 0x3ec1f1427b8856)) (q (w 0x254441e839f07d2 0x93c16682d881f7 0x25442e280fb0846 0x4e41f240fb86fa) (w 0x156c215813985b2 0x25444e484ad107a 0x3ee0e880fa849f 0x1aa44e6855b0271))) (q (q (w 0x93c07d84b113da 0x254408c878904fa 0xfac37186ed09da 0x3ee01086f500d6) (w 0x1437584e313d9 0xdba09cc0fb0de2 0x17742ec84230afe 0x162413e89c90a22)) (q (w 0x1437584e300d6 0x8437a80fb0de2 0x1bc409c816b02a2 0x1bbc3c4402181f6) (w 0x5041f3406b86fe 0xc450585610cc2 0xd3c1ab89c9095a 0xfac371806b0fd6)))))) (q (q (q (q (q (w 0xa041f9403186b2 0x1e14379843f04fa 0x1ae01086e9000a 0x18343548151088d) (w 0x7bc289837f0de6 0x23da07dc0210dd2 0x2c4204867b0262 0x1ac37580fb0de2)) (q (w 0xbc401086e90062 0x138c15e403186f2 0xc6018806b89da 0x1194098834b0431) (w 0x8437484090162 0x2fc5d086d081f7 0x89453187af0273 0x3941ea8a168283))) (q (q (w 0x1ebc09c84b907ce 0x4e62548a0d13da 0xf9c075801d0991 0x1bcc3108b6c81d7) (w 0x2fc22681610992 0x1bb40a0813901d6 0xc401086e90dc6 0x27b40e884a9141a)) (q (w 0x3ec37881ef00d6 0x30c26483e681f7 0x1b8c37680fb0182 0x30e03584a90062) (w 0x400e833d1215 0x18dc312865906e2 0x158425883d506ca 0xd5c1c8890a8003)))) (q (q (q (w 0x5ae35f816081f7 0x74400080fb003a 0x1bb42b084b1095a 0x1bc401883eb0dc6) (w 0x1ac06186eb000a 0x7c371859e8003 0x5aa00ec06b07ce 0x1b8c00e855b1032)) (q (w 0x54422386f3003e 0xf9c05a80210dd2 0x156c40c401d8002 0xd94312837102c2) (w 0x1bcc382801d01f6 0x1bb40a8801f088e 0xc401086e90dc6 0x1bc400083e7016a))) (q (q (w 0x1ac06186eb000a 0xcf401a8224803b 0x7e52284fd0cb6 0xbfa01ac27d0bb9) (w 0x7c485408d811a 0x19c450583bf011a 0x1c1452286370cb6 0x13740bf8b04803f)) (q (w 0x118c29787910bee 0x166419583970dea 0x1a6c2c386f4811b 0x23458983b30f6a) (w 0xd43798191003e 0x12c425a84a70a22 0x41f18423003a 0x1ba41f586e30dda))))) (q (q (q (q (w 0x1437880310042 0x603580c30dd6 0x12ac2e3824b12e9 0x22b435188071166) (w 0x76000806b0542 0x1bcc018c43f1075 0x843748001003a 0x17341f4400180d6)) (q (w 0x4f42328b06803b 0x8437480010dc2 0x2cec1d78222806b 0x26433d845b129a) (w 0x1ba400086e100d6 0xcd2000c0350042 0x144c25580c1071e 0x1aa41f486f30cf6))) (q (q (w 0x108c21f8437107a 0x1b8c37680350002 0x603580210dd2 0x43738803084d) (w 0x841a186e88043 0x1f9a000c001117e 0x1bc02b40218876 0x1ae21183e8806b)) (q (w 0xbc423e87a90a12 0x23606088f108c2 0x413c8add02ad 0x23404cc06f1712) (w 0x260c1b18456811b 0x30e158815f0dde 0x8ec12887c7012e 0x234276838f0182)))) (q (q (q (w 0x1b940028b40811b 0xb0c36a834682af 0x9fa046c08d16fe 0x1ea4046842f0462) (w 0x26436a82f108fa 0x52c03481a4811b 0x9fc3d1800b001e 0x15242a583170626)) (q (w 0xb0c2ee84a1149e 0x54409b846500d6 0x1e2406088a5052e 0x23401a808d0b36) (w 0x10ec1c285dc80d3 0x1a409b8478811b 0xe744c684068133 0x15cc2be80c70dca))) (q (q (w 0x77c202808d0942 0x4f4232843f0596 0x1a404c84c7032e 0xc7c0288638811b) (w 0xf642b0894a80a3 0x14640068169095a 0x14441fb85bd0586 0x1a421f81970bba)) (q (w 0x23404c800109e6 0x67c0ed408d85c2 0x23401a86c511e2 0xa9a01ac06900de) (w 0x2afc00289ff09c6 0x208a046c08906fa 0xb3414787bf088a 0x13b41be843f0f4e))))))) (q (q (q (q (q (q (w 0x23c420680350996 0x20ea046c27d011a 0x304035809989c6 0x234478800513fe) (w 0x229450680c280d7 0x8ec25480450f12 0xbc01b890a8187 0x1ac2768030805f)) (q (w 0x2b544ff406b811a 0x4478804d000a 0xb44028408d80d6 0x1ac054405185aa) (w 0x165c19c406b80de 0x57e16e81f48153 0x403380650e6d 0x76e211827682ff))) (q (q (w 0x77e06680d104ad 0x7d616e882b12b5 0x70210cc06f0e99 0x166c046422387ba) (w 0x176c2b9889c811b 0x427d808d0b12 0xa5c3bb824b809a 0xfec3068482849f)) (q (w 0x427d824f0112 0xa5c1258423009a 0x1e24044886a8497 0x234026800109f6) (w 0x16c3a6408d8496 0x6ae0d580008497 0x122a118c2310001 0x33a127c97d08b2)))) (q (q (q (w 0x13ec000427f83f6 0x2d142bd890c851f 0x11dc12f42a788e6 0x271c5448b20857b) (w 0x17043648a2509a2 0x14bc2ca82e90be6 0x1d0424b807e8597 0x13dc0028755057a)) (q (w 0x5b445d42cb8596 0x35426984d50656 0x9c419581e285c3 0xb8415682cf0386) (w 0x78e2ca852f01aa 0xab62f987e109a1 0x1b4c4c383e108cd 0x75623a81d485ff))) (q (q (w 0xcc62dd859710a1 0x1fd419ac39b1115 0x27820dec55f037a 0x1d0a19cc41b070e) (w 0x200c355433d800a 0x49c35343438d4a 0xd3e28981ee868f 0xdda1acc5e50001)) (q (w 0x2dea1b1c45b08c2 0x27bc00b436f84f2 0x53c34782d714fa 0xd8c1db43718d76) (w 0xc2c21f83ef0756 0x1b5400285930812 0x2e241ca869506e2 0x1a2400080cf0d22))))) (q (q (q (q (w 0x8cc288899686c7 0x158400b84ad079a 0x130c1f38a630aba 0x53c34784ed05ae) (w 0x26b41a68aaa829f 0x69427b86930952 0xb402580590466 0x298c07480ef002e)) (q (w 0x49c276814b0292 0xd8c336814f0d2a 0x1a2426186890d76 0x50c21583e8805b) (w 0x1fdc3bc82990452 0x49c42c82d7100e 0x8ec129815d0d76 0xddc28c8a3e8287))) (q (q (w 0x50c36e85bb0266 0x21141fd86950986 0x16242c984fb0c56 0xc9c336802d0daa) (w 0xd8c344814d0632 0xdba016c68915e2 0x261c1ca414389f6 0x4643c4414b8986)) (q (w 0x12940a1873709da 0x19b4067814b0002 0xd434a82f10632 0x1a4208cc689005a) (w 0x46436e80cf12c2 0x1a3a016c689005a 0x9743c4411981e2 0x1de4093823b0f8e)))) (q (q (q (w 0x50e33680c10196 0x100c2cc80c30d25 0x2c6c19283230286 0xdb41b4868906e6) (w 0x166c23e840f005a 0xc434a414389da 0xc634484ed0286 0x18244038a0f16b1)) (q (w 0x216444784af019a 0x18ac34a823b024e 0xc643368b890002 0xc4372858902ae) (w 0xda434483731636 0x50e060802d06da 0x2e240a5c7310001 0x1b942c981430cfe))) (q (q (w 0x1a241b98b1b0062 0xc6016836d06d2 0x1a520a1c0891041 0x50c00083950716) (w 0x2c6c19283230b26 0xdb41b4868906e6 0x50e01880cf005a 0xb20a6c01505d9)) (q (w 0x11940ea402d8026 0x55e0918346829f 0xb7a0aec5950351 0x243c0c941a98b2e) (w 0x75621e83c88327 0x26a16fc86507e1 0x149c48b409b8016 0xd1e276883c85db)))))) (q (q (q (q (q (w 0x20520ffc31b03fd 0x28bc067431b8a06 0x21e0978086869b 0x3ea041c12d0105) (w 0x12a449f40fb89da 0x89e113800086c7 0x20b1c1630001 0x9e4000436f89ee)) (q (w 0x9ce139800084f3 0x2119c2330001 0x86c000421d843a 0x19e03380008437) (w 0x2032c0650001 0x5ec000416582ca 0x5f60be800082f7 0x2044c0890001))) (q (q (w 0x69400041a38346 0x6960c187cc8003 0xa020b4c18302d1 0x33402041838306) (w 0x7bc04983e88083 0x166434984e10146 0x24c44a28445080e 0xaac06580d10b6e)) (q (w 0x254c146884d16ba 0x49c16b880b05f6 0xdcc58d83250646 0xe54016836906da) (w 0xc64018868900de 0x24e0a187370cda 0x19fc139823110e1 0x1bc1ca802d0126)))) (q (q (q (w 0xc408c80310d12 0xda41b683731636 0xfba049c689005a 0xc8c06584070ae6) (w 0x1a540188465064a 0xdb41b98b1b0126 0x466344802d06d2 0x50e17e878b05f5)) (q (w 0x50c0918767002d 0x1a3c16b84650232 0x1a5401a80f10cfe 0xc418c866d0126) (w 0xda41b683731636 0x882018c689005a 0x54c02a409389ae 0x1e8c0434055854a))) (q (q (w 0x2ae412683e88233 0x134a0a9c42d0d52 0xc9c29782c90646 0x743c441ef8d1e) (w 0x9360608aab003b 0xac425680c10039 0xc200ec03109da 0x1cdc0028693049a)) (q (w 0x16640f7401d803a 0xdbc0f7428186de 0x1a4a146c59503df 0xb2639b800515b2) (w 0x22453b84150d29 0x741bd8031051e 0xb2434880050d26 0x1b6c00b43258e6e))))) (q (q (q (q (w 0x19fc20481210246 0xc941ca8695098e 0x7439b82c90d22 0xcac204819886d3) (w 0x1a441ca86950f26 0x1a4c0b9801d0592 0x3b41928737000a 0x666192806306d2)) (q (w 0xd2c211807d13a5 0xa1403ec489038e 0xb6c05f80f51426 0x12dc523868f05ba) (w 0x74018866d0632 0x2d416784650cfe 0xa1403e86388593 0xb7416d8ba101ea))) (q (q (w 0xb24349866b0d1e 0xc6433f80ef016a 0x32c018801d0cda 0x119413280cd01a2) (w 0x291a03ec2cf01da 0x1a3c132c5f70a5e 0x32c232807d05ae 0x12c203ec2cf01da)) (q (w 0x188c4ee85c909da 0xa6c15185631742 0xbf417d826b01de 0xc400e866d0632) (w 0x1f413880d10332 0x996174826481db 0x11ec11b81d30ce5 0x149c5d08af50c72)))) (q (q (q (w 0x11f41f5866d0632 0x157c2f5823f0aca 0x242a164c03104d6 0xe6c164832583fe) (w 0x99434785eb11ae 0x19fc077826b0abe 0x32c068846501da 0x1f40cc83eb04e2)) (q (w 0x166423484dc81db 0xd4a132c199064e 0x99434984e7097a 0x66401889290a46) (w 0x1f6076816d00fa 0x5dc27380a301dd 0x19b418c817302ea 0x28e0768199003a))) (q (q (w 0x17dc19182e90315 0x28c349852f09ba 0x1f4347859708c6 0x3b40b68199064e) (w 0x28e4c7863c80fb 0x26fc382832f0cc9 0x12a44d787a50c72 0x1a4c2918a3d1346)) (q (w 0x172c0f785550846 0x19b418c85e30b2e 0x27c0f2819909da 0x8cc1e6804b026a) (w 0xc42e2805f002e 0x28a04fc07d00c6 0x16bc40589a11032 0x19b433f809f0d1e)))))))) (q (q (q (q (q (q (q (w 0x1f4031805f0062 0x4fc07a8316813f 0x8cc00e809f04e6 0x1f4031805f002e) (w 0x24a41cd82b680fb 0x1a3c04b83e70efe 0xb3c1748231016a 0x19b4188831704b2)) (q (w 0x52407a801d0062 0x7403e8121033a 0x63c0b8841c813f 0x19bc53880910846) (w 0x1c144f580fb075e 0xc64031847d09b6 0x9cc03e80310cda 0x27c0cc801d09da))) (q (q (w 0x10c41f4409f88ca 0x6f2051c0e100da 0x9b4138823f03e6 0xe6c05180ff01db) (w 0xb5c08a8929039a 0x64c49640a38b5e 0x14bc0f783ad034a 0x5c2e585970d26)) (q (w 0x1a3c1a58a4d0246 0x6641f5847d0146 0x119418c866d0062 0x3d603e809f0cfe) (w 0x3fe2cd81830871 0x148c5068b930639 0x136c25483e3143e 0x139c07f823304ee)))) (q (q (q (w 0x165c2e5842301ea 0xf3423280a30d1e 0x27c33f8123002e 0x66400e866d0632) (w 0x1f423e83eb0062 0xfac00e8394802f 0x136203ec0170d2a 0xd8c4d7809f8c06)) (q (w 0x1a4c04582808147 0x49c1f480b90146 0x9cc276867f143e 0x10b4336831900fa) (w 0x66400b8695003a 0x10b421c407d8062 0x66400b8695003a 0x1a3a018c07d0062))) (q (q (w 0x13843498541051a 0x1fc401869505ce 0xc601886910332 0xb5c3fa881901d9) (w 0x4ec48d407d8b5e 0x3d6038823301db 0xdc199828b0c59 0x13740d2836e806f)) (q (w 0x2434297857b09a6 0x15ac063816681ff 0xb1c47241358afe 0x31c08688890222) (w 0x1d94002875a821b 0x4ee139830e8223 0x4fe113821d0389 0x54008800d0331))))) (q (q (q (q (w 0x166c24f88f70162 0x102439141498812 0x11f43ce8b0882cf 0x5d616789b682e3) (w 0x29a0bbc3830bb9 0x18c446a40a78a1a 0x277458b8a068317 0xa8c1344193841e)) (q (w 0xa3c54f41998536 0x69614787ec833b 0x1e944f186691429 0x16bc25488e70bd6) (w 0x1c4c15e874e837b 0x75c0bb41ef8eb2 0x11b459085190a9e 0x1654364890d0a5e))) (q (q (w 0xe9a0aec15d0b76 0x165c01f4177873a 0x165c364882e807f 0x996174813a83af) (w 0x1d5c18186c901e1 0xe941c182e284ef 0x16ec28c8ac70bae 0x9143a7428186fa)) (q (w 0x11b44ab890d059e 0x1fa2146c5bb0606 0x9dc1468b21130a 0x9de3ab83030266) (w 0x2aaa0aec36f02b9 0x201c39786810a2e 0x2c841bc87e9052e 0x8ec0228b6b1066)))) (q (q (q (w 0x12a438981330e4a 0xc0c13b815d0e9e 0x14dc1b540458eae 0x165c14083a50c32) (w 0xb201fc03f0266 0x28c2016c00b001e 0x12a455589ed141a 0xa36297833082bb)) (q (w 0x25212fc9c504bd 0xdac2688b3d081e 0x8c4297836f138e 0x5ec50e40958422) (w 0x5cc454417b86de 0x4400a8016856f 0xaf621d8435001a 0x5ec10e84a712e1))) (q (q (w 0x272a163c36f0a66 0xfa41ea8a0d0692 0xf9c25487891556 0x139c38685c50182) (w 0x15544c8813e8593 0x5ac1ab42e38a9e 0x7440ae87eb12da 0x1aa441e8a1f1356)) (q (w 0xcdc489416b8e72 0x136c506841d005e 0xc0e27387170952 0x7da187c5690841) (w 0x7de29789c710b6 0x2c1a188c0c30ec1 0x1e445824317827a 0x9c419585230196)))))) (q (q (q (q (q (w 0x118c0b98ae9056e 0x4400680308633 0x461e0800d802a 0xdbc11889c709a2) (w 0x2c1200ac52f08ba 0x165407f84dd0086 0x24342bd852f0f22 0x14742aa404388c6)) (q (w 0xcfc00680ff878e 0x3c00e431d8086 0xff200ec0130016 0x17dc2be86bd1446) (w 0x572191c5970bea 0x2a043c4432792a2 0x4cc0d4800d065f 0xccc06187428667))) (q (q (w 0xcce03f859b081e 0x6a41a9c2810019 0x171401685970266 0x49c4be832686d3) (w 0xda43a18721064f 0x166c20785c50666 0xc9c3b0433380fe 0x1c141274327863e)) (q (w 0xe4c308831f00fe 0x49c216848f0916 0x13b419985e3064e 0x186420781a8849f) (w 0x4cc4a8815d06f2 0x2d8c386859b0b8a 0xc9e127871509ce 0xc9c38e842d0605)))) (q (q (q (w 0x112127c24f0e2a 0x3aa022c4e7049a 0xd9409c86250b92 0x12c450685150282) (w 0x1e1438284a91556 0x103c02283690eae 0x1c4c273807f0e82 0x93c39287510e9e)) (q (w 0x28643b040458b36 0x384157827081d7 0x8144ea82bc8273 0x20cc28c800c840b) (w 0x146c15e85dc849f 0xa4c3fc42af8266 0xabc29b800d038a 0x2b245c781330042))) (q (q (w 0x8427683108043 0x11400e8789052e 0xabe0358210803b 0x764258045003a) (w 0x27b42e581410d59 0x2a40e3816b0846 0xc7c0788761005a 0x74022802d09da)) (q (w 0xb6042800c803b 0x11a0a0c5c10445 0x341e0853503b6 0x118c098834b0282) (w 0x2a4113816b8b2e 0x7600e804503b7 0x4c005800f002d 0x76022801d002f))))) (q (q (q (q (w 0x128c21b83c1057d 0x11ac098834b16f2 0x1142cd801d081a 0x165c2318204803b) (w 0x1aec16480f0840b 0x1c72111c59b12de 0x25bc38a822303b6 0x166c022801d0d76)) (q (w 0xba423b8322803b 0x11600e859b081e 0x1e240edc29712e5 0x8c415d82648447) (w 0x8c420f8223003a 0x740228463002e 0xbc43ea805a802f 0x3a200bc01d002e))) (q (q (w 0x27a00ec31f046a 0x26bc1b18a1f0172 0x27e2dd83ee808b 0x4c005800f0061) (w 0x3e236800c8017 0x104c3d083d114a1 0xfa406580d10c16 0x178c0938a4b0082)) (q (w 0x641ef40138182 0x2e600e86348083 0xcc43ab89c50025 0x1e24020831f0562) (w 0x103c425852f0bc6 0x4e00b800b0b36 0x54c020c28d0e39 0x5c009871309da)))) (q (q (q (w 0xce42b6863e8027 0x8cc2ab8551078a 0x13b4163881b0d4a 0x1d04567881f088a) (w 0x14bc2ca80cf0422 0x3a6427801706de 0x4c07487d50e81 0x1c4c3cf871081d3)) (q (w 0x32009c01301d2 0x15ec0fb8b45078e 0x3a622e8463121a 0x3a4035884b0421) (w 0x5c1b780130016 0xdbc00980e912de 0x4e00b800b0b36 0x14bc1b582a70019))) (q (q (w 0x16b4222890c82a7 0x84421685cf090e 0x98c1d7851102a6 0xb2c4e3855109a2) (w 0x2c118852f06de 0x4c00a8013002e 0x23c17e4013802e 0xd94332895f162e)) (q (w 0xeec093831f076a 0x54e2ca89f2811f 0x16540bd857b15f1 0x20a442e817482f7) (w 0x154c1048227043a 0xe4c22c82370a22 0x122c5d583af088a 0xc7c2f1812701b6))))))) (q (q (q (q (q (q (w 0x10b4085836f0a5e 0x292419f800c81b7 0x26dc28e810d07fe 0x89c03b813503ce) (w 0x11bc1ef832d02c6 0x166c207847702f6 0x2c00b85950026 0x2c175821082eb)) (q (w 0x88e00b81750026 0x2c2e2827f01b5 0x2d8a06dc223002e 0x36e0ba80db09da) (w 0x1d04566844503c5 0x5c0ba836f01b6 0x175414b826481b7 0x154404a8511085a))) (q (q (w 0x14bc1b782cb05be 0x166c06d82730462 0x25600980170b2a 0x5f403280dd0091) (w 0x27541a94049868a 0xab4090810281b7 0xa4c148859b12de 0x4fc1438aa303ca)) (q (w 0x134442d81f70a9e 0x36c431800d078e 0x14bc1b7845d01d2 0x4c00b85950016) (w 0x5c04a8015012a 0x54c09f87e28027 0x165423588cd0f66 0x5622e836f0a5e)))) (q (q (q (w 0x32c19581450be9 0x9144778ae9059e 0x212c07540178b2e 0xa742d988d0812b) (w 0x26c45d088c881b7 0x38458883e881d7 0x9ac1388399047e 0x3ac17b82b70922)) (q (w 0x2284105820f0326 0xfa2081c4e902e6 0x5164508199140a 0x20e23880f90105) (w 0x54e3ab8acf0e9d 0x4a092c1250421 0x25543b4417589e6 0x2dac05d826882fb))) (q (q (w 0x16e418f89871082 0x95405c40bb8476 0xb4400980c1024e 0x2e6167817d05aa) (w 0x255c0998281001d 0x2e41ca400f8b2e 0xe5205cc3eb0026 0x4c05c884f07d6)) (q (w 0xb44318852c8173 0x1d140b9810105aa 0xb3c2f180cf024a 0xea205cc0b90026) (w 0x13bc00980b900fe 0x255438e40b98026 0x33c02d800b0d06 0x29d2080c0b9059e))))) (q (q (q (q (w 0x36c5ca8a9b04d2 0x42c18f85b90476 0xfac1ca85c5085a 0x16a080c1010026) (w 0x4c05c810105ce 0x1d04412800e8173 0x2c067875702a6 0x1d3a007c7510026)) (q (w 0x17ec4db8523123e 0x194a080c5ad0ab6 0x2c5c18f80510006 0x273c00980b90ea2) (w 0xe00984f30026 0x165c23b81011031 0x3c009807f0e82 0x1d040eb87130006))) (q (q (w 0xb3c05c817500fe 0x3e1a5800c8007 0x165c23185f50b82 0x4d4190405194a6) (w 0x15640ec8b89071a 0x14741e384231322 0x14bc49982c08173 0xb3c0288a5b0a46)) (q (w 0x8ac0ed40518026 0x24cc05c87150ba6 0x2c49580130b36 0x17dc29785230b5a) (w 0x165c2fa85c1001a 0x294c401805b08c6 0xe02880028173 0x32c0a340519052)))) (q (q (q (w 0x124413885230656 0x4062cb8173056e 0x4960a8818304b5 0x4064ab810105e5) (w 0x20d406d8b9504d1 0x1714216810b063e 0x54e1ca8012828f 0x16e4122814703dd)) (q (w 0x6660eb871282fb 0x9a40f580e5031d 0xbf418f894f139e 0xbe413b829b0ea2) (w 0x14602880030026 0x9143b089610e29 0x97c02041d98026 0x165c0ec852f103e))) (q (q (w 0x11dc03f81530bc6 0x76617487148083 0x5f4009807f0729 0x4c00185e30082) (w 0x146028819900a2 0x1d0205dc2990175 0xc028805b1052 0x20a413b405180fe)) (q (w 0xc00982f90546 0x10402d417d80a2 0x8ec54d404180fe 0x174c0e985ce83b7) (w 0x1040ed815283a7 0x1fc0be80510006 0x5f402d81990026 0x1704006404180fe)))))) (q (q (q (q (q (w 0x118c2cb8a530bea 0x2ec09280aa80a3 0x14bc486830f0afe 0xbc42cd87610ed2) (w 0xa5c010831908c6 0x2c001801305f2 0x2c1c02840ab8082 0x108c0a2405188c6)) (q (w 0x504006894f008e 0x118c18f875b160e 0x10c0bb800c8177 0x5a40db80ff03c2) (w 0x60c087825b0a42 0x2434187857f0b86 0x2ec231852f08ba 0xc6405584bf00a2))) (q (q (w 0xbf409082f10b36 0x4c02082f9052e 0x1fc02640438006 0xfa021c0130086) (w 0x8600580211712 0x16c23180b90201 0x63a01fc01300fe 0x165c031889111fe)) (q (w 0x764486857b0a5e 0xc0098319007e 0x1fc021805b08c6 0x4a001c1750082) (w 0x4c1ca803f9712 0x106009827700fe 0x51c0f6884f0315 0x171408585b901b6)))) (q (q (q (w 0x178c1ca842d0c92 0x10e03f80130006 0x1e144ec87050cc9 0x75c0b987130326) (w 0x10c3a8874f0e82 0xc7c001807f0082 0x14600984f30026 0x102055cb890729)) (q (w 0x62407d40438086 0x82c35487050bfe 0x3ec33240b98f0a 0x2ee0c281890326) (w 0x3ec0c380e304dd 0x12c446f8563003e 0x1fc25b80bb0322 0x10a43c287510e4a))) (q (q (w 0x2ee22f8634803f 0x178c0f7801f0005 0x10403f8741096e 0x2e4021801300a2) (w 0x1c943a8874103de 0x178c03f80410086 0x14425b80030026 0xdf200fc01309e6)) (q (w 0x7c0058205007e 0x64c17b80ea807f 0x1d843b481730632 0x7c001831f007e) (w 0x78412d403f8026 0x60c2aa80a90786 0x15fc3568b89079a 0x14bc4868b8f061e))))) (q (q (q (q (w 0x824005859b007e 0x84c231859705e2 0x13bc00f80030026 0xfe00f82af0026) (w 0xb3c15d879d0625 0xc1048319002e 0x8438e841f08fa 0x200c01f805b08c6)) (q (w 0x5e009801f0016 0x6dc297845d0639 0x1d8427480168083 0x8438e841f0082) (w 0x2c01f805b08c6 0x200c00182090026 0x8240b54017803e 0x7c010c0170006))) (q (q (w 0x5cc4978102807f 0xfc00b82c1063e 0x3ea020c013003e 0x3b43c287cf0096) (w 0x14440f28237082e 0x824020852f0aaa 0x83c10580170b8a 0xf3440187210e8a)) (q (w 0x84c2cd803f0686 0xe00f80030026 0xc401802100b5 0x3741a04003803e) (w 0x5e02f80a08027 0x1a0a00fc38f0019 0x8a444f40218016 0x2c1b780e8807f)))) (q (q (q (w 0x7e422784568083 0xec400d4043809e 0xb404e4051891a 0x25dc4198774805b) (w 0x6c1c783b1001a 0x1abc119812d152e 0x25f406080030eda 0x13c02f80590096)) (q (w 0x25f44c1804280b7 0x142021c0c101de 0x13c02d80431336 0x3044be80ef00b2) (w 0x2a5c01640438006 0xf14006402d825a 0xb61198a97005a 0x14628385030fe9))) (q (q (w 0x10b412e80e506ad 0x1e2411d8127090a 0xfa4240899b114a 0x13b406080430006) (w 0x9ec1a486c08087 0x166212842d130e 0x16202dc2ff0ee9 0xfac216805b1306)) (q (w 0x1660218a570006 0x119a02dc2cf108d 0x184a02cc04300b2 0x286227809d848e) (w 0x2e6099824f0aed 0xa7c3f4801f0f9d 0x4b4016401f852e 0x7a06dc04b005b))))))))) (q (q (q (q (q (q (q (q (w 0xa5c2ed85bd00a2 0x7a406085e1047a 0x38e005858915fe 0xa5c14c850b003d) (w 0x7e0058aff03d2 0x942071c23b01c5 0x38c3b680c1003e 0x162418f80b90476)) (q (w 0x3bc06d86aa803f 0x7c060883314c6 0x7e21184250856 0x36e22785250bdd) (w 0x1dc200fc127003d 0x39600f80e3885a 0x12b203ac22900e9 0x216411486810a2e))) (q (q (w 0x138c3bc87390952 0x71c0028761024e 0x2c21587750152 0xb5c06d809c81d3) (w 0x1d843b48739024e 0x39421680e9000a 0x63200fc8c3003e 0x2c404ec00d078e)) (q (w 0x1a9a06dc40902ce 0x14e42ab83c5041a 0x874419832f001a 0x162457f8b89051e) (w 0xc2c04e40e58016 0x108c072840902ce 0x212c194409d803e 0x3204ec01f013a)))) (q (q (q (w 0x1194098834b0a12 0x8344f786aa81cb 0x7e04e801f0eaa 0x11ea074c0650061) (w 0x212c3b840eb85ae 0x3a00fc09d003e 0x504007c131008e 0x1c4c216871c808f)) (q (w 0xa3c13c85a8813b 0x3fe005835881db 0x1421180990e29 0x4bc3d1865e8133) (w 0x1624080c00b0586 0x266211801f0132 0x8ec0b981131169 0x10b43b487610207))) (q (q (w 0x40c3a7410b863e 0x1418f810b0ea2 0x7c110809c8207 0x2c110410b8016) (w 0x40c13c810a821f 0x26600f8099013a 0x1c7a081c21b16ad 0x2e242c980b90296)) (q (w 0x2ea2085c01f0846 0x42c04e800b0d06 0xca2085c099003e 0x1d3c3ac80b9049a) (w 0x108c00280990216 0xb1408c81008133 0x1c6c211800b0586 0xc2205cc01f0132))))) (q (q (q (q (w 0x2e407141018b32 0x101a04cc0990eaa 0x3e42b981170052 0x2632014c3dd0382) (w 0x4041178203004a 0x3e4126875f06de 0xf0437283dd10e2 0x4f418b8a711676)) (q (w 0x26401a87710846 0x2c00f871b0462 0x24a05cc09908ca 0x1c6c05c80938016) (w 0x108c04c80db003e 0xa741528634803f 0x2e606088c88133 0x1e8a06dc00b0389))) (q (q (w 0x2c43840e38016 0x42e00582b88203 0x2492089c00b0659 0x2c07841198016) (w 0x496005830081e3 0x1902099c00b0785 0x2c1fc41458016 0x52e005846e828f)) (q (w 0xf7a06bc00b01ad 0x2c11741538016 0x21e005808682cf 0x56a054c00b0151) (w 0x2c09f415b8016 0x5ae00582e2827f 0x52086c00b0219 0x2c04140158016)))) (q (q (q (w 0x7e00f88808017 0x40c085830701b5 0x36e120818a8107 0x6aa080c2310201) (w 0x127201cc1a30072 0xf041f6410b926a 0x2cd43a4417586ce 0xb44834177803e)) (q (w 0x5fc016417d8096 0x61618d89e282ff 0x61e0a283051129 0x18410988870ebd) (w 0x172c00786ab08ba 0xd438d400f88d6 0x2343a540618ee2 0x4640db80388313))) (q (q (w 0x5bc147800503ba 0x1c44076840b0462 0x624425801f02ee 0x7c0268177003e) (w 0xe620580ec803f 0x3a2076c0ff02ed 0x2b6438a40e980ce 0x3b400f8177000a)) (q (w 0x3fe4ff876081db 0x3b600f8b7301d9 0x7e0768b8b003d 0x2b92076c1fd01e5) (w 0xaa431381af02f2 0x77c06686470c02 0x4660e7831f04ba 0x26401fc4ff007d)))))) (q (q (q (q (q (w 0x4642d7829d02be 0x25c1298ac1039e 0x18d204cc31f0476 0x223c01fc31f007e) (w 0x4e23a801282df 0x120409380af01b5 0xdc06c8033155e 0x2f405b81f10c5a)) (q (w 0x3cc06a8b3304de 0xd438b40af8476 0x140c3b687690fea 0xa9401f40d98a0e) (w 0x2ea01fc807012e 0x56410040bb966e 0xa0c05d80b701c2 0xd4206dc8b70476))) (q (q (w 0x1874095c12b0772 0x8e1ba802282b3 0x201c11d8ac10231 0x25e53187c7012e) (w 0x22e34f808b0d4d 0x20d457282dd0369 0x8cc0d1816d101a 0x73c0a880970116)) (q (w 0xdbc11d88070f8e 0x1d3c02187428117 0xbc404c4097803e 0x92404540998182) (w 0x25c06087890132 0x1c52045c01f0b36 0x2563b08069012a 0x4331804b08d1)))) (q (q (q (w 0x9b441a80cb02da 0xa5c0a88313059e 0x63c488a508ca 0xbc411880690f3a) (w 0xdbc11d847d003e 0x5b411981a2812f 0x1c74106880d0d5a 0x8ec3e3815107b6)) (q (w 0x39204cc09706de 0x262072c43f1066 0x25404b82490182 0x22c00f859b055e) (w 0x25600187628117 0xc3ac80590e99 0x27bc3574059803e 0x1a4060871f14c6))) (q (q (w 0x7c15780030eea 0x1d4202cc08b00b2 0x1d1400180d90086 0x7c276801f00b2) (w 0x1a60b3831280b3 0x1e7416782310202 0x3b45b88b330e3a 0x1bc1f580ff06de)) (q (w 0xb3c1d1408b80b2 0x16541b78b3305c2 0x1dd41f580ff0a5e 0x2e2402c806f0116) (w 0x1be145870e80b3 0x81c295844906b9 0x22e2d78bab119e 0x1a1434388490039))))) (q (q (q (q (w 0x57c415808b111e 0x104423d401d8b5e 0x90416d88610a26 0x21640b7408b81a6) (w 0x13b43d6803e812f 0x30459b803f803e 0x16bc0af88830ea2 0x36c00e409980b2)) (q (w 0x15452b875b003b 0x34e00f84f300c6 0x18c02a8a570039 0xd5200ec01f09e6) (w 0x1114240847f07a2 0x18443f88a210b32 0x13cc11d801d0e8a 0x26402c80d3003e))) (q (q (w 0x1d4406d80b8803b 0x18c02a8a57003a 0x7c04c84f300b2 0x263c591818e803b) (w 0x30401f40998b5e 0x16bc0af847d0116 0x16a00ec059003a 0x232c14a89290462)) (q (w 0xc7c02c801d0a06 0x232c06080ba803b 0x15411d8283021e 0x7c2cd84d70132) (w 0x7c52b84f300b2 0x4aa00ec01d00c6 0x114c595861d009e 0x7d43048033006e)))) (q (q (q (w 0x2dc436889f00de 0x2ccc0af8751017a 0x3b4079882b01aa 0xc7c00e80590b5e) (w 0x7d40ac8b2a807f 0x8c442b40559056 0x48402a88cb12f2 0xdc229804f0066)) (q (w 0x227c03782cf0c5a 0x57c05e80b710da 0x171407980d51666 0xc7c01f847d0b5e) (w 0x745c5801d00b2 0x1c7a00ec01d16e2 0x10c12540338006 0x4f40004037803e))) (q (q (w 0x8c411d80370eb2 0x92c001803306de 0x166c0494001803e 0x2540198001003e) (w 0x25a000c01f003a 0xb4c46582d105aa 0xbc40d086cb0392 0x1d62019c1270542)) (q (w 0x7c01980378006 0x16442580008067 0x1db439e80ae8003 0xb3c0348314807f) (w 0xfc3ac81371666 0x1d8c38f836f0462 0xc00f403f8b8a 0x400e8059007e))))))) (q (q (q (q (q (q (w 0x740198058807f 0x7c0008803007e 0x6cc0d888d48067 0x8c56d8b331092) (w 0x400f8a57035a 0x7602c8033003a 0x7417888cb0045 0x602c80010066)) (q (w 0x7c00084e70185 0x461e380108003 0x1db200ec9030019 0xc10c401f8006) (w 0xce06c87508047 0xfe1cb87b51625 0x29a021c33f0299 0xe2202ac2d702e6))) (q (q (w 0x14c4af40598b32 0x27ec30986030c86 0xa2443088cf13ca 0x72c216842b0556) (w 0x190c10a40538002 0x123c1f4808f1742 0x21340e580d100a6 0x254c0a182fb129e)) (q (w 0x49c16b80511016 0x1e000800680a7 0x12ea02dc9530925 0x164c43540698a6a) (w 0x1be000819f099a 0xd6a045c0cf0311 0x40cf408f8002 0x25600082608127)))) (q (q (q (w 0x58204bc00104b1 0x41bd40998002 0x2be000837c814f 0x65a05bc0010485) (w 0x413e40b98002 0x2f600081128177 0x112a059c0010165 0x407840c18002)) (q (w 0x33e00081248187 0xaaa069c0010755 0x409940d98002 0x3b6000838081b7) (w 0x51a078c00107e9 0x420240f38002 0x44e00084428203 0x32208cc0010295))) (q (q (w 0x424c40c98002 0x49600082848243 0x133a062c0010189 0x40ad412b8002) (w 0x31e00080c68267 0xad209ec0010795 0x404441438002 0x51e00082728113)) (q (w 0x58a0a5c00102c9 0x409d414d8002 0x436000810c8277 0x2a09ac0010269) (w 0x404f400b8002 0x15602a87548003 0xcd2049c093021d 0x1dfc494829b0546))))) (q (q (q (q (w 0x10a4075409f8336 0x10442f640eb8862 0x118c02341598b6a 0x56e0638030808f) (w 0x15940708af500d9 0x24820afc80d04e2 0x754085833b0a62 0x1d7c3558445079a)) (q (w 0x2b5402e81150656 0x1d2420687fb01aa 0x42e526811880bb 0x11ea0b0c147021d) (w 0x25ba0b1c9290a06 0x6120b2c715000a 0x59e21884290b56 0x1e1a033c06701e9))) (q (q (w 0x2a3a07ac3d11182 0xa6c0d3861b014a 0x2963e78365047e 0x1d1a0b6c3290ee1) (w 0x22c47840cd819a 0xcf43a4416f8422 0x5e601b875482ef 0x6163a480030e99)) (q (w 0x5ba081c1030179 0xb2011c2110046 0x204032811701f2 0xb2032c12d01ba) (w 0x11ea016c15701d2 0x282a040c7050f0a 0x10cc33c87eb0cba 0x1efc3fa839b08aa)))) (q (q (q (w 0xb5c2118159059a 0x10ac3ed4117815e 0x14e055805282df 0x12f40ff418b863e) (w 0x3bc07d8ae511d6 0x213400b80d91216 0x202c17d822d111e 0x5e02882d7129e)) (q (w 0x45c060402d805a 0x2ec016818300aa 0x2043ab80b31066 0x62c16b840f09da) (w 0x302016c051063e 0x5fc3554051852e 0x2cc41988c700ab 0x1d9421687710142))) (q (q (w 0x1e1424940a1824e 0x4a402a40c1824e 0x2cc06087711066 0xc7c050848b089e) (w 0xb5c09387f70eca 0xb43aa80ab0eaa 0x1a2c1668206805b 0x19940ae80af0176)) (q (w 0x2504211842d013a 0x1c4c38b897d0916 0x13c16c801a8143 0x2bec1ab82cd01ce) (w 0x10ac24280af0176 0x1c4c38b8423013a 0xe7c0908a608037 0x6c24383470d52)))))) (q (q (q (q (q (w 0x254427687170142 0x120402d401b8e26 0x9ba027c44f0856 0x187c0ef8257005e) (w 0x74404c856507ae 0x287c1a386a907c6 0x2ac276801b009e 0xb438b871b0e26)) (q (w 0x1ed41af401b863e 0x1c84029402d872e 0x6e00d87110e82 0xa5409780e30619) (w 0x37407a83e6809f 0x25c0898031016a 0xc340a6808f059e 0x4bc0598231009e))) (q (q (w 0x6c2078147052a 0x14e062815a809f 0xb458882f502cd 0x10a40b182db05ba) (w 0x1d443ab878509de 0x1d7423d402d8e4a 0x20240e980c90efe 0x1d5c01687850b5e)) (q (w 0xb605587250ea2 0x15f409a80130061 0xb9407180cf0ae6 0x4bc059800701ae) (w 0x2e44338101001a 0x1e027801b005a 0x1d04016c0ab02c1 0x1d52003c01b000e)))) (q (q (q (w 0x1e00d8007005a 0xbea00dc4e30255 0x26fc176836505de 0x164c2d2402d89c6) (w 0x1c044828f014e 0x16e08a8188809f 0x16c224844f0059 0x62409387450e42)) (q (w 0x166c16b81770952 0xb60278711000e 0x14607580511011 0x22427187510e4a) (w 0xca400380050e9e 0xb6003802d0e26 0xb404685930339 0x1c01c80070112))) (q (q (w 0xc1c04d402d809e 0x4b4029803100e2 0x13e055802c8073 0x16e353815714d5) (w 0x29c306886f0129 0x2ac40a88809052e 0x1c4c3a8872501d6 0x14027874f02e6)) (q (w 0x14a04bc02d000e 0x2ec3f280ed0026 0x1a9c109821e8027 0x37408e80fc8133) (w 0x4b41e280850072 0x2cc0a780130132 0x34c0068ab102a2 0x25c3ab80bb0202))))) (q (q (q (q (w 0x13942c985e302e6 0x1c4c00380050e9e 0x1c049802d009e 0x1c0278740800f) (w 0x5a2009c541000f 0x20b403e402d804e 0x35416b8b91032a 0x13e3ea80068073)) (q (w 0x1d5400289270e9d 0x1c00980d5009e 0x7cc0af82fc800f 0xb5c003847d109a) (w 0x16bc3fa81150736 0x19c03280308027 0x2cc09186ad009f 0x1c232831f002e))) (q (q (w 0x26aa00bc00701ca 0x3ec3f5866f02b2 0xcc2d8806313d6 0x11f42f1801709de) (w 0x5e18f82d7000e 0x2fc4c481390145 0x1b41ea81590952 0x4c3c280a5013e)) (q (w 0x1dfc1cd800708fa 0x73418f89290a06 0xce16b894f0b5e 0xd84339829b1115) (w 0x1e1400981cd02c6 0x1c23e89290a06 0x13842d7831f05ae 0x5e00b80138066)))) (q (q (q (w 0x28c2019c0e50e39 0x108c1a386a91356 0x3ec1d787eb02e2 0xd40b0806313d6) (w 0xc7c00b80070066 0x58c16d81bc8067 0xd3c18f800708fa 0x492032c4a9042e)) (q (w 0xb7401f806502ce 0x1c23e80810e0a 0x5c0198983063e 0x4c400e401789da) (w 0x5c1578006803b 0x15c00b87110026 0x72009c017000e 0x10fc05d81010fd2))) (q (q (w 0x11f4072816c802f 0x1d2200ec0070026 0x11f40b6801d011a 0x13a00ec013000e) (w 0x202019c0b308ca 0x1d9418f800708fa 0xfe009801d05ae 0x1072027c17500f5)) (q (w 0x108c19d838f09b6 0x61c18980e3009e 0x4dc3b280cb01a2 0x232405a8295021e) (w 0xc24014404f917a 0x942b98053131a 0xf7407c81c101e2 0xa5409b8175001a)))))))) (q (q (q (q (q (q (w 0x26ca012c4650696 0x273c0c7860102e6 0x9c4c64029863e 0x5140c380f70286) (w 0x9e14a8313010e 0x9c16780df01c5 0xfa405a80bf01c2 0x4dc3b280250846)) (q (w 0x584232804f021e 0x4c003803f0e36 0x4c40a44025803a 0x1c0128465004f) (w 0xfe2788160804b 0x202c4ac80750159 0x253c05f81231342 0x241c16b812301de))) (q (q (w 0x1c6c27880330d56 0x9400e8007007e 0xfe00987350eca 0x137c01f80a714ed) (w 0x142012c007004a 0x1d14390847d0112 0x1340b08711000e 0x940098749003a)) (q (w 0x4c012817709c6 0x3fc1b784188027 0x2c3c13881c3097a 0x761f580d505ae) (w 0x4c00e80390025 0x4c4018006803b 0x9c43a98928804b 0xe63af836f032a)))) (q (q (q (w 0x35401c81810025 0x1ac0b6403985ae 0xe41f5800708fa 0x1c6a01cc013004a) (w 0xe6012803902c2 0x1c035805d0ee1 0x4c012803907d6 0xb60168094807f)) (q (w 0x11140c3803d0f6d 0x3dc01680530f02 0xc4c0a2822b016e 0xa5409b810f010e) (w 0x2b6c05f81ea805b 0xb416780e3038e 0x1c6c06a87650072 0x4c0128007007e))) (q (q (w 0x7456c8164804b 0x1c00983eb02c2 0xb60358108803b 0x11443fd81bb079d) (w 0xd3408a811115b6 0xc7c00e859b15aa 0xfac012802d0b5e 0x1c52003c0070026)) (q (w 0x4c0028ad50126 0x1e003801d004a 0x124a009c0c30ee5 0x76093816f12a2) (w 0x283400e80e5006d 0x8c001876d0eea 0x1c254831f09c2 0x1d240098770804b))))) (q (q (q (q (w 0x23c2009c007004a 0x943b8801307d6 0x10b402283e88027 0x4c18f812709c2) (w 0x91c09186ae804b 0x1c1450683650066 0xdc4df8003030a 0xc7c270801f004a)) (q (w 0x7e00380130952 0x5f41ab83bd00a9 0x12dc20781a90166 0x7c27187490ee6) (w 0x5aa012c00708fa 0x108c29a806904ea 0x11c008800d0372 0x165c0a0834b0216))) (q (q (w 0x12dc3a4801308c6 0x940bc801f0ee6 0xc92009cad9000e 0x1abc02f8a6301f6) (w 0x2cc018802b0092 0x1c3a680130ec6 0x1004098840e803f 0x110403c8105020e)) (q (w 0x2ec2cc8059001a 0x20a012c0c71066 0x1c407484ff038e 0xb54168802f025a) (w 0x894136826f0d5e 0x8e42c280250196 0x52c05d80c7012a 0x1d8c057801f0012)))) (q (q (q (w 0x1c3b6874d0026 0x49c4a0801c8013 0x1c4081813c803b 0xe84025805f0d5e) (w 0x1c098838f01f6 0x8a4112866e804b 0xdc012866707ca 0x642768705003a)) (q (w 0x243ba8785003e 0xc7c003876d0026 0x10a004c0030faa 0x14741ff87a104ce) (w 0x1dc4db81e7021a 0x2f408c813f026a 0x54c0bd88cd0296 0x14bc020840f08ee))) (q (q (w 0x1d24009875f0b2a 0x6600380090ee6 0x641f581fb0045 0x543af4019800e) (w 0x643aa87730026 0x1dd2004c0070012 0x22c2c98089033a 0x29c0d280070012)) (q (w 0x1d8a009c0090112 0x2404480050036 0x29c0d280070026 0x1d32009c0090112) (w 0x1d8c3ac87d115b2 0x69400380a7000a 0x4c00ac089014e 0x58438f40098012)))))) (q (q (q (q (w 0x4ea009c0070012 0x1c6c118829505d2 0x4e00980090006 0x29c04481a50e3d) (w 0x2600380090026 0x24009828f00dd 0x2423e80148013 0x2b5405540098026)) (q (w 0xfac05540138012 0x1d640098762802b 0x2ac0bc4013800e 0x1fc00cc009000e) (w 0x24003877309de 0x13bc07d8a168037 0x1ca403a401d8012 0x1c1400e86670246))) (q (q (w 0x1cf43b680170eea 0x3344f587eb08fa 0x1c277806301f6 0x1dcc38f801b0012) (w 0x9fc00c4017800e 0x5c00cc0030eaa 0x1e4402c89908037 0x23c29a8863131a)) (q (w 0x504054834b001a 0x6c23180010306 0x600480170006 0xf4c38d82b3001d) (w 0x5c0018001030a 0x600380090036 0x1c9a007c0150011 0x102424d8b9f0846)))) (q (q (q (w 0xcac23280b10022 0x3c3ac81730f26 0x2400380050ec6 0x6fc558400f8002) (w 0x1cc4ed800d0a3a 0x36004812d01e6 0x2c56580dd00a5 0x4b4079803b001a)) (q (w 0x264a005c0a901b6 0x2c353805b0236 0x2ac43c98155066e 0x2ac3a8874f02e6) (w 0xfac18f8593000a 0x3c00084770012 0x2c00a87128017 0x118c013400b8012))) (q (q (w 0x2e000800f0016 0x2b64006c009009a 0xf4c08f808a801f 0x166c088831f0016) (w 0x240068001001e 0x1dca005c2f10003 0x13c4055800500fe 0x2400387590026)) (w 0x4ca006c019000b 0x4002800d025e 0xb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,192),(1,2089081),(2,224),(3,127),(4,40),(5,65),(16,17114521793),(20,2109583548043203945836855756390406),(23,8120492039),(26,16980385985),(48,1117016410968490048),(63,8121024599),(73,2040001),(102,155656),(125,8120819720),(143,4612163447822148452393),(194,136353804173398),(291,27448066080),(399,67),(434,15053020595190753755202),(621,8389460045),(823,262472305868950137102397882384),(898,1024091),(1116,8120746025),(1206,6979977257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (w 0x22e40c7802f0051 0x13c407d80cd00fe 0x1c004877300c6 0x34048866e801b) (w 0x25b407d8365048e 0x13c403184db0e0a 0xc7c3b687750ee6 0x24002803508fa)) (q (w 0x84006c001000e 0xf4c08f400f8002 0x1843b2800f030a 0x1418f800d0006) (w 0x24c00580070012 0x2 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h15 h27 h28 h36 h42 h44 h50 h58 h59 h64 h76 h78 h79 h91 h100 h106 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u34 := (R u50 (R u42 (R u36 Z1726 36) 42) 50)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755182 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1168 85),Z2219,Z3319⟩,⟨(R u79 Z331 79),(R (R Z1445 u76 76) u91 91),Z2439,Z3813⟩,⟨(R u78 Z720 78),Z1633,(R u37 (R u21 Z2710 21) 37),Z4043⟩,⟨(R Z988 u91 91),(R u37 Z1914 37),(R u121 Z2942 121),(R Z988 u91 91)⟩⟩,⟨⟨(R (R Z61 u34 34) u130 130),(R u120 Z1217 120),Z2325,Z3491⟩,⟨(R u1 Z408 1),Z1513,(R Z2485 u128 128),Z3904⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),(R Z2804 u114 114),Z4083⟩,⟨Z1033,(R u101 Z1987 101),Z3098,Z1033⟩⟩,⟨⟨(R u65 Z127 65),(R u57 (R u27 Z1251 27) 57),(R u78 Z2375 78),Z3547⟩,⟨(R u42 (R u12 Z475 12) 42),(R u78 Z1540 78),(R (R Z2616 u59 59) u179 179),Z3992⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,(R u120 Z2886 120),Z4124⟩,⟨(R u85 Z1069 85),(R u120 Z2045 120),(R u121 Z3143 121),(R u85 Z1069 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1339,Z2413,Z3651⟩,⟨(R u12 Z566 12),(R u79 Z1582 79),(R u50 Z2649 50),Z4019⟩,⟨Z904,(R u37 Z1879 37),(R u57 Z2926 57),Z4152⟩,⟨(R u85 Z1109 85),(R u42 Z2124 42),(R Z3210 u128 128),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1182,Z2255,Z3325⟩,⟨(R u79 Z346 79),(R u21 Z1456 21),(R (R Z2457 u44 44) u176 176),Z3823⟩,⟨(R u79 Z751 79),Z1640,(R u101 (R u85 Z2736 85) 101),Z4048⟩,⟨Z1001,(R u101 Z1940 101),(R u121 Z2973 121),Z1001⟩⟩,⟨⟨(R u65 Z69 65),Z1222,(R u42 Z2335 42),Z3501⟩,⟨(R u65 Z434 65),(R Z1524 u14 14),(R u57 (R u50 Z2490 50) 57),Z3913⟩,⟨Z797,(R (R (R Z1762 u100 100) u106 106) u114 114),Z2826,Z4089⟩,⟨Z1040,(R u101 Z1997 101),(R Z3103 u128 128),Z1040⟩⟩,⟨⟨Z139,Z1288,Z2385,Z3601⟩,⟨(R (R Z509 u76 76) u106 106),Z1544,Z2626,Z4000⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1814 u100 100),(R u120 Z2897 120),Z4130⟩,⟨(R u21 Z1077 21),Z2052,Z3167,(R u21 Z1077 21)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u27 Z1358 27),(R u79 Z2417 79),Z3666⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u79 Z1589 79),Z2656,Z4025⟩,⟨(R Z932 u114 114),(R u101 Z1890 101),(R u121 Z2930 121),Z4158⟩,⟨Z1129,(R (R (R (R u42 (R Z2143 u34 34) 42) u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1196,(R u37 Z2278 37),Z3373⟩,⟨Z373,(R u85 Z1475 85),Z2462,Z3866⟩,⟨(R u79 Z762 79),(R Z1655 u128 128),Z2753,Z4069⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1959 37),(R u121 Z3027 121),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1226 120),(R u42 Z2346 42),Z3517⟩,⟨(R u65 Z449 65),(R u78 Z1529 78),(R (R (R u50 (R Z2565 u34 34) 50) u58 58) u178 178),Z3981⟩,⟨(R u79 (R u78 Z807 78) 79),(R u36 Z1772 36),(R u120 Z2838 120),Z4093⟩,⟨(R u21 Z1052 21),(R u36 Z2016 36),(R u57 Z3111 57),(R u21 Z1052 21)⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2394,Z3608⟩,⟨(R u27 (R u12 Z520 12) 27),(R u27 Z1554 27),Z2639,Z4008⟩,⟨Z883,(R (R (R u36 (R Z1840 u34 34) 36) u44 44) u164 164),(R (R u120 Z2907 120) u128 128),Z4135⟩,⟨(R u21 Z1083 21),Z2064,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1083 21)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u79 Z2424 79),Z3690⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1606,(R u50 (R u36 Z2663 36) 50),Z4031⟩,⟨(R u27 Z944 27),(R u101 Z1896 101),(R u121 Z2934 121),Z4165⟩,⟨(R u21 Z1140 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3258 u128 128),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨Z35,Z1213,(R u37 Z2291 37),Z3446⟩,⟨Z400,Z1501,Z2476,Z3899⟩,⟨(R u79 Z773 79),Z1659,(R u120 Z2793 120),Z4074⟩,⟨Z1022,(R u37 Z1970 37),(R u121 Z3039 121),Z1022⟩⟩,⟨⟨(R u65 Z117 65),Z1235,(R u78 Z2365 78),Z3524⟩,⟨(R u42 (R u12 Z463 12) 42),(R u78 Z1536 78),Z2604,Z3987⟩,⟨(R u78 Z817 78),Z1782,(R u120 Z2842 120),Z4099⟩,⟨(R u85 Z1062 85),(R u36 Z2024 36),Z3129,(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1335,(R Z2408 u15 15),Z3644⟩,⟨(R u27 Z532 27),Z1562,Z2644,Z4014⟩,⟨(R u50 Z898 50),(R u37 Z1873 37),(R (R u120 Z2911 120) u128 128),Z4140⟩,⟨(R u85 Z1105 85),(R u57 Z2076 57),(R Z3206 u128 128),(R u85 Z1105 85)⟩⟩,⟨⟨(R u78 Z291 78),Z1438,(R u79 Z2428 79),Z3754⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2682,Z4036⟩,⟨Z959,Z1905,(R u121 Z2938 121),Z959⟩,⟨(R u85 Z1157 85),Z2201,(R Z3262 u128 128),(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1169 85),Z2220,Z3321⟩,⟨(R u79 Z334 79),Z1447,Z2444,Z3817⟩,⟨(R u78 Z721 78),Z1634,(R u37 (R u21 Z2716 21) 37),Z4044⟩,⟨Z989,(R u101 Z1933 101),(R u121 Z2943 121),Z989⟩⟩,⟨⟨(R u65 Z64 65),(R u120 Z1218 120),Z2329,Z3495⟩,⟨(R u1 Z415 1),Z1515,(R Z2486 u128 128),Z3905⟩,⟨(R u12 Z794 12),(R u101 (R u65 Z1698 65) 101),Z2806,Z4084⟩,⟨Z1037,(R u101 Z1988 101),(R Z3099 u128 128),Z1037⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1268 121),(R Z2376 u106 106),Z3550⟩,⟨(R u42 Z479 42),Z1541,(R Z2617 u179 179),Z3997⟩,⟨(R u21 (R u1 Z842 1) 21),Z1810,(R u120 Z2889 120),Z4126⟩,⟨(R u85 Z1073 85),Z2046,(R u121 Z3144 121),(R u85 Z1073 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1340,Z2414,Z3661⟩,⟨(R u12 Z567 12),Z1583,(R u50 (R u36 Z2650 36) 50),Z4020⟩,⟨Z920,(R u37 Z1882 37),(R u57 Z2927 57),Z4153⟩,⟨(R u85 Z1111 85),(R (R (R (R u42 (R Z2138 u34 34) 42) u44 44) u58 58) u170 170),Z3211,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1187,(R (R (R Z2271 u76 76) u100 100) u106 106),Z3327⟩,⟨(R Z349 u69 69),(R u21 Z1461 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u79 Z754 79),Z1643,(R u101 (R u85 Z2742 85) 101),Z4049⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1941 101),(R u121 Z2976 121),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z88,(R u120 Z1223 120),(R u42 Z2340 42),Z3503⟩,⟨(R u65 Z437 65),(R Z1525 u14 14),(R u50 Z2548 50),Z3915⟩,⟨(R (R Z801 u14 14) u15 15),Z1765,(R Z2829 u56 56),Z4090⟩,⟨Z1041,(R u101 Z1998 101),(R Z3104 u128 128),Z1041⟩⟩,⟨⟨Z141,Z1296,Z2387,Z3602⟩,⟨Z512,(R u78 Z1545 78),Z2630,Z4003⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1825 36),(R u120 Z2901 120),Z4131⟩,⟨(R u21 Z1078 21),(R u120 Z2053 120),Z3168,(R u21 Z1078 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u79 Z2418 79),Z3668⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u79 Z1595 79),(R u36 Z2657 36),Z4027⟩,⟨(R Z934 u114 114),(R u101 Z1892 101),(R u121 Z2931 121),Z4159⟩,⟨(R u21 Z1130 21),Z2170,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1199,(R u37 Z2284 37),Z3384⟩,⟨(R Z375 u136 136),(R u85 Z1487 85),Z2466,Z3868⟩,⟨(R u79 Z764 79),(R Z1656 u128 128),(R u50 Z2770 50),Z4070⟩,⟨Z1016,(R u37 Z1960 37),(R u121 Z3028 121),Z1016⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1227 120),(R Z2353 u14 14),Z3519⟩,⟨Z455,Z1530,(R (R (R u50 (R Z2566 u34 34) 50) u58 58) u178 178),Z3982⟩,⟨(R u79 Z811 79),(R u36 Z1773 36),(R u120 Z2839 120),Z4094⟩,⟨(R u21 Z1057 21),(R u36 Z2018 36),(R u57 Z3112 57),(R u21 Z1057 21)⟩⟩,⟨⟨(R u12 Z152 12),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2399,Z3609⟩,⟨(R u12 Z521 12),Z1557,Z2641,Z4011⟩,⟨Z894,(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u164 164),(R u120 Z2908 120),Z4136⟩,⟨(R u21 Z1085 21),(R u57 (R u42 Z2067 42) 57),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1085 21)⟩⟩,⟨⟨(R u78 Z287 78),Z1431,Z2425,Z3746⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1608,(R u36 Z2667 36),Z4032⟩,⟨(R u27 Z945 27),(R u101 Z1898 101),(R u121 Z2935 121),Z4166⟩,⟨(R u21 Z1142 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3259 u128 128),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1214,(R u101 Z2304 101),Z3449⟩,⟨Z403,Z1504,(R Z2482 u128 128),Z3900⟩,⟨(R u79 Z774 79),(R u37 (R u1 Z1672 1) 37),(R u120 Z2794 120),Z4076⟩,⟨Z1026,(R u37 Z1972 37),Z3052,Z1026⟩⟩,⟨⟨(R u65 Z118 65),(R u57 (R u27 Z1239 27) 57),Z2369,Z3525⟩,⟨(R u42 Z469 42),Z1537,Z2610,Z3988⟩,⟨(R u78 Z818 78),Z1785,Z2849,Z4100⟩,⟨(R u85 Z1064 85),Z2026,(R u121 Z3132 121),(R u85 Z1064 85)⟩⟩,⟨⟨(R u36 Z157 36),Z1336,Z2409,Z3645⟩,⟨(R u79 Z551 79),(R u27 Z1566 27),Z2645,Z4015⟩,⟨(R u50 Z899 50),(R u37 Z1874 37),(R u57 Z2923 57),Z4148⟩,⟨(R u85 Z1106 85),(R u57 Z2080 57),(R Z3207 u128 128),(R u85 Z1106 85)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z1441 u76 76) u91 91),Z2429,Z3756⟩,⟨(R u78 Z654 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2691 120),Z4037⟩,⟨Z969,(R u37 Z1907 37),(R u121 Z2939 121),Z969⟩,⟨(R u85 Z1159 85),Z2205,Z3263,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1170 85),Z2221,Z3322⟩,⟨(R u79 Z335 79),(R u21 Z1449 21),Z2450,Z3820⟩,⟨(R u78 Z722 78),Z1637,(R u37 (R u21 Z2719 21) 37),Z4045⟩,⟨Z990,(R u101 Z1934 101),(R u121 Z2944 121),Z990⟩⟩,⟨⟨(R u65 Z66 65),Z1219,(R u42 Z2330 42),Z3496⟩,⟨(R u1 Z417 1),Z1518,(R Z2487 u128 128),Z3908⟩,⟨(R u12 Z795 12),(R u101 (R u65 Z1703 65) 101),Z2823,Z4085⟩,⟨Z1038,(R u101 Z1995 101),(R Z3100 u128 128),Z1038⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1271 121),Z2382,Z3551⟩,⟨(R u78 Z491 78),(R u78 Z1542 78),(R (R Z2618 u59 59) u179 179),Z3998⟩,⟨(R u21 (R u1 Z847 1) 21),Z1811,(R u120 Z2891 120),Z4127⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2047 120),Z3158,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z173,(R u27 Z1353 27),(R u79 Z2415 79),Z3663⟩,⟨(R u12 Z570 12),(R u79 Z1587 79),(R u50 Z2651 50),Z4021⟩,⟨Z923,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z4156⟩,⟨(R u85 Z1112 85),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3227,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1190,(R (R (R Z2273 u76 76) u100 100) u106 106),Z3328⟩,⟨Z371,(R u21 Z1462 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3825⟩,⟨(R u79 Z756 79),Z1653,(R u101 (R u85 Z2745 85) 101),Z4065⟩,⟨(R (R Z1013 u28 28) u148 148),Z1957,(R u121 Z2979 121),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1224 120),(R u42 Z2341 42),Z3505⟩,⟨(R u65 Z441 65),(R Z1526 u14 14),(R (R (R u50 (R Z2562 u34 34) 50) u58 58) u178 178),Z3916⟩,⟨(R u79 (R u78 Z805 78) 79),(R u36 Z1770 36),(R Z2830 u56 56),Z4091⟩,⟨(R u21 Z1044 21),Z2009,Z3105,(R u21 Z1044 21)⟩⟩,⟨⟨(R u12 Z149 12),Z1305,Z2388,Z3603⟩,⟨(R u27 (R u12 Z515 12) 27),(R u78 Z1546 78),Z2633,Z4004⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1828 36),(R u120 Z2904 120),Z4132⟩,⟨(R u21 Z1080 21),(R u120 Z2057 120),Z3178,(R u21 Z1080 21)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2420,Z3670⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u79 Z1599 79),(R u50 (R u36 Z2661 36) 50),Z4028⟩,⟨Z936,(R u101 Z1894 101),(R u121 Z2932 121),Z4160⟩,⟨(R u21 Z1131 21),Z2188,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1205 u56 56),(R u37 Z2287 37),Z3443⟩,⟨Z383,Z1496,Z2472,Z3870⟩,⟨(R u79 Z765 79),(R Z1657 u128 128),(R u50 Z2771 50),Z4072⟩,⟨Z1020,(R u37 Z1961 37),(R u121 Z3036 121),Z1020⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1228 120),Z2358,Z3521⟩,⟨Z459,(R u78 Z1532 78),(R (R (R u50 (R Z2567 u34 34) 50) u58 58) u178 178),Z3983⟩,⟨(R u79 Z812 79),(R u36 Z1774 36),(R u120 Z2840 120),Z4097⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2020,(R u57 Z3117 57),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u36 Z154 36),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2404 u15 15),Z3610⟩,⟨(R u27 (R u12 Z522 12) 27),(R u27 Z1558 27),Z2642,Z4012⟩,⟨(R u50 Z896 50),(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R u120 Z2909 120) u128 128),Z4138⟩,⟨(R u85 Z1103 85),(R u57 (R u42 Z2070 42) 57),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1103 85)⟩⟩,⟨⟨(R u78 Z288 78),Z1433,(R u79 Z2426 79),Z3752⟩,⟨(R u79 (R u78 Z645 78) 79),Z1609,(R u120 Z2678 120),Z4033⟩,⟨(R u27 Z954 27),(R u101 Z1901 101),(R u121 Z2936 121),Z4167⟩,⟨(R u21 Z1144 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3260 u128 128),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1215 120),(R u101 Z2307 101),Z3473⟩,⟨Z404,Z1507,Z2483,Z3901⟩,⟨(R u79 Z775 79),(R u37 (R u1 Z1677 1) 37),(R u120 Z2795 120),Z4077⟩,⟨Z1028,(R u101 Z1985 101),Z3088,Z1028⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1242 57),(R u78 Z2370 78),Z3545⟩,⟨(R u12 Z473 12),(R u78 Z1538 78),Z2613,Z3989⟩,⟨(R u78 Z819 78),Z1791,Z2850,Z4101⟩,⟨(R u85 Z1066 85),(R u36 Z2029 36),(R u121 Z3137 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1337,Z2411,Z3647⟩,⟨(R u79 Z556 79),(R u27 Z1571 27),Z2646,Z4016⟩,⟨(R u50 Z901 50),(R u37 Z1875 37),(R u57 Z2924 57),Z4149⟩,⟨(R u85 Z1107 85),(R u121 Z2102 121),(R Z3208 u128 128),(R u85 Z1107 85)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1443 u76 76) u91 91),Z2435,Z3810⟩,⟨(R u78 Z706 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2697 u100 100) u114 114),Z4040⟩,⟨Z972,(R u37 Z1908 37),(R u121 Z2940 121),Z972⟩,⟨(R u85 Z1166 85),Z2217,Z3317,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1180,Z2222,Z3323⟩,⟨(R u79 Z344 79),(R u21 Z1452 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3821⟩,⟨(R u78 Z723 78),Z1638,(R u37 (R u21 Z2720 21) 37),Z4047⟩,⟨Z995,(R u101 Z1939 101),(R u121 Z2945 121),Z995⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1221 120),Z2332,Z3500⟩,⟨(R Z429 u137 137),(R Z1521 u14 14),Z2488,Z3909⟩,⟨(R u12 Z796 12),(R u101 (R u65 Z1704 65) 101),Z2824,Z4086⟩,⟨Z1039,(R u101 Z1996 101),(R Z3101 u128 128),Z1039⟩⟩,⟨⟨(R u65 Z130 65),(R Z1282 u91 91),Z2383,Z3598⟩,⟨(R u78 Z502 78),(R u78 Z1543 78),(R (R Z2619 u59 59) u179 179),Z3999⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1813 u100 100),(R u120 Z2892 120),Z4128⟩,⟨Z1076,(R u120 Z2051 120),Z3166,Z1076⟩⟩,⟨⟨Z179,(R u27 Z1355 27),Z2416,Z3665⟩,⟨(R u12 Z576 12),Z1588,(R u36 Z2655 36),Z4024⟩,⟨Z926,(R u101 Z1889 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4157⟩,⟨Z1128,(R (R (R (R u42 (R Z2141 u34 34) 42) u44 44) u58 58) u170 170),Z3231,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1193,(R (R (R Z2275 u76 76) u100 100) u106 106),Z3372⟩,⟨Z372,(R Z1470 u157 157),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u79 Z761 79),(R Z1654 u128 128),(R u101 (R u85 Z2746 85) 101),Z4066⟩,⟨(R (R Z1014 u28 28) u148 148),Z1958,(R u121 Z3026 121),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z91 1),Z1225,Z2343,Z3506⟩,⟨(R u65 Z443 65),Z1527,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3917⟩,⟨(R u79 (R u78 Z806 78) 79),(R u36 Z1771 36),(R u120 Z2837 120),Z4092⟩,⟨(R u21 Z1050 21),Z2011,(R u57 Z3106 57),(R u21 Z1050 21)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2390,Z3604⟩,⟨(R u12 Z516 12),Z1553,Z2636,Z4007⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u164 164),(R (R u120 Z2906 120) u128 128),Z4134⟩,⟨(R u21 Z1081 21),(R Z2059 u100 100),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1081 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u79 Z2421 79),Z3689⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z1601 u91 91),(R u50 Z2662 50),Z4029⟩,⟨(R u27 Z941 27),(R u101 Z1895 101),(R u121 Z2933 121),Z4161⟩,⟨(R u21 Z1133 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1206 u56 56),(R u37 Z2290 37),Z3445⟩,⟨Z386,Z1500,Z2474,Z3872⟩,⟨(R u79 Z772 79),(R Z1658 u128 128),(R Z2777 u56 56),Z4073⟩,⟨Z1021,(R u37 Z1969 37),(R u121 Z3037 121),Z1021⟩⟩,⟨⟨(R u1 Z104 1),Z1229,(R u78 Z2359 78),Z3522⟩,⟨(R u12 Z462 12),Z1533,Z2594,Z3984⟩,⟨(R u79 Z813 79),(R u36 Z1775 36),(R u120 Z2841 120),Z4098⟩,⟨(R u85 Z1060 85),(R u36 Z2022 36),(R u57 Z3118 57),(R u85 Z1060 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1315,(R Z2406 u15 15),Z3613⟩,⟨(R u27 Z528 27),(R u27 Z1560 27),Z2643,Z4013⟩,⟨Z897,(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u164 164),(R (R u120 Z2910 120) u128 128),Z4139⟩,⟨(R u85 Z1104 85),(R u57 (R u42 Z2074 42) 57),(R Z3205 u128 128),(R u85 Z1104 85)⟩⟩,⟨⟨(R u78 Z290 78),Z1435,(R u79 Z2427 79),Z3753⟩,⟨(R u79 (R u78 Z647 78) 79),Z1614,(R u120 Z2680 120),Z4035⟩,⟨(R u27 Z956 27),(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121),(R u27 Z956 27)⟩,⟨(R u85 Z1156 85),Z2198,(R Z3261 u128 128),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1216,(R u101 Z2311 101),Z3488⟩,⟨Z405,Z1511,(R Z2484 u128 128),Z3903⟩,⟨(R u79 Z776 79),(R u37 (R u1 Z1678 1) 37),Z2799,Z4078⟩,⟨Z1029,(R u101 Z1986 101),Z3092,Z1029⟩⟩,⟨⟨(R u65 Z126 65),(R u57 (R u27 Z1248 27) 57),(R u78 Z2371 78),Z3546⟩,⟨(R u42 (R u12 Z474 12) 42),Z1539,(R (R Z2615 u59 59) u179 179),Z3991⟩,⟨Z823,Z1808,Z2858,Z4102⟩,⟨(R u85 Z1068 85),(R Z2035 u56 56),(R u121 Z3138 121),(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1338,(R u79 Z2412 79),Z3649⟩,⟨(R (R Z562 u76 76) u91 91),(R Z1577 u15 15),Z2647,Z4017⟩,⟨(R u50 Z903 50),(R u37 Z1878 37),(R u57 Z2925 57),Z4151⟩,⟨(R u85 Z1108 85),(R u121 Z2106 121),Z3209,(R u85 Z1108 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R Z1444 u76 76) u91 91),Z2437,Z3811⟩,⟨(R u78 Z718 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2700,Z4041⟩,⟨(R Z983 u91 91),(R u37 Z1913 37),(R u121 Z2941 121),(R Z983 u91 91)⟩,⟨(R u85 Z1167 85),Z2218,Z3318,(R u85 Z1167 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
