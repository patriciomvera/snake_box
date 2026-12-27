import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2652047 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879702695) (lf 60480052314150) (lf 11274616867)) (node (lf 94567664820356) (lf 2039961) (lf 141303419314385) (lf 15772336214)) (node (lf 118209782145159) (lf 43985163288584) (lf 3227907) (lf 118209782145159)) (node (lf 88858040197222780681601030) (lf 51682885648454) (lf 3211615) (lf 88858040197222780681601030))) (node (node (lf 1089541) (lf 132503030849681) (lf 132506789388457) (lf 1925155)) (node (lf 936845489248256136) (lf 1548475) (lf 2007251) (lf 131956831289446)) (node (lf 12550660251) (lf 7449747535) (lf 3244315) (lf 12550660251)) (node (lf 26391030841380) (lf 16711884953) (lf 3309935) (lf 26391030841380))) (node (node (lf 2617434119) (lf 3691405331) (lf 68726792429645) (lf 136350717116456)) (node (lf 1243006692703223812) (lf 1548465) (lf 16577781975) (lf 1243006692703223812)) (node (lf 319523) (lf 16040714383) (lf 3260715) (lf 319523)) (node (lf 483375) (lf 53332689952801) (lf 131951059927056) (lf 483375))) (node (node (lf 2751537159) (lf 30239992635415) (lf 132507192058063) (lf 126456051843126)) (node (lf 47832446984211) (lf 6912860231) (lf 68727732019261) (lf 47832446984211)) (node (lf 88255274414894044026257412) (lf 16107839694) (lf 3227973) (lf 88255274414894044026257412)) (node (lf 12684992677) (lf 55531914428452) (lf 136349643374616) (lf 12684992677)))) (node (node (node (lf 286739) (lf 16040583343) (lf 9076870068535266394278) (lf 12214255651)) (node (lf 96217938927759) (lf 4094124083) (lf 9445818464107209818288) (lf 15301640288)) (node (lf 18143619768341) (lf 745549) (lf 3318163) (lf 18143619768341)) (node (lf 127005875314855) (lf 122610110881991) (lf 3195235) (lf 127005875314855))) (node (node (lf 2483200005) (lf 11879686289) (lf 1117024664621449384) (lf 16644333688)) (node (lf 1812111379) (lf 1564735) (lf 2023603) (lf 16644923512)) (node (lf 105014032031887) (lf 7449862223) (lf 3293473) (lf 105014032031887)) (node (lf 11879653543) (lf 549490837693284378) (lf 3219847) (lf 11879653543))) (node (node (lf 11208302727) (lf 6863008549520194945170) (lf 13429788191944442740780) (lf 117659824472116)) (node (lf 1220755) (lf 1630403) (lf 16712130793) (lf 1220755)) (node (lf 1368227) (lf 7583965263) (lf 3211569) (lf 1368227)) (node (lf 1925293) (lf 6510215200) (lf 10200834072) (lf 1925293))) (node (node (lf 22541666230281) (lf 30239925518358) (lf 62129856946257) (lf 12214829110)) (node (lf 87421443301523) (lf 56630687948871) (lf 8389492796) (lf 87421443301523)) (node (lf 125906229502117) (lf 5839151123) (lf 3227975) (lf 125906229502117)) (node (lf 15906218125) (lf 8707908163813707907236) (lf 11275583528) (lf 15906218125)))) (node (node (node (lf 1335429) (lf 62125695688745) (lf 9076870067985174806694) (lf 14362001443)) (node (lf 927837190414786694) (lf 12550824091) (lf 1007699) (lf 16643981408)) (node (lf 17593863946260) (lf 1925327) (lf 3227925) (lf 17593863946260)) (node (lf 127005338427527) (lf 9076798002144061571270) (lf 3178861) (lf 127005338427527))) (node (node (lf 13221568645) (lf 16174686377) (lf 2056427) (lf 100066832859176)) (node (lf 10134659219) (lf 12819325087) (lf 9224480056518695862450) (lf 16644014200)) (node (lf 999903581552459926) (lf 14966989007) (lf 3227941) (lf 999903581552459926)) (node (lf 11342749833) (lf 6510338135) (lf 98965710602256) (lf 11342749833))) (node (node (lf 11208417415) (lf 33538661720085) (lf 1957999) (lf 15772057652)) (node (lf 1220741) (lf 6778626117) (lf 9445854497302812360920) (lf 1220741)) (node (lf 29140078370853) (lf 5436448785) (lf 3178813) (lf 29140078370853)) (node (lf 1053944579064430754) (lf 15504023779) (lf 100065759117336) (lf 1053944579064430754))) (node (node (lf 84122371432583) (lf 1499305) (lf 62129789829200) (lf 15436636262)) (node (lf 118207768879239) (lf 118211393151111) (lf 8188182590) (lf 118207768879239)) (node (lf 30239724216359) (lf 1728659) (lf 3260747) (lf 30239724216359)) (node (lf 4228259887) (lf 1892455) (lf 14362591318) (lf 4228259887)))) (node (node (node (lf 1597575) (lf 11216124826914795126800) (lf 136905372803303) (lf 15301640227)) (node (lf 79724190736521) (lf 68723570860085) (lf 679987) (lf 131956697071716)) (node (lf 972861642219094152) (lf 7315497029) (lf 3227927) (lf 972861642219094152)) (node (lf 1384489) (lf 9076798002144061472918) (lf 3211631) (lf 1384489))) (node (node (lf 1105927) (lf 3691421747) (lf 62129722662957) (lf 125355600674856)) (node (lf 7748434236364146507923) (lf 105015642808479) (lf 16443547829) (lf 7748434236364146507923)) (node (lf 158331889188880) (lf 16040714439) (lf 3309863) (lf 158331889188880)) (node (lf 385069) (lf 12913153249393756520526) (lf 9664462864) (lf 385069))) (node (node (lf 13745036271623) (lf 32988905898004) (lf 7584210991) (lf 13087719478)) (node (lf 47830433718291) (lf 15369543813) (lf 8389615675) (lf 47830433718291)) (node (lf 55528088969221) (lf 7583965201) (lf 3309887) (lf 55528088969221)) (node (lf 4094009381) (lf 55531981545509) (lf 125354526933016) (lf 4094009381))) (node (node (lf 756683911430455428) (lf 1482905) (lf 132507192107185) (lf 1597564)) (node (lf 118209782145171) (lf 1035941177349128326) (lf 17249009904) (lf 118209782145171)) (node (lf 56627600613383) (lf 1761367) (lf 3162451) (lf 56627600613383)) (node (lf 7449468967) (lf 61029808136231) (lf 1925278) (lf 7449468967))))) (node (node (node (node (lf 155653) (lf 12819226791) (lf 128108608413863) (lf 11275624488)) (node (lf 1171471) (lf 1116992775226982552) (lf 9445818464107210014928) (lf 131955757547606)) (node (lf 6715326495144419672198) (lf 4698177544) (lf 3252619) (lf 6715326495144419672198)) (node (lf 88859811084653856798556166) (lf 51682885648406) (lf 3293535) (lf 88859811084653856798556166))) (node (node (lf 1409359877) (lf 11879686313) (lf 136905372803241) (lf 1925283)) (node (lf 936845489248239752) (lf 1548469) (lf 2056439) (lf 136354877866086)) (node (lf 12550627475) (lf 6375989319) (lf 3178785) (lf 12550627475)) (node (lf 22542538801160) (lf 136354006220952) (lf 3342703) (lf 22542538801160))) (node (node (lf 4764917767) (lf 12550840499) (lf 68726792429613) (lf 11275305000)) (node (lf 1243022085866012676) (lf 2105521) (lf 16577781943) (lf 1243022085866012676)) (node (lf 417827) (lf 8781650092566125265038) (lf 3309867) (lf 417827)) (node (lf 1342104577880981538) (lf 6510329936) (lf 136349106503696) (lf 1342104577880981538))) (node (node (lf 22541666164741) (lf 34638307581975) (lf 132507192058031) (lf 15772074038)) (node (lf 47832446984199) (lf 6912925767) (lf 8389607532) (lf 47832446984199)) (node (lf 125905692598437) (lf 14027440272) (lf 3293509) (lf 125905692598437)) (node (lf 11611185293) (lf 59380406452260) (lf 10201563160) (lf 11611185293)))) (node (node (node (lf 1161947396767268868) (lf 16040452239) (lf 8781695141208057757862) (lf 12215148598)) (node (lf 113810124972175) (lf 4094124059) (lf 9445818464106941382832) (lf 15435874400)) (node (lf 13745439023113) (lf 745551) (lf 3326211) (lf 13745439023113)) (node (lf 127004935774343) (lf 119311441649815) (lf 3228003) (lf 127004935774343))) (node (node (lf 4630683653) (lf 16174686381) (lf 1941739) (lf 1015843)) (node (lf 5570207763) (lf 4228341815) (lf 2056419) (lf 1925244)) (node (lf 122606218043535) (lf 7449731087) (lf 3326241) (lf 122606218043535)) (node (lf 128104984289447) (lf 1826911) (lf 83572547584016) (lf 128104984289447))) (node (node (lf 13355786375) (lf 1482805) (lf 132507057823917) (lf 12080382004)) (node (lf 1253525) (lf 1728707) (lf 16712114409) (lf 1253525)) (node (lf 1466531) (lf 62128917192783) (lf 3260721) (lf 1466531)) (node (lf 1925295) (lf 1859683) (lf 10939990040) (lf 1925295))) (node (node (lf 1677860873) (lf 34088551759894) (lf 62129856946225) (lf 14362894422)) (node (lf 118207768879251) (lf 56630687883271) (lf 8255168575) (lf 118207768879251)) (node (lf 125906229436549) (lf 6107586579) (lf 3162443) (lf 125906229436549)) (node (lf 8707709976289488437388) (lf 9003056068993060733092) (lf 12080889908) (lf 8707709976289488437388)))) (node (node (node (lf 1597573) (lf 62125695672361) (lf 132506789404901) (lf 14362632278)) (node (lf 1187857) (lf 16845856923) (lf 1007667) (lf 1015904)) (node (lf 13745371906056) (lf 15705161922) (lf 3277077) (lf 13745371906056)) (node (lf 127005875298439) (lf 8191327264458147414166) (lf 3195245) (lf 127005875298439))) (node (node (lf 13221601413) (lf 132503030800529) (lf 1941613) (lf 13087604776)) (node (lf 10403111059) (lf 12819292319) (lf 16712114405) (lf 10403111059)) (node (lf 999903581552459918) (lf 16040730831) (lf 3309861) (lf 999903581552459918)) (node (lf 15637815465) (lf 6510338127) (lf 100065222246416) (lf 15637815465))) (node (node (lf 13355901063) (lf 32988906012708) (lf 7584211047) (lf 131953475846196)) (node (lf 1482901) (lf 5167947781) (lf 2056315) (lf 1482901)) (node (lf 55528357437477) (lf 62128917192781) (lf 3309885) (lf 55528357437477)) (node (lf 3288703013) (lf 8634112179769926238370) (lf 13087473688) (lf 3288703013))) (node (node (lf 92918464454791) (lf 1499289) (lf 62129789829168) (lf 1925315)) (node (lf 118209782161559) (lf 127007486173319) (lf 8188051518) (lf 118209782161559)) (node (lf 56628003282983) (lf 14430134419) (lf 3293515) (lf 56628003282983)) (node (lf 7449485359) (lf 61029808365639) (lf 1294432) (lf 7449485359)))) (node (node (node (lf 1335443) (lf 11879702697) (lf 132506789404841) (lf 15302156388)) (node (lf 792713258540826760) (lf 68723570810925) (lf 67076786634802) (lf 136354743648356)) (node (lf 155037179535378) (lf 1695823) (lf 3277079) (lf 155037179535378)) (node (lf 26940786663461) (lf 9076798001593970114710) (lf 3244399) (lf 26940786663461))) (node (node (lf 1543577607) (lf 3959857203) (lf 68727060930637) (lf 126455112319016)) (node (lf 1220629) (lf 1564861) (lf 2007221) (lf 1220629)) (node (lf 158336117121040) (lf 13893165199) (lf 3162411) (lf 158336117121040)) (node (lf 368675) (lf 122609976598687) (lf 125353990062096) (lf 368675))) (node (node (lf 1140924423) (lf 9002857884217955877012) (lf 7449927759) (lf 117659958689846)) (node (lf 30238247673863) (lf 125357547602052) (lf 1007707) (lf 30238247673863)) (node (lf 55528894341157) (lf 62128917192721) (lf 3326271) (lf 55528894341157)) (node (lf 7315234853) (lf 59930162274341) (lf 126454038577176) (lf 7315234853))) (node (node (lf 756688309476966532) (lf 2039989) (lf 141303419347177) (lf 14362083414)) (node (lf 100615985488007) (lf 5436399685) (lf 3162371) (lf 100615985488007)) (node (lf 30239724199943) (lf 52232641470535) (lf 3227987) (lf 30239724199943)) (node (lf 4228243471) (lf 60480052543558) (lf 16107421808) (lf 4228243471))))) (node (node (node (node (lf 286725) (lf 11745419407) (lf 131407143297191) (lf 12080021539)) (node (lf 87420906365063) (lf 1531963) (lf 9445818464107210014896) (lf 136353804124246)) (node (lf 7896026202252887867526) (lf 5369282568) (lf 3260675) (lf 7896026202252887867526)) (node (lf 88859811120685952352403462) (lf 47834259308566) (lf 3318163) (lf 88859811120685952352403462))) (node (node (lf 2483101701) (lf 97318390276241) (lf 1117020816129425576) (lf 16107044899)) (node (lf 1204243) (lf 1548461) (lf 2023651) (lf 15436054630)) (node (lf 1269901) (lf 7449731143) (lf 3211553) (lf 1269901)) (node (lf 26391030841352) (lf 6376087635) (lf 3252619) (lf 26391030841352))) (node (node (lf 4765048839) (lf 12148170899) (lf 13429734148748914294828) (lf 100067638165556)) (node (lf 10268876947) (lf 140750240579760) (lf 16577650871) (lf 10268876947)) (node (lf 811043) (lf 1712209) (lf 3326251) (lf 811043)) (node (lf 1433773) (lf 6510329888) (lf 9664692240) (lf 1433773))) (node (node (lf 1677795333) (lf 34088551858214) (lf 1080995317913600174) (lf 131953610063926)) (node (lf 10256777027746147745798) (lf 5839052807) (lf 68727664902204) (lf 10256777027746147745798)) (node (lf 125906229469349) (lf 16107839632) (lf 3342661) (lf 125906229469349)) (node (lf 15906218149) (lf 9003074085041039229124) (lf 1294371) (lf 15906218149)))) (node (node (node (lf 1106053) (lf 8781505959783715618958) (lf 9076843046387410583718) (lf 1597475)) (node (lf 96217938911367) (lf 8254890043) (lf 9445818463007429755056) (lf 1925216)) (node (lf 18143619768329) (lf 181425459019852) (lf 3350935) (lf 18143619768329)) (node (lf 100617059360903) (lf 135804250415255) (lf 3309923) (lf 100617059360903))) (node (node (lf 4630814725) (lf 132503030833297) (lf 1958123) (lf 1335420)) (node (lf 5570224147) (lf 4228309039) (lf 1859763) (lf 136355548954736)) (node (lf 855771350710796430) (lf 4058707078566841466894) (lf 3178789) (lf 855771350710796430)) (node (lf 11342766217) (lf 53332690034775) (lf 10939924496) (lf 11342766217))) (node (node (lf 11208351879) (lf 33538661834789) (lf 131957302050988) (lf 125356405981236)) (node (lf 10268876933) (lf 1859779) (lf 17249018089) (lf 10268876933)) (node (lf 1859747) (lf 6510223437) (lf 3309873) (lf 1859747)) (node (lf 1532067) (lf 6913040483) (lf 92369177608216) (lf 1532067))) (node (node (lf 2751602697) (lf 9076653868811560468630) (lf 62129856716849) (lf 1597536)) (node (lf 87421443301511) (lf 12027736550504854511622) (lf 7449862207) (lf 87421443301511)) (node (lf 6641602578041397330052) (lf 1522266157846519826) (lf 3195211) (lf 6641602578041397330052)) (node (lf 1433647) (lf 9003074083391570215076) (lf 12215107638) (lf 1433647)))) (node (node (node (lf 1204359) (lf 62125695639569) (lf 136904835916005) (lf 786467)) (node (lf 44533509529617) (lf 9224227824150620029082) (lf 811091) (lf 126459138850916)) (node (lf 17593863946248) (lf 5436448837) (lf 3293461) (lf 17593863946248)) (node (lf 6715398561535624495238) (lf 9076798002144061571222) (lf 3309933) (lf 6715398561535624495238))) (node (node (lf 11074183301) (lf 16174686353) (lf 68727060930661) (lf 117659019165736)) (node (lf 12013723795) (lf 12819226783) (lf 2040053) (lf 12013723795)) (node (lf 999903581552427150) (lf 14027448463) (lf 3211559) (lf 999903581552427150)) (node (lf 15637749897) (lf 6376087639) (lf 13087408144) (lf 15637749897))) (node (node (lf 13356032135) (lf 32988906012692) (lf 62129856897071) (lf 136351522422836)) (node (lf 1237015) (lf 6778560517) (lf 1024123) (lf 1237015)) (node (lf 29139809902597) (lf 7584096337) (lf 3326269) (lf 29139809902597)) (node (lf 4094042157) (lf 1876069) (lf 117657945423896) (lf 4094042157))) (node (node (lf 84122371432581) (lf 2039991) (lf 62129789599792) (lf 16107724912)) (node (lf 100615985488019) (lf 127008023044231) (lf 7382745150) (lf 100615985488019)) (node (lf 30239321546759) (lf 1777861) (lf 3342667) (lf 30239321546759)) (node (lf 4228243495) (lf 61029808365607) (lf 15302115428) (lf 4228243495)))) (node (node (node (lf 1597587) (lf 11879702673) (lf 136904835915945) (lf 15435874339)) (node (lf 936828446616682632) (lf 1423171021246464044) (lf 2023669) (lf 15301836900)) (node (lf 155037179789339) (lf 5436465223) (lf 3293463) (lf 155037179789339)) (node (lf 22542605918217) (lf 16711885015) (lf 3260783) (lf 22542605918217))) (node (node (lf 2617319431) (lf 3557187603) (lf 68727060930605) (lf 15771959336)) (node (lf 29138736029715) (lf 1564849) (lf 16712130791) (lf 29138736029715)) (node (lf 1335331) (lf 16040845519) (lf 3195179) (lf 1335331)) (node (lf 483373) (lf 14967029966) (lf 126453501706256) (lf 483373))) (node (node (lf 22541666164743) (lf 1499191) (lf 7449927727) (lf 12214599734)) (node (lf 47830433718279) (lf 1630279) (lf 1007675) (lf 47830433718279)) (node (lf 55528894275589) (lf 101553901350691461298487312) (lf 3350935) (lf 55528894275589)) (node (lf 7315365933) (lf 59380406698052) (lf 15771828248) (lf 7315365933))) (node (node (lf 9731940485) (lf 1384601) (lf 132507057856721) (lf 125358687682646)) (node (lf 118208171532423) (lf 5436383241) (lf 3187075) (lf 118208171532423)) (node (lf 56628540203047) (lf 52232641470487) (lf 3277139) (lf 56628540203047)) (node (lf 7449600047) (lf 60480052543526) (lf 16644292728) (lf 7449600047))))) (node (node (node (node (lf 155655) (lf 16040452263) (lf 9076870068535266394310) (lf 12080930868)) (node (lf 96216999387271) (lf 4228358203) (lf 8892402629997261095088) (lf 14362312790)) (node (lf 1253401) (lf 5369266184) (lf 3293443) (lf 1253401)) (node (lf 127005338443943) (lf 51682885550102) (lf 3162467) (lf 127005338443943))) (node (node (lf 4630585349) (lf 132503030833321) (lf 1117024664621465768) (lf 16107462768)) (node (lf 1543675923) (lf 12685058221) (lf 2023635) (lf 16108052592)) (node (lf 103364428988556) (lf 5302181903) (lf 3277089) (lf 103364428988556)) (node (lf 26391030824968) (lf 6376087579) (lf 3187075) (lf 26391030824968))) (node (node (lf 10134560903) (lf 12282388627) (lf 13429788193594314162220) (lf 13087703092)) (node (lf 12147925139) (lf 1614019) (lf 2039929) (lf 12147925139)) (node (lf 1351843) (lf 6510223439) (lf 3178801) (lf 1351843)) (node (lf 1532077) (lf 53332622835744) (lf 10604445720) (lf 1532077))) (node (node (lf 2751537157) (lf 34088551858198) (lf 1974385) (lf 136351656640566)) (node (lf 10256777044238822162438) (lf 6912794631) (lf 8389607484) (lf 10256777044238822162438)) (node (lf 125905424130181) (lf 6107619411) (lf 3211591) (lf 125905424130181)) (node (lf 15906349229) (lf 9003074085041039229092) (lf 1335454) (lf 15906349229)))) (node (node (node (lf 1204357) (lf 1450033) (lf 9076870068535266164902) (lf 1597603)) (node (lf 113811198828687) (lf 4501284810151336230938) (lf 1007715) (lf 16107044960)) (node (lf 18143619751945) (lf 1695939) (lf 3178773) (lf 18143619751945)) (node (lf 127005875364007) (lf 135804653068487) (lf 3342691) (lf 127005875364007))) (node (node (lf 10000343173) (lf 11879653521) (lf 1925347) (lf 98967321215016)) (node (lf 3025491222364862709779) (lf 1432179320012849198) (lf 1728691) (lf 16107143280)) (node (lf 999886538786652302) (lf 14027448519) (lf 3195173) (lf 999886538786652302)) (node (lf 11879653541) (lf 6510338139) (lf 92368640737296) (lf 11879653541))) (node (node (lf 13355835527) (lf 29140480991253) (lf 130307833233580) (lf 126455917625396)) (node (lf 12147957909) (lf 1613893) (lf 16712016089) (lf 12147957909)) (node (lf 1351717) (lf 7583965261) (lf 3326257) (lf 1351717)) (node (lf 1925307) (lf 1594330349893869602) (lf 98966247473176) (lf 1925307))) (node (node (lf 2751668233) (lf 1499317) (lf 62129722499121) (lf 15302418532)) (node (lf 118208171548823) (lf 127008023109831) (lf 8188182622) (lf 118208171548823)) (node (lf 1368103) (lf 1761491) (lf 3244363) (lf 1368103)) (node (lf 3288719399) (lf 9003074085041038983332) (lf 1597598) (lf 3288719399)))) (node (node (node (lf 1335431) (lf 11215841098488869093392) (lf 128108608659625) (lf 1335392)) (node (lf 2951695242168969052168) (lf 1548349) (lf 811059) (lf 15772450916)) (node (lf 17593863929864) (lf 7315529805) (lf 3211543) (lf 17593863929864)) (node (lf 8486285992611741450374) (lf 9076770979996205891734) (lf 3342701) (lf 8486285992611741450374))) (node (node (lf 13221798021) (lf 1466419) (lf 62129722662989) (lf 11275075624)) (node (lf 12013756563) (lf 105015911309471) (lf 2007269) (lf 12013756563)) (node (lf 53328528744465) (lf 14966972615) (lf 3227943) (lf 53328528744465)) (node (lf 8560081976655523119240) (lf 6376054863) (lf 117657408552976) (lf 8560081976655523119240))) (node (node (lf 1122313) (lf 29140413874196) (lf 7584211023) (lf 12080611380)) (node (lf 30238247673875) (lf 1459221259950268420) (lf 8389615707) (lf 30238247673875)) (node (lf 55528894308389) (lf 6510223377) (lf 3211583) (lf 55528894308389)) (node (lf 7315267629) (lf 59930162520133) (lf 10201333784) (lf 7315267629))) (node (node (lf 92918464454789) (lf 1482921) (lf 62129655382064) (lf 16644595832)) (node (lf 118208171532435) (lf 963883583311200390) (lf 17249018097) (lf 118208171532435)) (node (lf 56628540153895) (lf 1098997070428668052) (lf 3178833) (lf 56628540153895)) (node (lf 3154436111) (lf 56631493189671) (lf 15436333158) (lf 3154436111)))) (node (node (node (lf 873787397950718084) (lf 16174686383) (lf 136905372803301) (lf 15436374118)) (node (lf 936845489248256140) (lf 1423205656064114732) (lf 2007267) (lf 15772467302)) (node (lf 10671579283) (lf 6376005711) (lf 3195163) (lf 10671579283)) (node (lf 26940786663433) (lf 14564384921) (lf 3285391) (lf 26940786663433))) (node (node (lf 4764803079) (lf 3959873587) (lf 62129722466349) (lf 131952670539816)) (node (lf 29138736029701) (lf 2105535) (lf 16712130775) (lf 29138736029701)) (node (lf 303139) (lf 14966972559) (lf 3244331) (lf 303139)) (node (lf 385059) (lf 14966964382) (lf 15771762704) (lf 385059))) (node (node (lf 1677795335) (lf 34638307680279) (lf 13503521126143398363182) (lf 125356540198966)) (node (lf 47832447000599) (lf 5839118407) (lf 16846241978) (lf 47832447000599)) (node (lf 88255274378863047984037892) (lf 132505178595473) (lf 3178821) (lf 88255274378863047984037892)) (node (lf 11879686309) (lf 59380406698020) (lf 131951596797976) (lf 11879686309))) (node (node (lf 11611021453) (lf 2039977) (lf 132507057856689) (lf 126458199326806)) (node (lf 118209782210711) (lf 5369282628) (lf 3195139) (lf 118209782210711)) (node (lf 56628540137479) (lf 47834326425623) (lf 3342675) (lf 56628540137479)) (node (lf 4058562945784431820814) (lf 56631426072614) (lf 1294460) (lf 4058562945784431820814))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ca359c2e30701 0x78c09346b589aa 0x124427941e183c2 0x1ade171838683c7) (w 0xfa61f4849f07dd 0x70c156817104c9 0x140c296853f02be 0x2c27d850109fa)) (q (w 0x12a4256840887df 0x1aee22984f08d73 0xe0a35ec49304cd 0x8e413346bf8932) (w 0x3a4076801e8d83 0xe4c253839881d3 0xac415a81d081db 0xe661e683fa8727))) (q (q (w 0x1902253c5a90ad9 0x18c2361c28104fa 0x1732362c27304fa 0x1b14363c5d104e2) (w 0x173413f85e08d8b 0x135427746c98d86 0x1b3601182568d97 0xe04367c49109dd)) (q (w 0x9e413b85cc8da3 0x1b5626a84f08da7 0x74228fc5a90a3d 0x8e412b46d78446) (w 0x1b6e01280230db3 0x7de0fd81f704c9 0x11d20fdc5090a39 0x16142b9450988a6)))) (q (q (q (w 0x14760e1830d0a86 0xc9e193832b0da1 0xcae0e1850d0a89 0xf822a2c0cb0231) (w 0x169428c46d1892e 0x1b7622984f48a33 0x19de3148677003d 0x13ca36fc4db09e5)) (q (w 0x150c0e146e18926 0x179c2f7801e8a87 0x3bc07880eb0bdf 0x19ac07485f081d7) (w 0x1392074c0eb0c26 0xcdc1de46e389aa 0xec41c043bd826a 0x1b9e09a85c68dcb))) (q (q (w 0x1ba618684a70b31 0xec41e146eb88be 0x1bbe17785d50ddb 0x1bba378c2c90625) (w 0x134427b85df06aa 0x12d43788403097a 0x35437346ef8bba 0x1744101823904d2)) (q (w 0x9ec13a81950b9e 0x52426386c90332 0x1694280420382de 0x1132373c00b0a7e) (w 0x1bc61f283eb03ca 0x80a379c02d0345 0xb2417b833b066e 0x80e02a86ef073a))))) (q (q (q (q (w 0x94a377c2d90de1 0x125c13246f58472 0x1be611c82648def 0x171a285c50d0a15) (w 0x2cc082450d8566 0x4160ab81a08167 0xf0a37dc4d509c5 0x55c1f146fd86aa)) (q (w 0x1c0613a85d08dff 0x1342381c3550791 0x652382c4b5073a 0x6520d4c2010352) (w 0x1c1e13a814904fe 0x1bc384c3550609 0x122c31a86830e17 0xcbc3838201030e))) (q (q (w 0x15416e82c905ee 0xc12383c403080a 0xb74385470d80de 0x1c4606f83868e1f) (w 0xec4388870f0c61 0xec4388471385ba 0xcbc24586650e23 0x654100871305ee)) (q (w 0x52416e82c904ea 0x100c202870700aa 0x100c25e870504fe 0x140400542018406) (w 0x12cc1f244038a06 0x113e2278484880b 0x4c2280c06f0605 0x1a408a45038242)))) (q (q (q (w 0x1c4e06a826a8e0f 0x138a38ac32b0b45 0xd1424347178632 0x10d427b86528e33) (w 0xaa4278471b8c9a 0x1b9e37381c28e3b 0xc3229fc53f0385 0x2dc124456f8ade)) (q (w 0x1c7e03f81ea816f 0x1c86037806b0b5d 0x13ee27e84fb0015 0x190a27ec06f0345) (w 0x1bc08b472384fe 0x1c9e38886688e4b 0xe1a394c0df0709 0x36c08a472b81aa))) (q (q (w 0x1cbe2ab82ae8e5b 0x6a2398c3b10789 0x9d432d41a98292 0x1cd616482f68e67) (w 0x9a239bc70b0c69 0x55c0d147398472 0xe1424c82688e77 0x1cfe16c83ea8e7b)) (q (w 0x138a3a0c06f0229 0x2fc08b4743886a 0x6540e583128e8b 0x1540a482c904fe) (w 0x1c9c343474785de 0x1a0c13f87368e4f 0x80c3a3871109ee 0xcec17b473785ba)))))) (q (q (q (q (q (w 0x17b406a82a9077a 0xb7416483870d6a 0x1c9c02a865b0762 0x1d1c39b82dd0406) (w 0xbde03f809e8407 0x1c9e12a849309cd 0x27a101c2750405 0x1bc39d4737845a)) (q (w 0x1d261d886348e8f 0x1d2e064811f0171 0x2ce09980b30269 0x80614082030401) (w 0x12c2101c36f0729 0x1392149c2930522 0x16023a6c43d0536 0x742253c30d094e))) (q (q (w 0xf9a150c2a1054a 0xdbc1bb45818866 0x1d4603781a48e9f 0x1d4e1c2849507f5) (w 0xe5a3aac45309dd 0x123c271475786e6 0xfb23adc3dd0eb3 0xce4232475d859e)) (q (w 0x116c22e851c8ebf 0x1d8e24a83fe8ec3 0x11ca3b2c45307f9 0x123c1fd476788a6) (w 0x1dae21a84e48ed3 0x139a3b6c359060d 0x1d8c1c2476f89aa 0xa5609082948ee3)))) (q (q (q (w 0xdda3b9c2e30d05 0x114c36540cf819e 0x1dde20884268eeb 0x33a3bcc2cf060d) (w 0x2a067c4bb06de 0x1b4183450b8a16 0x1df604481348ef7 0xff2284c3590a11)) (q (w 0xf341ff477f879a 0x16ac10a85de8f03 0x1e161e884068f07 0x9223c3c03106ed) (w 0x10c426f42498296 0xbe616482f889bf 0xb6a1e9c2cd07a5 0x5240ca42db858e))) (q (q (w 0x65e0a48196832b 0x1132232c42d08c9 0x51c0b6444d8856 0x1c1625f870482db) (w 0x33a05bc291016d 0x10b43af40cf873e 0x6060a081808523 0x60a0c2c1410309)) (q (w 0x4fc0af41838282 0x58609f816082bf 0xc9a39fc4b70e7d 0x12dc3774327876e) (w 0xfbe09f83ee8ddf 0x2a283c5070015 0x141400544ff89fe 0x141629d81c28017))))) (q (q (q (q (w 0x70a29dc53d0385 0x15ac18641c38a82 0x15062b6830c8a7b 0xc322b5c5710619) (w 0x15d4186456d8ae6 0x15c62bd836c861b 0xdb22b9c57d06d9 0x15e41b645758afe)) (q (w 0x15e62c583ce86db 0xf3a2bdc58f079d 0x16341e7457d8b12 0xf3e2c383ce8aff) (w 0x14f2282c5a70a09 0x169c1b6453d8b4e 0xf3e2d383ce86db 0x164a297c5a90a5d))) (q (q (w 0x16a427f45878b52 0x14ee2d4853a89ff 0x15f22a0c5a90a81 0x1694288457d8b52) (w 0x14c62d285308a23 0x158229bc5a50a6d 0x16942b445618b4a 0x15c62d285708ad3)) (q (w 0x16722bcc5a50af1 0x167c2a545898b3e 0x2e2cf800a8a97 0x15aa0e1c59f0385) (w 0x161428a456b8b3e 0x14a62c285288a2b 0x160a2b1c5850ac5 0x161428345838b0a)))) (q (q (q (w 0x15b62c2856c8a0f 0x15522adc55d0ab5 0x157429545558aba 0x153e2ae854e8a57) (w 0x7a2aec673003d 0xb2c00f430f861e 0xb1e163801e8597 0x7a2c2c60d003d)) (q (w 0xb3400f42c98592 0x162e319801e859b 0x7a2c6c66f003d 0x19d400f458f8cf2) (w 0x1676335801e8b27 0x7a2cfc659003d 0x174c00f45a58ce2 0x16a6336801e8b4f))) (q (q (w 0x7a2e9c647003d 0x74189401f8b6a 0x16d63078312803b 0xc4a009c0130625) (w 0x188c2da40198032 0x1576311855c8627 0x2da1e9c14d07a5 0x4f42c240b78296)) (q (w 0xb360a682cc8b0b 0x15fa2bdc1450af5 0x5141e7457f828a 0x15f60a2857c879f) (w 0x162a2bcc1450af1 0x186c2c6458b8c06 0x163e316858e8b1b 0x16722c9c6270b25))))))) (q (q (q (q (q (q (w 0x182c2cf459d8c26 0x169630f85a48b3f 0x16a22d3c5cb0b4d 0x181c2e945a98c2e) (w 0x7e2d6801e8b6b 0x16b6274843307d9 0x174e0ab86d104a5 0x55411e823b0dcd)) (q (w 0x19da305c25904aa 0x1aa40098019003a 0x624261840c8c1b 0x186e11c82548c1f) (w 0xf840eb83190a39 0xb94201463387be 0x191e1c1838706d2 0x196632984530c9d))) (q (q (w 0x1022335c35908ed 0x55c129466d8312 0x19c63b584930cdf 0xc1a339c75907bd) (w 0x5e4373467586aa 0x8740e8467982e6 0x35c201421d8452 0x125c11f86328eb3)) (q (w 0x114c0bb83fc8ebf 0xebc36f4789879a 0xd2c1a9830c8dbf 0x1e2e26d83a88697) (w 0x11b41a584db09dd 0x10dc238478d8782 0xebc276856d0f1f 0x150c3c683c30766)))) (q (q (q (w 0x13d23c6c2ab0656 0xcaa236c3c108da 0x1dfa3c8c4f109ba 0x90c14a479382ee) (w 0x45413181a48487 0x50409f81a08f2b 0xdcc07b80b88f2f 0x31e063811f048a)) (q (w 0x18a4354821d0b85 0x39c005851a848b 0x15b42ca84488a37 0x18c02e850a8893) (w 0x8fc06b82668c53 0x5d40b8832b0a16 0x69c0d2815902a6 0x1e6612082668d53))) (q (q (w 0x18a4354479b81ae 0x9bc32f46298f36 0x1e76137865a8d53 0x144a3cfc49904cd) (w 0x30c06d87a18016 0x4540d3879b0052 0x1e560378795022e 0x69a3d1c17707fd)) (q (w 0xeec30647a580de 0x69c1ed84768f4f 0x1ea60378355060e 0x992236c78d08d9) (w 0x66c3af47ab8926 0xe6c06a826b04ce 0x68a0cdc3ab0766 0x50c09f8269021a))))) (q (q (q (q (w 0x5d4134475f8282 0x1ebe21984708f5b 0x2143d8c07f0135 0x5141ef86188f67) (w 0x36c3ac47b5827e 0x1ede22984708eb3 0xa723b5c4d50ed5 0x1eee28287b98aa2)) (q (w 0x14f43dc47bd851a 0x1e343c8830c8f7f 0x10dc23583b3075e 0x18ac34e82130422) (w 0x1e361e1826f0cd2 0x1a94260870f0335 0x11c43c483af09da 0x8441b783c30f1a))) (q (q (w 0x9bc334862b0d3a 0x66c315846c8337 0x84c108826f0cd2 0x138a0cdc7030d3a) (w 0x1ed4236c4e90f7a 0x92c1088213086a 0xa1c27847898336 0x13841d7856d0a86)) (q (w 0xf0c38583230ede 0x11b421d846f08d6 0x186410982110496 0x1a720cdc19b0f12) (w 0x8fc24d47898f52 0x15fc2a185730f1b 0x13b42b5856d0f36 0x13842298459075e)))) (q (q (q (w 0x10ec21e83290ede 0x1aa423b84750786 0x15ae1dd80ec89c3 0x139a270c35509c1) (w 0x1ea4270457f89b2 0x66e0cd87970f12 0x92c108821308d9 0x1ea433e84350c22)) (q (w 0x66e0cd867d0d0e 0x19da236c4350df5 0x13c2270c0f701fa 0x18223c4c1f103e6) (w 0x13d23afc75f04de 0x15223c8c1f103e6 0xc5c10c84470b0e 0xb74182444783ae))) (q (q (w 0x7bc3d587888b0f 0x11417647a983e2 0x74c31981a3079a 0x159c3d48219037a) (w 0xc8c1d785410a92 0xc1c18282d10f57 0x117c27747bd8782 0x74c319848f079a)) (q (w 0x15242cc8219037a 0x14142a346338a82 0xac1f147c18432 0xea42cc80a909fe) (w 0x98c24a845f0226 0x68c1ef817702ea 0x13bc15587c103a6 0x111c31984db0dbe)))))) (q (q (q (q (q (w 0x1ef41e1834d068e 0x1bc13786690f52 0x2a60cd81370c56 0x9921d4c53d0aed) (w 0x9a2223c23f0556 0x14020cfc115033e 0xc343d5850b05aa 0x45c08a80a701b6)) (q (w 0xd341d7831f00de 0x18ac137866906ae 0x66c05483c9078a 0x15de2a7830c8153) (w 0x1e240ea84410432 0x1dbc1d783b309c6 0x7c4132463389aa 0x1ef609b86328f57))) (q (q (w 0x1f0e0a0813f0345 0xf240cd83570c65 0x110c0ea84e88f8b 0x110418a875a8f8f) (w 0x15362b1854c8eb7 0x1f123d0c7a10185 0x1ef6054819b0f7a 0x1e44143875f0f81)) (q (w 0x4dc3afc76f0d6a 0x2a43e387bd078a 0x10c1ff40a98336 0x1f261e683de8f7b) (w 0xf823dec0410f79 0xf341ee47cb8056 0x1f3e15784f08f9b 0x13ca3e8c06f0f85)))) (q (q (q (w 0xf343de47d389ba 0xf1c19084ee8fab 0xd1c18247d78766 0x1f6e05387a08fb3) (w 0xc1a3eec037058d 0x17439647df86ae 0x1f8e01481a28fc3 0x1a5417a84c10735)) (q (w 0x68c06381770b1a 0x8403181170052 0x3543f086190a16 0xc323f2c5f501ae) (w 0xdbc3f283af069a 0x1e823f2c31f0756 0x454088824100c6 0xf141e487e5033e))) (q (q (w 0x1aa430c824b0fc2 0x7400c858c833f 0xc6418647e18026 0xecc1d7854f060e) (w 0x7543af82190782 0x1a7426a876f09c6 0x4dc35487a900de 0x2a6054819b033e)) (q (w 0x67e0ac8063034d 0x45408b80410fb5 0x67c0378797034a 0x1f720cfc0a90496) (w 0x3fc136475f828e 0xb741d580ec8f53 0x8d42d947dd81aa 0xa1c38a47e58cca))))) (q (q (q (q (w 0x13cc0fe83f908be 0xc1c1e0834709de 0x135427183db0606 0x54c0d287970ede) (w 0x117a38ac06f034e 0x137427847e78b36 0x4bc092809e8fd3 0x21400c83bb06be)) (q (w 0xd7c04f47eb81fa 0xbbc1a147ed8116 0xeec045835f08c2 0x1fac2c780130fdf) (w 0x8d406386ab0d4a 0x5dc35781370b8a 0x1c542ff826f0cd2 0x66c0cf806f034a))) (q (q (w 0x1e5432f419f8152 0x1c5630c824b04de 0x1e562b685950889 0x16323f8c5a308bd) (w 0x1fbc34b87eb0026 0x1bc0d281770d2a 0x16ec06386a9046a 0x1a6438a81370bea)) (q (w 0x2a60cd80a9033e 0x7400980190b39 0xaac14e419f8d02 0x154c3ce86298c52) (w 0x1d6c221856d061a 0x1dbc27183af0f8a 0x13543eb83c50792 0x2a433e86110496)))) (q (q (q (w 0x18a2354c0a90d0e 0x18cc2b6830d0aa6 0x11043b783b3075e 0x18a626a84e30886) (w 0x1ad415582ad0f75 0x1dbc27184430c52 0x196c308824b09aa 0x1a1c33e813704de)) (q (w 0x2a60cd80a90d52 0x13ba0cdc2350589 0x1f404f462988a2 0x1aa616d83768c67) (w 0x1c56045835f0139 0x15b23cec2cf0605 0x15ba3ddc3b3075e 0xc0a3e2c3b3075e))) (q (q (w 0x10d423b47eb85ba 0x1fd619783608fe7 0x1fde115821f03a1 0xe6a3fcc357078d) (w 0x138a3fdc0d505ba 0x81c0ca47fd89ae 0xf4a103c40d080e 0x1c4c07643d3885e)) (q (w 0x1ffe1b982ca8e27 0x20061108089013d 0x1f7a401c33308c9 0x11041ee47df80d6) (w 0x5fc13443dd85a2 0x14fc2838759100b 0xc741fd48078a86 0x4dc3fc48098642)))))))) (q (q (q (q (q (q (q (w 0x203625a83769017 0xf1a407c04b05f1 0xeac1e1481186aa 0x205619b82f89027) (w 0xdcc40bc397072a 0xb841fd4819897e 0x20763b186b29037 0x207e225816907cd)) (q (w 0x80620382010811 0xe5a410c3d107cd 0xf44100482386de 0x13ba412c4bd082a) (w 0x374285482788ae 0x15bc186864701b2 0xc9e193832c9053 0x1db2196c45705be))) (q (q (w 0x50c132482b80d6 0x13041cb482d8282 0xe5419b8396905f 0x20c625e84d0866f) (w 0x20ce25e841909a1 0xe52418c4151061 0x3b241ac39100a6 0x20d241bc0fd05e2)) (q (w 0x20d625f836f073a 0x64441cc33d08c9 0xe6a41dc40d080e 0x1ac08a483d81fa) (w 0x2106178839a907f 0x1c12421c4530da9 0x654204484589ee 0x21260658376908f)))) (q (q (q (w 0x80a425c4c504d9 0x1afc1344203898a 0xe5417a87fe909b 0x1b5a3ffc4c101da) (w 0x130439a421b8436 0x147236bc4090816 0x5b2427c2ab055a 0x7e40c04851806e)) (q (w 0x183a0c0c3fb07fe 0x10ec271460f87a2 0xc1408683c690a7 0x6400e85a690ab) (w 0x99a42bc5dd0026 0x216e06f88598d7e 0x1fc2062c0c506ed 0xab415583210656))) (q (q (w 0x139a42ec4f309de 0xbec1e1485f8536 0x183e20b860e85f7 0x12ac16282950435) (w 0x1eb40af421b895a 0x14fc283853101c6 0x76c27448618a86 0x19ca274c29b04a6)) (q (w 0x1b3c1c14863886a 0x219603481168d9f 0x219e0a1814104d1 0x4c00c801d0b09) (w 0x50406f82688b0b 0x83c16248698286 0x21b63e8860090d7 0x21be13c85c904ee))))) (q (q (q (q (w 0x1612438c31905fd 0x1d52439c6210776 0x1d9243ac4d50762 0x13ba3b2c1450282) (w 0xe6a43bc4d50762 0x10d43da487981aa 0xce439a487b8c32 0x13e243fc40910fb)) (q (w 0x83c10c82c508ce 0x1f0c3cb82a900da 0xa0413e8601105a 0x18220ddc1bf0376) (w 0x144c2a581bb04e6 0x95c12982970182 0x4fc0048005020e 0x160a1886f0c0a))) (q (q (w 0x18643da84350c49 0x6fe31085848377 0x6ea2a5c45110ed 0x21b20ddc41b082e) (w 0x161600285c904e2 0x17242c288690c11 0x9a43044005800a 0xa043e885c88b0b)) (q (w 0x20e2434c27f0c02 0x1f120c3c407030e 0x3cc2c248398ac2 0x1d9430e458581aa) (w 0x50c0a085848ecb 0x21aa2c2c0050c22 0x1822435c2a9052e 0xb141548271105a)))) (q (q (q (w 0x1f44300886d8462 0x181409f8253052e 0x1e5a440c14310de 0x9cc304882d10d6) (w 0x22042e4886d0c02 0x4fc0a18253052e 0x6fa3cbc86f0c0a 0x14308860f05de)) (q (w 0x21ec3e886010eca 0x6fe31587970c4a 0x6bc307c44d07cd 0x86c16281b30446) (w 0x182441685e50552 0x21ec14b84b7037e 0x50c3e8860104a6 0x181409f8621027a))) (q (q (w 0x18ac3cb862510de 0x46402b8306827b 0xd5425b8377059e 0x18942c280cb10f6) (w 0xe7c1b7862b0f2e 0x14308813d0b92 0x137c258413d8c2a 0x6fe14980b7035f)) (q (w 0x3540df88730261 0x219c41685e50552 0x12dc13883d10c12 0x1844260836f10de) (w 0x15c43e2421b800a 0x260028009075e 0x13bc1e184510e31 0x1ed41ee84330012)))))) (q (q (q (q (q (w 0x18540dd821b0c32 0x18ac26a849b0462 0x1f4430081450286 0xf8400482fa8377) (w 0x86e0a2813f07ba 0x240878319060d 0x121c1a283c30792 0x108426a84e30866)) (q (w 0xff4228821b0c32 0x126c0dd861d07fe 0x50431584d50462 0x4fc0a18257028a) (w 0x18143e886010c2a 0x4f443484f910de 0x4f41cf85c8827b 0x1b62002c0050c22))) (q (q (w 0x18141388609027e 0xd34004413d90de 0x135424d83c50792 0x9f42e481090c56) (w 0x5140a1814104d2 0x4f430a82710c12 0x17242c281188013 0x1f0c02b80050fa2)) (q (w 0x2430082570176 0x4fc43786050286 0x2625e8200800b 0xcb200ac0151031) (w 0x1294207413d876e 0xd2409e413f8816 0x2c60588756827b 0x1f020a0c1570db1)))) (q (q (q (w 0x50e00282990536 0xa1c05387bd0dcd 0x68412b825303e2 0x5dc11c86f904d2) (w 0x7541294145800a 0x5dc11c81450342 0x5dc0d182390d9a 0x15ec24d4145879a)) (q (w 0x8060ae82568377 0x86e0bc805d0345 0x1ada111c17704d1 0x3641c242fb81be) (w 0x201a196c2e306d2 0x9a4133817d050e 0xa24132440b800a 0x1bdc1fe440f850e))) (q (q (w 0x16160f981f1094b 0x1f822e4c0df0225 0x3641c145e58d2e 0x181617183848c03) (w 0x1826070824104d1 0x7a0b0c1d302c1 0x16fc00c8013003a 0x18461d283c2803f)) (q (w 0x18560f781f908e9 0x15ca30cc491104d 0x12c0764573874a 0xed4277461d808e) (w 0x1af4278462189b6 0xed41db851c8c4b 0x143b0462b800a 0x182e002860a8d7b))))) (q (q (q (q (w 0x13ea33cc0050cf1 0x1400544fb800a 0x13fe00284fe8017 0x100a285c0050a15) (w 0x142834403800a 0x150e00285428a0f 0x14fa195c0050655 0x14282453f800a)) (q (w 0x14ee002853a8a0b 0x191a0e1c0050385 0x1428d4647800a 0x1476002851c8a37) (w 0x1e82366c0050f81 0x143ed46e7800a 0x1c6600287588def 0x20a23abc005100d))) (q (q (w 0x1442e4759800a 0x1d96002884e8ec3 0x60a002c00510c1 0x150a3cbc5070a72) (w 0xd5c2e247a18a0e 0x1f061aa86ac8f6b 0x1f0e0af85070a65 0x16a23e8c35508e9)) (q (w 0x1a3400e80130032 0x1f86285830c8fb7 0x201e1a382df05fd 0x2066134849707f9) (w 0x209e0be82ad0df1 0x462414c15704ad 0x80a078c0f10c3a 0xbe4076420381e6)))) (q (q (q (w 0xa43e1482d8ffe 0x11c23e1c25304aa 0x213e22b84ef063e 0x103242ec15b04a5) (w 0x62e260818b05ea 0x218611c80df04cd 0x1ad2433c2b30bf1 0x8d435348698762)) (q (w 0x21ae1ab83550b7e 0x69a336c4c30cd9 0x154203486d82ae 0x21be217842d0812) (w 0x104241ec2f51079 0xfd413248738e6a 0x8e40bb826490f7 0x220e22987d09103))) (q (q (w 0x69c183814f0eb9 0xd5c3aec42f0856 0x18f4107868d00da 0x12dc1888235003e) (w 0x83c44187da910b 0x1a5c44286a70622 0x221621e851c9107 0x1ce2443c1770ea1)) (q (w 0x3bc2fc488982ee 0x22360bb81a49117 0x1942447c06f0c79 0x198c0ab889184de) (w 0x83c447888d034e 0x412447c8830c7a 0x198c328889382ee 0x223c2ee827304f2))))))) (q (q (q (q (q (q (w 0x220e31e8883041e 0x8bc00f820f0a11 0x220c11886a70622 0x220e14c861a8a13) (w 0x10c41b784c50961 0x244059488f885e 0xc440e58195045e 0x14409a4091857a)) (q (w 0xeac2fc8091009a 0x2ce06f884c8123 0x5bc26086810762 0x10bc216813f080e) (w 0x1ac11785be912b 0x225e38683050c7a 0x62444cc7510c79 0x10b4261840902de))) (q (q (w 0xda4373489b885e 0x1a040ab87290b92 0x1b5c1f482f50bca 0x5d40a7802d059e) (w 0x1d440d3830302de 0x16fc117863d00de 0xd1424186a706b2 0x83c44d8663112e)) (q (w 0x1a7c217842b0622 0x120e16e842d0a12 0x1a0406f80911099 0x5bc26184c10cc6) (w 0x10bc241813f080e 0x10b415e85090d3e 0x12048c31110ae 0x1bc3bc44838556)))) (q (q (q (w 0x5bc0d588988ea3 0x1bc3ae41ab841e 0xb7443588968ebb 0x10bc21684c10822) (w 0xf0a44bc5090d3e 0x225c34083b110d6 0xc4442b87db0356 0xb7439540918122)) (q (w 0x12dc1f641ab84da 0x242435c2cf0e57 0x10d423940918586 0x225e0ab86508587) (w 0x226613484990e51 0x104c2f2806d10d9 0x12741f3489b8622 0x53c0ab84090d2e))) (q (q (w 0x22760d281a702de 0x7c215820f00da 0x1a7c118863d046a 0x10b4188842f0a12) (w 0x10ac216889c913f 0x21441f2489d885e 0x10ac0e4885187ce 0x9f404848a1885e)) (q (w 0x21bc13981949147 0x53c34b83e7093a 0x72c0b781a1020a 0x2296217863d0856) (w 0x10d423b82fd0dfd 0x127445085e50d56 0x18f444e88a50812 0x83c44f86a71146))))) (q (q (q (q (w 0x1a7c2178311085a 0xbf612580910a12 0x227623383d50851 0x15ec28383690935) (w 0xa6c14c832b0a86 0x227e0ce806704a6 0x126a451c2510edd 0x14fc1b488a58af2)) (q (w 0x228c12a829907de 0x227c0d3815102aa 0x5d444e86ab09aa 0x227611c863d02e2) (w 0x5440aa82ad0905 0x68408282650c12 0x120e11c863d113a 0xfbc29f80ad1149))) (q (q (w 0x55403082ad0556 0x694134826502a2 0x1a3244ec2390342 0x2ac24d489f8e12) (w 0x150c29f85070af2 0x1b64129829b0532 0x5d444f819d00ce 0x1aac26a889d02e2)) (q (w 0x104416e842907aa 0x119c241819f0982 0x10bc188842d041e 0x120e11c863d0d3e) (w 0x1a9c11a889b003d 0x9cc14086630906 0x142434f8311041e 0x7e31e82fd0122)))) (q (q (q (w 0x2272241c2730121 0x6840ab86ab09aa 0x7c0b784830cc6 0x7e284820f0c7a) (w 0x7a241c0e10705 0x4d200fc2fd0366 0x9e404841b3809e 0x24400f86508123)) (q (w 0x24617a8846803f 0xbf6217842d0cd9 0x142606f879f0e51 0x19b60ec81dd07bd) (w 0x19e2394c1e30d65 0xf9a423c23b047a 0xb8c40e489b896e 0xbac0718770903b))) (q (q (w 0x2276298853e8ee3 0x203e1cb880f0231 0x228244fc32b0b45 0x21bc0ca48a38966) (w 0x1f22437c4bd0812 0x10b443748a582ae 0x2292437c42f0396 0x1a7c4518697086a)) (q (w 0x9fc328863d10de 0x9d4355886f84f6 0x10b400f84850d4e 0x9d443748a38856) (w 0x228c35584f70d4e 0x14e6283853890df 0x1472451c3b10df9 0x10dc28e48a7850e)))))) (q (q (q (q (q (w 0x55c43144378872 0x198c0bb873a8873 0x1bc13d82750ca2 0x107c31e869f0d2e) (w 0x21bc35384230832 0x10e435548638bba 0x194413f863d10c6 0x2d400a48a984f6)) (q (w 0xdbc25840b58492 0x1aac43b8681016a 0x132c21781cf0862 0x114c13d84c9099e) (w 0x1a5c20a869f10c6 0x1a3413a886f1152 0x73e02782f8816b 0x2a205ac2810169))) (q (q (w 0x50c35544318dda 0x1cec12981a702e2 0x10c432881570472 0x106c31e834500de) (w 0x24c34684130d2e 0x1214244831106c6 0x1a9c215842d003e 0x5bc39d88908863)) (q (w 0x10c433184c30822 0x1bc2098697085e 0x12241a2870d05ba 0x7c242841b0c7a) (w 0x1774353842b085a 0xc1403287188863 0x78c13383f90f8a 0x132e11c86f90daa)))) (q (q (q (w 0x218e05f80bd0ead 0xb1414b825510ba 0x126c26582a90556 0x1aac26a83dd104e) (w 0xf3413b86510472 0x1a341a284210d2e 0x10b424484850d3e 0x13fa437c01f0856)) (q (w 0x1b342a482ab0f36 0x74c2c28219005a 0x6940d1830705ce 0x18f40bb806f0e1a) (w 0xc441b1809310de 0x7c34f8489068a 0x21be353842b085a 0x1dba448c2710cc5))) (q (q (w 0x219c454c2c5052e 0x7c43786630d56 0xf92218c5dd0862 0x219e217842b096e) (w 0x1b6412a81d90a7d 0x8e4032810b0e32 0xab4155830510df 0x1b5c0b786f904d2)) (q (w 0x9dc32882390316 0xd142178311085a 0x1a04260809105ba 0x72c44a82dd0e22) (w 0x10b400f8487085e 0xbea048c25d0856 0x1f141e141cb8762 0x1b5e14d885c85f7))))) (q (q (q (q (w 0x1b5c28e86bd1035 0xf7430884cb0556 0x209c11c83cd0936 0x220c43744cb89aa) (w 0xa6c205481b8216 0x53c36c8253017a 0x206c134816f036e 0xb3c183805700ca)) (q (w 0x209c265869710ce 0xd1413b86510472 0x10ac216801f090e 0x225a205c0910d3e) (w 0x53c1f486970152 0x1bc18381a3059e 0x102c31e81770396 0x121c1a280910d3e))) (q (q (w 0x246215842d003e 0x101c205c06f0b0d 0x10b417e84c30c7a 0x2f412c42fd885e) (w 0x50c16a83db0806 0x1f240d3817305f6 0xc1c0ab873b05a2 0xbee38682e700de)) (q (w 0xbec34b84b71141 0x9c431e80930ca2 0xbf434f831106c6 0x10b400f8487068a) (w 0x1aac04886630856 0x198c13786a70d1a 0x1a9c355868d0122 0xbee28585748123)))) (q (q (q (w 0xaac3ab80bf0401 0x47c09883ab0d6a 0x2142ae80a501ee 0xafc05180a100fa) (w 0xd5c36b85bf036a 0x8e441385f90d02 0x7c44881cb0996 0x9dc32840a58d3e)) (q (w 0x106c2108697014a 0x29634686ab0902 0x2f414c829b0cf1 0x68c12b82530042) (w 0x18f40e4814f02da 0x2f43f041b58ca2 0x8dc25b888e8393 0xbf40da872a85fb))) (q (q (w 0xc1c17182cf0d02 0x1bc217842b0e1a 0x117427741b58c7a 0x16442ca85050f76) (w 0xa6414d84e3088a 0x6d41a6876f09aa 0xf5434686ab0ca2 0x36c06b83ee836b)) (q (w 0x68c134815102aa 0x8e444081770556 0x10941ea81b50cc6 0x18f403780b507e2) (w 0x6d632886a7014a 0x1b3417ec23b04a5 0x15a417641438286 0xec43e280430903))))))))) (q (q (q (q (q (q (q (q (w 0x1c343eb811505a2 0xd5c09b87df1016 0x69c3c487c70286 0x1a7c209869702ae) (w 0x1aac26a8651036a 0x29431e806f0d1a 0x9920a1c6a70122 0x111c36641b5847e)) (q (w 0xfb416787df088f 0x16140d1814f03a6 0x9bc3318177111a 0x10ac1f884250972) (w 0x18f403780b5085e 0x117c1ee86e8884b 0xb7c24a83670997 0x37c38885758706))) (q (q (w 0x1ad40fe826f0cc6 0x1a5c05483b110ee 0x50c212869f0826 0x1aac04880a50c7a) (w 0x13ba048c6a70d1a 0x10c2052c3b308b6 0x1bda048c5dd0122 0x1f1c3d041438056)) (q (w 0xd9c1da8380884b 0x14142c8443185c6 0xd761d4835c8daf 0xdc412380f50e95) (w 0x1ba61a683c88753 0x1bde186852b0275 0x13f23a5c4b70eb9 0x1d2c34b44fd82ee)))) (q (q (q (w 0x2442ee843508d2 0x1d7603783068e97 0x100a42ec1f50349 0x1d2a433c53f02ea) (w 0x135404884ef08d6 0x2443a587d090df 0x3fc205839a8e97 0x1b541558663098a)) (q (w 0x844235846f0a3a 0x1a042fc836f0e96 0xeac1d783b30762 0x177421e843b10de) (w 0x1aac26a84e30122 0x142a205c63d0d1a 0x139206cc0d901ba 0x1474235c4d90532))) (q (q (w 0x17e622c853e88df 0x1aaa3a5c1d50a39 0x75c238486f8d6a 0x1bf4346488388ea) (w 0xb94201488f8122 0x225e13b840a912b 0x22860c1853b0a69 0x1d3442987651121)) (q (w 0x102c26a83af0766 0x1a3404886ab111e 0x1042448c8970ca2 0x99c0b7881b0b0e) (w 0x9c433182390df2 0x116434f84c106aa 0xec427888430d02 0x102c217842d09aa))))) (q (q (q (q (w 0x225c3288891111e 0x177434680910d56 0x242205c88b0123 0x9cc048458784f2) (w 0x206e24783fc8bbb 0xa7a447c4530eaa 0xb12448c5050aa2 0x2d400f829709f2)) (q (w 0x191a05ac4670552 0x544002853f01c2 0x186c129802902ae 0xaac11c868d0762) (w 0x1b41824897855a 0x117c1e382df0272 0xec404881070ec2 0x5dc40e43c78d1a))) (q (q (w 0x14a42d183c70ec3 0x21dc14d85430656 0x225c05a86ab09aa 0x1a341d882ab055a) (w 0x198c43785870ca2 0x18f434683b10bba 0x100a05ac09104fa 0x5fc3b843c781c6)) (q (w 0x7d40fe83fc8d57 0xaac156853a8ee3 0x24408381390a4a 0x1b4435830690df) (w 0x10bc215886f06ae 0x1a341e2863d0d1a 0x53c0ab81510d2e 0x161c328823904a6)))) (q (q (q (w 0x9f431e85dd0cc6 0x1c2435345dd8122 0x102434b82dd0826 0x55c0ce84c10822) (w 0x2204129816f0d3e 0x10bc21682390df2 0x10be05a86810d1a 0x24421782730cc5)) (q (w 0x161c328863d0bba 0x10bc13e8090885f 0x161e0ee8476885f 0x49a2eec0cb0121) (w 0xefc08f812d0132 0x1d415f882d0aba 0x1a9c2df848900e2 0xf0c1a2835506ae))) (q (q (w 0x188c21685dd0232 0x1a3400f842b0622 0x1a041cf842f052e 0x1a042058091016a) (w 0x3c417c401f816a 0x3b41ca84c10622 0xeac1b78091073e 0x32c00f80b50d02)) (q (w 0x2d4340888b0122 0xbac1c2401f8122 0x1b2a038c0d90a16 0xedc1c08075864a) (w 0x1d619180748123 0x68c0d381ef0309 0x2d602281a28133 0x692078c06f0225)))))) (q (q (q (q (q (w 0x4b20b0c1a302c2 0x75444842eb8242 0xa1c0fe82ae8623 0x150a205c6cb0d6a) (w 0xa3424d442b847e 0x10be01187e2885b 0x15760118029034d 0x2622dfc2790ba1)) (q (w 0xc9423840998a6a 0x9bc2df45dd863a 0x136e26d830c8b7f 0x1912311c1d7034d) (w 0x1f4a31ec5cf04e6 0x5441f746518556 0x13ca1f7c1570472 0x14fa331c4dd050e))) (q (q (w 0xbf2340c2130422 0xfc05a42fd8532 0x10401d81a2816b 0x11da05ac0b5070a) (w 0x1a361a5830d0632 0x2ba224c3190891 0x13b420040af81c2 0x6ea34bc1771102)) (q (w 0x9a4133817709d6 0x1a7e01d83048377 0x1a9e17280610605 0x14ca3e9c1770801) (w 0x16fc31e45338ac6 0x18f620983e48b7f 0x18f23ccc0e10f31 0x7c0e8463d87a2)))) (q (q (q (w 0xe4e00f839283a3 0x113a377c01f0ddd 0x7c378444f803e 0xa8600f82a08de3) (w 0x872009c01f0025 0x7c00c421d803e 0x7600f801c8033 0x10b200fc01f0fed)) (q (w 0x9e432b47e3847e 0x13643c647f78bc6 0x20b6137865c8f1b 0x1b52435c0130b69) (w 0x1ee2437c1f903ea 0x742cf47b98a0a 0x742c7488b8026 0x7400c886a912f))) (q (q (w 0x22ae02d830490d7 0x22b6009801d0b15 0x94a0c0c7bd0301 0x6444b48af8926) (w 0x22bc27348978026 0x16602c8114915f 0xade15c82b703a1 0x222a15cc0191159)) (q (w 0x7d40c1488b8032 0x22c63048799115b 0x94a459c45909e1 0x140c0e848b583b6) (w 0xaac29f4503856e 0x3ec07a8676916f 0x3ee43f840c81eb 0x1ee243fc2910811))))) (q (q (q (q (w 0x22ee0fe88b983ba 0x102245ec06b0b85 0xc5c17f48bf88c6 0x1ece03987b29183) (w 0x1eca461c4530ed1 0x5f41fe4225844a 0x10ec442445588aa 0x221630a87968f67)) (q (w 0x44a462c27f0ca9 0x114409f48c780be 0x232e0b782689193 0xf2236bc6d70889) (w 0x1e821adc13706b6 0xb7446448cd82fe 0x233e04580a09193 0x224244ec89d02bd))) (q (q (w 0x234e14388d183b2 0x2246ac3570609 0x5541f746298c52 0x1a5e34b838087df) (w 0x1cd246bc34d060d 0xd5c3bd404f809e 0x21f643e820691b3 0x2192383c1370e0d)) (q (w 0x37c0784865826e 0x9ec13a864491b7 0xa5614a801e91bb 0x1032028c0510819) (w 0xac4121487f90fe 0x21440ef83e68487 0x23260b788c883bf 0x208246fc2b70269)))) (q (q (q (w 0x7a409348218826 0x12ac269862883d3 0x17602e81148957 0x1c220c2c5390309) (w 0x54412944d380c2 0x18a603081a48a73 0x23c046820b10e5 0x80e1cf8202811f)) (q (w 0x2ba105c4b31061 0x81404740af8482 0x16160be8584811f 0x512003c0071161) (w 0xda4057414582ae 0xd3c03387e0815f 0x1f860ee84728e13 0xade15b877d0a05))) (q (q (w 0x140e17f87090605 0x13d2384c15504ad 0x12b4228826d0552 0xb7406a840d027e) (w 0xec426186e50706 0x20c611e82568efb 0x1972439c2750cc9 0x9d431848b184ea)) (q (w 0x238e045813491c3 0x23960ed81d308ed 0x239e401832f0821 0x1cfa474c0770135) (w 0x6aa475c3d102ce 0xaa4228813f0d72 0x1df424881e309de 0x1e2a0d5c4c30762))))))) (q (q (q (q (q (q (w 0x1b4235cc3b506ce 0x1b460ae820105aa 0xe0c1d3851f0239 0xe9e11d8254823b) (w 0xda4057811d0a69 0x19414387970306 0x172430d81f500be 0x37c11c886104d2)) (q (w 0x4761b48796815f 0x213428fc8c90d9d 0x3242da45c98e22 0xe0c156811c8efb) (w 0x47606f885b109a 0x17261d880df0b91 0x9a43c5c045070d 0x74163485b81c6))) (q (q (w 0x232616c83130032 0x1b3c32383250fcd 0x17c08a4647870e 0x26627f80988fcf) (w 0xb5a476c10f060d 0x37402e48ef8abe 0x1f9e06e87e680bb 0x1b3c1c181fd03c5)) (q (w 0x54400246478c8e 0x1e2c08e400582ae 0xb2208ec0df109a 0xbdc1c9478b8626) (w 0x8e400248f1857a 0x22ae1ac88aa800b 0xed4479c3670705 0x13ec28780c091eb)))) (q (q (q (w 0x11d421f85f88a1f 0x15bc340834f08ee 0x143c0148252887f 0x120e1b484828bf3) (w 0x1be2340c0a70a1d 0xcaa47bc2ad02e2 0x1e6424181bb03ea 0xfbc1b480e10c12)) (q (w 0x186c0ec82390282 0x38c3d641bb8db2 0x6ee11c81bb0f5b 0x186a3f8c32b0fe1) (w 0x8e433745f98bf2 0x23ee24a838091f3 0x1b3247ec2790c0d 0x1ac46a48ff83de))) (q (q (w 0x56416a83e09203 0xf8606f889882b3 0xb8c1f0489982ee 0x1d8c34b43e182ee) (w 0x150a34bc17705c6 0x2d428347638556 0x143c188855c9207 0x15760fc851c8623)) (q (w 0x1de2110c22103a1 0x1244359477986aa 0x5dc44749058eaa 0x114c0bb8818911f) (w 0x1de602b87789033 0x1d1206cc06301b1 0x7f422f406380c6 0x12440f1890789de))))) (q (q (q (q (w 0xfa41e8842683c7 0xb3c219814f07da 0x1b43bd8477034e 0x148c09c477b842a) (w 0x19c0d145238a7a 0x12540c083869213 0xf1a0c0c6b305c6 0x9c16b43c781c2)) (q (w 0x142a013c30505fe 0x17e2485c0bf017a 0xb8c28045f98472 0x18163cf8604921b) (w 0x18023b3c1d30ecd 0x13b43a9460186d2 0x142606f85090d6e 0x1d4e0b582d907d9))) (q (q (w 0x4d23cfc3b11209 0x11843c249058676 0x128625083908f0b 0x219a487c0bf0805) (w 0xf2c1f3486782e2 0xc6618c84449223 0x2026404831f11f5 0xbe247dc22d03a1)) (q (w 0x244e1ca83970776 0x2fc433871904d1 0x1dfa48ac239017a 0x1540ca477f82fa) (w 0xc1248bc409080e 0x12c23fdc1150ff6 0x69a258c14b029a 0x55c037873b03de)))) (q (q (q (w 0xb7422887769233 0xcbc00c82f88eef 0x128624e84a09237 0x13d61d9845709e9) (w 0x3e608080f9058d 0xffa080c29b0a71 0x1f5408a803d007e 0xb2416583908a73)) (q (w 0x24761ac877a8fab 0xfaa1a9c3530f1d 0x5c07d478f882a 0xee207dc14d0292) (w 0x51c44d44a7894e 0x98c35b489b829a 0x80c40a8396923f 0xe7c1b784c501e6))) (q (q (w 0x80e191851c81e7 0x5fe0bf82e70801 0xc4a191c27d0b95 0xe3c48243138776) (w 0xfc400b891305f2 0xc4c076438f86de 0x162c44082a9071e 0x442e5839f04fa)) (q (w 0x167407480170036 0x172c00b80110036 0x1a5c2c540e98bce 0x5c008801b0646) (w 0x1ecc23840e981d2 0xc8e19782f88627 0x167a1c7c2b30bdd 0x6c07485e784e6)))))) (q (q (q (q (q (w 0x23f42e580170022 0x3fc2f740e98b96 0x440a5801b1096 0xfb234bc149002e) (w 0x10a422884b70f5e 0x187c26180fb0822 0x1d7416e82e3059e 0x9c42d3858b0e16)) (q (w 0x5240a3846704e6 0x443098355029a 0x1a5c13a80170036 0x4400d859f071e) (w 0x11b42c6414d802e 0x18b400b80110036 0xaac1568312871f 0x6c2d284530daa))) (q (q (w 0xc4e31680170022 0xc4c26084df0961 0xec41d9859d06de 0x6c1c784b7075e) (w 0xd540e680170022 0x1fa20a6c6fd029a 0xab421b41cd8556 0xc4e27884710556)) (q (w 0x1e821c7c35508e1 0x5d414c80bf017a 0x1cec37a88290202 0x8e403781571232) (w 0x5360a686168853 0x131407f82b304d9 0x1c94138860284db 0x6c00b80110b3e)))) (q (q (q (w 0xade07f82b6886f 0x114c0b784110b49 0x167c312826b08a2 0xb341cd80d501fe) (w 0x10460a682cb0592 0x53418786fd0fb5 0xe7c07644b18756 0xb2407584b109bf)) (q (w 0xd6c10b44b1829a 0x14ec21385490332 0x179421981d707ca 0xd543e8831308e2) (w 0xc3c16382cd08ce 0xebc2d28453029a 0xab4155849d0766 0x169c262859f09d6))) (q (q (w 0x1f6c25f84c10962 0x163a189c14d061e 0x13042d283130eea 0x1d7437987188627) (w 0x85c40c817700de 0x14fc29d854906b6 0xd543e8847103ae 0x1ecc27144b188a6)) (q (w 0x13ac1d783b30bcb 0xaac1aa83c30b1e 0x204c1cd44eb855a 0x167c2f780ff0c2f) (w 0xb2c164835509d6 0xc3c3ed8313029a 0xe744064313829a 0x104620885ee89d7))))) (q (q (q (q (w 0xe7c3ed84b10b4d 0x3b424784550fd2 0x13c4249826701aa 0xeac16484c50b3e) (w 0x53418784530dba 0x115618984c10b4a 0xc4c1d586b50b1d 0xc4e18984550822)) (q (w 0xd5418986ed033d 0xc4e0a6830f0fb6 0x10461aa83ad0785 0x45a22ac4910709) (w 0x13fa0a1c1150286 0x106424544b1817a 0xb7c2b6448b89ee 0x1b7617787848d2f))) (q (q (w 0xcd605183350135 0x13aa379c36f09d5 0xd61b78037006a 0x1304203833d0721) (w 0xce419e80ec806f 0x17c020811489d7 0x1ebe05e890e8f43 0x81a409c06f0ff5)) (q (w 0x17c396405180a2 0x1cb614c8866840f 0x1e3a40ac31505ad 0x9623c7c4b307a2) (w 0x21aa47ec1d503a6 0x3bc2f543318662 0x3f407b87d4920b 0xcec0e747d58ffe)))) (q (q (q (w 0x1ffe15082c4839f 0x1722487c23f10cd 0x23741f0864f099a 0x9fc31782810b9e) (w 0x228c32944cd8caa 0xf8432784cd1066 0x173c13f862f11ba 0x195425a86550502)) (q (w 0xaac15687b8899b 0x13dc20f84d09227 0x248637e865289a3 0x18cc2da492389a2) (w 0xe4407e812b01ee 0x17ac16e836f072e 0x12fc46e81770f02 0x9fc31784cd0c92))) (q (q (w 0x1144365412b8caa 0xe5e32a86570916 0x8d41cb812b0c9d 0xf0c1a283570b62) (w 0x12cc491412b9242 0x192425f812b0c9a 0x1932095c655099a 0x20ca1cbc2dd0f02)) (q (w 0x1d0c27186530e36 0x1e3a245c65707aa 0xd4245864d05b2 0x135430387d5096a) (w 0x17ac1d584bf0cae 0x195426686490256 0x12cc1cb84a0806b 0xb74389439782ee)))))))) (q (q (q (q (q (q (q (w 0xf343c983ff09da 0xeac01a864f02ee 0x18bc26686490256 0xffe32a88dd04fe) (w 0x13c415582ad0bc9 0x193426886530cb2 0xd4327839707fe 0x4ac1d583af0766)) (q (w 0x18bc2668649097e 0x195c26a827f11ba 0x118c22740358caa 0x193a095c2a1054a) (w 0x237426783e10b92 0xe741d086490b9e 0x23143178655006a 0xe5e0ee8912806b))) (q (q (w 0x11da10fc21f0541 0x1540d443a18426 0xc0a02ac4070812 0xa4c0d741a9912a) (w 0xd601a864a8527 0x1bea1ffc4c10db9 0xf9432b84078866 0xeec2f54463896e)) (q (w 0xdbc43582ef0722 0x3fc141448b8982 0x12861cf84c70bd6 0x18bc38582dd0c2e) (w 0xe7c2e784c106de 0x194c245864b06aa 0xe240c3840c899b 0x61e20b83d10982)))) (q (q (q (w 0x13041cd82ef10d5 0x61c2f580f706de 0x122c0c588eb0b6a 0x61e266841707a2) (w 0x104c1ff88c908c5 0xf920c3c3d1030e 0x904373418b9192 0x19140bb8269085e)) (q (w 0x181c06a80f90226 0xc0c16e82e701da 0xe6a07cc06f059e 0x100a1c4c0ff098a) (w 0xe42231c06500be 0xcd2245c36f073e 0xc3c117807d00ee 0xe6c07e80f70942))) (q (q (w 0x1fd41b2836f0722 0x1304198860706c2 0x1924451864a86c3 0xd862f5865306c2) (w 0x122c2d881370b9d 0x17ac435832f0fde 0xd8419883450792 0x19221b0c4c10c96)) (q (w 0x192c1a283610dda 0xd961af886a86c3 0xd141e481370b62 0x17ac07784de8917) (w 0x173c1b28363065e 0xd9632583310916 0x1edc42183970c89 0xdbc2f583890ede))))) (q (q (q (q (w 0xd141b286530fea 0xd8432786570662 0x1924376864a8663 0xcc601a83450662) (w 0x12fc1ce836f0721 0xd962b0802686c3 0x21aa1c8c7bd1009 0x3dc2da43978776)) (q (w 0x3bc1cb80ec8917 0x13361cb85ea8943 0x13ca1ffc41307fd 0xc9417f44d1920e) (w 0x137e1d9834709de 0xbfc183803f05d9 0xecc1a383c285db 0x138c45d86ca8c2f))) (q (q (w 0x135435a876f050e 0x1b9e17a882e8dbb 0x1e1a389c2f110d5 0x3142da471b819a) (w 0x1274181871b059e 0x128430e839505ba 0x15c1cf836f072e 0x28a062c9050bd6)) (q (w 0x3142a240a3846a 0xe52062c39f120a 0x131c01a44a18982 0x1516068877c806b) (w 0xf8a245c0fd0915 0x1c4c17c43e383b2 0x17ac24584eb01da 0xbe61198421090e)))) (q (q (q (w 0x10ec1d781f1114d 0x19643ba87d11086 0x10cc0ee82f90ca6 0x16c432b876f0df6) (w 0x3e43ef86170c5e 0x173c0c382d90c9e 0xb3c01a8655018a 0x28a01ac64b0662)) (q (w 0xb6c2d880310066 0x1d0c32982cf0fbe 0xd432b864d09aa 0x3142e7864b0662) (w 0x8fc2ae4035899a 0x1d9436a826704d6 0x1b741d986dd075e 0x11042f580ff0c8a))) (q (q (w 0x1dbc37d80d503ba 0x12dc1ca86570c9a 0x192c01a8377093a 0x13c201ac4cd06de) (w 0x156420540a38ee2 0x1c4c07640f98ada 0x15142f5839701fa 0x8bc4674035806a)) (q (w 0x16c42f5833110d6 0x18bc18380570fbe 0x3142e7864b0eba 0x22c198809c830f) (w 0x1ac2d8805710d6 0xbe606285cf0bd6 0x122c0458125025d 0x173c03585b100fa)))))) (q (q (q (q (q (w 0x17ac17c886b018a 0x1fc47485b4824b 0x4d408f8393044a 0x8bc435808b025e) (w 0x44c09b80d50b62 0x17ac3038125022e 0x49632580c50b9e 0x1c6415481b50a7d)) (q (w 0xb40e98585026a 0x5dc27e888d0116 0x1914260864f10d6 0x16c406a83890736) (w 0x1c34432811305ba 0x61c092862f00de 0x3142e7836f0bd6 0x1fc3f641258c96))) (q (q (w 0x4d4090801f0726 0x61e045838d025e 0x44c03e80570139 0x23ea04ec0d50916) (w 0x16d403e86331002 0xe6c08f812105e2 0x22c0c3809d025e 0x3142e7836f0c0e)) (q (w 0x194c1a2886b006a 0x4941ab85b106aa 0x21aa04ec5eb0c96 0x1dc117807d066a) (w 0x20fa092c5eb0916 0x494141412f826e 0x17ac1c4812f0b62 0x173c1b780d50716)))) (q (q (q (w 0xd41ce864b018a 0x4d4045886a824b 0x4a4198809e836b 0x87403f82a5024e) (w 0x17ac0da82b10726 0x49409785b10c0e 0x3142e7864b0176 0x10c0a1409f813a)) (q (w 0x4a61ab87df060a 0xd1c15486df0add 0x17ac1828511036a 0x42c00080430186) (w 0x61c43540c3814e 0xb74329839b0bd6 0x30c0a183030cea 0x42437481290b62))) (q (q (w 0x274092809f0216 0x3142e7836f0c0e 0xf2201ac0350c96 0xd204ec13706ae) (w 0x1b409c4035899a 0x30e05f84b0813f 0x1b62062c31d1011 0x4963a280bf004a)) (q (w 0x4a610e82b105d5 0x134433181fd113d 0x13541da86210d6a 0x61e25c881e8287) (w 0x189a0dac3130b25 0x12dc0c5414d829a 0x89614388b88317 0xbae01f803d0e79))))) (q (q (q (q (w 0xbe613388ad04d1 0x141c37d82d31181 0xb4e22e86bd0a86 0xdf411f887b0f19) (w 0x1e6430283b505a6 0xc7635582e30d6a 0x120c359836705a5 0x1aac18e82ab09da)) (q (w 0xb5417f42d385c6 0x15b409e8321088a 0x1bec18b887085ab 0xc8434f840285ff) (w 0xd9c1b4851d05aa 0x165c36583870702 0x150c195853f0c56 0xc760fe86ca85ab))) (q (q (w 0x48409943318d6a 0xdde25c8752868b 0x1ea21bec4130f09 0xbbc01b4381898a) (w 0xe2e26087d4806f 0x24721c6c337101d 0x4c0da43978332 0x1bec42f84448817)) (q (w 0xc341da84d0890f 0x1bd2245c4db0b46 0x12c614d86e303b6 0x682262c4d50bc9) (w 0xa1c13344cd8f56 0xbcc1be42898512 0x1b2a179c4bd0032 0x1efa18fc321063e)))) (q (q (q (w 0x138c14481dd0876 0x7f4200432189ce 0x2054181437d83ea 0x221c3524401860a) (w 0x151609b85c489b7 0xef22aec3f90d9d 0x23c104873500a6 0x142a047c2910672)) (q (w 0xec175420982aa 0x44406c81168077 0xd601a864881b3 0xcc2148c3b10db9) (w 0xa4432b42eb8762 0x56624a81588673 0x164e168875b060d 0x8822d8c2df0fb1))) (q (q (w 0x1f9c2854221845a 0x1bec11284e6845b 0x12dc410422589aa 0x173e03f87368b6b) (w 0xd601a83390c95 0x185c3b786630fe1 0xf0c18b84e28673 0x17ae3dd86ca8bcb)) (q (w 0xe82302c177081d 0x181e3b283a1887a 0x207230ec3af0f65 0x36c4634627923e) (w 0x13360b884cc8c5f 0x61a284c2e30a11 0x14720c3c3d10826 0xe4c1a246458e2e))))))) (q (q (q (q (q (q (w 0x1d52114c21d0452 0x90448743459186 0x192e15180348c93 0x6d2034c0690d99) (w 0x1a2068c0d10192 0x68c0eb88f7081e 0x55c452889311f2 0xb04095406982ee)) (q (w 0x77e23c81de8257 0x21b2160c7050c69 0x42c0d14479841e 0x35c06d83ef0db2) (w 0x5dc37c88890556 0x1ad42f287648c9b 0x7fa327c4d50962 0x7dc22e817d0b0a))) (q (q (w 0x49438c417d855a 0x7fe14c857e83ef 0x99c14481f511a1 0x7d4466457f84d2) (w 0x194e11c86c104d2 0x4c6098833f0259 0x1b8a137c26f0069 0x83219fc2970866)) (q (w 0x962043c18d010e 0x63614d86e303b6 0x1ad4106c53b0e5d 0x195e27b84648cab) (w 0x10541e884b30c1d 0xd0417b460f82da 0xd060e2880308ca 0x2422888770cd1)))) (q (q (q (w 0x7a232cc41507a2 0x7860f083e703ce 0x19720f3c2810ba1 0x196632d81e98cb2) (w 0x1a7e17a80510dcd 0x10541b780371115 0x72232cc65907a2 0x152c00441c9817e)) (q (w 0x196a004c41507a2 0x7a632c81e9073a 0x196620a83d10ddd 0x1bbe12a80bd0f85) (w 0x8b20f4c27503d1 0x19ca116c0bf017a 0x9ec01a871382ae 0x10d413f86310e5f))) (q (q (w 0x19a40f4865f0cca 0x1b9e07e86e68e6b 0xe6a06cc22d01b1 0xd2116c2ef0776) (w 0x9d439a40a98152 0x4fc0b7873a8e6b 0x1064372806f05ba 0x22c40f4865f0e6a)) (q (w 0x79c458887708a2 0x1cee422865a8e6f 0x1cde39a84190e6e 0x1cdc39ec27b0069) (w 0x66c15486b48e6f 0x13dc1e281370b66 0x1cd41d88253052e 0x55c39b84991162))))) (q (q (q (q (w 0x1cec39e81e90cbe 0x79e0f387350832 0x79e0f3827f0c61 0x19a20f4c0c90591) (w 0x2620f3c27503ce 0xbbc09f47358f42 0xeb4479473788c2 0x1cee27b8832875b)) (q (w 0xe1a3a2c0130d51 0x11ba071c0e305ca 0xa042ea42e58e9a 0x1d4e07785f288df) (w 0x1523adc2810bad 0x177a0efc3d103be 0x1924135477d8502 0x714227464984ce))) (q (q (w 0x1cb202ac055122e 0x1e06129872d8536 0x177a2b5c0ef0ad5 0x12d439d87859146) (w 0x1d6a3c3c2810eb6 0x2614085e30012 0x15416284ad0529 0x12ac35a84510552)) (q (w 0x9fc12e84bd10ee 0x1d6c1d885e303ce 0xa042e584f70256 0x1e1414080090b8e) (w 0x1e1c26782810eb6 0x177c21a872e8013 0x15613f82810b9a 0xa5617783bb06c1)))) (q (q (q (w 0x15602a82810bc5 0x11921b0c1c50c1d 0x21440e2836f006e 0x242ea84710866) (w 0xf44259827f06aa 0x17644128451082a 0xa043ad85df00aa 0xa0400485d5073a)) (q (w 0x1064422405584f6 0xa0400485d500aa 0x7400c840a8013 0xbbc02884ea80ab) (w 0x1034047840880a3 0x54e0a987a48813 0x1eca205c4630f89 0x4dc08b447188ae))) (q (q (w 0x12b637385f28957 0x20a2267c7c50ca1 0x1e0413444eb817e 0xa5408145cb8472) (w 0x3c0068013066e 0x41c0f3825d097a 0x3e1b7839d0012 0x195a081c8290bd1)) (q (w 0x82c32c805106c2 0x12f41e88415104a 0x1cf412581e704ba 0x12d41ce827f0e76) (w 0x1b9c08185f480a3 0x2ec1b780b1036a 0x2c417a81e88163 0x1cf411c84bd0d52)))))) (q (q (q (q (q (w 0x53413f836f03ce 0x14425a839d0e76 0x742d44051801e 0x3c13f869f006e) (w 0xf4420a839d06de 0xde0f3825d097a 0x1aa406484ad0b51 0x12d41ce836f001e)) (q (w 0x17c4007c051006e 0x243a08634806f 0x1c7409a4051801e 0x1a1c26a8451067a) (w 0x21f4026805101aa 0x209420a803704fe 0x9741e8800f0cf6 0x1192028c4bd03ce))) (q (q (w 0x21f40c8805105e6 0x19ec412841504fe 0x79c12e83d1001e 0xbcc2044051897a) (w 0xdc13f887d00a2 0xf440f3825d097a 0x3c33d8825082a 0x9fc179887c806f)) (q (w 0x3c33d8825082a 0x12f40f3825d07a2 0x183c114834080a3 0x214028808f1076) (w 0x16dc13f887d001a 0x97425e81370be2 0x1cf4125800903ce 0x209420a83d10c26)))) (q (q (q (w 0xde01b800f0cf6 0x1cf413f84290c69 0x19f4004868703ce 0x21fa007c00f006e) (w 0x92c006860f038a 0xde420a887d0e7a 0x97425e83d1001e 0x236a006c8cb03ce)) (q (w 0x9a40b8853f122a 0x218201bc23901be 0x14f447740518556 0x4040288036810b) (w 0x240f380378472 0x1722028c73d001e 0x2400781e7082a 0x23c13f8638811f))) (q (q (w 0x9fc31b408f80a2 0x3a028c051011e 0x23e13f86371146 0x219a058c8a30c6d) (w 0x13ac4148299017a 0x23c33887470202 0x79c004823900a2 0x2f42e540518e7a)) (q (w 0x23e41484eb02ae 0x1cf411c81990019 0x2423381e701be 0x1443498825001e) (w 0x10fa006c0510e46 0x5d420183ad0ca2 0x16c427583b10e8e 0x190c41480bd00de))))) (q (q (q (w 0x1a7400780df04fe 0x8e40288693001a 0x36004873d03ce 0xb7409f8461112d) (w 0xec4059871102de 0x3c34986af0832 0x14600681e70012 0x105434c84eb0c8d)) (q (w 0x8e41f885c90832 0x3c1d8800d01be 0x40e0f380090e7a 0x3420c841d0c7d) (w 0xa6c45a84e4829b 0x40c0a685c88323 0x40e007800903ce 0xf440ef88bf0ffd))) (q (q (w 0x4ac23c82c4838b 0xaa40b781c50d12 0x18dc037886104d2 0x97425a84f704fe) (w 0x37c39e82390496 0x3ec081800903ce 0x3ee0078379097a 0x40c07d800d0d1d)) (q (w 0x534047869881f7 0x8e407d8419082a 0x2400780df0e7a 0x26028800d03ce) (w 0x361b980f70729 0x2352007c2210c65 0x28c5af0e42 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1764713253186938012756388855562244),(3,10847144930335655264275),(4,2040039),(5,220453289377796),(6,9076798002144061153427),(7,72845455315074671814230149),(9,1687685),(10,9187514495383337353363),(12,1687687),(14,1687699),(15,132503634845858),(19,1459221260218761286),(26,1474612),(27,4612077861835096006681),(29,47832446869511),(39,117661570228367),(40,6198754580443762589721),(42,1966286),(44,144128933447737351),(46,391835709717291015),(49,238713322386694149),(52,33853723433382603550695449),(56,123616465476733266517180420),(58,8389255239),(66,3689754181594427990020),(67,71938096854073946101915783),(72,68725315878991),(76,252556090025577527100190015492),(78,6509764625),(79,1297059234885861385),(81,549499634591744047),(82,67077122302031),(84,8412152194057900466201),(87,30830818381368988665061396),(88,92366560747560),(89,423386197419933721),(90,391858250309730311),(91,100067639189659),(97,1769943792292634630),(98,56630687965263),(99,118209647992979),(103,118210654806169),(104,16107348102),(108,15089828494601804316697),(113,51682885427207),(116,10939588632),(117,118207768879236),(118,999917878962077846),(120,22541666271252),(121,1035946124077375622),(122,9150409306713055330424),(124,37782400256209871622873142),(128,562979093835259945),(130,454892702644117542),(142,30831076779902308186267652),(146,247727118711201797),(148,6530877072654057218190),(151,53327991848977),(152,932349587141902486),(158,7584014415),(159,1071984270166769830),(160,454893802491289620),(161,309518863507839944778502873132),(162,463926290647785513),(169,454889953663721497),(172,55530907574277),(175,10773348923201055662084),(176,88255274414892394825711620),(182,810742502202318980),(190,56628540227631),(191,60480052191239),(192,10847149437785720930344),(193,10847144907794660253702),(194,30829600855720029130375172),(195,1085494519158710445),(197,1062977070778040526),(198,68723033874452),(200,563017027187785773),(202,819750800968704134),(203,1035923583082487942),(205,1153054008510218385),(207,14362984534),(212,14647106645077568585732),(213,8560329682331609342039),(215,9076897086833086120114),(217,8191250689517163823239),(218,131951194325124),(221,3209994707843976339476),(223,74357940935336641227554971),(225,220455974060076),(228,27203708975707365537128454),(229,463924093772029977),(230,7382458423),(231,15436669071),(232,102266259734690),(240,73753035317191151981904020),(241,13503521121195059208270),(251,14646962521644095184919),(253,3318039),(255,8389091381),(256,454892702778163205),(257,28715308972093318854197292),(259,30238717452295),(260,15089675365617135403014),(262,283758665985802284),(269,463893304023654407),(270,102266460979345),(271,132503836172450),(273,463901001544704022),(274,68723705020462),(276,8191151594932198842510),(278,74357461270451130555687062),(289,1126003273486475423),(290,1116994974048518160),(292,837769598330101906),(310,968374537145335967),(311,1499188),(324,33539064520726),(328,68725987008564),(329,9076897086833086054555),(336,12685000866),(347,67103315912816914985115793),(348,13825802280),(352,9445854489601129496616),(353,563012083211083824),(355,887298196832829572),(356,896305396087570564),(357,950348591616016516),(358,124804368744580),(361,4612185974616713781292),(362,309517956260005348253733601324),(365,15302434948),(370,2535603291982183741980529763196974),(373,68725987008559),(374,12027736550504988786756),(379,936845491127328910),(380,88859811125191751070040070),(381,3320801288466613714948),(382,68723436593188),(383,8389238854),(390,224306412503116),(391,932334193106534532),(392,2515169837068721618490681435766790),(393,80273342496881),(396,13429734148748914237484),(398,68725785485359),(399,8389271631),(400,309521886228212842424076501014),(401,126457864577158),(403,4058707082415199346758),(405,224854020571180),(406,56630687506451),(408,8389378095),(410,932341889620869256),(411,9076770979996205965462),(412,309518863839930883199807635500),(415,15906349181),(418,62129319952454),(421,1837530776884428881),(425,508967237811183693),(429,62128916733969),(430,33853465129440271045066768),(434,1787984033016807494),(438,1751949738842415122),(443,1062975421308903557),(446,56629546967087),(448,7932955736241568268447),(452,8191322758108935544991),(453,69823657410009289765150852),(454,609136020532996765649315479700),(455,62129789829217),(456,463924641380319239),(457,105014904504479),(459,74962403908204791326908433),(460,60480052568134),(464,563012081197359145),(467,32989308690452),(468,12282224787),(470,53332421566486),(478,7896102784337810997390),(483,1787976884513071108),(487,213861857525859),(489,15436906723),(494,68726255534157),(496,463918594066292761),(497,486444289657118765),(500,1062977070777794724),(503,17531453764973553806098438),(511,1085494519158989007),(512,1459221259547115524),(513,218254266122244),(514,9187541525778134745284),(515,1941629),(517,3579096234047372935177),(519,33539064520742),(520,62128917274711),(530,309515537338333352333466976260),(533,1819484489450373164),(534,441397847553171506),(535,22542538678277),(536,6912958551),(539,734116428223029268),(540,563012082606710825),(547,33851952311759398404145168),(548,37480722248671019093499948),(550,16108069036),(551,77380144857964065150337196),(554,67625804152854),(561,218254735982601),(565,68726724976693),(566,8389533797),(567,136903559659544),(568,37783101327077308130345006),(576,14647174208971610841094),(577,51682885427219),(579,110016861820450416188031029),(581,15053047623386191741004),(592,8523395679932775022742),(594,495452588020785190),(595,3542202753600629358668),(597,436862909092601864),(600,68723168157741),(610,4612194974668538986542),(613,2535578532576713813189424635822126),(614,247725470450524196),(615,1783478783853420599),(616,13503566162689428013134),(617,508960088904769543),(621,8486060750499979010073),(623,67076719501380),(624,9150553421901131186296),(628,68723033915437),(634,62128917176382),(637,213856219611140),(638,463901000940683289),(639,216055242866692),(640,38487470710809),(641,279801652587444636142385905670),(642,213858904293420),(643,222652312633348),(644,56630687752217),(645,224851335888900),(646,105015642619928),(647,108097937136992260),(648,3252501),(650,3318037),(652,3252503),(653,3173083187703512612868),(654,3320765255823988736044),(655,70126220356796744439488534),(657,3320765255822310834192),(660,3318049),(661,3350817),(663,3219749),(664,3252517),(665,2662693),(667,3252519),(668,3800484196624749502471),(669,216057927548972),(671,217707194990636),(672,216060075294796),(673,222105241501740),(674,648586522572103705),(677,131400028921943),(678,2662705),(679,3350833),(682,3350845),(685,3350847),(686,3800452665382661316630),(688,3252549),(689,3318085),(692,3252551),(693,7969961827575153287321),(694,222657145061452),(695,217709342736460),(696,1787978535861379090),(697,1801492083522560018),(698,20771459338868439557629750568408170518),(699,167681563672652),(700,218259904036963),(701,224307217989731),(702,216060880781411),(703,4575067280097163911190),(704,9003056068993060470893),(705,3318111),(706,56628540219439),(707,508950742452011053),(708,3285359),(709,756685010740740136),(710,1026900988382969956),(711,80273342496892),(713,68726255362056),(718,963850593599782998),(719,819735405523927094),(722,1035908187637710950),(723,684627416702812184),(724,80273342496864),(726,73752924623199417563848764),(728,53332153065480),(730,1085497268072390820),(735,3624304664),(740,8560329635047307403289),(741,309501634506904309066553769988),(743,1085481871016599694),(745,454900949786730537),(750,62129655373895),(754,563017030140936269),(755,689131016330182710),(757,1824026575944556620),(759,86871217586308),(764,2213857015963320467462),(768,51682885181459),(770,463904300683681833),(771,2535581002109120070639040177037353),(772,47832447107091),(773,18135842856281025699545094),(774,16644685944),(776,53332421533776),(778,62127776063527),(779,794703),(780,62128715882575),(781,32989040254996),(782,309519165997576291463540981806),(784,7382720599),(785,490917101146767368),(786,60477300727830),(787,463922444504653879),(788,26391030841351),(789,3505273228957730586668),(791,30238247649287),(793,936845489248256133),(798,9003096605238333579460),(802,309521885379608566890307633196),(803,4132530091355816509444),(804,2287643987311497232388),(805,1548340),(806,463901001746030617),(807,37782510954695309593600053),(808,6308716599),(809,255033179546553311831286497284),(810,4612109388681822191660),(817,6308732987),(821,62129655119889),(822,55531914371117),(823,454896551270432809),(825,68726725320740),(826,62128917086216),(827,1116972980930379896),(828,31131979875570177766735876),(832,108099036849946628),(838,123314603001751481291939888),(843,1824007332947394631),(851,47833319546887),(852,9003038047446651535492),(853,56630687752199),(857,56631157776466),(858,8389378110),(859,56631157776406),(860,6107619354),(861,67077793439806),(862,4095641104608263618604),(863,51682885394454),(864,34088551882774),(865,10268639272),(866,3624206360),(867,83566507917336),(868,8053391384),(869,8389509214),(870,4132331908230449299472),(871,60479448473622),(872,55528894136325),(873,12147032088),(874,8389509182),(875,33853944789819433645621292),(876,30240126828564),(877,30240126607365),(878,8389378100),(879,6510305342),(880,6308741171),(881,8389492796),(882,53332153090118),(884,6510190624),(885,33854018585810625662386222),(886,6510272592),(887,247606143699950350403966803974),(888,9003092099439548711108),(889,136903627669652),(890,32989040255012),(891,3542180229004751282192),(892,34088551882790),(893,1024108),(894,7584096350),(895,486444289657053225),(896,136899398647832),(897,7584096288),(898,140754200363223),(899,436871705521209361),(900,238718270792957957),(901,508960088904769561),(902,43985163067417),(903,896278454763593753),(904,436896997308817433),(905,563009333827641385),(906,8892262976071775912072),(907,68727664648261),(908,1787959290313760772),(909,9002984000948762910853),(911,8707709976289488437393),(912,92368640614409),(914,22542136057876),(915,68723503702036),(916,56631157776446),(917,1062975421309026468),(918,309503447969474753250602401796),(920,6510272544),(921,136903559659574),(922,16948752297899146146178560586592354308),(923,8892375605649576943782),(924,30240126844950),(926,2039860),(927,1044961022799282309),(928,22542136057878),(929,68727664943205),(930,9003038047446652010644),(931,454892702174330905),(932,963862685744357416),(933,27203708975711765798461486),(934,563017031214342189),(935,1098997070764212372),(936,108307264380953),(937,118207768879200),(938,67077793439838),(939,2089231806845254059076751080964100),(940,28413077566733106960080900),(942,43985028849689),(943,108312969494662),(944,463922444504588329),(945,1819488887765319724),(946,3320765255824324354092),(947,508966138433347621),(948,67627347927110),(949,68727060865084),(950,62126970511368),(951,1024060),(952,56631426015279),(953,1080981565830127687),(954,68727060881502),(955,5030646720749089049756153724919879),(956,108311090176097),(957,5030641768988784073043443722821649),(958,136905304703000),(959,495452590638030895),(961,8855121781692070961176),(964,8187682863),(965,927850934444277892),(966,563003834994483255),(968,6308634671),(970,33853944789827131569438764),(971,30829305680793252013326340),(973,34088551653395),(974,13221019656),(975,62129319977047),(976,21442624430087),(977,463924642386993193),(978,26391030824985),(979,1117015317564088440),(982,391843407506776071),(983,1787958190802116614),(984,792728651904958600),(985,37783101318059662709833774),(986,79173159493713),(987,62129655570512),(988,274751466596843564),(989,222657614962764),(990,56631425687559),(992,1117024657037074513),(994,217709812637772),(995,68726255132717),(996,59380540940324),(997,454917440850272261),(998,59380540940356),(999,11732678730510846312494),(1000,62129789739056),(1001,495452588557656105),(1003,67076719501344),(1005,1687648),(1006,972895723387936791),(1008,508967235126427693),(1009,441397847553171511),(1010,819752446477123600),(1012,7382483003),(1013,13355221000),(1014,8892262985418564313228),(1015,8892371093253319286929),(1016,33854018585804027250196524),(1017,563012082606932016),(1019,8321925144),(1020,53332622442513),(1021,609133602644441458769033109512),(1022,8389492827),(1027,53332153065540),(1029,53332622385169),(1030,1121515068565520532),(1032,62128917299232),(1033,609133602644441458769637146649),(1034,1459221260285812740),(1035,74357424381469331744276614),(1036,508963386433019926),(1037,67627347927078),(1040,9003096605238333579428),(1041,1108004270018969750),(1043,56628540252207),(1044,454892702778335252),(1045,62126970576913),(1046,12147490870),(1048,29139474219027),(1050,136904097587335),(1051,8191327264457945768071),(1052,178677149851724),(1054,74357461301979076927676551),(1056,74357129229057803783684231),(1057,68727060881470),(1058,136905372795095),(1059,31131795439656287464644612),(1060,1098997070428668057),(1061,7932955736241568268438),(1062,423386197419933718),(1063,67077793480783),(1065,68727664943181),(1066,3579091732649788776471),(1067,13825671192),(1068,423386197889835030),(1069,423386197420032007),(1070,283753167957860360),(1071,68727664451629),(1072,391847256133115929),(1073,2089231806845364757556692634509333),(1076,68725987008574),(1078,454892702644117512),(1079,8388993063),(1081,136905304703030),(1082,563012082741289047),(1083,68726859505751),(1084,9076798001593970114583),(1088,463904850171043881),(1089,62129789599789),(1090,279805279438555332391464910852),(1092,463901001746030614),(1094,463901001410486280),(1095,508963389050380329),(1096,558479892791279660),(1097,3800484172986658979881),(1100,3800421130838347161625),(1101,129757943210147),(1102,30225285519868054475153412),(1104,30829748429675369062522886),(1105,7584096343),(1106,486445391383273513),(1108,140750240481405),(1109,62127104729095),(1111,68723503702052),(1112,16710893622),(1113,67077793103919),(1115,1783460090746355756),(1118,1116971880478351369),(1124,15369617605),(1128,558479892791279653),(1129,558480992504234021),(1130,53331011706888),(1131,53331481886728),(1132,53330877685777),(1133,391843406902665236),(1135,67102135271651103913197710),(1136,136900472389672),(1137,8191286718314182787217),(1138,62127776047141),(1139,609139043400997663483308130470),(1142,360325355799781397),(1144,7674705811263114584206),(1146,6107619350),(1147,30240126918697),(1148,454896551404675113),(1150,29140346839060),(1151,4132331908230315040784),(1152,53331011772433),(1153,122406949338767741249798148),(1156,22542538801157),(1157,1842001386330562566),(1158,463918594938707993),(1160,9003074085041038721123),(1161,283760315320401964),(1162,982941922646356913473246666773),(1164,454892702577008665),(1165,15436751047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652047,get4 s2652047 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652047 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1732047c603043d 0xb0414082e30e22 0x18e420f82750c62 0x18dc27b80090c76) (w 0x113c2a582c081f7 0x27604e85ae8207 0x3f407b80130b15 0x224099812d0776)) (q (w 0x18d41b781bf013a 0xa8408184c90396 0x180c04782bb054a 0xf541e9863b09ee) (w 0x17a425a800901f6 0x1b2413a863104f6 0x23e3218637098e 0x3dc04ec249035d))) (q (q (w 0x21a431a84bf06de 0x17a425a82a90562 0x66c09785ae8207 0xf4c27b80d50206) (w 0x9ec00480fb07aa 0x18dc26386c904ea 0x25a081c08f0c86 0x4b41ab81370106)) (q (w 0xaf409085af0e42 0x180c107801f046a 0xe7400a809c803f 0x21a431a84bf06de) (w 0x7c16282a90562 0x9ec2f4808f0206 0x13dc26382750d92 0xf541e986430c6e)))) (q (q (q (w 0x5625a800901f6 0xebc421876511c1 0x10f421d87750766 0x2431d83550f6e) (w 0x5600a863f0c6e 0x7e21a843b004d 0x1dd2013c2a30485 0x5432140838756)) (q (w 0x23e08f8130802b 0x25e03280bf0225 0x154a04ec6d30069 0x244c14e86b50f76) (w 0x1794331851c81f7 0x77431a874905d6 0x40e26a84e309ce 0x47e31f88430c75))) (q (q (w 0x7341db82ad0989 0x4ae31086cb0daa 0x4b622c879108e9 0xadc2c581c7001d) (w 0xcec02886030752 0xe2416e82f1065e 0x1ea007c36f0776 0xc8a099c0a10c66)) (q (w 0x1fc17b809b0096 0xc8c099409b839e 0x246c0504133839e 0x14411a81330096) (w 0x53616e8107039e 0x83c09a80530265 0x41c02887d1039e 0xaa41a285e90756))))) (q (q (q (q (w 0xb741fd848f09e2 0x18ec0a6863f08a6 0x1b2c0fe833880a3 0xae2029c3af0dbe) (w 0xfc4029810305de 0x1dbc0ee80510c2e 0x20e41e140518df6 0x1bec0288355003e)) (q (w 0x14632182dd05fe 0x150437585350301 0x34e069803480a7 0x642081c3bb0571) (w 0x1e2423a41338932 0x1dac377414d88b2 0x13543a682990476 0x6be13c80348303))) (q (q (w 0x6fe38b834f060d 0xd20e2c2a70069 0x12ec01a41cb84b6 0x79e25c803483bf) (w 0xd20f4c2770069 0x5a401a416582ca 0x5ae0b5803482d3 0x5b2105c24b0505)) (q (w 0x92c05b416d8496 0x33e0678034816f 0xd2063c0c70069 0xddc01a421f905a) (w 0x61e0c380348443 0x69a013c0270069 0x1d41824035842a 0x1c640894243863e)))) (q (q (q (w 0x5bc3bb83e88493 0x10cc23a8305093e 0xe5c0d282cf029e 0x1db401a866b06b2) (w 0x119c263821500da 0x54412c40358332 0x96e15583ee8497 0x18d408081f1116d)) (q (w 0x1cf411c868704fe 0x55438c88810e66 0x9fc31a80090cfe 0x18d427e87330e7a) (w 0x1ccc004867f04fe 0x2433f8177034a 0x1ccc13f863500de 0x95c05f875683e3))) (q (q (w 0x1be447b825b0556 0x36c06b81770472 0x5dc0f8826884ef 0x1ccc11c80090cfe) (w 0x7c639e827f0c6a 0x1d2a13cc0bf0e11 0x11cc3fe82870f12 0x214c36a86e3109e)) (q (w 0x147c1c3427b89aa 0x125c3d14283909a 0x1d9436a429584ca 0x6840eb86e28547) (w 0xf120d0c1510536 0x5dc14a41d78212 0x170c12287b0852b 0x54431141c7838e)))))) (q (q (q (q (q (w 0x7c60f8846e848b 0x1872153c7bb0789 0x1bec30b83c3029a 0x13541aa876f0532) (w 0xaee0f886848563 0xaf60fc81fd0df1 0x178a160c21108ea 0x157408e42f18a8a)) (q (w 0xec406f80b30e22 0x2242179c0bf0167 0xec436742f58cc6 0xe0c06f82ae85ef) (w 0x1bac24583670ab6 0xcbe14c84e68647 0xb8c0588323044a 0x179435a82eb10ee))) (q (q (w 0x190c03a83b109aa 0x75c12a40b18c6e 0xd1c42a40f981f2 0x12641b3826f01f2) (w 0x1c4437283870c62 0x13541d885e50162 0x72a058c6370c86 0x2c404e40f982d2)) (q (w 0x1bac3138052813b 0x2c61ab86ec80a7 0x1fc20ebc31b0571 0x1acc42f84e70516) (w 0x75c02983670d72 0x17941758877013a 0x190c31b86b509aa 0x18dc1bc87491146)))) (q (q (q (w 0x1eec18e86de80a7 0x16442ca87950a0a 0xae204ec4450c2e 0x18d4263820b001e) (w 0x18dc2f4810700a6 0x75e15e84f0801f 0x18dc00782b10c7d 0xd7c0288342801f)) (q (w 0x40c31b82b90116 0x1d3a081c0530c6a 0x127402b8303059e 0x15ac19b811905ba) (w 0x32c15c85e901de 0xdbc00785cd073e 0x6bc007c0530c6a 0x1e341fa845e8517))) (q (q (w 0x15c42d081c1081e 0xc5c3e287bb01f6 0x1e6c30b87030792 0x244c35a86df0daa) (w 0x3ee26a84e703ba 0xc8402884c110f1 0x16bc081863f023e 0x11441d580fb026e)) (q (w 0x244c36a86df0d6a 0x1bec273861703ba 0x1354029863506de 0x173413786310bd2) (w 0x3e00786370516 0x202c028c3ab0ff5 0x3e007864280a7 0x3e00780150c81))))) (q (q (q (q (w 0x114c0a686151035 0x1e240f7881a802b 0x9ac0bd87b881f7 0x1b02081c0db0512) (w 0xf8a08fc6f90082 0x1adc342417b83ba 0xa2e02288aa83df 0x3a13ec27d001d)) (q (w 0x7a4007427f84fe 0x75e15681d683d3 0x131c3bd849d0069 0xd741b242b18332) (w 0xedc19342b98ade 0x1d3a18dc31f08b6 0xbfc3dd402f805e 0x35c06d84fa863b))) (q (q (w 0xab425887628643 0xc9e021851a8647 0x187a0b2c165001d 0x10d434440e981d2) (w 0xd610a80350cd6 0x140a10ac3b70ec9 0x1ce41a4881506fe 0x13ec39682c10abe)) (q (w 0x1eb40aa8157000a 0xa641b383690472 0x6fc34b83028583 0x143c2a180670056) (w 0xa6416086d9099a 0x12441b483670bf2 0xb0611c81010f5a 0x1b8c23582510375)))) (q (q (q (w 0xb8c34588210866 0x6ee0ab8689029e 0x10040ce825b0df1 0x38427d819d8abe) (w 0x1a2425b81bb070a 0x8e43d6815502ae 0x88c21783c681c3 0xb5437d422382ee)) (q (w 0x110437f42d585fe 0xdec38b849b0af6 0x135416f84d10916 0x14fc2d1822305aa) (w 0x1b6426682fd0656 0x88e11c810108ce 0x12dc27d81bb0339 0x55c070868906d2))) (q (q (w 0x8e43d6822302aa 0x67614387e881c3 0x1fc20ddc3bb0fb5 0x10d43db42238652) (w 0x10ec3db42d586aa 0x47c014868085bf 0x110438b87cc8653 0xcf632581ca8673)) (q (w 0x3a41a0c4070b69 0x1d7c1a081b4868b 0x1d7c19e434185b6 0xb6c16384b70296) (w 0xc3426b8486867b 0x2f405f850b0b2e 0xb84173834d067a 0x108400785010eba))))))) (q (q (q (q (q (q (w 0xd042d284071136 0xc4c0da80bb068a 0xf542d4875f059e 0x3a1a0c2c705b6) (w 0x226c18b84210eba 0xa6437d8433013a 0xc4c0da87270536 0xb3c16d82c707aa)) (q (w 0x34c19e409d8b52 0x6d41a08345013a 0x18b416d82c70ebe 0xeec41b409d858e) (w 0xb6e22e877e858f 0x11c207dc1f301f5 0xba418d41f388b2 0x160aa800485d3))) (q (q (w 0x50a18dc3cd0a71 0x108c00741438616 0x89e113800e867b 0x3a117c22f001d) (w 0x108400742318462 0xd1620b800e8683 0x3a1a4c41b001d 0x8cc007427184e2)) (q (w 0x1de03b800e8467 0x3a039c073001d 0x58c00741898312 0x59e0b3800e82c7) (w 0x3a0d6c1ad001d 0x6dc00741b18362 0x6560cc8194801f 0x5b20cbc199032d)))) (q (q (q (w 0x664213416d8332 0x1e60cc8078836f 0x82a03dc19900f5 0x119c1cb41998332) (w 0xac623382b08417 0x17ba1a7c0a903d1 0x8321acc2c90712 0x1b8a143c76f050e)) (q (w 0xa1c1aec29b048a 0xeac35a86cb03fa 0xb2c16485ef0712 0x1bc137858f04ba) (w 0x104c1a080f30b4e 0xe7c42440f3836a 0x1ce408082770b4e 0x5dc2c782cb013a))) (q (q (w 0x3cc2cf84b70472 0x6d41a084130b4a 0x53c20383ec83fb 0x7f406785a709fa) (w 0x169425b80f30b3e 0x27416683410826 0x62a079c58f036a 0x3cc18782cd080e)) (q (w 0x5941f540f38b1e 0x9c42cf416583ce 0x5b20fec6d90317 0x10141f581e583ca) (w 0x7941f242778966 0x117405141e587d6 0xdac3ab82ae8147 0x4e429d849b0aae))))) (q (q (q (q (w 0x1dbc1e28299049a 0x14a43dd856d0d6a 0xfaa126c4d50146 0x16a2143c341096e) (w 0x215a164c58f0522 0x167407980cf069e 0x51c187809d0592 0x2ac28740cf8b52)) (q (w 0xb2e3dd84d08593 0xcac2d185a90c2e 0xbf40a284410a86 0x135425884cd0e26) (w 0x9f42c7831302ae 0x3a21b0c5e70472 0x12dc07981e50826 0x2740da83610b1a))) (q (q (w 0x167413e8107059a 0xac05a850e81d3 0x174c12c8499047a 0x2d608381570cde) (w 0x12dc457814f0b59 0x167c1d8876086c3 0x79420985a504e6 0x6d4166809d096e)) (q (w 0xd962d480e904fa 0xd942c681450bcd 0x185c375437384fa 0x21dc0a186730882) (w 0x2d414d837305d6 0x3a42c783130b52 0x9f41b2858d02ae 0xd040b240b5835e)))) (q (q (q (w 0x59620f827681d3 0x9de0da833d1089 0x55c13a84fd0b3d 0x169413b81650b1a) (w 0xb3404e81b50012 0x10920b2c0b50b4e 0x246443682fd0082 0x9de03781570e8e)) (q (w 0x104c0d186790b49 0x79414d829904a2 0x9dc2c684b706c2 0x1bc3928741017a) (w 0x18c166809d036a 0xcf605a85a70b1e 0x169c2b787190315 0x10dc1ac4365816a))) (q (q (w 0x2d42d380d70b3e 0x2d42d383ab0816 0x2d42d38111078a 0x118c1b2811486b3) (w 0x2d42d380bf017a 0xd6408b43658ade 0xd1c1e283af06ca 0x169c1b786e90792)) (q (w 0x66219ec33d016a 0x51c0a4828704da 0x6d42c680f30296 0x17bc0b282cd013a) (w 0x1f1c47f40f3816a 0xbf403781a70346 0x4dc2c7831302ae 0x3cc05a85a7067a)))))) (q (q (q (q (q (w 0xf34052824c828f 0x150c26a88a10672 0x186c0fa803d0532 0x9c42cf86c10e72) (w 0x56c0ae8137021a 0xcf40a3858f03fa 0xf607980b50b4e 0x14fc15e83230da9)) (q (w 0x186c38c85070532 0x56c0ae80db01ae 0x51c01e811303fa 0x2d42d3858f01e6) (w 0x163a01ec1470316 0x1e2c20640db8ede 0x16941a484c10e6e 0x36c14d82990ca6))) (q (q (w 0x9c42cf873902de 0xf405f80bd0212 0xb340da833d028e 0x16a405a85a70b1e) (w 0x5b423f83ec807b 0x36e118822b03ca 0x3ce162833f0911 0x155c15789150db1)) (q (w 0x15620a3c53f0a76 0xabc05f84991206 0x51c258818d0322 0xec435a860105d6) (w 0xbf405a85a709aa 0x16a401e859d0b1e 0x37435f8190828f 0xabc2ab80c30a76)))) (q (q (q (w 0xbac26a80bf0166 0x8320a4c3b10d6a 0x51c0a486d9031a 0xec435a82eb05fa) (w 0x169c01e859d0b52 0x62a0a3c58f016a 0xa1c2c6815d0166 0x1674166809d036a)) (q (w 0x2d42d385a9007a 0x11ec0794149829e 0x79439580db08fa 0x5240ab858d096e) (w 0x11441548147029e 0x6d41d888770d6a 0x16a42c782cd013a 0x1cf401ec03d0b3a))) (q (q (w 0x9bc2cf40db8cee 0x51e01e81e881e7 0x10cc06783ed069d 0xde4166809d0df6) (w 0xf40ef85a90b1e 0x3ca067c0b50b4e 0x125c26540f3807a 0x99c1db83b503f2)) (q (w 0xc4c42c862504d6 0x16741f080df0b1e 0x2d42d38147019e 0x13b42ba83868293) (w 0x167406f858f0626 0xab405a85a7019e 0x1b8c0bd87b88297 0x59626a84410e2e))))) (q (q (q (q (w 0x59431587c702a5 0xab4155814b0d96 0x51c07983e10292 0x33c2ce858f007a) (w 0x3ce2c680b50b4e 0x18f20a3c03d04dd 0x167c1f085a5080e 0x77c07980e9028e)) (q (w 0x169c01e80cf0b3a 0x6d404e82cd016a 0x25c3cb409d8b1e 0x3a05ac04505c6) (w 0x72a067c22702c6 0xa042ed40e983be 0x9c433340f38012 0x744091809c828f))) (q (q (w 0x602091c18f0326 0xa6400080bf0c16 0x52e1b3849a8293 0x57a0a9c8a30be5) (w 0x8ec17e82550052 0x596297853b0532 0x8f442380410131 0x55c41486d10226)) (q (w 0xb92020c74700de 0x10d40df884f0ffa 0x1bc48c869309aa 0x2f4418416d8d1e) (w 0xfc021811282f7 0xf440b3873e807f 0x20c41a4167868a 0x60616c874e8107)))) (q (q (q (w 0x1b320c5c1bb0be5 0x22940d181dd00da 0x5dc0ab88f91126 0x3b40e78134831f) (w 0x69e1b7881681db 0x141a017c031005d 0x1824191825b1212 0x19740bb86ab1102)) (q (w 0x1a4c0d7827d04e6 0x15ec160849a8063 0x38434781ff0656 0x8e42588031020e) (w 0x1354139865d03ae 0x6bc1ea827d0d26 0x6d637d869281c3 0x110421a862b09a1))) (q (q (w 0x6d419585a309aa 0x75c25880e10d12 0x1974349803109aa 0x5743e5403184e6) (w 0x12541c383c70402 0xc404883b700ea 0x12c407086890a7e 0x197426a81d70472)) (q (w 0x1354197869304e6 0x412018c1af0d26 0x38610882c303f2 0xae016802b0db1) (w 0x1b6430d82990009 0x79614c83a6836b 0x10ec17e82090619 0x158416b41f98f66)))))))) (q (q (q (q (q (q (q (w 0x7e42b780010d4e 0x118a0fcc4350876 0x1dc410141fd865a 0x1af427883990d96) (w 0xf7a101c4d5079a 0x1292104c44302b6 0x89c246422b82ee 0x19a2113c3410896)) (q (w 0xf2126c6a507c2 0xf6009801d0032 0x7400c80130139 0xd9c13c87588033) (w 0x19ea00ec6b30932 0x7542c340318062 0xa1e045801884db 0xabe01586db0ce9))) (q (q (w 0x1602088c1f70221 0xa6c44e41f78796 0xb0630d86d903ca 0x2212161c0310bad) (w 0x100a166c2af06aa 0x18a2003c537000e 0xb9c269417982f2 0x65e10281968627)) (q (w 0x3e60f381c501f1 0xc84085852d02c1 0x1774172410b885e 0x65a070c0e1086a) (w 0x6bc2e8404d809a 0x9040538268832f 0x81611c8100838b 0x77627381dd09c5)))) (q (q (q (w 0x14fa120c1af0bb1 0x3f442042498492 0x4400b809c81fb 0x47c16640118036) (w 0x1ce200bc79b0df2 0x1e54235401b8e32 0x12dc0c042cd837a 0x10cc488849a8303)) (q (w 0x11ac0a781550592 0xbf40f284d90476 0xcbe13886688593 0xce636c88d10c35) (w 0x62050c2870141 0x8ce11980a106be 0x7341558453002d 0xcf60ce8890850f))) (q (q (w 0x22c2e783bb11bd 0xcfe00880ff06be 0x29422d82e10ed1 0x116410887d0868f) (w 0x9544698256869f 0xd963de80e686b3 0xf9a1b3c7f90b85 0xffc3064373868a)) (q (w 0xdee06585da86ef 0x19921c2c3bb1191 0xe56350869900d2 0x722125c29b0495) (w 0xb120e4c2e105ce 0x4dc1b342b5856a 0xd9e01682d685c3 0x20f21cbc25d0331))))) (q (q (q (q (w 0x6cc1c443998982 0xb8617085c28367 0xb5c1b380bf04ad 0xccc03f8362874f) (w 0x58c113848503d6 0xd0411882a50896 0x1f403b833483d7 0x8bc045813509c2)) (q (w 0xecc3b2884280fb 0x1edc3ba843d075e 0x1a8c35687c105be 0x138403b81c6844f) (w 0x22c03e839b0726 0x170c02a87a705de 0xd6c008836f0982 0x89c2f085fd0d5a))) (q (q (w 0x71e0a386910d62 0x6208bc8bd022d 0x6203ec7a700fa 0x1f41c9807f0fda) (w 0x44403ec1370b86 0xa6c29f80110462 0x186c14c86a3104e 0x1ac42f08691038e)) (q (w 0x89e3f7801880ff 0x1fc0e385e1022e 0x4dc11385c2822f 0x1fc2f08691022e) (w 0xa6c29f407f838e 0xd343e241178532 0x100c1e283338792 0x1c6408b4335840e)))) (q (q (q (w 0x2f403e833486b7 0x1a442f0807f017e 0x17f400881c70462 0x22c02a407d828e) (w 0x22a403fc0110252 0x664094c0ff0566 0x1c0c09b85fd0b86 0x1ab403e86b109f2)) (q (w 0x6ca0a3c5e10d22 0xacc00980db0f4e 0xdbc1d4833f01fe 0x4dc2e181990027) (w 0x1a4403e81470e4a 0xcd206dc5fd0bc2 0x170a0d9c0bd017e 0x199c1e483570026))) (q (q (w 0x1b340d241c78366 0x1a6c0ab85ca867f 0x1ac444486a306ee 0xd8c009866686c7) (w 0x71c09b81090b86 0x1a442fe80bd017e 0x51c03e85e101b6 0x1f602283048027)) (q (w 0xe24257804d1095 0x440e8404d839e 0x51e008839281b7 0x8720e3c0110541) (w 0x4418741d18022 0xa8600888f0843b 0xe2a15bc011056d 0x44114430f8022)))))) (q (q (q (q (q (w 0x4600881228453 0x602026c04d0269 0x1b0c00940cd819a 0xd8e1cf80128247) (w 0x73c48d82a111c5 0x1c6c2b582c700f2 0xe3424e860d0f4e 0xdbc2fe80ef0232)) (q (w 0x4c1b181230196 0x48e14c87b280f3 0x13041b783370c19 0x4c077807906c6) (w 0x1e613f80138bfa 0x19720e7c2710cc9 0x3fc02642a184e2 0x5cc07d81a4858f))) (q (q (w 0xd8e1ce801282e7 0xdde25f870f1045 0x44c05d87511019 0xdbc037837701aa) (w 0x9e41ad437786aa 0x8e430d88271112 0x24350887306b7 0x20d4006821c8717)) (q (w 0x20342fd838500aa 0x12fc1c580bb0302 0xe5210ec6af06de 0xddc10e800904ea) (w 0x69c06a8888843b 0x242ed84bf0106 0x8742f185df0e02 0x20e1b1801300f2)))) (q (q (q (w 0x342d480d10301 0x12fc0c585f3106a 0x36009808306c6 0x1a3c344846d0d25) (w 0x4c1408083001a 0x1eec1a582de801b 0x1c1c2de4083875e 0xbc01980d50e2a)) (q (w 0x1d1435486f3066e 0x1a542fb81410176 0x107c25f800901e6 0x34625a839d06de) (w 0x1a742f1846700d1 0x16ea0a0c079001a 0xbc01981370e2a 0x1d1435486f3066a))) (q (q (w 0x9e41ad80bb017a 0xdbc11c85d90bea 0x63a0c0c4b5073a 0x60447c829905b6) (w 0x107c23380d10282 0x34603c800d0026 0x51c06a809b1045 0x16cc3f2819b0226)) (q (w 0x96409b82970bda 0x55c03784670e4a 0x1c5438385b28137 0xcdc017803301aa) (w 0x1d1435486f30bda 0x174432f809b0176 0xdbc1ce84b504ea 0x13dc03c84bf0012))))) (q (q (q (q (w 0x3440068013083e 0x4c00684f70e0a 0x175c0348688805f 0x2413a868b0cba) (w 0xbc382841f08ce 0x1e4006801309ee 0xbe22e820c801b 0x3600982810019)) (q (w 0x36a009c0b70525 0x1dbc35840338242 0x1a141d8869080d3 0xcc428e4079801a) (w 0x1ab43428079027a 0x1ac414d8299001a 0x1354356885300d2 0x37c47a40798d62))) (q (q (w 0x1ad4198820c8137 0x7fc42f809b076a 0x1e435884d50bc2 0x1aea03cc00d0d0a) (w 0xdca04dc4d5041a 0x2de21983d1096e 0x19dc09880870065 0x22c2e7863301ea)) (q (w 0xec40f7403386be 0x1a4400686850d46 0x236c1a48282810f 0x2fc32340d18762) (w 0x119c1d880d101eb 0x178403c866707e2 0x9c2068c00d0d0a 0xec407a85e101e2)))) (q (q (q (w 0xfc42f0807908ce 0x21c068800d0d0a 0xcc00c40878d22 0xb8422882350752) (w 0x1e435883b110ee 0x21c06f86670566 0x1a4400686850bc2 0x16609b80588067)) (q (w 0x17f203cc2790c8d 0xcec02740338066 0x4043f8404f877a 0xaac17b8387064a) (w 0x21e11c86b5055a 0xf12068c26d1121 0x150c29480b10272 0xa6c1d886b5055a))) (q (q (w 0x9cc33386b10532 0x1a140348033020e 0x1982019c691001a 0x1a600480f301be) (w 0x186a058c27f0065 0xebc1d982e50246 0x1354413835505be 0x158400f40f18eea)) (q (w 0xebc3e281c90f6e 0x3c43ba835505be 0x340f88032803f 0x22c207ac8a301e3) (w 0x19ec004868b07c2 0xcc05880f5001a 0x1a8444c887281eb 0x2435087730012))))))) (q (q (q (q (q (q (w 0x3d400686830066 0x1e7c2ed40f58162 0x3d416182bb0012 0xcc1408033001a) (w 0x3d607a80330efa 0x21a090c73101e1 0xec4233866100d2 0x2407880f5049a)) (q (w 0x1ca2034c0b10066 0x95414c829b041a 0x1acc1c384990212 0xf84171887708ba) (w 0x24090824d00d2 0x3c41d880b10066 0xcc004868b00d3 0x241f0865c8013))) (q (q (w 0x2603480f10162 0x2600482750065 0xec4019876101e5 0x1c0400680090576) (w 0xcc14080330012 0x3400482c30162 0xf9c0f0844c8013 0x13041a283d10026)) (q (w 0xdbc12e84b70d4a 0x131c1d180bb0d3a 0x1bd40a7823904aa 0x43c381400d8012) (w 0x1d3c16786af0cea 0x1a7434984b70176 0x95400686870bc6 0xab444e400d8472)))) (q (q (q (w 0x176405b86e28067 0x1dbc00640698bb6 0x21e4518692801b 0x115427380b18d5e) (w 0x9a40fa8797008a 0xf5400680df10c2 0x95405e86f50052 0x2cc34440b78472)) (q (w 0x95437a8029001a 0x9a2006c0b70472 0x1c64231840300fa 0xd5400b82ad0a7e) (w 0x1abc03ec239050e 0x95405e80290ede 0x3437a815b0472 0x1a3c3b586928167))) (q (q (w 0x178a006c00d0166 0x3437a814f00d2 0x2ce3b585e280d3 0x3600685df00d2) (w 0x5c15782870065 0x4d404480da802f 0xd54136807c8067 0x95a034c0bd017e)) (q (w 0xd54034826d002e 0x2ba03ec2390d5e 0x15cc0f1408985e6 0xc015849b09be) (w 0xb0400b85790b46 0x22429f81c30656 0x95c26a81d70962 0x11420040178472))))) (q (q (q (q (w 0x1c642318269016f 0x3c629f85610806 0x75c00b80bf017a 0x1f425884d50532) (w 0xdd418740178472 0x19ec0a783eb070a 0xd1411c80af04ae 0x12dc34583d102ce)) (q (w 0x8bc162407d8be6 0x49c0a3808101e7 0x130427c801303c2 0xd1400484c706de) (w 0x4e25b83d102ce 0x47434984ed0255 0x2fc009867b10c2 0x1a242f9807d0176))) (q (q (w 0x97400b868f0d16 0x60c2074017852e 0x13fc14f85350382 0x15fc19080d70aa2) (w 0x228400d407d83b2 0xa640eb81170037 0x8040ec807d09aa 0x1f611c862f04ae)) (q (w 0x16415480f30b81 0x45c2018719023e 0x13e435784d503ae 0x1f405f80bd00d2) (w 0x2400b8297098e 0x6e00d853e80b3 0x81c134828b0275 0x70c00d87190a4e)))) (q (q (q (w 0x135414c81d7022e 0x1f405f86930962 0x8e400b80590d1e 0x116408b85e2802f) (w 0xf9c2988433071e 0xd54136814f02be 0x176c2ec83d1068a 0x126c1b485d480b3)) (q (w 0x14442bc80130182 0x13540eb85c7022e 0x16436c80bb0bc6 0x8e412e85d9096e) (w 0x177c15785db052e 0x11b42f140138bae 0x3400b85df0026 0x4e103801a801b))) (q (q (w 0xa1c22988830ead 0x1bd4014817d06aa 0x5e11c8255017a 0x1b0408d87190a41) (w 0x1944155828f075e 0x2f437a802909ba 0x1aba02cc23904aa 0x1643ab80698962)) (q (w 0x95401480bd002e 0x5e11c817d0dea 0x7c1aa828701a1 0xc7200fc23902fa) (w 0x1be435a86d507f2 0x170411782c50552 0x2344088813709f2 0x5f4263853f0a86)))))) (q (q (q (q (q (w 0x8e412b8017052e 0x1ac25540818012 0x20414c86ae8177 0xcca040c017003e) (w 0xa2433181090e32 0x20405f80bd0eae 0x1a400b823902fa 0x1f4200bc017003e)) (q (w 0x1d9a00fc2bd0b0a 0xa405e875703b6 0x1a611c86f504aa 0x73411c817d0671) (w 0xe9c415408188a6 0x9ec09d8853086a 0x1584088808109aa 0x7342a185290a7e))) (q (q (w 0x1ebc11c817d08a6 0x5fc11c817d0a7e 0x1f82040c453039a 0x734034808103aa) (w 0x5c347845302fa 0x57a00bc00d0472 0x1dd2034c6f50166 0x224403440818106)) (q (w 0x220c29f8531055e 0xcac04081cd06aa 0x7c44181cd0a86 0x177c2eb835508a6) (w 0x39a006c00d002e 0xec40898305007e 0x95411e86e108c6 0x1a3200bc51906aa)))) (q (q (q (w 0x1ba433a8137042e 0x15b400b80bd08c6 0x8342a386df09ea 0x14fc2a1832b0a0a) (w 0x4bc10b8476802f 0xd54176851b07b6 0x1bbc27f85670a92 0x95405e82530052)) (q (w 0x126c308836c803f 0xfe0af852d079e 0x126c10b86110aed 0xb441ed83d908ee) (w 0x19d41828043025e 0x2f401f801f00be 0x8ec12982550052 0x7e1aa801709ba))) (q (q (w 0xfe22b83b309dd 0x137401f88a3003d 0xd4c186401f802e 0x94c014850b0dde) (w 0x1122014c255017a 0xa402f867507b6 0xecc24984d504a6 0x4b40a6838f075e)) (q (w 0x7e1aa801f08b2 0x94c249874d065d 0x7e1aa801f11ca 0x196032802d0ce9) (w 0x1b7c434864505d9 0xa6408b820d0ad2 0x116422b832f09aa 0x1a61aa801f04da))))) (q (q (q (q (w 0x135436a814d0419 0x9b4034819d065e 0x340e78355003e 0xb9c02f8304803f) (w 0x2941d7802880d3 0x5c26e823b0eaa 0x1a42298883002a 0x26c448401786aa)) (q (w 0x544418017033a 0x7c0e7835508a6 0x341504015801a 0x3600686c5002a) (w 0x3400ac4c70331 0xdbc1c440178012 0x7c1d586fc803f 0x1a1a00fc70b05ba))) (q (q (w 0x342ff801f1146 0x5240424017802e 0x1bf41d780e10a3a 0x13541d081bf00ea) (w 0x19d41aa870b002e 0x5e006834f00de 0x2200fc7c50789 0x9441b04015802a)) (q (w 0x1e8404e81a305b2 0x1bc1bc851b0072 0xa639280bd00c6 0xa401cc7310d05) (w 0x2f413b869907a2 0x20e03187250e82 0x191a04dc2b31151 0x3fc0aa86830762)))) (q (q (q (w 0x83c03f87a501aa 0x20c09b85c10136 0x17ec00a825d0752 0x5c35086af09f2) (w 0x20e004800d098e 0xfc402683bb00a9 0xacc01c874101aa 0xe632686650bf6)) (q (w 0x13633281290bf5 0x1dcc1d882ff0039 0x4dc2e0804d0d06 0x193427c86af0072) (w 0x131c0418017068e 0x1a4c00bc009001a 0x13626383968073 0xea401440558012))) (q (q (w 0x9dc34483d10be6 0x4540318725017a 0xa632e868b00de 0x15ec186824f0295) (w 0x4f402e80d90132 0x9dc02a80290cf6 0x18c3928115017a 0xa603784d5037e)) (q (w 0x14940e381ed0a75 0xacc03f813b058a 0x13543a681e500bb 0xada041c5b90d1e) (w 0xa641528361070a 0xacc03f805d058a 0xa426a874d01fe 0x16e40b6868907a2))))))))) (q (q (q (q (q (q (q (q (w 0x15432e84c3006a 0x17634780090d16 0x158c28380b70345 0x7fc273854304a2) (w 0x17602e85f280ff 0x296108885d1165 0x1bc08980d50105 0x2fc05e807e8107)) (q (w 0x17433d81530106 0x19740b684c3006a 0x1d34345802900aa 0x1bc34784d5014a) (w 0x10c40fc40298012 0xb1c33d813d065a 0x9ec15483ab0be6 0x114c42187750cba))) (q (q (w 0x29401483f10c9a 0x1a3c01c84d509f2 0x34263806f002e 0xa62f180178012) (w 0xbb417e843506cd 0x15842b4854305ca 0x1f143dd83af0762 0x13541aa86e91022)) (q (w 0x1fcc15885d8806b 0xd5400487830b56 0xa1429d40398bbe 0x4e404d852503a2) (w 0xe400a85c70126 0x1d3427c803f006a 0xd3c263802909aa 0x177c004800d0bae)))) (q (q (q (w 0xb242a14015802e 0x1dd42ec87bb096e 0x220c01482d505be 0xfc41898453036e) (w 0x175c1aa834f002a 0x131c00680170bbe 0x39c04b400d8012 0xa6c00d40158006)) (q (w 0x92200bc61b0c5e 0x5d412d402983ca 0x42439c82670b96 0x8e413c8029017a) (w 0x5600a815e8053 0xe604281a90add 0xa202ac6d10131 0x88c36a402991ee))) (q (q (w 0xc0202ec20d0d6a 0x1fe38b813b06a2 0x1af428e837d0da9 0xba421882ff031a) (w 0x80a041c1e505c6 0xe424c81ff09d2 0xc3405f81fd00e2 0x10c417f80830ade)) (q (w 0xe619682e305d2 0x126c17c837f0605 0x15e4000802b004a 0x14dc36c82390582) (w 0x17fa038c61b022e 0x20e2e28687044e 0x14e09b835700a5 0x202c1b784c100a1))))) (q (q (q (q (w 0x1a4c34387b505e2 0x1a94041806b0126 0xc9c1814051801a 0x6240d54083822a) (w 0x1a4c35280890cd2 0x14400686a50692 0x1bc0318734810b 0x24e0ab817b0e8e)) (q (w 0x3404cc3ff0031 0x8e406f80788137 0x32400880b880f3 0x112c06a8371048e) (w 0x1cfc2da8647013a 0x64c0d1814f02aa 0xf4420981ab02de 0x461d8806f08ce))) (q (q (w 0x152059c0970c8d 0x24c05980dd0212 0x19a4008869d02ae 0x119c1d8860100f2) (w 0x3434986a500de 0xa8a008c051010a 0x1f5c268845f075e 0x66a028c4d50dd2)) (q (w 0x78a02ac1eb028e 0x1e62b885730616 0x1e400180bd002d 0x45c0e185790936) (w 0x5942cc876f0532 0x13540eb84b10472 0x166c0618110810b 0x12c402882070b32)))) (q (q (q (w 0x1dba049c4d503ae 0x134203ec10900fa 0xbfc18287bb063e 0x6c2d1810f008a) (w 0xaac191832b002e 0x1f404b86c10e72 0x12c40eb80850126 0x1354345866100fb)) (q (w 0x1f626a807c810b 0x5a009c1250025 0xf5c37d40178da2 0x1ce4022849b0606) (w 0x2f4084801b00f2 0x4ec0358017017e 0x14fc2d185250026 0x7fc195853b0386))) (q (q (w 0x8e404280990d12 0x19ec26a81d70962 0x34008846700fa 0x5e11385b28027) (w 0x6e32d85ed0176 0x1162cd87c509a1 0x4540218901002d 0x2f402284630806)) (q (w 0x1ba43eb801b017e 0x196c23385ed09aa 0x6c09b80168037 0x4c32d865d0bda) (w 0x440068467010a 0xa4049401384e2 0x1bc1ae8661002f 0x1bc1ae80168037)))))) (q (q (q (q (q (w 0x246417e805c802f 0x10e037835d02ae 0x196c02180990cbd 0x34233801b002e) (w 0x1a2200bc0130022 0x45405e82770132 0x1974014872500c6 0x3400b868b0cf6)) (q (w 0x4c008806f06ba 0x1e2443781a4802f 0x7fc02e401b89aa 0x119c037801b06ba) (w 0x34008825d0037 0xfa2009c013002e 0x58c22580570f3a 0x17c03f4017819e))) (q (q (w 0x2d41db87650a52 0x2cc19185070f42 0x2fc05e88f50e72 0x12c406f886103ae) (w 0xa626a8089015e 0x13c09f81ad0465 0x11442d982a901aa 0x21dc40586b50166)) (q (w 0x19742f683490762 0x3423380290cc2 0x9c400983790022 0xa401b801a8053) (w 0x4600680130022 0x133a009c06b00a5 0x7a00dc3390222 0x1ba400d80bd0806)))) (q (q (q (w 0xf341c8817d024a 0xbec3f1401b8472 0x954368879b0dbe 0x7e11c833906b2) (w 0x15400b82bf0065 0xfe41d580d502de 0x99c13282970b8a 0x2ec14281cd0ca2)) (q (w 0x5f419c835904aa 0x341a080110472 0x6407b808e802f 0x3c0398077013a) (w 0x3c0d88232801f 0x1b0439c82a902de 0x5c0d982f10212 0x3e00682310682))) (q (q (w 0x1d5c0ad866d0de9 0x2f408486c10556 0x6c1c8801f017e 0x5e11c817d079a) (w 0x4400b800f0d39 0xcbc2ff86930d0e 0x5e14c8058801f 0x80a00dc23910c5)) (q (w 0xf7424d801f86d6 0x25c32982c1079a 0x5f425884d50036 0x1b5c37d40298472) (w 0x804183834d0067 0xa438c810d0056 0x5f429f801b0222 0x5e00b84b10472))))) (q (q (q (q (w 0x80418383510065 0x1c64086813b0056 0x14fc01485290222 0x8e40be81e50a86) (w 0x7fc00d40298962 0x5f425880170052 0x1a400a40178472 0x1eec37d834d0882)) (q (w 0x8340fd85310d6a 0x6340f285430a7e 0x12dc20383e6802b 0xf2c1e6865f0682) (w 0x13540a780150146 0x118c1b28112802b 0x28c2a1853f03f6 0x6e0bd8257092e))) (q (q (w 0x135400d82710029 0x7940068467002e 0x560078011031a 0x141c35a82e70639) (w 0x23b200dc543041a 0xa61a686e90e2e 0x1b2c1be83af0391 0x1354014845d0daa)) (q (w 0x6c26a885e8053 0x2f405f802903fe 0x440078017002a 0x5c150800d08ce) (w 0x34007801108ce 0xb9c18d8400801f 0x14fc2b1850708c6 0x141c1738400802b)))) (q (q (q (w 0x542a140178ac6 0x142401c832e802b 0x2242007c011001e 0x96411d80fb11fa) (w 0x6e0aa82790f4a 0xcf444883f30859 0x5ec056825502a2 0x44c00d851b047a)) (q (w 0xb9c03781730c9a 0x6941fc86d48037 0x79412586cd041a 0x1bc0b9864d0036) (w 0x198c12a40298176 0x5e43de86cd092e 0xcc17a860a8067 0x54447e87a48067))) (q (q (w 0xcc0f28654806f 0x2ec014870d0782 0x193401b81130e4a 0x1ef2014c06f02e6) (w 0xce3058255092e 0xfd409d80950349 0xe942b2849b0a56 0x198c13c84a7102a)) (q (w 0x224422d823b051a 0xa40208725067a 0xdc32681730066 0x1c3418a806f0226) (w 0x1ff200dc01b0a02 0x116c1dc83090dae 0x83427984f10b06 0x6c14c84d50a86))))))) (q (q (q (q (q (q (w 0x5cc02080290066 0xdc03781130c9a 0x3c008800d08ce 0xe9c2a682188037) (w 0x20c1ab81790636 0x1ba411d83c90a36 0x1bc0b98741002a 0x19e419f40158c9a)) (q (w 0xce2b9849a8053 0x6941fc83f709de 0x30c00585490432 0xa426e823b05ce) (w 0x1bc05f80bd02e6 0x153c10c81788017 0x10042af856509f6 0x1c341e086630cde))) (q (q (w 0x4dc014823b0016 0x5cc05e80bf002a 0x1d1c00b400b80de 0x2fc03786790a86) (w 0x2c3494015817a 0x5cc00a81ff08ce 0xfe43e7400b80de 0x15942ab84930802)) (q (w 0x75448580c304a6 0x1e9410d81a30f92 0x2c0de8151048a 0x1bc0b9864d017e) (w 0x3c008800d0036 0xec401c86928017 0x3144868315003a 0x3c00582e30e1a)))) (q (q (q (w 0x3e2f1800b8022 0xc1c03a82d10595 0x461ab84d511aa 0x126c1ec84df05d9) (w 0x16c17c8403015a 0x1b4409c83570022 0x14a42d185d900a2 0xcac04c85370ad2)) (q (w 0x13540eb81170a86 0x8e4233800f03ca 0x9c42e886d90c36 0x2c00685db0baa) (w 0x1b6200ac00b0bae 0x174400a861b03b2 0x71200ac00b04e2 0x8c02d80c11142))) (q (q (w 0x168c02881390022 0x150c19585150a52 0x119c04c85d903fe 0x3c26a81d7002a) (w 0x176c2ea82710ba2 0x2c2eb800b001a 0x174425885e2802b 0x5400bc2710016)) (q (w 0x47c2c98214802b 0x50c003803b01c6 0x186c038815d0a7e 0x13540eb86d903ca) (w 0x143c0158806800f 0x120c328885b0fe2 0x75c11c83b110ee 0x119c00385d709aa))))) (q (q (q (q (w 0x2c00a800d0bc6 0x1b14258800b0d8a 0x17aa003c00b0bc6 0xc1c39c83f9069a) (w 0x9400ac0e50606 0x6e00180010056 0xf7424d801f0a0d 0x6c16083cd0722)) (q (w 0x79429d85430a2e 0x135441382390db2 0xac01180148037 0xc7436540038006) (w 0x2ac24d83f507ee 0x5611c84d5038a 0x5406080010005 0x209c0e185430a26))) (q (q (w 0xbf419482668003 0x2001c2390556 0x6c001853b0a2e 0x175c003800b104e) (w 0x1b1a000c00f0016 0x822000c0010016 0x12c43624015879a 0x600b80008037)) (q (w 0xbfc17482d30545 0x178c362843105c6 0x6c00580070002 0x1b92000c00b0bc6) (w 0x176a003c4d50266 0x4200bc00b0136 0x1664028813900da 0x23dc29d85430a4a)))) (q (q (q (w 0x412008c15705fa 0x17426a878910de 0x17640ab82fd0022 0x40068467002e) (w 0x200bc00b001e 0x175a00dc009009a 0x1ad200bc00b002e 0xb1c1d586cb005e)) (q (w 0x174428683f10b8e 0x5c000801b03fe 0x5e00585d5001e 0x5bc28683810b8d) (w 0x4040d085d1046e 0x175400b800f040a 0x27a007c0010016 0x1fc429d85b10a4a))) (q (q (w 0xec443b81ff078a 0x178c2eb801785d6 0x342338001001e 0x19c0c2401b8016) (w 0x8140d0823d00c2 0x6c0c881b906ba 0x2c00085e309aa 0xbac0ff85428037)) (q (w 0x1b40b9851c803b 0x7e17f82b9059a 0x7c0ab82fd0405 0xba417f856d003a) (w 0xae200ec2e30862 0x541ae800700da 0x10c417482ff003a 0x178c00d800785c6)))))) (q (q (q (q (q (w 0x119c0058001001e 0x7cc37d4001801a 0x242005c6d50dbe 0x1d32006c3b70c32) (w 0x1f4a007c1010926 0x5644788890fba 0x200dc27d0001 0xdbc250401d8ea6)) (q (w 0x5142fa401f873e 0x5400d40238036 0xeec01e401588a6 0x9644082a901da) (w 0x4077801b0d4a 0xa600085ff073e 0x15c16788d70dad 0x12dc08c874f0df6))) (q (q (w 0x22240a2802301aa 0x42fb80cb03fe 0x17cc00d88f7040a 0x41cf802908ce) (w 0x3bc012801a8047 0x236409c40258002 0x16643a78051059e 0x150c29d849d0a52)) (q (w 0x941bd81ff071a 0x6c47b8205020e 0x961b7800101de 0x220415481bb01d9) (w 0x9400080ef0036 0x119c012868b0057 0xa40008023073e 0x9600a85fa8047)))) (q (q (q (w 0x8c35280150d5d 0x8c01285f68053 0x5600a802a804b 0x4643a787790d15) (w 0x10e434a84b706f6 0x1a8400d8001020e 0xa401280ef002a 0x41cf80230002)) (q (w 0x1fac2b540158bda 0x12743a7803d059e 0x32c08c838d00ae 0xdbc000801501de) (w 0x7a00ac001073e 0xdbc2608337077e 0x400a801f873e 0x3bc19b803c8047))) (q (q (w 0x541b784c10bfe 0x42012c001073e 0x3ac06685f50872 0xfc400d8107003e) (w 0x81400a8001073e 0x6200fc01b004a 0x7c012c0ef066e 0xe7c00a836f0982)) (q (w 0x74011401f8002 0xe7c1b78025003e 0x7600a84c10002 0x17b200fc2ef0ad5) (w 0x7c00c401d803a 0x400e8015073e 0x1b6200ac00104e6 0x120c00286f50622))))) (q (q (q (q (w 0x41c3d683b10ca2 0x6c47b82390002 0x1633480150d0e 0x1400a80310001) (w 0xc6418b8306800b 0x67a00ec6fb088a 0xa9a00fc0a106be 0x7403681390dd2)) (q (w 0x150c28285290b22 0x6c000810703fe 0x20409c8034803b 0x41c2a1832b0a52) (w 0xc0f240238002 0x42001c001020e 0x4083801d028a 0x4600d88f7040a))) (q (q (w 0xd5433e82b10045 0xc008846d007e 0x6c10288f709aa 0x193a008c0150012) (w 0x98c1d6838700ea 0x14fc0da8403085e 0x21a41d880030906 0x8e43d6820511ee)) (q (w 0x401880110036 0x5a001c005002a 0x4083800710be 0x401884d50036) (w 0x1400a80030cb6 0x17942918034800f 0xbac1d88875007e 0x3c000810709aa)))) (q (q (q (w 0x12dc105801b0822 0x1400d84c70cbe 0x2401880070cb6 0x10e40008003002a) (w 0xe00d8005000e 0x600182730001 0x40f44003835e 0x99415586cc800b)) (q (w 0x3a425482370026 0x5dc1b7864b01a6 0x13f40e9814f02e6 0x1a4c000806f111a) (w 0x264352400788ce 0xc34385e3000e 0x1940784007800a 0x136c34984fd0426))) (q (q (w 0x8ac06b825f055a 0xfc42298819039a 0x65447340098d5e 0x8a404e82b50c66) (w 0xeec04580c70732 0x6427c85ff0c96 0x130412e836f098e 0xf4410585c50002)) (q (w 0x1c35780090d4a 0x178c26381e707aa 0x400280030d0e 0x1c1378668800f) (w 0x172434940078002 0x19a40f4824d0826 0xc2f1800704de 0x1e00380b10002)))))))) (q (q (q (q (q (q (w 0x1ac2004c001043d 0x1e00080070e7a 0x8b2007c00104dd 0x23406d40118982) (w 0x5ac0138135013a 0x3e407484a3028e 0xb7406a82370736 0xa5413582650756)) (q (w 0x34c003836f0d6a 0x40bb80c70c96 0x1c15682248027 0x2642ed40158002) (w 0x40d780150026 0x40d785d50b8e 0x1d941d785d6802f 0x1f4c429843d00ea))) (q (q (w 0x210c229888f04f6 0x4400c401b89aa 0x2c11f826701aa 0x187437e401d86de) (w 0x171c00e82ab0df6 0x176c26a834f007e 0x177c2eb80070036 0x40d785d5002e)) (q (w 0x6e0008290802f 0x5c0d780070bae 0x1cfa00bc0050002 0x10aa00ec00102d6) (w 0x8e135826702e2 0xca009c0150025 0x117c2cc85890afa 0x135412186d50d6a)))) (q (q (q (w 0x9840bb8171004b 0x454053810b04c6 0x9e000806f0e4a 0x22340b981d3088d) (w 0xa6037817709fa 0x114404e804b0685 0x31c00a83bb0daa 0x28433f8001000e)) (q (w 0x64045835f0c66 0xa42fb85bd046a 0xf540038027026e 0x1a2c00985f28057) (w 0x14cc16b40138cf6 0x1d74016871702c2 0x13f44468029012a 0x426a806f02ee))) (q (q (w 0x4e01580128053 0x5c413182610049 0x1c9408a80a70216 0xfc4037800707aa) (w 0x4fa012c0010026 0x1ec0238049077a 0x6400f84610116 0x17c42db8147046a)) (q (w 0x61c08381370132 0x41e88413003a 0x7404c867a803b 0x9a009c013004a) (w 0x88200ec6a10052 0x3f404e86fb0866 0x17ec06380190776 0x13041e8836f000e))))) (q (q (q (q (w 0x4c341801d0002 0x1f8a009c00707aa 0x1dbc3e283cb0ae2 0x1ad436f800b0de2) (w 0x19d416780150f36 0x13540df846703ce 0x4003801300de 0x9ec0fb83fc8017)) (q (w 0x5dc27e8453029e 0x1a2a00ec00103ce 0x1c009801d0016 0x140098467036e) (w 0x12043e2400b802e 0x1dbc36e82250206 0xd5438583a10002 0x13540df80a50486))) (q (q (w 0x11a43fe401d80de 0x1ad41d584a71026 0x45408582630daa 0x13540df82430e4a) (w 0x8a00fc00100de 0x5400880d503ba 0x1c26a85f30032 0x7c09d852906de)) (q (w 0xf541b784c1003a 0x561f880070026 0xfc400a801d0cf5 0x1c0f3820b0016) (w 0x400b80050026 0xc5c38b875c8017 0x135437d81dd0f2a 0xf5403782430027)))) (q (q (q (w 0x5600380df11ea 0x1bdc43483550c0d 0x1bc1058115037e 0x135447a8015001a) (w 0x2c06f800503ce 0x2e0008007002e 0x16fa006c7650045 0x2c0cb40158002)) (q (w 0x4a00bc00f0002 0x1bc12186dd075e 0x4e00383d50002 0x51c21981690e3d) (w 0xeec11482c50df6 0x16cc2f680190116 0x4c233820b09f2 0x1432d81e70c96))) (q (q (w 0x2c00380170cba 0xa4400340138002 0x2c32e80130002 0x1e000873d001e) (w 0x2e00081af0ba9 0x72a009c0010c95 0x406940178002 0x7e000829c803b)) (q (w 0x31a011c00103bd 0x405440258002 0xa60008912804f 0x40a015c0010fed) (w 0x4120402d8002 0x5e0a780168003 0x70420781770dd5 0x13c41868555003e)))))) (q (q (w 0x185c01484410dbe 0x1dbc37d81dd0e86 0x1c000802b09aa 0x9c00a8007004e) (w 0x13f2000c007000a 0x3f434584a9002e 0x181434540158732 0x3542a88011003e)) (q (w 0x274010864909f6 0xa4016879b002a 0x13543b781dd0376 0x4c01286930032) (w 0x175c1b78023003a 0x1400085f30006 0xc0010012 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761366),(1,153),(2,40),(3,229),(4,786486),(5,14362001432),(6,1000282755451562970584816361494),(7,183),(13,8389402711),(19,1026874047126118425),(67,8322424919),(172,55530907574277),(238,8389607469),(289,8389255176),(353,14362083352),(496,463918594066292761),(694,222657145061452),(713,68726255362056),(803,4132530091355816509444),(1146,6107619350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2652047 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (w 0x2c33d80270009 0x1a92000c0070002 0x2e00185e307c2 0x191a007c00f0cd1) (w 0xec434e838302b2 0x2c1f8800701be 0x1400780030bc6 0x21c000801b0002)) (q (w 0xe000801b0002 0x774006400b8d26 0x1bc12185930ada 0xb0c06f88f5000a) (w 0x2c26a800106f2 0x2400380030d12 0x6 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h33 h36 h44 h52 h53 h58 h59 h63 h64 h78 h80 h92 h96 h100 h106 h110 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u109 := (R u110 (R u106 (R u78 Z2362 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2368 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2373 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2374 78) 106) 110)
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
  have good : Claims4 f s2652047 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1156 85),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3981⟩,⟨(R (R Z296 u69 69) u102 102),(R u96 (R u92 Z1439 92) 96),Z2902,Z4128⟩,⟨Z558,(R (R (R u36 Z1840 36) u44 44) u164 164),Z3321,Z558⟩,⟨Z957,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3752,Z957⟩⟩,⟨⟨Z35,Z1218,Z2686,Z4006⟩,⟨(R Z404 u80 80),(R u96 (R u78 Z1529 78) 96),(R u121 Z2933 121),Z4150⟩,⟨(R u78 Z647 78),(R u37 Z1961 37),Z3445,(R u78 Z647 78)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u106 Z2265 106),Z3824,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1251 57),Z2770,Z4031⟩,⟨(R (R Z481 u14 14) u42 42),(R u96 (R u92 Z1643 92) 96),(R u121 Z3039 121),(R (R Z481 u14 14) u42 42)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z2000 101),Z3522,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1050 21),Z2444,Z3914,(R u21 Z1050 21)⟩⟩,⟨⟨(R u36 Z151 36),Z1355,Z2838,Z4058⟩,⟨Z528,(R u36 Z1771 36),Z3167,Z528⟩,⟨Z908,(R (R (R Z2058 u100 100) u102 102) u112 112),Z3635,Z908⟩,⟨(R u85 Z1107 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3937,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1170 85),Z2642,Z3985⟩,⟨Z334,(R u21 Z1452 21),Z2909,(R Z4133 u112 112)⟩,⟨Z566,(R u37 Z1875 37),Z3326,Z566⟩,⟨Z971,Z2201,Z3767,Z971⟩⟩,⟨⟨(R u1 Z43 1),(R u96 Z1222 96),(R Z2699 u100 100),Z4012⟩,⟨(R u1 Z411 1),Z1553,(R u121 Z2938 121),Z4157⟩,⟨Z764,(R u37 Z1972 37),Z3473,Z764⟩,⟨(R u92 Z1020 92),(R (R Z2299 u46 46) u173 173),Z3868,(R u92 Z1020 92)⟩⟩,⟨⟨(R u65 Z117 65),Z1282,(R Z2778 u53 53),Z4040⟩,⟨(R u106 (R u78 Z492 78) 106),(R u101 (R u65 Z1698 65) 101),(R u92 Z3087 92),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z2017 36),Z3546,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1064 85),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3920,(R u85 Z1064 85)⟩⟩,⟨⟨Z158,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2862,(R Z4063 u126 126)⟩,⟨Z539,Z1782,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z539⟩,⟨Z927,(R u57 Z2080 57),Z3645,Z927⟩,⟨(R u85 Z1112 85),Z2590,(R Z3963 u15 15),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1189,Z2646,Z3997⟩,⟨(R Z349 u69 69),(R u85 Z1490 85),(R u57 Z2924 57),(R Z4138 u112 112)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1896 101),Z3415,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z981,Z2217,Z3810,Z981⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1226 96),(R u101 (R u85 Z2746 85) 101),Z4018⟩,⟨(R u65 Z434 65),(R u96 Z1582 96),(R u121 Z2945 121),(R Z4165 u126 126)⟩,⟨(R Z773 u80 80),(R u101 Z1986 101),Z3491,(R Z773 u80 80)⟩,⟨(R u92 Z1029 92),(R u63 Z2388 63),Z3901,(R u92 Z1029 92)⟩⟩,⟨⟨(R u65 Z128 65),Z1305,Z2806,Z4045⟩,⟨(R u106 (R u78 Z503 78) 106),(R u36 Z1724 36),Z3099,(R u106 (R u78 Z503 78) 106)⟩,⟨Z894,(R u36 Z2024 36),Z3598,Z894⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2516 121),Z3924,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z172,(R u96 (R u92 Z1425 92) 96),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4090⟩,⟨Z547,Z1809,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z547⟩,⟨Z941,(R u121 (R u106 Z2100 106) 121),Z3666,Z941⟩,⟨(R u21 Z1131 21),Z2594,(R Z3971 u15 15),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1206 u32 32),Z2678,Z4001⟩,⟨Z380,Z1507,(R u57 Z2928 57),Z4144⟩,⟨(R Z613 u80 80),(R u37 Z1911 37),Z3425,(R Z613 u80 80)⟩,⟨Z989,Z2221,Z3820,Z989⟩⟩,⟨⟨Z88,(R u57 Z1239 57),Z2766,Z4026⟩,⟨Z455,Z1596,(R u121 Z2981 121),Z455⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u101 Z1996 101),Z3505,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1044 21),(R Z2404 u15 15),(R Z3909 u112 112),(R u21 Z1044 21)⟩⟩,⟨⟨Z146,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u63 Z2815 63),Z4052⟩,⟨Z516,(R u106 Z1758 106),(R u57 Z3112 57),Z516⟩,⟨Z899,(R u36 Z2030 36),Z3611,Z899⟩,⟨(R u21 Z1081 21),Z2551,Z3932,(R u21 Z1081 21)⟩⟩,⟨⟨(R Z190 u100 100),(R u96 (R u92 Z1432 92) 96),Z2889,(R Z4100 u126 126)⟩,⟨Z554,(R Z1814 u100 100),(R (R (R Z3311 u112 112) u126 126) u127 127),Z554⟩,⟨Z946,Z2170,Z3697,Z946⟩,⟨(R u21 Z1142 21),Z2613,(R Z3976 u15 15),(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1166 85),Z2630,Z3982⟩,⟨Z300,(R u92 Z1444 92),Z2906,Z4129⟩,⟨Z559,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3322,Z559⟩,⟨Z959,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3755,Z959⟩⟩,⟨⟨(R u1 Z37 1),(R u96 Z1219 96),Z2691,Z4008⟩,⟨(R Z405 u80 80),(R u96 (R u78 Z1538 78) 96),(R u121 Z2935 121),Z4151⟩,⟨(R u78 Z650 78),(R u37 Z1969 37),Z3469,(R u78 Z650 78)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R Z2274 u100 100) u112 112),Z3825,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1268 121),Z2771,(R Z4032 u126 126)⟩,⟨(R (R Z484 u14 14) u42 42),(R u96 (R u92 Z1650 92) 96),(R u121 Z3040 121),(R (R Z484 u14 14) u42 42)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2009,Z3524,(R u21 (R u1 Z847 1) 21)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3915,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨Z155,Z1358,Z2839,Z4060⟩,⟨Z532,(R u36 Z1773 36),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z532⟩,⟨Z922,(R (R (R Z2059 u100 100) u102 102) u112 112),Z3639,Z922⟩,⟨(R u85 Z1108 85),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3938 u126 126),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1171 85),Z2643,Z3986⟩,⟨Z335,(R u21 Z1455 21),Z2910,(R Z4134 u112 112)⟩,⟨Z567,(R u37 Z1879 37),Z3327,Z567⟩,⟨Z972,Z2205,Z3769,Z972⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1223 96),(R u101 (R u85 Z2736 85) 101),(R Z4013 u126 126)⟩,⟨(R u1 Z415 1),(R u63 Z1566 63),(R u121 Z2939 121),(R Z4159 u126 126)⟩,⟨Z768,(R u37 Z1974 37),Z3475,Z768⟩,⟨Z1022,Z2382,Z3895,Z1022⟩⟩,⟨⟨(R u65 Z118 65),Z1288,Z2792,(R Z4041 u112 112)⟩,⟨(R u106 (R u78 Z498 78) 106),(R u101 (R u65 Z1703 65) 101),(R u92 Z3093 92),(R u106 (R u78 Z498 78) 106)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2019,Z3548,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1068 85),Z2488,Z3921,(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2863,Z4084⟩,⟨Z542,Z1785,(R u63 Z3227 63),Z542⟩,⟨Z929,(R u57 Z2083 57),Z3661,Z929⟩,⟨Z1128,Z2591,(R Z3964 u15 15),Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1195,Z2674,Z3998⟩,⟨Z353,(R u85 Z1493 85),(R u57 Z2925 57),(R (R Z4139 u112 112) u126 126)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),Z3417,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z982,Z2218,Z3811,Z982⟩⟩,⟨⟨(R u65 Z68 65),Z1227,Z2753,Z4021⟩,⟨(R u65 Z443 65),(R u96 Z1585 96),(R u121 Z2974 121),(R u65 Z443 65)⟩,⟨(R Z774 u80 80),(R u101 Z1987 101),Z3495,(R Z774 u80 80)⟩,⟨(R u92 Z1033 92),(R u63 Z2390 63),Z3902,(R u92 Z1033 92)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u63 Z2811 63),Z4046⟩,⟨(R u106 (R u78 Z504 78) 106),(R u36 Z1725 36),Z3105,(R u106 (R u78 Z504 78) 106)⟩,⟨Z896,Z2025,Z3603,Z896⟩,⟨(R u21 Z1077 21),Z2537,Z3927,(R u21 Z1077 21)⟩⟩,⟨⟨Z173,(R u96 (R u92 Z1426 92) 96),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4094⟩,⟨Z548,Z1810,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z548⟩,⟨Z943,(R u121 Z2106 121),Z3668,Z943⟩,⟨(R u21 Z1133 21),Z2606,(R (R Z3972 u15 15) u112 112),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1213 96),Z2680,Z4002⟩,⟨(R Z400 u80 80),Z1518,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4145⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1958,Z3427,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z990,Z2222,Z3821,Z990⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1242 57),Z2767,Z4027⟩,⟨Z459,(R u96 (R u92 Z1633 92) 96),(R u121 (R u106 Z2982 106) 121),Z459⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1997 101),Z3517,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1045 21),Z2426,Z3910,(R u21 Z1045 21)⟩⟩,⟨⟨(R u36 Z148 36),Z1339,(R u63 Z2823 63),Z4055⟩,⟨Z520,(R (R Z1761 u100 100) u102 102),(R u63 (R u57 Z3117 57) 63),Z520⟩,⟨Z901,Z2031,Z3612,Z901⟩,⟨(R u21 Z1083 21),Z2560,Z3933,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z191 u100 100),(R u96 (R u92 Z1433 92) 96),Z2896,(R Z4124 u112 112)⟩,⟨Z555,(R u36 Z1819 36),Z3317,Z555⟩,⟨Z953,Z2181,Z3701,Z953⟩,⟨(R u21 Z1143 21),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3977 u15 15),(R u21 Z1143 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1167 85),Z2639,Z3983⟩,⟨Z331,Z1447,Z2907,Z4130⟩,⟨Z562,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3323,Z562⟩,⟨Z962,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3756,Z962⟩⟩,⟨⟨(R u1 Z38 1),Z1220,(R Z2697 u100 100),Z4009⟩,⟨Z406,(R u96 (R u78 Z1540 78) 96),(R u121 Z2936 121),(R Z4152 u126 126)⟩,⟨(R u110 (R u78 Z706 78) 110),(R u37 Z1970 37),Z3470,(R u110 (R u78 Z706 78) 110)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z2287 37),Z3854,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1271 121),(R Z2776 u53 53),Z4034⟩,⟨(R u106 Z489 106),(R u96 (R Z1656 u80 80) 96),(R u121 Z3041 121),(R u106 Z489 106)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2011,Z3525,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1060 85),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R Z3916 u126 126),(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 Z156 36),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2856 u127 127),Z4061⟩,⟨(R Z534 u15 15),(R u36 Z1774 36),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z534 u15 15)⟩,⟨Z924,(R (R (R Z2063 u100 100) u102 102) u112 112),Z3641,Z924⟩,⟨(R u85 Z1109 85),Z2588,(R Z3961 u15 15),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1180,Z2644,Z3990⟩,⟨Z343,(R u21 Z1456 21),Z2911,(R Z4136 u112 112)⟩,⟨Z570,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3328,Z570⟩,⟨Z979,Z2206,Z3773,Z979⟩⟩,⟨⟨(R u1 Z45 1),Z1224,(R u101 (R u85 Z2742 85) 101),(R Z4014 u126 126)⟩,⟨(R u1 Z421 1),(R u63 Z1571 63),(R u121 Z2943 121),Z4162⟩,⟨(R Z771 u80 80),(R Z1983 u167 167),Z3488,(R Z771 u80 80)⟩,⟨(R u92 Z1023 92),Z2383,Z3899,(R u92 Z1023 92)⟩⟩,⟨⟨(R u65 Z126 65),Z1293,(R (R Z2803 u102 102) u126 126),Z4042⟩,⟨(R u106 Z500 106),(R u101 (R u65 Z1704 65) 101),(R u92 Z3096 92),(R u106 Z500 106)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z2022 36),Z3550,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1069 85),(R u57 Z2490 57),Z3922,(R u85 Z1069 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1393,Z2869,(R Z4086 u112 112)⟩,⟨Z543,(R Z1791 u33 33),(R u63 Z3231 63),Z543⟩,⟨Z930,(R (R Z2086 u33 33) u42 42),Z3663,Z930⟩,⟨Z1129,Z2592,(R Z3965 u15 15),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1201,Z2675,(R Z3999 u112 112)⟩,⟨Z373,Z1496,(R u57 Z2926 57),Z4141⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1906 37),Z3418,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z983,Z2219,Z3816,Z983⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1228 96),Z2764,Z4024⟩,⟨(R u65 Z446 65),(R u96 Z1587 96),(R u121 (R u106 Z2975 106) 121),(R u65 Z446 65)⟩,⟨(R Z775 u80 80),(R u101 Z1988 101),Z3500,(R Z775 u80 80)⟩,⟨(R u92 Z1035 92),(R u63 Z2394 63),Z3905,(R u92 Z1035 92)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2813,Z4047⟩,⟨Z512,(R u36 Z1728 36),(R u63 (R u57 Z3106 57) 63),Z512⟩,⟨Z897,(R u36 Z2028 36),Z3604,Z897⟩,⟨(R u21 Z1078 21),Z2541,Z3930,(R u21 Z1078 21)⟩⟩,⟨⟨Z178,(R u96 (R u92 Z1427 92) 96),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4096⟩,⟨Z550,Z1811,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z550⟩,⟨Z944,(R u110 (R u106 Z2154 106) 110),Z3670,Z944⟩,⟨(R u21 Z1140 21),Z2607,(R Z3973 u15 15),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1216 96),Z2682,Z4003⟩,⟨(R Z401 u80 80),(R (R Z1521 u14 14) u32 32),(R u121 Z2930 121),(R Z4146 u126 126)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1959 37),Z3428,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z992,(R u106 Z2252 106),Z3822,Z992⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1245 57),Z2768,Z4029⟩,⟨Z462,(R u96 (R u92 Z1637 92) 96),(R u121 Z3027 121),Z462⟩,⟨Z830,(R u101 Z1998 101),Z3519,Z830⟩,⟨(R u21 Z1046 21),(R (R (R Z2429 u109 109) u112 112) u127 127),Z3911,(R u21 Z1046 21)⟩⟩,⟨⟨Z149,Z1341,(R u63 Z2824 63),(R Z4056 u112 112)⟩,⟨Z521,Z1765,(R u63 (R u57 Z3118 57) 63),Z521⟩,⟨Z903,Z2035,Z3613,Z903⟩,⟨(R u21 Z1085 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3935,(R u21 Z1085 21)⟩⟩,⟨⟨(R u78 Z284 78),(R u96 (R u92 Z1437 92) 96),Z2897,Z4125⟩,⟨Z556,(R u36 Z1831 36),Z3318,Z556⟩,⟨Z954,Z2183,Z3703,Z954⟩,⟨(R u21 Z1144 21),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3978 u15 15),(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1168 85),Z2641,Z3984⟩,⟨Z332,(R u21 Z1449 21),Z2908,(R Z4131 u126 126)⟩,⟨Z565,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3325,Z565⟩,⟨Z969,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3765,Z969⟩⟩,⟨⟨(R u1 Z39 1),Z1221,(R Z2698 u100 100),Z4010⟩,⟨(R u1 Z408 1),(R u78 Z1543 78),(R u121 Z2937 121),Z4155⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 Z1971 37),Z3472,(R (R u78 Z718 78) u80 80)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z2291 37),Z3866,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1277 121),(R Z2777 u53 53),Z4037⟩,⟨(R u78 Z491 78),(R u101 (R u65 Z1692 65) 101),Z3052,(R u78 Z491 78)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2016 36),Z3545,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1062 85),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3919 u15 15),(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2859,Z4062⟩,⟨(R Z538 u15 15),(R u36 Z1775 36),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),(R Z538 u15 15)⟩,⟨Z925,(R u57 Z2076 57),Z3644,Z925⟩,⟨(R u85 Z1111 85),Z2589,(R Z3962 u15 15),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1182,Z2645,Z3992⟩,⟨Z346,(R Z1470 u157 157),(R u57 Z2923 57),(R Z4137 u112 112)⟩,⟨Z576,(R u101 Z1894 101),Z3412,Z576⟩,⟨Z980,Z2213,Z3774,Z980⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1225 96),(R u101 (R u85 Z2745 85) 101),Z4017⟩,⟨(R Z429 u137 137),(R (R Z1574 u15 15) u32 32),(R u121 Z2944 121),(R Z4163 u126 126)⟩,⟨(R Z772 u80 80),(R u101 Z1985 101),Z3489,(R Z772 u80 80)⟩,⟨(R u92 Z1026 92),(R u63 Z2385 63),Z3900,(R u92 Z1026 92)⟩⟩,⟨⟨(R u65 Z127 65),Z1296,(R (R Z2804 u102 102) u126 126),Z4043⟩,⟨(R u106 Z501 106),Z1712,(R u92 Z3098 92),(R u106 Z501 106)⟩,⟨Z883,(R u36 Z2023 36),Z3551,Z883⟩,⟨(R u85 Z1073 85),(R (R Z2511 u33 33) u53 53),Z3923,(R u85 Z1073 85)⟩⟩,⟨⟨(R u36 Z161 36),(R u96 (R u92 Z1421 92) 96),Z2875,Z4088⟩,⟨Z545,Z1808,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z545⟩,⟨Z936,(R u121 (R u106 Z2093 106) 121),Z3665,Z936⟩,⟨(R u21 Z1130 21),Z2593,(R Z3968 u15 15),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1203 u32 32),Z2677,(R Z4000 u112 112)⟩,⟨(R Z378 u136 136),Z1500,(R u57 Z2927 57),Z4143⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 Z1908 37),Z3424,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z985,Z2220,Z3817,Z985⟩⟩,⟨⟨(R u65 Z71 65),Z1235,Z2765,(R Z4025 u112 112)⟩,⟨(R u65 Z449 65),Z1591,(R u121 (R u106 Z2980 106) 121),(R u65 Z449 65)⟩,⟨Z795,(R u101 Z1995 101),Z3501,Z795⟩,⟨Z1038,(R u63 Z2399 63),Z3908,Z1038⟩⟩,⟨⟨Z141,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u63 Z2814 63),(R Z4048 u126 126)⟩,⟨Z515,(R (R Z1737 u33 33) u42 42),(R u57 Z3111 57),Z515⟩,⟨Z898,(R u36 Z2029 36),Z3608,Z898⟩,⟨(R u21 Z1080 21),Z2547,(R Z3931 u112 112),(R u21 Z1080 21)⟩⟩,⟨⟨Z179,(R u96 (R u92 Z1431 92) 96),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4098⟩,⟨Z551,(R Z1813 u100 100),(R u96 Z3308 96),Z551⟩,⟨Z945,(R u106 Z2167 106),Z3689,Z945⟩,⟨(R u21 Z1141 21),Z2610,(R Z3974 u15 15),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1217 96),Z2684,Z4004⟩,⟨(R Z403 u80 80),(R (R Z1524 u14 14) u32 32),(R u121 Z2932 121),Z4149⟩,⟨(R u78 Z645 78),(R u37 Z1960 37),Z3443,(R u78 Z645 78)⟩,⟨Z995,(R u106 Z2253 106),Z3823,Z995⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1248 57),Z2769,Z4030⟩,⟨Z473,(R u96 (R u92 Z1639 92) 96),(R u121 Z3028 121),Z473⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1999 101),Z3521,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1049 21),(R (R (R Z2432 u109 109) u112 112) u127 127),Z3913,(R u21 Z1049 21)⟩⟩,⟨⟨(R u36 Z150 36),Z1353,(R Z2829 u53 53),Z4057⟩,⟨Z522,(R u36 Z1770 36),(R (R (R Z3155 u109 109) u126 126) u127 127),Z522⟩,⟨Z906,Z2047,Z3632,Z906⟩,⟨(R u85 Z1103 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3936,(R u85 Z1103 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u96 (R u92 Z1438 92) 96),Z2898,Z4126⟩,⟨Z557,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3319,Z557⟩,⟨Z956,Z2185,Z3706,Z956⟩,⟨(R Z1154 u151 151),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z3979 u15 15) u126 126),(R Z1154 u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
