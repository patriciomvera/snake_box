import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2752834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138555109113976) (lf 57349) (lf 57349)) (lf 97318524493969) (lf 193520556818512) (lf 3211591)) (node (lf 9961593105863934074886) (lf 68723570745373) (lf 68726792429645) (lf 3375473)) (node (lf 720662262378037388) (lf 1695939) (lf 17249018041) (lf 138548666662936)) (node (lf 101716705222823) (lf 188022797295698) (lf 3547567) (lf 136350717116456))) (node (node (lf 2483200005) (lf 33538661720085) (lf 1603340847750348836) (lf 3391829)) (node (lf 15944596496389) (lf 2621500) (lf 110621361574202983892762670) (lf 3506553)) (node (lf 1368227) (lf 1062963875027648652) (lf 2072701) (lf 139648446742556)) (node (lf 1925293) (lf 1007707) (lf 3359007) (lf 15033983072))) (node (node (lf 4765048839) (lf 2539570) (lf 131407143526567) (lf 3318163)) (node (lf 702645114753925252) (lf 125907840311429) (lf 202317387923504) (lf 3506559)) (node (lf 99517145063557) (lf 16040845519) (lf 210015244730462) (lf 11275624488)) (node (lf 15906250925) (lf 8389304349) (lf 3457321) (lf 123159664394326))) (node (node (lf 79790579942186610048679940) (lf 12819341499) (lf 136355080077480) (lf 3506533)) (node (lf 12416458905) (lf 5436399685) (lf 1728691) (lf 139647641436176)) (node (lf 88859811084653856798556166) (lf 123159329751244) (lf 141304291885280) (lf 1925283)) (node (lf 11745419407) (lf 69825364451359) (lf 3408183) (lf 15301697636)))) (node (node (node (lf 1204357) (lf 1466419) (lf 1859683) (lf 3424585)) (node (lf 7674566190327676371080) (lf 139100906021021) (lf 130307497500845) (lf 3482023)) (node (lf 157232243359758) (lf 1053962173398220994) (lf 8523849851) (lf 92369446043676)) (node (lf 8560118009301034123428) (lf 14430134471) (lf 3326223) (lf 12080283700))) (node (node (lf 11074084997) (lf 1387141674136010772) (lf 1044961022799544484) (lf 3539285)) (node (lf 46732801155093) (lf 1614019) (lf 140203773255855) (lf 3375485)) (node (lf 29140078370853) (lf 7449747535) (lf 141304224768237) (lf 12080021534)) (node (lf 1532067) (lf 8389402715) (lf 3178789) (lf 16644595832))) (node (node (lf 10134610055) (lf 101716973658265) (lf 9076870068535266394278) (lf 3440993)) (node (lf 117657945956498) (lf 6912860231) (lf 811091) (lf 10939924496)) (node (lf 125906229436549) (lf 663631) (lf 141304358887647) (lf 688163)) (node (lf 15906349229) (lf 1826911) (lf 3195179) (lf 15772336214))) (node (node (lf 92918464454789) (lf 12550824091) (lf 876643) (lf 3424615)) (node (lf 50029859676187) (lf 180325276237892) (lf 16712130775) (lf 10939990040)) (node (lf 127005338427527) (lf 6107619411) (lf 3187075) (lf 16912769148)) (node (lf 16040452239) (lf 69825364353055) (lf 3522871) (lf 139653278580836)))) (node (node (node (lf 1335431) (lf 483379) (lf 8634112179769926238370) (lf 3162443)) (node (lf 1204243) (lf 139100905906333) (lf 1957999) (lf 3391859)) (node (lf 123705863938201) (lf 630853) (lf 8523833403) (lf 117658213859356)) (node (lf 8560118009301034107016) (lf 16711950551) (lf 3277077) (lf 126455917625396))) (node (node (lf 11074183301) (lf 101716973625493) (lf 61029808365607) (lf 3473751)) (node (lf 83417800140907063963435012) (lf 1613893) (lf 7449976913) (lf 3473789)) (node (lf 55528088969221) (lf 5302181903) (lf 1153060609606910140) (lf 15033171998)) (node (lf 3288703013) (lf 6510256205) (lf 3326245) (lf 15033172052))) (node (node (lf 1677795335) (lf 101716906541208) (lf 9076870067985174806694) (lf 3539297)) (node (lf 153933305774088) (lf 6912794631) (lf 2056439) (lf 9664364560)) (node (lf 1368103) (lf 5436448785) (lf 9445881521099733975230) (lf 15033172003)) (node (lf 3288719399) (lf 53332690001999) (lf 3326251) (lf 125359358771296))) (node (node (lf 756688309476966532) (lf 4094124061) (lf 1925347) (lf 3178861)) (node (lf 120409073885339) (lf 180325276221448) (lf 2039929) (lf 10201235480)) (node (lf 26940786663461) (lf 14698569875) (lf 3260675) (lf 13087604776)) (node (lf 401455) (lf 140202833862875) (lf 3350935) (lf 138553901154406)))) (node (node (node (lf 873787397950718084) (lf 12550824083) (lf 1603340847750594628) (lf 3293515)) (node (lf 15944596496403) (lf 17047216314) (lf 8523735119) (lf 3408249)) (node (lf 319523) (lf 15906513101) (lf 17114816731) (lf 10469859356)) (node (lf 10994736881380318609442) (lf 15034138776) (lf 3473689) (lf 138550545711156))) (node (node (lf 1006706695) (lf 828761849185206420) (lf 1612345298024710182) (lf 3277149)) (node (lf 86321931657349) (lf 5704818693) (lf 202317522370608) (lf 3383707)) (node (lf 88255274378863047984037892) (lf 14027448519) (lf 2089087) (lf 16643981342)) (node (lf 7315234853) (lf 6510190621) (lf 3326247) (lf 1925204))) (node (node (lf 2751537157) (lf 4094124083) (lf 136904835899561) (lf 3375461)) (node (lf 153933305774088) (lf 12027736550504854511622) (lf 2056403) (lf 126453501706256)) (node (lf 6912548903) (lf 663569) (lf 141304359002361) (lf 15435874339)) (node (lf 12819243183) (lf 53332689936415) (lf 3473717) (lf 136354475212896))) (node (node (lf 112710479126669) (lf 8389107765) (lf 7315693645) (lf 3260783)) (node (lf 1946378261) (lf 1695949) (lf 3080313) (lf 126454038577176)) (node (lf 1333091880732508168) (lf 1531270608053633044) (lf 3416479) (lf 125355600674856)) (node (lf 3288670225) (lf 140202699579599) (lf 3473729) (lf 16912449643))))) (node (node (node (node (node (lf 155655) (lf 139654620758136) (lf 155655) (lf 155655)) (lf 97318390276241) (lf 15101206689) (lf 3342663)) (node (lf 113261375774854) (lf 95509714816837451367415836) (lf 110016824868412175078228012) (lf 3408241)) (node (lf 846764701413228692) (lf 1794255) (lf 16712016057) (lf 139648178307096)) (node (lf 101716168335497) (lf 188022327492678) (lf 3383707) (lf 138549740404776))) (node (node (lf 4630683653) (lf 1387141674136125476) (lf 130307766132901) (lf 3424597)) (node (lf 29139004497941) (lf 21475328048) (lf 140203773452495) (lf 3539321)) (node (lf 1466531) (lf 1695823) (lf 68727732019261) (lf 286750)) (node (lf 1433763) (lf 8255168603) (lf 3440927) (lf 15302418532))) (node (node (lf 10134560903) (lf 20804157478) (lf 127008828350631) (lf 3342687)) (node (lf 118207768879251) (lf 112163408068740) (lf 1007715) (lf 3539327)) (node (lf 125906229469349) (lf 16040714383) (lf 210015244632158) (lf 12080021539)) (node (lf 12684992677) (lf 12839366270349736509468) (lf 3506473) (lf 125358687682646))) (node (node (lf 92918464454791) (lf 12685107355) (lf 1925227) (lf 3539301)) (node (lf 12416393353) (lf 4765294601) (lf 1126035161941164210) (lf 85772107743256)) (node (lf 96218610196615) (lf 5839167571) (lf 141304291852512) (lf 16643981347)) (node (lf 16040452263) (lf 69825364418639) (lf 3424567) (lf 15772450916)))) (node (node (node (lf 1335429) (lf 434227) (lf 6913040483) (lf 3457353)) (node (lf 7674638247921714299016) (lf 103915996946589) (lf 139104127393965) (lf 3506545)) (node (lf 157236471259162) (lf 1679437) (lf 8389615707) (lf 98966515908636)) (node (lf 8560081976655523119240) (lf 14967038151) (lf 3522833) (lf 117659824472116))) (node (node (lf 13221568645) (lf 101716973740197) (lf 1062975421309026468) (lf 3359063)) (node (lf 46731190509573) (lf 1630403) (lf 1144045712696983726) (lf 3391869)) (node (lf 55528357437477) (lf 5436465167) (lf 141304224768189) (lf 1597470)) (node (lf 1925307) (lf 6510305309) (lf 3195173) (lf 16913031292))) (node (node (lf 13356032135) (lf 136901614280873) (lf 8781695141208057757862) (lf 3473761)) (node (lf 117657945956486) (lf 5302181895) (lf 811059) (lf 92368640737296)) (node (lf 6641602578041397330052) (lf 6510223439) (lf 141304358887615) (lf 1335380)) (node (lf 15906218125) (lf 53332690034775) (lf 3244331) (lf 136353804124246))) (node (node (lf 92919001325701) (lf 16845856923) (lf 1007723) (lf 3457383)) (node (lf 10404369013426366930962) (lf 1477224662940811272) (lf 17114783975) (lf 92369177608216)) (node (lf 783718705347707014) (lf 5839151123) (lf 3195139) (lf 17046683683)) (node (lf 1450033) (lf 105784551419033653416149022) (lf 3391803) (lf 15435915366)))) (node (node (node (lf 1597575) (lf 417811) (lf 1876069) (lf 3195211)) (node (lf 1812111379) (lf 851282596235411612) (lf 8523735143) (lf 3539315)) (node (lf 123705863938193) (lf 7315497029) (lf 17114833147) (lf 123155772080156)) (node (lf 385069) (lf 15101255833) (lf 3375385) (lf 12080472116))) (node (node (lf 13221666949) (lf 103915996881045) (lf 61029808136231) (lf 3490135)) (node (lf 83418980840616371454885892) (lf 5704884293) (lf 7449976881) (lf 3506557)) (node (lf 55528894341157) (lf 7449862223) (lf 140754468946108) (lf 15301640222)) (node (lf 4094042157) (lf 8389402709) (lf 3211559) (lf 15301640276))) (node (node (lf 2751537159) (lf 136351858458776) (lf 136904835916005) (lf 3228003)) (node (lf 18790686740) (lf 56630687948871) (lf 2023651) (lf 117657408552976)) (node (lf 3154452519) (lf 6510223437) (lf 9445881521099197104318) (lf 15033720928)) (node (lf 7449485359) (lf 69825498701911) (lf 3375413) (lf 126458870415456))) (node (node (lf 1155085) (lf 8389107771) (lf 2056427) (lf 3309933)) (node (lf 119859250946194) (lf 647245) (lf 3080313) (lf 117657945423896)) (node (lf 22542605918217) (lf 981902380672499858) (lf 3293443) (lf 11274977320)) (node (lf 3288703017) (lf 140202833862871) (lf 3375425) (lf 139653412798566)))) (node (node (node (lf 1089541) (lf 837768498751226002) (lf 1603340847750594596) (lf 3342667)) (node (lf 46730922074131) (lf 17047216302) (lf 8523735087) (lf 3424633)) (node (lf 417827) (lf 15906480325) (lf 17114816699) (lf 15771861020)) (node (lf 1433773) (lf 16644751512) (lf 3490073) (lf 139650057355316))) (node (node (lf 2617319431) (lf 846776247694688404) (lf 1612349146650951718) (lf 3293533)) (node (lf 99516339658901) (lf 6778560517) (lf 1657385143260282928) (lf 3408255)) (node (lf 88255274414894044026257412) (lf 14966972615) (lf 69827243663455) (lf 16912449566)) (node (lf 7315365933) (lf 8389402653) (lf 3375401) (lf 16643981396))) (node (node (lf 1677860873) (lf 4094124059) (lf 136355080093924) (lf 3391845)) (node (lf 10805780629) (lf 127008023109831) (lf 2056371) (lf 9664552976)) (node (lf 56627600613383) (lf 6510223377) (lf 141304359002337) (lf 15436374118)) (node (lf 11879702671) (lf 69825498701855) (lf 3506485) (lf 138553498501216))) (node (node (lf 918828891648401540) (lf 4094009373) (lf 7315693613) (lf 3285391)) (node (lf 4093878299) (lf 1679555) (lf 3080313) (lf 10201423896)) (node (lf 1333091880732491784) (lf 1761367) (lf 3449251) (lf 126455112319016)) (node (lf 401449) (lf 1008928926708973774) (lf 3506497) (lf 16913358972))))) (node (node (node (node (node (lf 1161947396767268868) (lf 139654889193596) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 97318457409704) (lf 17248821409) (lf 3375433)) (node (lf 10035389090457605734408) (lf 103916399665309) (lf 139104127590605) (lf 3441009)) (node (lf 846763051944411276) (lf 1925327) (lf 1153058410315186360) (lf 10469228572)) (node (lf 128104447385737) (lf 188022797295686) (lf 3178761) (lf 139649252048936))) (node (node (lf 4630814725) (lf 1387141674136125460) (lf 1062977070778040516) (lf 3473749)) (node (lf 46731190542357) (lf 2621488) (lf 140203773452463) (lf 3187075)) (node (lf 1859747) (lf 5436465223) (lf 8389500989) (lf 1335326)) (node (lf 1532079) (lf 1126021967331868826) (lf 3490079) (lf 15436636262))) (node (node (lf 11208302727) (lf 2539558) (lf 131407143297191) (lf 3375457)) (node (lf 118207768879239) (lf 1630279) (lf 1007699) (lf 83572547584016)) (node (lf 125905424130181) (lf 1712209) (lf 141304358985967) (lf 12080930868)) (node (lf 11611185293) (lf 12839492374438240419868) (lf 3522857) (lf 126458199326806))) (node (node (lf 92919001325703) (lf 12819325107) (lf 893035) (lf 3359079)) (node (lf 6789122479188201341064) (lf 5436399625) (lf 17114800375) (lf 10200793112)) (node (lf 127005338443943) (lf 6107603027) (lf 141304157634784) (lf 16644333688)) (node (lf 12819226767) (lf 52232641437727) (lf 3473719) (lf 136354743648356)))) (node (node (node (lf 1597573) (lf 3959857203) (lf 13060772241828668530722) (lf 3490121)) (node (lf 7674638256168252850312) (lf 139100905971885) (lf 1067481769849749676) (lf 3539313)) (node (lf 157236471259150) (lf 663629) (lf 8389615675) (lf 13087506460)) (node (lf 8560118005452542083208) (lf 16577650887) (lf 3178773) (lf 123157382692916))) (node (node (lf 11074117765) (lf 99517816152213) (lf 1062977070777794724) (lf 3408215)) (node (lf 46732801187861) (lf 1728707) (lf 1076488969238724782) (lf 3416479)) (node (lf 29139809902597) (lf 6375989319) (lf 141304224653501) (lf 688158)) (node (lf 1053944579064430754) (lf 8389353557) (lf 3227941) (lf 17047249022))) (node (node (lf 1122313) (lf 136901614280857) (lf 9076843046387410583718) (lf 3490145)) (node (lf 1253401) (lf 6912925767) (lf 679987) (lf 98965710602256)) (node (lf 8412490009117514285188) (lf 6510223437) (lf 9445881521099734106334) (lf 14362001443)) (node (lf 8707709976289488437388) (lf 69825498701915) (lf 3260715) (lf 138552827412566))) (node (node (lf 92919001391241) (lf 1548349) (lf 1941739) (lf 3506535)) (node (lf 102814874558611) (lf 180324605132808) (lf 17114783959) (lf 98966247473176)) (node (lf 1035923583015338118) (lf 14698602707) (lf 3227907) (lf 17046986878)) (node (lf 3288719401) (lf 105785658228184424664121374) (lf 3277117) (lf 15772467302)))) (node (node (node (lf 1335443) (lf 12550840499) (lf 55531981545509) (lf 3244363)) (node (lf 12013756563) (lf 1135011022429847708) (lf 7449927759) (lf 3252619)) (node (lf 123705863905425) (lf 893005) (lf 16980599003) (lf 125354795368476)) (node (lf 368675) (lf 16711868569) (lf 3408153) (lf 15772057652))) (node (node (lf 13221798021) (lf 846777897163571364) (lf 1612349146651181126) (lf 3539287)) (node (lf 99516071190675) (lf 6778626117) (lf 7449747505) (lf 3539325)) (node (lf 55528894275589) (lf 7449731087) (lf 139105000063164) (lf 15435874334)) (node (lf 7315267629) (lf 6510256157) (lf 3227943) (lf 15435874388))) (node (node (lf 22541666164741) (lf 136351858360472) (lf 128108608659625) (lf 3309923)) (node (lf 153933305774088) (lf 47834057990151) (lf 2023603) (lf 123154966773776)) (node (lf 56628003282983) (lf 794705) (lf 9445881518900173848766) (lf 15301640227)) (node (lf 7449468967) (lf 53332690001951) (lf 3391797) (lf 15033262176))) (node (node (lf 86321394720901) (lf 4094074925) (lf 1941613) (lf 3342701)) (node (lf 1286173) (lf 745551) (lf 3080313) (lf 123155503644696)) (node (lf 1333091880732508196) (lf 5704933397) (lf 3326211) (lf 117659019165736)) (node (lf 3288703017) (lf 140202833862863) (lf 3408193) (lf 16643981419)))) (node (node (node (lf 1409359877) (lf 1482805) (lf 1603336999258325028) (lf 3359055)) (node (lf 46731190509587) (lf 21475328048) (lf 69826438291535) (lf 3449251)) (node (lf 811043) (lf 13758931085) (lf 16846119099) (lf 136349911810076)) (node (lf 1417379) (lf 16644833432) (lf 3522841) (lf 1597524))) (node (node (lf 4764803079) (lf 846777897163456660) (lf 128108608413863) (lf 3211615)) (node (lf 99516071190661) (lf 55531042086981) (lf 1657385143260282928) (lf 3441023)) (node (lf 99517413531813) (lf 16040714439) (lf 1720444884832075870) (lf 17046683678)) (node (lf 11879686309) (lf 8389304397) (lf 3408169) (lf 16912449620))) (node (node (lf 2751602697) (lf 8254890043) (lf 128108541542568) (lf 3424613)) (node (lf 10268876937) (lf 127008023044231) (lf 1859795) (lf 136349106503696)) (node (lf 6912598055) (lf 123709085573265) (lf 141304358969569) (lf 876579)) (node (lf 16040468655) (lf 69825364451415) (lf 3522869) (lf 139653010145376))) (node (node (lf 918828892453707908) (lf 8389107757) (lf 8389501005) (lf 3309935)) (node (lf 4093878293) (lf 1794253) (lf 141303956299961) (lf 15771828248)) (node (lf 101716168335525) (lf 52232641470535) (lf 3482023) (lf 11275165736)) (node (lf 3288670225) (lf 1843297) (lf 3522881) (lf 17046683755))))) (node (node (node (node (lf 1106053) (lf 97318457409680) (lf 1153045214564843680) (lf 3408201)) (node (lf 6493974569610265067656) (lf 139100906021045) (lf 139104127590573) (lf 3457393)) (node (lf 846764701413179532) (lf 1794243) (lf 2056315) (lf 10940022812)) (node (lf 6789194545579406164104) (lf 14967038163) (lf 3211529) (lf 13087703092))) (node (node (lf 10000343173) (lf 1387137825643986964) (lf 1062977070778040484) (lf 3490133)) (node (lf 46730922074117) (lf 21475328048) (lf 131407143362735) (lf 3219847)) (node (lf 1351717) (lf 6376005711) (lf 1711436586065690684) (lf 11274616862)) (node (lf 1925295) (lf 6510305365) (lf 3522847) (lf 1597547))) (node (node (lf 13355786375) (lf 20804157478) (lf 9076870068535266394310) (lf 3408225)) (node (lf 83573018345606) (lf 5839118407) (lf 1007667) (lf 9663922192)) (node (lf 125906229502117) (lf 6510223439) (lf 141304358953199) (lf 1597603)) (node (lf 15906218149) (lf 12839492371139302883356) (lf 3162411) (lf 14362173526))) (node (node (lf 84122371432581) (lf 12819325083) (lf 909419) (lf 3408231)) (node (lf 32437673631771) (lf 5436383241) (lf 16712130791) (lf 10200834072)) (node (lf 127004935774343) (lf 5704933395) (lf 3162371) (lf 16912449571)) (node (lf 16040583343) (lf 69825364418591) (lf 3506487) (lf 138553766936676)))) (node (node (node (lf 1204359) (lf 3557187603) (lf 15504023779) (lf 3539273)) (node (lf 7674638256168252833928) (lf 139100905971869) (lf 1135037413930401964) (lf 3359091)) (node (lf 88521223381137) (lf 7315529805) (lf 8523833435) (lf 10469670940)) (node (lf 8560118009301034123400) (lf 9076798001593970114710) (lf 3195157) (lf 125356405981236))) (node (node (lf 13221601413) (lf 103916265447589) (lf 1892455) (lf 3424599)) (node (lf 46732801122309) (lf 1859779) (lf 1144045712696787118) (lf 3441021)) (node (lf 55528894308389) (lf 7449731143) (lf 140754468946156) (lf 14362001438)) (node (lf 1417261) (lf 6107602973) (lf 3309861) (lf 14362001492))) (node (node (lf 22541666164743) (lf 136901614182553) (lf 9076870068535266164902) (lf 3514795)) (node (lf 153933305774088) (lf 5839052807) (lf 1666398938913718322) (lf 13087408144)) (node (lf 8412526040113556504708) (lf 663629) (lf 9445881521099734106302) (lf 14362632278)) (node (lf 1433647) (lf 53332690034719) (lf 3309867) (lf 139652339056726))) (node (node (lf 684626317392527492) (lf 4094124085) (lf 1958123) (lf 3539303)) (node (lf 120407060603027) (lf 180325276237832) (lf 16577781975) (lf 13087473688)) (node (lf 1384489) (lf 14430134419) (lf 3252619) (lf 98967321215016)) (node (lf 3288719401) (lf 105785658223678075989245982) (lf 3326269) (lf 136354877866086)))) (node (node (node (lf 1597587) (lf 12148170899) (lf 59930162274341) (lf 3260747)) (node (lf 1220629) (lf 12819316910) (lf 7449927727) (lf 3375481)) (node (lf 303139) (lf 14027432133) (lf 16980598971) (lf 126454307012636)) (node (lf 876591) (lf 16711950489) (lf 3424537) (lf 136351522422836))) (node (node (lf 1105927) (lf 846777897163571348) (lf 1612349146651181094) (lf 3178845)) (node (lf 99516339626131) (lf 6778691653) (lf 202317522370640) (lf 3359103)) (node (lf 88253503491431971867082756) (lf 100949364644900102929432590) (lf 140754468831420) (lf 1925150)) (node (lf 4094009381) (lf 8389402701) (lf 3309863) (lf 876628))) (node (node (lf 1677795333) (lf 1531963) (lf 136904835915945) (lf 3342691)) (node (lf 18790686728) (lf 56630687883271) (lf 2056419) (lf 125353990062096)) (node (lf 2751782919) (lf 6510223377) (lf 9408965512754617893054) (lf 15302156388)) (node (lf 11879702695) (lf 69825498701903) (lf 3424565) (lf 15772418144))) (node (node (lf 95118293082253) (lf 4094074909) (lf 8389501029) (lf 3211631)) (node (lf 33537051025429) (lf 1486246157188972620) (lf 3080313) (lf 125354526933016)) (node (lf 1333088032240467976) (lf 5704818709) (lf 3350935) (lf 123156577386536)) (node (lf 401453) (lf 140202699612375) (lf 3440961) (lf 16644923512)))) (node (node (node (lf 2483101701) (lf 29140480991253) (lf 13134568224772871192612) (lf 3375445)) (node (lf 46732801122323) (lf 21475328048) (lf 69826438291503) (lf 3473785)) (node (lf 1351843) (lf 15906480269) (lf 9372081034554964132026) (lf 138548935098396)) (node (lf 1532077) (lf 778331) (lf 3326235) (lf 14362894422))) (node (node (lf 2617368583) (lf 20804157478) (lf 131407143526599) (lf 3277151)) (node (lf 99516339626117) (lf 55531042021381) (lf 202317522141232) (lf 3473791)) (node (lf 125905692598437) (lf 13893165199) (lf 210015244730478) (lf 11274616867)) (node (lf 12685025453) (lf 5704884253) (lf 3424553) (lf 17046683732))) (node (node (lf 2751668233) (lf 11585104750433446281242) (lf 136355080093864) (lf 3457381)) (node (lf 12416393365) (lf 963883583311200390) (lf 1859763) (lf 138548129792016)) (node (lf 6912532487) (lf 123709085556881) (lf 141304224751841) (lf 1335403)) (node (lf 12819226791) (lf 52232909938719) (lf 3359031) (lf 126459138850916))) (node (node (lf 1171471) (lf 8389107741) (lf 8389500973) (lf 3342703)) (node (lf 88521223348365) (lf 1925325) (lf 17249018089) (lf 136349643374616)) (node (lf 128104447402149) (lf 1540282755446358086) (lf 3514795) (lf 15771959336)) (node (lf 401425) (lf 6510338129) (lf 3547567) (lf 17047576702))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdfa403c2cd06fd 0x8f2404c2d307a2 0x1502405c0bf0282 0xd8c1c0480d8a12) (w 0x20462628540901f 0x1a0c409c6ad0cb5 0x205e1ea8384902b 0x206610580a90449)) (q (w 0x181440dc6b90c55 0x207e2658242903b 0x164c410c6b90bbd 0x82c06982411047) (w 0x1ab435548258152 0x135426f8448904f 0x20ae249853e9053 0x404083826301e5))) (q (q (w 0x98e40d85928203 0x20b62a084c70481 0x15ec2bf86bd0bce 0xe02417c62f0c66) (w 0x82c1204831899a 0x20d6289852e9067 0x20de05a80bd0031 0x1aa441cc6b90d6d)) (q (w 0x20f61b183829077 0xd8c1f3882f0701 0x21064138682907f 0x133413b80a30449) (w 0x21162ac88349087 0x211e3cb87990f36 0x1a5a424c40b0869 0x212e27b86b70d72)))) (q (q (q (w 0x184a426c6ad0be9 0x144c299484f8d4e 0x214e35c864490a3 0x215e20088558d6e) (w 0x1a3e2c1868f099d 0x2166124824d0f01 0x18c22ebc69d0bad 0x174a42dc66b0d12)) (q (w 0x132420e485d9042 0x2186356862090bf 0x1932431c8530c55 0x21962fd864d8c9e) (w 0x1752433c2a30802 0x21ae14e8869909a 0x14f2311c69d0c45 0x1e5a436c37f098a))) (q (q (w 0x216642c876f049e 0x17ca437c5130a61 0x156c42848718d72 0x21d641085f290e7) (w 0x8da43bc2a5047e 0xc7c29a487989aa 0x21f62ef823e90f7 0x14d243fc20b044d)) (q (w 0x13a43e7488188ea 0x1ae4340488389ca 0x14c2443c665110b 0x21d4152488989b6) (w 0x173c32086189117 0x8da446c19905ee 0xcd4436488f842e 0x15dc2e843318662))))) (q (q (q (q (w 0x20441bf45d18332 0x2246265841c90db 0xa92449c28f0a65 0x175244ac40110ca) (w 0x1ea400c48978d5a 0x193c2ed47a98eca 0x89c44dc6271133 0x1a24312489d86f2)) (q (w 0x10741bc889f8cbe 0x228e14782369143 0xa94438c8710d6d 0x189e3278626914b) (w 0x229e27285590a09 0x632454c24b0a09 0x14da455c11f0242 0x1a7434d48ad88ea))) (q (q (w 0x13d4458c5f7115f 0x199245ac2a51167 0x22de32c86658d72 0xe9245cc50f0a81) (w 0x13341bc48bb8a2a 0x173e2e78198917b 0x14fc442c8850d6d 0x23060b3818e917f)) (q (w 0x3be1b880ef0749 0xe02461c8711055 0x15e42f048c59022 0x1c943958018918f) (w 0x1cae39780c50186 0x21f243ac8750541 0x175c35748c98b06 0x1a7435745d7844a)))) (q (q (q (w 0x7ec43582289197 0x155c2b048cd825e 0x23460fd82a6919f 0x1e22469c1fb10ed) (w 0x8fa46ac6f1049a 0x109c37b48d790ea 0xa8246cc47508ee 0x213435548db8bea)) (q (w 0xa9a46fc2a111bb 0x1a742fb48e183fe 0x239615388e38b7e 0x138a473c31b091d) (w 0x160435a451d8a3a 0x130409388d891d3 0x23661aa81fb02ea 0x23ae17b884f0ced))) (q (q (w 0x21b2476c12702e9 0x15ec2bf86bd0c66 0xf4c11f85e30bce 0x16fc34388d890db) (w 0x17dc2fc857b0afa 0x23be34e862e91b3 0x23ce1bf88f18d7a 0x21b426384cd0a82)) (q (w 0x1a74304486d87a6 0x149a47bc64911eb 0x1532474c5e911d2 0x1a742f148f98a26) (w 0x8fc47dc6bd0bc7 0x17436248fd8a82 0x240634a856c91ff 0x1bda481c0050b96)))))) (q (q (q (q (q (w 0x71c2474905884a 0x642483c4250852 0x242624781c1038e 0x21b2485c28d0359) (w 0x16fa486c151058a 0x5d434285bf8d3a 0x10a423a81270982 0xa1c485490f884a)) (q (w 0x1448086149217 0x214c2ef490185ee 0x214e1ea82470802 0x21f2488c20b0445) (w 0x179c122487d8416 0x244e1c186330afe 0xdfa48ac4c30835 0x11d4482491787a6))) (q (q (w 0x1c02482c2b1056e 0x246e37889198766 0x246c2ac886d0e05 0x14d248ec151058a) (w 0x75c10381bf0382 0x6b413483a4837f 0x138c37e81210406 0x110c1b684e70a2a)) (q (w 0x75c0df816b03ae 0x1bcc28a804b0242 0x17cc15241bf923a 0x8240a888d2923f) (w 0x64077807c9243 0x22c2148145027e 0xac415b804d0dee 0xb1415582e905de)))) (q (q (q (w 0x232430240ef8a2a 0x248437580ef1247 0x10f402581510242 0x3be10483550886) (w 0x824490c15110ed 0x249e1ed86e4924b 0x3bc36281ff1249 0x145427186f1037e)) (q (w 0xb6c184836d09ce 0x247437982ab0dfa 0x249c20040ef8886 0xba448284c0837f) (w 0x1214212490583f6 0x249615882b70dee 0x138a494c485084d 0x24b610c892b8a2e))) (q (q (w 0xb0409f8019035a 0xb062428425084e 0x49c497c81f0839 0x82c11f493182a2) (w 0x1bb4147823c9267 0xed437189311266 0x188432d8379012e 0x181c2c185790bbe)) (q (w 0xb0437b82e90c0a 0xb1415581650a02 0x12c0a8812109ce 0x1bc449283550dfa) (w 0xa92498c43d0886 0x24d6304857b0bee 0x24c437581fb05d2 0xb1407789250712))))) (q (q (q (q (w 0x1bcc3788443087a 0x6fa077c355123a 0xba4304857b0c92 0xb140778361124a) (w 0x1bc4221843d07fa 0x1c0c48e86f305b6 0x6b2077c3550ab2 0x20a0dfc2890522)) (q (w 0xb6c02580ef03c2 0x1072077c91d0de6 0x21542a04289825e 0x1b9442ac3db0802) (w 0x247626283550e06 0x24722bac5770ae9 0x239a077c0ef0ab2 0x109c0c884290382))) (q (q (w 0x138a2bbc24b0286 0x67c2b0821b0a32 0xdb41618009091e 0x239e2bb8309120e) (w 0x106248ec4cd047d 0x3bc48d49318992 0x181c341890481df 0x24de3278632920b)) (q (w 0x18ac1bf49398bce 0x2dc447493b8b06 0x24f64058019111f 0xb7a49fc12f02e9) (w 0x12c15589418716 0x138a077c0ef0676 0x122c0d649438a2a 0x14cc28a85170612)))) (q (q (q (w 0x9424a2c1bf0a6e 0x2364152494782ca 0x249c47e48d983f6 0x10644098904924f) (w 0x249424286f706aa 0x11d449383090996 0x224c29b85070a2a 0xaac1da86e3051e)) (q (w 0x236438086fd058a 0x544376824b0dd6 0x1bcc16d86f10886 0x10f42738505121a) (w 0x251437148d981de 0x1bf413c82770e02 0x484128816511ae 0x2416105821d02a2))) (q (q (w 0x2412492c3550801 0x243437982db0556 0x3bc21e84e70a0a 0x250246cc70311b2) (w 0x77c482c5550676 0x12c09082ab02d6 0x15fc2f38932924f 0xa824a0c37f0c66)) (q (w 0x92c376486590ca 0x1bcc0b583631282 0x153c1c583c903be 0xb1428985050a9a) (w 0x246c02581510242 0x139c37880ef11b2 0xdfa077c445087a 0x21a415048d986c6))))))) (q (q (q (q (q (q (w 0x82c13c8869844a 0x160c43e491b8152 0x160c2ef824490fb 0x25261bd83989283) (w 0x15324a5c38b0aa9 0x21f42f9494d8716 0x254613c82a1129f 0x1b3438580770115)) (q (w 0x35c150805b04fe 0x177c2c185930be6 0xe124a9c951048a 0x7ec15249559272) (w 0x75c0c0816a92af 0x256628d81ac8303 0x9e415388dd0a4d 0x256e0fd817891bb))) (q (q (w 0xbbc306857f0b86 0x257e02f895d86aa 0x183a4b0c9390485 0x11fc29349638b02) (w 0x259e327860c92cb 0x12cc29349698b86 0x25b64a8878892d7 0x3642cec5810b39)) (q (w 0x544162895c92df 0x25ce3b9897180be 0x23760fd847711b9 0xbaa4bac35b0801) (w 0x2943854977856e 0x15bc2b6800492f3 0x15be02f80d88adb 0x1ca24bdc4770831)))) (q (q (q (w 0xdb428e497d87b6 0x260602f82ec92ff 0xa924c1c2b70f1d 0x16042e2498583d6) (w 0x17a62c085e8930f 0x202c4c4c2170031 0x5940d6498b846e 0x17c1aa82ee931b)) (q (w 0x21fe054887e931f 0x6622eec5810bb9 0xac421449039206 0x138a4c9c1271323) (w 0x6624cac51b0432 0x131c11f45cb8b96 0x26662ca80d2932f 0x1062355c6ab0af2))) (q (q (w 0x185417b499b8986 0xa2c14281ac8c2b 0x26224c5c98b133b 0x262611e82370282) (w 0x192c343c6890d0d 0x268615b82e8933f 0x268e3f385590fd1 0x8ea4a6c5131299)) (q (w 0xa3c44989a589b6 0x25c05481270f36 0x16642e180d902ee 0x182c306857d0afe) (w 0x5943c2805f05da 0x1fa439082b7128a 0xb1415588050ffe 0x15fe1da81510242))))) (q (q (q (q (w 0x26822e1c19f052d 0x248e105892306aa 0x1f9c0b588a90f32 0x15fc4a5894d03be) (w 0x54409084e7058a 0xb6c222843d0096 0x2a44c587988aff 0x1e0c0b280d3012e)) (q (w 0xaac3fd871f0a02 0x15f42cc804b0242 0x257c1aa89a10c16 0x26224c5c2c502a2) (w 0x25c054879b0496 0x1e140b281bf01a6 0x262c2ac87ff0e42 0x182c2be859912be))) (q (q (w 0xb1415583551342 0x268c02581510242 0x109a2bfc3b50afe 0xc240d6898b8912) (w 0x5ac28c851b02fa 0x252c1c581df0a9a 0x12c09082ab0a0a 0xb0c01588e69297)) (q (w 0x239e21384290636 0x4fc00c89950359 0x5941c488e7028a 0x20144a5895f0f06) (w 0x139c16282ab0ff6 0x12c0a8812107fa 0xb6c2218445087a 0x6b41b7892c91cf)))) (q (q (q (w 0x24b60a2813f0032 0x4144cac3b50e41 0xcc01784e304d2 0x6b418482c306da) (w 0x14b42948487090a 0x59449684270852 0x15643ff895f0f0a 0x48427382c50556)) (q (w 0x110c21e804b02a2 0x268e2bf88e705b6 0x4840b289451329 0x1ab42ca49a78ffe) (w 0xd416149a98baa 0x269c4b887849357 0x15fc47389a3129a 0xb6c22284e70556))) (q (q (w 0x239e40986068aff 0x89a4b8c1fb127d 0x17562ea8621117a 0x16f24d1c8550e4d) (w 0x160434649a79026 0x268a2c0c5fd0982 0x1c9a4d1c4e30a0e 0x191420089ad87b6)) (q (w 0x82411f85df0b06 0xb144af81511346 0x139c1c4835502a2 0x110c07783b30afe) (w 0x26be0e182369347 0x4f410b892b0359 0x24cc46385d49257 0x196c49745d58152)))))) (q (q (q (q (q (w 0x181c2c185790bbe 0x1e3a2bcc9a10c0a 0x8fa2bcc5790baa 0x260c105887f10ba) (w 0x15e61aa81510af2 0xbfc23682c30849 0x11cc27145d5925a 0x17542bc82171256)) (q (w 0x139c16282ab0032 0x110c21e804b0242 0x15e22eac165024e 0x268c2ea8141028a) (w 0x3bc16281270712 0x175605482268af3 0x14ae11a852b09c5 0x54432dc26d11ad))) (q (q (w 0x7ac0138190918f 0xaac46389211312 0x85c00c804b0242 0x484155852b0412) (w 0x1a2430540278096 0xac421487148a57 0xd544d082eb076a 0xbae2cc857d0c16)) (q (w 0x3622bec0a912f1 0x86a175c57d05d6 0x248c3664095812a 0x1dc0e6460b8dae) (w 0x64402682eb037e 0x7ac43b41cd8406 0x6403481910407 0x145c27182090432)))) (q (q (q (w 0xb1415581cd035a 0x1a4101808a839b 0x123400c831f0632 0x544090819f0432) (w 0xe9418440698412 0x1a40d680950916 0xaac0e6852909c6 0x110c21e81510242)) (q (w 0x1a602581650106 0xe9427182690359 0x109c1848529090e 0x1a430541cd8582) (w 0xaac0258151039a 0x10f42218165004e 0x1e52034c2c50242 0x110c0138069104a))) (q (q (w 0x82c43b4069887a 0x18244d042038f2a 0x82c2fb878f0af6 0x80c0e68877054a) (w 0x9c03481ff06b6 0xb14155838b0712 0x110c02581510242 0x139c21e816505b6)) (q (w 0x1a62638540804f 0x160c2ef86b7047e 0x9a0e6c4010c8a 0x9e07785790a02) (w 0x2094101c3b50e15 0x14c4105865a8583 0x251423684730f2a 0x59401388a90582))))) (q (q (q (q (w 0x54409084e70556 0x9e07782db087a 0x268a160c075020d 0x16c3654027804e) (w 0x121c21342eb80be 0xa944a085f28a53 0x91441180d68af3 0x160e43085948af7)) (q (w 0x159e2b485670009 0x1e622b4c24b1279 0x14143c1824b104a 0x139c162856112be) (w 0x14e421e815107fa 0x3bc1d980270afe 0x15fe2fa82a6804f 0x1702305c3b50e3d))) (q (q (w 0x231e2cc865b8d12 0x34c490c2630705 0x25841c1492386c6 0x1ca2496c20b1257) (w 0x11cc4ac492f87aa 0x25662c180d2927b 0x25e608b811b0ba9 0x9e01383fd0731)) (q (w 0x17dc2cbc69d0b2d 0xa944d8c0d31347 0x26d6436879a9367 0x153a4dbc09701a5) (w 0x4840c049b98a26 0x213642686208303 0x1dca4ddc2ab05bd 0x9c4b9495f92be)))) (q (q (q (w 0x3624dec16501de 0x214c39e49bf80ae 0x1c3a4e0c20b06aa 0x82c4a288d704ee) (w 0x1ee41cc878905b6 0x54409083fd0556 0x14141258027137a 0x3bc4b9843d09ce)) (q (w 0xf6c3964945804e 0x1efc1aa81cd12e7 0x25142ac802702a2 0x92c4858988839b) (w 0x5aa4a2c12102ca 0x270e02589bd8242 0x233a48ec91d0705 0x13341c148cf89b6))) (q (q (w 0x177c315891c938b 0x14144678236938f 0x27264d180d6919f 0x73401383bb0f79) (w 0x5944ce85689397 0x1c3c4af85698242 0x54416282ab1396 0x9c3dc80ef0096)) (q (w 0x257e13c852681df 0x149a4e5c12f02ed 0x25b43de48df91be 0x3bc0e6802702a2) (w 0x3be0a88950804f 0x34c2cd88990449 0xe144318400839b 0x23403c836090c7)))))))) (q (q (q (q (q (q (q (w 0x80c043c10f010e 0x2574026805d0d9a 0x1e6c436878b05b6 0x1e640b5855903c2) (w 0x93c42c88d50302 0x13c40908151049a 0x3341fe804b058a 0x15644da4899804e)) (q (w 0xb140a887990f16 0x214a46ac027072a 0xb439e82390412 0x234045810f00fa) (w 0x2574026805d0dc2 0x214e436878506aa 0xb446982090471 0x234045810f00fa))) (q (q (w 0x2574026805d0da6 0x15641ca88530eea 0x25144de819b03ae 0xbe418282c502a2) (w 0xe5416f833f0672 0x9c0258121106e 0x43c046407d8556 0x17414a86df10a7)) (q (w 0x77c4ae88cf009a 0x1e0c0cd81a503ae 0x20dc1fe815102d6 0x15a430546df8242) (w 0xaac16284e70dbe 0x9c222843d0096 0xcfc46a807d0f7a 0xb7c182833b0672)))) (q (q (q (w 0x12c1558899072a 0x23e44da407d804e 0xb7c3cc878b0676 0x1f42828395049a) (w 0xaac16284e702a2 0x9c222843d0096 0x1b7e1aa886280fb 0x2572431c3b50e11)) (q (w 0x1794499489980ba 0x25c4469c5c10d12 0x177c35c85ba91ab 0x25461ca8026928b) (w 0x2324b6c86d0ee9 0x7ac0ff86d300da 0x43c36949b5854a 0xa9413b81ff0e22))) (q (q (w 0x1ae42f989b511ae 0x243410589330bbe 0xaac16f833f0672 0x1f401381510096) (w 0xbc16145df92a2 0x1b4c3e1808b121e 0x2574026805d11aa 0xb140fd886d06aa)) (q (w 0xcfc19c82f90556 0x177c0b5896d03ae 0x10f4162812102a2 0x254416f807d0886) (w 0x1f3a2efc04b0556 0x1f40a885591382 0x23444c86e0921f 0x60407080e30f0a))))) (q (q (q (q (w 0x243c28288f9049e 0xcec19c833f0bbe 0x139c0a8895105be 0x10f402582ab058a) (w 0x24aa070c027088a 0xb140a887bd06c6 0x25443e6807d0416 0x9a4271407d81c2)) (q (w 0x54449540e184d6 0x213c31e426b858a 0xfbe1f785df85ee 0xa9a427c5fb054d) (w 0x3bc03e490f83f2 0x2196432840081df 0x3bc3c483b300f9 0x1b44026885281df))) (q (q (w 0xa543b9889912ba 0x66c0d281d702ca 0xeec387485382a2 0xcfc429899d1133) (w 0xb1403e85210672 0x254415582df060a 0x9c09080ef0096 0x5ac0ef88ce90a7)) (q (w 0x214a4aec1211312 0xb7c19d895d0766 0x9c090883712a2 0xff4290850101de) (w 0xaac025843d088a 0x1412077c07d09ce 0x484429c16b049e 0x9c21e804b09ce)))) (q (q (q (w 0x26ac213495181de 0x25b61ca87ae92bb 0xcec16f490d921a 0x241615589049313) (w 0x24141d9890d0f7d 0x3bc4a8804b03be 0x1f42738445004e 0x1f61cb87dc804f)) (q (w 0x1f448281df10a5 0x24b203ec04b0242 0x1ecc3c780ef86c6 0x23a449948538f86) (w 0x23a64a986ed04f2 0x11d4474490588ee 0xcfc4828853084e 0xaac16282df0672))) (q (q (w 0x24b41b187bc90a7 0x24f442987990f9a 0x4840a885070a26 0xa92429c04b058a) (w 0x26242a6484d909a 0x5940c1817d10a6 0x110c0c089271152 0xaac22284e7087a)) (q (w 0x208c06941818096 0x1ec40548183848a 0x149a411c3f30f1a 0x82c05482790bae) (w 0x1ec43ed87d108ee 0x141c4a583910f1a 0x544411854d08e6 0xe4437a45d7929a)))))) (q (q (q (q (q (w 0x22a40c082db0bae 0x110c21e84e7124e 0x139c2828027088a 0x3bc3df4181887a) (w 0xb14077c3910f9e 0x1ae42dd895a8baf 0x17c1c887cf138e 0x175c3cd88a90f0a)) (q (w 0x54438187dd058a 0x1114013807d0302 0x36203ec4e7087a 0x5e42e086890b32) (w 0xac417c89068303 0xb141c882ed05be 0x54407745d78556 0x3be01387dd058a))) (q (q (w 0x10a4411c31b084d 0x23a61cb870290a7 0x24160bc896905d9 0x175a486c05f056e) (w 0x5e43f485c512c6 0xb140fd805f121a 0x248a2e2c7bf0ffe 0x15a439085d7814a)) (q (w 0x1f3c3df85c50f0a 0x1e6c1cb87030722 0xaac162815101de 0x1ffc221843d0096) (w 0x1f401387dd0abe 0x241c247895c81df 0xaac1ca82df05f2 0x9e44a7829e8b8b)))) (q (q (q (w 0x7ec3ed81510f1a 0x249e4c38174921b 0x8e429381270d6a 0x155c13684db0a0e) (w 0x1f4419d8477119e 0x9341ca85c505be 0x66c0ef890d106e 0x139c090815102d6)) (q (w 0x110c21e804b0556 0x15643ed87d7088a 0x157401381fb02de 0x35a0b5c07d01de) (w 0xb7e2e086890b32 0x7ec19dc05f02f2 0x5440b586f5087b 0x1f4077855d004e))) (q (q (w 0x9c05487b082d7 0x17064d882a68887 0x17161b181511259 0x15a441bc3c10e25) (w 0xb143d885c50f1a 0x1ddc2ac87db0fae 0x3bc2ae87c102d6 0x12c155802700fa)) (q (w 0x15a441b87b08b8b 0x1f6c3eb804b0556 0x15740b587770ab2 0x5ae013807d01de) (w 0x9e4105844310d1 0x15643ed816b0f1a 0x9c03e80ef0aba 0x110e1ca86f482d7))))) (q (q (q (q (w 0x157401385c502d6 0x196203ec07d01de 0xf9c2a040ef8d72 0x60602f818082d7) (w 0x5e22b4c2db0731 0x22fc25c45c580be 0xe0c2648434919f 0x136c0de8234921b)) (q (w 0x14f2496c1c10a62 0x3a4446494b8926 0x3bc35b40e981ce 0x253644284be8d6f) (w 0x1af2068c58301a1 0x103c226494f8d3a 0x6b24a8c4e708a6 0x3441bc4953894a))) (q (q (w 0x149c465865c92bb 0x217c1bc49638842 0x193c336485f856e 0x26ae158842a9313) (w 0x10ec4d8c85b0705 0x18364c4860c936b 0x67c10a814d0469 0x270635686669313)) (q (w 0x12ba4e3c1270479 0x239c17649cd867a 0x27462648438939f 0x1a124e9c81d05d9) (w 0x19a425c89d58d3a 0x276634084be93af 0x20324ebc9d7086d 0x19b421c49db87ce)))) (q (q (q (w 0x18ce31984cb0c9e 0x24aa4eec4c30869 0x1972319c3830c66 0x227c20c465d8d3a) (w 0x14c623a853093bf 0x19aa4a7c94f0cd1 0x2704310466b8d12 0xd8c4c183788c43)) (q (w 0x278623b85269383 0x12444f1c2c508a1 0xadc23b896293cb 0x197e344865e92c7) (w 0x1822344c0bb0479 0xbc4260860993aa 0x8da4eac05d06b2 0x25c29989e789b6))) (q (q (w 0x14c421049e986f2 0x8f411b812709b6 0x1a6e465869a8a63 0x1a5a465c9d10705) (w 0x13cc1c089d19036 0x23c440749eb86c6 0x27be425880c93db 0x271a4f8c491088d)) (q (w 0x124c3da49c7812e 0x1074077862a93e7 0x102c16682b70706 0xf9c4f689da81df) (w 0x27de023844c93eb 0xbc24fcc4df0469 0x137c11c49fb86b2 0x15d62ba800493fb))))))) (q (q (q (q (q (q (w 0x1c824ffc05d05e1 0xb343194a018782 0x1efc3e78a0386c6 0x281e0a48238940b) (w 0xde407cc0f90215 0x1ae434e861f0b46 0xadc1c0862b0c5e 0x21c42a1462b86c6)) (q (w 0x282620584368c5f 0x12e24d7c9af0471 0x12442ab4a0b8926 0x17f62ff85fc941b) (w 0x28463618a0f8546 0x10e2509c3590981 0x26d250ac2cd0816 0x3224dac493059a))) (q (q (w 0x1bda064c0cb001e 0x150a065c6e30c56 0x1a743344a17929e 0x1a761ac86c48cd3) (w 0x169a50cc50912c5 0x142429f45a78bfe 0x28762fe82a49437 0x155250fc4d70855)) (q (w 0x1f9a2a9c55309a2 0x7140a64555856e 0x86a016c11f005a 0x11cc28f41c58246) (w 0x12b623784ac8437 0x1042255c46f0955 0xab41b94411855e 0xb0e15482c286e7)))) (q (q (q (w 0x12ba0b6c12102d9 0x11b424644af88de 0x123e236848e891b 0x52a0a6c11f0299) (w 0x47c0a7414b823e 0x2561348094829f 0x120a134c46f1399 0x4640b0448388ca)) (q (w 0x4de08b813682c3 0x1032250c4670941 0x45c09c440d88d2 0x4ee08b813a8273) (w 0x2422146c28d1259 0x6a44c4451f88da 0xcc61f183309213 0x120fec1fd13a9))) (q (q (w 0x15ac00245738ae6 0x162b880048ad7 0x6622b8c5c70331 0x17340cc45c78b92) (w 0x97e2f5825e8333 0xbda2e4c61105ed 0x185c17b45cd8c26 0x184630c82f68bd7)) (q (w 0xcda17bc61b05ed 0x194c20643378c3a 0x185e32b840c8c27 0x133a206c6550819) (w 0x1a4c26746198d22 0x168635c85a0899f 0x97a19bc6b9066d 0x1ab430c425f8d5a))))) (q (q (q (q (w 0x166e327859a8c33 0x162a2d2c64f0b49 0x1a942b8458b8bfe 0x172635285c88ae3) (w 0x16aa2c7c6a70b1d 0x1a9c2b545ab8d4e 0x171e35385c68ad7 0x16b22e6c6a70b99)) (q (w 0x1a542da45ad8d2a 0x17fe34a86128b6b 0x12309c67b0cf1 0x19ec0cc40058cf6) (w 0x17ae33d85ea8333 0x15ca30dc6410c75 0x190430845738c82 0x16262f885888c23))) (q (q (w 0x167a2d8c5f10b61 0x17c42dc459f8be2 0x17be2f885ee8b73 0x62180c3010031) (w 0xaa400c42ad855a 0x17c63d380188553 0x62155c2ab0031 0xbec00c42af855e)) (q (w 0xc1e183801885f7 0x6230ec7710031 0x1e7400c463b8f46 0x193e3d580188c83) (w 0x62329c7ad0031 0x1e9400c46558f3e 0x19e637780188caf 0x6233dc7a10031)))) (q (q (q (w 0x1b3c00c46918f0e 0x6638680188d27 0xc2200bc0170611 0x3418446958e8e) (w 0x4e0098308801b 0x1042184c7610d29 0x48c04a4411824a 0x17c63af85f0812b)) (q (w 0x185a157c125055d 0x4742064617823a 0x17fe08e85fe881b 0x18ea30ec7410c39) (w 0x1d2c320463b8eae 0x193e3b4864e8c83 0x1952329c76d0ca5 0x1d6c32b46558e9e))) (q (q (w 0x19e637486788caf 0x1a4233dc7530cf5 0x1b2434946918e8a 0x6638380188d27) (w 0x10aa2bbc4590aed 0x22cc153469588ea 0x1a9e09784208d4b 0x1ab609788910445)) (q (w 0x1ae6107820d1205 0x4b61148225025a 0x1ab644b88130d59 0x3400980170f51) (w 0x204c20d46c98fee 0x237415384c30bea 0x902367c12f08ee 0x1c3636186ef8bd2)))))) (q (q (q (q (q (w 0x1d1e1f883f50025 0x1dc624681c90a65 0x13dc3c3c8b10541 0x7fc23b8a128f3b) (w 0x1e8616687908f3f 0x23e42a881e7052d 0xadc3f447a38a26 0x1e9e0ff88b48f4b)) (q (w 0x21a23b8c7710a5d 0x20bc40747ab8416 0x224613f879c8f5b 0x1b3e0fd82790d9d) (w 0xa9a458c5110a81 0xc411a48dd84da 0x1302018c909042a 0x24262fc868706aa))) (q (q (w 0x24b611e802d020d 0x24061b383651201 0x34a4c4c35505e1 0x49c20e49cd8b3a) (w 0x284e268853293ab 0x225c43088bd0449 0x5540ad89029443 0x288e289855082ab)) (q (w 0xc610a8031046d 0x13ec35185fd12ad 0x289e1e688b8944b 0x28a61a5835305ed) (w 0x12da515c4db0a69 0x5645044a2d88f2 0x28c644084c0945f 0x12e2481c2111205)))) (q (q (q (w 0x5d2519c46508ce 0xbda51ac119022e 0x167406b4a37874e 0x184433984829473) (w 0x28ee04d80d28ce7 0x10041d883d705ed 0x28fe1088240947b 0xde2520c2130481)) (q (w 0x288a521c861012e 0x13341204a4589da 0x2926093823a948f 0xa942fc86871461) (w 0x293628b85329497 0x17b614181990bd9 0x10e2002c0050b21 0xf6c2a14a4f82b2))) (q (q (w 0x294e02f8a3894a3 0x225252ac60905e1 0x2642b94a5787b6 0x102c249843494b3) (w 0x5ec20b84c094b7 0x105e02f835505e2 0x297602f82b705e1 0x35a52fc475096d)) (q (w 0x119c25b404f809e 0x106c3aa4a6188ca 0x35a531c117023a 0x20e42c94a6580be) (w 0x29a62d3810a94cf 0x17a4416c8391059 0x1fe2535c6510c8a 0x29b6232846b0a4e))))) (q (q (q (q (w 0x1ecc537c50913c1 0x1340674a718f7a 0x95612a823c819f 0x14fa539c3b30f75) (w 0x74c2a14a7583a6 0x11ac233853e94ef 0x7444cb8a7494f3 0x8e011842094f7)) (q (w 0x242a53ec4690835 0x29fe090846f03c6 0x2ca540c1d10489 0x7445044005800a) (w 0x29c06c4a8383a6 0x197c34f4a8580aa 0xcb41998434950f 0x2a2e2ce86a29513))) (q (q (w 0x2a3e27c8a8d81ae 0x8a548c40b0831 0xc5421040238262 0x2641e34a938622) (w 0x17ac2b686390136 0x136c29940998c2a 0x119c29e4a958476 0x132c20c4a9788d6)) (q (w 0x2a6e18a84189533 0xa8254eca8b09f5 0x11d42974a9f84da 0x1004194853c9543) (w 0x119453e4aa387ae 0x266e4cd852694fb 0xa82552c5250841 0x25c11d4aa784e6)))) (q (q (q (w 0x5c009863a9553 0x1540bd4aab801a 0x166c06940558262 0x364463817a955b) (w 0x2a8e2618aa2918f 0x1062557c1270841 0x14fa558c46508d2 0x7cc2e74ab38a22)) (q (w 0x4c32a4ab583da 0x2ade3e48017001a 0x23de20088f705e1 0x238e15288e302f1) (w 0xa8255cc4d70aad 0x17dc1504abb8bfa 0x268c06c4abd8b2e 0x2afe41c85429347))) (q (q (w 0x20b2317c62f0549 0x14ac178482d9042 0xaec1764ac18b32 0x2b16248853c9587) (w 0xbb2563c59d009d 0x17a43374ac98562 0xf5c1e686109597 0x2b3e4308378959b)) (q (w 0x21ba568c8131561 0xd5444a4ad38ab2 0x2b5e1ed8ad583f6 0x130256cc9c90549) (w 0x1a1c20b4adb88ee 0x17dc2fc85bf11ea 0x7ec3d98417854a 0x3641bb82f095bb))))))))) (q (q (q (q (q (q (q (q (w 0xd542fb859711ea 0x17c0fd8add054a 0x48c08f823495bb 0x2b8630082d895bf) (w 0x2b8e1c784dd0899 0x902572c8130831 0x2ba62f98ae79042 0xc22575c2a1098e)) (q (w 0xabc15581231286 0x111c0f189bc95db 0x11c42084aef889a 0x2bc60ac85788823) (w 0x23e4579c1e70959 0x230c1524a45948a 0x1e408348c38a12 0x28e651c868c95eb))) (q (q (w 0x18ba20bc1fb082d 0x25140bb4af787b6 0x2be630182d8928b 0xd1c174832d0801) (w 0x2bf602880d695f7 0xa9257fc2e501ad 0x120420c4a839506 0x14416c4481856a)) (q (w 0x1002580c2f105d2 0x57411f4b039512 0x15cc0af8242960b 0xc9421a4b078b9e) (w 0x2c0e5818b098652 0x63a585c2c505d1 0x2c36026815103d6 0x1002587c1270471)))) (q (q (q (w 0x6e409b4b1187b2 0x1f603e84488373 0x2c4e2728539088e 0x8da58ac64d0d41) (w 0x69414d4b178176 0x142446742998532 0xdcc271429b88ee 0x2c663608542919f)) (q (w 0x29561ac8a550f3d 0xbb258dc4771335 0x1144fb4b1d856e 0x27de13c8b1a808b) (w 0x100258fc4750831 0x2c561aa84f3162a 0x10d2590c35b0981 0x150a591c4950592))) (q (q (w 0xb142234b258926 0x126c288888c964f 0xdfc2a18541065e 0x1412594c81b1072) (w 0x9c2244b2b89ce 0x24dc58c4027888e 0x2cb64038b198926 0x13ca597c3d50801)) (q (w 0x103c2134b318d2e 0x2cd640d83809667 0x2cde229840f0849 0x215432284c51669) (w 0x103c01348558802 0x141259ac4e708a6 0xcda59cc4e708a6 0x206c24c82c70662))))) (q (q (q (q (w 0x102c4bd43319072 0x2cee44284b6866f 0x228259ec4e51445 0x27ea59fc40b056e) (w 0x19944864b4180b6 0x7742a9490d9036 0x2d1630282ee9687 0x14fa07dc0fb0215)) (q (w 0x277c1bc494f929e 0x281e05f8a0693bf 0x14fa5a3c40b0835 0x240a5a4c5091096) (w 0x9141208a4102ba 0x46408d823e9207 0x27464e884f69697 0x208434b4b4d8706))) (q (q (w 0x2d461208b4f89ee 0x103c2714b538416 0x2ab655685da96ab 0x248a5abc0a301a5) (w 0xf4c4174b59812e 0xa7c4b5853e96b7 0x2d762488b3492d7 0x2cc25afc89b0449)) (q (w 0x2a1c20c4b318d1e 0x50c11d4a8789ea 0x9240a1823c96c3 0x2d9613c82a096c7) (w 0x52a5b3c0ad0449 0x144c4494b69838e 0x2db6377863496d7 0x224a493c9270cc5)))) (q (q (q (w 0x98c0694b6f8abe 0x2b96572862c96e3 0x10625b9c24d046d 0x156459e4b758d6e) (w 0x176432f841c967b 0x2ba657482a096ef 0x20325bcc20b04f2 0x179a5bdc9370d82)) (q (w 0x2df6120810b0b4a 0x2dfe49482c30851 0x106440ac815096d 0x2e0e40e83829703) (w 0x16c06b4b8585da 0x15345798550970f 0x8fa5c4c4e515e7 0x2e363378b8b8bd2))) (q (q (w 0x2d425c7c15910d9 0x82c5984b51898e 0x2e4610484e29663 0x8e25c9c20b0c31) (w 0x72c2474b958286 0x2e662078428972f 0x296a5afcb5f06f1 0x9f44b24b9b8cd6)) (q (w 0x7fc1ac84be92cb 0x2e7e0e4848e973b 0x183a5d0c1fb097d 0xf242004ba3941e) (w 0x14b4019823c974b 0x10a421389290586 0x150a5d3c24b0286 0x9b43c34ba990ae)))))) (q (q (q (q (q (w 0x59c0c6478789ee 0x10a45b484249757 0x124c3174b6989ba 0x2e6c3184bad83f6) (w 0x2a8655084189737 0xa8241ac55b1069 0x2d411c4baf81fa 0x7ac45a4bb18286)) (q (w 0x2ed608880e49767 0x101a5dbc3f30a99 0x20c41214bb98792 0x3400b86409777) (w 0x19025dec7b90026 0x12ba5dfc0b5017a 0x85411a4bc183ba 0xd8c5a64bc38286))) (q (q (w 0x2f162758446969b 0xc545e3c39f05ed 0x2f2e01a814a9793 0x2f3621384250386) (w 0x15d2543c477150d 0x19e25e7c09f015e 0x1bf40068013002e 0x2f4e418824097a3)) (q (w 0x6b25eac81b1042 0x14cc29781c904c2 0x2f662f4862897af 0x10aa35cc6b90449) (w 0xf4c4624bdb8912 0x28d44a085ba97bb 0x21b24a0c11903f6 0x139c3b58759059a)))) (q (q (q (w 0x20f2436c11909ca 0x179c5efc749126e 0x139c3ac823f059a 0x133a5f0c11b0232) (w 0x17a43b3876b0a12 0xe64121855f0aba 0x47408d8119019a 0x203a5f1c36306f6)) (q (w 0x20cc5f2c5e7126e 0x1d341aa885497cf 0x1dac3a883db072a 0x1c8e39185590abe) (w 0x1d445f4c3b30e91 0x1c8e3918767072e 0x27441c0884b1021 0x2a7406949d187ce))) (q (q (w 0x3be1b180ee953b 0x14125f5c1fb1469 0x2af40694bed8ac2 0x2fbe4d88438957b) (w 0x3fe04680ff0115 0x47408c82cd0871 0x28d44d38a6297e3 0x1cfc3aa81fb08ee)) (q (w 0x10724d3c45708a6 0x47408b8a35856e 0x13dc54580d897e7 0x2d3e5a7823e9517) (w 0x10da5fac11b0232 0x8fc24985e50cd6 0x2fe65fa876297ef 0x2d3c3b14bfb872e))))) (q (q (q (q (w 0x2ff608d81190abe 0xe442828be10e99 0x5dc46485ba97ff 0x1cfc08b811b0232) (w 0x1d8c5fe8bff0496 0x92c39f805f17ea 0x2ff45fd86e717fe 0x19b25fdcbf50ec6)) (q (w 0x1d3450a82cd17be 0x115c1c887550eb2 0x2fec4a0873f08b2 0x1d8e08c8bf50ec6) (w 0x1d8c5efc0cd1291 0x2fcc5c5866297eb 0x14143a484590eaa 0x4645fa874d09d2))) (q (q (w 0x1d225fac24b0236 0xd5433689671342 0x1d543ac8a15059a 0x1d4408c845908ae) (w 0x1b9c1ca874d0ec6 0x21b44544bfb97ea 0x1b9c1ca874d17f6 0x21b63b1875117ea)) (q (w 0x1cfa5fac1470a51 0x2faa436c86d1282 0x2fe25fdc5e50cb6 0x9b429a486d90da) (w 0xd6c26086a508ea 0x10fc1c7435b83fe 0x15645fc443f89c6 0x4645fb486d90da)))) (q (q (q (w 0x2d2a08ec11d0236 0xec43394bf78bca 0xd5425b874917e6 0x1b0c2a18a2707ae) (w 0x197c343823f0bd2 0x65408d811917ee 0x1d8c3a885210eba 0x46c08c8876832b)) (q (w 0x124459a8a630966 0x6563b18751032a 0x65433185e91695 0x1dac08e875917f2) (w 0x285c21b411d90da 0x1d7647d853e832b 0xac3b1c31b0585 0x4745f487668ed7))) (q (q (w 0x1d62436c3910ea2 0x141247dc9a717e2 0x1d224d3c4e50aba 0x2ffc1cb86e717c6) (w 0x2d2c2f2866b11f6 0x21b43a6811d0ece 0x1cfc5fd824290db 0x46c08c886d0496)) (q (w 0x4741d987668237 0x46e3a4811b0ea2 0x47628483d30a79 0x26ea08dc11b17f1) (w 0x1d9e2248751867a 0x2d2a436c8b717e5 0x45c43f885d90ba 0x123208bc11b0e86))))))) (q (q (q (q (q (q (w 0x2faa47dc31f0396 0x464127873f11a6 0x1d0c08b86e717f2 0x21b45f841178236) (w 0x115c22c87590eaa 0x1d545f085048eab 0x2fe408b89410e7e 0x25e439186e6822f)) (q (w 0x174a391c11b0e86 0x1d0c08c872310fa 0x1d245fc81170236 0x46618683c6822f) (w 0x1d0c4bc83950dcd 0x1d2408b874d0236 0xd4161411790ba 0x1b9e02682f08237))) (q (q (w 0x2e5a08bc11717f1 0x139c0134723863e 0x1cfe2738b54804f 0x2ec23a1c4651791) (w 0x119433947498492 0x1d362768a448ce7 0x10fa198c3e30661 0x11645d3443f89de)) (q (w 0x1d661e988548eab 0x113a42ac55910a1 0x1d22225c44b09a6 0xf4c596444f842e) (w 0xcc61a483308e93 0xd1c0298bcf146d 0x45c17482ed069a 0xe9c1d882f690bb)))) (q (q (q (w 0x21f6205828890db 0x28608b80a114b1 0x41a469c05f11fd 0x82c5c548fb91f6) (w 0x2dec40748ff82b2 0x25e609a82269283 0x3ca50bc55b11f1 0xb40a681050012)) (q (w 0x28de28a8892820b 0x2916410881b1775 0x17c166892101a9 0xde45e7886c94b3) (w 0xdac1c14a63822e 0x2ddc1134b4b859a 0x34c131880e844f 0x207e40f843684c7))) (q (q (w 0xb3421a4b5583a6 0x2aaa5bdc40b16ef 0x92458b4aab8fc6 0x173431e83ec962f) (w 0x2e5e16683829717 0x13245d3c2b51535 0x13b41b6838e9763 0x2f260ea84a09777)) (q (w 0x45c2b3858d0161 0xf6c1ea87ce8b1b 0x1cbc1e9873c97c3 0x12942254be197c2) (w 0x151c2a284e297c7 0x151e1f388c48a8b 0x254a48ac91513c1 0x254e275845108de))))) (q (q (q (q (w 0x12fa5f4c55911f1 0x19ca5f5c1d103aa 0x2fc625b84bf036a 0x150a5f9c8571295) (w 0x11ec446494d929a 0x45c20e841b0626 0x143c1ee853c8627 0x2fe65a8853e97ef)) (q (w 0x45c1ee83e31119 0x2ff650786b497f7 0x2ffe3b884870a5d 0x3a2600c30d0801) (w 0x45c09640e9822e 0x55608b8154825b 0x15aa2b3c1170acd 0x45c480456b822e))) (q (q (w 0x15d608b85749203 0x15ca2b6c1170ad9 0x45c2e74573822e 0x174608b85d08b9f) (w 0x15c22e5c1170b95 0x45c2e34571822e 0x66608b81988b8f 0x2ad2446c1171119)) (q (w 0x45c2f64ab5822e 0x26608b80988bdb 0x2c1a002c1170009 0x45c5944b07822e) (w 0x240e08b89029653 0x2f3a35cc1170d71 0xd1c4464117822e 0x115c22c87de979f)))) (q (q (q (w 0x223415a84189807 0x1ebc1ca86f0980b 0xf6c0348868980f 0x15cc2db81609813) (w 0x30362f586389817 0x3ac0854c0f8232 0x18dc07c8119013e 0xca417b85c90b3e)) (q (w 0x168423384011802 0x3e62fd864d0be6 0xa8208cc5730b9d 0x15042888c0901f2) (w 0xf6c2a1880d144e 0x3026036818681f3 0x1b0a608c151030d 0x3e607c8c139576))) (q (q (w 0x65620584930329 0x4e460ac5730b5d 0x305e2728be88273 0x253260cc3e30a85) (w 0xd5425f4c1b86aa 0x139427387f2983b 0x34009867a983f 0xbda610c7d7002e)) (q (w 0xb1c1744c238aea 0xa40c44c25868e 0x136c2974029831e 0x72c0e48106984f) (w 0x2636090898c8397 0x273c20c4c298896 0x8940108138939f 0xc9c25b41398446)))))) (q (q (q (q (q (w 0x1a5c41c84990a7a 0x185a615c69f0d0e 0x30b616682cf022e 0x30be0cd81a50525) (w 0x13bc0b382dd0899 0xf441e586149863 0x2d9e13b8b668797 0x1af2619c2b31845)) (q (w 0x14fc0ba8c358b7e 0x30de284849302b2 0x109a61cc3e70701 0xbfc212811b8236) (w 0x26ea17fc47108da 0x12c2234c3b808e 0x11c4237804b8892 0x30fe1e98940987b))) (q (q (w 0x20aa620c1591265 0x124c14d4c438a12 0x311e23f888c988b 0x106a624c4cb16ed) (w 0xe7c4464927924e 0x3136162844a9897 0x313e23684730a5d 0x2f2e2138bcb0849)) (q (w 0x3146238846d0342 0x8ea629cb4d0f71 0xf5439b4c5584da 0x316615b898098af) (w 0x316e0d381a10409 0x115c62ec4fb0fed 0x317c0138c5c98bf 0x11bc15285f7115e)))) (q (q (q (w 0x317662d81eb08e2 0x1f5a62fc8b50fed 0x291c1c14c5d98ba 0x206c35185e918c3) (w 0xe444dd4c638d2e 0x319e61e844718cb 0x2ecc3fb84e708ae 0x316c238830508de)) (q (w 0xfcc2ab4c5b98ba 0x4da62ec46f08e6 0x6ec20d4c698042 0x13b45db4c6b836e) (w 0x26e25dbc46f08e6 0x69c2378559052e 0x1ee2636c4e50356 0x31b663687fb0766))) (q (q (w 0x98a637cbb30fee 0xa5c2a74c718152 0x11cc63787d70aba 0x13940d581a708de) (w 0x20aa637cbb30fee 0x17a43608241098e 0xb341c18635126e 0x1ee43e48c7386c6)) (q (w 0x1ffc5d987f70722 0x2ece62d87ed18de 0x17e434384931839 0x316c3f681eb054a) (w 0x9d42e84c5b8fae 0x2ecc62d4c7584de 0x1fea5d9cc6f0ffe 0x2ec14a4c5b989e))))) (q (q (q (q (w 0x21f2637c2350472 0xb5c465487d856e 0x31de2d685ca9197 0x8d263cc2090481) (w 0x17c0bd4c7b89aa 0x69c14b8c5c98fb 0x19fa63fc4ed0356 0xb343e44c818ba2)) (q (w 0x49c1114c838726 0x321e24b888c990b 0xa9a644c5350ff5 0x11b42134c8b8442) (w 0x30f44de4c8d88e2 0x34a61ec4e70892 0x11bc61e4c8f814a 0x20ca61ec471034e))) (q (q (w 0x2de43ca487590ea 0x15e262dcc5b0496 0x1fb4648c15903f6 0x316e62d877f187a) (w 0xe12649c5090a4d 0x47435e88ef059a 0x1ffc3e4849307a6 0x106208ec4e509d2)) (q (w 0x102c15b890d0cb2 0x1f8c166849308ee 0x269c17f87ed0ffe 0x1ee41c887c91656) (w 0x4742824c9598b6 0x9c3f68c4f0ff6 0x47662d846f08e2 0x1f5c6278c950ff5)))) (q (q (q (w 0x27b42a1411d823a 0x9c3f684930f72 0x1f241e9847108de 0x1f5c2ac87ff072a) (w 0x2dda62dc11d0abe 0x2fcc32284c30cca 0xf4c24983550802 0x11cc1478534992b)) (q (w 0x288446d4c9788da 0x1e54054853504da 0xadc1da871b192e 0x11cc3dc82ff0fc6) (w 0x1f5c62d86fd08da 0x158446dc11d0abe 0x62262dc11d07fa 0x17a44194c99824e))) (q (q (w 0x310c64ec6c31937 0x11240a88932993f 0x2e5a650c47108de 0xecc3eb4ca39036) (w 0x47446d87fb0aba 0xbfc3f14ca58f72 0x316e6528c5a85ff 0x11c4182846f18cd)) (q (w 0x2dec45b841898cf 0x319c3f684930816 0xe443e48477056e 0x1fec3dc8c5b0fae) (w 0xbfc65287ff11b6 0x1dfc64c841a85ff 0x102c23b8c4503f6 0x20ac35d88131766)))))))) (q (q (q (q (q (q (q (w 0x50c64648b78a12 0x5643f187950efe 0x9140a888b7193e 0x1fb441586c30bd2) (w 0x1ffc28482ff09ce 0xbfe46d87fb194a 0x1dfc3f681fb1889 0x236c3fd824b187a)) (q (w 0x22de65287ff05fe 0x3284622cc9f0fd9 0x9e44f086b50bd2 0xbfc27e88b70f2a) (w 0x1fec65287ff0a12 0x30da45bc11d11b6 0x30f43bf87ed03f6 0xbfc46d87fb0496))) (q (q (w 0x32340938ca50ffe 0x311261bc8b70fc6 0x1e54628817d0892 0x22dc3f18c8d186e) (w 0xbfc27e8ca50ffe 0x11bc08e88db0ff6 0xadc3dc411d88e2 0x100432388130832)) (q (w 0x11dc3f6840b06aa 0x11643f18c4f0ff6 0x115c2398b890792 0x203a17fc305023a) (w 0x1f243dc82b715ca 0x102c17f87d7176e 0x313c3fd84770fda 0x2e241e484590fc6)))) (q (q (q (w 0xc1408e845708e6 0x19ac35f882a85ff 0x2a451043058a12 0x310c15b8b7489fb) (w 0x11dc17f87ff0f72 0x1f8c2058c4f0ff6 0x47422b87ed08b2 0x1f8e4438b7685ff)) (q (w 0x1064443c8e705d1 0x236e285888c916f 0x4743bf84ff05fd 0xbfe1ed8736823b) (w 0x225227fc209047d 0xd5463687ff05fe 0x223217fc11d03f6 0x2b6244ac47b08f2))) (q (q (w 0x17c08e88e783f6 0x24342c9411d823a 0x268e4d182a6921b 0x20bc5bac8310e19) (w 0x23cc4a54c37901a 0x30f61828a5a91e7 0x1f5c08e83970df9 0x19a45bb411d85fe)) (q (w 0x252c47986bd0992 0x88a17fc2cd0926 0x2ff44f048f3825e 0x310c61a85c497fb) (w 0x310a61ac1fb02b2 0xadc1bc4a119422 0x10740dc8418988b 0xf5c24e853c8373))))) (q (q (q (q (w 0x2a415b8a20989f 0x316e0aa843898a3 0x5ea633c5731569 0x10720f9c12b03e6) (w 0x12fa636c131057e 0x17c1784c8d8932 0x1c6c64b87949933 0x172c0ab856c8e37)) (q (w 0x325e0fd84c08f2b 0x317a62ec4ed18b9 0x1dfe3bf81fb023a 0x1fdc27b8bd50d2d) (w 0x156c5db4c5f823a 0x20e45a88540976f 0x1fdc5a8c4f70d2e 0x1f245db87ff023a))) (q (q (w 0x2ede3fd87d718be 0xf41b5801d0009 0xe0454e827904fe 0x17f406b82a7070a) (w 0x206c40786a30b3a 0x1fdc5db84f70d2e 0x15b262fc6fd023a 0x2a7401e836b003a)) (q (w 0x2a9c2e583850702 0x16742fe846301ae 0x13dc34b881b0d46 0x2edc08e87f70dfa) (w 0xe1662f81f103ee 0x2a1a4a5c5091295 0xa7a62fc40b056e 0x328613e8c9f83ee)))) (q (q (q (w 0x31763ff829718b9 0x13dc34b8839101a 0x2edc3eb81ab034e 0x4743fb83850f92) (w 0x2ede5148400870b 0x4743fb8b150709 0x2a4052871a870b 0x1a8c2ce87fb01a6)) (q (w 0x1bf408e87f709f6 0x7c4446471b8f72 0x24723fdc27504de 0xe1248ec03d0076) (w 0x1042ba4c5798ae 0x329e1cf8384994b 0x24742b683bd0c29 0x29c1c180d7065a))) (q (q (w 0x17a41c284630136 0x1a5c40d86a30b3a 0x1c6c27d8ca706c6 0x34c08e87f70dfa) (w 0x1f2427d86a30b3a 0x32a608e87f70dfa 0x844655c5c70b65 0xc342604cad82c2)) (q (w 0x290413f8004995f 0x35c00e891d0542 0x16742f485fd01a6 0x13ec34b881b0d46) (w 0x4743fb871b0dfa 0x61a654c7c91952 0x1341298279190a 0x82c12180d702a2)))))) (q (q (q (q (q (w 0x16742ee8ca9043a 0x2ecc27d86a30bd2 0x1fdc38d877f0dfa 0x124c5a44253823a) (w 0x1dfe1de888c8dfb 0x118c65388b503e2 0x1c6c08e87f712ca 0x2a9c29f84990f72)) (q (w 0x209c41c871b0a12 0x1a8c34c86970bfa 0x118e08e87f709ea 0x1f5c0d581a718ba) (w 0x32ac0b041a784a6 0x47445987f684a7 0x315c0d348b38542 0x13b42b2854c9767))) (q (q (w 0x118c3ff8bb30f92 0xe141e4846f08e6 0x1c6c0d383fd0a42 0x277441541a7823a) (w 0x1cda231c493070b 0x11be08e87f713a2 0x11bc3e48393034d 0x544122446f8fae)) (q (w 0x320c3f689530a9b 0x1a8c2f48c53058a 0x6ac3b081a109f2 0x1fdc3ff81a708e2) (w 0x47623787d7023a 0x6862fe827911a1 0x1ffc08e8c7f0f91 0x10da08ec7d708de)))) (q (q (q (w 0xca444641a78986 0x11be1ea8bd28357 0x17b2238c15f1195 0xecc644471b8766) (w 0x47423684730f72 0x15b208ec8b304da 0x4ac2e7446d815e 0xc9c25f44738c22)) (q (w 0x2dc31d47378666 0x156c5114761817e 0x15d416b83828f73 0x1fc45b587f28f93) (w 0xaf454d47d78e2e 0x17ac31c83c4857b 0x18e61d682f68bd7 0x143429347ed8aea))) (q (q (w 0xa8412d81088fef 0x1ffe0f68ab50102 0xde41c182e301a9 0x2a439448b386c6) (w 0xf8c1de82f69197 0xb1c17b49dd87ba 0x9d409982289537 0x1c042ad8b6a956b)) (q (w 0x1bb437a87030dc6 0x5c60b88a0896d7 0x308a5d9c2730fed 0x28ca629c2b9058e) (w 0x315e34f868703f6 0x2aba12ec25d0d1d 0x2abe29b8a9508ea 0x2ac1d783bf1845))))) (q (q (q (q (w 0x74010817a98bb 0xc9419784b698ff 0x4a413a82289907 0x321640d880e8253) (w 0x1722644c49b0a85 0xc441e28637058e 0xb34308840c878b 0xc542414ca7858e)) (q (w 0xef41d686149953 0x3de07b829c9957 0x314e15982cf18a5 0x32c604f83630706) (w 0xe7c2f58315195d 0xf141c14caf8e6e 0xb3c02982ec878b 0x32d619683829967))) (q (q (w 0x317265bc2cf0705 0x129450b409d813a 0x121c0a54cb989d6 0x6b608e81ac9977) (w 0x6fa2bbc11d0aed 0x4744ce41bf823a 0x241e08e8906933b 0x32485c11d1215)) (q (w 0x474009400d823a 0x5e08e80168027 0x2f5a3a3c11d0e8d 0x4746144bd7823a) (w 0x47608e898c9853 0x972347c2110d1d 0x1434347425d8422 0x1a3e23b84208a1b)))) (q (q (q (w 0x12324c6c09d06f1 0x41c29a831f0396 0x195a65ec28f0a26 0x32fe00680170026) (w 0xc9e196832705d1 0x3306091811f0471 0x330e00680170c39 0x1e8a218c43104b9)) (q (w 0x1b92662c4d5042a 0xf41c148cb9196 0xd8c04d80d70aea 0x7dc23d84c0998f) (w 0x2c652080b09993 0x13cc34b881b1969 0x32941c14cb586c6 0x329617b82451482))) (q (q (w 0x1ca2665c4551731 0x6c414f4ccd87ca 0x173a09cc2230272 0x1c22667c26f04ea) (w 0x2a43c64cd184fe 0x12945eb4cd38dea 0x13ac66aca171446 0x335e2ad85130dd2)) (q (w 0x33661f283df1949 0x8e266dc40b0839 0x337e0a18cdd998a 0x15f437180ad0dd9) (w 0x1e3c05486f699c3 0x339654f887299c7 0x14d403b80790919 0x43c3634ce7820e))))))) (q (q (q (q (q (q (w 0x6fc4284ce98e0a 0x35c48e809899d7 0x29c6634ced814e 0x1a8c2ce83d50dca) (w 0x21b427986971036 0xd6c3634cef87a2 0x1c141adc513021e 0x32f45b187268d8f)) (q (w 0x25c363828f19e3 0x33bc39d870507aa 0xed41d983d5144a 0x1b1e279869f0d0e) (w 0x8fa677ca9d0e01 0x844250879d0862 0x7dc23a85d1096e 0xa3c518853503e2))) (q (q (w 0x33bc2898a9d0dc6 0xffc1da83b306c6 0x1a1c35185e90d2e 0x19f443684f30d3e) (w 0xec41cf83d10c22 0x2ec1ad8cf087a3 0xf4439d8705051e 0xecc1ea8a250d8e)) (q (w 0x13cc34f8687076a 0xf4640d883c86b7 0xe7c1ffccb51715 0x24742ba4431877a) (w 0x34c06b8a3b014e 0x1a5c2f4859d1036 0x2232363c4f90d46 0x149425c4cef84e6)))) (q (q (q (w 0x2a040ea8cf1853e 0x9146508211111a 0x17f42f486870482 0xf9427986a30d3e) (w 0x10c4679c39f077a 0x19fc2198bc88863 0x29c1228cc7096e 0x218440d868706f2)) (q (w 0xc3418885e90b3a 0x1a6434b869f062a 0xcb427c85eb0d46 0xd8c2188701169a) (w 0x29454e4431873e 0x10c621883c10e02 0x29c04d87c90941 0x32bc1bc861303a6))) (q (q (w 0xc4431f8643096e 0x218440d8687061a 0x1a5c34f85eb07da 0x11d4279832d0d32) (w 0xa3c5b58535169a 0xd6c1cf836301ea 0xffa309c5130a42 0x184c38283ff877e)) (q (w 0x184e1ad8431073e 0x74c219867f0941 0x12dc6578245198e 0x17a41868315169a) (w 0x1a5c40d86a30b3a 0xde4053869f0d0e 0xd8c27c869910c2 0xe7c1f285eb0622))))) (q (q (q (q (w 0x14841ad8b6b0a42 0x18fe3c3887283a7 0xefc17b86c70dea 0x10c430983e503a6) (w 0xbc20e9c35b073e 0xde40588431803a 0x1a842f4886112ce 0x163c27c86a30d32)) (q (w 0xfb418683110c7a 0x3341cf83631716 0xffc65a81d306b6 0xde2058c35b073e) (w 0x29041c180ab18a6 0x17a4430881b19b2 0x13e435186990d2e 0x9cc3ce40ab877e))) (q (q (w 0xffe0a18cca87db 0x2f240b08a8119e1 0x32ac2da8a25059a 0x1a1c35185e90bfa) (w 0x2d3402084f90d3e 0x184e67980b08b1f 0xe0c02084310b19 0x259c1228a4106f2)) (q (w 0x1a842f488611036 0x13e435186990d2e 0xd8c2f5830d0622 0xf9430980ab019a) (w 0xe7c1b181d30162 0x16b465540ab86b6 0xec46768a9c8163 0x17a45a6832d073e)))) (q (q (q (w 0x1a5c40d86a30b3a 0x163c12241d389f2 0xe0c19686110cfa 0x206c1de839f06c6) (w 0x13cc35186970bd2 0x2ac497878c86b7 0x32e43d0883c8863 0x184e2ad8cea8b1f)) (q (w 0x329404e82b906f1 0xefc1b18cb7073e 0x17a43858ccd0c7b 0x206c34c88610d46) (w 0x184c05584f90d2e 0x13e434b881b0b1e 0xf241ad87990862 0x2ae5a980ab0e8a))) (q (q (w 0x2f82218c3e50e79 0x190e055858f86f6 0x8f426d814319cd 0x17b233fc28f046e) (w 0x2a0412082a10422 0xc3426086c783ee 0x29405485eb062a 0x17a42ce868701a6)) (q (w 0x13e4351869f0bfa 0x1c0c0e98b4d065a 0x74e055835b073e 0x74c08a87a70dc1) (w 0x190e05586430fba 0x339c29a831f00f5 0x41c11e84db027a 0x2ec4058b1716c6)))))) (q (q (q (q (q (w 0x1c823e4c249051e 0x1a8c2f487c90c7a 0x1a5c40d869910c2 0x201432181d309f2) (w 0x2ac512878506b6 0x1e6a0e9c0ab0862 0x27ac05581d316a6 0x5c00980188157)) (q (w 0x70c29b4019801a 0x74e48585328387 0x1ac36b844f0d25 0x26321adc06500da) (w 0xebc1b182c718a6 0x9d409982228863 0x18f665c86128267 0x330a321cbc91265))) (q (q (w 0x7c445a46d78026 0x1ec26d887a969b 0x41c11b867f027a 0x108203dc80b047a) (w 0x7dc657467f88ea 0x16e42e389dd0862 0x84402081610b66 0x904122843303aa)) (q (w 0x10c61b1838317f2 0x582219c2b91865 0xf9c39845b38b72 0x26c05385748b8f) (w 0x2184512843090f7 0x1a5c41c881b0d32 0x29041e9869f0d0e 0x2ac27986a30bd2)))) (q (q (q (w 0x10c624d853e8157 0x2f2648581d9030d 0x30ce0b384550319 0x27aa5ccc1431731) (w 0x126c25c40ab8156 0x32d62b68caa93d7 0x330e1bc809f015e 0x14fa663c30d05d1)) (q (w 0xffc3f04ccb9072 0x119c5bb87eb056e 0x2894055877d08d2 0x25c5ca4ccd8562) (w 0x333455883790fc2 0x11a423586190412 0x1df434c88611026 0x1a5c3328363144a))) (q (q (w 0x2e56055879309e6 0xddc5588b610fc1 0x149c1368a9d012e 0x1e4c12486fb08ca) (w 0x209c4098a250efa 0x13e434c86190412 0x11a41b1846b172a 0x29f43f04b618156)) (q (w 0x1c62666c1270286 0x25c052823b051e 0x1bec5b087f9153a 0x11ac30c82090492) (w 0x204c666846906c6 0x1e4c5ca84f90d32 0x2d860558a250efa 0x11a423583631661))))) (q (q (q (q (w 0x2852055cb610156 0x1132598cb9710b6 0x2d8622b87678ece 0x2e5622682690891) (w 0x333638e80a50dfd 0x1e84424885b172d 0x2b945cb485b8f22 0x269a572c4770816)) (q (w 0xf5439c4ce788b2 0x1c84052870299d7 0x1f9c2aa841c99db 0x1b94052870499e3) (w 0x1c4c05286f499e7 0x33de1f3873899eb 0x29525e4c2331791 0xde252ac2b700b6))) (q (q (w 0x157c2994cf98866 0x33f661d818e99f7 0x2caa310c62114b5 0x4fc2944cff88ae) (w 0x1e7c42089e09a03 0x1fba420c2010dba 0x2cc60a881651662 0x24dc1bc8cb710f5)) (q (w 0x17842f3886113ba 0x27d439c49dd86c6 0x1344ae4d038156 0x341611e818d012e) (w 0x259c40783271715 0x19841de83ad1036 0x341e15b868f0cb2 0x61c3cf806d0db9)))) (q (q (q (w 0x258c35881270d0e 0x18e2420c9e11082 0x2e5c0b0832d0b72 0x91c1c1880f196e) (w 0x198c32c85e91036 0xd8c26384c30832 0x2cc44204d09856e 0x73c23b83bd1a12)) (q (w 0x5bc1b1826d133a 0x2832420c0ab0eca 0x6b449e84b904ce 0x912506c1cf03e2) (w 0xf242dc8a0d02c2 0x203c65b832d0c72 0x206c34181030706 0x196440983bd0bd2))) (q (q (w 0x3bc23b868f0cc6 0x21e411e8127027a 0x32405d81111082 0xdec3b2816f06c6) (w 0x340c05582b71006 0x3b607681ac8193 0x1ea410b8841162d 0x444072806b00ca)) (q (w 0x3422072c0ab0176 0x267446f81cf077a 0x25641bc45b984da 0x33645ea484186c6) (w 0xef42f48a0d9036 0x49c34786630cb2 0x210404b80a7047a 0x1bfc39c84770b72)))))))))) (q (q (q (q (w 0x5bc1b182b701ca 0x3362072c0ab0eca 0x208440d8bd5077a 0xa8455e85f3014e) (w 0x2c3412245b986c6 0x164c2f482a501ae 0x203c5ea86350be6 0x32606480e4961b)) (q (w 0x32405583b30fb1 0x2ac1e0871c8193 0x32dc4c640c98192 0x17d440d833110c2) (w 0x39615183630be6 0x26361e98b5b101d 0x9b41478ccd1579 0xcd40744b318dfe))) (q (q (w 0x434085854303ee 0x17f42d386c10546 0xf9c4078635126e 0x36c58780ee81d3) (w 0x32e466284070fde 0x18aa06dc7d90ab6 0xc6406d82a38792 0x144c2ad852f0ee2)) (q (w 0x104c1df80e91006 0x242c0e7826d0fb2 0x1ce4147871d0eca 0x9ec07440db8156) (w 0x126c15e888d0bd6 0x150c26183a10932 0x204c360816b1162 0xf9c407862d126e)))) (w 0x1f6440088731006 0x5ae05587390156 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389360799403214108672004),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,981897982155915292),(17,13134568224769045602309),(19,9187550532977523703905),(20,8560118009301034123397),(22,125355601207437),(24,8412562077158187901096),(34,9076843046387410083975),(37,9076870068535266394247),(39,153934379556871),(42,10920927381589449711621),(52,210015244501043),(61,626454486181141370247308353684),(62,616568497283720817802066059390),(67,554659403773521579766935830664),(74,12081062043),(76,2515281261344844608879709879582724),(78,3911092592477651247110),(80,1823973793681547270),(85,8120885333),(88,1319623417410527310),(100,5030493198350200185147199496839253),(101,564547811629331960498951020568),(103,153940822007828),(104,187468410421256),(109,344406965225690089151156369492629051334741),(112,1108009767241474203),(114,314468809722822689678718009373),(116,2576128489249363509876854817546269),(118,6420241645857810899091),(119,463926292795531300),(123,1441178270984003605),(124,572010483016966175),(125,1288081174568362013),(127,62870636581021727692275848),(128,8043501078399339872396),(130,4624929188316085767854326434472084),(139,1842018980395655174),(140,32038674249289996760563716),(141,8707908163813707972805),(142,1040433780048076967),(148,1387137825308483604),(150,6247244619348885847475057709973510),(153,1387164214124494893),(155,10773132750418941878276),(156,6491133674458093668285303511728134),(157,10773348927599370608644),(165,810742502202318980),(166,1026915284316102788),(167,1026919682631049348),(170,262474420308376188456381071364),(176,10847144907794660253702),(181,614075083574340471293427245141),(182,126455515504774),(184,108202919603131817482592293),(192,216195324652494868),(193,2550341652),(202,572013784303648806),(204,1806001728584532012),(208,238052656455721),(211,1612356293946564646),(213,274854728576352975323606138924),(214,102266259734690),(220,881501563282706316697627066372),(223,1139514621251829917),(225,1153060608666869925),(226,102266662445202),(229,1067448230181314708),(230,270245118056013844),(233,9445872513896116764834),(249,1333121018059104264),(254,59378191638545),(257,810733701343911988),(269,1144052860663316666),(275,30528992813381748808515604),(297,262474118076930293647676858374),(298,74960337607122626161082516),(302,1860040527677202491),(303,15385134029617613914138),(305,423386199433093140),(308,139654017376430),(309,896308140906790962),(324,13134536697924198768681),(326,9445872477612233072813),(332,2080959),(333,572025879535591472),(337,8227702768271284756509),(340,887298196832829572),(341,896305396087570564),(342,950348591616016516),(343,124804368744580),(350,1603336999258464333),(352,6936696433976766767237),(353,13691822212),(367,19931537416),(373,92368640614409),(379,1837526928123871308),(381,923326993851793540),(383,572024229798330455),(384,932334193106534532),(386,197370861035623),(387,986377388634980484),(388,119860593524899),(393,7220800292717316084018185115123748),(403,180326282944580),(408,227057674674255),(411,1603350193733673028),(413,26391030841369),(429,6678482547141717557264),(441,119861130453138),(450,14094924830807067254854),(482,6936891125618690459319761008893980),(485,14610298741271156154444),(488,227054990303302),(502,8389599291),(503,311992929939422362203222278174),(511,1040457421158785193),(518,222108194734179),(520,15436906723),(523,55531847098393),(536,210015244730415),(537,32039855016569794759639046),(542,2751774745),(543,619042261483807790925434208406),(545,1121519466946756632),(549,1071984270166769830),(551,1031423831812808851),(561,1720571878760570950),(566,14647097629632178044934),(567,1540401503373287455),(568,1612476689999912967),(569,2150185509078721687464053985058853),(576,1603350193599430733),(577,13429788191944442740780),(582,130307430383788),(583,138554371571884),(592,13503584176538181550126),(597,139654017630382),(598,131407076245678),(599,139654017433774),(615,1945622115810689074),(638,15384967400829514850329),(639,20805214246),(646,1860055372158091323),(654,9076816018191502762162),(655,76171071437359852419358856),(660,9335097462319832473764),(661,3481929),(664,7221171720671603680784827072421956),(674,9482775003198496850098),(675,1720563082667417631),(678,2539687),(681,1153061708313116862),(682,1135032458745126981),(691,213856219611140),(692,1040454673118060696),(693,216055242866692),(694,218254266122244),(695,153934379556884),(696,1751958533056086060),(697,222652312633348),(698,224851335888900),(699,76171514145718916993065096),(700,393254),(701,2550341640),(702,810733700538114069),(703,27917778992),(704,176478864670768),(705,2793753),(708,3350799),(709,3547409),(710,15717068780756244143063044),(711,139644487065687),(715,3449113),(717,3514649),(718,3547417),(719,3350811),(720,3383583),(722,3514655),(723,3547423),(725,3219749),(726,3252517),(728,3350821),(729,15089896044747857125382),(730,3252519),(732,37782842964560688986710041),(735,3449129),(736,32988570263572),(737,12819218605),(738,1333091880732508185),(739,1008876141962584151),(740,1751958535203831884),(741,1783483730447679532),(742,1769972933713313868),(743,1819512527466643500),(744,1842030525603495980),(746,11363577184513824161817),(747,391859901523271705),(750,3547445),(751,1580821749363753036),(753,3449143),(756,3547447),(757,37480611550192178326765596),(758,307041168527758110209454997532),(759,3350845),(760,80273342496875),(766,3547457),(767,218259904036963),(772,3023177),(773,1134992876326625365),(774,2941257),(776,1824016129241759820),(777,9408979012004332454045),(778,1783483732595425356),(779,224307217989731),(780,1878068121400131634),(781,3318109),(782,756685010740740136),(784,1535797298834743366),(785,3449173),(787,3514709),(789,3726665689088762568733),(791,69826371108912),(793,463918595878469670),(796,15053106172380236595276),(797,1026900988382969956),(798,77078356093389130800840861),(799,140204712927353),(800,80273342496852),(801,110628150043578852197384245),(806,3514721),(807,1134987379439861884),(809,1143994578694602878),(810,963850593599782998),(811,1035908187637710950),(813,3481897),(814,3449189),(815,3481957),(818,3383655),(820,3449191),(821,3481959),(825,37480722248671019093557292),(828,684627416702812184),(829,1008886589873487968),(831,1603411766250340388),(835,3481969),(836,6936804533563037032601),(839,1603350193599184932),(840,810728206269186100),(841,657604719426961424),(842,1031448572636463213),(845,3121529),(846,83572548050968),(850,8120664112),(851,13134568224770857803817),(853,25568682004),(854,15385039458423552778281),(859,3137893),(860,6247244619348885847475056300572676),(867,96725503109000665298771996),(868,1117012568181407864),(871,68726255165481),(875,981897982156013608),(879,53332622893126),(883,180329101525060),(887,3547186),(894,69827377963111),(902,3137586),(909,2150175604046622859536970371399708),(913,16913375373),(917,689133764974657566),(923,202316515500080),(927,9224493560170953719986),(929,224307687710798),(931,1148541615004549255),(932,572013784035156050),(934,77380661434351023514378446),(936,131406002446470),(938,77682819084263437972709545),(940,572010484829126687),(942,170982581944430),(944,8412530535465772695652),(945,15906414724),(947,74357498236005668575559814),(949,15906414729),(952,1153060609606844620),(959,309517049676361638518802726956),(963,1548409),(970,262460819450183666109136388100),(974,991292),(975,202318528946193),(976,1035926876180766772),(977,9445881522749001416890),(978,1144039658134085701),(979,991249),(980,1116972980930379896),(981,4026966036),(982,69825297309781),(988,9408979023552627589310),(996,9334867745749058429081),(1003,77379738772830983683883036),(1009,1661888742552256599),(1014,309517049491862671482119307268),(1019,1711436585125773371),(1021,32039854985043497319833649),(1023,549949479865505619896733497051603668172806),(1027,1540287703718486098),(1028,12618036870511105556559),(1029,6936804533563372576901),(1030,210015244755038),(1031,188022797295701),(1032,210015244501075),(1033,3416421),(1034,196270208417872),(1035,1540284404713701407),(1036,1387155418501259289),(1037,3383639),(1038,2810185),(1039,1612459098283761702),(1040,3383607),(1041,8560320698774472663204),(1042,5704687641),(1043,3416445),(1044,1071984270166614182),(1045,210015244730471),(1046,27717001310),(1047,23019380830),(1048,188022797295667),(1049,2539573),(1050,140204713017569),(1051,1008892086827352149),(1052,3383679),(1053,3137917),(1054,188022327517254),(1055,69824827531295),(1056,391859901389021204),(1057,1387154318519672857),(1058,140204713124076),(1059,8707673920001390084148),(1060,1612349146651205702),(1061,3137657),(1062,2793520),(1063,28723085360),(1064,140754603188412),(1065,1044961022799618212),(1066,140204713124028),(1067,210562987049040),(1068,833250051756556328),(1069,69519875951159203171287092),(1070,6652892822605663787109626014933013),(1071,13135613059885548470292),(1072,3416405),(1073,756690505815466024),(1074,53332622835772),(1075,436900846270644272),(1076,32988906012692),(1077,20737130544),(1078,1837526928593690702),(1079,1153061709319864508),(1080,3137857),(1081,140204712927420),(1082,491573),(1083,3355836454),(1084,1112492474403037332),(1085,1842018978516606982),(1086,13134545706773861802025),(1087,1387155418031357977),(1088,139104999669869),(1089,136905774579798),(1090,3137905),(1091,196268194840644),(1092,1153060608666992819),(1093,2547760),(1094,32039854985043497118449708),(1095,846777897163399315),(1096,8389599261),(1097,1153060609606459549),(1098,32947139749155317058322478),(1099,3416373),(1100,85770296369236),(1101,2793781),(1102,25692699239112873404039188),(1103,2924885),(1104,30528992889958886600376340),(1105,9334881263146218266772),(1106,3137584),(1107,1148557009912398008),(1108,9445854497302006636713),(1109,1044936279962443912),(1110,140754468438125),(1111,3449209),(1112,210015244501051),(1113,103375702624076647056482324),(1114,991280),(1115,3984951637365066612804),(1116,210015244501083),(1117,1139532766213980314),(1118,1531270607113969684),(1119,202868419149934),(1120,70126220762169645747732615),(1121,69827377815600),(1122,1720563082667475031),(1123,1771072098453726330888),(1124,27716370470),(1125,810731501514899477),(1126,454896551270359060),(1127,75566940541931965434445970),(1128,21475328041),(1129,83572547723273),(1130,55528894308390),(1131,4026941478),(1132,1540282755446382662),(1133,309522188201359284754597658668),(1134,21476384816),(1135,68727664902204),(1136,21475328017),(1137,26391030841352),(1138,19931824176),(1139,2751668232),(1140,1144051209650290712),(1141,1652879343401680972),(1142,1333156202632519718),(1143,3449175),(1144,3137879),(1145,11363649245956354228265),(1146,3449161),(1147,436900846270709768),(1148,9445881522749001547998),(1149,8744783615018199654548),(1150,572024229193990182),(1151,238051180060713),(1152,32039670540121858879045636),(1153,11437458763888224944132),(1154,2582850441485029261320),(1155,9298203974172413624516),(1156,176478864810032),(1157,1139514621721690274),(1158,1265571975343562822),(1159,175925887311889),(1160,169328817643556),(1161,47834259308582),(1162,114861087508179586625536036),(1163,12618144956902162448454),(1164,1134990675491332120),(1165,68725181423641),(1166,1540401502701559815),(1167,3375152),(1168,154487222845510),(1169,391859901523238932),(1170,23623114846),(1171,32644723813277031559643172),(1172,9335097462319832735908),(1173,391858252256002086),(1174,564557484216872355952596328596),(1175,810701265616691252),(1176,1603340847750471748),(1177,20804182054),(1178,2695216),(1179,3514711),(1180,2810167),(1181,1860038328989663302),(1182,1148555905367113890),(1183,10920927384338698674214),(1184,572025878461734997),(1185,9335160511064878760114),(1186,1400642026651025416),(1187,8523229026952668307608),(1188,15033630807),(1189,1720444885033345118),(1190,572017632124469296),(1191,197370861011054),(1192,1121523316177813670),(1193,631419243840446821342454792354),(1194,170980367065158),(1195,2621481),(1196,22884327444),(1197,162730472685576),(1198,3136315825085141385224),(1199,1711436586065690677),(1200,23018749990),(1201,4612235513112969052196),(1202,208915598884909),(1203,3514697),(1204,2695465),(1205,115466436739914813580197948),(1206,136899466018900),(1207,238045945298952),(1208,1333121018595975206),(1209,69825498701908),(1210,193520556818449),(1211,12101519022650443743240),(1212,11363649242107861958661),(1213,1603350193599430724),(1214,810717758425391156),(1215,9076816018191838306482),(1216,1477219165248233497),(1217,1026919676791791668),(1218,2621617),(1219,3547433),(1220,180326417072136),(1221,8560320698774472466596),(1222,69825498636373),(1223,1477234008789426201),(1224,1044961022799282245),(1225,1044961022798503973),(1226,1144000075715584085),(1227,20804755494),(1228,27917492244),(1229,114861087508179586625601596),(1230,851279847053607069),(1231,3023201),(1232,1477236208819634246),(1233,270242367599181832),(1234,1130506872711053460),(1235,1148554809748234424),(1236,2531609),(1237,1062975421308764229),(1238,756674562896945192),(1239,828761849185280148),(1240,197368176328774),(1241,3221430292),(1242,572013783364026406),(1243,18791702553),(1244,9445881522749001547966),(1245,117661570228358),(1246,95668787273862),(1247,153933305774085),(1248,102767107193236858792738836),(1249,109413085282471),(1250,188022327394355),(1251,846777897162416149),(1252,21542150152),(1253,10920927384338228887560),(1254,29058342932),(1255,3984951637364395507720),(1256,69827109249055),(1257,188570942341128),(1258,1603372183831986244),(1259,4058770141607283261478),(1260,226506777952304),(1261,1720444885033213983),(1262,6308143861288490989028006722830361),(1263,32644723813297375276466196),(1264,1711436586065633340),(1265,9076870067985174544455),(1266,9076838540034976899143),(1267,1130506872912519316),(1268,6896653167013176954001666823831620),(1269,1657394489108856879),(1270,210562785665109),(1271,69827377963102),(1272,9076843046387410583663),(1273,126452360929364),(1274,572025877991956511),(1275,14021128846212858413109),(1276,1022420481855627428),(1277,180324470497288),(1278,1022418282630906004),(1279,1477224662806372369),(1280,1144000075715813461),(1281,56630687997990),(1282,1144031961552838694),(1283,8449437547608159789189),(1284,1612349146651205670),(1285,1657394489109307440),(1286,1022632168111845842706799779844),(1287,29058629680),(1288,572025879065493552),(1289,140754468921532),(1290,1612345298226176038),(1291,9408979023553500029150),(1292,4686036000206689370148),(1293,210015244755054),(1294,3547184),(1295,1130533264211607716),(1296,15384967400829514850324),(1297,9445881522749001416894),(1298,991273),(1299,210015244525659),(1300,1837526928593731665),(1301,139104060145843),(1302,1657385142790520909),(1303,1612349146651205673),(1304,13577943186407525318704),(1305,24696938544),(1306,1603336999258464292),(1307,1153060607526084765),(1308,24763375624),(1309,153937332346899),(1310,1010265462214946821300141334608),(1311,2539579),(1312,2539539),(1313,1878082963934691396),(1314,227055460081702),(1315,2539603),(1316,846776247694557221),(1317,1139548157295329328),(1318,140754468438203),(1319,1612345298024710185),(1320,1720444884026662943),(1321,29058474009),(1322,563005484462972945),(1323,572010484359102495),(1324,3800421137434477273108),(1325,1612358492500041798),(1326,12101519022650443505689),(1327,202326045212752),(1328,24696938576),(1329,6896281737849483886245687123681286),(1330,18790817817),(1331,3137817),(1332,238050575900698),(1333,23690469470),(1334,208924121587772),(1335,1711437685778587708),(1336,14020660528478205673532),(1337,136347831435361),(1338,1720444884831576111),(1339,1720444882952527919),(1340,25636626539),(1341,1720545490481061935),(1342,195720251220004),(1343,1139542110049312935),(1344,20804149295),(1345,1612464595372122159),(1346,1261054627659587589),(1347,563016480653590596),(1348,1612345298024915023),(1349,66522131365896),(1350,25300246536),(1351,8120377352),(1352,1603340847884836932),(1353,195719848370212),(1354,9445872479811256221844),(1355,210015244607582),(1356,1603340847750348851),(1357,15053020595191357734983),(1358,8120377364),(1359,2621629),(1360,107603843818215887296282692),(1361,14094897809208564785231),(1362,13134644785964523167780),(1363,21475860539),(1364,846776247694688277),(1365,1026940575633997924),(1366,20736843796),(1367,881490688558545369538071666756),(1368,195720251220036),(1369,210015244632123),(1370,1387164214124453908),(1371,981902380337037398),(1372,9408947493957323702462),(1373,3547196),(1374,4026736660),(1375,227057674862686),(1376,154486752968712),(1377,1477236207812411397),(1378,1720506457818873950),(1379,238047019081735),(1380,180333127974920),(1381,2941239),(1382,14942434715138039472204),(1383,1878047779361161236),(1384,229255355867204),(1385,1148557009912430780),(1386,6510329897),(1387,69825498259487),(1388,3221430280),(1389,1657393389127729200),(1390,125350835462169),(1391,103366442524835),(1392,14462706768234515324934),(1393,609136625549340423124380074134),(1394,4612149944720183410756),(1395,3383346),(1396,491570),(1397,1007676),(1398,5132058759699407531524040141357188),(1399,74357498236005667501834374),(1400,6912606249),(1401,77380661420849021262217422),(1402,7564011834922329342097),(1403,572017632325533727),(1404,15053002578593220976646),(1405,1585447395251576900),(1406,18790686727),(1407,153937064288281),(1408,812187196989031197201966596121),(1409,13209454080476299665487),(1410,170431214927919),(1411,6287809451552326234636451158573060),(1412,1612345298024800335),(1413,180333262274628),(1414,70124486700627637159239705),(1416,1585320400517718047),(1417,9408961004756541432034),(1418,8120967262),(1419,6936791021115223023769),(1420,188574767833182),(1421,14021128846212858413116),(1422,1477236208819552264),(1423,1603411766250586180),(1424,1657384043010195473),(1425,196819494387791),(1426,210015244574814),(1427,9076870068535266394183),(1428,8376949635118120984725370406797356),(1429,1153058409375654072),(1430,572013783833829458),(1431,1585320400987488287),(1432,76473708526965700814635093),(1433,1062977070912282788),(1434,1121527164602982497),(1435,1121526065091354820),(1436,1153058409308528824),(1437,210563859578960),(1438,1148557009912316094),(1439,3800484189481279455252),(1440,180324470562833),(1441,9445881505702812721327),(1442,226504764604424),(1443,1603340847884836900),(1444,69827377963118),(1445,188023401275411),(1446,991279),(1447,8120582182),(1448,8523817054),(1449,991285),(1450,13209264929288661360678),(1451,153935184896025),(1452,671084178938839065),(1454,1121523316177100897),(1455,25692699239116721896177684),(1456,616568497025439369822693802118),(1457,8449455562006065258644),(1458,21475860533),(1459,1387155418031472669),(1460,70126147096801536703266948),(1461,45943830283361617287807000),(1462,2809906),(1463,9335178538108174377117),(1464,23018545172),(1465,9187325324955051303060),(1466,210579428720727),(1467,1612349146651181143),(1468,1024053),(1469,1612349146651205719),(1470,51680402202650),(1471,9335097462319832400004),(1472,4058770140507771895876),(1473,180875501912134),(1474,391858252256149512),(1475,18790686737),(1476,77380661420850670529659086),(1477,311992929976338370547801489438),(1478,24092491814),(1479,4685936918815998263337),(1480,1126035161941164083),(1481,1878068121400131637),(1482,76775866388575340004229286),(1483,188023401275474),(1484,8560329707622390735017),(1485,1544804498089484358),(1486,24696963089),(1487,138554371571901),(1488,202317522141225),(1489,22079307824),(1490,193529012559952),(1491,195719848542285),(1492,572017632325910608),(1493,70126220762165797121491079),(1494,69825901346857),(1495,21475074069),(1496,195719848419405),(1497,208915598770235),(1498,68008866462291280396451976),(1499,15054128489496455135322),(1500,1153045213624926303),(1501,9408839397120100843670),(1502,119860593524820),(1503,815235655193903188),(1504,139654017433777),(1505,8449455565305607004329),(1506,9408911461862038323398),(1507,1837526928459415628),(1508,42040709774929214065692443350488227976),(1509,71335183677961894102401192),(1510,71335183677961894706446504),(1511,262472608100405039658971807788),(1512,981897982155882520),(1513,188037292867671),(1514,27716730967),(1515,9445872513896787853474),(1516,2793783),(1517,8449626711987856973988),(1518,1720563082667499607),(1519,15033098265),(1520,139652338819167),(1521,9408884439712303276198),(1522,170980367065173),(1523,51682885673013),(1524,9408979025203304448222),(1525,202315508604967),(1526,76776087826073664924418232),(1527,3800470679781909250086),(1528,911161349673182041492402323532),(1529,4686022490508124471376),(1530,9335097462319832539309),(1531,1720444884026613847),(1532,210015244722286),(1533,314468810017979606455237853228),(1534,563017030409093168),(1535,1153060609606647981),(1536,193520556818509),(1537,1121524411662123108),(1538,59152836575139768046038293449271525420),(1539,136894969708568),(1540,55617081717386495296479377),(1541,30829305680793252013326340),(1542,1571814550109012044),(1543,307041169597786376019986972700),(1544,6789194545579271716903),(1545,3137596),(1546,161079661477892),(1547,1148557009912447198),(1548,1720444884026581071),(1549,572017632325910576),(1550,202317522280496),(1551,136905774579814),(1552,1008926177124515936),(1553,32039854985043494433767428),(1554,1477234009930588228),(1555,140754468831411),(1556,71939646596761015184359593),(1557,1697926886695206991),(1558,30226798337552225449451541),(1559,103915929854108),(1560,8560329705974398263431),(1561,69823915520285844989608071),(1562,572025879065337881),(1563,69827377741911),(1564,1540300897388216351),(1565,117661570228361),(1566,572025879065829446),(1567,572025878663061589),(1568,170431214952489),(1569,210015244755047),(1570,1531279404348096532),(1571,309517956961044677848734318638),(1572,1612349146651090995),(1573,32040039452484234213965868),(1574,1071984270166507591),(1575,14093884496543895789647),(1576,15385039467769401614361),(1577,32039855025580842439712786),(1578,815249400095998013),(1579,25300918313),(1580,12101519022649772417049),(1581,59485103001838241747684602689913765892),(1582,32039670517576919016423430),(1583,563016480787832917),(1584,188037292810310),(1585,25300754502),(1586,1121520016099434630),(1587,32038674262799146375233540),(1588,10773132750418941878293),(1589,1603336999258267693),(1590,13134536697925339521029),(1591,623978001639660807331530440857),(1592,423386199433322521),(1593,69825901289557),(1594,1842030525804879918),(1595,1319612968828518444),(1596,2539699),(1597,1112492474403037348),(1598,1333091880732491801),(1599,1333091880732368901),(1600,1652879341253935148),(1601,202317387915335),(1602,227055460081749),(1603,274854729056008854737420501036),(1604,210015244501039),(1605,1441181021038223381),(1606,1657394487230062640),(1607,153937332379673),(1608,843817),(1609,1711437685778645052),(1610,69825901371479),(1611,202317387923497),(1612,1477224662806372377),(1613,3547189),(1614,3137589),(1615,21475328045),(1616,21475860525),(1617,227056064061522),(1618,6937351639313083246339591038926852),(1619,32040224014508262012059719),(1620,1639378441399468076),(1621,1783494179029688398),(1622,262474117818675876615743135750),(1623,111225750674510507476910108),(1624,846783026726225688873306333205),(1625,1477228511097069575),(1626,37782842955549638622494724),(1627,188022327492615),(1628,9408979015306290380975),(1629,76473302878739515617616004),(1630,77078356079854138502127764),(1631,1035947774888738918),(1632,101167217795220),(1633,6896328782291059824829048933490694),(1635,180325074911300),(1636,202316918161453),(1637,227057674961006),(1638,9150287705672744869909),(1639,1819512527668027438),(1640,756690507694317608),(1641,8264952076524132671509),(1642,5192928284428645743145361986011298),(1643,77078356093389130800758808),(1645,1603338098971279396),(1646,633902378470167534939766292628),(1647,5192928284427870871782033651474580),(1648,810733705034899477),(1649,8412526029114077519893),(1650,175938975277281),(1651,9408960999808268959913),(1652,725163654659670032),(1653,1116958684795887703),(1654,9371648634557662142485),(1655,309517049676330112222100832300),(1656,107603696131604037501624356),(1657,702645110458007573),(1658,8264843990133075779605),(1659,1116962534630088791),(1660,6896281735733863701920082846433286),(1661,1139548161390158012),(1662,574468863360720706075104714918),(1663,1153058409308160169),(1664,9335097462319832473769),(1666,315813277092943392066394477216033046822937),(1667,2555893127110192712970039590158366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752834,get4 s2752834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c6668abd0dfd 0x20040b5826d051e 0x43c03d40db8156 0x3aa03dc28f0176) (w 0x167c1508a4104b6 0x42c597832b10da 0x17a42d38645021a 0x206c1da83a70bfa)) (q (w 0x36c1ea880f0c6a 0x21b206dc0ab0e72 0x126424d82470b66 0x3ae2a18069164a) (w 0x91a064c0c901b5 0x329c0b086190bc2 0x36e65b8383172e 0x18643608c430bfd))) (q (q (w 0x16d406d862d126e 0xf8c4a040db8a12 0xd8c06d8cab02d7 0x254a06dc3ad077a) (w 0x2e5c16287ef02ca 0xcae3b28363107a 0x1b741ad8201030d 0x54447087e50286)) (q (w 0x18d42fe85e9048e 0x73c06d88030656 0x2674142828b0412 0x8f411c89fd04da) (w 0x50c3b2816f0176 0x36e1e0871d0fca 0x17cc05388211419 0x9b439c82a1157a)))) (q (q (q (w 0x22ca195c6ff06c6 0x21842cd8335926e 0x9041adc5e10bce 0x8d404b82090743) (w 0x36c37f832b047a 0x2ac3f28143077a 0xb1c5a240db8192 0xe8437f432b8662)) (q (w 0x8d404b80bb0412 0x1ce21d0c28f047a 0x9b448581cf01d2 0x1c741df8765047a) (w 0x2ac3f281430742 0xf9c58c880e81d3 0x19461987ef0e72 0x50c07480bd0f52))) (q (q (w 0x2ac3f2844f1002 0x1b242428c2681d3 0x8e466f83f507e2 0x2d0a2cfc55b0286) (w 0x58c3a381871792 0x21cc297890b090a 0x1942ad85130286 0x200c2cf80bd0f52)) (q (w 0x113c400876501d2 0x8d2074c0ab0fca 0xd6c59882410412 0x3a466686ff0b3f) (w 0x20043f281430742 0xa3c34440e98156 0x16ce24381ac8743 0xe84344c3b50e39))))) (q (q (q (q (w 0x25c2cf49418286 0x2004344828f047a 0x1f644a080ab0dfe 0x20043f2814301d2) (w 0x14a40d640e98156 0x32406d80e88b3f 0x2f0c4fc859e8193 0x6340c881d71216)) (q (w 0x20e42a3873a81b7 0x306404e40e99036 0x24dc35f8379196e 0x199c336866b10c2) (w 0x276166849314b6 0x1cc22cfc3970191 0x25062cf89f5187e 0x283622b84a51625))) (q (q (w 0xf4620c83d10cb1 0x28343e9840b059a 0x2c3e15b87dd08ee 0x8f44ce89fd0766) (w 0x2c6606480bb1982 0x5940368201031d 0x1e7c20886d508ae 0x3304209899d161e)) (q (w 0x2c3c0d64b318176 0x2cc411b84df042a 0x330434788130d06 0x4f41d982b70176) (w 0x3244a08b19024e 0xecc41b49418b3e 0xbdc2388574906f 0x250441b44719012)))) (q (q (q (w 0x19432748098b3e 0x115c3f8494180d6 0x13542b088a90e92 0x14e405d87db0472) (w 0xf4c4f68540961f 0x33c4074865893db 0x49c20989ed0986 0x3a63ed8363161e)) (q (w 0xb341748ca30c09 0x28344ce49ed86c6 0x2c5a587c23d13fa 0x2c664ce81ad042a) (w 0x2f8c67882c5110d 0x2c6450681650812 0x115c5878127027a 0x20141aa89ed0fe2))) (q (q (w 0x15543b480bb01d2 0x1f6c30587db0826 0x3a6064859f1012 0x109c2cfc31b091d) (w 0x1f4422c88098852 0x8f44fe828b0766 0xecc3e848878176 0x3241cb88870286)) (q (w 0x1d8c213488781d2 0x221c1cb8836961f 0x27d439948378192 0x267411e48878fd2) (w 0xed43ed4b318176 0x75c598871f072e 0x113c4a08191031a 0x1da43f384590286)))))) (q (q (q (q (q (w 0x3a606480e9106e 0x1c4c3e982b70139 0xed438b409d86c6 0xb345cd8806906f) (w 0x2741e98363106e 0xf2449d8658813b 0xbe423a8b890832 0x24ee2ac87710a5e)) (q (w 0x1f7415b840b059a 0x8e426d83630fa6 0xed449d87209283 0x12c420c493b86c6) (w 0x2d165bd8b4385d2 0x20dc20582cd1275 0x2744a0893b856e 0x136c1d084571283))) (q (q (w 0x2d825adc239072e 0x25040b2818d00ca 0x135426d839716b6 0x8f44fe82391216) (w 0x25061d0837b1982 0x1886166862106f1 0x2d125adc2cd14b5 0x111a5cdc40b059a)) (q (w 0xaac18082af1782 0x22ac0c8818d02ce 0xe8404e845701ba 0x2f0e29c80bd016a) (w 0xe845e184e70139 0x2f0e41b87d2813b 0x1994295865f1736 0xadc1bc861f0c4a)))) (q (q (q (w 0x194a5cdc09706c6 0x3742ac818d02ce 0xe845cd84570a0a 0x1f725cdc0bd016a) (w 0x134427284e71276 0x25041cb809d1736 0xd8c5cb409d8742 0x25061da87d09277)) (q (w 0xe845cdc715072e 0x30662fe868c9793 0x2eae6018bab0fbd 0x63a04ec09d1791) (w 0x2d845e4c1dd00ca 0x2c5c0b284df0892 0x1cd258cc28f1632 0x227c4f44c338eb2))) (q (q (w 0xd5461945318a62 0x227c2ac87f2913f 0x1f4c5e1828f0a62 0x32407782b706c6) (w 0x2741cb812701d2 0x2c6244fc0c901d2 0x2c6622b813d023e 0x206c1988cb718b9)) (q (w 0x244450841d0cb2 0xdec5b0867b0812 0x392048c2b706c6 0x244032818f03d6) (w 0x1122048c2b708ae 0x30ce29f80e58922 0x9b4143811d0121 0x1c4c0a0813d024e))))) (q (q (q (q (w 0x15643ee837b1632 0x2461cb84570a0a 0x20a261fc1dd031d 0x6b408e867b1792) (w 0x24411b8215042e 0xe5c0a0813d023e 0x1a0c664409188ae 0x2f2632c88131652)) (q (w 0x2ca422686051615 0x108420e847b0812 0xd8c1d883a71792 0x4741aa83d3056e) (w 0x2c2e09e8127050e 0x7742538cfd0899 0x85401381ad023a 0x2654585823709be))) (q (q (w 0x156409e811f0122 0xdec58c84570a0a 0x324074809d113e 0xe5c1da87d28123) (w 0x139c09380ef0e2e 0x3a443c828f0192 0x324074809d0122 0x19ec0b38c328123)) (q (w 0xf4c562467b8fba 0x115c33d8995004e 0x102430f88391786 0x2cfc45083790986) (w 0xe5c42a8363056e 0xd8c59f8bc28cf7 0x8cc1cb867b09ce 0x24404b80bb016a)))) (q (q (q (w 0x3a404e8141024e 0x1d243f440918192 0xa3c58c88550fbe 0x1c541cb87d106f6) (w 0xd8c1cb87d1076a 0x21e41478b9a8cf7 0x25042af8a1290f3 0x21e405d82330e2a)) (q (w 0x32404e80910cf6 0x14b4213409181d2 0x36a04ec23d13fa 0x2dfa06dc1431156) (w 0x36c0358065055e 0x24422c8143089e 0x1ad2048c0e90192 0x3a628489e10dde))) (q (q (w 0x26c452d42338fe2 0x9b41048233059a 0x902119c23d0472 0x19ee32f844f9532) (w 0xde461b862513ba 0x1fc437c82b708ee 0xadc310487986c6 0x25c43c862186c6)) (q (w 0x8ce04883630466 0xe0c49b86c11885 0x1f9c3ef8879859a 0x622119c3630466) (w 0x2ba244fc1650402 0x8f411c826d0412 0x1340a8818c9157 0xbb24a0c0d5048a))))))) (q (q (q (q (q (q (w 0x14fc00f8491164e 0x16b40db8409026e 0x1a3c65589e10832 0x16b615b850908ee) (w 0xcc42d689410e01 0x20e4295865f0d66 0x189431385e90b3a 0xadc1bc86290c3e)) (q (w 0x115c048816f06c6 0x8cc45580970192 0xd6c1bb89dc8b5b 0x22ae11c82090482) (w 0x11c4ce81dd0895 0x5445d582350312 0x90412287610412 0x25c1e0835b0e2a))) (q (q (w 0x1d5c37b8c371156 0x10bc22b85ad0fce 0x11e04880c90466 0x9b437c85b90e69) (w 0xb3423b83d08467 0x8f411983d18816 0x34c37c4233856e 0x18942ce865f066e)) (q (w 0x8cc04b83790c52 0x2d12119c2b706c6 0x18c4409852b0cd6 0x102c1668b970c5a) (w 0xd8c15b82330fe2 0x1db44ce8a008467 0xde45ec82428b5b 0x341404b820902a2)))) (q (q (q (w 0x227c2d6823d046a 0x20143d28a550dc2 0x8cc22b89a70e06 0x2a7c11e423386c6) (w 0xb3431a85fd16b2 0x1bdc4d38c03172e 0xd8c02382330fd2 0xdec1cc80910192)) (q (w 0x9b455e40478122 0x189432f8b1a8467 0xadc1bc86270d66 0x18843f845ad86c6) (w 0x139c27285ad100a 0x8e404b8c7b04da 0x16b6064804709aa 0xdc14f81b51205))) (q (q (w 0xde429387610572 0x17a443088270e2a 0x18d431683c10bfa 0x1fa43ef8509172e) (w 0x25c13683630fce 0x139c63d82390b5a 0x32402384d509ca 0x16b607786f8808f)) (q (w 0x20e43418a7513d5 0xef41d68b2917f6 0x9cc13e86591026 0xd8c23b8a190d1e) (w 0xbda2dcc509056e 0xb1c31c462190f6 0x32dc1c1837910f6 0x19841de881b0c4e))))) (q (q (q (q (w 0xd8c2d6868f0cb2 0x29c65245ad856e 0x21041f285e91036 0x198c32c83bd075a) (w 0x1c0c683868f161a 0x16e42d68457134e 0xff404880c906c6 0x2fac0b045ad856e)) (q (w 0x204c2f48683048a 0x11e41a784210cc6 0xb1c1ee85b705ee 0xe0c407887b0ae6) (w 0x3bc15b8363196e 0x33c22dbc0a70136 0x17a440982410996 0x1bba2dcc6350c5a))) (q (q (w 0xde445086290996 0x269c40285b90b6e 0x1c0407787f108ae 0x5bc1b182b70b5a) (w 0x11c09380910192 0x16de2f082408b5b 0x16e65cb88f11055 0x32dc167805113a5)) (q (w 0x8dc4ce81cf1816 0x277412282410412 0x30dc2dc837706c6 0x29404d80a70e2a) (w 0x14240b78363012e 0x15c24d8c0a8b73 0x35465b86b38a7e 0x187c2ce881b1072)))) (q (q (q (w 0x25bc31a47618c52 0x10cc1c180511157 0x29043b0837918a6 0xd6c1f183dd048a) (w 0x14240b78363186e 0x16e61b185b910f2 0xeb41a480510c41 0x21e617482ed077a)) (q (w 0x18cc650815f1205 0x17a42fe82cd014e 0x248c1b18b970c6a 0x1fa44d38c03059a) (w 0x16b43f386f70b72 0x11c08f80910192 0x11e048837b0732 0x21022d6c28f0a61))) (q (q (w 0xa3c38b45b9814a 0x240e04b80a50a62 0x90412284c70ec1 0x1d8631485e91482) (w 0x16e43eb494182de 0x1be448183791282 0x33fc15b852106c6 0x309c11c49038abe)) (q (w 0xde420c809708ea 0x18b409388611026 0x102c166838301de 0x3241b1855f1206) (w 0xdec1cc82b70122 0x279a077c0470122 0x3292481cb6f051e 0xb4c1d788211036)))))) (q (q (q (q (q (w 0xd8c06989230b26 0x25060d884b885a7 0x25c05289030e29 0x157c11985329207) (w 0x2fc417380d48467 0x124c17f8bf707c6 0x167429082330a0e 0x1b0431886870c6a)) (q (w 0x33fc3ef8b97126e 0xb4c38a42338abe 0x8cc3f4851316de 0x21841bc83110572) (w 0x33fc3ef8b970c5a 0xe6448183630abe 0xdec02380ef0dee 0x109a023c0910192))) (q (q (w 0x103c5cc85770ed6 0x167a077c14308b2 0x8f421484270392 0x8ce0a1845913fa) (w 0x10a421380330ec5 0x124c1828b768067 0xb4e38087030df2 0xf7421980370cad)) (q (w 0xde450380b707c6 0x1c5c61b835b1482 0x1fc43f983c10ec2 0x6322cfc09706c6) (w 0x19ac21c8151019e 0xe0c31a86310b3a 0xd8c169859f059a 0x102404b814302de)))) (q (q (q (w 0x339c119803309be 0x33e077814308b2 0x134c26a80330471 0xe642af80ce81df) (w 0x11640a180ef1152 0x244064837b008e 0x904263853e808f 0x622048c5e91072)) (q (w 0x9c4858a7f03ba 0x22a2064c9fd047a 0x6b2067c4e50ab2 0x8dc11e8215027a) (w 0x1cc2169c99d0467 0x247406b44d5907e 0x1d86020857a8b3f 0x10de24b815d086d))) (q (q (w 0x1ca23b1c47d188d 0x1e423b5c79b13ea 0x1daa481c45715ca 0x260c481878d134e) (w 0x2ac3cb87990f1e 0x1e641d98363008e 0xecc3c64903808e 0x1e5c3cc86ed072e)) (q (w 0x1daa48ec0ab008e 0x11c055879719ce 0xe6402389030f32 0x1dae1bd891d019a) (w 0x216a481cc190549 0x1e3c4c1840b1686 0x216e3d0879106c6 0x1e6c48ec83f0e51))))) (q (q (q (q (w 0x204c295885b19ce 0x1e841c1862d0c62 0x1dac1b1855f19fe 0x216e05580470f2e) (w 0xd544d082cf01d5 0x24dc2f4852b0d82 0x5bc40786350c62 0x216c3c683d30f1e)) (q (w 0x130c18940eb808e 0xcc43028c2492df 0x1e441aa89ec9363 0x3ac3cd855919fe) (w 0x2ac3cb876b1306 0x3ae023885b0f1a 0x1164453898d0f35 0x1dac42d878d01d6))) (q (q (w 0x3ae02380ab0f2e 0x1ce23b5cbeb1815 0x3ac125885b907e 0xca425c49dd8156) (w 0x2e0c19343298982 0xdec1cd49e7858e 0xa92500c24b13db 0x21645004a0783e2)) (q (w 0x28060b780ab01d6 0x274e65b82cf13a5 0x21ec17b82c71709 0x35a50cc36313a6) (w 0x181443c4a5b9582 0xbdc16389e717aa 0xddc50c805110f6 0x21e61d683bd06c6)))) (q (q (q (w 0xb9c2198a890ed5 0x19ac34380d500a2 0xe0c31a86310b3a 0xd8c42082b918a6) (w 0x91412084cb04c6 0xeb443c835b1482 0x1dae16189068867 0x2fa443cc1e7037d)) (q (w 0x1e6c2728873167a 0x1e343a283c9123a 0x33843cb84330f32 0x3ac42c8a010dda) (w 0x33924f3c16f0156 0x1eb45ea879b0be6 0x10cc3cc878d13ce 0x3ac05588590dda))) (q (q (w 0x1bb24f3ca0102de 0x210605588591082 0xd6c2eb8a4118a5 0xf8c42082b30bd6) (w 0x2ac42c86ed0866 0x79c5eb45d7873e 0x144c420cb3d17d2 0xf242eb879b09ca)) (q (w 0x10cc3cc855f0e8a 0x1e5c3c688590dda 0x1bb44f382630156 0x28040b780eb10b2) (w 0x10460544338156 0x1994122838308e2 0x29c2f988211036 0x2af415081cf0136)))))))) (q (q (q (q (q (q (q (w 0x144c299826d037e 0xe9c3cc870b0a02 0xd8c1d983b50762 0x10cc4c6879b0e8a) (w 0x3ac42c86ed0f2e 0x3ae500816f0156 0x11640a180ef1151 0x128c2758a168867)) (q (w 0xfc41fa86c888e3 0x279e10a81ac8baf 0x10ca2d6c0bb0b59 0x312412044338496) (w 0x18d431885e90cd6 0x87c20e4a01972e 0x2184409861906f2 0x286665b8cc2843f))) (q (q (w 0x179c1f18861126e 0x82c12087ad0bc2 0x27c3f64a9986c6 0xe0c1bc8c83059e) (w 0x1ac440d86230d0e 0x278409a86a90d5e 0x11dc1de82b712c6 0xb3c3f6413586c6)) (q (w 0x206c34183831906 0x27c05786591026 0x4d426189df0832 0x11dc1b182b7077a) (w 0x1fb6075813584f2 0x1aac4af84c70399 0x257e07580a904f2 0x1f924b1c1f10b95)))) (q (q (q (w 0x1fb605588010fda 0xdfa4f5c1f113d5 0x1ae45fd888d05aa 0xb56112820d13d6) (w 0x2a438189db0dc9 0x9e44f086a91072 0x1aac38146b981d6 0x2ad41d682bf05aa)) (q (w 0x1a1c35c83bd06f2 0x1ac42ee881b0c46 0x278435a86a90d5e 0x3ac23b827906c6) (w 0x14244af870285ab 0x15741cb847705aa 0x201441f873a85ab 0x1fb42ae82d50c47))) (q (q (w 0x1f9c2ae888685ab 0x26ea16ac7ed05aa 0x2e5c2ff46ab8946 0xf7430c89370c2a) (w 0x17842f382b307c6 0xd8c1208a990f5a 0x308a2ffc5090416 0x32dc09c46b5859e)) (q (w 0x208444b89370be6 0x90404f85e10bce 0x5bc10583630f56 0x1ae607582790826) (w 0x206c2cd86271165 0x2a440c85d30bb6 0x2ac35c88008bb7 0x2a447447ed85aa))))) (q (q (q (q (w 0x3ac20985fe910f 0xe5c2ed87029167 0xb5407582791166 0x157431187ed0aba) (w 0x4d43e842d58fda 0xb541d9813581d6 0x188e4a78a088bb7 0xb3c4e9803b1255)) (q (w 0x309440e880e8fdb 0x45c2b6886d0796 0xf2e1d8809f015e 0xf2c1bc86ef0c51) (w 0xd8c10582b70fda 0x1f9c16a87db01d6 0x207417443cb8bb6 0xf2e35c83ca8bb7))) (q (q (w 0x6340b6c1d702d9 0xf545f346b98322 0x257e3ed873b1167 0xb5607583cb05aa) (w 0x22321e5c4991119 0xde24edc3bd075a 0x1a1c5ce4415882a 0x24dc6588a189413)) (q (w 0x179c1f283df10c2 0x1eac4198be70bc2 0x1ce450cc27906c6 0x2a66055880101d6) (w 0x2a6255acb71172d 0x28643724ac1872e 0x20f250ccac101d6 0xe5c3804ac196da)))) (q (q (q (w 0x209454c8a19158b 0x104c09a4a1981d6 0x17fc3ee41358766 0x1164127850509ca) (w 0x14122ffc7d10dea 0xecc2ff4ae588b2 0x3ac16a8a99026a 0xb561278cfe826b)) (q (w 0x17fe0548aad1031 0x28640758279026a 0x3ac50c895e826b 0xa40a74135826a) (w 0x257e2738b609033 0x30944d082cf14c5 0x216e42d88029433 0x22cc39c4a638ab6))) (q (q (w 0x2a665f282409167 0x222c1204aad87aa 0x160414f4b0b8416 0x2c361a782f68b03) (w 0x32a4186853b096d 0x19d417b82750c32 0xe0c08b8139185a 0x1a1c49b85f3196e)) (q (w 0x9042f285e71042 0x4d4290816f06c6 0x225c1ee83e30416 0x17aa09cc0eb013e) (w 0x4e4159c3790566 0x4d4290836310c2 0x82c2db83dd07c6 0xf141bc413981d6)))))) (q (q (q (q (q (w 0x225c430893716ce 0xd8c12085e10bce 0x16ac2c343c58416 0x16de0558cf68a77) (w 0x2c6e0af82d71255 0x22ca590c1ff1641 0x2b02593c0eb0156 0x18f43f78b3f859a)) (q (w 0x1c7410585b71006 0x1d9409a80eb015a 0x16de1e480ab0fb2 0xf125a1c3dd0789) (w 0x3ac2db873907be 0x2f9c05581350a42 0x98a1e2cb2701d6 0x18417845b787ce))) (q (q (w 0x1614657830d03fe 0x159c295868705ee 0x20cc3f685e5022e 0x4d4290816f06c6) (w 0x27c10583dd07c6 0x2b409c82b7015e 0x13543ee413981d6 0xf142af855909ab)) (q (w 0x15642c74585826a 0x161609a83c50b0a 0x2f9a2c7cb2f0e79 0x1cf22c2c0eb0b0a) (w 0xe5c3e947ed955a 0x17aa593c24f19fe 0x2a409c4b45869e 0x4e63d683d301d6)))) (q (q (q (w 0x4d42908b4301d5 0xd8c55a4b598272 0x2d865a18c70956b 0x2d645968b270dc9) (w 0x20fc2c283c506c6 0x4d429080eb16c2 0x2a8209cc98d0272 0x141c5504b599026)) (q (w 0x2ad210fc813043e 0x12a45c44aa18152 0x23a43ee44a997d2 0x33843748612956b) (w 0xf245f34b6199a6 0x8746698b611972 0x2dc665c8bd696db 0x14cc3d5c26d0f55))) (q (q (w 0x2c9c37c8b6d16ef 0x2fa255acab50a26 0x23645bd83c90922 0xadc10f862d0cce) (w 0xb3427283630816 0x82c59f8ab4843f 0x93c67f873491b3 0x82c55683fd0732)) (q (w 0xf142c2813911b2 0x2ad61bd80eb026a 0x2364593c20b0fd9 0x4d41e285850272) (w 0x2b943994b3f81d6 0x82c55684e5049e 0x2ad459f821f0732 0x4d409c88d907fa))))) (q (q (q (q (w 0xdec2c283c501d6 0x12dc4cf8400826b 0x3ac41281348273 0x16164b08380826b) (w 0x236637583970eed 0x258609782b71139 0x267e3e98b390fa1 0x9ae224826b088d)) (q (w 0x288a1abc35713fd 0x153e289854f0682 0x2222298c2b70a61 0x222611e8b730846) (w 0x22823a8c75115dd 0x25864b089ff8996 0x2542455c8ab101d 0x258255ac2c502a2))) (q (q (w 0x2a624b0c12f056e 0x12142974b3f87ce 0xb601689a496ff 0x1f844d2c2b713bd) (w 0x2e660ab858493bf 0x22325cdc20b167d 0x2f0e1a58bab8936 0x150424d849912dd)) (q (w 0x10a24b7c8b10a86 0x8a25e4c4251976 0x204c55742299352 0x94459549a9856e) (w 0x1bdc2db8732955f 0x1a643880689657 0x6f65e581bd084d 0x1c9a5ecc5b70e4d)))) (q (q (q (w 0x316a5f2c20b155a 0x83e265820f041a 0x1cc25c7c2cd171d 0x21745104bf79736) (w 0x2176318852b0c5a 0x233a601c3fb17d1 0x233e00a8123024a 0x20ca60cc6ad0afd)) (q (w 0x12b44dc4c259042 0x309e1ea87269373 0x23c04481db0409 0x76e59387dc8113) (w 0x1ade54b86b714f9 0xa9413a8b290be5 0x25c2593c3d301f2 0x54c46a4971930e))) (q (q (w 0x88c64285d291ab 0xd8c5cc8573199e 0x2ca646a820b025e 0xf2a585c1fb1615) (w 0x1adc59443cb8936 0x2bc04f83d3025e 0x2e665f287768d6f 0x16ca2e0c26d0b81)) (q (w 0x15640ed45b38a2e 0xc3e187867283b7 0x2bba5f2cba10972 0x1c3a84c2d858a) (w 0x11d446e8ad2988f 0x201c1bb85da91bb 0x176e1aa8363059a 0x2862624cb2f0e4d))))))) (q (q (q (q (q (q (w 0x21841aa8363056e 0x286632488f50c8e 0x129462dc1bf0a65 0x312450c8779166a) (w 0x1c2428987410efa 0x223250cc355076a 0x73c0fb8495041a 0x6fc26084b7044a)) (q (w 0x1774343847504da 0x18d4318852f0a66 0x201c2ed83b1074e 0x1df41b18a190ef6) (w 0xed438485130e82 0x2c2c3c28c2706aa 0x49c4c884fc900f 0x9dc06c88c70b2a))) (q (q (w 0x2aba4c8c05f03f6 0x25843f48453072e 0x201c3ee888706c6 0x144c3d58cfa910f) (w 0x1eae1b189610fa2 0x2c39f82c316d1 0x2dfc62d84530246 0x103c58984a50a26)) (q (w 0xb8425d4a1988a6 0x1a1c59b837f08ea 0x174c2ec82b11036 0x9dc1058b6716be) (w 0x231a25dc3630e26 0x1b8c02f895d1326 0x2f422e9c1fb06c6 0x264466b83f116fe)))) (q (q (q (w 0x286425d83970ba6 0x103c58984910946 0x144c0fd87ab08a6 0x1ab42f088328977) (w 0x1f4415b885104da 0x1eac1cb8b6c8f57 0xe5c38947ab8152 0x1eac50c88c799c2)) (q (w 0x221c40384bb015a 0x25763ab8bd68977 0xd8c4ae87ab12c1 0x1d4c5eb47ab8a26) (w 0x335c4c885d29327 0x2cf42898993072e 0x103c2738be9094a 0x231a2e9c4531432))) (q (q (w 0x1eac50c85d3015a 0xf245f48b3d094a 0x201c27388870976 0x14cc2d985368977) (w 0x2a843f945b3837e 0x201c3ee88e90976 0x14c0ad81788ba7 0x14cc0e7826d025a)) (q (w 0x261c2ee81290b66 0xf24420412d8c6a 0x4b43d5c37f02b7 0x1d4c3ea87d3059a) (w 0x258427285130fa2 0xf24131484186c6 0xbe41cb8b890dee 0x1ba2443c5130ee2))))) (q (q (q (q (w 0x4b41bf48c784c6 0x98c37d86f9059a 0x144c0fd8363118e 0xc0c4678612825b) (w 0x2fa459e8b8903ce 0x221c1cb812d0792 0x144c1bd81fb1082 0x4b61b1896109ca)) (q (w 0x4a45b382b9041d 0x18c42ee8a210cd6 0x1eac13b86350c5a 0x1f5438987d3059a) (w 0x139428983630ea6 0x153e2a789b8841f 0x18d23d5c75b17ad 0xb341bf884191fe))) (q (q (w 0x144c1b1854f0f56 0x30bc43947ab89ca 0xa4a3d5c20f0f56 0x21cc5ff829384c2) (w 0x2cf45c482f90a26 0x4b410787ab0792 0x21045cb412d8a26 0x12a2107c3630fa6)) (q (w 0x144c5b08be70792 0x83c1cb80a909ca 0x201c25d85d3025a 0xf245b88b3c825b) (w 0x1ddc289874118e2 0x83c1cb86ea841f 0x2a84375420f8eee 0x83c3bd8777072e)))) (q (q (q (w 0x4b60968785100e 0x1cca107c475192d 0x7ec1d883a7164e 0x12a61b189610fc2) (w 0x12441aa81fb1299 0x12a425dc3d3166a 0x1fac59387348953 0x7ec3a483b1074e)) (q (w 0x2f92254c4a906c6 0x18942ee86870252 0x2cb22e9c1fb0c52 0x2fda3d5c7d30b8e) (w 0x2caa254c12d0952 0x2f22403c36312c2 0x221e00388418586 0x201c463c453155d))) (q (q (w 0x201e2548397025a 0x14a2467c05f1345 0xaca0e1c4870386 0x14a61f183dd0ba6) (w 0x16dc1b18b2d0e69 0x28cc3f187ea8ba7 0xaca3f1c46708d2 0xf8c1ee836301a2)) (q (w 0xff4290805f0ba6 0x3460fd87e301ea 0x1be424985291659 0x14840fd87e301a2) (w 0xff407a836312c2 0x82c5b340d1872e 0x9dc43545298e2e 0x7ec63987170a52)))))) (q (q (q (q (q (w 0x4b4254880701a2 0x32cc40e891681a3 0x26c417b8117059e 0x1f841bb83b1074e) (w 0x2ca2254c3630d6e 0x1f54294c09f015e 0x12a42e384a90fa2 0x174c25d8bf68ba7)) (q (w 0x245a25dc12d01a2 0x45c66782cf10ba 0x26c417b8611039e 0xddc1d883a70b66) (w 0x12a43a4875b0e2e 0x7ec3f180ad06c6 0x4b41b184bb0f56 0xf9c46544a981a2))) (q (q (w 0x1bec67185290977 0x34409688c70152 0x2cb2294c4a9072e 0x2a41b186f90976) (w 0x3442548529072e 0x2f6437540d1825a 0x2e62096c12d01a2 0x34409684a9872e)) (q (w 0x2a425486ea825b 0x163a068c0d1025a 0x12445d0868b0c9a 0x12644ec412d966a) (w 0x333a254c3490662 0x1d6439344bb83e2 0x1ddc1aa85590f0a 0x34658580d10abe)))) (q (q (q (w 0x17f434388dd192d 0x14a60fd86290c4a 0x1ca22c7c4131381 0x1a042f4881b08de) (w 0x2cd42488ba10d1a 0x1a1c10788468ba7 0x1e841aa837f0c62 0x270235bc521125e)) (q (w 0x1adc1aa85290ba6 0x18ca3acc79b06c6 0x1e443d087ab82b2 0x26941f288948fc7) (w 0x132c108815307be 0x1ca41208245101e 0x18a430f85e91036 0x163e3c983630b1e))) (q (q (w 0x2cf44a887471375 0x211c5eb8151090a 0x1bb425184a50302 0x114c20783971626) (w 0x1e343f1858f0f1e 0x14841b1837b0eb2 0x144c3b781fb0e8a 0x163e068879b0ab2)) (q (w 0xbf40df84a51805 0x14cc3b8870b05f2 0x1d141bd85d3076a 0x1e6c27285590a26) (w 0xd8c35b835507fa 0x1ade5ea85928ba7 0x32e41e4870b81ae 0x1bb4670805f0c26))))) (q (q (q (q (w 0x132c5ac47478e8a 0xadc4078a990c5a 0x1f8c1cb87468eb3 0x1e6c2c785d30f1a) (w 0x163e068876f06c6 0x29722e9c9691311 0x24723a3c1fb1746 0x1e5a068c58f01a2)) (q (w 0x321a2c7c0d11166 0x144c5bb47e3892a 0x1e5c2c787d90ab6 0xb022c7c0d11006) (w 0x1a443440b98172 0x306a160c29f00d3 0xf4c1d883a71756 0x201e13782750952))) (q (q (w 0x14841ee884d0565 0xd8c40382770952 0x1e042c787ad03f6 0x12a606887f50f2e) (w 0x163c25481fb0581 0x33dc06887970f02 0x892160c0d10b1e 0x1e02112c20b10d6)) (q (w 0x12a606887971616 0x2b8a2c7c3f71775 0x4443e4480789de 0xb4e66082d28f93) (w 0x8ca40ec3db12e9 0x11943b1423395be 0x211e23288948ec7 0x2d523f1c4670fc5)))) (q (q (q (w 0xd24195485d82ba 0x32612580c88657 0x1ffa189ca7d0625 0xa3c44747ff83f2) (w 0x32622b80c8911f 0x170444ac3b50dc5 0x22ce14788548b83 0xe5c3ee846f0e79)) (q (w 0x167440d856f0e06 0xde4314861f0bd2 0x171239ec3630f4a 0xb144a8815103f6) (w 0x166440d865b0706 0x4b2463c56f0b26 0x1c0c1cb87dd06aa 0x4b61b1873d118e))) (q (q (w 0x1c4c37a82b70b71 0x7ec42a85c10fa2 0x32e4622895c8b83 0x16541e488611446) (w 0xd8c02f856f1156 0x1cf62ac851309ce 0x335c37b83c90eb1 0x144c45985c10e7a)) (q (w 0xed438a45c18ab2 0xd542948c450e7b 0xf245e9452986c6 0x206c42a82870f46) (w 0x3114314861f0bd2 0xe5c45985290fa2 0x156427383630b82 0xe0c55a85c48a53))))))))) (q (q (q (q (q (q (q (q (w 0x164c2cc881b0cb6 0x242c43945c18ade 0x7ec2e086e90eb3 0x2c4c12684a50732) (w 0x14a4229840f114e 0x4b61b1837b025a 0x9342d6886311b1 0x18a42ce80d30dd6)) (q (w 0x15641b182b7188a 0x12943ac83988a53 0x103c4538b13049a 0x1d04294877908a6) (w 0x3441bd812d0f0a 0x5641bd8a04825b 0x98a294c7f30f0a 0x144c272875b02b6))) (q (q (w 0x124460b415b8ab2 0x5640c142638792 0x224c371415b82b6 0xa3c41b45ad876a) (w 0x1be41cb87d310a2 0x56450145c18ab2 0xe5c3e845c18b82 0x56c2e048c78dee)) (q (w 0xa3c431415b8a52 0xe5c3bb88510b83 0x1dec16689230dd6 0x4b4294855902b6) (w 0xe7c2f5412d81a2 0x14a641f872682b7 0x314c3f089510fd5 0xe0c0a88379058a)))) (q (q (q (w 0x206c62282451482 0x164c1ee88611042 0x15bc52c88ab0b2a 0x308a428c36300be) (w 0x3112455c34f00b2 0x7ec4c687d1109a 0x2d7460d484d86c6 0x232e0fd873107a6)) (q (w 0x213246ccacf0be9 0x1cd2426c83f1196 0x26d2465c83f171e 0x213446587d302b2) (w 0x20fc372484d86c6 0x213442883971197 0x3aa096c12d0a52 0x1bec09a484d8f26))) (q (q (w 0x11ac23484ce90a3 0x31c44198b430bd2 0x1ca44c683630416 0x4d22dbc5210b6e) (w 0x11a44ef48dd8ffa 0x4d247fc13508ca 0x3114312865f1562 0x1e4a48ec363056e)) (q (w 0x4d2491c135104a 0x2474096492f8fc2 0x257609a812c929b 0x1bec3fe824f114d) (w 0x248e096892312ba 0x25344918459125d 0x157c1cc4923825a 0xd8c22c88fe929b))))) (q (q (q (q (w 0xf4c35d8a9691ff 0x11a43c987d51726 0x248c1b1813508d6 0xe5c428495d825a) (w 0x4b449185b712ba 0x27406e894c8b6f 0x92c06d81430866 0x27448e892e813b)) (q (w 0x4b42db88ff06f6 0x1fd41e282c0813b 0x27442d40db813a 0xb065658438825b) (w 0x10e617488ab05d9 0xe042dbca1d0c69 0x1e0467581fb06c6 0xa7247fc09d1157))) (q (q (w 0x17f42d3873901f6 0x7ec1b183810c6a 0x144c449871d0f02 0x4b447f87d90ab6) (w 0x164a06dc09d01b6 0x320425048c99192 0x290465b8cf8923b 0x17d4410881b10c2)) (q (w 0x1eaa491c3630be6 0x9b443947ab859a 0xf7c1f28923053a 0x23fc3ec80db0e72) (w 0x2743fa878103f6 0x2743fa83c5025a 0x1a603482a0813b 0x223206dc1eb1821)))) (q (q (q (w 0x232c381412d8a1e 0xe9c3228bb6853b 0xf961b183811036 0xf9431a8ac710f5) (w 0x296a1f2c3630702 0x1e1402f835506ee 0x263438148cb931a 0x232e04e84d51196)) (q (w 0xa3c5b982090fd9 0x13544c68097132a 0x216c04e88cb01a2 0x1ba4052870689ab) (w 0x1fb61ea8cf28e0f 0x16b4052871907c9 0x144c04e88b30fda 0xf9626a85590952))) (q (q (w 0x8f2018c2870061 0x242c0d6886f038e 0xed42c645ad9982 0x9140a681570036) (w 0x82410985e90472 0xf241c08a990c6a 0xc42d6819b0f46 0x1394066821d06c6)) (q (w 0x53612680970ab2 0x1fb62ac84e50f45 0x1fb4437c3c915a9 0x14140a68889050e) (w 0x27404b83e5049a 0x13542ac84e50952 0x2944498708829b 0x12a4289809d0dd6)))))) (q (q (q (q (q (w 0xf960a684d50ab2 0xd8c3bc85c10a61 0x1fb41e485da8a63 0x222422982870ef6) (w 0xf9412685050a62 0x25c2728559029a 0x53626a84a9013a 0x20c21f2c5d302f5)) (q (w 0x14c655683d50b6e 0x8ea0a6c14d1155 0x291410485bb11da 0x22cc67a45b78b0a) (w 0x305c15187308b83 0x16b4389845d094a 0x93428280311166 0x27404b87d10b82))) (q (q (w 0x5343ec855909ca 0x2c4a018c4d50952 0xa8e20784530946 0x1fb40ba82151491) (w 0x16dc2f283c90cb6 0xa8c3e98159048a 0xa3c51b8b7f1842 0x144c04b836319ea)) (q (w 0x267a2d6c1fb0ab2 0x104c2d6824d0f56 0x2741b184a90062 0x5343ec85590eee) (w 0x71c082403189aa 0x28dc29b8a950a2e 0x4162af8b6f051e 0x7cc0a982110b95)))) (q (q (q (w 0x17842de82450482 0x71e02989d2829b 0xd3c4d4826d0e8d 0x15b41ee82f7029a) (w 0xcac0e387ad10f6 0x17c38c8715056e 0xd8c05380a50136 0x294384414d812e)) (q (w 0x157c0a641c78dd6 0x71c67983e70196 0x33b404b8105072e 0x27404b8105072e) (w 0x15ea065c0d10062 0x129c082c44902a2 0x5c5768aee829b 0x53602f814d0026))) (q (q (w 0x91226ac7ab0fad 0x20fc39a457b928a 0x135402f857b02b2 0x3d41b18521029a) (w 0x134426c84d7146e 0x1e120a6c55f16de 0x16cc14e814d0a52 0x49c0a484850846)) (q (w 0xa3c54a8537023e 0x20fc679414d8abe 0x27404b814d19da 0xe5c06580d10062) (w 0x98c1c040cb8062 0x179c3358937145e 0x1c5c0ac82450bca 0x5361b180a50e2a))))) (q (q (q (q (w 0x14cc2cd826d109d 0x157c02f81fb01ae 0x18ac67942638a26 0x231c5b58cd70792) (w 0x8741fe852104c6 0x98e2898b6f0a72 0x98c0a687ab0df1 0x2dbc1b18397038e)) (q (w 0x12943ac414d8a26 0x98e20784531626 0x98c3eb80a50df1 0x148438381c70f56) (w 0x144c5b7853906c6 0x32c1cb855f029a 0x32e018809d01a2 0x14d2068c261052d))) (q (q (w 0xa3c47d8107005a 0x169c07b810a805b 0x3de40786350bfa 0x13ac07b83c919a9) (w 0x224c38e87ab0fde 0xc404e83630a26 0x7ec25487390eca 0x200a07bc0cb0f02)) (q (w 0x32c39c80f7107e 0x42e0d3882a81ef 0x32c0188a6301ed 0x206c2cb859e8063) (w 0x32e2f985f71042 0x213207bc8510061 0xc404e80f70152 0x1fac10f87e081ef)))) (q (q (q (w 0x23742728ae5026a 0x3dc0ed824f19fe 0x2634398414d8062 0xc4426814d1736) (w 0x32207bc0f7072e 0x1fac38c84e71632 0x330410e83b5008e 0x92c1bd809d012e)) (q (w 0x1d2401880f71292 0x3dc06788dd06c6 0x1f544ee40478062 0x87406788dd008e) (w 0x22da023c03101ee 0x1f841aa82cd056e 0x119423487d50fd6 0x11c22b8459026a))) (q (q (w 0x2b4433340478062 0x1fac3f08b7b056e 0x10cc67f813508ce 0x3dc12580470abe) (w 0x7c42e840478062 0x242c119409d83ee 0x1fd41e280308193 0xc5c1614031808e)) (q (w 0xc60558030808f 0x6b207bc0bb05a5 0x22320a6c90b149a 0xb1456441c783da) (w 0xa8425d82a483b7 0x9c413d85ce83db 0x12446268c62843f 0x153441c8bf909ee))))))) (q (q (q (q (q (q (w 0x7dc11242339042 0xc4378422584ea 0x179c49b8bdc84c7 0xa76105870d1066) (w 0x134426b85071865 0x10ce645817a878b 0x1cb216fc2df02f5 0xad435a44a993a2)) (q (w 0x1cb215ac2f105de 0x17a449b86c30a8e 0xbbe01888330bce 0xbbc25dc0310f11) (w 0x13460288c0a85df 0x1356439826d10e9 0x10ca26cca9f0a65 0xfea219c5fd130e))) (q (q (w 0x257a1fdc2f905fa 0xb9420045298022 0x24dc32680d7102e 0xf5441985e70b36) (w 0x1efc39684d50f62 0x12ec177c2ef0062 0xf741b483808977 0x151e1b5838089ab)) (q (w 0x15ee1aa81fb10cd 0x1b2a131c4bb04c5 0x15ca25dc1fb03fe 0x11d44d5459f80a6) (w 0x16ce43588f28b5b 0x7322dbc20b11e5 0x255412041cd8146 0x206c23745c18416)))) (q (q (q (w 0x24c5be45d39042 0x66c2e140938426 0x176e14988548b87 0x732114c22901b1) (w 0xb020e6c20b04ee 0xb0649582430992 0x1dc2315c633099a 0x56450a43fb87f6)) (q (w 0x4c415d841c8d6b 0x1c1e1088118883b 0x1c360ac82cd0c55 0x1b2a2edc5c30bb5) (w 0x234c0bd408b8116 0xc24156474783f6 0x1ade35b80d28613 0x2e5a238c3f508e1))) (q (q (w 0x1c2a3a4c241099a 0x12145de470b87ce 0x87c15047598a5e 0x20bc5ba88c48ee3) (w 0x5c60b88b468f57 0x1912046c1eb0119 0x7c410f47ad8ba6 0xbfc2628b2c8faf)) (q (w 0x1fb656f874485ff 0x100240bcc0d078d 0x281c10f482f8696 0x1a4a418c6110542) (w 0x4408f81211812 0x21a41fc0150016 0x1cc083484d8606 0x213e1dc883080e7))))) (q (q (q (q (w 0x10d2428c35514c1 0x10921bec4c906fa 0x9420c486794be 0xc6418b8424804b) (w 0x13da43ac36110d7 0xa9a444c2cd18c6 0x28410f48ab8376 0x23161f3882c916f)) (q (w 0x2b0a463c1f71415 0x2843b848cb80ae 0x206c3a4477181a6 0x2844df857291db) (w 0x23ce04b89cc8143 0x23ee0c5822f031d 0x19ba47fc52d1799 0x1ad635a815912e2))) (q (q (w 0x13341be8acb0481 0x1eb63d68b2e86fb 0x25ba491c05f15b1 0x17c47348b99172) (w 0x1eae1f387aa91cf 0x2282497c1fb0971 0x4bc15b8227099a 0x1a6e34d84f4844f)) (q (w 0x22862ac83b30ff1 0x1eda4a2c2b71561 0x119c21a4949876a 0x54c3ca494d88d2) (w 0x255623b84b88f2b 0x111a311c15d0c45 0xcd24aec4491386 0x14ca19ac59b0c4e)))) (q (q (q (w 0x138a4b0c5150f0e 0x1e2a4b4c123024a 0x19024b7c7890062 0x204c54849718062) (w 0xa4037818e931b 0x264615b8a9080df 0x1d3c4c9c0310e95 0x2adc0188bbc9347)) (q (w 0x26a62768a16934b 0x26ae1eb84990a85 0x26c625182db1789 0x26d606b801d01a5) (w 0x26e60af82d70c55 0x26fe13e827317f5 0x165c52089b50ae9 0x27062f985f71042))) (q (q (w 0x1ee627683f30f71 0x14dc29a85130ac5 0x103c22984469387 0xea417b49cd89ce) (w 0x84401d811893a3 0x90412289b501ae 0x17a4520859d169a 0x2ff208cc4f70d46)) (q (w 0xecc32049d38a12 0x174433a848293b3 0x27761a98a2c8ceb 0x3e216ac55905a9) (w 0x114c21449df84ee 0x281607c872c9407 0x7e402e88e502f5 0x281e13c829e91cb)))))) (q (q (q (q (q (w 0x12da36fc2cd0dbd 0xac28f4a0b8fc6 0x206c4218b968a3f 0x34c2ca8593112e) (w 0xc43d840a38146 0x89c2648c449087 0x484092844c942b 0x268e1c889a2942f)) (q (w 0x47c091819d18dd 0x1b41034a198352 0x440ce81890d72 0x81e0d18121023e) (w 0x1ae60f581ff107d 0x1b3c3ab84531011 0x49408f819d0a42 0x20fe21487569013))) (q (q (w 0x8e450c8031177d 0x47c0088123049a 0xb0250cc3950e9e 0x288e16681590416) (w 0x286434883950e9e 0x2c00a86e90eca 0x1fdc46d4a2d8022 0xd2458281330a4e)) (q (w 0x208444b8827069e 0x11dc2f985f50b02 0x82c3af8279140e 0x281e4b8876891b7) (w 0x81c22c863b11b6 0x28b43a0824f0d72 0x286434883950e9e 0x4400a86e9085e)))) (q (q (q (w 0x1872103c7650016 0x48429446b983f6 0x20245034529824a 0x81c3ad85290c3a) (w 0xe543a78a190d22 0x2c00a86e90eca 0x443b342078022 0x331a294c1250242)) (q (w 0x177c1f5475b8622 0x177e1f989a887d7 0xba23b3c3db0e49 0x236e58488098592) (w 0x47c09187870475 0x1fb24d4c745040e 0x81c4d4878701be 0x27c23640df8dd2))) (q (q (w 0x81c5a980de88db 0x57c168843a81bf 0x9b413c87ec840f 0x49408f88528877) (w 0x17c51c8ba08dd3 0x1da41db8cee90a7 0xe7c150826d10aa 0x1d7c345864d0802)) (q (w 0x2a7c56949a986aa 0x26a425b84770ed2 0xd5415281f703e2 0x4400580150c76) (w 0xe7c51f8846940f 0x193421b84b70802 0x17ec41086650d0e 0x123450385f30bf2))))) (q (q (q (q (w 0x12ac20582f90646 0x115c31d8657095a 0x2c00a819d08b2 0x214c3a081a30022) (w 0x12ae24880df06aa 0x3074429c1f70231 0x1d7c279869f0d0e 0x27043a14a1981be)) (q (w 0x193410384b70802 0x17e42fd86650d0e 0x28643b28a070be6 0x67417c8323091a) (w 0x81e20980df06aa 0x17ec60b864d1749 0x11d423b8a070ed2 0x26a2246c41306aa))) (q (q (w 0x1994152843703ee 0x12dc34686810bfa 0x12b42058355091a 0x81e0d1842f040e) (w 0x19b44b389a10c81 0x5410382c91646 0x102c1aa80110016 0x12364818c1c840f)) (q (w 0x12b621386e9091d 0x19b60fd8935131d 0x1a56092811f0d29 0x333c3a289b70475) (w 0x1d7c08f81230c22 0x1d2a374c26d01be 0xac434a863b1342 0xccc1968327096e)))) (q (q (q (w 0xd54008800b002a 0x1ba41d886408d2b 0x1a1c15281f10d2a 0xe7c2fe859d12ce) (w 0x2c5435186a10d3e 0x2c00a879d09f6 0x1ae424646958022 0x1ba61ea87248d73)) (q (w 0x47c2558207107d 0xbe41618491024a 0x1db42ac8c170e9a 0x1d9437486550792) (w 0x2c00a86570d2a 0x1872103c7670022 0x114422b82c50cda 0x4400580150892))) (q (q (w 0x12ae06f81250242 0x2c00a84570d71 0xe244b4466d8022 0x285c13486b98a26) (w 0x81c25584910cda 0x54374865509d2 0x1d940d180110016 0x1ae43b642078d2a)) (q (w 0x19b42a18529142e 0x12ae27384ab0922 0x2c943b68a9f10a9 0x17f441c84ab0cae) (w 0x81c20086510c8a 0xd54008800b002a 0x1872103c6950eca 0x27643b444ab8e1a)))))))) (q (q (q (q (q (q (w 0x440058015040e 0x47c0ce84ac840f 0x2a450a44ad824a 0x1a56063838e8cdb) (w 0x4bc336889b10fd 0x81c1c887528cdb 0x1a0c52182388d73 0x11dc36784b90e8a)) (q (w 0x7ec31d8769056e 0x114c281803106c6 0x257c294874b0c3a 0x48408f81230922) (w 0x440058015024a 0x1ba635c874f09ce 0x295414a80ff0d25 0x140c3a587ed0472))) (q (q (w 0xcfc0d4811f0246 0x1c422889bb0672 0x68c10280df019a 0x1da43678745033a) (w 0x18ec35c874f1326 0x112422b861d08a6 0x48409284e70dd2 0x3fe00a80110016)) (q (w 0x2c30e8af10cad 0x8ea090c0150022 0x540ce82950182 0x6a408f800b0246) (w 0x482060c0df019a 0x3fc125861d03f6 0x486008800b002a 0x269c3a780eb08b9)))) (q (q (q (w 0x8743a9875f0722 0x1abc32e89908353 0x6a43b6850913c2 0x81c3a581210876) (w 0x5407f86570826 0x1da423b80110016 0x37c48d86408243 0x1a44008800b002a)) (q (w 0x2c00a87690242 0x2a446741218022 0x7ec3b4869104f2 0x54008800b0e96) (w 0xc5c04741a981be 0x23a14ac2c3063a 0x10ac24787230632 0x171218cc113052a))) (q (q (w 0x17dc2df833982b2 0x7ec07f8657121e 0x6a406083190d26 0x37c06680710c3a) (w 0x68c2568459040a 0x81c3a981210eae 0x540ce811f024a 0x602038c0110016)) (q (w 0x9b411d809702b2 0x47c09181a900e2 0x7ec06f80ff0cae 0x1d5c25684590c3a) (w 0x4400580150242 0x1c610387531346 0x2c038879d0f51 0x1ea2060c011002a))))) (q (q (q (q (w 0x540058071153a 0x47c0918aa90022 0x30606f80c104da 0x106207fc50912d5) (w 0x1a4208fc4c9115a 0x1c43d480c116a6 0x2e00880150016 0x172c43982730c9d)) (q (w 0xa840fb81f104da 0x35c028856d054a 0x29c35185fd0b3a 0x19e454e84f30136) (w 0xe443d486410726 0x13c41ce40118be2 0x1b242ac8532802b 0x4428980cd002a))) (q (q (w 0x2c18382fb0602 0x30651f888c80e3 0x1cac1d883a707b2 0xf24351838f0bd2) (w 0xe543d48b1509e6 0x2c15682ab0be2 0x19e2090c4ed06f6 0xa84136812100e2)) (q (w 0x308415281f103ee 0xc1c17d83010022 0x1a52038c6410016 0xd5420081218792) (w 0x4461082ab072a 0x13b418382fb0602 0x17ec326800b055a 0x13dc3d4412380e2)))) (q (q (q (w 0x17dc4578123024b 0x2764610407180e2 0xc1c17d83010022 0x46038864f0016) (w 0x1c606b89b509a1 0x290412080510e0d 0x165c2f180d7136a 0xab415581208247)) (q (w 0x48627480cd0016 0x124432b8457088d 0xaac1578543164a 0x249461041818016) (w 0x604360864d0722 0x13a4473861d0242 0x2c17d8301060e 0x494090c0110ca6))) (q (q (w 0x60642982a4824b 0x4940cec6a30bfa 0x48609087a90be2 0xe546108b150f51) (w 0xbec0908bd10726 0x49600583070602 0xec461041a38792 0x7dc44686410726)) (q (w 0x2c1421a82a5065a 0xe8c2fe85e90cca 0x1a8c34b84c70986 0x212c27a882b1566) (w 0x4845e885f10926 0x2c183830105f6 0x6a60088653024a 0x1cac1c983db1841)))))) (q (q (q (q (q (w 0xc041558307071e 0x8161bd82ad05f6 0x195c0d484e90d91 0x68c092820509de) (w 0x4845e880110ca6 0x2c183830105f6 0x26c05385728023 0x111c0f184ae8243)) (q (w 0x3ac3204125889a 0x4455b821d0be2 0x2c18382fb0602 0x11dc59b8aaa8347) (w 0x160c62241a988ea 0x19ea102c3630ade 0xadc31486250bd2 0xd245c189a0840f))) (q (q (w 0x2f42156c363058e 0x206c65b887b072e 0x9345e8431986c6 0x32cc136887b125a) (w 0xc64354860513c2 0xde404b82ad05ee 0x308400c8113040e 0xecc1e083bd075a)) (q (w 0x7f434983630be2 0x2bbc229863b056e 0x187415582af09ce 0x269432781a90346) (w 0x4455b86410552 0x2c18382fb0602 0x308418c82f68033 0xde41d983bd055a)))) (q (q (q (w 0x106432c86610c4e 0xadc00c84c30a16 0x6a457784530c76 0xaa42f882af09ce) (w 0x2adc1b181a30556 0xc1c00889a50c9e 0x1904005830105f6 0x195c0d184aa8033)) (q (w 0xbec0088ab70032 0x6600583070602 0x266a0d1c1350c39 0x209c62284210442) (w 0x6a615b88611026 0x193c2f886cf0345 0xc040088ab70062 0x68e005830705f6))) (q (q (w 0x18745cb81a10c69 0x241c22984590cae 0x1a441b182a9055e 0x2adc018864f0032) (w 0xc1c17d83010022 0x68c31d41a18016 0x190400c86910342 0x1ea405586408033)) (q (w 0xbec0088ab70032 0x6600583070602 0x17443b182810a4d 0x2d405e86548343) (w 0x81e05d8bb48347 0xa06032806b0ca9 0x225c5b380ad1179 0x20cc00240ad90c2))))) (q (q (w 0xecc40242ab9482 0x230217dc031055b 0x7ec60e406380c6 0x56420589268603) (w 0xc660938910860f 0x123219fc1fb02e9 0xb3416043a383f6 0xf5436f42c182b2)) (q (w 0x57c46480d68877 0x6d435244ab80a2 0x14454741bb8376 0xde4136811e895b) (w 0x1346430881309fa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,25389360799403214108672004),(5,163),(6,119860593524869),(8,118207298977924),(9,119860593524871),(10,15033630841),(11,119860593524883),(12,9798992004),(17,13134568224769045602309),(18,13134568224772870938629),(19,9187550532977523703905),(20,8560118009301034123397),(22,76472970621166809125200020),(24,16979255381),(25,1044961022799282325),(34,9076843046387410083975),(35,14027366532),(37,9076870068535266394247),(39,153934379556871),(42,10920927381589449711621),(49,70126220762169645747806343),(52,572008833749524500),(55,574459795310133834047684739206),(56,84628570716002654687010834),(57,846764701413179405),(61,76471347307688872239112337),(62,616568497283720817802066059390),(67,554659403773521579766935830664),(68,62870489056614781230874760),(69,515036255277526834930159779856),(70,7674566190327676338225),(72,238071984414830),(73,51679127052307),(74,12081062043),(76,2515281261344844608879709879582724),(78,224857241894961),(80,14943123723544997019654),(81,463918593931976729),(85,8120885333),(86,1878047778421514269),(88,1319623417410527310),(92,6936696433977102311557),(96,93695662135244239982149676),(100,76471347307691621823561876),(101,176477454934023),(103,9408979025202364457129),(104,12819341486),(109,6789163017631221293095),(111,1335320),(112,1108009767241474203),(114,9076843046387410321519),(116,572025878931275826),(117,761166616981053492),(118,6420241645857810899091),(119,9113736533432499347620),(123,6789217066326523355289),(124,572010483016966175),(125,1288081174568362013),(127,14095024016102882517052),(128,8043501078399339872396),(130,74357719601440902300770312),(133,14094924830807067254822),(139,1842018980395655174),(140,66527567380505),(141,8707908163813707972805),(142,1040433780048076967),(143,107603843818181802435698756),(144,1824004580007124998),(145,1896073720326619161),(146,76775866388575340004491462),(148,1387137825308483604),(150,314473948358500805854194155564),(153,1387164214124494893),(154,92915846799445),(155,10773132750418941878276),(156,495455339148984400),(157,10773348927599370608644),(165,810742502202318980),(166,9445872475962495828130),(167,1026919682631049348),(170,262474420308376188456381071364),(173,37480611550194927105835036),(176,10847144907794660253702),(181,572025877991956559),(182,126455716831366),(184,886472666585048120431806390313),(192,175929981485081),(193,2550341652),(202,572013784303648806),(204,1806001728584532012),(206,207266062876697),(208,67964488909675097606926661304665358365),(209,7896021699202881994838),(211,1612356293946564646),(212,126035128867287809649164341),(213,274854728576352975323606138924),(214,102266259734690),(220,881501563282706316697627066372),(221,8121065517),(222,71335183677961894102442152),(223,1139514621251829917),(225,9445872504003733766317),(226,102266662445202),(227,262470492037476328394541334569),(229,1067448230181314708),(230,3557007385),(233,9445872513896116764834),(237,180333263233032),(246,222122824515637),(249,1333121018059104264),(254,59378191638545),(257,810733701343911988),(258,3726634162788906508308),(259,68008866570379870677942408),(263,202326044966953),(269,1144052860663316666),(271,1819512527667970077),(274,3557138452),(275,3726683702385613021204),(276,2213847999418284015624),(281,15238055566999756415063),(297,262474118076930293647676858374),(298,74960337607122626161082516),(302,1860040527677202491),(303,15385134029617613914138),(305,139100301754455),(308,139654017376430),(309,609138438975003871652071751730),(320,7895967656007152246870),(324,13134536697924198768681),(326,9445872477612233072813),(329,860291444757594268),(330,7268809886546642665604),(332,2080959),(333,572025879535591472),(334,69825498636341),(337,1148554809681158351),(340,887298196832829572),(341,11437359643463193247748),(342,1144052852273717333),(343,124804368744580),(345,56494705102122083274512523221138636820),(346,54500498012690629842802972243997556740),(350,1603336999258464333),(352,56630687711273),(353,13691822212),(361,6789217066326523355284),(362,9408979025202297249945),(367,216195324518277128),(373,92368640614409),(375,1139509667610140697),(379,1837526928123871308),(381,1143983581094928469),(383,69825901346903),(384,202317522280489),(386,197370861035623),(387,3984960646211441074212),(388,65894242622850078675615876),(391,37480722248671019294900268),(393,881443836964103230413219414052),(396,169335864131637),(403,180326282944580),(404,202317387915312),(405,69824827482120),(408,227057674674255),(410,1932092074602209300),(411,1603350193733673028),(412,1333122117772058649),(413,26391030841369),(415,162730472685604),(427,1477234008655208465),(429,1400667318572490772),(441,119861130453138),(446,495452590235639891),(450,14094924830807067254854),(464,9334881263145278742681),(465,7382769705),(482,14094443003379419758719),(485,38387490427379883442651180),(488,4612149944720183435332),(498,3578974621465345032200),(501,262472306053458114634320543774),(502,8389599291),(503,311992929939422362203222278174),(509,77380587633862830416715990),(511,1040457421158785193),(518,222108194734179),(520,15436906723),(522,102762421355449467036540948),(523,55531847098393),(526,1603336999258103813),(536,210015244730415),(537,15975119085003753037832),(539,196819494387759),(540,6652892820489785348366992219979782),(541,56631359103007),(542,2751774745),(543,619042261483807790925434208406),(545,1121519466946756632),(549,1071984270166769830),(551,1603451898894786628),(561,1720571878760570950),(566,1787975784867209222),(567,1540401503373287455),(568,1148557008704381135),(569,2150185509078721687464053985058853),(576,1603350193599430733),(577,13429788191944442740780),(582,7382769712),(583,138554371571884),(592,13503584176538181550126),(596,69827109249108),(597,56628204478471),(598,8120377351),(599,139654017433774),(605,11275468849),(615,1945622115810689074),(616,8458398706491145397258292046274580),(618,188025011920983),(620,175939042386170),(638,15384967400829514850329),(639,20805214246),(646,1860055372158091323),(654,9076816018191502762162),(655,623993417214851918167220232325),(660,1108013067185864867),(661,3481929),(664,436896998315393055),(669,2400521),(674,9482775003198496850098),(675,188022797295635),(678,2539687),(679,77380661434359820144066734),(681,1153061708313116862),(682,1135032458745126981),(691,213856219611140),(692,1040454673118060696),(693,216055242866692),(694,218254266122244),(695,153934379556884),(696,1751958533056086060),(697,222652312633348),(698,224851335888900),(699,76171514145718916993065096),(700,393254),(701,53332622671913),(702,810733700538114069),(703,27917778992),(704,59378997100592),(706,423386199231971366),(708,3350799),(709,3547409),(710,15717068780756244143063044),(711,1148538315932745878),(715,3449113),(717,3514649),(718,3547417),(719,1823980390281453572),(720,3383583),(722,3514655),(723,3547423),(725,3219749),(726,1031448570488528965),(728,3350821),(729,3726512548007385628713),(730,3252519),(731,1387164214594281513),(732,391859901389053977),(735,3449129),(736,51682885550133),(737,1564845),(738,1333091880732508185),(739,1008876141962584151),(740,1751958535203831884),(741,1783483730447679532),(742,1769972933713313868),(743,1819512527466643500),(744,1842030525603495980),(745,227055661408287),(746,11363577184513824161817),(747,9408956494009484279928),(749,9408979025199612985500),(750,3547445),(751,1148557009174143191),(756,3547447),(757,37480611550192178326765596),(758,307041168527758110209454997532),(759,3350845),(766,3547457),(767,46733271146521),(772,3023177),(773,1134992876326625365),(774,2941257),(776,1824016129241759820),(777,9408979012004332454045),(778,1783483732595425356),(779,224307217989731),(780,1878068121400131634),(781,3318109),(784,262470492295739762519723646982),(785,4686022494356817879087),(787,3514709),(789,56630687875110),(791,69826371108912),(793,463918595878469670),(796,15053106172380236595276),(798,77078356093389130800840861),(799,140204712927353),(801,110628150043578852197384245),(806,3514721),(813,3481897),(815,3481957),(818,3383655),(820,3449191),(821,3481959),(822,454910295165706265),(825,37480722248671019093557292),(826,307042076882518952194490089516),(831,1603411766250340388),(835,3481969),(836,1116978477548707925),(839,1603350193599184932),(840,810728206269186100),(842,609133602644441523648273203334),(845,3121273),(846,83572548050968),(851,13134568224770857803817),(853,9408915964910768808070),(854,15385039458423552778281),(857,63473212966837595363248768575976054790),(858,463926292795269161),(859,51682885181460),(867,96725503109000665298771996),(868,1117012568181407864),(875,981897982156013608),(883,180329101525060),(887,3547186),(894,69827377963111),(901,572004983512440840),(902,6912925737),(909,2150175604046622859536970371399708),(913,16913375373),(923,202316515500080),(926,1026906483659120725),(927,9224493560170953719986),(929,224307687710798),(931,1333149062249390116),(932,188037292941399),(936,609138741206458775317888958598),(938,77682819084263437972709545),(940,77380587633863379769737300),(941,22012338246),(942,170982581944430),(944,39034340573191),(945,4612176960270029504558),(949,9298203974172413624452),(952,96724396223258462540472326),(959,309517049676361638518802726956),(963,1548409),(970,32038674240281149647765508),(974,991292),(975,202318528946193),(976,1035926876180766772),(977,9445881522749001416890),(978,1144039658134085701),(979,991249),(980,1116972980930379896),(981,8523538463),(982,53332153073695),(988,1148557008301646014),(996,9335065910730336477337),(1003,1819512527667994653),(1009,4095641104608263618604),(1019,1711436585125773371),(1021,32039854985043497319833649),(1023,67132504866394728991300475714307088390),(1027,70126220933327874010955926),(1028,1477237307995709508),(1029,6936804533563372576901),(1030,210015244755038),(1031,188022797295701),(1032,210015244501075),(1033,3416421),(1034,196270208417872),(1035,37480611523167282027659292),(1036,4706083584322330994628697534021797),(1037,3383639),(1038,1585336894332592145),(1039,1612459098283761702),(1040,3383607),(1041,8560320698774472663204),(1042,5704687641),(1043,3416445),(1044,1071984270166614182),(1045,210015244730471),(1046,27717001310),(1047,193520556818511),(1048,11806393638217872670749),(1049,2539573),(1050,140204713017569),(1051,1035913683048079445),(1052,3383679),(1053,3137917),(1054,188022327517254),(1056,626467786025566779028117192836),(1057,139103254085719),(1058,140204713124076),(1059,4021845121114304888878),(1060,1612349146651205702),(1062,554663332782435327311753625736),(1063,11806393642066968690717),(1064,24696938593),(1066,140204713124028),(1067,210562987049040),(1068,833250051756556328),(1069,1144050652847726677),(1070,1612459097813557295),(1071,13135613059885548470292),(1072,3416405),(1073,756690505815466024),(1074,53332622835772),(1075,111229735725244657940938832),(1076,32988906012692),(1077,1044961022799651021),(1078,1837526928593690702),(1079,14966071337),(1080,3137857),(1081,140204712927420),(1082,8560320698775747829966),(1083,3355836454),(1084,9335128966624020021405),(1085,1842018978516606982),(1086,13134545706773861802025),(1088,139104999669869),(1089,136905774579798),(1090,3137905),(1091,626467786025566779028117192839),(1092,8121016407),(1093,2547760),(1094,32039854985043497118449708),(1095,1139511872942481555),(1096,8389599261),(1097,1153060609606459549),(1098,702645111263764504),(1099,3416373),(1100,85770296369236),(1102,25692699239112873404039188),(1103,70126220762169095992148113),(1104,9482775008688068108373),(1105,9334881263146218266772),(1106,3137584),(1107,1148557009912398008),(1108,9445854497302006636713),(1109,175929175703597),(1111,3449209),(1112,210015244501051),(1113,1148557009911980189),(1114,991280),(1115,32038784929746193150550022),(1116,115465550426993000956280868),(1117,1139532766213980314),(1118,1531270607113969684),(1119,202868419149934),(1121,69827377815600),(1122,227057674674207),(1123,1657394489109307437),(1124,18858000422),(1125,1477236207812550661),(1126,454896551270359060),(1128,21475328041),(1129,83572547723273),(1130,55528894357545),(1131,4026941478),(1132,1445702215133593620),(1133,13209345994085242626116),(1134,1144007222541082709),(1135,68727664902204),(1136,21475328017),(1137,26391030841352),(1138,32988100591633),(1139,335897),(1140,1144051209650290712),(1141,1652879343401680972),(1142,227069955727447),(1143,3449175),(1144,3137879),(1145,29059358745),(1146,3449161),(1147,436900846270709768),(1148,9445881522749001547998),(1149,70124671222156655263531144),(1150,572024229193990182),(1151,636377653311096785366848798888),(1152,32039670540121858879045636),(1154,2582850441485029261320),(1155,9298203974172413624516),(1156,176478864810032),(1157,1139514621721690274),(1158,1265571975343562822),(1161,47834259308582),(1162,114861087508179586625536036),(1163,12618144956902162448454),(1164,1134990675491332120),(1166,311994441502579288907440308268),(1167,3375152),(1168,154487222845510),(1169,3221561369),(1172,9335097462319832735908),(1173,391858252256002086),(1174,564557484216872355952596328596),(1175,202317522370601),(1176,1603340847750471748),(1177,20804182054),(1178,2695216),(1179,3514711),(1180,2810167),(1181,188023401275477),(1182,1148555905367113890),(1183,10920927384338698674214),(1184,1657385143259996197),(1185,9335160511064878760114),(1186,195720251220053),(1187,8523229026952668307608),(1188,7181443101),(1189,1720444885033345118),(1190,196819762864198),(1191,197370861011054),(1192,1121523316177813670),(1193,631419243840446821342454792354),(1194,1657393389731881008),(1195,2621481),(1196,22884327444),(1197,162730472685576),(1198,74357719601440902301991080),(1200,140754468692089),(1201,1783483730447704108),(1202,208915598884909),(1203,3514697),(1206,136899466018900),(1207,139102583685172),(1208,1139490979067232343),(1209,69825498701908),(1210,193520556818449),(1211,12101519022650443743240),(1212,11363649242107861958661),(1213,1603350193599430724),(1214,810717758425391156),(1215,9076816018191838306482),(1216,1477219165248233497),(1217,1026919676791791668),(1218,2621617),(1219,3547433),(1220,180326417072136),(1221,8560320698774472466596),(1222,1878060425154437188),(1224,1603340847884836949),(1226,1144000075715584085),(1227,20804755494),(1228,27917492244),(1229,114861087508179586625601596),(1230,851279847053607069),(1231,77380439942792452984569952),(1232,1477236208819634246),(1234,1139530566855147724),(1235,1148554809748234424),(1237,210015244525647),(1238,756674562896945192),(1239,828761849185280148),(1240,9408884439714182652111),(1241,3221430292),(1242,18790686725),(1244,6912925703),(1245,117661570228358),(1246,95668787273862),(1247,314474552821487180410968842286),(1248,224871670030342),(1249,1139547061006106812),(1250,188022327394355),(1251,846777897162416149),(1252,21542150152),(1253,10920927384338228887560),(1254,1121527164602982598),(1255,3984951637364395507720),(1256,15053106172381041901644),(1257,572025878931275824),(1258,1603372183831986244),(1259,4058770141607283261478),(1261,37782842955549641307177004),(1262,1657385142790660173),(1263,572010482547023901),(1265,9076870067985174544455),(1266,9076838540034976899143),(1267,815249950523097250),(1268,6896653167013176954001666823831620),(1269,202318663221295),(1270,16644243543),(1271,69827377963102),(1272,9076843046387410583663),(1273,126452360929364),(1274,572025877991956511),(1275,14021128846212858413109),(1276,1022420481855627428),(1277,180324470497288),(1278,1022418282630906004),(1279,30528513261094473547677716),(1280,60480052453458),(1281,9187519006130528878756),(1282,572010484627636277),(1284,28522168337),(1285,911156513711604124449669333036),(1286,9408961000907847622825),(1287,29058629680),(1288,572025879065493552),(1289,140754468921532),(1293,210015244755054),(1294,3547184),(1295,1130533264211607716),(1296,15384967400829514850324),(1297,56630687735849),(1298,991273),(1299,210015244525659),(1300,1837526928593731665),(1301,139104060145843),(1303,1612349146651205673),(1304,13577943186407525318704),(1306,1603336999258464292),(1309,153937332346899),(1310,1010265462214946821300141334608),(1311,2539579),(1312,2539539),(1315,2539603),(1317,1139548157295329328),(1319,1612345298024710185),(1320,1720444884026662943),(1321,29058474009),(1322,563005484462972945),(1323,572010484359102495),(1325,43985028718600),(1326,12101519022650443505689),(1328,24696938576),(1330,18790817817),(1331,3137817),(1332,238050575900698),(1333,23690469470),(1334,208924121587772),(1335,1711437685778587708),(1336,14020660528478205673532),(1337,136347831435361),(1338,1720444884831576111),(1339,1720444882952527919),(1340,25636626539),(1341,1720545490481061935),(1342,195720251220004),(1343,1139542110049312935),(1344,20804149295),(1345,1612464595372122159),(1346,1261054627659587589),(1347,563016480653590596),(1348,1612345298024915023),(1349,66522131365896),(1350,25300246536),(1352,1603340847884836932),(1353,195719848370212),(1357,15053020595191357734983),(1361,14094897809208564785231),(1362,13134644785964523167780),(1363,21475860539),(1369,210015244632123),(1370,1121523316176773159),(1371,981902380337037398),(1372,9408947493957323702462),(1373,3547196),(1374,4026736660),(1375,227057674862686),(1376,47834460635186),(1378,1135044010395533336),(1382,14942434715138039472204),(1387,69825498259487),(1388,3221430280),(1389,1657393389127729200),(1390,125350835462169),(1392,14462706768234515324934),(1394,9445854497301805334697),(1395,3383346),(1396,491570),(1397,1007676),(1399,74357498236005667501834374),(1401,77380661420849021262217422),(1402,7564011834922329342097),(1403,572017632325533727),(1404,15053002578593220976646),(1405,1585447395251576900),(1406,18790686727),(1407,153937064288281),(1408,812187196989031197201966596121),(1409,13209454080476299665487),(1410,170431214927919),(1411,6287809451552326234636451158573060),(1413,434217),(1414,1837526928123895886),(1415,8560320698773935521924),(1416,1585320400517718047),(1417,9408961004756541432034),(1418,8120967262),(1419,6936791021115223023769),(1421,463918595878305799),(1422,1477236208819552264),(1423,1603411766250586180),(1424,202317388062737),(1425,196819494387791),(1426,210015244574814),(1432,55617266207344130883035289),(1433,1062977070912282788),(1434,1121527164602982497),(1435,1121526065091354820),(1436,1153058409308528824),(1437,210563859578960),(1438,1148557009912316094),(1439,572004987136524319),(1440,180324470562833),(1442,37480611550192178528108572),(1444,69827377963118),(1445,188023401275411),(1446,991279),(1447,8120582182),(1448,8523817054),(1449,991285),(1451,153935184896025),(1453,1612358492500041815),(1457,8449455562006065258644),(1458,21475860533),(1465,9187325324955051303060),(1468,1024053),(1470,51680402202650),(1471,1153060609606852813),(1472,4058770140507771895876),(1474,391858252256149512),(1475,18790686737),(1477,311992929976338370547801489438),(1478,24092491814),(1480,1126035161941164083),(1482,76775866388575340004229286),(1483,188023401275474),(1486,24696963089),(1487,138554371571901),(1488,202317522141225),(1491,195719848542285),(1492,572017632325910608),(1494,69825901346857),(1495,21475074069),(1496,195719848419405),(1497,208915598770235),(1500,1153045213624926303),(1503,815235655193903188),(1504,139654017433777),(1505,2576140874392596791768803086647340),(1506,9408911461862038323398),(1507,1837526928459415628),(1509,71335183677961894102401192),(1511,262472608100405039658971807788),(1514,27716730967),(1515,9445872513896787853474),(1517,8449626711987856973988),(1519,15033098265),(1520,139652338819167),(1521,9408884439712303276198),(1525,202315508604967),(1526,76776087826073664924418232),(1527,3800470679781909250086),(1528,911161349673182041492402323532),(1529,4686022490508124471376),(1530,9335097462319832539309),(1532,210015244722286),(1536,193520556818509),(1538,59152836575139768046038293449271525420),(1539,136894969708568),(1543,307041169597786376019986972700),(1545,3137596),(1546,161079661477892),(1548,3726548580652896616489),(1549,572017632325910576),(1550,202317522280496),(1551,136905774579814),(1553,32039854985043494433767428),(1554,3383349),(1556,71939646596761015184359593),(1557,1697926886695206991),(1558,74357498236005665488289863),(1559,103915929854108),(1560,8560329705974398263431),(1562,572025879065337881),(1563,69827377741911),(1564,1540300897388216351),(1565,117661570228361),(1566,572025879065829446),(1567,72241877839982844467003528),(1568,170431214952489),(1569,210015244755047),(1570,1531279404348096532),(1571,609138741206458775317888958597),(1573,32040039452484234213965868),(1575,14093884496543895789647),(1576,15385039467769401614361),(1578,815249400095998013),(1579,25300918313),(1580,12101519022649772417049),(1583,563016480787832917),(1584,188037292810310),(1586,1121520016099434630),(1587,32038674262799146375233540),(1588,10773132750418941878293),(1589,1603336999258267693),(1590,13134536697925339521029),(1594,1842030525804879918),(1595,1319612968828518444),(1596,2539699),(1598,1333091880732491801),(1599,1333091880732368901),(1601,202317387915335),(1604,210015244501039),(1606,1657394487230062640),(1607,153937332379673),(1608,843817),(1609,1711437685778645052),(1610,69825901371479),(1611,202317387923497),(1612,1477224662806372377),(1613,3547189),(1614,3137589),(1615,21475328045),(1616,21475860525),(1620,1639378441399468076),(1621,1783494179029688398),(1622,262474117818675876615743135750),(1626,37782842955549638622494724),(1627,188022327492615),(1630,77078356079854138502127764),(1631,1035947774888738918),(1637,227057674961006),(1639,1819512527668027438),(1640,756690507694317608),(1645,1603338098971279396),(1646,633902378470167534939766292628),(1652,725163654659670032),(1658,8264843990133075779605),(1663,1153058409308160169),(1664,9335097462319832473769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752834 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x280a281c3491689 0x1f44e6450b881e 0x173a03ec40f183e 0x7a40414583959a) (w 0x7a64a78a2e8107 0x276a2f1caeb11bd 0x274c24c827304fa 0x276a2f8c1fb0536)) (q (w 0x184c2ed461d8932 0x25bc3a285df03ce 0x144c5eb45db8f32 0xf2443246138ab2) (w 0x21543d1863b84da 0x1d141aa8613034a 0x176c3c6855909ca 0xd5443245db8f32))) (q (q (w 0x215413683c90c27 0x1ee43c68b3d0c83 0x176e3cc896f0bb6 0x17a40ac899703d1) (w 0x1e220f4ca2f0cde 0x28fc2f642038406 0x17a436382a48c9f 0x80c07a87930bfa)) (q (w 0x19444be84008407 0xd542ed879b0406 0x1dbc53286ec8407 0x207a2edc68d0b3a) (w 0x25ba329c5e90cd2 0x80c3c687990722 0x19561c8878a8407 0x325a32bc35914b5)))) (q (q (q (w 0xb4417646098c12 0x10a418d851e8cbb 0xbc228fc145084e 0x8443ca467980ae) (w 0x13c0ab88c88cf7 0x194c35e4693899a 0x1302329c53f0d86 0xd0c04141f583ea)) (q (w 0x15c028856c8107 0x1e2c05587888687 0x20e41c246a58726 0x10021c2c4930cca) (w 0xf6c5a846af87b6 0xae401083788d73 0xf416c46c78276 0x30c2367c2e905e2))) (q (q (w 0x1a0a36fc40f08aa 0xf3c44646e9931a 0x1e740d982a48e0f 0x1cae0ce84fa8e4b) (w 0x23e23a5c51915e5 0x144c2a88bd703ce 0x1d4e1a38b108e9b 0xe361c5838d0aad)) (q (w 0x1d5e40988271335 0x1ba624986e90971 0x1d7e20784551a01 0xbe017831d0585) (w 0xadc23b89311889 0x22323b2c81310c2 0x12e40ea87678692 0x1da60fd85c51932))))) (q (q (q (q (w 0xda61b4836b0871 0x12e4072c15101c9 0x28943c1436b82f2 0xdc61b8851c8873) (w 0x51c21381c90475 0x1db61b689428a3b 0x1dd23ccc9c911a1 0x51c5ed47a392b6)) (q (w 0x207e49786ea8fdb 0x6241fc8a50a7d 0x1bca425c0b7017e 0x1dd2429c6f10062) (w 0x1dda432c7730062 0x1a943cb487f9742 0x1eec01887ca8d4b 0xc7c18e8b369137))) (q (q (w 0x9a40d2821a863b 0x20344f58c4a8437 0x1f6229807c863f 0x300420083a9179d) (w 0x4841b38c44914b 0x15c2d485af0ace 0xd941bc456780a2 0x180430185cd10f6)) (q (w 0x26c053856c915b 0x10244f148c19956 0xa7c0da85269193 0xd8c48941b584fa) (w 0x1f6217807c919f 0x1a9205cc10f0171 0x119433a46a5872e 0x23e61868c0e8ceb)))) (q (q (q (w 0x134232bc05b0cad 0x29f445c44d18152 0x240e0a989da9173 0x2c3a487c00d0031) (w 0x244620783ff0286 0xbdc28481a10785 0x2ea20d0c5c90c6e 0xc43d943c387b6)) (q (w 0x34a489c7c30c6f 0x35c02b80510132 0x246e1d883a70766 0x35c028887b01a5) (w 0x96612c8240924b 0x14fa493c27313b5 0xc43da492f9826 0x250e33a84b69263))) (q (q (w 0x9bc54583430b95 0x7c40fb864f0152 0x1fac45a82a11476 0x17a42fe852101ea) (w 0x1fbc27c86a30b3a 0x1f141c986f90722 0x19724a7c7b50062 0x236c30a89010686)) (q (w 0x4d232ec36506ce 0x25a63de895f8ff2 0x1e0a4b5c3631889 0x28024b4c7cd12d2) (w 0xe444b4437d86fa 0x17c385873a92d3 0x15542dc815a8e17 0x5444ad415b8ff2)))))) (q (q (q (q (q (w 0xb14163815b12a2 0x17c1b1880f0706 0x164c40d870d0fe2 0x35c3de85990cb6) (w 0x25a41fe870100be 0x29724adc3970616 0x1c61646098c12 0x241c15882c3170a)) (q (w 0x16f44098a3492df 0x8443ca81f30256 0x25f612082450996 0x25a41cb870b0e01) (w 0xb1c186815a8e17 0x17c5c28a5d101e 0x14ac15b841306c6 0x2b142f389370bca))) (q (q (w 0x24f20adc96907fa 0x26c4be4937894a 0x1c0402f8205014e 0x25a43fc815b072e) (w 0x114c4ad896e82b7 0x1c3402f87f1081e 0x2014272896902de 0x56c3f383630e16)) (q (w 0x9b4574415b958a 0x7a624981e88e17 0x1f32456c8ad05b1 0x56e3de815b0722) (w 0x217e430881310bd 0x22724adcc7d0b7a 0x2ac400489d93fe 0x1c3b5496982b6)))) (q (q (q (w 0x103c0928aef05f2 0x235646a8cce92df 0x1e0c0fd85310e75 0x182a4b4c9690fb6) (w 0xb5c5f7460b8176 0x25f664a87f085af 0x213a4afc95f12d1 0x964141496987b2)) (q (w 0xed443685ef0507 0x8743fc855515f6 0x19344b386a30bd2 0x26363de84f70d42) (w 0x9b44c6860b16c5 0x17f445a82a10366 0x10e43de84f70d46 0x9640d985ec8873))) (q (q (w 0x1a8c2fe85e90542 0x182e27b88b5169a 0x1f3421c83930fb5 0x200221cc7bd12be) (w 0x257c3e68439072a 0xc5448044398f7a 0x165406a498d988a 0x24024c7c05f0eca)) (q (w 0x1324349832518da 0x14ac6228a5d1302 0x16641df88611026 0x17c15b80d90b2a) (w 0xef43fb87688d27 0x1a0c4b382b708ee 0xeb432f86b11026 0x27ec36946b18cc2))))) (q (q (q (q (w 0x183c3e0802d0226 0x1e2c3888a5315ba 0x5bc04b80a9014a 0x1da602f82b70826) (w 0xd9419283510bd5 0x14ac6228a5d1302 0x3642ca859910c2 0x1f1c1fe805f056e)) (q (w 0xd463e680f50ed2 0x4c4192830d1201 0x256c52e8981188a 0x294c0fd860f0c52) (w 0x44c016884b006e 0x19b43c583510da6 0xadc209816f0f8e 0x1c42016c7cd0ed2))) (q (q (w 0x2b743e0802d0d26 0x104c3e387cd0ed2 0x1882098c98f005b 0xb4620582d10902) (w 0x1e8a1a8c87b15f1 0x132c12185e50cb6 0xd44020805f02de 0xb433183ad05a2)) (q (w 0x260452e83250f8e 0xadc0988a530c1e 0xb4529866312f6 0x20e445c402d856e) (w 0x207432386451026 0x80c51287968263 0x7ec50786a285a3 0x29741cb86ec8bd7)))) (q (q (q (w 0x1a141d988f50f1a 0x19b616884770982 0x1dc0e780ed0d21 0x41c2e8803700ea) (w 0x9cc13e856d0206 0x26c65582f704da 0xeb44cd80970046 0x1d1440988270eca)) (q (w 0x1d616884770f26 0x102420c89270d61 0xb1424881d508a2 0x7cc4c0895502a2) (w 0x16f430386830b8a 0x3b602f81fb08ee 0x1d942be811300e9 0x1b341cb86ed01da))) (q (q (w 0xd3c1a483590f1a 0x1e4c4c1866d06aa 0x139c0fd82d10826 0x1e4451287970f12) (w 0x11dc0b8895480eb 0x1f8c1d6878881db 0x9f464b80ed061a 0x204c332868704e6)) (q (w 0x1a6434b869f0bd6 0xb4403a847709ea 0x11dc1aa8c9681db 0x1e5c1cb878d05a2) (w 0xadc3c440ed81da 0x1a0c40981719522 0xb4423b807501da 0x5bc2ed8c9681db))))))) (q (q (q (q (q (q (w 0xecc3c441f386aa 0x5c63318170861b 0x7ec0b889870671 0x11dc03a80ed0dda) (w 0x14943cc407585a2 0x2ce42ae878d03e6 0x80c06680750f1e 0x1eac394407580be)) (q (w 0x1c343c880750f36 0x1d6066816f04a2 0x3b6139821115d1 0xec01e88cf0165) (w 0x400180d701a6 0x90402089c48007 0x164c410881b048a 0x9fc0cc85910006))) (q (q (w 0x328415282a103e2 0x1e82001c0ed0196 0x172c2da8161085e 0xa9426681f10706) (w 0x17ec12282411942 0x164c2cd88211036 0xee10180ed0f26 0x172c2da82cd02c1)) (q (w 0x3ac15540b383e2 0x2cc15285f31042 0x26d406980ed0ede 0x1d43c980030076) (w 0x2ce101827d04fe 0x32e410881b18c1 0x5845a589391481 0x7c42e585b50ada)))) (q (q (q (w 0x2cc06585f3054a 0xc01d89b501da 0x80c13e80750f26 0x173c09087888167) (w 0x9f4059857903e2 0xc01d80d301da 0xee10180750f26 0x32c23e832d178d)) (q (w 0x17cc4e088df17aa 0xec57482a1098e 0x1bb410187930006 0x76c2854003872e) (w 0x31f40a8812712a2 0x17c47a85bf02f2 0x1d649080d68077 0x80a001c0030ca9))) (q (q (w 0xe001878d061a 0x12445d0803b0d09 0x2ce0fd8355166a 0x6e2075c92505ed) (w 0x311402b85670992 0xd242e4417181b2 0x155a0ccc3ad096e 0x15920edc38f088a)) (q (w 0x1d4c07541f38a26 0x7d2075c3a70762 0x2bec48d41f588fe 0x1e5c3c9860a8407) (w 0x1e243c683b30006 0x1a943c4878d076a 0x17f4650811885a3 0x4da08cc4f70d46))))) (q (q (q (q (w 0xc0c3a5430d8ace 0x1a5c41c8bf88607 0x604376433989f2 0x1a8c2fe879305a2) (w 0xe001879709f2 0x91410881d50efd 0x6d42f48b490482 0x209c28486a30bfa)) (q (w 0x20341f083e90d32 0x6d627b86971072 0x300420081b30355 0x294453b8a271162) (w 0x17f441c864d0542 0x22d435186970d42 0xfc41fa8ab68357 0x15cc02988e285a3))) (q (q (w 0x10c42e7841d0f2a 0x131c26582130422 0x17cc41c847b0f8e 0x7ec15285f51026) (w 0xa942f988210482 0xb43d7441d83f6 0x15b615d8418888b 0x15422bec2dd12a5)) (q (w 0x97a2a8c4eb0a32 0x1ef212fc5110422 0x9b40394591876a 0x162c04b88e1010a) (w 0x16c3518a8b0bfa 0x12fa02dc1ff09e6 0x19ea039c2e913ca 0x257c3de40858426)))) (q (q (q (w 0xfdc181458b8f9a 0x17ae2f48a468bb7 0x1efa305c69b1925 0x1c3a32ac7cf0156) (w 0x1ed2336c7110156 0x1c0233dc7c50156 0xecc44c46918872 0x1a6e05587b08d27)) (q (w 0x24c43e246a58f82 0x1b3642187c08d63 0x142c118822f020d 0x1bb6391848f0636) (w 0x1c8e257819b1795 0xb0c21381491795 0x26ec17c8907091e 0x1124223819b02d2))) (q (q (w 0x24420b4c40f12ba 0xdc400b472988a6 0x98c2af87c086e3 0x1d160ad87da84c7) (w 0x2f8a19ec33d18c9 0x202c008474b82ca 0x46125888f051e 0x10c23b4cacd03d9)) (q (w 0x13f46228ccf098a 0x17cc2fa883910c2 0xadc1d88769159a 0x31141b3857289fb) (w 0x15c2fe886103da 0x23dc328864700a2 0xadc1aa84fd0802 0xd5c219860e86cf)))))) (q (q (q (q (q (w 0x9f42e8405d80ba 0x1c3c018871086af 0x1dbe43d8a9a89fb 0x89e11384c91139) (w 0x11dc40988271229 0x1e2e4bb86f68f13 0x89e15b812f044d 0x1e363bc8add0ded)) (q (w 0x18823c7c8dd0f9d 0x18245c28349059e 0x1e460fd89548c43 0x1f3c1b1805f00e9) (w 0x2b6203ac78f0f0a 0x18445c585890ffe 0x257c1de83ad05ee 0xb3c163805f0062))) (q (q (w 0x166c2fd85930b42 0x1e1402f80d70ffa 0xe641fe87cf0f1e 0x32d23c9c0cd00ea) (w 0x2a142b787978136 0x1e4c40786350b3a 0x1ff403a82c7059e 0x1e143e7803112be)) (q (w 0xbec3ee40758f1e 0x1f3c03a8703072e 0x2bbc17c888680eb 0x9a62078269095e) (w 0x167447a864d0405 0xbee34686850d16 0x1d41ca88250e05 0xadc17d84b68d17)))) (q (q (q (w 0xe4403a42fb86aa 0x1e4e1ca80748f1f 0x1c0c56e80b30fb9 0x1e663c787dd0f26) (w 0x112c248888105f5 0x30c416e87e909ae 0x4414786df02ce 0x22a403a87fd0ac2)) (q (w 0x115c273868b0006 0x1e3c3ee87990f0a 0x15da03ac7930e06 0x24441ff87550056) (w 0x114c20784e71152 0x1f7403a899485f7 0x206203ac7bf0f1e 0x66c0b2889f0402))) (q (q (w 0x103c28f872887ff 0x1eb4372451f88ae 0x1bc22bbc6f306aa 0xe5c2b0468b849e) (w 0x33fc29c86f10a42 0x1a2c67f47298d16 0xd543d6872c8d17 0x15743d8878f980e)) (q (w 0x1a2e39480750d16 0x106417182bb0569 0x22c44088847122e 0x1ecc2048547144e) (w 0x204c40d883911ea 0x19143248b35004e 0x124424d84990c8e 0xd543db8ba90802))))) (q (q (q (q (w 0x1d43d88c0707a6 0x1bc43de82d5072e 0x4d415ac4570d16 0x1bca171c7c10faa) (w 0xad41cb86fb026a 0xecc15a413585c6 0xed427e42e3826a 0xc4140888f07a7)) (q (w 0x59461f88288503 0x13f414780f7162e 0x13f207bc281076a 0x1cba03dc3b500f6) (w 0xb8c2c582818062 0x9d41e54547856a 0x3e41e1826f0797 0xc1d883a70a8e))) (q (q (w 0x1f1c03a835501ee 0xb8c2c5803105aa 0x4d415a8457049e 0xad4429891881ef) (w 0x1bd207bc0f7026a 0x3dc1ca83910766 0x205451a4135856a 0x124429a812708ea)) (q (w 0x112c26b840913f2 0x4416e81671862 0xd541da86e3051e 0x1bd437b81350e02) (w 0x92c1ca839105f6 0x4d607b82b508ae 0x53c0c485010a5d 0x14d40df829103ba)))) (q (q (q (w 0x10242488b8108ea 0x59c618844b09ae 0x104c22b800705ba 0x14041ff806e829f) (w 0x1be0b2845703ba 0xb141748abb0c1d 0x115c037844b0523 0x14d413681bf02ca)) (q (w 0x11d41aa84d70a5e 0x594148844c80df 0x14fa148c26d037e 0xa4429a8507193a) (w 0x12441aa82b701be 0x211403a806f004e 0x104c22b84e708ea 0x1b8c15b8355029e))) (q (q (w 0xc1d98701076a 0x3dc06f8135056a 0x12dc26188be80df 0x326c331414f9702) (w 0x124401384090832 0x6fa0a7c355029e 0x1d34299838b0e96 0x115c27385590a26)) (q (w 0xadc037814e837f 0x1d409a800308ae 0x1c041da86e3037e 0x3dc06f82b50766) (w 0xd541e186e480df 0x1bc37b8b350922 0x1c0437181bf00ea 0x3dc15a83b3076a)))))))) (q (q (q (q (q (q (q (w 0xe4407b406f81be 0x1bda037c06f0dea 0x4d623a84771666 0xfdc3b682651679) (w 0x145c10c873e829f 0x3dc1ca806e8433 0x1d941ba81a880df 0x8c408340f788ee)) (q (w 0x103c59b8427005e 0x27d437241a988a6 0x1bd437883910de6 0x122437642318e02) (w 0x28242fc41a98352 0x6a408982a50d8a 0x12443a880070ed6 0x1d403e8391134e))) (q (q (w 0x9fc00186e30462 0x1bd4273826d04f2 0x1bac0fd8453081e 0x4d20d4c70100de) (w 0x23942c08231824e 0x7ec08986c50d3a 0xdaa132c06f0dd6 0x139c46987470462)) (q (w 0x1bac0fd8453081e 0x1a1c2fb85bf00de 0x13404442318bf2 0xbc161831702f6) (w 0x2cdc0938149028e 0x7ec2298475026a 0x17dc2df806f0dd6 0x124403e41358462)))) (q (q (q (w 0x4d4293881f0a12 0x17d42fc88270d0e 0x1bac0fd829f00de 0x1c04229826500de) (w 0x1bcc59f86e4826b 0x82c4d3839100ea 0x1bc09a800304a2 0x1b8a09ac4530de2)) (q (w 0x1c0437881350782 0x163209ac6f50352 0x25ac65b85250046 0x218440988ef1482) (w 0x1b0c35d86bd0bd2 0x1d5c2bf402386c6 0x1bac23b81fb056e 0x17d415241a980de))) (q (q (w 0x8c603786eb03f6 0x7ec14d849b0be1 0x8fc0b9878a84cb 0x1a3434285e911ea) (w 0x5ce1a4832f192e 0x5cc48e815310ed 0x9cc13e81fb085e 0x1064265868f0352)) (q (w 0x1bac37d8265056e 0x4d437b847700de 0x8c440986f10e02 0x1e44377868c82e7) (w 0xadc20c84cb02e6 0x1bdc23b82311026 0x1bc3758701026a 0x21412241358de2))))) (q (q (q (q (w 0xe4442941738482 0x1cb209ac6f5026a 0xadc3ab41a98062 0x844481423188ee) (w 0x904122834908fe 0x1f4248887f0972 0x208434382310fa2 0x23442f985f50bf2)) (q (w 0x14e43bb87d503f6 0x1f043d880310e8a 0x5ec02c879480fb 0x20842df8a41047e) (w 0x9cc15285f30bee 0x49c10481fb04fa 0x93405d823d16e6 0x9e413f80030e26))) (q (q (w 0xc43a2807d04da 0x4d41ca87c10f62 0x1f603787770faa 0x1ec401184310be1) (w 0x9341ca899f0f82 0x10bc13c827f0006 0x1bc3bb87d5026a 0x1f42b080750a12)) (q (w 0x12440b440238a42 0x114c41c83950a7e 0x274c46887d10be6 0x4d427381fb0046) (w 0x1424290806f0eee 0x3012011c07d00ea 0xe543e0407d98d6 0x4d401187451086)))) (q (q (q (w 0x6f2011c135072e 0x226044808f0912 0x9a209ac1471315 0x114c27382a3094e) (w 0x9a62bb8022837b 0x114c20785210ed5 0x12944f385448523 0xad6411850a8547)) (q (w 0xb5627387511625 0x17d421388970631 0xd5425e82a708ea 0xa9e64d868d0976) (w 0xa9c044810f0d25 0x1244037800304f2 0xbe443a831d166a 0x103c229802307fa))) (q (q (w 0xdcc09a82a28113 0x2241268b390ac2 0x1c022829105fa 0x1bc2738751001e) (w 0x9a429080df07fa 0x8c59a8453081e 0x2261aa87ac808b 0x11601180450e66)) (q (w 0x124403783a30ee9 0x8c02287c3166a 0x11dc48482a4808b 0x1bc3ba804503f6) (w 0x11601180890046 0x8c02283b30e59 0xdec1d98c06808b 0x2cd424883a2826b)))))) (q (q (q (q (q (w 0x8c03786eb0f1a 0x4d40224269872a 0x2dfc42040458046 0x144c2ac88a7049a) (w 0x114c16a858b000e 0x4d6022806f081e 0xe5409a89130fcd 0x74c1284135808a)) (q (w 0x144c2ac88a7094a 0x1bdc3808453166a 0x37c011806f026a 0x295c39940df808a) (w 0x1de40fd80df00ea 0x37e011835500de 0x1bc2c583a310c9 0x37c59a8491008a))) (q (q (w 0x235206fc2690046 0xf9404f80af0b3e 0x82c09782270b66 0x74e15b8772826b) (w 0x11ca128c5590e99 0x130c260841b06a6 0x289c2a088b1108e 0x126441c88130d0e)) (q (w 0x17d42fc84670936 0x7ec152862f0be6 0x4d615b813484d3 0x9e601180890351) (w 0xa3c67480bb1259 0x7f452b84fd049a 0x10741aa83b50006 0x219420981fb1616)))) (q (q (q (w 0x162c06f8c07056e 0x8c0378045072a 0xa443d581a88523 0x6a602283950b16) (w 0x1141ca82790b15 0x21541368c1884f3 0x21940d4807503f6 0xadc03780450b16)) (q (w 0xe5413c80df180e 0x215414784fc8523 0x301c1488003076a 0x162c0d4807504f2) (w 0x6a60228023072a 0x215403a8a570dc9 0x1b8c147835503f6 0x1bac01186f1076a))) (q (q (w 0x1140d4870100de 0x7ec09a40458006 0x1bec01186f1008a 0x37c03781a90dd6) (w 0x1160fd891e8047 0x164a037c0cb0be5 0x9fc49740df9996 0x360068308826b)) (q (w 0x1c420d4ccd10f05 0x112a09ac509026a 0x4c487427985ba 0xa461a4835084ff) (w 0x171452e898102ae 0x16744c3852b01aa 0x17c15b86290c4a 0xb3c65a42a383f6))))) (q (q (q (q (w 0x29c04d8b85058e 0x7ec4918022854f 0xb8e22287c285ab 0x99200bc01704fd) (w 0x9960fd829b08ce 0x181c1a48c8305d1 0xd3c31c427f8d06 0x181c23b827f1602)) (q (w 0x311c3b543098c06 0xcea18cc40f02d2 0xbdc43d835182ae 0x18241d6834f0692) (w 0x1ddc23b898f03f6 0xd4e3e887b10faa 0x308a1b5c4991751 0x13e542804f0762))) (q (q (w 0x23bc1228ab50705 0x14fc36186bd0bd2 0xdd42f586c286eb 0xad209ac1350a7e) (w 0x25ba15ac453081e 0x8ac39f89370436 0xbf41b982b5028e 0x1d4400785290632)) (q (w 0x139c229840f0496 0x121411785368457 0x14544d243759252 0x8bc0a68533094e) (w 0x2fd41ba82c30a16 0x103c3a880070456 0x92c22984e70a52 0x54421e8864829b)))) (q (q (q (w 0x5340b4840f0892 0x114c12580230a02 0x4d20a6c4e70006 0xdcc39f822d0202) (w 0xc7415a800f0436 0xc6419e849105fa 0x147c284896f02d2 0x157c20280750e8a)) (q (w 0xe640a68b39134e 0xc01180cd09ce 0x139c082400f88a6 0x1ddc02f8453081e) (w 0x8c1c8800305f6 0x109c09382de8203 0xec34284b908ea 0x17c229840f03f6))) (q (q (w 0x40424880230eee 0x3c1c8800305f6 0x1ddc0fd8934801f 0xd44456403b8722) (w 0x2974192834f0546 0x1ddc0fd803b1302 0xadc3ea837b085e 0xe443e880230f62)) (q (w 0x1443b0403b801e 0xa4406a41018046 0x27c429f40d585e2 0x159c0dc84c30812) (w 0x166c36180d500ae 0x17842f385e91026 0xb1415b842f048a 0x1d74120410586f6))))))) (q (q (q (q (q (q (w 0x33d209ac4cd098a 0x4d41bc80971146 0x113422584df0922 0x334273810502a2) (w 0x92c0b78023056e 0xc22b80cf00ea 0x4161c88101058a 0x90406a84c70d65)) (q (w 0x167441c8a41048a 0x414314861f0bd2 0x8c15b837b085e 0x115c067807502de) (w 0x5c206ac1010006 0x167415b80cd19ea 0x181c40988610c1e 0x10244ea89f88203))) (q (q (w 0x40414780111862 0x8c15b86071026 0x92c22b816f0722 0x10244ea41018006) (w 0x4160b38c31031a 0xa8452080a10fad 0x17f42f4859d054a 0x33d43898c450c52)) (q (w 0x198a050c7d5019a 0x18c08281eb143a 0xd2448080a10022 0x232c0268051069e) (w 0x35436a82ed1342 0x115c12581011682 0x1f5400180230076 0xe443e887b1056e)))) (q (q (q (w 0x115c4544011801e 0x9942b087770077 0x18e3a284e70a72 0x1024162804d139d) (w 0x28343a58201031e 0x2662050c45702ca 0x28416980970eca 0x11dc15b80030496)) (q (w 0xe440118a550daa 0x1c4c031807506a6 0x1f4400887450782 0xc01183910f62) (w 0x3341cc4011801e 0x812031c0110046 0xd8c050c05f054e 0x32dc3b740d5856e))) (q (q (w 0x206c1d6896b0706 0x16542c98861077a 0x23044b5410186c6 0x6e2082c2cf058e) (w 0x16bc06a82410996 0xb3c15b80a70242 0x189432f86290bd2 0x4040698023020a)) (q (w 0x6dc18640d58046 0x204c3478231170a 0xadc318852b1302 0x18b4430896b014e) (w 0x8c06a83630706 0x25c0938c5481ab 0x25ac20f8a6d0412 0x218440988270c32))))) (q (q (q (q (w 0x11ac23282b706c6 0xd1425b410188d2 0x1d4089855d080e 0x203c29f86db0792) (w 0x18b434186bb170e 0x119c38c81010b2a 0x16e406a846508d6 0x8c2908003056e)) (q (w 0x1a3c13689c681ab 0xadc40982310eca 0x165449283088203 0xadc3ba824b0202) (w 0x10bc06a87c7005a 0x1dd206ac0030046 0x157c018802d0076 0x8c27380d50e8a))) (q (q (w 0x10c4656402d8006 0x32841228241196e 0x17d42f0862d0d76 0x25c19a403b8a12) (w 0x73c21882d30d82 0x103430c82110ba2 0xef44b2861105ee 0xf7438a803b104e)) (q (w 0x142461b83c102d6 0x115c12589a700ea 0x1f84001842f02de 0xd8c018895f0046) (w 0x354473877881ab 0x18c01687c30046 0x4da016c011001e 0xbdc41385b112ca)))) (q (q (q (w 0x1334240841b0076 0x15b423b85090996 0xec40984cb08ee 0x1024135403b899a) (w 0xc7c03e84911762 0x25945d989eb0a7e 0x209c34386c314e2 0x17842f285e91026)) (q (w 0xf8c1ee803b0482 0x1d142848c3708ee 0x22a44d3855f00ea 0xb543b984570496) (w 0x1edc3d887af0f66 0x10bc0078011005a 0x8a007c00309ce 0x4600783fd17be))) (q (q (w 0x2232016c9ab1235 0xec40f881f704b2 0x166c2fd82a50542 0x208441c89ab005a) (w 0x249451e402d874e 0xd5401685930c8a 0xee3be8773074e 0xec031c0b315b9)) (q (w 0x3a01dc00f0046 0x1e0a03ec02300c6 0xc3b983b31166 0x3c03180b3801e) (w 0x18e01d80750046 0x9c157816704f1 0xf2455f40d588ae 0x10c06c88070b26)))))) (q (q (q (q (q (w 0x59c16e818f009a 0x212c6188398820b 0x5361478560826b 0x158416e888f0031) (w 0xa4226818f1876 0x5940ee84a7094a 0x532014c13505a6 0x4d61698237094a)) (q (w 0x63c0a6c1eb1365 0x15842a4843f0086 0x534082404387fa 0xe64021855900ea) (w 0x110409a80971096 0xa426b84df09ba 0x92c1fe80cd0922 0x115c27380031152))) (q (q (w 0x10e011800f00c6 0x2fc05b80d50731 0xff40018023019a 0x1e2432340b7801e) (w 0x1f0c1e483550802 0x15841c685570f9a 0x49c614826d051e 0x27f44d78237034a)) (q (w 0x135c26f80b705a6 0x3c1fe8043004e 0xc454824b0022 0x46031845709ce) (w 0x33420780291669 0x92c00783fd0046 0x115c27380031152 0xa62008c01100c6)))) (q (q (q (w 0x165c06b40298a96 0xa8402689c88087 0x5940ec826d11f6 0x2dc26f82d3046e) (w 0x92c4548029004e 0xc01184e708ae 0x1d2013c011001e 0x3c56e80b30076)) (q (w 0x3c59a8023004e 0x9c1d180b28053 0xa6400780290922 0x4c00640118022) (w 0xed4007400d86e2 0x1f43b980110e12 0x9e5d780d28027 0x10041d583d71061))) (q (q (w 0xa62f986450772 0x20e451389ab109d 0x80a01dc3550052 0xadc2c986050c8a) (w 0x1c3c38c8715005a 0xd544a48028805b 0x17dc1a180428053 0xed43db803b0c2a)) (q (w 0x26ac4108a410772 0xb40148839144e 0x8c007801100ea 0xa420787548053) (w 0x22a400783fd0ac2 0x4c22b84e70006 0xb61dd85908053 0xb201dc3b30f65))))) (q (q (q (q (w 0x4c22b8029019e 0x1c7a016c00f0006 0x33c016870f0766 0xc00984570052) (w 0x94a007c00f0022 0x754246401183a2 0x20cc007401383a2 0x1ebc15b84d08053)) (q (w 0x87417787c304c6 0xb601180cd001e 0x2662021c3111601 0xe6405483fd005a) (w 0x3c10e82ef0f5e 0xb42016c023019a 0x1d3c422874d090a 0x9b42ff40638abe))) (q (q (w 0x269428a807d8a66 0xbbc1cc855f0f5e 0x8c066800f043a 0xbbc03e87ae8167) (w 0x1f6011800f043a 0x6b425389470891 0x1d3c059807d0a2e 0x103c2af81c31672)) (q (w 0xbbc016839908a6 0x8c066800f043a 0x1aec1e2407d89ce 0x5f4158826d1442) (w 0x2f2c59b85370a5e 0x1d403e8485056a 0x103c27381c300c6 0xbbc3d780a908a6)))) (q (q (q (w 0x157c59c800f043a 0xb401180cd0732 0x103c08d8b36805b 0x4744a8406388a6) (w 0x18c420838b090e 0x103c01682fd1176 0x2404a84e108a6 0x1f6007821d038a)) (q (w 0x13411480a91409 0x1d7c08e826d031e 0x49c03a8bc10a02 0x211429787230a6a) (w 0x1f400b8485056a 0x8c007821d09b6 0x1f659a8453081e 0x9bc57e87b704a5))) (q (q (w 0xa8411f85d50366 0x17f42f485dd054a 0x37c105853f0d86 0x73c1c4873f0a0e) (w 0x1d4257812502de 0xad44228723024e 0x1f43b68017090a 0x87401184e7085e)) (q (w 0x103c59a8491001e 0x8a03ec02d08a6 0x1f43d88095904a 0x1f6007802d0722) (w 0x1214257814f002d 0x8742738bcb12ba 0x67c229840f001e 0xe2c1d240b3834a))))))))) (q (q (q (q (q (q (q (q (w 0xdb40a780e1024a 0x145c229840f09ce 0x86205bc02d00fa 0x2cdc0a282a906de) (w 0x2dc00b8485056a 0xb403e80b30dbe 0x14040c8407d8016 0x21dc13681eb0a66)) (q (w 0x6b428b820b11ae 0x18c243800b03c6 0x514285802b05f2 0x54436f836f0032) (w 0x15a422381bd12a2 0x139c01180cd0722 0x8740168453081e 0x1a52059c07d001e))) (q (q (w 0x6b436f80b30432 0x121c0f181bd0682 0x15a40318951088e 0x114c005807d05f2) (w 0x87406684e7081e 0xb41c88023001e 0x26ac301804280c7 0x1b0c2e884010ed2)) (q (w 0x7c4295864d0be6 0x20842f4826f04ea 0x235c43b85e50bce 0x10e1aa820b1266) (w 0x2bf4150826f04a5 0x225c2cd85f30266 0x20cc2f085e71042 0x10bc0b780430026)))) (q (q (q (w 0x3c10e82ef0416 0x18c3d987b70046 0x4e01683910f62 0x8c00984170ee5) (w 0x18c3d983910f62 0x20940074013805a 0x4e00980438046 0x1c3c2bd81bf0ee5)) (q (w 0x14cc1e4826d039a 0x144c02187b10e9a 0x4c03a800b0ab2 0x3c273802d0722) (w 0x9bc43440138046 0xb653586ae8047 0x3c00980950f79 0x17cc41080288027))) (q (q (w 0x3e009800f16ca 0x29ba009c24b0005 0x56419f40299076 0x17b40af87708087) (w 0x9140f881f704b2 0x167415282a11066 0x118a031c5fd0bd2 0x1e0a03ac6c30cde)) (q (w 0x9b423a85250a6e 0x1f64098c511322 0x3c27283f10605 0x5745c68436812b) (w 0x2de24983c28167 0x132c26484150ba9 0x1a6443086a30bba 0x250420d40bf8152))))) (q (q (q (q (w 0x2ac3ba40cf88f6 0x6aa06fc77301ab 0x8444ed40e187b6 0x32845008241092a) (w 0x18d42f4862b02ba 0x1dcc16683630706 0x13dc3c0800f0ef6 0x4163be85f30d2e)) (q (w 0x46e21089f7026d 0x24635180910d2d 0x1dca08ec1a90f39 0x1baa092c7830766) (w 0x2ec0014133872a 0x4d610b80028177 0x51624d8a75097d 0x22340d0835503e9))) (q (q (w 0xc441a782f0829b 0xb9c1b48382829f 0x14240cb814505ca 0x1a5c19888391036) (w 0x1a7c34386a112ce 0x325a0b4c05309e6 0x1d8c62b814d069e 0xcc434c882702d2)) (q (w 0x13cc34f86870d2e 0x13cc34b881b09aa 0x5a61458002829b 0xa09ec13d0005) (w 0x8d4001417d849a 0x69611c8002832f 0xa0d4c2370005 0x8f400141ab8476)))) (q (q (q (w 0x2d605a8002836f 0xa05ec0bd0005 0x50400141bd8492 0x6fe10a80028283) (w 0xa0e1c2850005 0x50c00141c5850e 0x51e0a380028287 0x52a0a4c1490005)) (q (w 0xa3c001414b843a 0x7464498002839b 0xa0eac99d0005 0xa3400141d993d2) (w 0x806485800283c7 0xa101c9f90005 0x954001421593fa 0x86653f8002842f))) (q (q (w 0xa10dcb630005 0x8746174229977e 0x8b63e480028457 0xa117ccbd0005) (w 0x3bc00142359662 0x8de66e800281df 0xa11cc3a10005 0x874149423b911e)) (q (w 0x3260648002847b 0xa10ec21d11fd 0x1fb40014207840e 0x92e28e80028493) (w 0xa126c84b0005 0x1a4400142558872 0x68e0d1800284c7 0xa03dc07b0005)))))) (q (q (q (q (q (w 0x22f44bc40038202 0x3c3da4101857e 0xccc1f542658f76 0x9ae284853f101a) (w 0x1d0a13cc8250f5d 0xf5c5d482a118ea 0x307425b81f11752 0xd543e385f30d02)) (q (w 0x155c0f98552850b 0xa0439641f389d6 0x99401887c48503 0x146c0df84e2850f) (w 0x6fc0e181aa8517 0x85610a84288387 0xce2146c27306ad 0x12a43d7428f8926))) (q (q (w 0xa4e018895e8523 0x2a9214cc66d0e39 0x71a151c2b71026 0x191c1528afb074e) (w 0x193a0e3c5f50c0e 0x17f42f482a11066 0x82c13b8ae8854f 0x2ba4263892e8553)) (q (w 0xf5c1dc888c855f 0x164c410882d1502 0x2af4069827b04e2 0x1b0c51380970f8e) (w 0x25c4d9871111e6 0x2a0412c871a856b 0x26cc0d985931042 0x25c3d78abd01a6)))) (q (q (q (w 0x4b215fc0f50f8e 0xd3c41c882b1566 0x19640f881f70692 0xadc4c886e91702) (w 0x310a096c4930816 0x2e340d340298052 0xb4e32982d1898e 0xb5624981590ca5)) (q (w 0x1f2a16fc3970f95 0xb7c3e083b312da 0x1cbc5f0813085cf 0x50c42a87c30f9e) (w 0x1b4c11c81cd024e 0x1f041da807b0e22 0x1ee3e5824f05be 0x1f042498c250509))) (q (q (w 0x1f2c00787c505be 0x1d3422c83fa8263 0x220c45385130ab2 0x93c3a781310f9e) (w 0x1f3416f807b0f96 0x1f2c0668c0705ce 0x3c64887c480f7 0x1ec3ba87cb0263)) (q (w 0x73405d81a8850b 0xbbe3ce828485cf 0x1a8c2f48c790351 0x22d217dc28509ee) (w 0x65c104823f01b6 0x1a8c2f4814300ca 0xbec0d1828509ee 0x1dd4512828481b7))))) (q (q (q (q (w 0x13da06dc26d01b6 0x4d40d441a381c2 0x36e06d82ee85f7 0x1302177c4d31571) (w 0x1df408c42fd8ce6 0x15d2184c6eb0607 0x51c0d5430d807a 0xc761aa8ba88633)) (q (w 0x1dd2128c4e504a1 0x4943bb839105fe 0x22bc29084f50f02 0x2c9218fc94b0d7a) (w 0xcd627a86971072 0xcf60fb88ab0971 0x1dcc14983950ee9 0x1df4031433f8dd6))) (q (q (w 0x1e0459286c3067e 0x1b5a031c31f066a 0x21141fc83f7090a 0x1e04092825110ca) (w 0x18c3c28741162a 0x13b41f9874c863f 0xcd63a088650ab6 0x1c2408982eb1519)) (q (w 0x117c43584070782 0x13d426b83930dd6 0x1dcc19a878315e6 0xe443c083f309da) (w 0xf0438442eb85f2 0xbae21782ea85f3 0xbe63c182f90ee5 0xd74201805b0d95)))) (q (q (q (w 0x2e1c365405b868a 0xfcc02d84070226 0x16e27a86a30b3a 0x16c19fc3930dd5) (w 0xbac2ed86d705f2 0xcd421783910f02 0xc243c0405b89da 0x16c2ae87830726)) (q (w 0x1e1418f8777066a 0xc0c3c142eb80c6 0x16c2ae878105f3 0x206c082405b866a) (w 0xd8c166837f020b 0xcd43c182eb0eea 0x18c3c2831f0eee 0xcd417c40638ee6))) (q (q (w 0xbae00787810dd6 0x1e1217cc3431515 0x1dec007878116a2 0xc0e031877b05d6) (w 0x1e041818b150eed 0xc0e031877b001e 0x1e02184c3930eed 0x18c3bd800f162a)) (q (w 0x1e0406f83030612 0x18e031877b001e 0x18a06fcb490f09 0x8741004303935a) (w 0x1a1c25b84751386 0x1d3427983550d3e 0x12441818785094a 0x103c03183c90e82))))))) (q (q (q (q (q (q (w 0xff4007878109de 0x77c4ae421d824a 0x18c1e4878503e6 0x26b42078449001e) (w 0x13bc03183fd043a 0x1b5c27f876c83bf 0x876277840f090a 0x1e14181c39305d5)) (q (w 0x8740da8782863f 0x1ddc3be8727063e 0x13cc35185e902a2 0x87600787810ee6) (w 0x8721a0c349096d 0x111c16d844903be 0x22a10ec4ef081e 0xba41768359009a))) (q (q (w 0x78427c86a112ce 0x3c3c089bd03ae 0x111c16284490096 0xac40178035008e) (w 0x103c10e8425084e 0x14e406f403589de 0xcd45fc8784808f 0x1e0427b86971072)) (q (w 0x12440ef8777001e 0x11c3c0408b806a 0x1e0c01a8491001e 0x77c3bb831f0116) (w 0x95c1d98674806b 0xc2c18b8249035a 0x1dcc209874106c2 0x148408e40478eee)))) (q (q (q (w 0xec4190848300f2 0x15c44bf800d0ce2 0x6b412b81bf0516 0x104c3be842b028e) (w 0x7dc0f8804708ea 0x1ddc1aa84b7183a 0x12445ce86cb0606 0x1dcc27d869f0d0e)) (q (w 0x1e043c284a50946 0x1d0420784ef001e 0xac43738294801b 0xd543508967001a) (w 0xc0c3bb8c1d03d6 0x1a1c3c28b9d0d96 0x3c3c084fb0d3e 0xbc047400d8922))) (q (q (w 0x340a480670856 0x7c4023847503d6 0xd5425b8c1d03ee 0x2e7436583030eee) (w 0x13ec34f86870922 0x1e043c284a50946 0x218a006c40f001e 0x1ddc1ce800d021e)) (q (w 0x12445ce86cb0606 0x1dcc27d869f0d0e 0x363c2800f0f02 0x1ddc38483a712d1) (w 0x1df408a810f0e4e 0x79442640478ee6 0x6b4071813501e6 0x108c0db81ab0206))))) (q (q (q (q (w 0x14d405d81cb04ae 0x1e0c38485ed0a26 0xed413681eb03ee 0x2d343ce88b50766) (w 0x11c3c287410efa 0x1e0427d86a30bfa 0xff40318773001e 0xf241fe81f3006a)) (q (w 0xc24031800f0f0a 0x3c175839c806b 0x1e9c36540478f0a 0x1e040068047006a) (w 0x2d4c3c0400d801e 0xa92006c00d001e 0xf643ce83b10ff6 0x13ec35185fd079e))) (q (q (w 0x1e043be8180806b 0x7344278708808f 0xe4c3bb89c3079a 0x1b5c24280470dd6) (w 0x5443b6845105b6 0x91424883330412 0x1df45fc88330482 0x17f4277840f00c6)) (q (w 0x1a5c41c86a30bd2 0x34007878109f6 0x6d439340478f06 0x343b9877d008e) (w 0x1b3a006c00f0f02 0x17443a140478c02 0x2232033c77d0376 0x19c25b834f118e)))) (q (q (q (w 0x1a7c34384930efa 0xf84393406789e6 0x1e04031806700c6 0x219a033c00d0ef6) (w 0x2a241a482b10812 0x259c3438067064e 0x1a5c350869f0cca 0x18c3c0845f09e6)) (q (w 0x19e006877b0926 0x1e0c283855f09b1 0x17f42498c430a7e 0x22e34088390d1a) (w 0x26b43bb839100cd 0xe443c0406780c6 0x1af445784f3011f 0x37e3bd84931566))) (q (q (w 0x1a1c071c3b117e1 0x4942908ab30d7e 0x1ddc1aa83cd07ae 0x1dec249877301be) (w 0x5145f581a681bf 0x1a5c41c86650926 0x19ca079c69f0d0e 0x22c0f889eb1186)) (q (w 0x64c006877b0826 0x19cc34389ea822b 0x1e042798b490d3e 0x1dec249834f022a) (w 0xf844d687770326 0x37c033872707d2 0x4562098063001a 0x1e0404581f1097d)))))) (q (q (q (q (q (w 0x1ddc08a80f309e6 0x124c06f8067135a 0x343bd80630826 0xf841f482f680cf) (w 0x37e1ec87268117 0xa8439280350505 0xed443683ef0bde 0x17f42f483a70762)) (q (w 0x9443c084f30d46 0x1d043be81250a42 0x1e141bd80630792 0x18c06f877300ce) (w 0x18e1c88776806b 0x1e1401a805b0eed 0xcfc006877b00ce 0x354006c0350eee))) (q (q (w 0x4141c140358ee6 0x1dd41b18293059a 0x1e04007877b0ee6 0x87a006c00d006a) (w 0xa34045403594f6 0x17b41108c4480b7 0xa8439288b91022 0x218435185fd0efa)) (q (w 0x322445886991026 0x1dcc27d86971072 0x148407a800d0ef2 0x27ac61589da80cf) (w 0x11dc28489651766 0x1a7c3438699104e 0x4dc0108c4481ab 0x106421084c9017e)))) (q (q (q (w 0x37e34c881310c2 0x3543c1839f00cd 0x1dcc006877909f6 0x2d3442340f38efa) (w 0x27ac63b80de820b 0x13ec34f8687020a 0x111c1628b1c820b 0x106406f84090ace)) (q (w 0x259c34c881310c2 0x173402340df8d42 0x37c23c84b1008f 0x20ac248877b09de) (w 0x1df408285111566 0x259c34b883906f6 0x1de43b984fb0d42 0xd542814105801a))) (q (q (w 0x11ec0fb84c1022b 0x47627d869f0d0e 0x474082832700cd 0x11840e980f501e6) (w 0x1e0c350896709e2 0x343bc84fb01aa 0x150a033c77d0ee6 0x20e40e98499064e)) (q (w 0x13ec35089670d2e 0x14f206ac00d0ef2 0x7c4423850f073e 0x3ce55984b7097e) (w 0x26340dc809f0ae9 0x102451a8419003e 0x180430184470b56 0x124c3bd86cf09de))))) (q (q (q (q (w 0xf416280f30922 0x1dcc3be82f105d2 0x3ce006877906f6 0x35407983550611) (w 0x2184278846103a6 0x1a5c41c86991026 0x1a7c34386a112ce 0x1bac006877909f6)) (q (w 0x73429a406780ce 0xc9c4ba806081ab 0x11b42b586150b0e 0x2bec4c640f3813e) (w 0x2a4079410590c2 0x41623c83a7020a 0x177c3dc88790a6d 0xf4082411d8ab6))) (q (q (w 0x402082c35505d2 0x1ddc4c48105015e 0x1e0c28980d5023a 0x1d043be847508ee) (w 0x218435185dd03a6 0x1a8432689670d32 0x343bc877309f6 0x3ca06ac0670f0a)) (q (w 0x26241d882e9007a 0x18f201ec355074e 0x1e0c01e877707e6 0x1d043be80f7017e) (w 0x1e14350864d12ce 0x844c8877b00ce 0x218420c84c9188a 0x204c0e980d50842)))) (q (q (q (w 0x1de43b984fb0d32 0x12440cc40bf801a 0x259408d80df0b52 0x44c1178783077a) (w 0xe4c3758b410d96 0x209c27884610efa 0x1a7c34386a112ce 0x1dec033878509da)) (q (w 0x8404b84c31322 0x218420c84c9188a 0x204c0e980d50842 0x1de43b984fb0d32) (w 0x85a06fc0bf001a 0x1b2c0e6822f021e 0x1ddc1d98b210f06 0x311404b80bf01be))) (q (q (w 0x106421084c9024e 0x1a1c033878501aa 0x1a6434f88611026 0x74c3b984f109f6) (w 0x336a033c00d0ef2 0x14044098197024e 0x136c283853f0d76 0x2e0423a85370a6a)) (q (w 0x73442a87850926 0x102c0e98355024a 0x3400787790ef6 0x1e0403180670f02) (w 0x19c04740bf80ce 0x4cc0548366811f 0x1de43b9877d0f0a 0x191c07540d5801a)))))))) (q (q (q (q (q (q (w 0x1bac393807d0b2a 0x49406a8559072a 0x1dec05f808f0eee 0x1df40338781001e) (w 0x19e00687790ee6 0x141c2618b1f0a69 0x7c16c8b1c80fb 0x16c430081b90002)) (q (w 0x28d41b282f70b9a 0xc9458e40018992 0xd0c655408f85e2 0x25ac17688db0136) (w 0x18c4430852b0cd6 0xb3420582930c5a 0xe5c16686eb0706 0x1dec1b1877d03a6))) (q (q (w 0x1dcc0558781001e 0x343bc80670eea 0x2fc1d98776817f 0x1dcc03387750526) (w 0x2fe1e0829280cf 0x35603387090ee6 0x1c243b983b500c5 0x18e06a877500ce)) (q (w 0x1dca06fc0a502e1 0x3ce0338709076a 0x74c05680df067d 0x204c351859d10c2) (w 0x18c3c084fb0d32 0x343bc80670e12 0x1dd407987770ee6 0x3c65f400d81aa)))) (q (q (q (w 0x25143f040638d92 0x1f3c23a812c80cf 0x1ebc3e388730a6e 0x1eac43987be81ab) (w 0x13c414380d50062 0x3564898281001e 0x6dc09a814112e1 0xc40de82290352)) (q (w 0x9ec138825281e7 0x1e743a48245169a 0x762079c0f3006e 0x204c43082b7023e) (w 0x1efc462828081ef 0x1ebc3db80f28203 0x1a5c2f4881b01ee 0x13e427e86a30d32))) (q (q (w 0x226c42981bd045a 0x3ce06a816f1226 0x35407980cd0735 0x19543d5828081ab) (w 0x3ce2af889b0ab6 0x1a8c2fe818110a5 0x3de3e3889b09e6 0x14fc41584990001)) (q (w 0xefc5d7807d188a 0xadc07b822d09fa 0x259c07987af0f8e 0x17f443088131072) (w 0x1a8c34c86970d42 0x244c44d84f30caa 0x3542af855b02de 0x1be03782a081ab))))) (q (q (q (q (w 0xc4079c265059a 0x3de06a826d0f0e 0x31142c984cd15cd 0x256405282b702e2) (w 0xefc32e4105814a 0x189c06c8c4500ae 0x19842ce866512ce 0xadc20586630cb2)) (q (w 0x1ebc08280d9814a 0x1f1c0b7800f0f8a 0x4143ce87ca820b 0x3dc3e187110de6) (w 0x3de06a81cd04da 0x3dc136879d00f5 0x9b407940f781aa 0x1e1c07b803101aa))) (q (q (w 0x17a403a40d581aa 0x209437940759066 0x94203dc07b0f5e 0x1d43df85c10792) (w 0x2c03d82cd0062 0x35444d800f050e 0x1ee33f853480eb 0x1d606a8b5300e9)) (q (w 0xb8c007870d050d 0x1d4006889b10a6 0x5f445387be81e7 0x10bc35a81e908ba) (w 0xc431b82651136 0x1d400680f305be 0x1d4512800c81e7 0x8cc3df40f381e6)))) (q (q (q (w 0x4163a486b081ef 0x144c4b084710eb1 0x3da080c0310202 0x1a5c22a81010ab6) (w 0x206c082803109f6 0x13ec35186970bd2 0x3de0798a25001a 0x406249837d05fd)) (q (w 0x144c2a7822b0a65 0x199441c810a820b 0x7c43b3410b8926 0x1bec3f184b9096e) (w 0x47613682028237 0x47e45287530e0d 0xbc4174801d0619 0x4960e684fc803b))) (q (q (w 0x3c40083b304c9 0x164438f4133885e 0x1a2413241458d26 0x1f3a0a3c42f001e) (w 0x11320a4c7bf0062 0xf4a0b8c4490d56 0xad20bec7af039a 0x29455e4193857e)) (q (w 0x1f14648800c814b 0x1c2c42a4199801e 0x1d41cc41a78416 0x15640d3801315ca) (w 0x664278828509ca 0x1bcc05287ae80eb 0x29613684f1050a 0xa1457280d50731)))))) (q (q (w 0x3560cc801309e2 0x284c0e680a50e21 0x2cec29f40a581aa 0x150c559858281ab) (w 0x17cc36189dd067a 0x179441085e90d0e 0x50c10487c30482 0x3240db81a9039e)) (q (w 0x124c3a787c70326 0x1f3c009800f0f8a 0x66403a855f0f82 0x29427882850de6) (w 0x2942af87c102fa 0x13c414286f304f2 0xeb 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,32522068897121822232387686919896344485337493831720),(1,15385413288531457646644),(2,25389360799403214108672004),(5,163),(6,1376296),(7,2040039),(8,262474118076943804446558969862),(9,136901614182452),(10,15033630841),(11,14631420108),(12,9798992004),(14,15090913876957219430418),(17,32439150198804),(18,13134568224772870938629),(19,175940651163673),(20,572025879065829436),(22,572010485298888735),(23,1613965),(24,16979255381),(25,1044961022799282325),(26,1000371015595913800335485181981),(29,125352714993761),(30,479172073122684142154101594782806757777412),(33,162734633459748),(34,3375145),(35,6652892824117005601132842364534852),(37,9076870068535266394247),(39,5679337161630568141760386211979282),(42,10920927381589449711621),(45,314474552821487174362648133663),(46,29318960121565953266982929),(49,981897982155620454),(51,195728371441749),(52,572008833749524500),(55,5839044668),(56,84628570716002654687010834),(57,7464738897167047245439450976124976),(58,139104932773974),(61,107603733124206561296154660),(62,13135221294549273714756),(65,16040190086),(66,3910939451399428431876),(67,554659403773521579766935830664),(68,6510272543),(69,15053115179580162408479),(70,7674566190327676338225),(71,12101519022650376617992),(72,25301082222),(73,51679127052307),(74,1153061709051338971),(76,2515281261344844608879709879582724),(78,224857241894961),(80,2535563674273374365200950015369241),(81,463918593931976729),(85,8120885333),(86,1878047778421514269),(88,1319623417410527310),(89,56631425908783),(90,84122639949876),(91,572013784035098655),(92,846763051877277829),(93,86321931657268),(94,84122639835188),(95,5839167517),(96,93695662135244239982149676),(101,27716673606),(103,13578406980197492211757),(104,12819341486),(106,572024230268207184),(108,107900540574275572928323609),(109,8449572657244570042420),(111,59157542524970948425174545473355358233),(112,13909417055257245786143),(113,7464233776522707315436455253901390),(114,9076843046387409870887),(116,572025878931275826),(117,106395802780203537242775577),(118,1024059),(119,9113736533432499208244),(121,139103523578070),(123,1139534415145148503),(124,572010483016966175),(125,1288081174568362013),(127,14095024016102882517052),(128,8523669591),(130,633902378470275646620194537525),(133,227057674805286),(138,558504633950674972),(139,1842018980395655174),(140,68727597776921),(141,7464303100560555035856081489592344),(142,1022418281489211444),(143,7139717697535322564741590621192223),(144,1824004580007124998),(145,1896073720326619161),(146,1139528366152908828),(148,1387137825308483604),(150,4685959441763011436629),(152,136903559659561),(153,138553968230497),(154,12013690932),(155,10773132750418941878276),(156,495455339148984400),(157,10773348927599370608644),(158,95119098552372),(160,92919806599220),(161,125905424130100),(162,16912711777),(163,127004062974049),(164,139654957023358),(165,774711505958502453),(166,314474553374853472174760861705),(167,22012338184),(170,262474420308376188456381071364),(173,138555177050236),(176,10847144907794660253702),(180,103915459944500),(181,572025877991956559),(182,126455716831366),(184,631423777533779945867128914054),(185,1396174161554251780),(192,175929981485081),(193,2550341652),(202,572013784303648806),(203,846777896962129972),(206,207266062876697),(208,517250301749823222766139517874677322563630),(209,572023680243867679),(210,828760198978109492),(211,140204713123893),(212,846777896961998900),(213,846774597487591476),(214,102266259734690),(219,846777896022474804),(222,101716168220724),(223,12550823988),(225,842263300809064500),(226,139100906020916),(227,8437744867727010811438582227894313),(230,139100905775156),(232,1153060609606262836),(234,851275997957562420),(237,42374213577181429352227435052864430230),(241,9445872477611964604468),(244,69825901404201),(246,222122824515637),(250,1657393387718156329),(254,59378191638545),(256,1139514621251829812),(257,1022420481855488052),(258,3726634162788906508308),(259,68008866462291280396353588),(263,202326044966953),(266,70126147029240944149037108),(268,1139542110049198132),(269,8449455555407921709108),(274,3557138452),(275,454910295165706260),(280,1878069770868924476),(282,55617007907890002828402740),(283,633902378470167534938625310772),(284,9334881253798960111668),(285,1139511871331786804),(286,860291444220592181),(293,70126147164345635039248436),(294,86321663098932),(296,1148557009912316066),(297,262474118076930293647676858374),(298,138548733771828),(300,20804247611),(302,1860040527677202491),(303,1878070867628875802),(305,138546787024920),(306,8053899348),(308,572012684523585577),(309,7748194943147759593633510526124062),(319,228705666981956),(322,117658012811350),(324,13134536697924198768681),(326,1842040974185308206),(327,8523817063),(328,117656267989076),(329,8322211925),(332,136353804419100),(333,572025879535591472),(334,69825498636341),(337,15385147562958229315620),(339,15975438872463469281308),(340,434205),(341,11437359643463193247748),(342,1144052852273717333),(343,8523726908),(345,56494705102122083274512523221138636820),(350,1603336999258464333),(352,56630687711273),(353,13691822212),(360,67627347927078),(361,69826371182630),(362,69827176489001),(363,3800470679781908987911),(369,1026938368556343321),(371,9334881261495541506100),(375,1148548762098712766),(379,1837526928123871308),(380,1787995574197452818),(381,846777894948724788),(382,7464233773500023754950616786796588),(383,69825901346903),(384,202317522280489),(386,197370861035623),(387,3984960646211441074212),(391,37480722248671019294900268),(393,881443836964103230413219414052),(396,8449455560357066211380),(398,69826371133534),(403,180326282944580),(404,202317387915312),(405,69824827482120),(408,227057674674255),(411,1603350193733673028),(412,8523817070),(413,26391030841369),(414,202331615248429),(416,202317522370639),(417,218254735982601),(429,1400667318572490772),(437,572010485298888783),(450,227057674805318),(485,314470321581096005162399907893),(488,4612149944720183435332),(498,3578974621465345032200),(502,8389599291),(503,311992929939422362203222278174),(520,15436906723),(536,210015244730415),(537,15975119085003753037832),(541,56631359103007),(542,2751774745),(545,1121519466946756632),(549,1071984270166769830),(551,1603451898894786628),(566,1787975784867209222),(567,1540401503373287455),(576,1603350193599430733),(582,7382769712),(583,138554371571884),(592,13503584176538181550126),(597,56628204478471),(598,8120377351),(615,1945622115810689074),(638,139102583488540),(646,1860055372158091323),(661,3481929),(664,436896998315393055),(669,2400521),(678,2539687),(680,9445881510652762874046),(682,1135032458745126981),(691,12545105580344356315145),(693,216055242866692),(695,153934379556884),(696,1751958533056086060),(697,222652312633348),(700,393254),(701,53332622671913),(702,5172586445541567549735895783719047),(704,59378997100592),(706,423386199231971366),(708,3350799),(709,16913186940),(711,1148538315932745878),(715,3449113),(717,3514649),(718,3547417),(720,3383583),(722,3514655),(723,3547423),(726,1031448570488528965),(730,3252519),(731,1387164214594281513),(735,3449129),(737,1564845),(738,1333091880732508185),(739,1008876141962584151),(740,1751958535203831884),(741,1783483730447679532),(742,1769972933713313868),(743,1819512527466643500),(744,1842030525603495980),(745,227055661408287),(747,9408956494009484279928),(751,1148557009174143191),(753,8389492796),(756,3547447),(758,307041168527758110209454997532),(766,3547457),(773,572025880273846332),(774,2941257),(776,1824016129241759820),(777,6510329916),(778,1783483732595425356),(779,224307217989731),(781,3318109),(782,314474553006004159643245723692),(784,9866318128968148636693203666834224974261846712328),(785,4686022494356817879087),(789,56630687875110),(791,69826371108912),(793,463918595878469670),(797,122608230867024),(799,140204712927353),(800,1148557009912324193),(801,110628150043578852197384245),(806,3514721),(809,572024230268166182),(811,4563607569),(813,3481897),(815,3481957),(818,3383655),(820,3449191),(822,117658214146076),(828,1477224662806241285),(829,126458199482470),(831,1603411766250340388),(835,3481969),(836,1116978477548707925),(839,1603350193599184932),(841,10470006881),(845,123153423269975),(850,123159664599136),(851,13134568224770857803817),(854,15385039458423552778281),(856,139103657705574),(859,51682885181460),(860,69827109330975),(867,841887481988622120654861598757),(868,1117012568181407864),(870,139103255052384),(871,99143944944950097314693188),(894,69827377963111),(902,6912925737),(914,21475827757),(917,8121040921),(923,202316515500080),(926,1026906483659120725),(930,138555176222816),(934,9445881522749001416866),(937,193520556695583),(941,22012338246),(946,1878069770868924436),(949,9298203974172413624452),(952,96724396223258462540472326),(959,309517049676361638518802726956),(963,1548409),(967,136895707906072),(971,309517049491862643444774125572),(974,991292),(975,202318528946193),(978,1144039658134085701),(979,991249),(980,1116972980930379896),(981,8523538463),(988,1148557008301646014),(1009,4095641104608263618604),(1028,1477237307995709508),(1031,188022797295701),(1032,210015244501075),(1033,3416421),(1035,37480611523167282027659292),(1037,3383639),(1040,3383607),(1042,5704687641),(1043,3416445),(1045,210015244730471),(1047,193520556818511),(1048,11806393638217872670749),(1049,2539573),(1050,140204713017569),(1051,1035913683048079445),(1052,3383679),(1054,188022327517254),(1055,69827176546352),(1058,140204713124076),(1059,4021845121114304888878),(1060,1612349146651205702),(1064,24696938593),(1066,140204713124028),(1067,210562987049040),(1068,833250051756556328),(1069,1144050652847726677),(1070,1612459097813557295),(1071,1878056575655247892),(1072,3416405),(1076,32988906012692),(1078,1837526928593690702),(1079,14966071337),(1080,3137857),(1081,140204712927420),(1085,1842018978516606982),(1086,13134545706773861802025),(1090,3137905),(1092,8121016407),(1093,2547760),(1094,32039854985043497118449708),(1096,8389599261),(1098,702645111263764504),(1099,3416373),(1100,85770296369236),(1101,139104865665144),(1104,9482775008688068108373),(1107,1148557009912398008),(1114,991280),(1115,32038784929746193150550022),(1122,227057674674207),(1124,9076870067981147463751),(1126,454896551270359060),(1128,21475328041),(1132,1445702215133593620),(1139,335897),(1140,1144051209650290712),(1141,1652879343401680972),(1142,227069955727447),(1144,3137879),(1146,3449161),(1148,37480611523167282229002268),(1150,572024229193990182),(1154,2582850441485029261320),(1158,1265571975343562822),(1165,10330654116169869017113),(1170,224868919058457),(1171,37782842955549641508503596),(1172,9335097462319832735908),(1173,391858252256002086),(1175,69827176546364),(1180,2810167),(1181,188023401275477),(1182,1148555905367113890),(1183,10920927384338698674214),(1185,7464233776522707238867563194990636),(1189,1720444885033345118),(1190,196819762864198),(1191,1139537164662710374),(1193,631419243840446821342454792354),(1195,2621481),(1201,1783483730447704108),(1202,208915598884909),(1203,3514697),(1209,69825498701908),(1214,9298194910891219886167),(1215,9076816018191838306482),(1218,2621617),(1219,3547433),(1224,1603340847884836949),(1226,1144000075715584085),(1227,20804755494),(1232,1477236208819634246),(1235,1148554809748234424),(1237,210015244525647),(1240,9408884439714182652111),(1241,3221430292),(1242,18790686725),(1244,6912925703),(1247,314474552821487180410968842286),(1249,1139547061006106812),(1253,10920927384338228887560),(1256,15053106172381041901644),(1257,572025878931275824),(1259,4058770141607283261478),(1261,37782842955549641307177004),(1262,1657385142790660173),(1263,572010482547023901),(1270,16644243543),(1271,69827377963102),(1273,126452360929364),(1285,911156513711604124449669333036),(1288,572025879065493552),(1293,210015244755054),(1295,1130533264211607716),(1297,56630687735849),(1298,991273),(1299,210015244525659),(1300,1837526928593731665),(1301,139104060145843),(1304,13577943186407525318704),(1306,1603336999258464292),(1309,153937332346899),(1311,2539579),(1312,2539539),(1317,1139548157295329328),(1319,1612345298024710185),(1322,563005484462972945),(1323,572010484359102495),(1325,43985028718600),(1328,24696938576),(1331,3137817),(1332,238050575900698),(1337,136347831435361),(1340,25636626539),(1345,1612464595372122159),(1347,563016480653590596),(1349,66522131365896),(1353,195719848370212),(1361,14094897809208564785231),(1363,21475860539),(1369,210015244632123),(1373,3547196),(1376,47834460635186),(1382,14942434715138039472204),(1387,69825498259487),(1389,1657393389127729200),(1390,125350835462169),(1392,14462706768234515324934),(1396,491570),(1402,7564011834922329342097),(1403,572017632325533727),(1405,1585447395251576900),(1406,18790686727),(1407,153937064288281),(1409,13209454080476299665487),(1410,170431214927919),(1411,6287809451552326234636451158573060),(1414,1837526928123895886),(1416,1585320400517718047),(1418,8120967262),(1421,463918595878305799),(1425,196819494387791),(1426,210015244574814),(1444,69827377963118),(1445,188023401275411),(1446,991279),(1447,8120582182),(1449,991285),(1451,153935184896025),(1453,1612358492500041815),(1468,1024053),(1470,51680402202650),(1471,1153060609606852813),(1472,4058770140507771895876),(1480,1126035161941164083),(1482,76775866388575340004229286),(1483,188023401275474),(1486,24696963089),(1487,138554371571901),(1488,202317522141225),(1491,195719848542285),(1492,572017632325910608),(1494,69825901346857),(1495,21475074069),(1496,195719848419405),(1497,208915598770235),(1500,1153045213624926303),(1505,2576140874392596791768803086647340),(1506,9408911461862038323398),(1525,202315508604967),(1526,76776087826073664924418232),(1529,4686022490508124471376),(1539,136894969708568),(1546,161079661477892),(1548,3726548580652896616489),(1549,572017632325910576),(1557,1697926886695206991),(1562,572025879065337881),(1563,69827377741911),(1564,1540300897388216351),(1566,572025879065829446),(1568,170431214952489),(1569,210015244755047),(1573,32040039452484234213965868),(1575,14093884496543895789647),(1580,12101519022649772417049),(1583,563016480787832917),(1587,32038674262799146375233540),(1588,10773132750418941878293),(1594,1842030525804879918),(1599,1333091880732368901),(1601,202317387915335),(1604,210015244501039),(1606,1657394487230062640),(1607,153937332379673),(1608,843817),(1610,69825901371479),(1611,202317387923497),(1615,21475328045),(1616,21475860525),(1620,1639378441399468076),(1621,1783494179029688398),(1627,188022327492615),(1645,1603338098971279396),(1658,8264843990133075779605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752834 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c052c04105d9 0x5f60c8800c8193 0x320c8c4df0351 0x4d40d241438286) (w 0x2d417d4135816a 0x30c06287a8816b 0x14d4409867e8187 0x100412a86470a26)) (q (w 0x1f9415b83550766 0x216410d81b7024e 0x64e1e4886f001a 0x336a0ccca730fb1) (w 0x26843f786071026 0xadc1c782c505ba 0x6a43f2812709c2 0x3140de821b036e))) (q (q (w 0x340fd8a4a818b 0x66412a8513018a 0x1f643dd819306aa 0x31614284ed0726) (w 0x320c9c4db0351 0x634006406580ca 0x66600787c4831b 0x1b4c36e80ab0da1)) (q (w 0x1ef43db8118836b 0xfdc1fc80168373 0x22345148b108377 0x14d20e5c27518ea) (w 0x157404a41d3943e 0x75e1c884fc812b 0xb5a0ecc49f0c45 0x5ac149415f82be)))) (q (q (q (w 0x5c6275817082d7 0x1720edc4eb03b5 0x93c006405d83f2 0xadc1e8829283bf) (w 0x4f609e800c83c3 0x320f2c4590019 0x1b400641f388aa 0x1ae035800c80db)) (q (w 0x320a0c1410019 0x594006416382c6 0x59e0b3800c82cb 0x3209fc13f0019) (w 0x5fc0064185830a 0x6f60de800c82ff 0x32009c0130019 0x61c00641898312))) (q (q (w 0x63e0c7800c830f 0x52a006c18b0019 0x5bc230414b82de 0x62e0a1842882df) (w 0x1b320fcc05318cd 0x1faa10bc37b01ee 0xf9210dc7f5001e 0x11d44e1421d83f6)) (q (w 0xecc353826d1002 0xadc3ec88130d5a 0x1fd415b81c6843f 0x272c0fc893e838f) (w 0x9bc13a81c683f3 0xbcc1a686ce838f 0xadc08b8603038e 0x16f40fc81550c0e))))) (q (q (q (q (w 0x1fd404f826f04ea 0x7e40648227015e 0x27c15b87f504de 0x181c2de8227015e) (w 0x14c05281768193 0xc02052c6070b7a 0x197c43e82d9065e 0x4bc10682230bb2)) (q (w 0x10240b7844c82ab 0x104c2ec865f0512 0x1fbc27785b7056e 0x54416282850592) (w 0x45c301815503f2 0x32415b812f014a 0x27c05785bd0d06 0x45c43687f5044e))) (q (q (w 0xadc09780a5044e 0xd1c43640c98fea 0x29408b80c905d2 0x4bc15b87f50c0e) (w 0x200a052c21f044e 0x322416286c90b1e 0x172c1748323064e 0x11b441c88f50c2a)) (q (w 0x325c02986810d0a 0x74c23a8355043a 0xbc03b80790296 0x43c05c81070186) (w 0xe9c3fa805d0dba 0x1eec1d880ad0e3a 0xd54107402f812e 0x310202ec7d91386)))) (q (q (q (w 0x20203cc1fb1116 0x12541a0403f807e 0x1f3430587ce8103 0x1f2c42d87ba815b) (w 0x30e13a8c9e8173 0x3260f289910fa1 0x2f605e8141036d 0x4be0be816d0319)) (q (w 0x37417682b10429 0x18cc0a8818d009a 0x14ac0f288330286 0x18d431887d10bd2) (w 0xb340ef883d03c2 0x1ec41b1800f0fa6 0x1f4c0f087b0809b 0x288c3e940dd801e))) (q (q (w 0x164482414b801e 0x259436341558572 0x261c43088270086 0x15cc33786670b5e) (w 0x131c2658213149e 0x55414983630582 0x10e166815903f6 0x10c0af84cb1635)) (q (w 0x1343d883630296 0x10e06e800f0fa6 0x1363e985c705fd 0x376021869b0fb1) (w 0x52e1c1832d0701 0x1ac0c281350031 0x2d2c1a1415580ca 0x5b6005874c82bf)))))) (q (q (q (q (q (w 0x5be14b82610a65 0x109a0bbc3f5002d 0x1eba09fc487027e 0x3743e0418581d6) (w 0x27604e82f6838f 0x7201ec3770079 0x116a00ec09f06ee 0x15340c3818f0286)) (q (w 0x2f405a801900ca 0xa943ce81eb04da 0x17a42fe81bd09e2 0x270a04fc4fb0d46) (w 0xccc25b84750f0e 0xec458a839f07de 0x13ec34f868709e2 0x22320c7c3550156))) (q (q (w 0x2d4c04f41d39606 0x5b204fc4f1073a 0xfcc380816d8ab6 0x77e1c9872b09da) (w 0x1bec5308aff1299 0x1994351859d03be 0x13ec34f86870d2e 0x156c3a641df8726)) (q (w 0x13b40ef87f103f3 0x36a0efc00b07e6 0x323c37940db837a 0x167433680f301b6) (w 0x156c28986a303a2 0x2ac0ef858b09f2 0x27a0efcb53013e 0xd7400b420f8726)))) (q (q (q (w 0xeb408d421386be 0x1e7413e82730a4a 0x1a7c34386f9077a 0xb9421a411b89f6) (w 0x119c2348a610fd6 0xbe210ac11901ae 0x12b42e785cb0242 0x9f41398a41169a)) (q (w 0x48627d86a30bd2 0x199434f86870429 0x13ec351859d0d2e 0x46e0ef820f0236) (w 0x36c37981210f39 0x19ec3e38c5f0f86 0x2d4c05581df0236 0x85443987bc8237))) (q (q (w 0x1a7c2ce86650d0e 0x1bc427d86a30d2e 0x27c3ce826d0726 0x3dc3d7409f8236) (w 0x27c44487ae81ef 0x60204fc11b0f6a 0x5440c4411b8fd6 0xedc2928a0a8243)) (q (w 0x1edc0c041df8752 0x13d4107c6a30bfa 0xfdc00b42158de2 0xeb4194877e843b) (w 0x17f43fc8180843f 0x742111c4fb0d46 0x17f408d42298a26 0x11bc396411b8d46))))) (q (q (q (q (w 0x1a5c2f4881b0f62 0x8ae3d784f30d46 0xfba116c0ab0f81 0xadc193822f874e) (w 0x1bd2119c733162a 0x15f400c41c7838e 0x6440df813d02fe 0xb9c11d8239017a)) (q (w 0x9260de81cd0176 0x109c019852d036d 0x12a127c40f0286 0x4f400c81ad094a) (w 0x8e405e8191037e 0x73405d82e70476 0x6da025c1bd09d6 0x10a4019831b173e))) (q (q (w 0x103c0f98143084e 0x24a410e823684af 0x50c12789b10066 0x270a10ec40f03e6) (w 0xb1423a8953038a 0x45415b89a10842 0x5fc00583a7076a 0x259c2788127027a)) (q (w 0x1cf434c881300ce 0x13cc350800b0492 0x2d4c0de8255043a 0xadc0394115813e) (w 0x6fc0cb407386aa 0x61c0f58072827b 0x6410080bc80e7 0x4d4039816702ca)))) (q (q (q (w 0x1a844b384eb022a 0x554279869f0d0e 0x87400582490e7a 0x27c5a981bd04aa) (w 0x97415b800080e7 0x1d4c3ce8725111a 0xaf41198b4d074e 0x14e439e80730812)) (q (w 0x17f434b837b085e 0x1a8432689670d46 0x13cc34c881300ce 0x95412481bd043a) (w 0x6005809f16a6 0x1a8c2fe8baf10bd 0x20c2039c4f30d32 0xebc27986a30bfa))) (q (q (w 0x14ec0304115877e 0xcbc23d8b9d026e 0x7c4d08c830596 0x18615b808f0692) (w 0x1f443898073022a 0x2c124800100e7 0x1a1c3508967019a 0x1a6440980670d3e)) (q (w 0x6f412a821d09e6 0x62000c09f16a6 0x59c10c80bd016a 0x23e0de8447089a) (w 0x28d4093811d0f39 0x2684162808f0812 0x259c0de84eb06aa 0x13cc34c88130d42))))))) (q (q (q (q (q (q (w 0x87439e809f16a6 0x27c5a9804b037a 0x402580730016 0x204c4b3868700ce) (w 0x13cc34c86a10d3e 0x3340de8255043a 0x65a9809f0016 0x320c0f888eb0941)) (q (w 0x270c23a84c1096e 0x52025c4f10762 0x88c13140018002 0x1ce1d98000802b) (w 0x67c1fb82970aa1 0xc6c24780170336 0x50c213818b1362 0x2d4c04f840f03e6))) (q (q (w 0x13c400085210aca 0x45615b844e811f 0x404787d108ee 0x1a6440986a30bd2) (w 0x12a000c07309ee 0x26841d383b5024a 0x63a025c3550f8e 0x1f0c06d86f3030a)) (q (w 0xa4c2c587c70096 0x16744b3864d0d0e 0x13dc35186a10d3e 0x2d4c04f842f0a72) (w 0x411683b30002 0x12e1f981f88003 0x1ce1f984eb03f1 0x27c5a98001002a)))) (q (q (q (w 0x5445a740158016 0xac0d5800d0412 0x123c0e081c90586 0x109c21480330636) (w 0x27c20781f30286 0x840588136811f 0x1d94347827d00c2 0x204c37b82b70462)) (q (w 0x204c033819c8043 0x259c01084f30d32 0x19c34f86870d42 0xe4c27986991026) (w 0x2c0398015011e 0x560008b53013e 0x1bca000c63f0001 0x1f1c5a980db0232))) (q (q (w 0x8605580010b16 0x204c35185e90229 0x1f0c23b84f50d32 0x54000858b0042) (w 0x124446440018156 0x564ee875b174e 0x59c00a8831102d 0xe7c05a80bd0032)) (q (w 0x1e7458a875304da 0x204c35185fd037a 0x1a8432689670d32 0x1cb4279869f0d0e) (w 0x13ac290821d0f66 0x27c5a981bd0f6e 0x9f408f40158002 0x1e745a68aa7076e))))) (q (q (q (q (w 0x1a8432686a30bfa 0x5412a872d09e6 0x43d88b530f6e 0x41158001042a) (w 0xe4c10786f0802b 0x86000801509ea 0x401080f70029 0x50c54387b2802b)) (q (w 0x73c5f5823505c2 0x132c108804104a6 0x91465080cb0e1e 0x1edc00588910482) (w 0x2d4c04f842f037a 0x17f43de80210f5e 0x1a1c34b86a30bd2 0x400a84f70d3e))) (q (q (w 0x840dc86f08043 0x250a000c001002a 0x289400040158fc6 0x860878af48003) (w 0x20d2020c7d50e55 0x5a418c4061890a 0x1ce101803280cf 0x8a2047c1bf12fd)) (q (w 0x1d4c308409f8ab6 0x11a058c3a70762 0x1fc086404795f6 0x3de4ca87be80ff) (w 0x43638789df0e59 0x3aa011c20d0045 0x17dc2fd85970c9a 0xf5c24c831c81d7)))) (q (q (q (w 0x4561eb836a821f 0x27208ec09d1365 0xf2c5d4862f0696 0x1b92034c02300d2) (w 0x212400a411f872a 0x21543f987e30592 0x7c4308826d04de 0xa9406181ed0542)) (q (w 0x192c2fe86650d0e 0x3c29086510c8a 0x8c0e58868802b 0x23d43f9801d160a) (w 0x17cc2fb82511042 0x1d4c0f683c910da 0x47c00a80b10802 0x82c1aa83b1074e))) (q (q (w 0x1bea00ac00b001e 0xf200ac015072a 0x17dc2fd88f50c9a 0x5439c403d815e) (w 0x169c03f40af904a 0xf640368651010e 0x27436e81cb0646 0xff40f581ff03e2)) (q (w 0x19f4321407f8fea 0x208432680b10ea6 0x12342f985fb0fc6 0x21a413a807f054a) (w 0x21e3fa820b0046 0xa94150826f00fd 0xe9c0578087007a 0x5437f87f50762)))))) (q (q (q (q (q (w 0x126c2464015904a 0x29e203fc09d111a 0x1fa043c851110a 0x43c03fc023044a) (w 0xf403f40af8152 0xe9c08a861103da 0xec405783550762 0x5600a8087074e)) (q (w 0x8c1d883a70239 0xf5c03440238152 0x2a41d883a70046 0xd1c24e8ba88047) (w 0x2a8c581403d87ae 0x1a6328866f0d86 0x1ce4016c3db0059 0x21e2fe81ec80ff))) (q (q (w 0x21a057c0150f75 0x205c1e380690c36 0x1efc320825080d3 0x143c5f940878016) (w 0x1a61aa8069079a 0x1a418a89730271 0x3d429083550f6e 0x3c04389f304ca)) (q (w 0x1eea00ac015015e 0x54034c71d076a 0x414245823c810f 0x94442a85590376) (w 0x2c274800f108a 0xe5401186e2815f 0x2bc07b83b50e32 0x2bc08680f68047)))) (q (q (q (w 0x5600a80870046 0x2002011c1f3084d 0x1412043c01514e6 0xe5438040af83ca) (w 0x21c5bc87bd104a 0x9b402e4015802a 0x166c34385fb11a2 0x2a41fe856f0b32)) (q (w 0x545bc88010f76 0xff41bd80a4810f 0x8840178646814b 0x1004136827504de) (w 0x2943f283550af6 0x21c37f87bb06ee 0xbe5bc8801002a 0x45c30780530865))) (q (q (w 0xbc1ec886d003a 0x1eec0fd87f50e72 0x17200ec355002a 0x1004136864b0d0e) (w 0xbe1aa83fd0af6 0x225c343812905f9 0xa940fd85f50bf2 0xec41d3802f07b2)) (q (w 0x2004113835503f6 0x2de400a801d0e72 0x277c39a401d8f76 0x15645bf81ba805f) (w 0x14e005851304a2 0x1f7a02ecad70e69 0x2154029826d1832 0x21e00781fb0fe2))))) (q (q (q (q (w 0x2bdc13a826f1785 0x1cd4052c0f914ae 0x1fac1bb80870fe6 0x3c1d883a703f6) (w 0x9b446687de810f 0x2a6007885500a6 0x1fcc39a87eb0149 0xe9c1d880870152)) (q (w 0x1fc400a81fb04ca 0x7600e800f16f2 0x5600e80790029 0x1ec200ec94f0fa5) (w 0x1bd203cc0150722 0x5403c8395104a 0x20943dd80798722 0x1f641c980790dfe))) (q (q (w 0x35200ac01500f2 0xecc3da40798926 0xab43df40878fe2 0x2a65338ab2814b) (w 0x2c61a38857189d 0x1872061c2b90cf1 0x2c0d640d58936 0x416005893c81f3)) (q (w 0x802086c00b03a9 0x2c4a9410f8016 0x4760058250822f 0x2022005c00b0095) (w 0x129407c404b868e 0x11ac03c87fc823f 0x79c0b7412588ca 0x144c3dc85df0253)))) (q (q (q (w 0xbe01787168273 0x59e39a83db04d1 0x23e418a83111701 0x23c44a54169902e) (w 0x5be1b183e71872 0x6160f781530675 0x412011c40f0045 0x128c4468557039e)) (q (w 0x155a082c4eb0646 0x1b2428c80f1023e 0x3c627587f5020a 0x184a082cad70e71) (w 0xecc149411f84ee 0x1eec5bc8292831f 0x286a0cfc0150f96 0x1c820d6c29f10e2))) (q (q (w 0x1c420dcc717192a 0x28c3f941bb8776 0x7160dc829d0e06 0x1d40e2804d0fb9) (w 0x1360cf800f002a 0x540dd83bb0371 0x1f320dcc19f001e 0x6e44be41bb8376)) (q (w 0x540dd819f001e 0x540e281ba8393 0xba0ddc19f001e 0x2012017c00f192a) (w 0x2d5a0dcc1c90372 0x7161668493121a 0x1f4a026c04d0375 0x1f04389800f038a)))))))) (q (q (q (q (q (q (q (w 0x5402681c70fba 0xbc0cf404d833e 0x540a48015050a 0x13414280dd0372) (w 0xf2408f402f802a 0xbe0cf802f023a 0xbc026c0890e09 0xbe0cf801500ea)) (q (w 0x1c4c00780a30fa5 0x1d401781c70113 0x162a017c19f002a 0xbe01780150776) (w 0x54017804d0e21 0x71c04487c0805f 0xbe017819f002a 0x1d12026c2850de5))) (q (q (w 0xbc0cf83fd03ae 0x1f32017cb790552 0x69c0a4407580ea 0x1ef400786b1192a) (w 0x540cf80750526 0x67c03a82930f62 0x1840bb4089802a 0x3cc0a48095023a)) (q (w 0x3c1fe801d0202 0x1d4044815b005e 0x565bc8015033e 0x2c200ec3970de1) (w 0x2d4c00a402f87ae 0x1860d186e4802b 0x11ac233853f0ff9 0x12e41a2808c8113)))) (q (q (q (w 0xd2404e408d896e 0x1f72051c4b70972 0x43fe40b18002 0x2b344178610823f) (w 0x1fa20bbc3b90756 0x40a4419f8002 0x68e00087208293 0x27420d3c0010f7d)) (q (w 0x5404741b9876e 0x29e4395408f81f2 0x6ee27d86971072 0x1fa0e2c11f0301) (w 0x17cc013407f86aa 0x9042f388210b36 0x5400980ae804f 0x5406d86f2815f))) (q (q (w 0x209c51f81a081b7 0x9640a641a187ba 0x68423e814f0c16 0x1a6435185e913de) (w 0x1a5c19886a112ce 0x5365a4849b09ea 0x6020a7c28d0371 0x1a8c2fe81c514f2)) (q (w 0x68627986971072 0x77a03fc07f0fb1 0x2ba42f2827d0d0e 0x57a0dcc3550482) (w 0x34c2e582ab1272 0x164c13e80d7136a 0xb3407680cb00de 0x71616a86f882bf))))) (q (q (q (q (w 0x1be20e4c1590879 0x1ac09741cb8e1a 0x184381412f8032 0x18637f86fb0002) (w 0x3e20eac015037a 0x78c0b1810f027a 0x54032817d031a 0x6340b2810e80cb)) (q (w 0x64097806b017a 0x19600a813500ca 0xf341dc82710139 0x2ea408a848d0f3a) (w 0x1edc38789f306aa 0x26ac24980e280d7 0x20e4513883706aa 0x13cc34f86870d2e))) (q (q (w 0x1ae07b841300d6 0x1a2071c1510215 0x8e403281f300d6 0x158c0ea814304c6) (w 0x292034c01507fa 0x2ec0db826d01fe 0x209c35185fd0a42 0x13cc34b88390d32)) (q (w 0x1a45398693002a 0x1a600a81d50286 0x1ae3dd83b304c5 0x1a22052c0150002) (w 0x543dd81430472 0x7540348001014a 0x1a6512806180c2 0x124c16a815905a1)))) (q (q (q (w 0x1ae00a806a814b 0x28c41da81cd0e39 0x255c2fc8687002a 0x414401806b0a26) (w 0x1a43dd81fb06aa 0x1ae4396406180c2 0x1ae3fe818080d3 0x1d4c01f858910d9)) (q (w 0x16742d086510212 0xfe06981830b26 0x1841fe80cd0739 0x1ce03981b680c3) (w 0x3fe2fb85971235 0x182082c43b0e59 0x5403941158f1e 0x1cc0e6889480e7))) (q (q (w 0x50c00981e5072a 0x13c4149804d04c6 0x564085412f802a 0xa942f9805d026b) (w 0x454007812f03f6 0x14c381405d80c2 0xa4c026805d072a 0x45403084f104c6)) (q (w 0x17608a83b3002a 0x50c00981e500e5 0x26ac0274115802a 0x208441c85971482) (w 0xa941d385f30bee 0xa4c03a404f83f6 0x17cc0718188825f 0x27cc24682a103d6)))))) (q (q (q (q (q (w 0x17dc23f812281c7 0x73c09ec2a10bc6 0x1edc08a826d021a 0x4c3df88a70f7a) (w 0x1ef444c801503ca 0x3c07187bf114e 0x794009814300ba 0x54030811504da)) (q (w 0x29e44d580fe81c7 0x9b415085f31072 0x58e07582a081ff 0x1584450826d0e76) (w 0x14141fe8115039a 0x794009814301de 0x18402e83b3002a 0x229c0a2418381c6))) (q (q (w 0x38c07f818301ee 0x18400981e5022a 0x1740e4801500ba 0x229c07f87f281c7) (w 0x1fc400981e5022a 0x5400787b50766 0x13c02987f281ef 0xecc3f8812f01ee)) (q (w 0x3c071821b0f6a 0x13e02e806109e2 0x692029c015032d 0x540d4405d802a) (w 0x38e00a81aa80c3 0x4da07bc015036d 0x540df40ff802a 0x4ee00a813a826f)))) (q (q (q (w 0x7420a2c0150399 0x540864183802a 0x43e00a810e821b 0x120c4c0150bd9) (w 0x5410c4005802a 0x3be00a80ee831b 0x8ea0cbc0150471 0x5410341a5802a)) (q (w 0x6ae00a824a8353 0x2ea0dbc01504c5 0x5412640bb802a 0xe00a8002837f) (w 0x62a0e1c0150385 0x54009418b802a 0x50e00a81428027 0x2d20dec0150379))) (q (q (w 0x540c840b5802a 0x64e00a81928323 0x3120a0c0150281 0x5406f40c5802a) (w 0x55600a815481bf 0x31a205ec0150179 0x5412b41c9802a 0x19e00a8066839b)) (q (w 0x61a00ac015013d 0x1ca04fc151130a 0x8c0f980650a5a 0x732011c143037a) (w 0x119c0c04073837a 0x13dc3518b490bfa 0x9140ae8122830f 0x2e629c80b8839b))))) (q (q (q (q (w 0x276a0e8c70d0f5d 0x27c08541d582ba 0x55435186970bfa 0x8c03284f30fa6) (w 0x6f41ca87d90ac6 0x8e02785390286 0x143c19e8737061d 0x17cc3408ba10972)) (q (w 0x4d42498bad05aa 0x28943ec406583f6 0x104c03287d3001e 0x13c37a81b70046) (w 0x1f4c51280728047 0x14841ca87d90dfa 0x8e02786f50046 0x2362020c04f0082))) (q (q (w 0x24bc15082b1098a 0x14b42498cf5085a 0x14143e9826d028a 0x13a408a81e50026) (w 0x1ec402087d9001e 0x50c01180cd009e 0x1f4a04fca250047 0x27c3ec800f014a)) (q (w 0x13c3ed8023009e 0x7940098bec8047 0x14e402087d909d2 0x27e011804f0a42) (w 0x1f6400782d50fa5 0x142404f8041026b 0x1a94011c04f0046 0x3bc2824041809e)))) (q (q (q (w 0x7940a185390ac2 0x1b3402087d90026 0x4d2020c023009e 0x162c28480410156) (w 0x1ec401186cd0f82 0x1061c98023809e 0xd3c3388ca9096d 0xb240ae888d0ae2)) (q (w 0x20ac1c2810b0a1e 0x1a1c35185fd067a 0x20e42498ab30d3e 0x22420984f50d2e) (w 0x14e427a86971072 0x27c1c986f8813f 0x824071409f8046 0x5440b2823f021e))) (q (q (w 0x2442f484910892 0x7cc01984f50d46 0x50c04f840f09de 0xe4c37f4091836e) (w 0x8c0488391013f 0x10437e86f88123 0x8c1c8809f0122 0x6bc24d89268083)) (q (w 0x13e45a4860b1856 0x1bfc23a831b091e 0x1cc21386f10df6 0x10420781f30316) (w 0x50c04885210a12 0x12da020c0230722 0xacc23a887b161a 0x24607a81450a6a))))))) (q (q (q (q (q (q (w 0xa3c020811b09f5 0x2443b8871c8217 0x2184343859b0be6 0x17842f285e71042) (w 0x9041f480b30956 0x131c59284930fea 0x143c26284c30a0e 0x1ce4048c8011056)) (q (w 0x13c02087bb0fde 0x2ce08580230722 0x17a4343833d0399 0x1b0c35e86bf0bfa) (w 0x124c02087f50166 0x8c1c8810b0fde 0xba420485ac8167 0xd241648b230102))) (q (q (w 0x1a1c35e866911ea 0xeb406040818d7e 0xcf41de80810183 0x5742fe85e90d0e) (w 0x20ac32986c30d7e 0x1eec28484930fea 0x50c08587ef0166 0x38a040c0230722)) (q (w 0x912059c0f9026e 0x1a8c2f4833901ca 0x103c0f984ef09e6 0x23c03140e58102) (w 0x111c22482db02ca 0x2ca031c4ef085e 0x32047c18d02ca 0x18c0478b9503ba)))) (q (q (q (w 0xe440728801027e 0xb0c015803309de 0x14e40a184270636 0x103c0f9818b0046) (w 0x10c402d40638102 0x209c361826b0a4e 0x17842f483bd075a 0x1eec3fa823f11fa)) (q (w 0x2e541048151030e 0x1424247819b0356 0x11d418d80630a42 0x7cc01984270316) (w 0x104040840f09de 0x14e402781430722 0x2894020c37b0046 0x18e1c887ee80b7))) (q (q (w 0x18c020841300c9 0x2002031c05b0046 0x39c12f40818e8a 0x54c4cb8430811f) (w 0x23a059c8391042 0x16c04f408f84e2 0x18e0118063001e 0x18e03188e70081)) (q (w 0x276a072c3491919 0x54c413849912ca 0x15e42fa80ed107e 0x86c0fd850912ae) (w 0x142416a805b04ca 0x36a020c04100c6 0xa4405587c70e56 0x4bc44d405b8082))))) (q (q (q (q (w 0x10405c40638b16 0x7ac090405b80b6 0x36e462872c8173 0xb4a073c1990f95) (w 0x39c2498a110172 0x1cd205cc01309e2 0x162c05c87ab0202 0x3bc13680af0abe)) (q (w 0x3c0f28013022a 0x104011814300b6 0x10451287ca80b7 0x5342c540af80b6) (w 0x13c05582170f6e 0x30205cc05b0082 0x208441383bd12ca 0x6b42f985f50936))) (q (q (w 0x3060fd850911a2 0x9f402280b313b5 0x162c0b580c104e6 0x2e444d87bb0fea) (w 0x11602d8041015e 0x1340738c3500e9 0x19435840af89e2 0x11400784130b16)) (q (w 0x712032c04100b6 0x1424011800f072e 0x8e032805b008a 0x30dc06083bd137d) (w 0x1fac02f832b030a 0x194011870d0f6a 0x16c022800f015e 0x69c3dd40238082)))) (q (q (q (w 0x11605887d88083 0x1f3a02dc5fd00d5 0x1f3a032c7cb0002 0x8c00087030726) (w 0x427b86a300b6 0x16e011804f008a 0x1f2c027809f0089 0x28a035c02300b6)) (q (w 0xbd424a86850a4a 0x9f40ea812305e6 0x3b4122815d027a 0xa941a18962813f) (w 0x17cc51d80d71942 0x27c2f388210b36 0x2be3f7809f81da 0x76c00640b38fea))) (q (q (w 0x14640e085c3018e 0x24003802b06da 0xc6c3b58017091e 0x7cc21384291362) (w 0x1040a180b3081e 0x1ac06687cb07e6 0x11440180150102 0x26027805b0046)) (q (w 0x13c0b683c10101 0x8c020871d1006 0x200c27683f30012 0x13c022805b0f96) (w 0x82456040098046 0x6f40a180bb00ba 0xc403987ef059a 0x5e1e08298801b)))))) (q (q (q (q (q (w 0x2ac149837b001a 0x3601180410012 0x1bfc3fa80af0525 0xcb416787968057) (w 0x90c2c2892b06b6 0x19c0b8820902a2 0xb0c24780070036 0x109c01984290636)) (q (w 0xa64015840f03e6 0xa4c1b18143017e 0xdec40187f50062 0x104055800d0dfe) (w 0x110a003c0090046 0x269c47440098722 0x7940278009038e 0x1f5404f40098026))) (q (q (w 0x24007800d8fa6 0x8c3ee88a70fb6 0x1ec4003801303ca 0x2aec31a4009809e) (w 0xd8c08a8b9704da 0x269c3e787bf0fe6 0x79400980090722 0x1e0118007001e)) (q (w 0x1bfc004c0010e05 0xae05f82988037 0x54c10883df1119 0x904407814b1942) (w 0x206c2fc83bd048a 0xd8c2dd865b1042 0x148c10f40318526 0x17942f484cf0d0e)))) (q (q (q (w 0xa340b980850c2e 0x7ec14f8ca104e6 0xb940fa403382a6 0x2084065868702e6) (w 0x16401985f30bf2 0xa4c1b1817b02ea 0x4ea019c03103f6 0x54c2d4817900b2)) (q (w 0xeb41de888d0b92 0x38c1048ac1058e 0xa7c650826d04e6 0xc40fd82930826) (w 0x45a02cc127000e 0xb140a8820900ce 0x208406582450482 0x49c0e180590be6))) (q (q (w 0x103c00384130066 0x2ec38687ef0e72 0x200c3fa801b000e 0x8c020806b0156) (w 0x104035837b0056 0x239c00340238046 0x32443e940238046 0x1c011800f0057)) (q (w 0xce0118391009e 0x71c02683970395 0x13c40078007009e 0x1c47380330046) (w 0x162c0a48062800f 0xa8401a88b48047 0x1a43dd403382ee 0x49c03d40358f62))))) (q (q (q (q (w 0x2ec0a281970326 0xadc382804f9026 0x1ccc1d981b70066 0x1a6435185e90bfa) (w 0x20e407086a10c9a 0x1c0de84f70d2e 0x13dc34b883914f2 0x13dc35185fd12ae)) (q (w 0x29e407086e5006a 0xce27b86971072 0xefc03e808b0a81 0x7c413682710ba2) (w 0x1c4c45a879d03ee 0xc15b81b7009e 0x20e434c88130e62 0x1bd40de87d10d2e))) (q (q (w 0x1a5c41c8a79000e 0xd40198a2509ee 0x6cc0c440338376 0xce019807e806b) (w 0x6fc00c814101ed 0x274054892480b3 0xf423c848d05ee 0x1fc40968493074e)) (q (w 0x6dc3de87f90fce 0x1c01d405b800e 0x764017814e8077 0x13c413287b70052) (w 0x16c01d83b30a12 0x1ec2014c033001e 0x1f4c3a28477025a 0x3c01487d10faa)))) (q (q (q (w 0x1cca014c0070066 0xd5400787df016e 0x217c35d402f800e 0x14c4158097024e) (w 0x14d451585070326 0x124c20581688077 0x4b423a803a80a7 0x2ea41e6852100a6)) (q (w 0x124c1aa803d024a 0x14e4017814501ea 0xf601980130052 0xf41aa802d0e69) (w 0x1cb2016c033001e 0x19a4591888d011e 0x57435d86bd03ee 0x102c0ca8b251836))) (q (q (w 0xf6c1dc83ab0926 0x1c1201ec70f0e5a 0xf41da8355016e 0xbc29c8355024a) (w 0x1ed2017c02d0066 0x3c0178717076a 0xea016c02d0066 0x4b423a82af04da)) (q (w 0x1f543e987b10926 0xa401680130fa2 0xa60038033001e 0x3c05281670fbd) (w 0xb60198029000e 0x1f4c3e881e90051 0x1c019800f005a 0x57445b80d28053))))))))) (q (q (q (q (q (q (q (w 0x18ac03789b90b26 0xa2016c2cd0196 0xef4378402f8726 0x15ac0ac8ae08067) (w 0x36a01dc05502f2 0x1c079403d8156 0xa9a02ac15b00a7 0x10c435185fd0e4a)) (q (w 0x204c41c82b700fa 0x51434c86970de2 0x1bec37f86e309ea 0x16e00381b70dee) (w 0x14e014839300a5 0xde202dc1b700b6 0x22c408405d81fa 0x1bc415b805d1762))) (q (q (w 0x218440988390ba2 0x1a5c13d827103e2 0x13d43ce88b50d32 0x14c37b86fb0dfe) (w 0x14e0db805b000e 0xa439783930dc9 0x276c3d7405380a6 0x126c24c827304fa)) (q (w 0x13423b8b49015a 0x148401787c30f8e 0xbe003853900a6 0x1264139827d1895) (w 0x182c01989ef0936 0x1bec37f84771692 0x1c029802f0dee 0x13c41c8804c805f)))) (q (q (q (w 0x672017c029005e 0x13d434b88390112 0x14e29c802f0067 0x24402dc1230d79) (w 0x1fd415281f70f76 0xb4c0ae802907fa 0x2c1a033c7390926 0x33c1898847004a)) (q (w 0x20ac55984c70a1e 0x204c3438a411646 0x17e441086651072 0x57403385f30bea) (w 0x1f94249840b05a6 0x3fa012c0070fea 0xbc406184210ace 0x18a433184b50966))) (q (q (w 0x6241538ab30c1e 0x7c409186bd056e 0x22c07d406783ee 0x19c13885d1077e) (w 0x7dc3dd81230b46 0x1f9415282a103e2 0xbc39c80070fea 0x1c4122406780a6)) (q (w 0x1c740a2807d0862 0x29043dd82b701be 0x20e443088130b2e 0x17cc2fa85f71042) (w 0x1f94017802500ce 0x14c01483fd0102 0xec62c4025800e 0x171407287bb02ae))))) (q (q (q (q (w 0x23d42df86871482 0x17cc2fb85f91042 0x940fd805f12ae 0x1c01780530fca) (w 0x940c3802e804b 0x7c402d8a1a8077 0x328455382a501aa 0x352029c7bb0fea)) (q (w 0x209c50d89651766 0x14242f985f51072 0x1fd43dd805308ee 0xbc012803b0fca) (w 0xe440144025800e 0x1f8404f87de8077 0xec0124053800e 0x1f1c0c0802e804b))) (q (q (w 0x1f2c27a86a30bfa 0x2a2a01dc02500ea 0x16a407f801f0392 0x223440985711526) (w 0x126434c827304fa 0x13d4305839f0936 0xbc3e589ef1692 0x1f0c01d84770f8e)) (q (w 0xcda00fc007004a 0x1e435d881305c2 0x3c3e28c3d1886 0xec2848477003e) (w 0x7e00380250f86 0x7ec0f488b501cd 0x1c01287c3003e 0x15c42d480fe803f)))) (q (q (q (w 0x13d401e8696804b 0x6f437f402f803e 0xc145ad403b8026 0x1eac00f403d803e) (w 0xa202dc02f0e72 0xa600f837b00aa 0x1ecc3ef816f0e65 0x156003801f001e)) (q (w 0x26fc04e849b0535 0xbc01e821b04e6 0x7c61b83dd07c6 0x3a4108809c80cf) (w 0xf8c1ee806713a6 0x86c3da8c37077a 0xbc00f8055007a 0x7e02d8029001e))) (q (q (w 0x1f9400f8007033d 0x2401d4029800e 0x22017c01f037a 0x26140be4009803e) (w 0x1b422d8a35024e 0x6f420587a70dc2 0x1a8c2fe80010036 0x10427a86991026)) (q (w 0x1c00f842f0052 0x6940628058807b 0x7c40181bd028a 0x156c09c40558176) (w 0x15438e83b5008a 0xa4c01e801f1006 0x6dc020801b0046 0xf60d0801b803e)))))) (q (q (q (q (q (w 0x42417b803910f5 0xf3c15e80d701a6 0x204c2cd85a507b2 0x96c2f085e716fa) (w 0xd201cc21104b2 0xa84152803903e2 0x100201ac0eb076a 0x7c1aa83b1045e)) (q (w 0x19442ce891a8073 0x183402540398072 0x102c01a80391646 0x4a201cc2b7006b) (w 0x1143dc85df0ab6 0xa43e580410072 0x200c28987f50036 0xe600f803d1002))) (q (q (w 0x174c35b85f3175d 0x26d4002404b87aa 0x174c35b85930126 0x1f6439c83d50096) (w 0xdec14980f31372 0x6c01e88010072 0x21740e94005800e 0xa941d483ed0e4a)) (q (w 0x47c002840b0902 0x204c35185e90bfa 0x193434b86650d32 0x7c01484f50d42) (w 0x2c41c980648037 0x6e00f80090036 0x7c00283b30081 0xf61c980448073)))) (q (q (q (w 0x6c37f87cb0072 0x464002401b803e 0xe600f811f0036 0x6c21780b30009) (w 0x1600f80390082 0x10200dc4770bc5 0x7c002802903c2 0x784016815e800b)) (q (w 0xb34315815d1372 0x1ff4395802e8053 0x7c3df402d803e 0x8fc01b8010805f) (w 0x17405a84cd0032 0xa94392826d04e2 0x9b405e40118542 0x13c0d182a10022))) (q (q (w 0x1a642fe85e910c2 0xbc3d284f90d46 0xb43f480050ffa 0x46003801f0012) (w 0x1041d983930161 0x1f3c0048011100a 0x102004c033003e 0x400f80090156)) (q (w 0x1fbc02a81328013 0x1fbc0a386ff000a 0x1bfc01e8009000a 0x4600f80090f96) (w 0x1d4c1ec8a690ca1 0xe9c04c803e8033 0x7c40c4825b0032 0xa940d9805700a2))))) (q (q (q (q (w 0x58c075865714b6 0xec41aa82b70766 0x443f287f50e72 0x14004826501ea) (w 0x7c44ed4019800e 0x1d9404d8342805b 0xb41a4827f14b6 0xa9465081f10b96)) (q (w 0xb615b8477154e 0x26c0e48afd1829 0xa8c2cb827d014e 0x17d42fb82310eca) (w 0x11400a8801005a 0x1f943fa82650032 0x2400880051006 0x112008c01f000e))) (q (q (w 0x200413283b50016 0x200c00287ef09d6 0x24008871d0f96 0xf04132400b803e) (w 0x24008871d0016 0x63c132400b800a 0x46004800b000a 0xbbc0c8816501a1)) (q (w 0x20a00acbc50896 0x66248808d0092 0x3dc0c8817f08a1 0x91c10880a2805b) (w 0x4340e781610942 0xf2400c8015005a 0x6a441e880f058a 0x2ec08886dd00da)))) (q (q (q (w 0x32dc3cf85b50cee 0x1a0c65585cd0e3a 0xef41e085e10c5a 0x1fd4001827f075a) (w 0x1f6440187ef09d6 0x1bfc01d83630022 0x2c1bd802308ee 0x2413287e5056e)) (q (w 0x16003801f000a 0x2c00280cd13d9 0x13c41ca804c800b 0x7c3818009800a) (w 0x1fcc0f0802e8017 0x2c3f48005001e 0x12005c01f000e 0x4143da4011980e))) (q (q (w 0x441cb8043001e 0x63c0214011800a 0x141cb80110012 0x1b8a008c6f10013) (w 0x156437a83b50306 0x4bc0db83910a26 0x24ec0264015800a 0x1bd432c83911036)) (q (w 0x5423b83b31322 0x2437c86f70022 0x14278800f0016 0x2e440134009800e) (w 0x1044387811d070e 0x1c289800f09ca 0x460a288548017 0x3341fe83990016))))))) (q (q (q (q (q (w 0x1401787bd0012 0x1ec41c880f28017 0x1c00287bd0016 0x9b410480608017) (w 0x11dc07685e30372 0x1ed400987b30016 0x560038005001e 0x2b6c15d81b10049)) (q (w 0x17ec19b841b1506 0x166c40986650d0e 0x34c2ca85930b32 0xd5400a809701da) (w 0x3c3da840b0f6e 0x2c3d984770012 0x1eba00ac007000a 0x543d883910052))) (q (q (w 0x2c3da87b70f66 0x1c0048005001e 0x4600880048017 0x1fcc3f487a50069) (w 0xa4c004800f0ffa 0x1c00f80050016 0x1fe42aa8034802b 0x1c14987f10fce)) (q (w 0x215431d811c8033 0x2400783550032 0xecc00280150016 0x11d442240158016) (w 0x4438980d90192 0x1f4c3e887d5114e 0x4bc3a283910fba 0x240028013001e)))) (q (q (q (w 0x7c00380150016 0x1ff404f87f28023 0x14a00cc01f001e 0xe440064023801e) (w 0x440028015001e 0x27a006c0090016 0xcdc32c88ed0f8e 0x84c5dc4025856e)) (q (w 0x157404a880f0226 0x1f4c38b80e70db2 0x1784316800d004a 0x8c52a80030782) (w 0x4400984f10032 0x3c004800b002a 0x1c56e8003800a 0x7c00e8040800b))) (q (q (w 0xc51288028013 0x1c34603400b803e 0x1ec40d38265000a 0x3600f80030082) (w 0x32008c01f0081 0xe4417140098012 0xc0048011001a 0x7441324009800e)) (q (w 0x44278800906f6 0x193402340098006 0x17dc2fd83a711ea 0xadc1528c910762) (w 0xc004835503f6 0x2c00087e50fea 0x2c00087d9000e 0x2c00087d9031e))))) (q (q (q (q (w 0x4ac4ed400d8012 0x275c24b8495060e 0xc23b840b02b2 0x143435440118012) (w 0xd8c20580111766 0x24001847703f6 0xe4c47386fe8023 0x2c00680030002)) (q (w 0x1d9463f81728027 0x1a34341827d0bd2 0x11dc0fd8c970b02 0x3c200ac0090006) (w 0x73c03b80f904ce 0xa3408380210206 0x1fd4136827d04e6 0x175a00cc0bb0002))) (q (q (w 0x6c13680190042 0xc400a834905ee 0x443f783ad077a 0x44c00087f50fca) (w 0x1c00180090176 0x11dc0fe81b50e72 0x43f282b700c6 0xc00f800900ca)) (q (w 0x18841024015800e 0xeb400a86ff00be 0x343fa8477077a 0x403187e5056e) (w 0x4c03283630016 0x7c00380030012 0x40098063002e 0xe54000c0090016)))) (q (q (q (w 0x2b7464886f88017 0xac0038003001e 0x2c0008003001e 0x1f4a005c0010722) (w 0x14c4399400d810e 0x2c3e887c303f6 0x4e0048003000e 0x13c414283b301b9)) (q (w 0x240058001025e 0x13437d8010802b 0x409784f1000a 0x1f02002c0090016) (w 0x5400287d50022 0x4c0058001025e 0x1484007800d0012 0x24000800b025e))) (q (q (w 0x40058130800b 0x1c343ef400d8006 0x1c0068001001e 0x324400140078006) (w 0x4bc15b80a08023 0x86c003800b06c6 0x141cb86f909e2 0x34000800f0022)) (w 0x90006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h11 h16 h27 h28 h31 h32 h33 h36 h44 h46 h52 h56 h58 h59 h64 h79 h106 h108 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4165,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1214,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3644⟩,⟨(R Z323 u5 5),Z1520,Z2770,Z3826⟩,⟨(R Z719 u110 110),(R u101 Z1894 101),(R u108 Z3097 108),Z3938⟩,⟨Z1020,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3339,Z4031⟩⟩,⟨⟨(R u1 Z43 1),Z1305,(R (R Z2567 u52 52) u58 58),Z3708⟩,⟨Z470,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2832,Z3863⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1957 u110 110),Z3158,Z3960⟩,⟨(R u85 Z1064 85),(R u46 (R u37 Z2284 37) 46),Z3460,Z4086⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u31 31) u59 59),Z2633,Z3756⟩,⟨(R Z507 u106 106),Z1757,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3885⟩,⟨Z923,(R u101 Z1998 101),(R (R (R Z3234 u31 31) u59 59) u64 64),Z3982⟩,⟨(R u85 Z1106 85),(R u46 Z2348 46),Z3512,Z4124⟩⟩,⟨⟨Z162,(R u85 Z1475 85),(R (R Z2699 u100 100) u120 120),Z3782⟩,⟨(R u108 Z610 108),(R u36 Z1819 36),(R u121 Z2944 121),Z3917⟩,⟨Z959,(R (R Z2058 u100 100) u120 120),(R (R Z3314 u96 96) u120 120),Z4008⟩,⟨(R u85 Z1167 85),Z2398,Z3574,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1235,Z2488,Z3654⟩,⟨Z401,Z1536,Z2798,Z3830⟩,⟨(R (R (R Z745 u11 11) u16 16) u31 31),(R u101 (R Z1904 u69 69) 101),(R u57 Z3106 57),Z3943⟩,⟨Z1037,(R u108 Z2198 108),Z3390,(R Z4039 u106 106)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1314 u28 28) u58 58),(R Z2591 u122 122),Z3715⟩,⟨Z475,(R u101 (R u65 Z1692 65) 101),Z2852,Z3873⟩,⟨Z894,(R u37 Z1961 37),Z3186,(R Z3964 u79 79)⟩,⟨(R u85 Z1069 85),(R u46 Z2332 46),Z3488,Z4098⟩⟩,⟨⟨(R u65 Z125 65),Z1434,Z2642,Z3760⟩,⟨(R (R Z561 u79 79) u91 91),(R u36 Z1771 36),(R u57 Z2926 57),Z3899⟩,⟨Z929,(R u56 (R u36 Z2017 36) 56),Z3245,(R Z3995 u106 106)⟩,⟨(R u85 Z1111 85),Z2382,Z3519,Z4128⟩⟩,⟨⟨Z179,(R u85 Z1490 85),(R u37 (R u21 Z2719 21) 37),Z3787⟩,⟨Z622,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z3028 121),Z3921⟩,⟨Z981,(R u57 Z2076 57),Z3318,Z4014⟩,⟨(R u85 Z1171 85),Z2402,Z3579,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 (R u27 Z1248 27) 57),Z2537,Z3661⟩,⟨Z406,Z1546,Z2806,Z3835⟩,⟨Z816,(R u46 (R u37 Z1910 37) 46),(R u57 Z3118 57),Z3951⟩,⟨Z1041,(R u108 Z2255 108),Z3417,Z4043⟩⟩,⟨⟨(R u65 Z69 65),Z1328,Z2607,Z3721⟩,⟨Z480,Z1712,(R u56 Z2862 56),Z3877⟩,⟨Z899,(R u37 Z1971 37),(R Z3206 u122 122),(R Z3972 u79 79)⟩,⟨(R u21 Z1077 21),(R u46 Z2340 46),Z3496,(R Z4115 u106 106)⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z1441 u91 91) u96 96),Z2646,Z3764⟩,⟨(R (R (R Z587 u11 11) u16 16) u44 44),(R u36 Z1775 36),(R u121 Z2935 121),(R Z3907 u106 106)⟩,⟨Z936,(R u36 Z2024 36),Z3260,Z3999⟩,⟨(R u21 Z1130 21),Z2387,Z3525,Z4133⟩⟩,⟨⟨(R Z191 u100 100),(R u32 Z1503 32),(R u101 (R u85 Z2745 85) 101),Z3810⟩,⟨Z654,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3052,(R Z3929 u106 106)⟩,⟨Z990,(R u121 Z2109 121),Z3323,Z4021⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2411,Z3613,Z4152⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1280 121),(R (R Z2562 u52 52) u58 58),Z3668⟩,⟨Z460,(R (R (R Z1602 u79 79) u91 91) u96 96),(R u56 Z2814 56),Z3859⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1934 101),(R u121 Z3143 121),Z3955⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3436,Z4048⟩⟩,⟨⟨(R u1 Z89 1),(R Z1338 u122 122),(R (R Z2618 u52 52) u59 59),Z3746⟩,⟨Z496,(R u36 Z1727 36),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3881⟩,⟨Z906,(R u101 Z1985 101),Z3211,(R Z3978 u79 79)⟩,⟨(R u21 Z1083 21),(R u46 Z2344 46),Z3506,(R Z4119 u106 106)⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1452 21),Z2688,Z3775⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z1791 u33 33),(R u121 Z2940 121),Z3911⟩,⟨(R u27 Z945 27),(R u56 (R u36 Z2030 36) 56),Z3291,Z4003⟩,⟨(R u85 Z1157 85),Z2391,Z3568,Z4138⟩⟩,⟨⟨Z288,(R u32 Z1513 32),(R u56 Z2765 56),Z3822⟩,⟨(R u46 Z678 46),(R u101 Z1889 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3933⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2141 u44 44) u58 58),Z3331,Z4026⟩,⟨(R u32 Z1199 32),Z2425,Z3617,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4166,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1220,(R u108 Z2479 108),Z3651⟩,⟨(R (R Z352 u69 69) u79 79),Z1525,Z2778,Z3827⟩,⟨(R Z720 u110 110),(R u101 Z1895 101),(R u108 Z3098 108),Z3939⟩,⟨Z1023,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3341,Z4032⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1310 u28 28) u58 58),Z2580,Z3710⟩,⟨Z471,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2849,Z3864⟩,⟨(R u85 (R u65 Z873 65) 85),Z1958,Z3167,(R Z3961 u79 79)⟩,⟨(R u85 Z1065 85),(R u37 Z2290 37),Z3463,Z4088⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2636,Z3757⟩,⟨Z542,(R (R Z1760 u100 100) u106 106),(R u57 Z2923 57),Z3886⟩,⟨Z924,(R u101 Z2000 101),(R (R (R Z3236 u31 31) u59 59) u64 64),Z3983⟩,⟨(R u85 Z1107 85),(R u46 Z2351 46),Z3514,Z4125⟩⟩,⟨⟨Z173,(R u85 Z1481 85),Z2700,Z3783⟩,⟨(R u108 Z611 108),(R u36 Z1822 36),(R (R u121 Z2945 121) u122 122),Z3918⟩,⟨Z968,(R u57 Z2067 57),(R (R Z3315 u96 96) u120 120),Z4011⟩,⟨(R u85 Z1168 85),Z2399,Z3575,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 (R u27 Z1239 27) 57),(R u57 Z2490 57),Z3656⟩,⟨Z402,Z1543,Z2799,Z3831⟩,⟨(R (R (R Z747 u11 11) u16 16) u31 31),Z1905,(R u57 Z3111 57),Z3944⟩,⟨Z1038,(R u108 Z2201 108),Z3399,Z4040⟩⟩,⟨⟨(R u65 Z65 65),Z1316,(R Z2592 u122 122),Z3716⟩,⟨Z477,(R u101 (R u65 Z1698 65) 101),(R Z2854 u120 120),Z3874⟩,⟨Z896,(R u37 Z1962 37),Z3188,(R Z3968 u79 79)⟩,⟨(R u85 Z1073 85),(R u46 Z2333 46),Z3489,Z4100⟩⟩,⟨⟨(R u65 Z130 65),Z1435,Z2643,Z3761⟩,⟨(R (R Z563 u79 79) u91 91),(R u36 Z1772 36),(R u57 Z2927 57),Z3900⟩,⟨Z930,(R u56 Z2019 56),Z3246,(R Z3996 u106 106)⟩,⟨(R u85 Z1112 85),Z2383,Z3521,Z4130⟩⟩,⟨⟨Z181,(R u85 Z1493 85),(R u37 (R u21 Z2720 21) 37),Z3789⟩,⟨(R Z643 u5 5),(R (R u36 Z1840 36) u44 44),(R u121 Z3036 121),Z3922⟩,⟨(R Z983 u91 91),(R u57 Z2080 57),Z3319,Z4015⟩,⟨Z1182,Z2404,Z3591,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 (R u27 Z1251 27) 57),Z2541,Z3663⟩,⟨(R u1 Z411 1),(R Z1547 u96 96),(R u56 Z2811 56),Z3841⟩,⟨Z818,(R u37 Z1911 37),(R u121 Z3132 121),Z3952⟩,⟨(R u21 Z1044 21),(R u108 Z2256 108),Z3432,Z4044⟩⟩,⟨⟨(R u65 Z70 65),Z1331,Z2613,Z3722⟩,⟨Z484,(R u36 Z1723 36),(R u56 Z2863 56),Z3878⟩,⟨Z901,(R u37 Z1972 37),(R (R Z3207 u110 110) u122 122),(R Z3973 u79 79)⟩,⟨(R u21 Z1078 21),(R u46 Z2341 46),Z3500,(R Z4116 u106 106)⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1443 u91 91) u96 96),Z2675,Z3769⟩,⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),Z1782,(R u121 Z2936 121),Z3908⟩,⟨(R u27 Z941 27),(R u56 Z2025 56),Z3261,Z4000⟩,⟨(R u21 Z1133 21),Z2388,Z3563,Z4134⟩⟩,⟨⟨Z247,(R u32 Z1504 32),(R u101 (R u85 Z2746 85) 101),Z3816⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1873 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3930⟩,⟨Z992,(R Z2112 u106 106),Z3325,(R Z4023 u106 106)⟩,⟨(R u32 Z1193 32),Z2414,Z3614,Z4153⟩⟩⟩,⟨⟨⟨Z35,(R Z1282 u91 91),(R (R Z2563 u52 52) u58 58),Z3670⟩,⟨Z463,(R (R (R Z1604 u79 79) u91 91) u96 96),(R u56 Z2815 56),Z3860⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1937 101),(R u121 Z3144 121),Z3956⟩,⟨(R u85 Z1060 85),(R u108 (R (R Z2273 u100 100) u106 106) 108),Z3437,Z4049⟩⟩,⟨⟨(R u1 Z91 1),(R Z1339 u122 122),(R (R Z2619 u52 52) u59 59),Z3747⟩,⟨Z497,(R u36 Z1728 36),(R u56 (R Z2882 u52 52) 56),Z3882⟩,⟨Z908,(R u101 Z1995 101),Z3225,(R Z3979 u79 79)⟩,⟨(R u21 Z1085 21),(R u46 Z2345 46),Z3508,(R Z4121 u106 106)⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1455 21),(R (R Z2694 u100 100) u120 120),Z3776⟩,⟨(R u108 Z604 108),Z1808,(R u121 Z2941 121),Z3912⟩,⟨Z946,(R u56 Z2031 56),Z3293,Z4004⟩,⟨(R u85 Z1158 85),Z2392,Z3569,Z4139⟩⟩,⟨⟨(R Z296 u69 69),(R u32 Z1514 32),(R u56 Z2766 56),Z3823⟩,⟨(R u46 Z681 46),(R u101 Z1890 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3934⟩,⟨(R (R Z1015 u28 28) u52 52),Z2170,Z3333,Z4027⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z2430 u79 79),Z3618,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4167,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R (R Z1230 u96 96) u120 120),(R u108 Z2480 108),Z3652⟩,⟨(R Z379 u16 16),Z1532,Z2796,Z3828⟩,⟨(R Z722 u110 110),(R u101 Z1896 101),(R Z3100 u122 122),(R Z3940 u79 79)⟩,⟨Z1031,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3351,Z4033⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1311 u28 28) u58 58),(R Z2588 u122 122),Z3712⟩,⟨Z472,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2850,Z3866⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1959 37),(R u46 Z3178 46),(R Z3962 u79 79)⟩,⟨(R u85 Z1066 85),(R Z2325 u110 110),Z3465,Z4090⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u31 31) u59 59),Z2639,Z3758⟩,⟨Z547,Z1765,(R u57 Z2924 57),Z3895⟩,⟨Z925,Z2011,Z3239,Z3984⟩,⟨(R u85 Z1108 85),(R u46 Z2353 46),Z3515,Z4126⟩⟩,⟨⟨Z175,(R u85 Z1484 85),(R u37 (R u21 Z2710 21) 37),Z3784⟩,⟨Z612,(R u36 Z1825 36),(R u121 Z3026 121),(R Z3919 u79 79)⟩,⟨Z969,(R u57 Z2070 57),(R (R Z3316 u96 96) u120 120),Z4012⟩,⟨(R u85 Z1169 85),Z2400,Z3577,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1242 57),(R Z2511 u33 33),Z3658⟩,⟨Z404,Z1544,(R Z2802 u120 120),Z3832⟩,⟨(R (R (R Z749 u11 11) u16 16) u31 31),(R u46 (R u37 Z1907 37) 46),(R u57 Z3112 57),Z3948⟩,⟨Z1039,(R u108 Z2204 108),Z3412,Z4041⟩⟩,⟨⟨(R u65 Z67 65),Z1322,(R Z2593 u122 122),Z3718⟩,⟨Z478,(R u101 (R u65 Z1703 65) 101),(R Z2855 u120 120),Z3875⟩,⟨Z897,(R u37 Z1969 37),Z3199,(R (R Z3970 u79 79) u106 106)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u46 Z2335 46),Z3491,Z4102⟩⟩,⟨⟨Z141,Z1436,Z2644,Z3762⟩,⟨Z565,(R u36 Z1773 36),(R u57 Z2928 57),Z3901⟩,⟨Z932,(R u36 Z2022 36),Z3258,Z3997⟩,⟨Z1128,Z2385,Z3522,Z4131⟩⟩,⟨⟨Z184,Z1500,(R u101 (R u85 Z2736 85) 101),Z3791⟩,⟨Z650,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z3037 121),Z3923⟩,⟨(R Z988 u91 91),(R u121 Z2102 121),Z3321,Z4016⟩,⟨(R u32 Z1187 32),Z2406,Z3602,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1268 121),Z2551,Z3665⟩,⟨(R u65 Z449 65),(R Z1550 u96 96),(R u56 Z2812 56),Z3854⟩,⟨Z821,(R u46 (R u37 Z1913 37) 46),(R u121 Z3137 121),Z3953⟩,⟨(R u21 Z1045 21),(R u108 Z2259 108),Z3433,Z4045⟩⟩,⟨⟨(R u65 Z71 65),(R Z1336 u122 122),(R (R Z2615 u52 52) u59 59),Z3724⟩,⟨Z488,(R u36 Z1724 36),(R u56 Z2869 56),Z3879⟩,⟨Z903,(R u37 Z1974 37),(R (R Z3209 u110 110) u122 122),(R Z3974 u79 79)⟩,⟨(R u21 Z1080 21),(R u46 Z2342 46),Z3501,(R Z4117 u106 106)⟩⟩,⟨⟨Z155,(R (R Z1445 u91 91) u96 96),Z2677,Z3773⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1783,(R u121 Z2938 121),Z3909⟩,⟨Z943,(R u56 (R u36 Z2028 36) 56),Z3262,Z4001⟩,⟨(R u21 Z1142 21),Z2389,Z3564,Z4135⟩⟩,⟨⟨Z284,(R u32 Z1511 32),Z2753,Z3817⟩,⟨Z671,(R u37 Z1879 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3931⟩,⟨(R (R Z1011 u28 28) u52 52),(R u46 Z2124 46),Z3327,Z4024⟩,⟨(R u56 Z1195 56),Z2416,Z3615,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1288,(R (R Z2565 u52 52) u58 58),Z3680⟩,⟨Z466,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z2823,Z3861⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1938 101),(R u121 Z3150 121),Z3958⟩,⟨(R u85 Z1061 85),(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3439,(R Z4082 u106 106)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1340 u122 122),Z2630,Z3752⟩,⟨Z499,Z1729,(R (R u56 Z2883 56) u64 64),Z3883⟩,⟨Z920,(R u101 Z1996 101),(R (R Z3232 u59 59) u64 64),(R Z3980 u79 79)⟩,⟨(R u85 Z1103 85),(R u46 Z2346 46),Z3509,(R Z4122 u106 106)⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1456 21),(R (R Z2696 u100 100) u120 120),Z3778⟩,⟨(R u108 Z606 108),Z1811,(R u121 Z2942 121),Z3915⟩,⟨(R u27 Z954 27),Z2046,Z3296,Z4005⟩,⟨(R u85 Z1159 85),Z2394,Z3570,Z4140⟩⟩,⟨⟨(R Z298 u69 69),(R u32 Z1515 32),(R u56 Z2767 56),Z3824⟩,⟨(R u46 Z690 46),(R u101 Z1891 101),Z3085,Z3935⟩,⟨Z1017,Z2181,Z3335,Z4028⟩,⟨(R u56 Z1201 56),Z2435,Z3619,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1232 u96 96) u120 120),(R Z2485 u110 110),Z3653⟩,⟨Z400,Z1533,Z2797,Z3829⟩,⟨(R Z723 u110 110),(R u101 Z1898 101),Z3105,Z3942⟩,⟨Z1036,(R u108 Z2197 108),Z3352,Z4037⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1312 u28 28) u58 58),(R Z2589 u122 122),Z3713⟩,⟨Z474,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2851,Z3868⟩,⟨Z883,(R u37 Z1960 37),(R (R Z3180 u58 58) u64 64),(R Z3963 u79 79)⟩,⟨(R u85 Z1068 85),(R u46 Z2330 46),Z3467,Z4093⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59),Z2641,Z3759⟩,⟨(R (R Z559 u79 79) u91 91),(R u36 Z1770 36),(R u57 Z2925 57),(R Z3897 u79 79)⟩,⟨Z927,(R u36 Z2016 36),Z3242,Z3992⟩,⟨(R u85 Z1109 85),(R u46 Z2354 46),Z3517,Z4127⟩⟩,⟨⟨Z178,(R u85 Z1487 85),(R u37 (R u21 Z2716 21) 37),Z3786⟩,⟨Z621,(R u36 Z1831 36),(R u121 Z3027 121),Z3920⟩,⟨Z972,(R u57 Z2074 57),Z3317,Z4013⟩,⟨(R u85 Z1170 85),Z2401,Z3578,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1245 57),(R u121 Z2516 121),Z3660⟩,⟨Z405,Z1545,(R Z2803 u120 120),Z3833⟩,⟨Z814,(R u37 Z1908 37),(R u57 Z3117 57),(R Z3950 u106 106)⟩,⟨Z1040,Z2222,Z3413,Z4042⟩⟩,⟨⟨(R u65 Z68 65),Z1325,Z2594,Z3719⟩,⟨Z479,(R u101 (R u65 Z1704 65) 101),(R Z2856 u120 120),Z3876⟩,⟨Z898,(R u37 Z1970 37),(R (R Z3205 u110 110) u122 122),(R Z3971 u79 79)⟩,⟨Z1076,(R u46 Z2336 46),Z3495,(R Z4114 u106 106)⟩⟩,⟨⟨Z149,Z1440,Z2645,Z3763⟩,⟨(R (R (R Z586 u11 11) u16 16) u28 28),(R u36 Z1774 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3905⟩,⟨Z934,(R u56 (R u36 Z2023 36) 56),Z3259,Z3998⟩,⟨Z1129,Z2386,Z3524,Z4132⟩⟩,⟨⟨(R Z189 u100 100),(R u32 Z1501 32),(R u101 (R u85 Z2742 85) 101),Z3792⟩,⟨Z651,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z3039 121),Z3927⟩,⟨Z989,(R u121 Z2106 121),Z3322,Z4017⟩,⟨(R u56 Z1189 56),Z2408,Z3604,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1271 121),Z2560,Z3666⟩,⟨Z459,(R (R (R Z1600 u79 79) u91 91) u96 96),(R u56 Z2813 56),Z3858⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),(R u121 Z3138 121),Z3954⟩,⟨(R u21 Z1052 21),(R u108 Z2268 108),Z3434,Z4047⟩⟩,⟨⟨Z88,(R Z1337 u122 122),(R (R Z2616 u52 52) u59 59),Z3742⟩,⟨Z491,(R u36 Z1726 36),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3880⟩,⟨Z904,Z1983,(R (R Z3210 u110 110) u122 122),(R Z3976 u79 79)⟩,⟨(R u21 Z1081 21),(R u46 Z2343 46),Z3505,(R Z4118 u106 106)⟩⟩,⟨⟨(R u36 Z156 36),Z1447,Z2682,Z3774⟩,⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),Z1785,(R u121 Z2939 121),Z3910⟩,⟨(R u27 Z944 27),(R u36 Z2029 36),Z3263,Z4002⟩,⟨(R u85 Z1156 85),Z2390,Z3566,Z4136⟩⟩,⟨⟨Z287,(R u32 Z1512 32),(R u56 Z2764 56),Z3820⟩,⟨Z677,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3932⟩,⟨(R (R Z1013 u28 28) u52 52),(R u46 Z2135 46),Z3328,Z4025⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2420,Z3616,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1296,(R Z2566 u58 58),Z3707⟩,⟨Z469,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2824,Z3862⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1941 101),Z3155,Z3959⟩,⟨(R u85 Z1062 85),(R u46 (R u37 Z2278 37) 46),Z3449,Z4084⟩⟩,⟨⟨(R u1 Z100 1),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2632,Z3754⟩,⟨Z502,Z1732,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3884⟩,⟨Z922,(R u101 Z1997 101),(R (R (R Z3233 u31 31) u59 59) u64 64),Z3981⟩,⟨(R u85 Z1104 85),(R u46 Z2347 46),Z3510,(R Z4123 u106 106)⟩⟩,⟨⟨(R u36 Z161 36),(R Z1470 u31 31),(R (R Z2698 u100 100) u120 120),Z3780⟩,⟨(R u108 Z607 108),(R Z1813 u100 100),(R u121 Z2943 121),Z3916⟩,⟨(R u27 Z956 27),Z2052,Z3302,Z4007⟩,⟨(R u85 Z1166 85),Z2395,Z3572,Z4141⟩⟩,⟨⟨Z300,(R u32 Z1516 32),(R u56 Z2768 56),Z3825⟩,⟨Z708,(R u101 Z1892 101),(R u108 Z3095 108),Z3937⟩,⟨Z1019,(R (R Z2191 u44 44) u59 59),Z3337,Z4029⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u46 Z2437 46),Z3620,Z4161⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
