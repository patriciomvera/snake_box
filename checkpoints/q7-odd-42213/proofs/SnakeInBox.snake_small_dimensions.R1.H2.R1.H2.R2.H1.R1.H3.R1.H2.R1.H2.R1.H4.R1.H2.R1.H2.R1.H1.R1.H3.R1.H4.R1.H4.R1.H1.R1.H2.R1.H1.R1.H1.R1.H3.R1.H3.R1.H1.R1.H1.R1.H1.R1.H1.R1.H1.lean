import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (lf 8560118009301034123428) (lf 6375989263) (lf 69826572574767)) (node (node (lf 11611021453) (lf 1835104) (lf 11611021453) (lf 11611021453)) (lf 106114751783081) (lf 9076798001593970114710) (lf 2072821)) (node (lf 10268893331) (lf 12953526441) (lf 123710025195735) (lf 141304358772929)) (node (lf 53328528744465) (lf 1153027620231119024) (lf 56631493189671) (lf 3227955))) (node (node (node (lf 10000343173) (lf 125353990062096) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 53331750395921) (lf 1080995317645164718)) (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 8855301943827497320616) (lf 14832853203) (lf 13946306041455445753914)) (node (lf 7896026202252887867526) (lf 12550824091) (lf 9371954918371161194702) (lf 3293443)) (node (lf 125905424130181) (lf 125358017388676) (lf 62129454243941) (lf 3195205))) (node (node (node (lf 10134560903) (lf 139648178307096) (lf 10134560903) (lf 10134560903)) (lf 7449468967) (lf 14430150867) (lf 132507192074417)) (node (node (lf 1204243) (lf 139654083887216) (lf 1204243) (lf 1204243)) (lf 12416491669) (lf 68725718556749) (lf 68726725247036)) (node (lf 972878684850651272) (lf 11732696719620923932726) (lf 1153045214564942032) (lf 3326229)) (node (lf 10847144912193109417990) (lf 745549) (lf 131957033582760) (lf 3342667))) (node (node (node (lf 9740061023700435124228) (lf 125356540198966) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 26941189333009) (lf 8117540287063797563540) (lf 2007267)) (node (lf 10268876947) (lf 101717107859607) (lf 139103053717709) (lf 141304358985967)) (node (lf 120956615032972) (lf 12819292335) (lf 468429893160960036) (lf 3211559)) (node (lf 22542605918217) (lf 15906513101) (lf 132507057823917) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 16040730831) (lf 13503521126143398363182)) (node (node (lf 13758734477) (lf 2064508) (lf 13758734477) (lf 13758734477)) (lf 132504104607919) (lf 123709622493337) (lf 17114783975)) (node (lf 12282175639) (lf 864792845495894168) (lf 140202833862871) (lf 141303419248833)) (node (lf 1297089473536073752) (lf 1613893) (lf 468430992672604198) (lf 3178813))) (node (node (node (lf 11074117765) (lf 139647641436176) (lf 11074117765) (lf 11074117765)) (lf 7315234829) (lf 12396716465226540220432) (lf 62129856946257)) (node (node (lf 2951695233922430500872) (lf 126458870415456) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1466419) (lf 16846151899) (lf 17114816731)) (node (lf 1677885448) (lf 68723839311917) (lf 53332689952801) (lf 3211529)) (node (lf 1026915284316102788) (lf 47834057990151) (lf 62129454243881) (lf 3342661))) (node (node (node (lf 11208351879) (lf 117659019165736) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 14430134419) (lf 9445818464107210014928)) (node (lf 10134659219) (lf 1098979476094877844) (lf 123709890978005) (lf 1153060609606910172)) (node (lf 1269907) (lf 106115691405495) (lf 6913040483) (lf 3293467)) (node (lf 100616656707719) (lf 1794253) (lf 62129722662989) (lf 3260753))) (node (node (node (lf 84122371432581) (lf 139650191573046) (lf 84122371432581) (lf 84122371432581)) (lf 35737416605737) (lf 9003002018649834291348) (lf 2023651)) (node (lf 14295408787) (lf 7010591510958326464662) (lf 9298167940976811344076) (lf 140203773386943)) (node (lf 10403111055) (lf 9371810785588751548590) (lf 130307497435301) (lf 3162411)) (node (lf 216195324652584968) (lf 13758931085) (lf 139104127590605) (lf 3228003)))) (node (node (node (node (lf 1409359877) (lf 83572547584016) (lf 1409359877) (lf 1409359877)) (lf 163831125229612) (lf 13893165199) (lf 132507192058063)) (node (node (lf 96216999387271) (lf 125358553464916) (lf 96216999387271) (lf 96216999387271)) (lf 132503030833321) (lf 123159866671256) (lf 16577781943)) (node (lf 118209782161559) (lf 8254890043) (lf 17114603743) (lf 1157564758318907584)) (node (lf 55528088969221) (lf 1459212463857246212) (lf 131407143297191) (lf 3309885))) (node (node (node (lf 13221798021) (lf 1245208) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 132506252353741) (lf 508967238281003088)) (node (node (lf 114908697043081) (lf 126459138850916) (lf 114908697043081) (lf 114908697043081)) (lf 1378133375436873746) (lf 9224371956933029675162) (lf 2072701)) (node (lf 119309428007063) (lf 35738356244535) (lf 53332622835744) (lf 3244301)) (node (lf 30239321546759) (lf 127008023109831) (lf 7047258153) (lf 3260743))) (node (node (node (lf 13356032135) (lf 131952670539816) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 51132995510293) (lf 9445818464106941382832)) (node (lf 12013723795) (lf 34638307680295) (lf 14832853205) (lf 69827243663455)) (node (lf 14698373275) (lf 12953575607) (lf 1876069) (lf 3326241)) (node (lf 127005875364007) (lf 5436448837) (lf 62129722466349) (lf 3195229))) (node (node (node (lf 756683911430455428) (lf 123158187999296) (lf 756683911430455428) (lf 756683911430455428)) (lf 62126769446957) (lf 712774) (lf 2056403)) (node (lf 14295441557) (lf 9076653869361651826838) (lf 53332690001999) (lf 9445881521099197104318)) (node (lf 14966841499) (lf 35738356162593) (lf 9003056068993060733092) (lf 3309867)) (node (lf 468400752277356552) (lf 8707854109071898083468) (lf 1080994217999302828) (lf 3195245)))) (node (node (node (node (lf 2483200005) (lf 1179664) (lf 2483200005) (lf 2483200005)) (lf 12483674284) (lf 1712209) (lf 140203773452495)) (node (node (lf 11745222791) (lf 139652204838996) (lf 11745222791) (lf 11745222791)) (lf 106114751733905) (lf 6241869851) (lf 8389615707)) (node (lf 12282159239) (lf 4501284810151336230938) (lf 140202699579599) (lf 3195139)) (node (lf 95119098552453) (lf 125907840311429) (lf 9076843046387410583718) (lf 3309887))) (node (node (node (lf 4764803079) (lf 125354526933016) (lf 4764803079) (lf 4764803079)) (lf 3288719399) (lf 1080987069898670284) (lf 508966138500743216)) (node (node (lf 7674638247921714299016) (lf 131956831289446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550856883) (lf 68725718605909) (lf 68727664902236)) (node (lf 972861642219094152) (lf 69823350956079) (lf 141302345441489) (lf 3195157)) (node (lf 56628540203047) (lf 126458200178887) (lf 132506789404841) (lf 3195211))) (node (node (node (lf 22541666164743) (lf 1490998) (lf 22541666164743) (lf 22541666164743)) (lf 16040452239) (lf 50583239688212) (lf 811059)) (node (lf 46730922074131) (lf 4161200166) (lf 15101305045) (lf 69827176546398)) (node (lf 14832328853) (lf 17114341567) (lf 59930430971973) (lf 3260709)) (node (lf 1035923583082487942) (lf 7315497029) (lf 13429788193594314162220) (lf 3162463))) (node (node (node (lf 1155085) (lf 138551351017536) (lf 1155085) (lf 1155085)) (lf 62126769446929) (lf 8191327264458147414166) (lf 1728691)) (node (lf 1220741) (lf 12416639129) (lf 69825364418639) (lf 141304359002337)) (node (lf 122058542629014) (lf 35738289045536) (lf 61029942616135) (lf 3244337)) (node (lf 128104984289445) (lf 7449747535) (lf 69826572574823) (lf 3162479))))) (node (node (node (node (node (lf 155655) (lf 3309935) (lf 155655) (lf 155655)) (lf 8560081976655523119240) (lf 7449731087) (lf 69826438291535)) (node (node (lf 13758505101) (lf 1867876) (lf 13758505101) (lf 13758505101)) (lf 97318524493969) (lf 123709622509781) (lf 16443547861)) (node (lf 100615582834835) (lf 12953526425) (lf 140202833862875) (lf 141304224686305)) (node (lf 53330676293657) (lf 140750441922744) (lf 61029808136231) (lf 3277107))) (node (node (node (lf 11074084997) (lf 126453501706256) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 62128917192721) (lf 1144046262788145326)) (node (node (lf 44532435656713) (lf 138552827412566) (lf 44532435656713) (lf 44532435656713)) (lf 8855234388183685070992) (lf 16846135515) (lf 17114833147)) (node (lf 1253401) (lf 16845856923) (lf 1843297) (lf 3326211)) (node (lf 11611185285) (lf 125358554259588) (lf 7047274597) (lf 3227973))) (node (node (node (lf 11208302727) (lf 100066832859176) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 14698586323) (lf 132507191877809)) (node (node (lf 1812111379) (lf 139654889193596) (lf 1812111379) (lf 1812111379)) (lf 101167016476820) (lf 12839366271999406669900) (lf 9445872513900345131228)) (node (lf 155035032051730) (lf 11732696719620923932718) (lf 1153045214564909264) (lf 3195163)) (node (lf 100617059377319) (lf 745551) (lf 131957033566376) (lf 3178833))) (node (node (node (lf 84122371432583) (lf 126456051843126) (lf 84122371432583) (lf 84122371432583)) (lf 62125695688745) (lf 9003002018649834406036) (lf 2007251)) (node (lf 10268876947) (lf 135802102669479) (lf 14832804045) (lf 141304358887615)) (node (lf 14765211796) (lf 140200551833775) (lf 486445941139210276) (lf 3227943)) (node (lf 26940786663433) (lf 14027432077) (lf 139104396091597) (lf 3342687)))) (node (node (node (node (lf 1204359) (lf 3195259) (lf 1204359) (lf 1204359)) (lf 385069) (lf 14027448463) (lf 13503584177088541343790)) (node (node (lf 918828891648401540) (lf 2080894) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030849681) (lf 123159866687700) (lf 17114783959)) (node (lf 14429659287) (lf 1531963) (lf 15101321431) (lf 1157564759124345056)) (node (lf 1297089473536073744) (lf 55531042086981) (lf 495453140528185382) (lf 3195197))) (node (node (node (lf 13221601413) (lf 92369177608216) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 132506252353743) (lf 62129856946225)) (node (node (lf 2951695242168969052172) (lf 131956428636256) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 3959873587) (lf 14967070875) (lf 17114816699)) (node (lf 2147688456) (lf 1423172670715281452) (lf 53332555735073) (lf 3227913)) (node (lf 1368103) (lf 56630687883271) (lf 7047274537) (lf 3162439))) (node (node (node (lf 13355835527) (lf 123156577386536) (lf 13355835527) (lf 13355835527)) (lf 11879702671) (lf 14698569875) (lf 9445818464107210014896)) (node (lf 10403094675) (lf 134152365310100) (lf 139103322218715) (lf 1139548161054703836)) (node (lf 1532059) (lf 12953575611) (lf 194620404039779) (lf 3326235)) (node (lf 127005875314855) (lf 1794255) (lf 62129722662957) (lf 3293521))) (node (node (node (lf 92918464454789) (lf 1572928) (lf 92918464454789) (lf 92918464454789)) (lf 26941055115281) (lf 1761367) (lf 2023635)) (node (lf 14295408787) (lf 9076653869361651925158) (lf 1826911) (lf 9445881521099734106334)) (node (lf 12819062935) (lf 1581121) (lf 9003074085041039229124) (lf 3195179)) (node (lf 468400752277372964) (lf 15906611405) (lf 139104127590573) (lf 3309923)))) (node (node (node (node (lf 2483101701) (lf 92368640737296) (lf 2483101701) (lf 2483101701)) (lf 1433773) (lf 16040845519) (lf 132507192058031)) (node (node (lf 113809185431687) (lf 126458065109076) (lf 113809185431687) (lf 113809185431687)) (lf 106114751766673) (lf 1794139) (lf 16577650871)) (node (lf 12282159251) (lf 4228341811) (lf 140202699612375) (lf 1157563658807279808)) (node (lf 1315075283132653572) (lf 1459221259950268420) (lf 9076870068535266394310) (lf 3326269))) (node (node (node (lf 7231862348606289805445) (lf 116558433779736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218125) (lf 123709085556881) (lf 508967238281003056)) (node (node (lf 114910844559501) (lf 131956697071716) (lf 114910844559501) (lf 114910844559501)) (lf 1499315) (lf 1810525) (lf 68727732019293)) (node (lf 119307280490633) (lf 69823350956091) (lf 53332488618016) (lf 3293455)) (node (lf 56628540153895) (lf 118211393151111) (lf 7584161833) (lf 3293511))) (node (node (node (lf 7305658333200028598407) (lf 138549740404776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452263) (lf 6174711876) (lf 9445818463007429755056)) (node (lf 14161240211) (lf 34088551858214) (lf 16980353243) (lf 69827243663423)) (node (lf 12550627475) (lf 140200686117047) (lf 59930162520133) (lf 3178789)) (node (lf 127005338427527) (lf 6241787981) (lf 68726792429645) (lf 3277149))) (node (node (node (lf 756688309476966532) (lf 125357211287616) (lf 756688309476966532) (lf 756688309476966532)) (lf 35737416572945) (lf 135804250415255) (lf 2056371)) (node (lf 10268876933) (lf 9076653868811560468630) (lf 69825498701911) (lf 9445881518900173848766)) (node (lf 12819030159) (lf 35738221944865) (lf 9003074083391570215076) (lf 3326251)) (node (lf 128104447402149) (lf 1695823) (lf 1135039063399170220) (lf 3260781)))) (node (node (node (node (lf 4630683653) (lf 116557896908816) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 62128917192783) (lf 140203773452463)) (node (node (lf 13892706439) (lf 123159664394326) (lf 13892706439) (lf 13892706439)) (lf 132504104607913) (lf 8255168603) (lf 8389615675)) (node (lf 14429642887) (lf 12819325107) (lf 14967038159) (lf 3227907)) (node (lf 125905692598437) (lf 125908377182341) (lf 9076870068535266164902) (lf 3326271))) (node (node (node (lf 4764852231) (lf 126454038577176) (lf 4764852231) (lf 4764852231)) (lf 4228259887) (lf 1080978823360118928) (lf 141303419363565)) (node (node (lf 936845489248256140) (lf 138553901154406) (lf 936845489248256140) (lf 936845489248256140)) (lf 12282388627) (lf 53332555767885) (lf 68727664902204)) (node (lf 972878684850667668) (lf 69823216705591) (lf 9445746397716005191888) (lf 3227925)) (node (lf 56628540137479) (lf 117661570228358) (lf 132506789388457) (lf 3244363))) (node (node (node (lf 22541666164741) (lf 116560447045686) (lf 22541666164741) (lf 22541666164741)) (lf 8781505959783715618958) (lf 117112149942421) (lf 8188084274)) (node (lf 46730922074117) (lf 105015777091751) (lf 139103322218701) (lf 69827176546366)) (node (lf 14832328845) (lf 12819325111) (lf 59930162274341) (lf 3309861)) (node (lf 1035927981531652230) (lf 7315628109) (lf 13429788191944442740780) (lf 3211615))) (node (node (node (lf 1207006484530044932) (lf 139650862661696) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 91880723694654925561987088) (lf 9076798002144061571222) (lf 9224480056518695862450)) (node (lf 14295408773) (lf 106115288719529) (lf 12913153249393756520526) (lf 141304359002305)) (node (lf 122058542629006) (lf 35738154827808) (lf 57731273252903) (lf 3309873)) (node (lf 101716168319113) (lf 6375989319) (lf 62129856897103) (lf 3211631))))) (node (node (node (node (node (lf 141838207991812) (lf 3342703) (lf 141838207991812) (lf 141838207991812)) (lf 8560118005452542083208) (lf 14027448519) (lf 69826438291503)) (node (node (lf 11610988677) (lf 1884262) (lf 11610988677) (lf 11610988677)) (lf 132503030849705) (lf 119311441764505) (lf 2007269)) (node (lf 118207768879251) (lf 12416524441) (lf 15101321435) (lf 141304224686273)) (node (lf 53330676293649) (lf 140750441922736) (lf 495453140528414790) (lf 3309875))) (node (node (node (lf 13221568645) (lf 131951059927056) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 12396716473473078771788) (lf 1974385)) (node (node (lf 1771031555610981269512) (lf 139652339056726) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 8855301943827497287824) (lf 14832853147) (lf 16980599003)) (node (lf 18143619751945) (lf 1126004372998078618) (lf 53332690051153) (lf 3350935)) (node (lf 15369347237) (lf 1630279) (lf 57731273498665) (lf 3260741))) (node (node (node (lf 13355786375) (lf 105564391079976) (lf 13355786375) (lf 13355786375)) (lf 4058562945784431820814) (lf 14295916691) (lf 141303419314385)) (node (lf 3422724115) (lf 134152768077988) (lf 12839492374438441861196) (lf 1153060609606975724)) (node (lf 155037179535378) (lf 11732696719620923899950) (lf 1153045214430691536) (lf 3244315)) (node (lf 96218610196615) (lf 181425459019852) (lf 1941613) (lf 3211601))) (node (node (node (lf 92918464454791) (lf 131953610063926) (lf 92918464454791) (lf 92918464454791)) (lf 35737416622097) (lf 9002984002601856041108) (lf 2007219)) (node (lf 117108257235091) (lf 135802102669463) (lf 16980353237) (lf 140204578824415)) (node (lf 14765211788) (lf 17114325175) (lf 130307766132901) (lf 3309863)) (node (lf 57727649128487) (lf 14832738501) (lf 139104396091565) (lf 3162467)))) (node (node (node (node (lf 9798992004) (lf 3219847) (lf 9798992004) (lf 9798992004)) (lf 483373) (lf 14966972615) (lf 13503584176538181550126)) (node (node (lf 1216014783430647814) (lf 117661971955796) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 106114751766697) (lf 119311374647448) (lf 17114783927)) (node (lf 100615582834823) (lf 4228358203) (lf 140202833862863) (lf 1157564759124345024)) (node (lf 1351717) (lf 46734412128261) (lf 131407277777063) (lf 3244349))) (node (node (node (lf 11074183301) (lf 100065759117336) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 123709085573265) (lf 62129856716849)) (node (node (lf 97316511015053) (lf 138553498501216) (lf 97316511015053) (lf 97316511015053)) (lf 3691405331) (lf 14698569883) (lf 16846119099)) (node (lf 17593863929864) (lf 1423205656064114732) (lf 53332622934096) (lf 3293449)) (node (lf 30239724216359) (lf 1468220762757849094) (lf 7584161893) (lf 3211591))) (node (node (node (lf 11208417415) (lf 125355600674856) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 981902380739747986) (lf 8892402629997261095088)) (node (lf 12013707411) (lf 134152767963284) (lf 15101305051) (lf 1153060609204256988)) (node (lf 1794203) (lf 140200686117051) (lf 15504023779) (lf 3211553)) (node (lf 127004935774343) (lf 14631420108) (lf 68727060930637) (lf 3342673))) (node (node (node (lf 92919001325701) (lf 116561118134336) (lf 92919001325701) (lf 92919001325701)) (lf 62125695672361) (lf 6308945990) (lf 2023603)) (node (lf 10268876933) (lf 9076653869361651925142) (lf 53332690034775) (lf 9445881521099734106302)) (node (lf 14966546583) (lf 35738356260913) (lf 9003074085041039229092) (lf 3244331)) (node (lf 468396903785332744) (lf 14832738445) (lf 130307497500845) (lf 3342691)))) (node (node (node (node (lf 4630585349) (lf 100065222246416) (lf 4630585349) (lf 4630585349)) (lf 1532077) (lf 16040714383) (lf 140203907735759)) (node (node (lf 11745239183) (lf 131955623329876) (lf 11745239183) (lf 11745239183)) (lf 132504104607917) (lf 6376104027) (lf 2056315)) (node (lf 14429642899) (lf 4228341787) (lf 14967070935) (lf 3162371)) (node (lf 1315106069726666756) (lf 125908377247941) (lf 9076870068535266394278) (lf 3211583))) (node (node (node (lf 1105927) (lf 117657945423896) (lf 1105927) (lf 1105927)) (lf 1062946280693858444) (lf 132505178579089) (lf 4169459615997977296944)) (node (node (lf 792713258540826760) (lf 138553766936676) (lf 792713258540826760) (lf 792713258540826760)) (lf 1532083) (lf 53332555817045) (lf 68727731888189)) (node (lf 119309428007049) (lf 35738356211759) (lf 141302345490649) (lf 3326223)) (node (lf 56627600613383) (lf 127007486173319) (lf 132506789404901) (lf 3342663))) (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 6174711828) (lf 1007715)) (node (lf 7748434236364146507923) (lf 4161200178) (lf 123709890928845) (lf 69827243532351)) (node (lf 14698373275) (lf 12953575599) (lf 59930162520101) (lf 3195173)) (node (lf 127005875298439) (lf 7315529805) (lf 68726792429613) (lf 3293533))) (node (node (node (lf 756688309946753158) (lf 126456722931776) (lf 756688309946753158) (lf 756688309946753158)) (lf 62126769446953) (lf 122609976533143) (lf 1859795)) (node (lf 117108257235077) (lf 12953526455) (lf 69825498701903) (lf 9408965512754617893054)) (node (lf 104463940632718) (lf 35738289143856) (lf 9003074085041038983332) (lf 3178801)) (node (lf 101716705222823) (lf 5436465223) (lf 1135037413527748780) (lf 3309933)))) (node (node (node (node (lf 4630814725) (lf 117657408552976) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 53331750412305) (lf 131407143362735)) (node (node (lf 13892968591) (lf 125358687682646) (lf 13892968591) (lf 13892968591)) (lf 132503030800529) (lf 549490837760466970) (lf 8523833435)) (node (lf 14429905047) (lf 12819325083) (lf 17114587351) (lf 3252619)) (node (lf 11342749829) (lf 125358554316997) (lf 9076870067985174806694) (lf 3350935))) (node (node (node (lf 4765048839) (lf 131951596797976) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 1080987069898670224) (lf 132507192107217)) (node (node (lf 936845489248256136) (lf 139653412798566) (lf 936845489248256136) (lf 936845489248256136)) (lf 12550824083) (lf 68725987057749) (lf 68727664771132)) (node (lf 7969822186296669536392) (lf 69823216672815) (lf 1013431976714764496) (lf 3277077)) (node (lf 10846928735012546469894) (lf 126457663250566) (lf 131957033582820) (lf 3260747))) (node (node (node (lf 22541666230281) (lf 117659958689846) (lf 22541666230281) (lf 22541666230281)) (lf 1450033) (lf 119311307415701) (lf 2023669)) (node (lf 1243006692703223812) (lf 105015777091735) (lf 15101305037) (lf 69827176415294)) (node (lf 14832279693) (lf 140200551866551) (lf 486445941139456068) (lf 3326245)) (node (lf 1384489) (lf 14027432133) (lf 139104396091621) (lf 3277151))) (node (node (node (lf 9731940485) (lf 1736788) (lf 9731940485) (lf 9731940485)) (lf 91882494582086001678942224) (lf 9076770979996205891734) (lf 16980549861)) (node (lf 1745045) (lf 106115288719513) (lf 12913288357932669026382) (lf 141304358904033)) (node (lf 122058542596238) (lf 141300197695665) (lf 61029808365639) (lf 3326257)) (node (lf 128105521160357) (lf 7449731143) (lf 62129856897071) (lf 3244399))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 8560118009301034123400) (lf 14966989007) (lf 13503584177088541540430)) (node (node (lf 13758472325) (lf 1966192) (lf 13758472325) (lf 13758472325)) (lf 106114751783057) (lf 123709622509721) (lf 2007253)) (node (lf 10268893319) (lf 106115288604825) (lf 123710025162959) (lf 141304224555201)) (node (lf 1297089471455625232) (lf 140750441873584) (lf 495453140528414758) (lf 3326259))) (node (node (node (lf 10000375941) (lf 138548129792016) (lf 10000375941) (lf 10000375941)) (lf 7315365933) (lf 12396644407632502292496) (lf 62129856946281)) (node (node (lf 2951623176328392572936) (lf 125359358771296) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 8855301943827363070096) (lf 14967070931) (lf 16980598971)) (node (lf 2147688468) (lf 68723839311931) (lf 53332690051105) (lf 3178761)) (node (lf 15369281669) (lf 56630687948871) (lf 7584161895) (lf 3293509))) (node (node (node (lf 10134610055) (lf 1376296) (lf 10134610055) (lf 10134610055)) (lf 11879702695) (lf 14698602707) (lf 141303419314353)) (node (lf 27489535688723) (lf 134152768077972) (lf 12839492372788973043788) (lf 1153060609606975708)) (node (lf 155037179789339) (lf 11732696719070832541742) (lf 1859683) (lf 3277083)) (node (lf 127005338443943) (lf 1695949) (lf 68727060930661) (lf 3244369))) (node (node (node (lf 92919001325703) (lf 138550679928886) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446959) (lf 9003002017000365523092) (lf 2056439)) (node (lf 1220755) (lf 135802505322663) (lf 16980353229) (lf 140204578824383)) (node (lf 14765162636) (lf 17114325167) (lf 128108474179749) (lf 3326247)) (node (lf 26940786647049) (lf 15906480325) (lf 132507057627309) (lf 3195235)))) (node (node (node (node (lf 1089541) (lf 3309947) (lf 1089541) (lf 1089541)) (lf 483375) (lf 16040714439) (lf 140203907735783)) (node (node (lf 9731956871) (lf 123159530176596) (lf 9731956871) (lf 9731956871)) (lf 97318390276241) (lf 123159866687640) (lf 16577781975)) (node (lf 118207768879239) (lf 4094124083) (lf 15101321423) (lf 1157564759124213952)) (node (lf 55528357437477) (lf 55531042021381) (lf 128108608413863) (lf 3277117))) (node (node (node (lf 13221666949) (lf 105563317338136) (lf 13221666949) (lf 13221666949)) (lf 11611185293) (lf 132505178595473) (lf 62129722499121)) (node (node (lf 97316510998665) (lf 139653010145376) (lf 97316510998665) (lf 97316510998665)) (lf 3959840787) (lf 16846119067) (lf 1144052860663316666)) (node (lf 119307280507017) (lf 1564735) (lf 53332622934048) (lf 3326217)) (node (lf 56628003282983) (lf 1468229558850871302) (lf 62129454227497) (lf 3227975))) (node (node (node (lf 13355901063) (lf 126455112319016) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 1744981) (lf 9445818464107209818288)) (node (lf 14161191059) (lf 1499191) (lf 139103053766869) (lf 2089087)) (node (lf 12550627475) (lf 106115691372719) (lf 15436906723) (lf 3244321)) (node (lf 100617059360903) (lf 1679437) (lf 68727060930605) (lf 3178845))) (node (node (node (lf 92919001391241) (lf 117660629778496) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605713) (lf 770135) (lf 2056419)) (node (lf 1253525) (lf 9076626847213796245654) (lf 69825498701915) (lf 9445881521099733975230)) (node (lf 12819062927) (lf 35738356260897) (lf 8707908163813707907236) (lf 3260715)) (node (lf 468400752277372936) (lf 15906480269) (lf 139104127393965) (lf 3178861)))) (node (node (node (node (lf 4630618117) (lf 105562780467216) (lf 4630618117) (lf 4630618117)) (lf 1532079) (lf 8781650092566125265038) (lf 140203907735727)) (node (node (lf 13892722831) (lf 138552693194836) (lf 13892722831) (lf 13892722831)) (lf 132503030833297) (lf 8255152219) (lf 8523849851)) (node (lf 118209782145171) (lf 8254906427) (lf 17114587355) (lf 3187075)) (node (lf 11611218085) (lf 117111747289221) (lf 8781695141208057757862) (lf 3277119))) (node (node (node (lf 2617319431) (lf 123155503644696) (lf 2617319431) (lf 2617319431)) (lf 1433647) (lf 132506252353681) (lf 508967238012370992)) (node (node (lf 936828446616682632) (lf 139653278580836) (lf 936828446616682632) (lf 936828446616682632)) (lf 1466515) (lf 68725987057755) (lf 68726792364093)) (node (lf 828746454143238280) (lf 69823350956087) (lf 141302345474265) (lf 3178773)) (node (lf 30239724199943) (lf 127008023044231) (lf 128108608659625) (lf 3162443))) (node (node (node (lf 13745036271623) (lf 105565330604086) (lf 13745036271623) (lf 13745036271623)) (lf 16040583343) (lf 5704810516) (lf 1007667)) (node (lf 1220629) (lf 3691397158) (lf 139103322218709) (lf 69826438225983)) (node (lf 10403094669) (lf 140200686117039) (lf 55531981545509) (lf 3227941)) (node (lf 819750800968704134) (lf 6241755205) (lf 13429734148748914294828) (lf 3342685))) (node (node (node (lf 756688309946753156) (lf 131954281152576) (lf 756688309946753156) (lf 756688309946753156)) (lf 62125695639569) (lf 9076798002144061571270) (lf 1859763)) (node (lf 14295441557) (lf 12416639145) (lf 69825364451415) (lf 141304359002353)) (node (lf 122056126677134) (lf 35738289143840) (lf 1892455) (lf 3211569)) (node (lf 101716705222821) (lf 6376005711) (lf 1957999) (lf 3342701)))) (node (node (node (node (lf 9463472261) (lf 123154966773776) (lf 9463472261) (lf 9463472261)) (lf 4094042157) (lf 62128917192781) (lf 140203773255855)) (node (node (lf 927837190414786694) (lf 126458199326806) (lf 927837190414786694) (lf 927837190414786694)) (lf 132504104607889) (lf 14967087323) (lf 8523833403)) (node (lf 118209782145159) (lf 16845889723) (lf 17114587343) (lf 3260675)) (node (lf 15369314469) (lf 116561924366468) (lf 1908841) (lf 3178821))) (node (node (node (lf 315272865576452103) (lf 138548666662936) (lf 315272865576452103) (lf 315272865576452103)) (lf 4228243495) (lf 1080987069898653840) (lf 132507192107185)) (node (node (lf 936845489248239752) (lf 138554572243056) (lf 936845489248239752) (lf 936845489248239752)) (lf 12416606373) (lf 68725987057741) (lf 563017030879117372)) (node (lf 972878684850667656) (lf 11732417495893935570990) (lf 1153045214564942040) (lf 3293461)) (node (lf 10847144907794660253702) (lf 647245) (lf 128108541542568) (lf 3293515))) (node (node (node (lf 9739988966106397196292) (lf 123157516910646) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 35737416622121) (lf 9003002018649834406084) (lf 2056437)) (node (lf 1243039678052057092) (lf 135802505339063) (lf 16980386013) (lf 69826371108926)) (node (lf 10335977612) (lf 17114325179) (lf 486445941139456036) (lf 3162407)) (node (lf 26940786663461) (lf 14832771277) (lf 132507057823949) (lf 3293535))) (node (node (node (lf 95117487743109) (lf 1753174) (lf 95117487743109) (lf 95117487743109)) (lf 91882494649641645491191824) (lf 9076798002144061472918) (lf 16980549845)) (node (lf 14295408773) (lf 101717107875993) (lf 12913288357382577635406) (lf 141304358904001)) (node (lf 35736342700049) (lf 106115624272048) (lf 61029808365607) (lf 3162419)) (node (lf 6789194545579406164104) (lf 7449862223) (lf 69826572574799) (lf 3260783))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xba6174866d05e1 0xb0e16186650599 0xbb2178c0f90346 0x67416148c58566) (w 0x1b72464c0f9118f 0xd5c10c48cb8d2e 0x13c20b434d869a 0x924126850f02fa)) (q (w 0x23361f4808a86af 0x1b26366865f0d91 0xb5a366c303058d 0x12467c5890cb2) (w 0x15d2468c05900b6 0x27a2b7c56f0cc2 0x19dc2ca457584b2 0x17e436d48d38cda))) (q (q (w 0x67c0cb85f091ab 0x19e422d83e70596 0x19ac33886ea91af 0x177401783a091b3) (w 0x1a94361845f08c6 0xb5246dc4430cfe 0x237e36e88dd8cae 0x238628785050799)) (q (w 0x1186234866308c1 0xda2234c67108c5 0x11ea471c2bd0576 0x239e08588e58d16) (w 0xb1a474c6970d79 0x57a0fdc2cb03f6 0x32475c14901ce 0x11fa476c101020e)))) (q (q (q (w 0xb1a23cc4790cd6 0x76a172c65d05ca 0x211223fc24f05b6 0x862477c3050606) (w 0x1612478c34b06aa 0x1bec36348f38a92 0x3dc23148f58d46 0x23e630b825a91ef)) (q (w 0x1fca47dc80d0f71 0x1a8c36347f39002 0x23fe34088f491fb 0x862480c6f911f9) (w 0x122443e490386ce 0x169c31b49059102 0x2204243887e920f 0x1a341b282ec9213))) (q (q (w 0x211417f88569217 0xbf41838842921b 0xbec417490d921a 0x2436486882d1056) (w 0x20ba487c6970db1 0x2446477882b0602 0x1b12489c6970db5 0x1a1c47b49158d46)) (q (w 0x245e0cb821891ef 0xc9248cc3370db9 0x168c453491b8d4e 0x1d0e4068742923b) (w 0x86248fc66d058d 0xa6c1c34921851a 0x24961f786ca9247 0x1b2a493c32f06f1))))) (q (q (q (q (w 0x24ae25989298b8a 0x1b22496c0f710f9 0x19cc362492f8bba 0x6ac16949318cca) (w 0x1dc43f087be9267 0x86249ac211078a 0x72417749378c2e 0x24ee15b82c69273)) (q (w 0xa6c1c0493d81d6 0x250634086c6927f 0x1dce10887250ee5 0xbb24a1c44108c5) (w 0x72417449458d1a 0x8624a4c351128f 0x1474473494b8d4e 0xc1417c884291cf))) (q (q (w 0x253e1158218929b 0x1b224a8c6630d8d 0x255627389538bc6 0x255e41e85ad1071) (w 0x25024acc33706f1 0x2576272895b8d46 0xaec4afc14901a9 0x258e15982c692c3)) (q (w 0x259e33f896581fa 0x119a4b4c35d0431 0xbb24b5c2cb0cf2 0x15242b0496d86a2) (w 0x25c62e286c892df 0x1b724b9c50b08f1 0x19e417749758d3a 0x1a9425849778cd6)))) (q (q (q (w 0x1dc63b8821092f3 0x25024bdc5f90dbd 0x17e42c2497d89be 0x197c377497f8a92) (w 0x260e34982ee9303 0xacc4c2c681058d 0x434081800c930f 0x26261d8887e8207)) (q (w 0xdea4c5c33705a5 0x3b40a0498d84f2 0x12ae2558520931f 0x14860be8175081a) (w 0x1fea4c8c6ad0cf5 0x18244c9c3c511f6 0x265e32b8918932b 0x1c6a4ccc6a30dd5))) (q (q (w 0x143b6899b900e 0x15c411885f2933b 0x266c3dd499f8ad6 0x1eea4cdc3c5000a) (w 0x19542af49a1900e 0x53426984b09347 0x269e2f4856c934b 0x5f40bb831d06d1)) (q (w 0x1c8e39287229353 0x19ea392c2b701a9 0xe242b549ab8572 0x39c49d49ad88a6) (w 0x26be15c82189277 0x50a4d8c0f9130d 0x1ae24d9c4550186 0x1a9433d49b58d2e)))))) (q (q (q (q (q (w 0x26e61a48382936f 0x26ee43085c710c9 0x192c20285e70799 0x8b432449bd8ca2) (w 0x19242fa89bf8ca2 0x270e35582189383 0x1aea4e2c5cf0d75 0x171435c49c78c56)) (q (w 0x1c7438d80049393 0x93c12383809397 0x93c1238384939b 0x27460a58178939f) (w 0x274e44185c7110d 0x26424eac05d0255 0x1dcc4024991888e 0x27661ec86b893af))) (q (q (w 0x11624edc9af05d9 0xacc16249dd81ae 0x27860e3821893bf 0x1b6a4f1c5c710a1) (w 0x974315837f065e 0x26764ce821093cb 0x8424f3c1a513bd 0x1964169476d8eda)) (q (w 0x27ae32a855c93d3 0xb2a3ddc7bb0789 0x53425849ed8ce6 0x8d24f7c6a90a2e) (w 0x108c40c49f18102 0x27d603e816693e7 0x23424fbc2a90595 0x15b238dc71d0e36)))) (q (q (q (w 0x195c36e471d8bd6 0x1c5c38a800491a3 0x1c5e1a8837e8e2b 0x14ba4fcc5170de9) (w 0xe2422949fb89d6 0x27fe0a683cc93fb 0x275a500c6a30dd9 0x1b7412186090666)) (q (w 0xe6c2b84a038db2 0x281e2e386b8940b 0x58a504c3650de9 0x20405d4a0b8292) (w 0x283e14b80ba941b 0x2152508c39b08c1 0x257a509c84909e6 0xd7c37a4a1581d2))) (q (q (w 0x215c0e58844942f 0x286e03480b69433 0x58a50ec4e508c5 0x35c22a4a1f829a) (w 0x288e220847a9443 0xc8619183210cf5 0xc8e1e288fb0fb5 0xd7437a48fb89fe)) (q (w 0xd7610b86ab03ae 0x27a50bc6ab142d 0x9cc1bd4a2584a2 0x28a6202853c944f) (w 0x192a515c44108c9 0xb12516c65107c2 0x8b436286730456 0x28c604e817a945f))))) (q (q (q (q (w 0x1b62519c0950179 0xd3c10c4a358bf2 0x2040b343498692 0x28de30d8218869f) (w 0x11da51cc50708ed 0x11f251dc4470a02 0x28f634981170892 0x28fe1c3822b0585)) (q (w 0x2906327858d0ca5 0x1bba521c05d1031 0x15242c34a458a22 0x1e8640687a0948f) (w 0x6a41624a498f8a 0xbba10ac215056a 0xb0a525c04f00a2 0x103c3114a4d831a))) (q (q (w 0x180c3028934949f 0x294e2a6859494a3 0xa5414489b90431 0xa5447849b9870e) (w 0x150a52ac383070e 0x142c2a14a578856 0x10ac283854294b3 0x29762e386ba94b7)) (q (w 0x4ea52fc5c70ac5 0xb0a530c13f0042 0xa4c4784a6381de 0x96a532c383070e) (w 0x19cc1634a67812a 0x29ae25988e894d3 0xc92536c4df0d8d 0xd4c1754a6f8296)))) (q (q (q (w 0x120c5114a718d1a 0x8401182c294e7 0x29de0a5816294eb 0x1b1253cc5ab1109) (w 0x1c1c4be4a7b8bba 0x253e124894e94fb 0x253a53fc0450b31 0xe1c16382cd056a)) (q (w 0x2a0607b8464859b 0x243a541c4eb1195 0x29342b14a858bf2 0x167433786ec950f) (w 0x19dc1624a898d12 0x19dc1644a8b8cc2 0x11045404a8d8cc2 0xf842a24a8f8d0e))) (q (q (w 0x1c8e39180049523 0x2a4e2d985b11165 0x5f254ac1d505dd 0xd8c4b44a97812a) (w 0x1a140d382c886c7 0x2a6612982ea92d3 0xacc462824f05dd 0x199c35382191537)) (q (w 0x2a7e34888c4953b 0x18ca550c50911c9 0x17dc37a4aa38bf2 0x9d41398824954b) (w 0xba4128817c954f 0xd8c4624aa986c2 0x2ab601481669557 0x1b12557c5490b11))))))) (q (q (q (q (q (q (w 0x1b2a558c5c50d2a 0x2ad62e28ab38d2a 0x2aaa55bc22b0541 0x1a344624aab8d1a) (w 0x270c3764ab986a6 0x10c02480b49577 0x2afe34a867a957b 0x2b0644382771031)) (q (w 0x14fa561c4d708c5 0xe240194ac589d6 0x2b262a68592958f 0x2b2e40b827710ed) (w 0x1bcc37786171385 0x2b3e35483cc959b 0x26861e289a10f45 0x171c2e68ad18726))) (q (q (w 0x2b562d9888695a7 0x2b5e15981091215 0x183c50b89031599 0xa541c34ad98d12) (w 0x2b76337857295b7 0x270c10c835f0ddd 0xb36166838295bf 0x1bc637886670de5)) (q (w 0x1bce014822f0351 0x23322bac4150ae9 0x12451248cd8056 0x2ae617a8ab8944b) (w 0x2a3a56bc2f915ad 0x3bc3664a8f890a 0xb9633682e495c3 0x2522571c6811201)))) (q (q (q (w 0x19f44d349498232 0x1c7633e871c934f 0x2a02502c6831409 0x92c1ab4a818d0e) (w 0x1c86390800486af 0x1238cc7190009 0x1da410840058e3e 0x1da63b582108e3f)) (q (w 0xac2108c76f0421 0x1e0c158476b8f02 0x1e063c282b08edf 0xac23bfc77f0561) (w 0x1edc1e242b18f0e 0x1e163dc83c48f07 0xf123c3c7bd0789 0x1f041e247b78f7e))) (q (q (w 0x1ee63f4854a878b 0x152a3dec7ed0a95 0x1fac2a547bf8fce 0x152e3f2854a8f83) (w 0x1a823f2c80b0d41 0x20243af46a1901e 0x1eae40487aa8ebf 0x1fe23ecc8090fb1)) (q (w 0x202438f47e79012 0x1dfe404877e8e3f 0x152a3c1c8090f05 0x203439c454b9012) (w 0x1d5640687548e73 0x1f423c5c80d0f15 0x20343f847d1901a 0x1c6640687188fd3))))) (q (q (q (q (w 0x1e123b4c80d0ed1 0x20343df4785901a 0x1f9640687e48f7f 0x1cea395c8070e55) (w 0x201c3ab473b900e 0x1d8e40387628eaf 0x1eba3d1c8070f45 0x201c3b547af900e)) (q (w 0x1ee640387b88ed7 0x1ffa3acc8010eb1 0x20043d247eb9002 0x1ec640087b08f4b) (w 0x123e4c8010f91 0x200410840059002 0x1e1e40087868423 0x1cca396c7e10e59))) (q (q (w 0x1f8439f47338fc2 0x1d263f087488e7f 0x1eca3d3c7e10f4d 0x1f843e547b38fc2) (w 0x1f563f087d48f97 0x1c823efc7e10fbd 0x1f843db47218fc2 0x1e6e3ce879a8f6f)) (q (w 0x1d7239ac79d0e69 0x1e743a5475d8f3a 0x1d9e3ce87668e97 0x1d02397c79d0e5d) (w 0x1e743c947418f3a 0x1d463ce87508f27 0xac23bec79d0ef9 0xbec4a442b18f3a)))) (q (q (q (w 0x1f863408a2e8f3b 0x235a3f6c3c911b5 0x16c444147f18cc6 0x1ffe34885988ff3) (w 0x10c432448018396 0xd8c4a248078bbe 0x8841ec89349013 0x192a405c55f0ac2)) (q (w 0xde2325c5b90c1e 0x16b4432480d84f2 0x16b4441480f90c2 0x22442d6889491af) (w 0x168c2d688b891b7 0x25dc0e4800c9293 0x28be222800c92ef 0x1740f84ae591ee))) (q (q (w 0x2ba61ac838295cf 0xbba575c27715cd 0x2bb6349811f157a 0xb52577c5f70db5) (w 0x95405a4af18552 0xb41624af38492 0x85610a82b515eb 0xe0c3f082490432)) (q (w 0xe4257bc2cd070e 0x1bcc0b34af98f3e 0x1ae257ec2c315f7 0x14ca57fc55f0caa) (w 0xc3449a4b01883e 0x2c1611885f09607 0x19cc0b386c509ce 0x2c1e16182c70de6)))))) (q (q (q (q (q (w 0x1b1c16283eb1609 0x2c16333866d0d8a 0x1b24363822d1295 0x2c2635186ee9297) (w 0x1714585c5f70c65 0x2bda586c9151402 0x6ac0f54af78d02 0xacc4ef82eb031a)) (q (w 0x1c7c3c4832c961f 0xad410a82c69623 0xa4c1438218842b 0x7c402a80be9627) (w 0x2c560ee818d0de6 0x161a58bc32f06fd 0x13bc4ba4b198366 0x106c20f83c492eb))) (q (q (w 0x2c7634e849c9637 0x2c7e29585291636 0x18dc2aa86d30cb5 0x1c840618b1f0c72) (w 0xb5419d87730ee2 0x6c40d682cb0552 0x7bc0c6818f0322 0x30e06b812503e2)) (q (w 0x31a58fc0e70019 0xf143908499055a 0x1dc402d80590a5a 0xcec09486d70ee6) (w 0x2c6c34e86d88933 0x1b2a590c5290c5a 0x20c16585f10ce6 0x1a040b386f30102)))) (q (q (q (w 0x1edc2e486309647 0x14b427a84ef0dae 0xcec3b987711642 0x1b7427a880a9643) (w 0x195c32c82ab03be 0x2c844ba82d505b2 0x77406b8b230966 0x2c9613682630c4a)) (q (w 0x1b7a593c67108f9 0xb62316c5290c5a 0xf32594c12903c6 0x6cc5234b2b812e) (w 0x14cc4958638965b 0x1da43ca83469257 0x2cc615a8a6e965f 0xe145898b338d4e))) (q (q (w 0x2c363458b0c966b 0x12cc59bc6950d8d 0x165259cc52d0dba 0x77c2af85470b86) (w 0x267259dc1dd0356 0x18ac59d4b3d8556 0x1b6a59dc6250bee 0x2cea558c6311562)) (q (w 0x236c0d988930d1e 0x2cee16c88910c4a 0x2cfe31b86d70a61 0x11525a0c27506f5) (w 0x17fc24c4b438a56 0x18e431b85cb0b92 0x30e19e80c31686 0x2c6c34e89b30939))))) (q (q (q (q (w 0x126610887730e8e 0x196a4d9c1251685 0x18cc39086d30f82 0x6cc0d882d101b2) (w 0x7bc0948019044a 0x14a424c89b303e2 0x1b4e19d833d0a56 0xedc10c81d300a5)) (q (w 0x86c02a808f0236 0x39c3b98129001a 0xf1435380d701f2 0x12ec25a86cb1646) (w 0x1b5c458852d0966 0x18dc2e285f90bfe 0x30c41086d30c72 0x604340862503ba))) (q (q (w 0x26725a2c33b067a 0x63c0c881b101b2 0x2d1e0f881ef0252 0x1a9428a84471349) (w 0x112408a80d4934b 0x39c0a482b71693 0x2af60ab8abc9697 0x2d3617a8b4510b1)) (q (w 0x2c3a5a7cb131029 0x2d145a8cb4f0d26 0x6045a6821506fe 0x2d36197868103ba) (w 0x50c25a84ef1639 0x1644e587450f76 0x49c5a380db01b2 0x107c20d833b067a)))) (q (q (q (w 0x2d2c0064745967e 0x23c5aac07d16a7 0x20845abc0bf017a 0x2cfc21184190e8a) (w 0x2c4a5acc12b00aa 0x2d64410837d042a 0x108c34081dd0e8a 0x325accb4d167e)) (q (w 0x2fc05e807d011e 0x10645a5812b00aa 0x8545a84b5b967e 0x20521bec1dd06fa) (w 0xcbc1bf8b5b05ea 0x108c1be8b3f0846 0x2d641978681167e 0x12721bec87d169a))) (q (q (w 0x2d1c58d8315062e 0x3640d881ad0e46 0x26cc09481ef01b6 0x222a5a3c52b0a52) (w 0x2440064b4d8df6 0x2d4615a82b70432 0x1a94049c0930799 0x57407386cb001a)) (q (w 0x2042f88b510596 0x2fc05e807d0106 0x2c3a5a8c681162a 0x2d32587c69305ea) (w 0x14a446f437d86fa 0x35c57882ca96b3 0x1edc3fa85da95e3 0x634578812896b7)))))))) (q (q (q (q (q (q (q (w 0x11525aec68103e2 0x195c36e8b5f8a4e 0x2d765ae812505aa 0x2d860f8855b08a5) (w 0x49a5b1c12508a9 0x1643914b6581b2 0x2d9e5b2812b00b6 0x14c425d84f50789)) (q (w 0x2d9c5b4cb1b0a66 0xb525b6c97516d7 0x2d745b64b6f855a 0x36c0c7839296bb) (w 0x114c30087a30932 0x1eec0f8869f08aa 0x107c4d986dd0dbe 0x25d429585290836))) (q (q (w 0x1b74293845296e3 0x156c1e287730d3e 0x2dce11289750b92 0x2c3e4308351161d) (w 0x2d8c5b9cb7303e1 0x1dcc34f86dd0a4e 0x2c3c2e485cb078a 0x18e431b85ff0c02)) (q (w 0x2c3e340897516e2 0xacc17a811d12d9 0x154c32d496d8d26 0x2d745878b6c96eb) (w 0xdf643e837d161f 0x115a5b6c0d708ad 0x7c40c6855b15e2 0xdf45a64b778d02)))) (q (q (q (w 0x30e061874486fb 0xb40d4822b06fd 0xacc17a89df058e 0x77419780c310ba) (w 0x8ac38b4745913a 0x277c163802d0352 0x2d7442e82b305ea 0x7741be88a50e8a)) (q (w 0xb637d887d0d02 0xe4c1bec4b508a5 0x2d9c0618b6b0f52 0x2cfc20f812b00b6) (w 0x2d3a061c681168a 0xe0c1c282f51666 0x13bc2974b338302 0x7040f54b4d896a))) (q (q (w 0x1645b289ca96f3 0x106c3dd812b00b6 0x2cfc5bdcb4d083e 0x2c3c19780c31666) (w 0x30e2d9887d005a 0x2d7442e82f515ed 0x1a040ee80c30e8a 0x30e2d9887d005a)) (q (w 0x1a2c3a2c51d1611 0x20a259fc8b7161f 0x171448a8b7d966a 0x60459f8b470c72) (w 0x2c2259fc32f0d02 0x13ac5be8b7f8d16 0x2e0658d84b50a5e 0x14cc31c84b312e1))))) (q (q (q (q (w 0x2e065b38b8092e3 0x2cfe1978b3f1665 0xd061a0820f0689 0x2cfc4b884231701) (w 0x2c345be4345865e 0x2bc45a14b0d8d02 0x2cfe4d981f1031a 0x22dc2598b6316ed)) (q (w 0x18e42e289150d92 0x1dc25a1c681167e 0x6b40f0855f0b96 0xb5416c86590556) (w 0xe4c09580590e42 0x12d422a845301b6 0x2d9c20f87a91636 0x2d0e5b78b4312e2))) (q (q (w 0x2df61a8835910d1 0x108c5864b839666 0x2d0c5be8b8312e2 0x27ec3784345868a) (w 0x12cc5a1832f168e 0x17dc31c86a30d8e 0x1a0448a85c50c66 0x2c3617a89de93f7)) (q (w 0x17c411889fb10ba 0x1a8c48a86c707d6 0x30c1a2889d114a 0xb443e86810c4a) (w 0xfac2f8402d8b66 0x1bd42fb86368187 0x11521a2c32f168e 0x2ddc36581250966)))) (q (q (q (w 0xd1459f86390b8a 0x18da1a2c6a30d02 0x6ac2fb81ef1366 0x4741b282f30dea) (w 0x14741a288570566 0x60c43788730d16 0x2dd431943458d46 0x1bd416385f70552)) (q (w 0x13ac24d80d70726 0x12d4297845508a6 0x107c5b387a91636 0xaa416a832f0cda) (w 0x115406b80db058e 0xc245b38b1b096a 0x16cc0ee8123059e 0x7041d6858493f7))) (q (q (w 0x7ac3b287ad047e 0x156c2a987210e32 0x12cc22a845301b2 0x2cfe31985c50d96) (w 0x2cfc2fb851d0de9 0x106c095805b00b2 0x1a2c34086a31256 0x68c1654b43865e)) (q (w 0x8645bbc0f9168f 0x52c0478095001a 0x2d2c5c1c17902fa 0x218428e82b3023a) (w 0x24ac2118b431042 0xcbc34086a3068a 0xacc1b28b829687 0x215c28e811d1696)))))) (q (q (q (q (q (w 0x108c5a18379102e 0xd1434086a31256 0x1e1425a852e9687 0xd1c37a879509d6) (w 0x2cfc18685f70486 0xde41bd868d06ca 0x2d0c44e886f10ba 0x27ec095805b00b2)) (q (w 0xd14495841b083e 0xb434086cf0d46 0x2d721a2c5b310fa 0x156c22b49fb968a) (w 0x7bc09289b30c72 0x1640e049b383d6 0x17241e28b730ece 0x18e427a85f90c02))) (q (q (w 0x25d45b88b391562 0x26cc0d582f3065e 0x215c34982b3023a 0x21bc439887b13f6) (w 0x2c1a4d9c6810306 0x2c6c25a845501ae 0x48c167830916ce 0x148c388868103ba)) (q (w 0x2dec4b849fb8c4a 0xb2c2598a209563 0x2c1e3408ab71296 0x1a4c08e824705e5) (w 0xcbc5a88b07114a 0x20a443483790566 0x4ac02a8ab110f6 0x25c420c842313f6)))) (q (q (q (w 0x148c1a287111366 0x21f42d9862503ba 0x1a9c363402d805a 0x25c65a68b68868b) (w 0x2c024d9c08f02f9 0x8cc46649fb8976 0x1b2c0b384671646 0x233634084e501fa)) (q (w 0x110431281dd0ce6 0x59c37982ca9563 0x2c1e34084e501fa 0x2c8a558c1dd1562) (w 0x2c1a591c4e501fa 0x2072466c8cd0ce6 0xd645bf4b079646 0x2c1a591c6fb0a3a))) (q (q (w 0x8ac0d44b079562 0x157c0c88390967f 0x11044664b438aba 0xb6558802c919b) (w 0xf9c16580310741 0x1b1c36484670ce6 0x110434084e501fa 0x2d1627586dc9563)) (q (w 0xcd4095871b0ed9 0x2d461138b108e37 0x16225aec4e50d95 0x21fa5b4c5490366) (w 0x13ac46f402d805a 0x3f423148df88ee 0x2dce34084e516e3 0x18b25bdc3eb0d8d))))) (q (q (q (q (w 0x1b625c1c52b1642 0xf142ff8631156a 0x12cc25d84b50a4e 0x2e0c19d8b210ee6) (w 0x2c8632b82d2956b 0x17fc34f84bb1269 0x25d436f86dd0a5a 0x2b045928454970b)) (q (w 0x2e0c55a8b850a4e 0x189413682630d02 0xcec24c4b838b66 0x1266295862d0a52) (w 0xf142ed85ff0c61 0x18b63fb84bb096a 0x114a5c3c1b105ad 0x1b5c3db863107b2))) (q (q (w 0x18b429684ef09ea 0x18b619d87730ee2 0xb5406d81b11679 0x2ca65b78b2905b2) (w 0x1ac45c184990c5a 0x18b62d9826d04c6 0x18c25c1c6fb1611 0xd6459a4b898b8a)) (q (w 0x222c4358ac10df6 0xe125c5c2750c4a 0x2e3e37d8b8d86b2 0x26ca316c62d1715) (w 0x20405a49b38236 0xbd41764b8b811e 0x2e4e4b688589723 0x25b44304b9590d6)))) (q (q (q (w 0x9d45ca4b9790e6 0xbd438b462d8c5a 0x2c945af8b848e2f 0x98c3408499156a) (w 0x2e3c452449984da 0x1c5c42e8499156b 0x18b444e886f103a 0x9d413b825d0b66)) (q (w 0x11e224cc87d005a 0x2d345b5462d8922 0x12cc47a888a964b 0x2e025afc6810a66) (w 0x9dc44586fb06b2 0x18c25afcb2516be 0x2d7c4354b6b87fe 0x126443e802d04ea))) (q (q (w 0x9745928ab496bf 0xb45af827510de 0x4a224cc49910fa 0x64416b82ad01be) (w 0x2c1a55ac73b03da 0xb413b862503ba 0x12f44da402d8932 0x216c43389bb0933)) (q (w 0x9b41318b28960f 0x2d7e2e3855c964b 0x2c9444b8b3b1225 0xe1417a832f160e) (w 0x1b3c385825d070e 0x14ca583c5230c4a 0x171c24c4b25897a 0x2c1c43c887310da))))))) (q (q (q (q (q (q (w 0x1e24195449984ea 0xc445c0c71f160f 0x12f45c2c6c10d72 0x219c4308b8f8b8e) (w 0x2e565be837f05ea 0x1a6418887731635 0x2e6636086b90a66 0xe1c1bf83530e15)) (q (w 0x171c25e8afe9737 0x2e6e17a8b9a973b 0x9d4131826d1729 0x216a5cac02d04ba) (w 0x18942918b951736 0x2e56016849904ba 0x2e6e35c865705ad 0x6c406d80d91395))) (q (q (w 0x1a6c16b84550eda 0xc345c04b9f8cae 0x2ca45cf86bd1743 0x68c1f58234973f) (w 0x8641e680f902ce 0x5340a5800d16aa 0x5e40478097012a 0x2e7a5d1cb4b02fa)) (q (w 0x98c13a8889097a 0x2ad43b64ba584da 0xc445d3c1e703be 0x2ea636086b915fe) (w 0x1bd434a8ba114b9 0x14ac31885f71676 0x16cc28e83591752 0x171c136826304ea)))) (q (q (q (w 0x157a5d0c68b1122 0x2e9e32a869b174e 0x18c459d83ff1605 0x9b413185b30a62) (w 0x4b400d89ca9607 0x77c0f181b10ac6 0xaac1868b6f05a6 0x106c58d87bb0ee6)) (q (w 0x12dc5d38a5d1606 0x171c5d08b99097e 0x2e9444b88911132 0x9b413185b3172a) (w 0x21b224cc02d0932 0x126443c8873171e 0xb413a826304da 0xc443c18b068933))) (q (q (w 0x1ae420d841f0d32 0x171c0c786390d82 0x196a581c4bd173a 0x1dc43e08b3b8556) (w 0x18042ff84ef0f6e 0x2e5c31b852d0bf2 0x1b4c5ac4b8f86d6 0x1ae42e685cf171e)) (q (w 0x2c0c5cb84bd0d2e 0x2d2369c36b0b66 0x57c16581690046 0x46c0068b5501f2) (w 0x2c4c32f86731746 0x1a2c5a58a170dea 0x1e5a5aac3590a3a 0xc345acc3430422))))) (q (q (q (q (w 0x18cc31289d2971f 0x1b4c45b8b550bee 0x6044448b031042 0x219a369c36b0b66) (w 0xaac3b84b5592da 0x154c0f5865b035a 0x16422987210ab6 0x2c6c5b0849b00b6)) (q (w 0x2e562e5852f0a66 0xf1431b83ff0a61 0x2c541654b979636 0x1bd4589865f0ce6) (w 0xd6441385f7142e 0x1064211863301ae 0x14cc5ca845509d6 0x1a2c5cb84b50a5e))) (q (q (w 0x2d945b389711186 0x25c645a89fb16aa 0x115422980db0725 0x107c5818b670f52) (w 0x1b4c4b884bd0a66 0xdac2d98499005a 0x1a644d08b428da7 0x1b4c43e49718caa)) (q (w 0x1f40d180328da7 0x3410c80d70712 0x2540a5845508a6 0x1540be8179011e) (w 0x209c0958b4b023a 0x14bc29984eb0846 0x15240e049a190ce 0x172c0c781eb0abe)))) (q (q (q (w 0x4ac19680590416 0x12d45cb87670f26 0x2c2a4d0c9fb1342 0x147425a86f1172a) (w 0x2d945b388c3172e 0xcbc18689a1066e 0x60c1bd837913f6 0x21ca4d0c8b510f2)) (q (w 0x2e62585c1831606 0x63c31983790486 0x12f45ce85c71606 0x3406b8ac6962b) (w 0x23c22a8453156e 0x2e8c0be80ad0496 0x4ac5a5811d00aa 0x13ac31281dd10c2))) (q (q (w 0x14cc21188210a5e 0x2b64398379065e 0xca40568b650e35 0x21cc1bd8379064e) (w 0x268425e8b0b162a 0x2e6425b8b96815b 0xca420f82430ee6 0xde431c8633064e)) (q (w 0x21b42e3818306f6 0x1c4c05688971122 0x189429184990da6 0xe82056c5b3005a) (w 0x119c24cc3e90056 0x1b4e34380fd02ce 0x2e14259871b8882 0x9d4131826d0b8e)))))) (q (q (q (q (q (w 0x1a6447d49a19112 0x220a55bc8e90d7a 0x2686056802d1342 0x7c42b1805b0721) (w 0x1dcc18688ca958f 0xde41954b0b8c1a 0x63c585820f0486 0x1fec5a18549158e)) (q (w 0x1e0c3c287930f3e 0x12dc2958525172e 0x107c4b88a5d0d72 0x171c31c86330836) (w 0x2c2e28d847892e3 0x1bd25aac69b0d79 0x25c44414b958d16 0x2b422789a11112))) (q (q (w 0x1b4a056c5b3005a 0x1bcc16589a18cf2 0x223434380fd02ce 0x9b45c284b3097a) (w 0x171c0ee827504c6 0x60c5814b97913a 0x228c5cb8971162a 0xb42d980ad113a)) (q (w 0x1ddc19d8768805b 0x2b6110827f1652 0x25c611d823d0db5 0x2c0e11d823d0dbd) (w 0x2bba58ac6fb1229 0x2d9c3e64b978d2a 0xd345bf4b998852 0x2e863828b150bca)))) (q (q (q (w 0xfdc1c589d51731 0x2e8e3c287c49733 0xb0c16582b30611 0x2ea602c812a974b) (w 0x2ca25d5c6ff1719 0x2374445821b12e2 0x2164197835911e2 0x2064382896d166a)) (q (w 0x1dda594c181110e 0x2eb613f85d90fd2 0x21aa5d7c22107aa 0x2ca644481831652) (w 0x2ec63c187ef0bb1 0x114a5d9c22107aa 0x2ca429785331732 0x16c0f64b29805a))) (q (q (w 0x2ed647883849733 0x233444a4bb78bca 0x341d983cc919b 0x19c427381a311be) (w 0x1b1436482350cce 0x23c444c85e50102 0x216c248832f06b2 0x1c1455883851036)) (q (w 0x23345a5896d134a 0x77429181230d02 0x1b4a466c18104ba 0x2334436844109ca) (w 0x8845d848cd8306 0x8e4590897091bf 0x182436c4b218476 0x87440586550a92))))) (q (q (q (q (w 0x1ddc3fd827f041a 0x1c7c3ba4bb98f0a 0x158a5dec27f1777 0x23344444bbf8036) (w 0x193a466cb29005a 0x23c42f286c5172e 0x21943828385065e 0x2e8e5d18428972f)) (q (w 0x77c5de833b05a5 0x15742b18659043a 0xb4a5e0cba307a2 0x15742b1865903be) (w 0x2c845d78bc09787 0xdac20c825d172e 0x17625e0c68112da 0x1c8c3d445d98442))) (q (q (w 0xb1a5e2c01b0722 0x37a5e3c2b305ea 0x299a5e4c7150e6e 0x1bdc4cc4a6786c2) (w 0x2f361b28b089797 0x2f3e09581e305ad 0x2f3a5e8c01b0259 0x17645a18bd38cb2)) (q (w 0x10a43e287a10fd2 0x2e5e3408b9697ab 0x2f025ebc3f71745 0x2f064ea84ef07ee) (w 0x2f664348ba110c9 0x2f6e34084eb12da 0x2f525eec18d13ed 0x1c145bf4bdf87ee)))) (q (q (q (w 0x2f0c443888b065e 0x2f6c5ef83d107aa 0x2e844454bdb89d6 0x2f045ed80a11582) (w 0x1a0429784eb0a66 0x1a941d883cc9743 0x151c2a4867b110a 0x1a4c159855d0902)) (q (w 0x110408e83cf07a2 0x21f45d188591766 0xfdc275802d0d02 0xf445e1454789de) (w 0x21ac5d18bb3066e 0x13bc1fb802d0a8e 0x2ece139886a8a8f 0xacc33d860f0a9d))) (q (q (w 0x1a8c34586f71332 0x21f444588590882 0x2dfa5e0c681110e 0xb45e04bdb8dee) (w 0x2f065d9854709d6 0xf54377832f1785 0x1bdc351868b07a2 0x2f04443888b17aa)) (q (w 0xb45d08bb30a8e 0x14bc1fb84eb1652 0x1b6a2a3c8cd0a66 0xd4c1c048cd8c12) (w 0x1622594c6ff05ea 0x45c0064ba18cb2 0x151c4444bc1823e 0x9fc3be83c48a8f))))))))) (q (q (q (q (q (q (q (q (w 0x1ae44b8821f0ba6 0x1a5c47484ef09ea 0x21a45d588649787 0x2f565be837f05ea) (w 0xb625efc18310d6 0x2e7c5f0c23b0472 0x8ec5c24b9f8442 0x1b0435c821f11ba)) (q (w 0x9745e18bdf173e 0x196a5cfc1810306 0xc3c16a4be3861e 0x2f961108b8f177a) (w 0x77c5f3c23b05a5 0x2bfc10f8657174e 0x1af25d3c6c10d72 0x8845de869b17ca))) (q (q (w 0x2f7c5d38be117cb 0x60c0c08b9f1786 0x2f5c2994b9f84ba 0x1a5c35c85d309de) (w 0x152432d4ba793aa 0x2e9e0168ba69787 0x1f2c35c85d30851 0x9fc5de877b0d36)) (q (w 0x2f5e10f86c08ef7 0x1f242144be98baa 0x2ade55b832b0f1e 0x10a25f5c38b08a5) (w 0x2d525f6c7710f96 0x2fa43bd4b55864e 0x2ada3bdc53307ee 0x1ae255bc53307ee)))) (q (q (q (w 0x2fbe2e983d113d6 0x2fa43bd820f156d 0x1dee5cf853317de 0x14cc5f783f717d9) (w 0x29242144ab796aa 0x1dec12f8ab69493 0x22623bdcb9f17d2 0x221a55bc8951756)) (q (w 0x2ecc5f6c88b1756 0xb45cf8ba70ef6 0x2ef23bdc54704ba 0x23a44658b03061a) (w 0x2e9e28e887a973f 0x2e125d9c18d1749 0x60c5f08be917ca 0x6045cf8bdf0302))) (q (q (w 0x2fa43bd852f0306 0x151e12e802d0a8e 0x1dee11e8239148d 0x4b25cfc60f1175) (w 0x157a5f2c05b01b6 0xbd41614be98a92 0x2fce1ff858497e3 0x16c5e84bf587f6)) (q (w 0x2fde0f3812a97a3 0x1bba5fcc681178d 0x1a8c1b2868b0a3a 0x2fee43c887b10ae) (w 0x2adc1ac8ab11185 0x25744364ab1870a 0x2ac6558887910f6 0x79c32c8baf0abd))))) (q (q (q (q (w 0x2ade0958bcf17c2 0x230a5fec3d10721 0xcbc1694bff8a3a 0x300e18b83429803) (w 0x1572602c60f0ca1 0x6445df4c078a92 0x1c545fb8b98977f 0x1a041654b998fde)) (q (w 0x30261598bf110f2 0x302e17a868113bd 0x302609680d71811 0x30361e183c10851) (w 0x127c1f585190799 0x1a0447a891517b2 0x303e433885710d2 0x219c42b870510c9))) (q (q (w 0x6340f38c089823 0xf5c1ed85629813 0x305606c84c69827 0x1eec3c389cb0fa6) (w 0x83419f86da982f 0x200c4b8827f0c12 0x1edc32a87970efa 0x2fa42af8787078a)) (q (w 0x149c6048c1311be 0x149c4ea84f5092a 0xfc06c87148efb 0xf0c20183fd098e) (w 0x196c2a48609077e 0x1b6418987e70252 0x1dd434f87d10dba 0x64413f8bbd0eee)))) (q (q (q (w 0x2c0c10e81e703be 0x100e1108bac807f 0x1f46349811d05e5 0x31c38c47e78566) (w 0x9fc5de8777062a 0x31c25a81468eef 0x1d0c3d087190722 0x1ddc106833f0f2a)) (q (w 0x7b402d8059024a 0x1b7419787e70356 0x157c2b186590caa 0x60401f8c130806) (w 0x2ff201fcb03005a 0x2ee43fd84b50f42 0x2f4436c83f90c12 0x2fa42af85630caa))) (q (q (w 0xf4c5818baf17ee 0x1a045d2433f8a62 0xcfe4ea833e8e87 0x151c608877d007e) (w 0x2f4c2af4777805a 0x13d45fb8c1311be 0x15723f3c527092a 0x2ad432c8451015a)) (q (w 0x77c0f3812905ae 0x2b610e827f0ef2 0x18243fd87a10721 0x1f4c3d283908ef3) (w 0x1de41e187a5898e 0x78c0948bbf08a2 0x196432a86d905ae 0x100c5f4855f0ac6)))))) (q (q (q (q (q (w 0x2c840c080ad1826 0x2d0c228855c815b 0x14c44ea8ab68ef3 0xb43bb87e7015a) (w 0xcbc59947778a8e 0x219c42b86811672 0x1ddc01680ad007e 0xfe2a385270a56)) (q (w 0x2194056cbb70d91 0x9743be886710ae 0x1b1a295c7e70966 0x1df634082cb0ce6) (w 0x151c016852b067d 0x237a01fc03f0eee 0x35c5d2433f87b6 0x48c0c681e7025a))) (q (q (w 0x14ae0c1836b03ba 0x1fec46647778d02 0x195449a87850666 0x1f9e609855f17d2) (w 0x125427a833f0eee 0x9a412f8547005a 0x1dcc3fb4777807e 0x12d406f48cd8bb2)) (q (w 0xcfc199897481bf 0x1954501433f919a 0xcfe19f855f17d2 0xccc32a88cd0abd) (w 0xcfc1fc86df0db2 0x1ddc298852b07a6 0x60c2a3802d0d02 0xfe01f826904be)))) (q (q (q (w 0xcfe199869f0db9 0x21da01fc03f1111 0x2302295c6f70df6 0x14ae295887b0e0a) (w 0x2f123bbc49511f5 0xaac16b48cd88a2 0x77c501cbe1177a 0x9745ef8181043a)) (q (w 0x21e437f88c2956b 0x4a2295c52b117e 0x114432c82d703c6 0x304c20185630abe) (w 0x2f7c55a8ab117c2 0x14ac2a3825d0302 0x2fea201c02d007e 0x2ac62958c0f12da))) (q (q (w 0x157255ac95b10f5 0x183c3784ab787b6 0x22fc46188bb17fe 0x2cce34388969643) (w 0x15823d2c4510f49 0x49c32c82ad119a 0x23366098ba9179e 0xfc2018bf71562)) (q (w 0x1e12201c02d0a8e 0x10a43e2873901be 0x1ce6220846681bf 0x2ac6201818317ed) (w 0x158a3bbcc130eed 0x1e843f483910bb2 0x37c21480d90f8a 0x49c60987770a62))))) (q (q (q (q (w 0x305206fc12b00b6 0x17643fa8b990faa 0x37c1e187a50ac6 0x4ac093805b03c6) (w 0x221a06fcc131752 0x147444547778dee 0x60c13980de9673 0xfc2a3802d1562)) (q (w 0x1bdc3a2403f8806 0x155432d40df8d16 0xdfc17a88588807 0x149c465832f10d6) (w 0xfe436c455584ba 0x1aea3a2c4f50a62 0x232a558c5d5043e 0x149c2aa8bbd0676))) (q (q (w 0x155634b89710302 0x1e0c3ba89d504fd 0x12dc25f85550e8a 0x9fe34b8ab112e2) (w 0x1adc2aac33306ed 0x1d145fb87e7126a 0x12dc25f827f0306 0x9fe34b8ab112e2)) (q (w 0x9740c08a0317bd 0x1dd60ef821d04fe 0x1aea201c6b30805 0x147443447e793d6) (w 0x2ac61598b909407 0x1dd60f387750255 0x1bd424085911125 0x2e9432f86630d0e)))) (q (q (q (w 0x222c42c82b305e6 0x1dd40c1812a9687 0x2bec5a1477583ce 0x22125a1c88b0d16) (w 0xc40064b9183aa 0x2d0c07c800c9733 0xddc19782f31722 0x2164159836b064e)) (q (w 0x158a5a1c88b0d16 0xd1c1c883770d6e 0x1da438f87950f3e 0x106452082f2975b) (w 0xacc46088bd0e1e 0x280c28e85310d26 0x1ac42918b4309d6 0xc9c1bb832f06d6))) (q (q (w 0x1a6c08e86bb0b8a 0x12f425f8bad064e 0x1a6c5e14a418966 0x31442c8bad1482) (w 0x49c02d8bc90182 0xb40ee81230256 0x60c5d484bd097e 0x60c12f8269119a)) (q (w 0xfc3ba827f04ba 0x21aa3bac02d0a8e 0x9fc3ba825d17da 0x220c0168547007e) (w 0x9fe075800c807f 0x7b22a3c5e50351 0x8845eb47758032 0x1e543a28346919b))))))) (q (q (q (q (q (q (w 0x1242520c9350ed2 0x19c45d288e501fa 0x183c3894b438cbe 0x2d0c5d6c6ef0dea) (w 0xacc1798b9103b2 0x2abc445868b10b2 0x2ebe27588fb07f6 0x7645a1860f0de9)) (q (w 0x216415982f31722 0x2e925a1c68b0a3a 0x22643438b9181fa 0x22545578b42976f) (w 0x14c43438ba307ea 0x6345db8baf174a 0xce411f81eb023a 0x35c42c8a41046e))) (q (q (w 0x48c095812700ba 0xcbc1b581dd0a46 0xca43588379061a 0x12fc25b86b506f6) (w 0xc3458846b586f6 0x1ea2520c37906f6 0x2fa456381c10ece 0x89c0f58c131752)) (q (w 0x29061bd8a41031e 0x2e8e0c8805b03e1 0x2ebe24a8c0d0a61 0xefc1e984ff0a61) (w 0x1f243ea8baf098e 0x1e243c787910fb2 0x7bc02e84c7865a 0xc341058339047e)))) (q (q (q (w 0x1ad4520837b06f2 0x1f560f082d68d6b 0x1e7c3908ac7055a 0xca45d1871f0ee2) (w 0x1e92520c4bf0d6e 0x1e8409387c5175e 0x89c2b18c13158e 0x29042638ba3031e)) (q (w 0x4ac19a833700ba 0xde418686b51752 0x114409344c786f6 0xcb40c782270ac6) (w 0x2d945d480050f1e 0xc345d184c7097a 0xfc016837b06f2 0x1ad63408b32898f))) (q (q (w 0x21f23d2c6931561 0x2cdc3a2471b8e36 0x221c44587050f76 0x1c6a520c88911ea) (w 0x14ac55a4ac78966 0x35c5d94ab590f2 0x49a599c12d03e2 0x195436585c50ef2)) (q (w 0x1eec3cf87450d2a 0x1a044e58715156a 0x1de65d484b310f2 0x2d945d489cb1481) (w 0x1a044444a4197ca 0x2f945b287791482 0x2b1c25e84bb096a 0x131e259802d098e))))) (q (q (q (q (w 0x119a3bcc18310d5 0x2ad62208a4181fa 0x2b259bcafb1749 0x221c40c8705053e) (w 0x12f43bc80ad9112 0x12cc2638181158e 0x48c59944c7805a 0x6342b14ac783ba)) (q (w 0x3644e587c69667 0x16402e84550852 0x2d961e884528f8f 0xfdc5f287c70255) (w 0xb4299852f16ca 0x2ebe38d87c7898e 0x1b72052c08d0149 0x2d845c24bb989ea))) (q (q (w 0x63c0f78b93035a 0x60c5b0cb6303e2 0x1c6c3bc8181015a 0x131c01f802d175e) (w 0x216408e8b42815b 0x7ac0c68bb7110e 0xce419a823f148e 0xcbc3b482370486)) (q (w 0xdec1bc8b550652 0x21ac0ee85230246 0x2fbc21487c5007e 0x131c299852f07ee) (w 0x1c6e095805d005a 0x29265fe83d11491 0x7ac2b1823f16a1 0xce45884b43861a)))) (q (q (q (w 0x1f643e48c0d09fe 0x63c19687890f1e 0x292418683f71686 0xdec1bc8ac700ba) (w 0x14cc29783f71746 0xfc016886b0d6a 0x13fa38dc71b098e 0x1f2647486bd0d32)) (q (w 0x83c1868b6f0381 0x17542a4832b0e32 0x2e8c0f58aff0ac2 0x2d3c5ea4ac78f16) (w 0xc343c284ef05b2 0x63c0f0832b0616 0x17402c836b158e 0x1f643e4896d0f16))) (q (q (w 0x10a43e287c30ebe 0xfdc5d1805d1492 0x4ac2998bef0a5e 0x222c5bf8b208ebf) (w 0xb5432d832f0a92 0x49c29580c5181e 0x1c643c284ef0936 0xfdc21487c509d6)) (q (w 0x158c32c87d48f93 0x1643e483d50aba 0x2e8c1fb805d1492 0x2f6414f8b968f93) (w 0x1f244338865102a 0x1ad41b584eb0832 0x1b6a35ac96d00ba 0x1ad409547c98d3e)))))) (q (q (q (q (q (w 0x1c6c299852f0ebe 0x1ad6263803f005a 0x245238dc6151331 0x1ad23afc6810bca) (w 0xa2c10c46b58f8e 0x1de63bc86b48f8f 0x10bc0bb815b0175 0x46c04783cd0a36)) (q (w 0x25c21780ba8fab 0x3403e83cd0fb3 0x134414f8a498faa 0x20644438b4b09c6) (w 0x2d8443e4ac78302 0x2d2c5244b218306 0x222414f84e709a6 0x2b1c59088871032))) (q (q (w 0xec420b4a498302 0x146c04b842f0c22 0x1ad45248778958f 0xfc01684c7015a) (w 0xfe08d800c805b 0x1a04056c6f711f9 0xb60168882898f 0xd6456682950709)) (q (w 0x1fd42eb46b58dfe 0x201430447798f6e 0x2c86194899c9493 0xb25a1c4bd0a5d) (w 0x1a6435e402d8ff2 0xb6016887e96a3 0x1dc22aac3270aa9 0xde25b0c25f04d2)))) (q (q (q (w 0x7442ca4b638672 0x1bdc3af4b978c26 0x2ca414a8acc9747 0x2ca637f868d06a6) (w 0x2f1a5d7c51f0799 0xcf45c04bb781fa 0x19bc37a4bc58676 0x1d7c1b186ee979f)) (q (w 0x12025e8c6a30dee 0xd6c10c4bd38882 0x2f5e35386ca97ab 0x2b324cbc99705a9) (w 0x2aea5ecc6ff069a 0x1bfc14a8289069a 0x2ede3438bb69577 0x16225efc29f0709))) (q (q (w 0x15242d28b2d07fa 0x1ed41d64bed8366 0x2fde03e80ba97df 0x118c23283e50741) (w 0x302600480eb17fb 0x1ae2606c6a70d89 0x2b7a607c4530ab2 0x1d7c5bf899904ae)) (q (w 0x3046309859a8ebf 0x3056375866f0b25 0x1eda60cc3671599 0x1eea60dc4f509de) (w 0x13fa60ec4f509de 0x146c1e64c1f892a 0x2da2611c5151843 0x4744854b698b4a))))) (q (q (q (q (w 0x309e2e38638984b 0x862210c4210a65 0xb22144c2950512 0x19d42cc4c298ce6) (w 0x12f44334c2b8902 0x30be25e8452985b 0x30c616586f302bd 0xdea619c6990d71)) (q (w 0xcdc4cb4c358652 0x2bd657a82c6932f 0x266461bc2570c41 0x11240064b7f96fe) (w 0x30961598c249873 0x59a4e0c6151381 0x25405d4c3b8106 0xd9c3764c3d8516))) (q (q (w 0x3f41634c3f8c2e 0x310e04780b49883 0x1b1457a85470589 0x188a2a3c6670cda) (w 0xbdc4304c458812 0x2f841bc4c47909a 0x312e07e82ca9893 0x862626c77b06f1)) (q (w 0x285c627c291050a 0xf9c1d04c518c9a 0x2fd65fa853098a7 0xeb2628c60f18a1) (w 0x1e9c3fa4c55807a 0x31662eb8c578726 0x316e22a82270036 0x31761fc83f50b09)))) (q (q (q (w 0x16e46284bf597ea 0x317e0c682c898a3 0x11da137c26f06f5 0x8940c94c618a26) (w 0xe3c06d845898c7 0x1bd42fb858698cb 0x319e35e86950caa 0xf32634c40f0779)) (q (w 0x31b626a8c6b8992 0x13c20684750775 0x1c7c3f785d688eb 0x31c619b837698df) (w 0x5e40bb8255013d 0x18ca04fc3cb0a0a 0x28fc1a642558b8e 0x1a041664a3f8e02))) (q (q (w 0x1182639c707059b 0xd4c1c14c7589ae 0x31e60a4800c98ef 0x31da54ac6911529) (w 0x183c55d4c778e02 0x1141de4c7b8d12 0x29fe0218a7e98fb 0x50263fc5df0add)) (q (w 0x18c0064c8180d2 0x321621185329907 0xa8a643c0690019 0xd341c14c89849a) (w 0x291a56dcadb1917 0x151c5824c8d8372 0x4ec02081408a8f 0x11d623a8a88960b)))))))) (q (q (q (q (q (q (q (w 0x15c2544c697181d 0x1e7c1c94a8d951a 0x20405f4c0f8e2a 0x32462f586ca991f) (w 0xb1a649c5a71545 0x6942b64c958d0e 0x15342b64c978bc2 0x3b403481369933)) (q (w 0x2a6612b8a989937 0x44c64ec1190019 0x328602681d8993f 0x1bc43778a991385) (w 0x2c4c1bf4ca386c6 0x329e0c68afe994b 0x5f2654c4831285 0x32b61748cab8092))) (q (q (w 0x157a657c0f912d1 0x2c7a658c5490b42 0x5b40b04b1f81f2 0xca4466837a9967) (w 0x2dbc0dc8b3c996b 0x115259ec2d905aa 0xcbc4894cb7892a 0xc044914cb98bee)) (q (w 0x32f618e894e9977 0x118a65fc3870706 0x2e62660c45f005e 0x330e16182c7056e) (w 0x119a662c183024d 0x332607e8cc79986 0x5f24e3c9c70db5 0x23da665c6f104b2)))) (q (q (q (w 0x69c16548f78912 0x333e04e817c999b 0xc14668c19f0585 0x1a2430786ea99a7) (w 0x335e1888b3a99ab 0x239e220848511cd 0x28a266cc4190a79 0x1a246284a298a0e)) (q (w 0x336e28686f098a3 0x1a3c23e4cdd8c2a 0x32fe65f82c299bf 0x33860cf83010585) (w 0x333a671c56908cd 0x14443784ccf8a1e 0x185428f86f099cb 0x2d7633f8b5c99cf))) (q (q (w 0x33a62f5867d1229 0x2b0a675c6a312f9 0x17a43654ced8cfe 0x59c00f813899df) (w 0x1a8c61f4cf181da 0x11ec206847c987f 0x33d60c1852e99e7 0x119267bc51f0ddd)) (q (w 0xde267cc46307ca 0x1a5c48c4cfb84e6 0x33f626a84609233 0x33fe23b804f08f5) (w 0x46c680c3b308f1 0x74c20986229a07 0x1202682c5990b26 0x17742b64d078236))))) (q (q (q (q (w 0x342e083817c9a13 0x30de3758c370ddd 0xb62686c4f31231 0xecc2404d0f8356) (w 0x19fc0788a1c9a23 0xdfa50ec441090a 0x19c44a84d1391e2 0x345618182cc92a3)) (q (w 0x5f21abc3570179 0x19c467f4d178136 0x2a443644d198cce 0x346e2fc89129523) (w 0x3476342819f0591 0x35268fc05d0259 0x41407182b70892 0x348e22284629a43))) (q (q (w 0x3402606c5dd1819 0x8cc2f94d01821e 0x349e2a685709a4b 0x29ea4bcc50112f1) (w 0xcdc1ba4a7b8cfa 0x140c35484b09a53 0x34b667f800c9a57 0x33fa4e2c3291389)) (q (w 0x9d431b4d2f888e 0x10d404180be9a63 0x34d63518a7a9a67 0x30fa69bc73b0f19) (w 0x1bdc3af4c3f8dee 0x16fe0ee85be8ebf 0x11da69cc6150ca1 0x3bc0b14d3b877a)))) (q (q (q (w 0x3dc24289429a7b 0x34fe223847a9287 0x11ea6a0c1851019 0xbca6a1c4470a2a) (w 0x1c0c4974d4586ca 0x352634982f29a8f 0x1a8c2ee86f70d85 0x1a3450446c38cfa)) (q (w 0x135c33f845e9413 0x35360e582ee9a97 0x4f6012802f0279 0x1b2a511c6931445) (w 0x1a141644d4f8966 0x38c1644d518566 0x1c6a6a9c685033e 0xc5c1ba471b8a1a))) (q (q (w 0x35163468d449aab 0x35426abc2f7058d 0x27026acc2f7033e 0x270637e83c70856) (w 0x8644e1835f1661 0x356e14b828b1663 0x11e423d83b71871 0xad41624c398d1e)) (q (w 0xa044904d5d833e 0x357e34882ea9243 0xf126b0c6890b25 0x26aa6b1c3db092a) (w 0xcf449a49ab8d22 0x15344004d658676 0x35a63808ae89acf 0x1c925ebcbd70431)))))) (q (q (q (q (q (w 0x25e26b5c44501d6 0x31824bcc4cb088e 0x4ea630c68b088e 0x121c23c4d6d8916) (w 0x17b42b94d6f8222 0x359e2db8d668bdb 0xf6c201822518dd 0x1b026b8c6bd0d76)) (q (w 0x10543104d73844a 0x1c041c1425984b2 0xbf617e8c769aeb 0x31de16b803d08e1) (w 0x19326bbc4f308dd 0x1a6432d4d7987ba 0x35f608f89389af7 0x25124b3c2f712cd))) (q (q (w 0x198c06a4927924e 0x70c1b082e8928b 0x1bd4275846e9aff 0x294e0e88a529b03) (w 0x2b826c1cd4f08a5 0x135c4a14d858566 0x19e41644d878d02 0x136c2f886c49b13)) (q (w 0x36360d2871c9b17 0x280630786891401 0x9e421181851255 0x364619b88d49b1f) (w 0x364e2fb84eb0de1 0x12026cac3e7073d 0x1b626cbc6f50ce2 0x11526ccc69709e6)))) (q (q (q (w 0x175c35d4d9b897a 0x367e34486ee9b3b 0x3572608c1c71821 0x36861808d5d8d0a) (w 0x16546d1c40f0775 0x43403381369b4b 0x36a62fb86309b4f 0x17c26d2cda51001)) (q (w 0xeba6d5c3ef0466 0x101c2a24dad8f5a 0x33d62798cf49b5f 0x36c6048836102f9) (w 0x29ba529c69114a5 0x60c1bd4db38572 0x36de085813a9b6b 0xe7a557c5a3155d))) (q (q (w 0x17943644db98062 0x2a4626d8a909b77 0x110433f84831585 0x118434184989587) (w 0x19ea24cc46302ce 0x34926dec14d0d5e 0x1bec6744d2587de 0x280637b8a0099d3)) (q (w 0x2ad24a1c6871285 0x168c5234ab58d0e 0xa7e14f8baa9b7f 0x30324f3c68513cd) (w 0x1a4c6be4c0d8cfa 0x34d637b8d349afb 0x30426a9c3051aa5 0xbfc6d34c118b72))))) (q (q (q (q (w 0x133e26787ec9b4f 0x2fa23f6c5a112fd 0x1a1c604497f8b46 0x2fae2608bea9813) (w 0x2f424dcc2f51371 0x1a1c6204bd18d1a 0x2dfe3458b7e9883 0x2b6a2a3c65d0a8d)) (q (w 0x1a1c6634adb8dfe 0x33263438cc8998f 0x30d25afc5ad16bd 0x1a346514dc184e2) (w 0x2eb63448bac9947 0x1d603a800700ed 0x1de1528213054d 0xa9621f83c70879))) (q (q (w 0xa9e2cb86690b35 0x2cb221ec2b71aa5 0x1114604443f8b4a 0x166e1e98b648b2f) (w 0x1d7a596c4c116c9 0x16c4458475f8d16 0x12ec1e24b658b56 0x137c4974c09896a)) (q (w 0x1df43388ce29aa7 0x3f427286c70d92 0x119c0188c5299c7 0x25043be86c90ce2) (w 0x370e33f84e501fa 0x20c26e2ca79108d 0x47442b4dc79486 0x36ae6d581669b93)))) (q (q (q (w 0x1dec0f54dcb8d92 0x1db42e5860a9b9b 0x1640f64dcf8ffa 0x1be44cc4dd1836a) (w 0x1a9426989409ba7 0x153e2a7867a9bab 0x1b226ebc7cb0fe9 0xf946dc4dd987ce)) (q (w 0x376e246853e9b73 0xb4a5e6c68d1799 0x161a6eec30d061e 0x8f411d89e993d2) (w 0xc42b383a09bbf 0xd44558403199f2 0x1a8c37d8d9e8acf 0x1a8c346867a9563))) (q (q (w 0x132c26d83cc9b3f 0x219c56b88c29bc3 0x7241024de3907e 0xe9c4cd4de580ce) (w 0x1e143ed84fc9bcf 0x9fe07f827e9bd3 0xf146f5c4b908a5 0xb5a6f6c723181e)) (q (w 0x27642294def855a 0x6c5904df18982 0x2c8622a84530d7a 0x3726f9c2410c19) (w 0x35b26fac7150e6e 0x8740ca4df7860a 0x37ee3a981949bf3 0x4ea640c0f31901))))))) (q (q (q (q (q (q (w 0x221a6fec10501c6 0x186c37a4dff91ae 0x65c1408d129c03 0x380e18180f70586) (w 0x862702c107026d 0x65c16382b51c06 0x1a1c07b83030586 0x268e4d18a5c9c07)) (q (w 0x167252ec1010019 0x221a51bc689146e 0x36bc29f4e078846 0x382626f86ca9b5f) (w 0x382e34585090901 0x383621884dd0a81 0x383e11c82410c6d 0x29126a5c4831a95))) (q (q (w 0x72c5384e1186b2 0x8845ad4a7185f6 0x355a709c6310c6e 0xca435e4d578566) (w 0x385e0bf826e9c2b 0x11e2518c3671461 0x11e270cc04d00a2 0x24d270dc041008a)) (q (w 0x15842af83d90b96 0x1a7427b86d89c3b 0x387e46e86da8d3b 0x24d2710c7b5075d) (w 0xf32711c4f709f2 0x2f32712c433085a 0x16dc2ca4bcd8df2 0x1c9a713c54d0396)))) (q (q (q (w 0x1d8c0de4e298e2a 0x13cc36f4e2b8eda 0x139c26983cc9c5b 0xdec1988b609c5f) (w 0xadc0064e3186ee 0x20ac488893e9c67 0x19642c3493f86d6 0x6cc71bc2d71c6b)) (q (w 0x37661f28dd89c73 0xa9a71dc23302cd 0xbe454d4e3d93c2 0x43c70d81389c7f) (w 0x288e0888a229c83 0x390e3c187cf0985 0x391661c83bd08f1 0x17fc36c83f70c61))) (q (q (w 0x392617b89de9c8f 0x392e27884ed0f75 0x26ba726c23d0c11 0x70e17488090386) (w 0x202607982f912d1 0x35324d7c3630de9 0x3fc2334d4d8d22 0x1a447134e4f8d0e)) (q (w 0x394627988ca9c4f 0x1652729c0450775 0x19e45404e558b6a 0x3dc58282c71986) (w 0x1442c94a818d0e 0x1ebc1d74cc38b2a 0xedc6834e578f76 0x396608882ee9a0f))))) (q (q (q (q (w 0x321272dc1b303dd 0x173c49a4e5d8302 0xbac65082ec9cbf 0x398602e81ee9943) (w 0x24d2731c6d705b1 0x1a243764e65892a 0x39a61d282a69ccf 0xe7a735c7231c41)) (q (w 0x1ee432d4e6d805e 0x39c636a865a9cdf 0x39ce027804b1351 0x265a73ac2f90591) (w 0x13642a0499789e6 0x352e2208d4a9cef 0x135c33f84411981 0x39ee15982ea9cf3))) (q (q (w 0x157a73ec0190325 0x4da73fc223044e 0x9c0b14e818216 0x2e844c54e8382ca) (w 0xca449a4e858366 0x38a402f4e87864e 0x3a261d584709c53 0xde2745c22306f5)) (q (w 0x1d5c3b64e8d8306 0x1a6425c86b89d1f 0x6cc5d082d29d23 0x3a4e0d982d89743) (w 0x3a5632e866d0589 0x3a5e23e8c7d0271 0x3a660d9833705b1 0x24d274dc9d70c15)))) (q (q (q (w 0x1a5c35d4e9d8bfa 0x3a8619b8d1a9d3f 0x24d2751c4b714a1 0x30e2752c5cb0b92) (w 0xef2753c10b14c2 0x180c36c404b8096 0x120c29e4ea989ea 0x2852755c4d90a16)) (q (w 0x285622282bb0226 0x1582756c0d90251 0x2aba757c191071e 0x3ace0da8eb18756) (w 0x11b275ac3330f91 0x18a448943f587ea 0xf143a8818a9d6f 0x3aee156865a9d73))) (q (q (w 0x390a75ec4c10d71 0x36c5684e43892a 0x1db40d889ca9d7f 0x3b0e13a83749d83) (w 0x3b1634c84950d71 0x14bc29884b71635 0x1a2c1ac86f49d8f 0x3b2e17b88c49d93)) (q (w 0xeea766c21f1269 0x3ec24c4ecf809e 0xca413883749da3 0x3b561c484569da7) (w 0x1e1e3c387d30989 0x11c23e9c2fb070d 0x12cc6ed4ed78072 0x31c18a81469db3)))))) (q (q (q (q (q (w 0x1d2c3918b6f055a 0x1da43b040c7878a 0xc561e98638828f 0x173435c83d30c61) (w 0x3b7608e8a729db7 0x3b720a3c147037d 0xccc3b84edd8d26 0x3ec5084edf8672)) (q (w 0x3b8e26c84609dc3 0x28d4772c6550b0d 0x6cc6f74a358bf2 0x3ba625b89349dcf) (w 0x1082775c4ed1269 0x90c2c34421897e 0x14745d64eed847e 0x3bc611386389ddf))) (q (q (w 0x120267dc18519f5 0x1640944ef3808a 0x3bde01e81ee9deb 0x11c477cc3af0072) (w 0x3bf63c287ad1df7 0x3bfe1ff83f70c6d 0x2032780ccb71dfa 0x6440f8480d82fe)) (q (w 0x1f7427e41918022 0xf5c780846e9e07 0x2f32780c45508ae 0x395c2384bcd8a22) (w 0x3c1e00e81f09e0b 0x11bc784c3fb08e1 0x3c3637c8b089e17 0x7ac0928e8b0329)))) (q (q (q (w 0x303c2294e8b83de 0x3c4674487229e1f 0x3c4e59685cd0c71 0xf141c9849508a5) (w 0x9440ec4f158f52 0x35141b2817d0092 0xc4c187837484a3 0x358c2ae4f178f02)) (q (w 0x126c3dd838b08a6 0x196c237847107f6 0x3c4439089cb1e2e 0x152474480d901b6) (w 0x29b63818a6c9ac7 0x2ade1c58ab708a5 0x3c664578bd11159 0x291c55783fd0c15))) (q (q (w 0x20142ec897f03be 0xcfa78dc77b0fee 0x180c3b883c509ee 0x17644bf81df148e) (w 0x3c4439087f71e36 0x3c6e759825f04d2 0x3c7638184df0ef9 0x2d5425c8f0b0f75)) (q (w 0x36c39089cb0ee2 0x125c32d4f1f81b2 0x1c843eb8f17098a 0xe9c5f944979e22) (w 0x1f5e78883c508de 0x78449a85d512fd 0x63c52841e1835e 0xabc0f08a4703d6))))) (q (q (q (q (w 0x37a42a486970cb6 0x3ab4237847107f6 0x7862a484b90fae 0x243a128c51104a1) (w 0x13e42368bf387fa 0x3c8e0bf80609e43 0x32dc1fd88df12fd 0x3ab4237847103ce)) (q (w 0xe3c22a83d71e36 0xabc32d4f2588ae 0xfec4bf880b0d66 0x3ab4237847103ce) (w 0x152479284b90fae 0x115c1c7845507ae 0x32dc3c34f2584be 0x217a793c46f1dfe))) (q (q (w 0x3ab424b4f199e32 0x125e22a845707ae 0x3ca652184370a89 0x7844448703092e) (w 0xf5c25986251e4a 0x11ac246838f08aa 0x115c440844f0246 0x3c9a24bceb30a92)) (q (w 0x125c443827503c2 0x115c1c7845507ae 0x4a43818f2883c3 0x220422a84b31112) (w 0x11b45f9888a892f 0x10dc29e84eb0a22 0x12cc77e81291486 0xf32792c4b907ae)))) (q (q (q (w 0x2fc282850f0106 0x206402a84370a7a 0x3c9412e82730252 0x123422a84b3092e) (w 0x2204227812308d6 0x9d4780449788ae 0x33140f08497110e 0x3c7c78d41e1908e)) (q (w 0x358c13a826904be 0x36c2a48eb3156e 0x358e0f0849781b2 0x1c8c23880591ded) (w 0x11c41fd83ae9def 0x11c41fd8ef89e03 0x36c77b87b508de 0x3c7445d4f1b81b2))) (q (q (w 0xd9437e86f09e3f 0x230c30785111e4b 0x3c7e78f8f1d10ce 0x13e4793ce4d0f91) (w 0x3c7c78c4f299dbe 0x3c06780846e9e33 0x36406d87230f6a 0x1ff4793876c9e3f)) (q (w 0x2adc32a86da9e4f 0x3cae40283c51c9a 0x1fec32c8ab70f09 0x1f2434f86090632) (w 0x3cac3a58773028a 0x63478c84f7028b 0xf41b8837303da 0x11c409584eb07f6)))))))))) (q (q (q (q (q (w 0x35c78f805908de 0x97c134862501b2 0x12e45aa43199e36 0x2d423a5c7bb0eda) (w 0x5146f44b518972 0xdc41b98b51028b 0x39ac78cc0590256 0x2fac237847107f6)) (q (w 0x189406c80db0632 0xc6678d825f04d2 0x22fc0f686811765 0x39ac13a8059007a) (w 0x48c23883fb1e36 0x36406d80d706d6 0x7846b1831908de 0x1d2c78c89ca8633))) (q (q (w 0x3c6c13a826904be 0xc645f5847107f6 0x358c23780d901b6 0x164735431983c2) (w 0x11bc238812b09e2 0x36c18c84970306 0x2cda0f0c1e101b2 0x211a18cc68109be)) (q (w 0x175435d41e183c2 0x6cc6f7899a892f 0xe3c76b8e570e97 0x115c0948cb707ae) (w 0x11bc23883fb08aa 0x1db40c7897e9337 0xcc419a83371b9e 0x3acc749843f1396)))) (q (q (q (w 0x36c1fd8e6a966f 0xdc40f74bb381b2 0x2ea40d8805905b2 0x36c06c8b371766) (w 0x11bc23883fb1336 0x358e19a8b3c966f 0x7860f08b37108d 0x131c3658b8910ed)) (q (w 0x2cde340887b0d46 0x21c442b8bcd10f5 0xc4e18987809713 0x219c43c86910acd) (w 0x8e40e045679176 0xf326e7c1ed03e2 0x3ae278cc4cd09ba 0x49c02e83fb0a4e))) (q (q (w 0x32dc3eb8ead08e2 0x3abc23781e108aa 0x29f275cc549156e 0x2f1c434885f0d46) (w 0x21e25c4c6811712 0x35d44614f1b96a2 0xba417282ea9aeb 0x35d445642e585ea)) (q (w 0x3c7e17a86bd1aeb 0x156c12e8ae7169d 0x217c35f8701070a 0x2df478f886710d2) (w 0xc3c1858b891e36 0x13dc229865b0f02 0x1c8427684950936 0x3ae406b80d90fae))))) (w 0x15247598eaf156e 0x3ebc46f03c2 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(22,1026874047126118425),(24,604185167070210948325298184340),(31,118207634620548),(37,126457663250575),(58,92369178460297),(59,1080969475564830864),(73,981896878684758151),(79,8302021206160155213958),(82,5476443726140886613743508215889926),(86,1148557009576927452),(97,1080994217999442092),(99,27203708975708464713089028),(111,1148557009375387838),(129,100615582834820),(158,7969880750134456926341),(162,5624920749386154481781761504936779049792310179106868552892434),(163,30829748429675369062522886),(200,3837377657284981858309),(225,77076031591943567811354774),(240,50778721801493153749409817),(253,1098976176955883657),(264,220455974060076),(266,1099003665954832552),(296,77077507516117049700319382),(298,4612194985665400447024),(300,131957436235919),(311,292766964148076561),(319,14295408774),(324,132504104681649),(335,140203907358865),(338,131956429430928),(339,1071984270166769830),(344,1842004137056034834),(353,12349374612),(358,1153060605781278868),(370,7121298996998347997332),(372,855785096552431766),(376,12349448325),(382,1148541612991111321),(393,1819488887698251794),(394,4169450606598961078320),(396,76472970819338387405865108),(400,9076897086833086128283),(401,192970331111500),(415,69825297129531),(416,1432213955031851062),(418,1153060609204125883),(420,106115691372716),(422,140200686117036),(423,120957890101393),(427,557135889458781340596358414471),(430,631423777755100320911433457798),(433,140200551833772),(446,53332421550148),(482,224306412503116),(506,51682885640271),(513,4612176966318350024741),(528,563003284902903825),(542,125905424031891),(543,495452590638030889),(560,990910679573102740),(564,9261364524272049627284),(570,633902377916805766566206816407),(572,999917878962077846),(575,1035932930072174726),(587,563017030409093165),(588,990910679573217428),(597,9371954918370892693659),(611,140204713058524),(615,9445872508950864920789),(656,76775054650753708889129102),(661,1157494381789184064),(675,9445872512250003521704),(677,213861857525859),(679,75566940623003356736667826),(682,572025876515348512),(691,9297834621270286139446),(695,1062977070777794724),(698,131401304367238),(715,125358822826131),(717,5704917069),(735,128108541542441),(748,13429788193594314162225),(758,73752924623204367514050724),(790,67708037221178442230464662),(805,77380661380311127124476073),(846,69826371084375),(848,14905536733288342437946),(858,1148553161084747969),(865,1148557009375502556),(868,140754468831452),(870,1098984423897112724),(873,125359091261650),(888,1153061708313116862),(889,125355601207437),(906,213856219611140),(907,12953510064),(908,216055242866692),(909,77380661434359820882550991),(910,9335097462319832473764),(911,213858904293420),(912,222652312633348),(913,224851335888900),(914,945840594210685075),(917,3252489),(918,3318025),(919,3350793),(921,3318031),(922,3350799),(924,9003002018100078477460),(925,3252501),(927,3318037),(928,3350805),(929,9334917284795472085140),(930,572024229395554336),(932,3318043),(933,255042851801764045095341965316),(936,3350817),(938,3219749),(939,3252517),(940,3285285),(942,3350821),(943,1148557009375445207),(945,3252519),(947,3350823),(948,216057927548972),(949,1787960941527588882),(950,217707194990636),(951,1801471740409700370),(952,222105241501740),(953,224854020571180),(954,3837107435808439205893),(955,141304359002224),(956,33853944789827131569438764),(957,468430992873758767),(958,1153060607593054356),(959,1751932144508624914),(960,1819486138919182354),(961,213861052039244),(962,216060075294796),(963,4575224926977527496780),(965,3219773),(969,3350845),(973,3350847),(974,106115154387079),(976,3219781),(977,3252549),(978,968380035508920470),(979,3318085),(981,3187015),(983,3252551),(984,3285319),(985,3318087),(987,222657145061452),(988,218259904036963),(989,217709342736460),(990,224307217989731),(991,216060880781411),(992,222108194734179),(995,1085469776657350801),(996,69826370846779),(997,3318097),(1000,968378385771675814),(1001,1153027619761291433),(1002,596753900130835802982527934599),(1003,3407702336075218479559808261627929),(1004,1085481321462112396),(1007,3318111),(1008,1153060605177241773),(1010,14499708363666732302394),(1011,4612172464368527114300),(1012,3219821),(1013,3285359),(1014,572019281996062790),(1016,8855504625604421525673),(1017,3285357),(1020,15301681193),(1023,8560329705973257527462),(1024,8560329705973257527465),(1027,77380144857964065217847501),(1028,1031424931928416389),(1029,2109620692289712716710386317246500),(1030,508942496181723153),(1031,1080989267109158966),(1122,1107989974287310998),(1123,101166412365957),(1124,12349415557),(1125,69827377741886),(1126,68725651152941),(1127,468430990793433126),(1128,69825297104947),(1129,1071984270166614182),(1130,572024230469492798),(1131,15301746793),(1132,1153061708313116883),(1133,1080989269122424916),(1134,8254898231),(1135,37480832969667857997201457),(1136,15101321420),(1137,9371810785588281720979),(1138,9408839395470833500310),(1139,140202162692249),(1140,69827377725500),(1141,1204364),(1142,10268893316),(1143,101715093749800),(1144,12953575596),(1145,495453140528439366),(1146,1148557009576755393),(1147,1013430876733325465),(1148,77077913186856835860447374),(1149,4649007398023202455628),(1150,1153061709319930076),(1151,140204712886465),(1152,1148557009576796380),(1153,140200551858348),(1154,119307280056404),(1155,508967237945262128),(1156,119307280056406),(1157,1148519072331612310),(1158,833201119059836952),(1159,69827377872990),(1160,101709120864280),(1161,69827377872958),(1162,1153061709319930092),(1163,102266259710117),(1164,572025878461554743),(1165,1139515171880190106),(1166,1026943867390058592),(1167,135806062100628),(1168,106115355779241),(1169,1153054008711512233),(1170,9335178535359059959949),(1171,631405037375556267319692230688),(1172,1139548161054572653),(1173,5132068673492159736476835082797088),(1174,10268876884),(1175,1153060609002873052),(1176,140754468831411),(1177,91813382119474),(1178,3320765255823988736044),(1179,1148550412171165868),(1180,74355727132375419045724295),(1181,16376070291),(1182,134154714284179),(1183,77380144655278987073093656),(1184,140754468946140),(1185,120960709206169),(1186,9039706321523815121043),(1187,7010591510957722353799),(1188,131956831232101),(1189,9445872510600199151790),(1190,101715093667880),(1191,105015844151461),(1192,140754468700371),(1193,1153060609002799309),(1194,140754468872397),(1195,1080989265095893016),(1196,571992890495336480),(1197,140754603188444),(1198,140754603188437),(1199,945853788350218387),(1200,945856537129287827),(1201,134152768118932),(1202,134154714284215),(1203,139102516601001),(1204,1031425481684189317),(1205,9003002016999425736852),(1206,14429986999),(1207,468430992873914404),(1208,69827176046639),(1209,1013428677844189334),(1210,69825498669118),(1211,63777626210742464689619076),(1212,1139534415481462938),(1213,572019281996005438),(1214,140754468946145),(1215,59380540940324),(1216,9445881518900643610814),(1217,7932928714643804045462),(1218,139100570402964),(1219,139100570443924),(1220,127007486173270),(1221,571992890495352870),(1222,508942496047562769),(1223,972878684850552965),(1224,74357940935341591244529842),(1225,201766424133708),(1226,33854018585810625662386222),(1227,572010484829003831),(1228,9445881522749001547998),(1229,30528587061574419771236372),(1230,2140029502323630850052),(1231,623995533130310267332200071364),(1232,125359091261619),(1233,37783101313563761207377956),(1234,16980336855),(1235,9335097462319832735908),(1236,76774980764688875326193806),(1237,75566866777478066511241399),(1238,73753182904656193364131925),(1239,77078245480485829779841196),(1240,139100570443909),(1241,999917327528108167),(1242,69827377856604),(1243,76473634987712128990462130),(1244,140753663172791),(1245,8855464076159572877366),(1246,633898146676441616215547707565),(1247,9445818464106941382829),(1248,77078319244940828349309135),(1249,140204578291884),(1250,563017031214440493),(1251,38388007008284184792236081),(1252,130300517498972),(1253,218254266122244),(1254,1153027619828392103),(1255,140750441799847),(1256,122058542899350),(1257,131956697178221),(1258,22542136057873),(1259,201764276387884),(1260,563017029805252677),(1261,74355948497810652302508182),(1262,81919790981188),(1263,134152768118948),(1264,1040433780048076967),(1265,8855193828844775448616),(1266,58337459770249213264109617),(1267,125906430910637),(1268,4058752127206357917734),(1269,554002134774620228),(1270,138005085192340),(1271,140202498285778),(1272,1062946280693858449),(1273,79172421296209),(1274,120956212355205),(1275,134151425654835),(1276,9408965512754617868478),(1277,508960089911697440),(1278,13221199957),(1279,13826097307),(1280,1148557009375518910),(1281,1004420926618452022),(1282,8560320698775009263749),(1283,563017031214735452),(1284,1148555359906676919),(1285,14765162643),(1286,936845491127328910),(1287,8892267487367984693388),(1288,8449599696438547349637),(1289,9371909852130196578344),(1290,14295687315),(1291,1148553160883421371),(1292,8523260544995784310824),(1293,7674534665130284777605),(1294,139102651064473),(1295,14765744276),(1296,9999974485),(1297,8191327264458348617881),(1298,113260906021007),(1299,292766963879641105),(1300,8302025743849005637831),(1301,9002984003701568995476),(1302,9445818464106941358256),(1303,117112149426308),(1304,1148539964663128218),(1305,936845491261546632),(1306,4685981958661636603942),(1307,77077544414117043620905126),(1308,74357239914028594649227462),(1309,9076811514592278274246),(1310,972895730301067411),(1311,9408852893623721066644),(1312,1098999269653364932),(1313,79167588868105),(1314,9445881521099733999806),(1315,495453140528439334),(1316,15053047628335000698926),(1317,9076694401758298259591),(1318,12349243429),(1319,1144046262788087982),(1320,38387490413869084560539692),(1321,8781695141208258961583),(1322,140753663172792),(1323,9445818456959444779215),(1324,1153045214162247888),(1325,9445818456959042117839),(1326,84122774061188),(1327,4612194982366663966756),(1328,972878684850667653),(1329,12349374617),(1330,140750441873553),(1331,8781474434586324025489),(1332,138005085356180),(1333,121504558719036),(1334,1139548161054744801),(1335,137451705688242),(1336,9408879915220948369577),(1337,9076811516241478590614),(1338,12349153413),(1339,14765482132),(1340,15435898921),(1341,1153060609606951141),(1342,139104999973057),(1343,9076843046387410083975),(1344,118761551495321),(1345,122604070346814),(1346,572025879736934494),(1347,6789068411250573877316),(1348,4686036002406786629717),(1349,15235219620),(1350,73753035317174660045766804),(1351,118211795779737),(1352,1153060607929024717),(1353,131956697014313),(1354,8523224525002509566087),(1355,999903582626168977),(1356,9076874545743393079471),(1357,1107986675685253270),(1358,9335183005970855198870),(1359,1040435979876753558),(1360,9408852906269715611798),(1361,4685981960860727042096),(1362,9408965512753543889007),(1363,1080943079768596521),(1364,999900284628361366),(1365,1148519072331563158),(1366,120957353230469),(1367,56631627399206),(1368,9408979015306088816830),(1369,1139544861982818427),(1370,120960709206212),(1371,468429893161099341),(1372,140200686051478),(1373,9408947495607329104049),(1374,6494006100305684603015),(1375,9076897086833086054523),(1376,131951059410985),(1377,1139534415213011092),(1378,1153045214430691423),(1379,1085494518219399313),(1380,9076870068535266418886),(1381,8855301925678172479529),(1382,77380661402831873436532908),(1383,140204578554060),(1384,3689754181594427990020),(1385,37783101318059662709923844),(1386,16106987561),(1387,17114259609),(1388,9445881516150925017260),(1389,140203907358904),(1390,9261364533069014925476),(1391,9445881518899099713708),(1392,134153372057753),(1393,140204712927452),(1394,8117540287059971850372),(1396,140754602696888),(1397,4169432557562009690129),(1398,532369834232725859626782916743),(1399,131400163344446),(1400,1098968473193078805),(1401,860283745827127432),(1402,134152768077957),(1403,9445872501802294247592),(1404,1747442840008957956),(1405,1026941672595169428),(1406,1026941673668935828),(1407,4612172464368527310884),(1408,508960090381459488),(1409,69825296998447),(1410,972878684850651271),(1411,1747431843885957164),(1412,9445881522749001416894),(1413,972895730905170070),(1414,134153372098724),(1415,1153061709319692478),(1416,558479892791279660),(1417,106115355779217),(1418,1148557009576886465),(1419,106115221553215),(1420,4058752127208773836841),(1421,1837530776884428881),(1422,572008835897319450),(1423,1220742),(1424,2535603285634474526175348142522374),(1425,140204712845505),(1426,563003285440167968),(1427,9261373529272213880982),(1428,1148550411030372535),(1429,119860458823823),(1430,68725181653069),(1431,4648863265240792809516),(1432,17114185900),(1433,743153319124181060),(1434,1153060605781328017),(1435,626464157882598462041201705024),(1436,14967038078),(1437,67076786446391),(1438,3800308532600587206660),(1439,1026918033095172228),(1440,508942496047636512),(1441,563003286044188704),(1442,122604070322238),(1443,1098976177224319109),(1444,968371786755506323),(1445,1761427),(1446,572010485097603104),(1448,68725584339004),(1449,14429503620),(1450,68725651284027),(1451,968388280906293384),(1452,4648867771589467684908),(1453,37480722248671019093557292),(1454,139105000063189),(1455,563012082607079492),(1456,1819489987478298665),(1457,571992890025566240),(1458,126459138875433),(1459,1842018979590438937),(1460,463926291654434857),(1461,4169450606599095320655),(1462,9999917124),(1463,4161200147),(1464,1098999269854716114),(1465,139102718173394),(1466,549499084701474866),(1467,134152365383813),(1468,5963285945831363328468749115490310),(1469,9445872513900345139405),(1470,106115690905654),(1471,633902378470248625024578281678),(1472,288263915149049900),(1473,9408979023552426025150),(1474,4612172457768974139436),(1475,30239925542919),(1477,792728651904909447),(1478,140754602696880),(1479,4648867771589669011500),(1480,9002970480255283003544),(1481,14429986870),(1482,9408965508355497582782),(1483,74357830281905344559374511),(1484,108312969494662),(1485,563009333223677990),(1486,37783101295547713162223652),(1487,9408974517205159870566),(1488,3837386676580274069545),(1489,140204713058477),(1490,9002875891468700156052),(1491,1004420927289540672),(1492,22542136057863),(1493,140203907358896),(1494,631425591586592153365460287678),(1495,140202699604172),(1496,37480832969667857997201452),(1497,30831113664392051436986374),(1498,140750441808044),(1499,14295769271),(1500,572024229395554366),(1501,167679415926828),(1502,33852284393686771224117264),(1503,3984965149810598518789),(1504,118209782145156),(1505,67077122334770),(1506,4685761259737088188460),(1507,134153372098708),(1508,378313914779222020),(1509,9408979023553701462238),(1510,140204712927415),(1511,9408947493957323702462),(1512,1148557009375445175),(1513,9076798001594171441302),(1514,105015642800300),(1515,9335151509363248971948),(1516,9408947495606255362220),(1517,9408979020803647135934),(1518,134150351118373),(1519,1153054008711561361),(1520,3691388975),(1521,67076786462779),(1522,382828510462550021),(1523,247725470584791078),(1524,486445941273698340),(1525,68726255427661),(1526,463926292258414633),(1527,1837515932202229766),(1528,106115154346132),(1529,572025878461669447),(1530,3837386691975785865248),(1531,936845489248256133),(1532,139101174423700),(1533,77379185420048368298098742),(1534,73752887684684622807072900),(1535,1135029716073300092),(1536,105007051849766),(1537,11732696752056584101934),(1538,77380661380308928101482672),(1539,486445941273698372),(1540,1837521980522930254),(1541,139101174423716),(1542,1153060609002873019),(1543,3689691126247949647876),(1544,9076883578782177681577),(1545,468429892825489444),(1546,633902378211985201893505482950),(1547,2515249074903823188992562502352900),(1548,77380661402831873436410028),(1549,1824027674583752780),(1550,1783495277937418316),(1551,12913288357382778961998),(1552,122610177990860),(1553,14967038156),(1554,140202162454711),(1555,4612194982366664065072),(1556,1130537659237957780),(1557,609136625549340423124380074134),(1558,9297978721614351212598),(1559,68725986992196),(1560,9003038026553112084628),(1561,68726725247067),(1562,562985690770808864),(1563,633902378359595187678180262094),(1564,8523395679932774531204),(1565,120960037585041),(1566,1085481871150817420),(1567,1148557009711145135),(1568,14295695538),(1569,792713258406576263),(1570,1144046262788169902),(1571,1026922426577371176),(1572,292768064330915872),(1573,134154714235044),(1574,31435871794158843363450912),(1575,132503634845865),(1576,77077913394052658443714729),(1577,130307430326404),(1578,1468220762757849127),(1579,1643868844672458756),(1580,33853944789819434383802372),(1581,277331515718272872864387997757),(1582,468430992672694351),(1583,1098979476094746661),(1584,1148538315999994054),(1585,1315111017260556292),(1586,454914145603756037),(1587,42374132388109497791028127430919815206),(1588,131407076188294),(1589,1013431426489106636),(1590,123709890928846),(1591,33853944789819433645621292),(1592,571992890830938144),(1593,1139534413736378516),(1594,9335065929974743072916),(1595,47832447205383),(1596,10402971780),(1597,1148550411634352305),(1598,126457663250569),(1599,8892375604549394137252),(1600,972878684850626693),(1601,689131017068421252),(1602,508960090381090833),(1603,689131017068421254),(1604,8855513613009849483408),(1605,1153061705292906668),(1606,4058752127208975163439),(1607,936845491127328904),(1608,9335178535359664062637),(1609,572019282331623472),(1610,117110337847444),(1611,9003096603039176081581),(1612,9003074085041173471396),(1613,828746454143213701),(1614,100615448576132),(1615,12282159236),(1616,609136019573626447386241253544),(1617,77380661294714143680905388),(1618,869299194170900625),(1619,6087988553658181394524),(1620,9003024538847128756372),(1621,999903582089298055),(1622,8191210153823593218183),(1623,125906430869637),(1624,508966138433806372),(1625,1004423673317326988),(1626,563000535318634528),(1627,52232909922324),(1628,131404458352765),(1629,140753663172777),(1630,105015240073371),(1631,1153027619828228244),(1632,9003002018649834406021),(1633,9076870068535266394247),(1634,53330676228116),(1635,8117526774613902786694),(1636,990909030104236166),(1637,9445881505702812704918),(1638,1099004215106371717),(1639,1013423728363954326),(1640,125906430795924),(1641,125905424031892),(1642,9445881521099398504670),(1643,53880163885111),(1644,1013431976714764369),(1645,9445881514501254799550),(1646,9445881516150522241214),(1647,8523368657784919343254),(1648,125907034775700),(1649,1153060609204199637),(1650,1153061708313141438),(1651,1153061708514320574),(1652,1148557008569901229),(1653,140754603188449),(1654,9335065929974743187604),(1655,9335178535359664062669),(1656,990910675546194053),(1657,9076770979996205965462),(1658,4685909894469454929945),(1659,9445881521099733852350),(1660,9002984002601856114836),(1661,436884902143926289),(1662,8302007727800557535380),(1663,9076798002144061571207),(1664,8191327264457945718919),(1665,999917878962151559),(1666,5152341178370962201361577613508743),(1667,9076838537839242788999),(1668,76473561187228334476247204),(1669,999903581149708423),(1670,4686035998007800373303),(1671,11207688247),(1672,74357129229057803783684231),(1673,106115221553324),(1674,1153060605781024916),(1675,999912929481638023),(1676,1130525566757953671),(1677,572025879736934462),(1678,1031425481684361364),(1679,184665178586120209),(1680,118207836004499),(1681,9003002018649833898131),(1682,138554573168781),(1683,9003056070092773687460),(1684,571992890830938160),(1685,9408852908469007302810),(1686,74357129233564152391417988),(1687,9076798003793396162695),(1688,4169459613797343305769),(1689,1085480221950484616),(1690,140204713058533),(1691,2597141),(1692,77380661380308926557970608),(1693,609136020754362200886062203014),(1694,14765211801),(1695,9076798003793396162710),(1696,508960088569397265),(1697,1108005919353659542),(1698,1148518522240155798),(1699,1139543212245655772),(1700,7932955736241568268438),(1701,1139534415213011140),(1702,8523224525002509721750),(1703,1139548161054703709),(1704,1031425482019864724),(1705,1153060609002873057),(1706,553978492321488944),(1707,134152700895380),(1708,125906363687060),(1709,140203907227793),(1710,125906632245417),(1711,8523251547150365376678),(1712,9408911461862038323398),(1713,31132238179530104471863300),(1714,38386715538020300621275180),(1715,1040457421293019305),(1716,140202833617080),(1717,117108324352147),(1718,67707742059747067812823188),(1719,8302034750497363517593),(1720,309521886191184235292384411685),(1721,563000534983090213),(1722,76169447934719182620295264),(1723,8523620439),(1724,72846562344937562689806512),(1725,68726054150194),(1726,7932928714643804070023),(1727,828762948495548566),(1728,9408965512754617630807),(1729,9335178535360132718660),(1730,134153372098713),(1731,1139534415213011097),(1732,1098994319904506004),(1733,5192923331761572848961158962192556),(1734,1139538264443338925),(1735,626473226744648405331644784657),(1736,4686022496006085025847),(1737,1153061705090981983),(1738,130306356584580),(1739,631423777755100336306609701014),(1740,572025879535558743),(1741,68725986992148),(1742,901258132033129809412350246956),(1743,77078356151936474907336882),(1744,125907034923177),(1745,131406002446470),(1746,4990047236500344315675665480597638),(1747,824251650810216583),(1748,1076422440597127248),(1749,1080994217999433876),(1750,1765467134257324038),(1751,1153045214430691535),(1752,8191178623676184666247),(1753,137451705688247),(1754,436884902009765913),(1755,972895729361297556),(1756,121510263562405),(1757,1153060609002799277),(1758,5152356035465265054677792481231003),(1759,60480052568102),(1760,563012080190726176),(1761,140754468765909),(1762,15436415081),(1763,83572547723273),(1764,968379483134885942),(1765,9445872508401713119380),(1766,31435871794148946349441060),(1767,727940178934492589958258294790),(1768,3837386660635610390535),(1769,9408979023553500029150),(1770,17181941979),(1771,2990417),(1772,140754468577477),(1773,77379554490089514397761688),(1774,33539064520742),(1775,3837386668333064380454),(1776,139103322218702),(1777,1134976383651856408),(1778,70124486763719268796407943),(1779,255042852133805447216663412740),(1780,4649011904371877331020),(1781,68725584339012),(1782,309515236103133249538357248004),(1783,3691298835),(1784,68727664713805),(1785,13503584176538181550119),(1786,108097937136992260),(1787,67707742059738821475614868),(1788,1315106070062211076),(1789,1747451633954234372),(1790,972895729361297555),(1791,16107995241),(1792,77078245480481981489201327),(1793,117110941753497),(1794,828746454008922247),(1795,131947905556497),(1796,1139548161054703841),(1797,9408852905719624155286),(1798,1153054010859307213),(1799,508963937866604583),(1800,9445881521099733999809),(1801,2515298598550983041090666382344268),(1802,563017029805154349),(1803,292766964148019217),(1804,999917878961823879),(1805,999917878961578119),(1806,2292169807269803029477903456124964),(1807,69826370846775),(1808,1837524728295251974),(1809,38386900045993434027507756),(1810,123709689569425),(1811,1071983720276615337),(1812,885524789128048197636),(1813,17531416839961858464342022),(1814,572017632325853246),(1815,16980353230),(1816,14905261978522136944672),(1817,12013584516),(1818,495453140528029734),(1819,495453140528062502),(1820,495453140528062505),(1821,130306893258900),(1822,71939646596761015184359593),(1823,1107986125392388246),(1824,8191327264454321799303),(1825,3542202755249762582604),(1826,67103352950438941372235908),(1827,4686022496006420889679),(1828,134152700895396),(1829,1783478785128718412),(1830,13503521126143398363185),(1831,990909030104334469),(1832,572025878663061566),(1833,117661570228361),(1834,74357830308926942525276326),(1835,3763541157889266212870),(1836,74356870835014338048475289),(1837,3837386668332997222408),(1838,508960090381033489),(1839,309519165997544756920166334510),(1840,3837138962656239230993),(1841,572018181947187238),(1842,28715419661567709145317420),(1843,9445881521099197178046),(1844,1071984270166507591),(1845,3763487110841554223108),(1846,116561924366485),(1847,1787996129121304626),(1848,572011035121672242),(1849,76774980796219570812993671),(1850,9002835364569611968660),(1851,1153045214564884688),(1852,9335065929974877429893),(1853,1107989974287311014),(1854,1315075283132653589),(1855,468429893160902701),(1856,968375085223280776),(1857,14765211781),(1858,38387232159441056772317225),(1859,37782252628212986168188974),(1860,6912925703),(1861,48518931464355863807429940471518109700),(1862,436884902143983641),(1863,161082346160172),(1864,68726725238869),(1865,56629010030633),(1866,16577396900),(1867,4990042280206309504228329669181588),(1868,572013781887410217),(1869,38085295888475773427105836),(1870,279808000370424894123485380652),(1871,69827377856572),(1872,4686036006804967137335),(1873,2576175538225075449395465706487852),(1874,34156176249234388490338350),(1875,8523395679932774809753),(1876,572024229798355023),(1877,123709488275664),(1878,46730922057736),(1879,3837377684775725506565),(1880,463926292795146247),(1881,463926292795170823),(1882,69826370871355),(1883,4686036006805369921598),(1885,67076786413587),(1886,563017030879060045),(1887,247615211824315199223886979093),(1888,143617668984422448746939432964),(1889,508942496182009897),(1890,68726725271643),(1891,15053106176229332729888),(1892,9408965508355497582785),(1893,1107989974220087446),(1894,27203708975711765798461486),(1895,117661570228375),(1896,990910679573217413),(1897,563012080190865453),(1898,13221142548),(1899,5838544903),(1900,77379554490086215728169053),(1901,4612235519711716900941),(1902,1013431976379195575),(1903,1819524072808636460),(1904,1031445275444158597),(1905,1013428677709955220),(1906,554003234286264358),(1907,56628540153875),(1908,309514329703916443748513726508),(1909,240189082819664412155060797484),(1910,468430992672546863),(1911,631425591586592153364990525630),(1912,4169432579004164341805),(1913,74357129229057799958372487),(1914,22541666254855),(1915,1012666387416700709375267979268),(1916,98531291680769657035685929),(1917,98531291680774605307772969),(1918,257522359100565059544327520297),(1919,508963938873499696),(1920,179227241144326),(1921,14757962765303624187982),(1922,3763541162837202796550),(1923,3837233542096905895941),(1924,6376054863),(1925,712783),(1926,9408979023552627589310),(1927,30226540074123042901508100),(1928,1842028878281981956),(1929,4612194982365590298672),(1930,123314123377395616809844740),(1931,14905261975223333683218),(1932,15101305038),(1934,1139543211976720532),(1936,69827377684559),(1937,653651987263137681299793297412),(1938,9408924975959052632247),(1939,8032148673669726410788448611188780),(1940,549957119701187065921674457201578011402284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b9e22a8527024d 0xeba5a7cef50e45 0x2d3c3d684710006 0xe3c78483c50f0a) (w 0x115422b8cb707ae 0x2e2601e81ec969f 0x11c275cc05908e2 0x2c1a77aceb91766)) (q (w 0x1afc32d830f0efe 0x126c229855b0aae 0x100c35d477f892a 0x18243e48313061a) (w 0x62c4b882770ee2 0x21aa189c18f0d2e 0x1bec3774b0783c2 0x217c2798b7d10d2))) (q (q (w 0xb2c336867314fa 0x29f6275868117f2 0x79c26283130255 0x1d4477b87cf0ff6) (w 0xf143c187850f6e 0x219a0f3c4f709f2 0x36c0f3431397e2 0x26d20f3cef501b2)) (q (w 0x3bd40f384530ab6 0x3c246f441e797d6 0x1dfc5f581e717e3 0x35c0c68a7d0626) (w 0x2d3c06c8ef5031e 0x1ae434d832a83cf 0xf142ad87930d82 0x79c25e84f108a6)))) (q (q (q (w 0x29f41898beb0efe 0x3bd40c6818f160e 0x1f5c5a780d701b2 0xd0a0f3c1e108de) (w 0x1b5c15583138f2a 0x10fc16b87190486 0x11bc0d98eb31d26 0x1dfe4cd80d901b6)) (q (w 0x2adc3b48e230625 0xaac0f7818f0476 0x16475c82d90cb2 0x1dfc5d981b118ee) (w 0x79c23784711336 0x327c65641e783c2 0x2bf407c8b1f06a2 0x211442182f50aa2))) (q (q (w 0x115425984eb03c2 0x2bfa189c1e708de 0x12cc65f870913c6 0x1bcc0c68afd02be) (w 0x21423bfc5510586 0x212c5098b9d1652 0x214c161818d0efe 0x13ac18980d717f2)) (q (w 0x11ac42182f508de 0xc4e0f381e1108a 0xf5c1c78ed7018d 0x115422b8129196e) (w 0x31e237847107f6 0x86c4e18a6f0431 0x17dc52381b90ee2 0x1c041c286f1049a))))) (q (q (q (q (w 0x215415482ab06b2 0x126c27b884b0cb6 0x2adc1e2872109da 0xfec2a48f110756) (w 0x1dfe23784eb08e2 0x1f5e38384df1bb5 0x212c50983591561 0x266e275846b0fae)) (q (w 0x21442fb825d04a9 0x1c0435a86f1070a 0x39fc24b42558d12 0x281a4f1c4f71aca) (w 0x1ad44258851097a 0x278c42a868904aa 0x195c32c82d9065e 0xfec7358c77007a))) (q (q (w 0x266c42984eb08e2 0x36c06c877f109e 0x113c091846f018e 0x213c4cd885317d6) (w 0x31c06d80d90efe 0x79c422831308de 0x786091844f03c2 0x1b620f3c7cf0989)) (q (w 0x354a12ac6cb0d2a 0x22bc46083138e06 0x34d443444c5916e 0x36723bfc86110ca) (w 0x284e3f7899b8d36 0x29f625c8783126a 0x1aea558c2b31a89 0x29f40f34b078d36)))) (q (q (q (w 0x2ac443d41e78f06 0x16c5684a7d90ae 0xf5c238812907f6 0x78422a8457196e) (w 0xc9c4cd4ab188de 0x8646d8808a9337 0x8bc0a4814b001a 0x59c3a181630052)) (q (w 0x21e25a7c85710f2 0x2d3e4388b4f09be 0x3bdc3918df91d71 0x69c0064bb38eba) (w 0x44c08c8743195b 0xf3c2608b4f10f2 0x1d0e4398857078a 0x7b434f85830db5))) (q (q (w 0x1d6c6fc8b6106e2 0x88c36a8374969f 0x3c5c2c081950cb6 0x1d6c5a781ef03e2) (w 0x2d3e1fd87211cd6 0xdc413a87571e4d 0x3be410e825f1bf2 0x4ac5a783ab1d72)) (q (w 0x2ecc3da847107f6 0xddc2be8be2969f 0x2d8476f869f0f92 0x160432d4cbf84d2) (w 0xde47458f170daa 0x1c84735875b197e 0x2d3e5a78059024a 0x13ac09184fd0e86)))))) (q (q (q (q (q (w 0x3645d987e301ae 0x11c41fd81e101b6 0x3024558846f092a 0x2ecc237847107f6) (w 0x78455880db01b2 0xb640d88e6a8e87 0x21ac65fc3371d32 0xfec24a84fd0e86)) (q (w 0x2ecc3f1846f08e2 0x78455880db01b2 0x354e19b86da8e87 0x3645d98c090e85) (w 0xfec0f08ab101b6 0x196a3a1c46f08e2 0xf0478a4d9d8d42 0xfec5a74db189fa))) (q (q (w 0x36c406d80d908e2 0x2ecc3f1847107f6 0x32fa5a7c0db01b2 0x36c465fc47107f6) (w 0x11c41fd886b169e 0x3645d987e308de 0x2d3e0f08ab101b6 0x1a8c43b8da90de9)) (q (w 0x7c26d8c68d17a2 0x1a6c1958223043e 0x21e46f886c11d17 0xf641e884eb1b62) (w 0x4942994db188a6 0x3ae46fc8ef89deb 0x1e3c38a87590756 0x3bde5d987b50f12)))) (q (q (q (w 0x7b26d8c3651b61 0x1d6c0d98e5b1bf2 0x317a78bc7211cd6 0x3c5c63b8eb90552) (w 0x3bdc6d888570612 0x1a141e283d11dea 0xfec06b887310f6 0x36c06c8bb308e2)) (q (w 0x1d0c22981e11562 0x2d3c23784ed09e6 0xf441c94c5f8246 0x2d3c62f81830a66) (w 0x36c06c8bb30f52 0x1d0c22981e11562 0x229c3eb88b48e87 0x1a145e388588faf))) (q (q (w 0xf1426087d7169f 0x13ac091846b089e 0x3ae262fc4951766 0x38d25eecc7717ba) (w 0x6cc16c82d70dae 0x1a146d8cbdd1cd6 0x317c1e284c10fae 0x13ac091846b089e)) (q (w 0x11c41fd849509fa 0x36406b8bb30fc6 0x36c45a74c5f81b6 0x13f44da87d70d0a) (w 0x113c1c983c107b2 0xfec275812308d6 0x2ecc3f187a908e2 0x36406b8c5f08a6))))) (q (q (q (q (w 0x37e40f747d781b6 0x23345c24b4f83da 0x22d262fc63904c6 0x1bc26d8c86117f2) (w 0x219c37d877f1b52 0x36c43428bc710d2 0x18fc6444da996fa 0xe143788b35045a)) (q (w 0xd6434086fb162a 0xd0a58ac8b7116a 0x196415585870486 0x1e540d982d905ae) (w 0x1a145ee87191cd6 0xdac2388da9162a 0x1b040928e8a966b 0xf6459a85330d72))) (q (q (w 0x35c1c98ef707a2 0xdac5d987a908e2 0x1f5c2798c0908a6 0x11c41fd8bb30e86) (w 0x13ac55880db01b2 0x303a0f0c1e108de 0x784423474387ae 0x1f5e666800c83c3)) (q (w 0x4a41fd801515a1 0x52c0ba4ab188e2 0x11bc65b8ab0966b 0x2ece22a845707ae) (w 0x387c5eec58305b1 0x36c639087809b53 0x13e434b8df10789 0x60c2994e3589ee)))) (q (q (q (w 0x49c01c8f229d17 0x3ae639784710252 0x2a7a24bc329092d 0x2f0c1d74ef585f2) (w 0x33ae37c8cea9787 0x3bde41b8841107e 0x20c278bc6fd1bb5 0x77c5234f1b83c2)) (q (w 0x9d446f860b12fe 0x3c7e26388aa91bf 0x2162791c243148d 0x3bc57e4f2795ae) (w 0xbe44c34f2b8606 0x217a797c0ef1e5b 0x1dfc4334f3195ae 0x3cce17c89628eff))) (q (q (w 0x215c3428f3581de 0x6540f54f3790e6 0x24d419381e69e73 0xc9c58341e78972) (w 0x1fa44cd8768960f 0x79c1d38dcf0ec2 0x7b411c826904ea 0xf5c00a801d03e2)) (q (w 0x266e38383868fd3 0x3cee43c8f2f10ad 0x3cf61d381af1269 0x1edc72b880311bd) (w 0x3cbc43448df84be 0x3d0637b89409e7f 0x35527a1cad710c9 0x21e2188c6a10622))))))) (q (q (q (q (q (q (w 0x547834b37966e 0x3c1e79d882e9aab 0x166279dcf2b1061 0xd241764f4583aa) (w 0x1df42e28b329e8f 0x443ba4b338d92 0x4400c81f08eeb 0x25f637c897c9e93)) (q (w 0x17a7a5c6a310be 0x1c0c5994f4d8156 0x131645788c1098a 0x1a0426289011e3d) (w 0x2cce79f8840898b 0x3c7e3518f411079 0x3d063838303070d 0x31ca7a7c685178d))) (q (q (w 0x2fe4416885f0606 0x986130876c9ea3 0xe0a5eac36117a9 0x2ac7144f5391e2) (w 0x3d562f585728157 0x18d27abc08f00a5 0x18d613181ef0482 0x16d4307854d1ac1)) (q (w 0x3d6e21883cc9eb3 0x1edc3e04f5d8856 0x3d8634682f29ebf 0x3d8e13682630ed9) (w 0x3d9626084b90f75 0x2202130c26b04c1 0x137c438426b89be 0x20e417e88729ecf)))) (q (q (q (w 0x7ba7b4c861114e 0x1d0c22b40ab8156 0xc5c32d474388aa 0x195c35c431785a6) (w 0x3db629589409ed7 0xb0a7b7cbf910d1 0x3dbc4614f718606 0x1be437b88aa9edf)) (q (w 0x33be67783cc9ee7 0x1bd2024c04903b1 0x2e227bac17d082a 0x2240b34b898072) (w 0x2e265c484708113 0x3dde381870510e1 0xc563c383db0629 0x24a62fb89290c65))) (q (q (w 0xc5677f84950629 0x22b27bcc707115d 0x21e441f886705fa 0x3da445b42fd9186) (w 0x1bec37c88709ed3 0x3dec7bc887a9ef7 0x3dee1d784709ef3 0x22a27bec60f1ccd)) (q (w 0x197434486c709be 0x2b427bfc6a30dde 0x3c247b24f819e12 0x196a7c1cb891396) (w 0x183c72a4f858936 0x162a72ac6890a9a 0x302c438458b8366 0xc52605c8ad10be))))) (q (q (q (q (w 0x47c04f8784ea 0x3cc679888369f03 0x20c27c4c01b15a1 0x222442c8f8b9e5e) (w 0x3d0c41e4f8d83c2 0x20bc56b887a9e87 0x256e7b9895a9f1f 0x17747c8c5b50ad5)) (q (w 0x22dc45e88c10a9a 0x3bfa4adc68112b6 0xffc2c5895b04ea 0x2d827c9cde907f6) (w 0x7c413482751e52 0x200c391801d002a 0x13e47c087b7078a 0x3e4c19b8e9916de))) (q (q (w 0x17a421d4f298712 0xc0c2a086c914ca 0x2b8c42088b710f6 0x22bc47f887094cb) (w 0x162c4ad862514ca 0x37a41f983fb07fe 0x2dba4adc4eb1ef2 0x3dea532c2ad1ce2)) (q (w 0x540f64e7189f2 0x3e4e6f78723003a 0x20f44558f4110ed 0x39c27a0c9411eee) (w 0x1eb47c98e718366 0x13e47c08785078a 0x12cc65b8f2912b6 0x115422b83d70712)))) (q (q (q (w 0x3d246fa495b9112 0x6c7354f2984ea 0x210468a887a9eef 0x28fc1c14d159ef2) (w 0xe45a74a3f8606 0x11c27cbc1b11f2b 0x1d5438c81b11f2a 0x3e6613a86389f2b)) (q (w 0x1eac7cdc1b3075d 0x1d743cf8f971f26 0x3e761e08f150726 0x30043784f9f8036) (w 0x162c2c485f70cb2 0x3e7c238458b8366 0x3e6c2384c0188de 0x3e543d880031bde))) (q (q (w 0x300427e87db0fba 0x256c784801b08de 0x30060f0846f1f1a 0x12cc06b8f870989) (w 0x3e34600895b08a6 0x1c8a262c1e108de 0x2dbc65f4c018362 0x9a43b44cbf866e)) (q (w 0x18246fa87fb1e92 0xaac0d881ad1e52 0xcdc16a82d91c3e 0xcdc5b78e991f0f) (w 0x13f27cfc95b09f2 0x3e867ca87db1f3a 0x3e347cf84c51111 0x3dfa262c1e108de)))))) (q (q (q (q (q (w 0x13ac7d08b6f065e 0x35c68a8f790036 0x147ce8f029f3f 0x3e7c0d983ab1bde) (w 0x1678484710036 0x2ef2781c54d1f21 0x1d5c5f08261043a 0x2e247cb8ef90556)) (q (w 0x3e543d68f7718ee 0x1ecc1d742618036 0xc53287c1177b 0x3e7e27c82611f23) (w 0x3be415587571ec5 0x3e863d68c771f2e 0x3dde00d8f951eee 0x3d8c3db85d10c65))) (q (q (w 0xcec3e087b90eda 0x2dbc53281ad0dae 0x13dc7cf8f771bde 0x17464ad800509f2) (w 0x13ac7bf835910d5 0x256c06b8d151ef2 0x13147c681e108de 0xd0a7b1c1dd0d62)) (q (w 0xaac008879b0c6a 0x37d41ed83d30fc6 0x37a427e82d905ae 0x162c6f78e8907f6) (w 0x12547b68f630366 0x1435184530966 0x13142758f791a2a 0x1ac47c6895b01ae)))) (q (q (q (w 0x160ee81e108de 0x1dc43df869f1675 0x2f8413687ad0f66 0x18d60008f49075e) (w 0x18d47ca8fa11cd5 0x196c1688e1e8c6b 0x1efc40186950c12 0x2f843d687b31e82)) (q (w 0x3d241d781ed04ba 0x345600080110032 0x1d5c5f0821d0ed9 0x2e247cb8ef90556) (w 0x3e5473587ad18ee 0x1427c86351a2a 0x131423884530966 0x11bc3588f8d12b6))) (q (q (w 0x13e47c881dd03c2 0x11c43588f8d000a 0x11c2002c1dd08de 0x7847c680050ba2) (w 0x77423786b1098a 0x13163ba8df4800b 0x17460d98def1d12 0x784237895b000a)) (q (w 0x160ee86b11f1a 0x37d218bc2ab062d 0x3ddc13046358036 0x13c43588f8d08e2) (w 0x9860ee846f000a 0x1e6c5f0cc030cb5 0xebc3d687b50f7e 0x37bc5b78471035a))))) (q (q (q (q (w 0x3e341308003018a 0x1427984f10d62 0x37d2130c1dd08de 0x7846f78c039d12) (w 0x1ac47c6801b0366 0x2302130c26103ba 0x2c5447f852b125e 0x2c563588b371c26)) (q (w 0x2cde6f7877501b9 0x2c560d98df31629 0x1e0c4018737166e 0x12cc29284bb0f6e) (w 0x13ac0f0826108a6 0x13cc27886b11f1a 0x774237800509da 0x200c58a8f9284c3))) (q (q (w 0x12ec3db8f811812 0x115422b84b30a4a 0x1ac47c684eb04c2 0x1427684f309e2) (w 0x3be2130c1dd08de 0xb641e8853306e2 0x18d40d88f8108e2 0x3e340f08f950f5a)) (q (w 0x11bc27684f10d62 0x1144002826103ba 0x1f9432d4b158036 0x11c41988dad0f7e) (w 0x2c5400180c516de 0x13cc27886b11f1a 0x774237800509da 0xb4432d47e584c2)))) (q (q (q (w 0x335c5b086a106f2 0x1f047188b37162b 0x12ec60487b70e82 0x7843f284530a4e) (w 0x13cc13084ed09e2 0x11bc3588f8d000a 0x2c547c947e583ba 0x1edc7c087c11c62)) (q (w 0x115c29384bb1812 0x1ac47c687e508aa 0x11bc27684f309e2 0x986002826103ba) (w 0x115c25d8f930789 0x37bc74484c508aa 0x13c427682610366 0x11bc3588f8d000a))) (q (q (w 0x2dba002c1dd03c2 0x1c8c0d680c517c2 0x9863cd801b1f26 0xf1472587b91f02) (w 0x1f9627684f309e2 0x31dc1308e2108e1 0x22246f886570caa 0x11bc27984f1000a)) (q (w 0x2de23f2c46f0fca 0xcac10588cd0446 0x1eb43da878b0ece 0x6523c5c471075e) (w 0x88c39ec73d0eb2 0x1e2c0018b8901ba 0xf646f886c10d36 0x7843f28f8d1f12)))))))) (q (q (q (q (q (q (q (w 0x77423784ed09e2 0x3d0a3c5c01b08a2 0x8940ca47e595b6 0x22fc6f98e12962b) (w 0x1d0435a8803166e 0x149425d8c090f6e 0x22ec461868908a6 0x1e2c6178f8d10f2)) (q (w 0x78427884f309da 0x140ee846f09d6 0x196c187876e8f17 0x2c543a987590a96) (w 0x3e2424d8ec516a2 0x2e24001801b1f1a 0x1d660ee846f1e12 0x3143cf854b0cb5))) (q (q (w 0x3e2424d8ded0726 0x6c0ee8f8d08de 0x152e2378f090eb2 0x1d665c48df91df5) (w 0x1f743aa87b11ef6 0xf644da84fd0fb6 0x11bc2a583bf0782 0x6c22881dd1f1a)) (q (w 0xbd4181882c8a97 0x152a5bcc2c30edf 0x3c243c14be18f16 0x468ac0dd0e6e) (w 0xfec72b4dad8006 0x38866d684711bf3 0x3882718cf37105d 0x2f8422984950982)))) (q (q (q (w 0x77423781e11f1a 0x3e047ce847097c3 0xc3435e4efb88de 0x196c3de879b0686) (w 0x359279bcde90936 0x13dc47489b5044e 0x37bc5b781ad1e6e 0xfec77d8df5018a)) (q (w 0x7740f0846f08e2 0x6c2288be10f16 0x1c8c3dc8a649df7 0x13e47c083c50f76) (w 0xc0c6b488c309ee 0x3bec41f8879115a 0x140ee846f03c2 0x3bee00d8be10f16))) (q (q (w 0x1efc3d8875904c1 0x1f6c3ee87e30eaa 0x2222130c01b09fa 0xf041ec8261136a) (w 0x142378efb077e 0x9862288be10f16 0x35a23acc701147d 0x21e445688c30606)) (q (w 0x12546f484c11dee 0x1b6c1368e4c8f7f 0xaac1688f491c46 0x200c532865b1bea) (w 0x1edc3dc81b1035a 0x13047b28741166e 0x12540f08e350d2e 0x1e1a51fc1dd08de))))) (q (q (q (q (w 0x29962378453092a 0x8bc0458b131a25 0x59c161814b0052 0x29941e783031a7a) (w 0x1efc51f883f10f2 0x140ee846f03c2 0x114c259878b01ae 0x11bc7848be104c2)) (q (w 0x1e2e34d8b3a84c3 0x1efe0ee81e11805 0xdfc0c6825d03d5 0xacc1724a3f8586) (w 0x1f9451f88690356 0x3b9c7188b7d0ede 0xf441ec8c5f0f7e 0x12f4617801b1f12))) (q (q (w 0x13c413080d703c2 0x77423784ed09e6 0x1f942e88f8c8fcb 0x174613081dd03c2) (w 0x22aa3f2cf8f10ad 0x21a251fc85f1652 0x2f1c42f4a65978e 0x1d645e3882c9677)) (q (w 0x38c43428a651676 0x1c244dc4a659ed2 0x300e3848a5497c3 0x3262fcd8510ca) (w 0xa8c1258d3d9a16 0xadc0d281a71626 0x2b84161837f056a 0x317c3128d1b065e)))) (q (q (q (w 0x92e79586851676 0x20e41598685058d 0x21ac3b7824b105a 0x37c47c484530966) (w 0x299427b84f90d2e 0x77423784eb03c2 0xa8e2e8826101ae 0x3a240ee81e10989)) (q (w 0xa8c13081b31bde 0x39c2130c0051112 0x22ba151cf930f5e 0x32dc5f844c59e62) (w 0x11546cd84c108de 0x14aa532c2610ba3 0x200c0d98df31c26 0x3e043db8f930706))) (q (q (w 0x115c29284bb1812 0x13c4276835908aa 0x20fc461895b0606 0x7842378a651f1a) (w 0x21ac130800503ba 0x196c3dc8f6494cb 0x3bc570824b0552 0x12cc34b8f2b0d0a)) (q (w 0x2b8608c82e88497 0x6340f5800d0356 0x2f1c586825d01ce 0x1a141a88717195e) (w 0x92c41688390566 0xa8a125c1dd0ede 0x13dc71a8f651f02 0xa8e260846f09f2)))))) (q (q (q (q (q (w 0x78422a84570496 0x13cc435826109d6 0x7742378a6509f2 0x92c4ad8f8c8497) (w 0x7841308a6509e6 0x3be2125c1dd08de 0x1da43d58261835e 0x17c23887290e4e)) (q (w 0x1ca65c481eb03e2 0x17c238826103dd 0x1cb439f80dd0006 0x1d4c3ad87ab0e3e) (w 0xca41b98729032a 0xf6429986c1030a 0x13c40f08f8907a2 0x12f45aa846f09da))) (q (q (w 0x30bc00d824b03ba 0x1ca677387be84c3 0x1da40ca81af03d5 0x1d545b086c10652) (w 0x37a43ed87df07b2 0x984237854b09fa 0x92c229801b16aa 0x2e2439e80dc8e5b)) (q (w 0x97c0f5473d8006 0x16043ae8773162a 0x3854238865b1e2a 0xf0424d8ec5018a) (w 0x11bc2a5872d0f7e 0x114c00d8b5504c2 0x152e2378f090496 0x11bc24a826117e1)))) (q (q (q (w 0x152e2a5872d8982 0x1f743dc8f8509f9 0x37bc0d682110eda 0xfec39e8df5018a) (w 0xf646f4473d88e2 0x1cf41948b510d82 0xfec3948b5504c2 0x784229801b08e2)) (q (w 0x774237824b0a96 0x39bc3b6454b8e5a 0x27146b881ea8e53 0xccc76f82730652) (w 0x2d3c489805f0672 0x11c432d85810afa 0x1edc6d687bf018a 0x1a5c6f88e2109f2))) (q (q (w 0x38d4397875d09ee 0x92c23781e10a96 0x9d40f3457d83ba 0x15f47a4825f04d2) (w 0x13dc1308f8908a6 0x1a5c6f8846f09f2 0xe4a0f3c24b0a96 0x1742130c7950f42)) (q (w 0x1fa4238454b83ce 0x130422b8f811b36 0x92c0f38cb708aa 0x13e4568424b88de) (w 0x32dc22b824b0a96 0x79c22a84c108de 0x152e19a87708497 0x32dc22b82a317e1))))) (q (q (q (q (w 0x92c22a84c11b36 0x114a0f3c46f03ce 0x2222125c4551f12 0x2bfa002c1e7000a) (w 0xa8e2e381e7949a 0x15f64da82b116e9 0x17464388a3f115d 0xcaa396c60f10c9)) (q (w 0x373449a473d9cfe 0x156c2ea873f9e7a 0x196c34d873d0d82 0x3142388e570a92) (w 0x1cec3c980dd0006 0xe3c1c58e4b078a 0x78427884ed185e 0x1d6e00281dd08de))) (q (q (w 0x395a3d5cf3d1b99 0x2e2423883fb0e7e 0x1b0434d855b0baa 0x2fac2378b510d7a) (w 0x37d239fc00508a6 0x154c5c4865b018a 0x1efe24d8ec50ab6 0x77423781e117e2)) (q (w 0x114c1c78beb0eb6 0x31432d475b800a 0x26d43a0855301ba 0xe3c3ad86971c6a) (w 0x7740f0846f08a6 0x37a23adc455000a 0x11bc3edcf09092a 0x1d6c25e84c10fd3)))) (q (q (q (w 0x196c2a48e5692b7 0x1a5c00180c508e2 0x3abc2a48dce947f 0x37400080110032) (w 0x1d9c3a08a3f14cb 0x12544ad84f91c6a 0x78400284c108de 0x1dc251fc75b03ba)) (q (w 0x175432d82af0f56 0x1ace2a4855f0d66 0x1cf423886bb0ab6 0x3c142a4865b055e) (w 0x1eae3db86970006 0x196c35d830f0561 0x1c8c5c485570ab6 0x1a5c71a87930f56))) (q (q (w 0x115c1c7895b09f2 0x1d6c24a84c1147e 0x17a158c00508de 0x291c0f7824319f6) (w 0x3bf43b98003035e 0x1cec5b0832901ba 0x2d541c7873f0e56 0x366c72583c50f6e)) (q (w 0x13c427684bd185e 0x145f581e108de 0x2dd44da473f83ba 0x34540628bf10d2e) (w 0x1154229838f0f7e 0x145f5846f03c2 0x1fa23d5c73f03ba 0xac43d5873f17d6))))))) (q (q (q (q (q (q (w 0x100c2ae473f800a 0x2992201c5490d66 0x395a3dfc73b0ec6 0x11c400187b70d66) (w 0xabc5288f048d67 0x155c76f865b0db6 0x1edc34b86b3031e 0x12540028beb09f2)) (q (w 0x395a157c00308de 0x115c06284710806 0x13e43db8003055e 0x1eac24a800517d6) (w 0xabe158846f0e7e 0x196c35d83270ed5 0x272c5c485570ab6 0xabc3df8457071e))) (q (q (w 0x1cfc27c86970f76 0x78423787ab092a 0x774158800517d6 0xac66b28de8855f) (w 0x37bc23881b31bf1 0x141578beb0006 0x11ba201c46f092a 0xe3c3ad84031f06)) (q (w 0x195c35d46b3800a 0x624055823b05a6 0x1cf41fb8401035a 0x1e347b2876d00f6) (w 0x11bc4e587310e9e 0x7740f084bd17d6 0x63c1c7875b0806 0x1acc2ab878b0ab6)))) (q (q (q (w 0xac203dc2af000a 0x6c423882d907f6 0x2fac359818f00f6 0x125425e8005055e) (w 0x51203dc46f0eb6 0xabc5f5846f0562 0x6b4055cf09000a 0x15246fa81910eea)) (q (w 0x2e242ea85c70d6e 0x12f40f085630ac2 0x100c0ee846f092a 0xabc03d84570eb6) (w 0x6468a4145800a 0x1ec22b81450563 0x11bc3ad84950806 0x145f581dd03c2))) (q (q (w 0x2fc20a2c7ab00f7 0xabc5f5838f197e 0x125425e807b000a 0x2aa157c14508de) (w 0x15246fa819104be 0x1ec0f085611712 0x7742378495097a 0x175415784570806)) (q (w 0x51435b80050b8e 0x12545f581e10562 0x51420181dd08de 0x1ee00282af08ae) (w 0x115c03d8bbf1a29 0x51424a8403055e 0x2fac0ee846f03c2 0x1bec2a3407b800a))))) (q (q (q (q (w 0x3c1c5be8de31706 0x13cc7b788310606 0xbf2055cf0709d6 0x7c20a2cf071ea2) (w 0x202c11484251e9a 0x2340c7897f1c3a 0x1a7c52381af1e7a 0x15240c4865b0da2)) (q (w 0x1cac39a87510f86 0x1eec1e287831cae 0xfec055814509ee 0x115406b80c508e2) (w 0x77423781e10006 0xe2c1c7807b0aa2 0x1dbc526408d800a 0x392c4e58b890fca))) (q (q (w 0xacc73a40ab89e6 0x5160558144835f 0x20fc43381090acd 0x3cb442b42299ea2) (w 0x3acc114882f10f2 0x13dc27c87bb1396 0xe2c04680ab028a 0x7740f0846f071e)) (q (w 0x115406b807b000a 0x1d2c7bd408d88a6 0x8ec3b840ab8006 0xaac16c818f1df2) (w 0x6c45c48eb308e2 0x1ebc05589cb18ee 0x13c42768e4b0f6e 0xe0c7bc8d748157)))) (q (q (q (w 0x13dc4358ef70606 0x6cc19783fb1cae 0xc6f78b6f08e2 0x22b46b488c2828b) (w 0x8a47bc8af68453 0x77443588310606 0xe2c1c780ab0aa2 0x1ec046800508a6)) (q (w 0xabe0ee81e108de 0xb640c7833d1c45 0x31dc0d88b890556 0x13dc27c87bb1396) (w 0xe2c0558145055e 0x11bc0468453071e 0x1ec00281dd03c2 0x142a88f3a811b))) (q (q (w 0x77404684b303c2 0x2adc757874a811b 0x142a48bed1d66 0x236046886a828b) (w 0x20f437a82751251 0x2f44351868d06ca 0x1a042758841105a 0xfbc71d85f0855f)) (q (w 0xac60b384c70d96 0xbf63408f3f0d46 0x395c2a483110cb5 0x18d423880c511be) (w 0xc06e43118f6e 0x392c39d83110803 0x1154229838f0716 0x13c403d800503c2)))))) (q (q (q (q (q (w 0x77423784ed09e6 0x3bc17e4311811a 0x378c18884b3055e 0x1ec002855103c2) (w 0x77423784f3011a 0x11bc1c780aa855f 0xc4425d82af000a 0x6442ec8bbe85fb)) (q (w 0x2cdc6f98d310156 0x1fd440182fd08ae 0x12ec60487b70e82 0xabc0a283110a4a) (w 0x11bc27884f309da 0x23403d800503c2 0x7846f140ab83ba 0x3d2a0c8c1dd00f6))) (q (q (w 0x20da157cb331e5e 0x22241b585510632 0x14046845501ae 0x7740f0807b0156) (w 0xc46797885e85fb 0x100e4448f2f10b1 0x20fa17ec2fd00f6 0x151e41b884115c6)) (q (w 0x12cc2a382af0321 0x78403d80ab05fa 0x1ec444419183ba 0xe2c5b68318855f) (w 0x78441b85510f0e 0x2ac1b5807b000a 0x11bc27c82fd092a 0xabc046819103ba)))) (q (q (q (w 0x6bc78e88648633 0x63422b8f9901ae 0x304c1c5859b07b6 0xc6418886810f0e) (w 0x1254055807b000a 0x64423784f905fa 0x2b6203dc2af011a 0x34c44558f731746)) (q (w 0x22a46f483f707fe 0x1ec23784eb028a 0x234229838b055e 0x51605588af000a) (w 0x64635186810561 0x3acc0d7cdef1be9 0x6c416c42b18366 0xcbc5b78f731e52))) (q (q (w 0x1a2430c89990dea 0x139c1e682b11152 0x1a8c06b85510322 0x78445781450926) (w 0x1ec055846f09d6 0x114c1c78455055e 0x51600281dd011a 0x5141578ceb1115)) (q (w 0xac60778190828b 0xbf641b88af0966 0x2ac17e8ae31115 0xabc0a284b303c2) (w 0x2ae0ee80050aa2 0x11bc002838f197d 0x1603d808d0156 0x2dbc0028f8708ad))))) (q (q (q (q (w 0x2ac27c83371d32 0x784237808d00f6 0x6745bc400583ba 0x2ae406b8113001a) (w 0x20fc4168d9b0f3a 0xf1203dcf1b105e 0x114c06c838b1e22 0x22e2046cc6508aa)) (q (w 0x2ae43188751652 0x20520a2c2b314e1 0x21ac0a28865053e 0x88c0c9429f8156) (w 0xabe2e38b9d0d82 0x21e443381451175 0x4ac0c0829f055e 0x1d5c4e584710072))) (q (q (w 0x23406c838b0f76 0x14632845508a6 0x1ec27684f109d6 0x23445e407b9e36) (w 0xd4406b82e50396 0x21a443d8d9b0566 0x3c6c03d88411186 0x24fa03dc4ed09e2)) (q (w 0x1d5c157883d0dfe 0x30bc1c7838b0f76 0x20bc420883f06b2 0x18dc5d8855e853f) (w 0x8ec12186bd0326 0xd0c294873d0416 0x1e4c32b86590556 0xb6409587570f36)))) (q (q (q (w 0xe43dd83c518ee 0x11c41c58e57007a 0x2b9c06d8453011a 0x13c4276807b053e) (w 0x35a4262407b800a 0x8ee486882f1082 0x1bc214fc3011ad1 0x5165be81450e5a)) (q (w 0xacc172c3651abd 0x114c1c58bf085fb 0x1d9410781bc8623 0x161c1d587211b62) (w 0x36c218cc54911e6 0x182c10782411d62 0x31478888050632 0x1432d8c6508aa))) (q (q (w 0xc6432d420f8a92 0xa6c3e943198a92 0x1c0450388ac8927 0x21e22a3cb7d0de2) (w 0xc642fb8547140e 0x196c6328455018a 0xc661078549000a 0xbf20a2c7010289)) (q (w 0x51442b8a1905ee 0x8a2055c5d10156 0x2ac50388790602 0xc441e1849b0632) (w 0x79a055c4eb000a 0x23042e3845501ae 0x22bc43d82fb17c2 0x8ec05588c310d2))))))))) (q (q (q (q (q (q (q (q (w 0x2ae03d8f1b000a 0x20bc4208d69106d 0xa7c45641459222 0x1dc41688f2283cf) (w 0x1cf435f85d5167a 0x1c5439082ab0f12 0x8a62a483ab0cb6 0x8ee38086ff1155)) (q (w 0xf416c832f0706 0xc040f382291cd6 0x115406c847118ca 0x79c43c422990d6) (w 0x2302114c229140e 0x21ec50383011806 0x126c11488c3115e 0x11c41c583fb1bd2))) (q (q (w 0x1ec055814508a6 0x212a03dcf1b000a 0x1bfc44340ab8eb2 0xabc444414595d2) (w 0xe3c1c58e4b0eae 0x23bc002814508a6 0x2ba20a2c07b000a 0xfdc5b542298476)) (q (w 0x22242e38ec51bd2 0x51411484530716 0x141838846828b 0x1ee435807b028a) (w 0x222a0a2c7091245 0x2884055407b80f6 0xa3464540ab800a 0xe942384229870e)))) (q (q (q (w 0x35c67088b28477 0xabe4fd8ad0853f 0x18c4466823d1709 0x6c5688ad31e26) (w 0x13b427882af0a52 0x2a32157cc2f0036 0xbf60cf85bb0d0a 0xabc14f86ff0451)) (q (w 0x22d214fcf1b0602 0x3c6c06b829f19c2 0xbf4460429f88aa 0x366c157838901ae) (w 0xa7c46188b7185e 0xa7e78d830100f6 0xc046b48ce1114d 0x22da157cf1b01ae))) (q (q (w 0x1ec15780d719c2 0x1ee22a829f1e36 0x2c140808a750019 0x148c245813b0282) (w 0x11ac22788ef0156 0x2154002845501ae 0x3602055c07b000a 0xc94083866d0aea)) (q (w 0x270c0a5817902f6 0xa0414c828d1242 0x13ac1ac830706fe 0x15ba03dc07b0156) (w 0x2ae2dd819b0bc2 0x1ee435807b1115 0x1bba0e1c3650385 0x4241b2890b0ce6))))) (q (q (q (q (w 0x24841bf429f8d1a 0x65c15a88f1055f 0xc0406b82c3058e 0x3c6c03d868108aa) (w 0xc1c37d82288623 0xc6600288468453 0x1ee03d83110452 0xadc083819d0019)) (q (w 0x8a61638df70586 0x252c6d086a71b15 0x32ec14087e11242 0x222a188c6811336) (w 0x335a03dc86b00f6 0x314443145478afe 0x218457f808d0b8a 0x23678d8867105a))) (q (q (w 0x1bd22b3c65d123d 0x15d633982b5126e 0x3640958ed71395 0x166e19a8c488aff) (w 0x22242e8ccb50ee1 0x1bd430b82190616 0x1c4c2ba82c70cbe 0x1dca2bac56706d6)) (q (w 0x272c10f8c770556 0xcbc5b7837906ee 0xf143db859b0aea 0x13ac1e885291c96) (w 0x114c27684f10a46 0x176674588308aeb 0x17dc4428a4715a1 0x197c0d581cb0dea)))) (q (q (q (w 0xacc6ab836305d6 0x10641e88575011a 0x159c0c681970bb2 0x13c427582c305fa) (w 0x6c1c480d709da 0xdac389845508a6 0x1742046c5231e36 0x15fc41f457596aa)) (q (w 0x1edc42c859b0aea 0x13c41e885291c96 0x1764229801b09da 0x23478d845505ee) (w 0x15fe2cd8574811b 0x22222e8c8531086 0x15d642c859b0aea 0xf4429487b715ae))) (q (q (w 0x23422984ed09e2 0x342458c808a53 0x204c6b68101020e 0x18d62ea86c08bb3) (w 0x1dc47c4865b0d42 0xcc41b781bf0b02 0xab45b78def066a 0x1cec3b180dd0006)) (q (w 0x13b42788e4b0f6e 0xe2c441469f8036 0x1ace03e80328d43 0x1a7c79346bf833a) (w 0x176417e84710d42 0x113c2948533030a 0xe2406b800508d6 0x148c389845508a6)))))) (q (q (q (q (q (w 0x1ec046812306d6 0x176634f84708a53 0x1a7e360836f11b9 0x17642e846a19be2) (w 0x174627684f10f6e 0xf646f8869f0a65 0x214c2e8c5d107a2 0x114c18282f9129a)) (q (w 0x234294869f8246 0x23603d8455000a 0x3c6c14f85d11085 0x13ac00281e110a6) (w 0x23403d845508a6 0x4ac76b872283c3 0x15fa14fc18301b2 0x20fc41685298bb2))) (q (q (w 0x13c41e287b7053e 0x1746229801b09da 0xf447458cd11071 0x260416346d18716) (w 0x1744159868d06ca 0x35c27580050da2 0x23403d845508a6 0x1afc006408d83c2)) (q (w 0x2054080810700de 0x113c2ba81851bee 0x115406b852308d6 0x15d235fc4530712) (w 0x143db86bf0bb2 0x115422984ed09e2 0x23409181e100f6 0x176666888608aeb)))) (q (q (q (w 0x1a8622983d90d41 0xf4429985d91112 0x115406b85750716 0x2b5c0f0807b08a6) (w 0x1a84416408d811a 0xf447458533107e 0x114c002869f0ba2 0x786046807b08aa)) (q (w 0x15d617c82f71e35 0x3a2c14f83d10789 0x174622a84530036 0x13b427887b70a51) (w 0xe2c66888b68a53 0x114c06b869f0a52 0x21a4461884110aa 0x174422a800503c2))) (q (q (w 0x78603d84f109da 0x215442081091bed 0x11ac2278575011a 0x115406b8523000a) (w 0x1ec27884ed0ba2 0x358c735408d83c2 0x38545aa8ed71642 0xcd416c41e188e2)) (q (w 0x37d439b803d0e3e 0x1dcc3de452981ba 0x196c19a85530b02 0x17660628b6f1bde) (w 0x13f435087df0afd 0x39aa2bfc3c1077e 0xdbc16c803d167a 0x176429481e10256))))) (q (q (q (q (w 0x3b145a88e1508e2 0x21647848de90936 0x1154229801b011a 0x21620f0c07b16aa) (w 0x23403d81e10afe 0x14a62db8d2683c3 0x6fa0f0c1e11111 0xb5c19a857f8b02)) (q (w 0x2345f845d985aa 0x17dc31888b28d3f 0x65c65189af0dfa 0x229c34a868d0586) (w 0xf441ec8df1116e 0x3c6c6ac869f0716 0x115406b808d09d6 0x7842ba82b308a6))) (q (q (w 0x1456b88548d3f 0xbc465146a183c2 0x3740608da7001a 0x1bf409182b301ae) (w 0xf143a08881110e 0x6c04684eb07f6 0xa8c34f86a108a6 0x78422a80d70aea)) (q (w 0x22da046c88b08e2 0x1a846ac808d15ae 0x1a7c0f0845501ae 0xb1c3428882811b) (w 0x115406b808d0716 0x7842ba82b308a6 0xdbc1b98244811b 0xf401c803b0256)))) (q (q (q (w 0x1ff43b684710c0e 0x154c32d8db10ed6 0x2d5406b82a3041e 0x385435e84530036) (w 0x32107c45501b2 0x327c48542458226 0x20c40ce820f116e 0x1a1416182cf1e36)) (q (w 0x115406b8575058e 0x2b5c445420f8566 0xf0c24d8ec5041e 0x23603d81e1011a) (w 0x44c107c8c90019 0xacc48581190787 0x230c00288530937 0x2360f08575011a))) (q (q (w 0x78627884ed0ba1 0x234351897d1101 0x222c03d883103c2 0x16ec2ee856e80f7) (w 0x17641988d9c83c3 0xc0628b6f08e2 0x1a0411445d181ba 0x35c235844f060a)) (q (w 0x23444586a312fa 0x1ee22a807b0632 0x1bc4046c25902f9 0x2b7c10c868906be) (w 0x17661b38cca8453 0x1b2c04080830be1 0xd9c70045f182ce 0x99c30646078d12))))))) (q (q (q (q (q (q (w 0x1764114469f8c62 0x4ac76b8c168453 0x1afe41f86a181b6 0xa7a350c6a1105d) (w 0x23fc350883101b6 0x12f424a84b30d7e 0x13c460484bb0a4e 0x41c107429f80f6)) (q (w 0xc14350cdf70202 0x1afe06b846b10a6 0x2114158ccd30561 0xd9c68546d191fe) (w 0x3c10c8095001a 0x17440a581491026 0x17ac42888431b1e 0x131c365816319a6))) (q (q (w 0x1a0435181230322 0x1afc27580d70da2 0x12cc002844f053e 0x12543db84bd0a46) (w 0x30243a087670976 0x20fa14fc4f100f6 0x2b9c41745d195ce 0xddc2a382d28d7f)) (q (w 0x18c415583310c1a 0x99c13885c50ee6 0x20b478f892b0d96 0x1a0447f86bf15ce) (w 0x12f425985d10d46 0x200c60485270a4a 0x12ec24a84f10f6e 0x3bc350454780f6)))) (q (q (q (w 0x1b422e8c853060a 0x24cc12d46a181de 0xd9c04a82ab0662 0x99c40987730bee) (w 0x9c4318821904ba 0x21440a5892b1b1e 0x171471d8cd31086 0x131c36581630322)) (q (w 0x1a8434086a301de 0x302414f85470ba2 0x12cc002846b089e 0x149425e84f10a46) (w 0x3c6a14fc07b0a4e 0x378a24dc5750936 0xb3c24d81231e5e 0xa7e03d84bd053e))) (q (q (w 0x126e03d84c10fb5 0x3c4445f869f0629 0x1f743f18f170fd6 0x11ac0f384fd10f2) (w 0xf6c45684b309d6 0x36424a878707a6 0x1e1c1eb845701b6 0x126c41f847107f6)) (q (w 0x3c6c03d8495089e 0x364788860c83cf 0x115c3f5823d01b6 0x1f743f18631062a) (w 0x1e1c27e83d307ae 0x3dcc23885c507f6 0x12cc4a08ef70d96 0x1ac414f807b092a))))) (q (q (q (q (w 0xa7c0f386810d46 0x2224158884683cf 0x13041eb845701ae 0x125425980051bd2) (w 0x3c240f3829f00f6 0x79e193837680f7 0xa7e342819f0a51 0x251a158c0950169)) (q (w 0x31c5d9449b821a 0x131e0a58218818f 0x14a60b381630102 0x21e42a3c79d0019) (w 0x15fc32d45d190a6 0x1a140cf8e488aff 0x1ee03d888a8d3f 0x17c2157c14b055d))) (q (q (w 0xb1c1618673033e 0xc0442b45f18d02 0x1ec23746a18aea 0x1afe3328a6e80f7) (w 0x2222368c517175d 0x1a6424e4715897a 0x1cb6505800c893b 0x3532398c5fd0c6d)) (q (w 0x99c1bc47358566 0x29dc10c4267866a 0x1cf611f81be8e77 0x1ea39fcdef16de) (w 0x19cc492474b9aee 0xb1c2f881970116 0x232434082c302ce 0x281c2288a868be3)))) (q (q (q (w 0x51441c883d0b8e 0x35c41b882d1ab2 0x154c5f1832a8eb7 0x26d447483930baa) (w 0x1cb23b5c69708a6 0x1dac259872d9192 0x1e443cf89cb006a 0x13dc3db87830f76)) (q (w 0x36406b8df109f2 0xc6434b875b01b6 0x1cd23adc07b0e96 0x1c8c43a80350786) (w 0x38d406c80db1e22 0xc643ad882f10ae 0x114452f43c380f6 0xb0c41c818d140e))) (q (q (w 0x51441e80d719c2 0x58a3adc697106e 0xb64259832f055e 0x36c391803d0ed6) (w 0xc643ad847101b2 0x1e4471a80d70e96 0xf0c3c1879f0f6e 0x13dc34b8df109f2)) (q (w 0x3474439475b80f6 0xaa432c82d913c6 0x36c3918c77007a 0x1d6c417847101b2) (w 0xc6406b83c31c6a 0x1ec34b8df109f2 0xabe47882ae8787 0x1d6e1618163032e)))))) (q (q (q (q (q (w 0x1dae22a84b30632 0x23c40bd804702f1 0x394c0ff4047855e 0x17dc0e6859d076a) (w 0x346c36d88630f13 0x2a2c74a837f065e 0x21940238197051a 0x11ac42f800d028a)) (q (w 0x3e42a3869709d6 0x1dac03d831901ce 0x20ea2a3c3c30e96 0x3a5468d86db0f12) (w 0x65c1468d651516 0x39c00680470436 0x51441e88c90eb6 0x11ac2a380c7106e))) (q (q (w 0x13dc275874b0632 0x12cc34b8df109f2 0x11e03d83c308aa 0x86400681191535) (w 0x58c0cb814b0292 0x12cc16185671192 0x8640cb8e94828b 0xbbc174836106b6)) (q (w 0x342a3c1c90232 0xacc0a280e701f2 0x11c41780c710ae 0x11e18c83c308aa) (w 0x21aa0a2c2af02c5 0x11e18c80470602 0xdfc1f682990115 0xabc478814502be)))) (q (q (q (w 0x5161618197033a 0x29b42f842af81ae 0x1a047b382c70ce6 0x35c157887110f2) (w 0xc463838310855f 0x22b21e1c837107e 0x17421f6c85f17f2 0x219c1598f470226)) (q (w 0x159c0cb819d18e6 0xf0c06383ed0586 0x32c48d43ed800a 0x1c5c0ce800d1242) (w 0x302c3ce83510566 0x219a2e8c85f115a 0x97418a45f18622 0x2f8445f871708aa))) (q (q (w 0xfb42e885f10622 0xc643a58047055e 0x11c15783c3018e 0x355a1e1c3190e96) (w 0x72457043ed8d02 0x32406581788ba3 0x65c5ea85d1001a 0xfb41598e4915ea)) (q (w 0x21e434080c710ae 0xc6415783c3105e 0x32e02384eb0e96 0x7dc045842d0179) (w 0xcf42bf41f7832e 0xabe16a82d70daa 0xaa416581fb03ed 0xf3c1e6809b055e))))) (q (q (q (q (w 0x1c8c38c83c50ec2 0x5f20fbc00d006a 0xaa404e82d5065e 0x48416583cd0432) (w 0x1c0ce8087010a 0x52c0a6814903ee 0x1a047b3816702c6 0x21e406b80d901b6)) (q (w 0xc0423880c710e2 0x13ac002846b1222 0xb3c03d84f909ee 0xc6402380cb0d42) (w 0x862023c46f0e96 0x3bc0a240cb864a 0x1402388ef0632 0x4860338e04808f))) (q (q (w 0xc52023c04710d5 0xe34304845304e2 0x1c643b488051c6a 0x6fc3b087670f0a) (w 0x160c12082ab007a 0x11c470f82d505b2 0x2dbc27c84f709e6 0x6fe002807b066e)) (q (w 0x14228838f1d71 0x36406d872283ef 0x7de0fb8ab083f7 0x37c471a84f708aa) (w 0x15f2157c07b0d2e 0x36c2288ad116aa 0x13e427b82af01b2 0x1a5c0238df11c6a)))) (q (q (q (w 0x3143c0438d80f6 0x2d544da85530cb6 0x1a5c00d845115a2 0x83c18c43c38f6e) (w 0x15d442c81190226 0x64631445190b2 0x20ec2a485610aba 0xd439645619072)) (q (w 0x114c259856103f6 0x13e427b80050786 0x38d43ae86971be2 0x1cd46ac807b008e) (w 0x24e2002c3190aea 0x1c8c060820f0ace 0x20e441d838f0756 0xe3439a8d590566))) (q (q (w 0x38d418c800508ae 0x15d4228807b08e2 0xfb441f400590b2 0x1cd44c388ba8183) (w 0xe3601a800d0226 0x232406c81fb1e22 0x11464c388b487db 0x2adc2a4838d075d)) (q (w 0x36c1f687b5078a 0x13dc06088c908a2 0x35642ba807b09f2 0xf5c0fb83c4871b) (w 0x13e427b845708aa 0xe3418c41f780f6 0x1442c80c103ee 0x1618c804708e2)))))))) (q (q (q (q (q (q (w 0x58c161814b122d 0x6fc02340c19552 0x151a002c005037f 0x20b458f82b30aea) (w 0x7dc157845683ef 0xf5c279878701ae 0x115c27c84f708aa 0x20c20fbc07b01ae)) (q (w 0x1406b81f7018e 0xf0a002c319008e 0x2f0a0fbc6971be2 0xeba062c003018a) (w 0x374000801912de 0x21646ac8883018a 0x1eb434b84710246 0x7dc27b84f90f0a))) (q (q (w 0x37c427c84f70632 0x1471a87410d2e 0x302023c07b008e 0x12cc42c83050212) (w 0xc64275804708aa 0x100c0024047800a 0x6fc00280ef008e 0x11e6ac8858800b)) (q (w 0x244a002c00508dd 0x39341ba407b9dbe 0x10ac2a040c18db6 0x8620dfc703018b) (w 0x21e20fbcbd513a2 0x18ca157c7090e06 0x1c1c43543198c02 0xf0e033800c871b)))) (q (q (q (w 0x6f60de87630f75 0x4ea1f6c3071ad9 0x349401944038212 0x89c5c044518ade) (w 0x158612c817a8a8f 0x16522bac19b0e39 0x2514163457d8c26 0x15fe15b80e70292)) (q (w 0x2e2a2e8c50f037d 0x16ec2b645f180ca 0x9240be46a18bba 0x1c6638e82188dab) (w 0x1c62396c3e5073d 0x8241238d5d1516 0x27ac5034719840a 0x1d6e03683c28e97))) (q (q (w 0x1c623b0cd950ad9 0x25c418c4719833e 0x1d9e01e8e6a8633 0x15c42b6802f1b29) (w 0x1e0611b82188ed7 0xb1c16182b5122d 0x17c614785f08f0f 0x1e262fe81b90b0d)) (q (w 0x18ca3c8c5cd1cbd 0x1bd21fcc63907f2 0x306456f47938c3e 0x1c663ad87188f3b) (w 0x1d6e30c86891ba5 0x1bd2153c5f7054d 0x1d9a3cfc17d04b2 0x11c423782d707f6))))) (q (q (q (q (w 0x1efe525800c8f57 0x8143e1c24703b5 0x6ac16b47d38412 0x130425c89348fb7) (w 0x1fa611f8b8e8fbb 0x5fc4c647eb85ae 0x1ff61b082f28feb 0x14fa405c4310a89)) (q (w 0x5340b048138a22 0x21161d58de69087 0x152a153c3a5054d 0x3b44fa454b8662) (w 0x23261388e2a90a3 0x187420984151351 0xd36674834c91bf 0x190455d48ef8dde))) (q (q (w 0x1bb42098b08921b 0x1f8447849178d46 0x27523f0c99b0706 0x60468f491b8302) (w 0xbac4e68ca0923f 0x249637989ec9247 0x24a642585b1114d 0x211a499c67d1a11)) (q (w 0x16b4453493795aa 0x186c2ca49399156 0x25162d88838927f 0x26b24a3cd771101) (w 0x24bc53d84b30cde 0xf324a6c67d0bba 0x169c458495b8bc6 0x3034144496f9166)))) (q (q (q (w 0x8644f0893e9303 0x18742ca493f8d12 0x1a9c1e6821913c2 0x28ca4c6c6670d4a) (w 0x544258428b8516 0x266e6d9821882a3 0x17a4d6c5a517d1 0x134c365405f830a)) (q (w 0xd7c48144d38d4a 0x1a9c5cb82189207 0x2f540be49af8cde 0x27462da8c98939b) (w 0x266a20ec41d0a61 0x266e36585eb17aa 0x294a3fec1d10ff9 0x17ec74e49e38c36))) (q (q (w 0x4240468a0893d7 0x1a443fe408d86ca 0x34c256844c8ffb 0xae44d5832501a7) (w 0x12b62428a22864b 0x39e2404c2b31011 0xbfc24d49ab8906 0x1cd617b87348937)) (q (w 0x1c6a4fac2ff1bc9 0x147c518471b8df2 0x28863428ce29433 0x29b2511c7011c21) (w 0x19f43504a318d02 0x28fe3488b968d43 0x396a3afc51d0ebd 0x1a3c6154a4d8b56)))))) (q (q (q (w 0xc46180831094cb 0x512536c50b1d4d 0x186446f41458602 0x29c60dc8dde91bf) (w 0x263239fc0030e7d 0xfdc1fa498d8cde 0x266e33e899a87eb 0x314a49dc6811275)) (q (w 0x119c2b48cc7000e 0xb1c33986cb0cf2 0x3f4161868109ca 0x28865108dc294ef) (w 0x282a536c48714d9 0x16b41514a8781c2 0x2a3607785668547 0x2a6e333867305e5))) (w 0x2aa62ff85f91cd5 0x7da558c2270c65 0x245254bcbd5152e 0x91596f6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,6980034645),(22,1026874047126118425),(24,604185167070210948325298184340),(31,118207634620548),(35,125905423990838),(36,1035923583082487951),(37,126457663250575),(47,653661659592031801468912713732),(58,92369178460297),(59,1080969475564830864),(61,14905541237436853002284),(68,120960037789844),(70,77078245453459833969107097),(73,981896878684758151),(79,8302021206160155213958),(82,5476443726140886613743508215889926),(85,1085493417432424617),(86,1148557009576927452),(96,7423676388582859890083266424193084),(97,1080994217999442092),(98,9445818456959444811983),(99,391859900516605972),(101,9224227818652189425818),(105,117661972979867),(111,1148557009375387838),(129,100615582834820),(144,828755250437587079),(158,7969880750134456926341),(162,12953395348),(163,30829748429675369062522886),(168,9224371956933029675195),(200,1148557008503013524),(215,2029312998089439625220),(222,222852783928999253625931096070),(223,9335137992517187502287),(225,9408668240540165546134),(240,9335137994714465509540),(243,562985691710447648),(251,999899734268543126),(253,1842018978516606982),(263,101166412349574),(264,220455974060076),(266,1099003665954832552),(276,9445881515600564813974),(285,1630295),(290,100615448477828),(293,3689763195391356551244),(296,77077507516117049700319382),(298,76473561164703732423573598),(300,131957436235919),(304,1436703261813415940),(307,508942495712141344),(309,16980353120),(311,292766964148076561),(319,14295408774),(324,132504104681649),(325,1085481871150817416),(335,127008962543785),(337,6789068420597026693212),(338,131956429430928),(339,1044962118283944007),(343,1157557610485874752),(344,792729751416569992),(353,12349374612),(358,1153060605781278868),(370,9408879910273146044582),(372,855785096552431766),(376,12349448325),(382,8892362075607160660116),(392,139103321989289),(393,139104396026081),(394,37480869840641306955325488),(395,53880029634598),(396,4686022496006420889647),(400,9076897086833086128283),(401,192970331111500),(402,5071206585475893846513996392784055),(415,69825297129531),(416,1432213955031851062),(418,1153060609204125883),(420,106115691372716),(422,1148557008569901247),(423,120957890101393),(427,557135889458781340596358414471),(430,631423777755100320911433457798),(433,140200551833772),(446,53332421550148),(454,141304224555072),(481,761192459464155268),(482,224306412503116),(502,554661822953488520715588255892),(506,5839134799),(508,508966138500735024),(512,1243006692703133700),(513,972878686863958164),(526,436900846203306001),(528,563003284902903825),(542,125905424031891),(543,495452590638030889),(552,5111761501465224958596606862622853),(560,990910679573102740),(564,9261364524272049627284),(570,633902377916805766566206816407),(572,999917878962077846),(575,1035932930072174726),(585,1153054008711504041),(587,563017030409134125),(588,990910679573217428),(589,855784545856987271),(590,563001636642578458),(597,9371954918370892693659),(598,999917329071923353),(610,1008875592206434328),(611,11678351515),(615,9445872508950864920789),(617,139104597410011),(656,76775054650753708889129102),(660,120957957210257),(661,1157494381789184064),(675,490927547849588782),(677,1819489987813892140),(679,75566940623003356736667826),(682,572025876515348512),(688,8855513642150263242906),(691,16577396884),(695,1062977070777794724),(698,9335097462319832473769),(702,74357830281905344559308966),(703,12349259923),(709,633902377325937933076073472041),(715,125358822826131),(717,35737819275296),(735,128108541542441),(744,1139543211977179343),(748,1153061707238989974),(758,73752924623204367514050724),(760,95119098388615),(771,1148555359436914863),(790,67708037221178442230464662),(794,563005484933021741),(805,77380661380311127124476073),(846,69826371084375),(847,15369429161),(848,9335137994716478775460),(857,7231862348606625349765),(858,1148553161084747969),(863,137455396700347),(865,1148557009375502556),(868,140754468831452),(870,1098984423897112724),(872,17114587340),(873,125359091261650),(874,999896435800588430),(888,1153061708313116862),(889,125355601207437),(906,138544975421525),(907,12953510064),(908,76473118411300977612365970),(909,9408979023553701355727),(910,9335097462319832473764),(911,213858904293420),(912,222652312633348),(913,224851335888900),(914,945840594210685075),(916,36876001084429078507143212),(917,3252489),(918,121510263562372),(919,3350793),(920,4169432591649823129647),(921,3318031),(922,127005875314838),(924,9003002018100078477460),(925,120957957406868),(926,10847144917140509089798),(927,1324114369231257619),(928,3350805),(929,3689731631706561101828),(930,572024229395554336),(932,3318043),(933,37783101313563761207640132),(936,3350817),(938,3219749),(939,3252517),(940,1148541612990865556),(941,9408979015306290381007),(942,3350821),(943,140204713058519),(944,604184865318429938479120285828),(945,3252519),(947,3763487110842963607556),(948,216057927548972),(949,73753035317191154599231637),(950,217707194990636),(951,106115287662616),(952,222105241501740),(953,224854020571180),(954,468396903785209861),(955,141304359002224),(956,33853944789827131569438764),(957,468430992873758767),(958,1153060607593054356),(959,6715182364560563404854),(960,12483657775),(961,213861052039244),(962,216060075294796),(963,1098979475826483348),(964,4169432591651031146543),(965,68726053888055),(968,37783101318059662709833774),(969,77078245480477032680243375),(973,3350847),(974,9445881518900375175340),(975,631424986976148929156377723030),(976,3219781),(977,3252549),(978,968380035508920470),(979,3318085),(981,3763527634444255117316),(983,3252551),(984,3285319),(985,3318087),(987,222657145061452),(988,218259904036963),(989,217709342736460),(990,224307217989731),(991,74356280539203979342659716),(992,222108194734179),(993,1035927981732978822),(995,1085469776657350801),(996,69826370846779),(997,3318097),(1000,968378385771675814),(1001,574473698252265855907775185030),(1002,596753900130835802982527934599),(1003,9003042530151397212294),(1004,1085481321462112396),(1005,11207630898),(1006,37782363340203724858834988),(1007,3318111),(1008,1153060607928836280),(1010,864760401983094808),(1011,4612172464368527114300),(1012,4648867771589668995111),(1013,38083524784862569146236972),(1014,572019281996062790),(1016,8855504625604421525673),(1017,3285357),(1018,508942496047505425),(1020,15301681193),(1022,1040432131183337622),(1023,8560329705973257527462),(1024,8560329705973257527465),(1027,77380144857964065217847501),(1028,125906363555973),(1029,9445818456959310561485),(1030,508942496181723153),(1031,1080989267109158966),(1033,1153061707440685272),(1057,120960977109132),(1058,31133160660864922755940356),(1064,120956547899525),(1122,1107989974287310998),(1123,101166412365957),(1124,2292073234949162710815533139550214),(1125,69827377741886),(1126,68725651152941),(1127,468430990793433126),(1128,69825297104947),(1129,1071984270166614182),(1130,572024230469492798),(1131,15301746793),(1132,1153061708313116883),(1133,1080989269122424916),(1134,8254898231),(1135,8818584112559428124822),(1136,15101321420),(1137,9371810785588281720979),(1138,9408839395470833500310),(1139,140202162692249),(1140,69827377725500),(1141,1204364),(1142,10268893316),(1143,633902378470293669817414828225),(1144,12953575596),(1145,495453140528439366),(1146,1148557009576755393),(1147,1013430876733325465),(1148,77077913186856835860447374),(1149,4649007398023202455628),(1150,1153061709319930076),(1151,140204712886465),(1152,1148557009576796380),(1153,17114325164),(1154,119307280056404),(1155,508967237945262128),(1156,119307280056406),(1157,1148519072331612310),(1158,9408947495606993559729),(1159,69827377872990),(1160,101709120864280),(1161,69827377872958),(1162,9445881522749270032589),(1163,9445881522749001294014),(1164,572025878461554743),(1165,53329065615377),(1166,1026943867390058592),(1167,436871705521192977),(1168,106115355779241),(1169,5192905994554511962464472683397288),(1170,9261364528666874380429),(1171,631405037375556267319692230688),(1172,1026943871617933408),(1173,5132068673492159736476835082797088),(1174,10268876884),(1175,1153060609002873052),(1176,140754468831411),(1177,9335137996365948010660),(1178,3320765255823988736044),(1179,16107503721),(1180,1080989269927731296),(1181,16980050067),(1182,134154714284179),(1183,77077581330138582339649705),(1184,140754468946140),(1185,120960709206169),(1186,1026904284970950680),(1187,15033426007),(1188,131956831232101),(1189,9445872510600199151790),(1190,9445872508951737442389),(1191,105015844151461),(1192,140754468700371),(1193,1153060609002799309),(1194,140754468872397),(1195,1080989265095893016),(1196,571992890495336480),(1197,1139543212782469326),(1198,140754603188437),(1199,945853788350218387),(1200,945856537129287827),(1201,134152768118932),(1202,134154714284215),(1203,139102516601001),(1204,1031425481684189317),(1205,9003002016999425736852),(1206,14429986999),(1207,1080990369707794532),(1208,69827176046639),(1209,1013428677844189334),(1210,69825498669118),(1211,63777626210742464689619076),(1212,1139534415481462938),(1213,572019281996005438),(1214,140204713132257),(1215,59380540940324),(1216,9445872508951535820977),(1217,7932928714643804045462),(1218,139100570402964),(1219,139100570443924),(1220,127007486173270),(1221,571992890495352870),(1222,76473819401112418329657513),(1223,972878684850552965),(1224,74357940935341591244529842),(1225,201766424133708),(1226,33854018585810625662386222),(1227,572010484829003831),(1228,9445881522749001547998),(1229,9335178527112722571438),(1230,2140029502323630850052),(1231,623995533130310267332200071364),(1232,125359091261619),(1233,37783101313563761207377956),(1234,16980336855),(1235,9335097462319832735908),(1236,76774980764688875326193806),(1237,1139534415213011077),(1238,486445391383175204),(1239,626473529050466816413817823404),(1240,139100570443909),(1241,999917327528108167),(1242,69827377856604),(1243,76473634987712128990462130),(1244,140753663172791),(1245,8855464076159572877366),(1246,633898146676441616215547707565),(1247,9445818464106941382829),(1248,77078319244940828349309135),(1249,140204578291884),(1250,563017031214440493),(1251,38388007008284184792236081),(1252,130300517498972),(1253,218254266122244),(1254,999899734134145166),(1255,140750441799847),(1256,9003096605238333579428),(1257,131956697178221),(1258,22542136057873),(1259,201764276387884),(1260,563017029805252677),(1261,74355948497810652302508182),(1262,81919790981188),(1263,134152768118948),(1264,1040433780048076967),(1265,9408884439714383716527),(1266,58337459770249213264109617),(1267,125906430910637),(1268,4058752127206357917734),(1269,34156250045217882449068076),(1270,138005085192340),(1271,140202498285778),(1272,1062946280693858449),(1273,79172421296209),(1274,8560113501852780404871),(1275,134151425654835),(1276,9408965512754617868478),(1277,508960089911697440),(1278,13221199957),(1279,13826097307),(1280,1148557009375518910),(1281,1004420926618452022),(1282,8560320698775009263749),(1283,563017031214735452),(1284,1148555359906676919),(1285,14765162643),(1286,936845491127328910),(1287,8892267487367984693388),(1288,8449599696438547349637),(1289,960679253549839124742575448108),(1290,14295687315),(1291,1148553160883421371),(1292,140201625510042),(1293,7674534665130284777605),(1294,139102651064473),(1295,14765744276),(1296,17181941973),(1297,1148555360443572417),(1298,113260906021007),(1299,292766963879641105),(1300,8302025743849005637831),(1301,9002984003701568995476),(1302,9445818464106941358256),(1303,117112149426308),(1304,139105000104161),(1305,936845491261546632),(1306,4685981958661636603942),(1307,77077544414117043620905126),(1308,74357239914028594649227462),(1309,9076811514592278274246),(1310,972895730301067411),(1311,8892375605650314944687),(1312,1098999269653364932),(1313,79167588868105),(1314,9445881521099733999806),(1315,495453140528439334),(1316,15053047628335000698926),(1317,9076694401758298259591),(1318,463901001410486280),(1319,1144046262788087982),(1320,38387490413869084560539692),(1321,8781695141208258961583),(1322,140753663172792),(1323,9445818456959444779215),(1324,1153045214162247888),(1325,9445818456959042117839),(1326,84122774061188),(1327,4612194982366663966756),(1328,972878684850667653),(1329,12349374617),(1330,70126220933327874010955926),(1331,8781474434586324025489),(1332,138005085356180),(1333,121504558719036),(1334,1040455223410622617),(1335,137451705688242),(1336,468430989786751023),(1337,9076811516241478590614),(1338,12349153413),(1339,16980287672),(1340,15435898921),(1341,1153060609606951141),(1342,7084297404314439647286),(1343,9076843046387410083975),(1344,118761551495321),(1345,122604070346814),(1346,572025879736934494),(1347,14765203603),(1348,4686036002406786629717),(1349,15235219620),(1350,16577396889),(1351,118211795779737),(1352,1153060607929024717),(1353,131956697014313),(1354,8523224525002509566087),(1355,999899734134145169),(1356,9076874545743393079471),(1357,1130507972356915350),(1358,9335183005970855198870),(1359,1040435979876753558),(1360,9408852906269715611798),(1361,4685981960860727042096),(1362,9408965512753543889007),(1363,1080943079768596521),(1364,38387564236863727164506116),(1365,1148519072331563158),(1366,120957353230469),(1367,56631627399206),(1368,4169459613796068098093),(1369,1139544861982818427),(1370,120960709206212),(1373,9408947495607329104049),(1374,6494006100305684603015),(1375,9076897086833086054523),(1376,131951059410985),(1377,1139534415213011092),(1378,1153045214430691423),(1379,1085494518219399313),(1380,9076870068535266418886),(1381,8855301925678172479529),(1382,77380661402831873436532908),(1383,140204578554060),(1384,3689754181594427990020),(1386,16106987561),(1387,17114259609),(1388,9445881516150925017260),(1389,140203907358904),(1390,9261364533069014925476),(1394,8117540287059971850372),(1397,4169432557562009690129),(1398,532369834232725859626782916743),(1399,131400163344446),(1400,1098968473193078805),(1401,860283745827127432),(1402,134152768077957),(1404,1747442840008957956),(1405,1026941672595169428),(1406,1026941673668935828),(1407,4612172464368527310884),(1408,508960090381459488),(1409,69825296998447),(1410,972878684850651271),(1411,68726725025851),(1413,972895730905170070),(1414,134153372098724),(1415,1153061709319692478),(1416,558479892791279660),(1417,106115355779217),(1418,1315111021287088132),(1419,106115221553215),(1420,4058752127208773836841),(1421,1837530776884428881),(1422,572008835897319450),(1423,1220742),(1425,140204712845505),(1426,563003285440167968),(1427,9261373529272213880982),(1429,119860458823823),(1430,68725181653069),(1431,4648863265240792809516),(1432,17114185900),(1434,104466155225230),(1436,14967038078),(1439,1026918033095172228),(1440,508942496047636512),(1441,563003286044188704),(1442,122604070322238),(1443,1098976177224319109),(1444,968371786755506323),(1445,1761427),(1446,572010485097603104),(1447,88255422205017766615908356),(1448,68725584339004),(1449,14429503620),(1450,68725651284027),(1451,968388280906293384),(1452,4648867771589467684908),(1453,37480722248671019093557292),(1454,139105000063189),(1455,563012082607079492),(1456,1819489987478298665),(1457,571992890025566240),(1458,126459138875433),(1459,1842018979590438937),(1460,463926291654434857),(1463,4161200147),(1464,1098999269854716114),(1465,139102718173394),(1467,134152365383813),(1470,106115690905654),(1471,633902378470248625024578281678),(1472,288263915149049900),(1474,4612172457768974139436),(1475,30239925542919),(1478,140754602696880),(1479,4648867771589669011500),(1480,9002970480255283003544),(1481,14429986870),(1482,9408965508355497582782),(1484,108312969494662),(1485,563009333223677990),(1486,37783101295547713162223652),(1487,9408974517205159870566),(1488,3837386676580274069545),(1489,140204713058477),(1490,9002875891468700156052),(1491,1004420927289540672),(1492,22542136057863),(1493,140203907358896),(1494,631425591586592153365460287678),(1495,140202699604172),(1497,450407797197316116),(1498,140750441808044),(1499,14295769271),(1500,572024229395554366),(1501,167679415926828),(1502,1824013929413140486),(1503,3984965149810598518789),(1504,118209782145156),(1506,4685761259737088188460),(1508,378313914779222020),(1509,9408979023553701462238),(1510,140204712927415),(1511,9408947493957323702462),(1512,1148557009375445175),(1513,9076798001594171441302),(1514,12819292332),(1515,9335151509363248971948),(1516,9408947495606255362220),(1517,9408979020803647135934),(1518,499956188252192823),(1519,1153054008711561361),(1520,132506252222647),(1522,382828510462550021),(1523,247725470584791078),(1525,68726255427661),(1526,463926292258414633),(1527,1837515932202229766),(1529,572025878461669447),(1530,3837386691975785865248),(1531,936845489248256133),(1532,139101174423700),(1533,77379185420048368298098742),(1534,73752887684684622807072900),(1535,1135029716073300092),(1536,15089684372816524361732),(1537,132506252222648),(1538,77380661380308928101482672),(1539,486445941273698372),(1540,1837521980522930254),(1542,1153060609002873019),(1543,3689691126247949647876),(1544,9076883578782177681577),(1545,468429892825489444),(1546,633902378211985201893505482950),(1549,1824027674583752780),(1550,1783495277937418316),(1551,12913288357382778961998),(1552,122610177990860),(1553,14967038156),(1554,140202162454711),(1555,4612194982366664065072),(1556,1130537659237957780),(1558,9297978721614351212598),(1559,68725986992196),(1560,9003038026553112084628),(1561,68726725247067),(1562,562985690770808864),(1563,633902378359595187678180262094),(1564,8523395679932774531204),(1565,120960037585041),(1566,1085481871150817420),(1567,1148557009711145135),(1568,14295695538),(1569,792713258406576263),(1570,1144046262788169902),(1571,1026922426577371176),(1572,292768064330915872),(1573,134154714235044),(1574,31435871794158843363450912),(1575,132503634845865),(1578,1468220762757849127),(1579,1643868844672458756),(1580,33853944789819434383802372),(1581,277331515718272872864387997757),(1582,468430992672694351),(1584,1148538315999994054),(1586,454914145603756037),(1587,42374132388109497791028127430919815206),(1588,131407076188294),(1589,1013431426489106636),(1590,123709890928846),(1591,33853944789819433645621292),(1592,571992890830938144),(1593,1139534413736378516),(1594,9335065929974743072916),(1595,47832447205383),(1596,10402971780),(1597,1148550411634352305),(1598,126457663250569),(1599,8892375604549394137252),(1601,689131017068421252),(1602,508960090381090833),(1603,689131017068421254),(1604,8855513613009849483408),(1606,4058752127208975163439),(1607,936845491127328904),(1608,9335178535359664062637),(1609,572019282331623472),(1610,117110337847444),(1611,9003096603039176081581),(1613,828746454143213701),(1614,100615448576132),(1615,12282159236),(1616,609136019573626447386241253544),(1618,869299194170900625),(1619,6087988553658181394524),(1620,9003024538847128756372),(1621,999903582089298055),(1622,125905155539078),(1624,508966138433806372),(1625,1004423673317326988),(1626,563000535318634528),(1627,52232909922324),(1628,131404458352765),(1630,105015240073371),(1632,9003002018649834406021),(1633,9076870068535266394247),(1634,53330676228116),(1636,990909030104236166),(1638,1099004215106371717),(1639,1013423728363954326),(1642,9445881521099398504670),(1644,1013431976714764369),(1645,9445881514501254799550),(1646,9445881516150522241214),(1647,8523368657784919343254),(1650,1153061708313141438),(1651,1153061708514320574),(1653,17114833121),(1654,9335065929974743187604),(1655,76473782561666368001491150),(1656,990910675546194053),(1657,9076770979996205965462),(1658,4685909894469454929945),(1659,9445881521099733852350),(1660,9002984002601856114836),(1661,436884902143926289),(1662,8302007727800557535380),(1663,9076798002144061571207),(1664,8191327264457945718919),(1665,999917878962151559),(1666,5152341178370962201361577613508743),(1667,9076838537839242788999),(1670,4686035998007800373303),(1671,11207688247),(1672,74357129229057803783684231),(1673,106115221553324),(1675,999912929481638023),(1676,1130525566757953671),(1677,572025879736934462),(1680,118207836004499),(1681,9003002018649833898131),(1682,138554573168781),(1684,571992890830938160),(1685,9408852908469007302810),(1686,74357129233564152391417988),(1687,9076798003793396162695),(1688,4169459613797343305769),(1689,1085480221950484616),(1690,140204713058533),(1691,2597141),(1692,77380661380308926557970608),(1693,609136020754362200886062203014),(1694,8191210136778679894148),(1695,9076798003793396162710),(1696,508960088569397265),(1697,1108005919353659542),(1698,1148518522240155798),(1699,1139543212245655772),(1700,7932955736241568268438),(1701,1139534415213011140),(1703,1139548161054703709),(1704,1031425482019864724),(1705,572024230267854903),(1706,468412297619251205),(1708,125906363687060),(1709,140203907227793),(1711,8523251547150365376678),(1712,9408911461862038323398),(1715,1040457421293019305),(1716,140202833617080),(1717,117108324352147),(1718,67707742059747067812823188),(1719,8302034750497363517593),(1721,563000534983090213),(1723,8523620439),(1724,72846562344937562689806512),(1725,68726054150194),(1726,7932928714643804070023),(1727,828762948495548566),(1729,9335178535360132718660),(1731,1139534415213011097),(1732,1098994319904506004),(1734,1139538264443338925),(1735,626473226744648405331644784657),(1736,4686022496006085025847),(1737,1153061705090981983),(1739,631423777755100336306609701014),(1740,572025879535558743),(1741,68725986992148),(1743,77078356151936474907336882),(1745,131406002446470),(1746,4990047236500344315675665480597638),(1748,572013782290120759),(1749,1080994217999433876),(1751,1153045214430691535),(1754,436884902009765913),(1755,972895729361297556),(1756,121510263562405),(1757,1153060609002799277),(1758,5152356035465265054677792481231003),(1759,60480052568102),(1760,563012080190726176),(1762,15436415081),(1763,83572547723273),(1764,968379483134885942),(1765,9445872508401713119380),(1768,3837386660635610390535),(1769,9408979023553500029150),(1770,17181941979),(1771,2990417),(1772,140754468577477),(1773,77379554490089514397761688),(1774,33539064520742),(1776,139103322218702),(1780,4649011904371877331020),(1781,68725584339012),(1782,309515236103133249538357248004),(1783,3691298835),(1784,68727664713805),(1785,13503584176538181550119),(1789,1747451633954234372),(1790,972895729361297555),(1791,16107995241),(1793,117110941753497),(1795,131947905556497),(1796,1139548161054703841),(1797,9408852905719624155286),(1798,1153054010859307213),(1799,508963937866604583),(1801,2515298598550983041090666382344268),(1802,563017029805154349),(1803,292766964148019217),(1804,999917878961823879),(1805,999917878961578119),(1807,69826370846775),(1809,38386900045993434027507756),(1810,123709689569425),(1811,1071983720276615337),(1812,885524789128048197636),(1813,17531416839961858464342022),(1814,572017632325853246),(1815,16980353230),(1817,12013584516),(1819,495453140528062502),(1820,495453140528062505),(1821,130306893258900),(1822,71939646596761015184359593),(1823,1107986125392388246),(1824,8191327264454321799303),(1825,3542202755249762582604),(1826,67103352950438941372235908),(1827,4686022496006420889679),(1829,1783478785128718412),(1831,990909030104334469),(1832,572025878663061566),(1834,1148550411634647206),(1836,74356870835014338048475289),(1838,508960090381033489),(1840,3837138962656239230993),(1841,572018181947187238),(1842,28715419661567709145317420),(1843,9445881521099197178046),(1844,1071984270166507591),(1846,116561924366485),(1849,76774980796219570812993671),(1851,1153045214564884688),(1853,1107989974287311014),(1854,1315075283132653589),(1855,468429893160902701),(1856,968375085223280776),(1857,14765211781),(1858,38387232159441056772317225),(1859,37782252628212986168188974),(1860,6912925703),(1862,436884902143983641),(1863,161082346160172),(1864,68726725238869),(1865,56629010030633),(1866,16577396900),(1867,4990042280206309504228329669181588),(1868,572013781887410217),(1869,38085295888475773427105836),(1871,69827377856572),(1872,4686036006804967137335),(1873,2576175538225075449395465706487852),(1874,34156176249234388490338350),(1876,572024229798355023),(1877,123709488275664),(1878,46730922057736),(1882,69826370871355),(1883,4686036006805369921598),(1885,67076786413587),(1886,563017030879060045),(1887,247615211824315199223886979093),(1888,143617668984422448746939432964),(1889,508942496182009897),(1890,68726725271643),(1891,15053106176229332729888),(1892,9408965508355497582785),(1893,1107989974220087446),(1894,27203708975711765798461486),(1895,117661570228375),(1896,990910679573217413),(1897,563012080190865453),(1898,13221142548),(1899,5838544903),(1900,77379554490086215728169053),(1901,4612235519711716900941),(1902,1013431976379195575),(1903,1819524072808636460),(1904,1031445275444158597),(1905,1013428677709955220),(1906,554003234286264358),(1908,309514329703916443748513726508),(1909,240189082819664412155060797484),(1910,468430992672546863),(1911,631425591586592153364990525630),(1912,4169432579004164341805),(1913,74357129229057799958372487),(1914,1040435979809398934),(1919,508963938873499696),(1920,179227241144326),(1921,9003096605238333579460),(1922,3763541162837202796550),(1925,712783),(1926,9408979023552627589310),(1927,30226540074123042901508100),(1932,15101305038),(1936,69827377684559),(1938,9408924975959052632247),(1941,1026941674272915609),(1943,16980041881),(1945,134152700764308),(1946,16376062105),(1948,722988418703537072615662600196),(1950,2089311044680134223620899460161575),(1954,74357498236005667501957255),(1956,468400752277233669),(1957,1148557005414989878),(1959,125907034890388),(1961,140750441873580),(1962,76473561133181838197891236),(1963,7305658333200229924999),(1964,1148550411634647238),(1965,1085491219885859022),(1966,132506252427473),(1967,3763586205431351590988),(1968,9408695262138332397718),(1970,1783494178157273166),(1973,68726725247027),(1976,106113879187604),(1978,77078245480477032680243350),(1982,9445881521099398504638),(1989,16980041752),(1996,4169450606598088564777),(1997,98530332310453589293457414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183255bc5a903d5 0x5340bc49d793ae 0x147c1b387929573 0x2b4e03481388f27) (w 0x150256fcafb0ef9 0x137c56f4ae1885a 0x59c4928e0895bf 0x1c0c26f86811b56)) (q (w 0x1b544d4492595be 0x11c43b382d88dab 0x211a3b3cb6f01b6 0x168c4274adf8ff2) (w 0x22a2426cb65109a 0x20aa425c84b0b56 0x2b7c002482b928a 0x177433e8d82909f))) (q (q (w 0x2b8e1ee839e928b 0x2534573c6f71115 0x251c42780050b3e 0x25161c4894495d3) (w 0x213c57487031299 0x1d9a427c0050b3e 0x1d9e2378bb309f2 0x213e002884f126d)) (q (w 0x145c62789bd127d 0x183c66a835f1ac2 0x222c35186f71402 0x24fe42780050b3e) (w 0x313c10c85e50c95 0x1bdc5008c3f06be 0x24fc334884f1116 0x22dc2d188bc8c97)))) (q (q (q (w 0x25362d18884927f 0x192e3258883000a 0x22a20e1c2ff0385 0x251c325491d923a) (w 0x15e62bc846c8c97 0x132c26d871b0799 0x20e42d1883a8997 0x261e58f8986928f)) (q (w 0x1a840f0866f1289 0x786427864b033e 0xd1634083450431 0x38f2325c94d1105) (w 0x167c10b86130476 0x1c0c26f8dbb068a 0x192c0f08005109e 0x19bc53d4345800a))) (q (q (w 0xd140cf86a1128b 0x78642781e10e06 0x121a2c94912dd 0x25260f086a19bfe) (w 0x22120f0c1e1110d 0x7860f0896f8b4e 0x11ba4b7c96f110d 0x3b5414f4ae989ee)) (q (w 0x11a57bc84f1292 0x27dc3d54afb81ae 0x19f42bb80d901b6 0x252406b8afb033e) (w 0x2bde4188af7109e 0x2bdc21e83050e31 0x252442780050b3e 0x257a0f0c00503c2))))) (q (q (q (q (w 0xdc0e0443d888a 0x1c6627286c88383 0xa1e1c282871295 0x222a427c1e110f9) (w 0x252e37d89499aee 0x2d8a57bc1d10431 0x1bdc4574afb84be 0x24044454b098e06)) (q (w 0x32590c4d70cfe 0x3ec0b34b2983aa 0x389405b4b3380fa 0x5f259bc14d02d2) (w 0x2cf62878b3b812e 0x25c0be84070179 0x17a41ca857296d7 0x10142ce4b6d8cfe))) (q (q (w 0x1a446d24b75988a 0x6845024b798396 0x1f459b4b7b8a9a 0x2c7627b8b1c966f) (w 0x387c2fb8e6908e1 0x3a45054b839a1e 0x96c263817a9417 0xf32263c409080e)) (q (w 0x60c1bb4b89872a 0x240627289009717 0x24024aec6f712b9 0x10540294b978cfe) (w 0x2da5d8c3b50b3a 0xc1c0904bb3811e 0x36bc2678f5a860f 0x1c0c24484d70a8a)))) (q (q (q (w 0x29263b98a48899f 0x27425e1c53502f9 0x36bc1e64bc78cfa 0x23e604a88f897c7) (w 0x2dac0ba84ab02f9 0x6344bf44ab812a 0x2fa6221867a96d7 0x1b325f8c50319a9)) (q (w 0xd6467346cd81ee 0x305e76b87209817 0x18740e983b50b39 0x67c33982c483a7) (w 0x221260cc3011282 0x30ae42388870b52 0x364a3adc50d0eb5 0x2fb43054c3f865e))) (q (q (w 0x36fa622c7fb087e 0x7aa627c9ad03be 0x313a0e0c1f10382 0x18ca627cc930bf2) (w 0x31465ad89350486 0x357a629ce071049 0x6cc51a4c5f83aa 0x318e1218b2e946b)) (q (w 0x11ba640c0f708cd 0x17e471c4c8b9cc6 0x1bcc4f68b5c9933 0x27b607e81671b56) (w 0xdec1bb82710a95 0x139407e81909947 0x2884382886a8323 0x2a061818a80995f)))))) (q (q (q (q (q (w 0x2d7265dc063026d 0x23ca65fc4e51b56 0x27b21d3c5fb074e 0x27b665784e50cfe) (w 0x2b9a657c42f0799 0x6443884ae789e6 0x28842378ae706d6 0x18ca0c8c9ed0a46)) (q (w 0x90c30449ed954a 0x252c51046098db2 0x1ddc510494b90d6 0x2cea552c9490eef) (w 0x34f2663c3cd0da2 0x14a41b380951666 0x206427280f1150e 0x1a8c6c7846f09d6))) (q (q (w 0x19fc55286250e22 0x252c1b585231442 0x252637b8948954b 0x37ca573cae7110d) (w 0xd1c0f586330366 0x88c113879b1006 0x314458d87b70416 0x1a8c495841f061a)) (q (w 0x9d45a0871106f2 0x13b44238ae70c4a 0x1ac423784f309e2 0x15442918a210cfe) (w 0x6464a5836b0322 0x20c21a3c9491441 0x2a9441844f38306 0x6464a581910306)))) (q (q (q (w 0x6460c88347126d 0xd1e0c8830514ed 0x13945b987f108c1 0x25745ae848f01fa) (w 0xd1c351852308d6 0x1ecc3b243478322 0x252c4cb888a8ecb 0x25aa1a3c859068e)) (q (w 0x25fc2ae818d0712 0x152433f86cb0b8a 0x4c00a85628f37 0x6444b383468fe3) (w 0xd1e69a864a8323 0x177443587050e31 0x21dc2d688728e33 0x25260c888809257))) (q (q (w 0x252e4a487031441 0xe364a4838d1441 0x161c34e8eb51e79 0x313c2e585c90fda) (w 0x220c44585490bf2 0x252c49b8847110e 0x252451086f9071a 0xdec05181f092bb)) (q (w 0x1f141138225084e 0xf541fa878516b6 0x9d434e8c931a62 0x211c443888b0bf2) (w 0x288437c895d0aa2 0x252c49b81910d62 0x2e42051c38d1292 0x28c44243f58cfe))))) (q (q (q (q (w 0x1f1440684268147 0x17243db87851dbe 0x257631986370b96 0xbca4b5c44313dd) (w 0xc444a4497f8232 0x17240de49ef8146 0x21aa0dec6311c1e 0xcdc44545c993de)) (q (w 0x2a962fc8e1e93df 0x2e5c4f7888b110e 0x27be4a485c9099e 0x17e4573c3371c3d) (w 0x27be4f7883096e7 0x2e464a484cf1061 0x298409f80e50785 0x12241e1c1090806))) (q (q (w 0x2e5c434840385fe 0x20c44f789490146 0x4ec072800c972f 0x42417f849b14c2) (w 0x396197848910b2 0xeac2758cd90379 0x25ec1d38a470d3a 0x100c43285f90fda)) (q (w 0x135c24481dd01ca 0x218417f83c281cb 0x324a072c48901ca 0xeac7158ea504e2) (w 0x1fb41d38a470d3a 0x6f619c83330bf2 0x2e445cb80e51061 0x3964a480a313de)))) (q (q (q (w 0x3941a284cf128d 0x36a423840e59292 0x2c844a443c3866e 0x139407e879a8807) (w 0x2c840c888af0d46 0x22da24dc94b068a 0x19fc24d88a71202 0x6f4443449b8322)) (q (w 0x21920dec3c303ba 0x1dec46444cf92ce 0x291c3e483ab12ba 0x17e41d387ed0d3a) (w 0x7740c881bd099e 0xd1424d88830786 0x28c2e480e51296 0x21ac3838c1881cb))) (q (q (w 0x3944a484d70cfe 0x3f402341918146 0x28c07284030786 0x1b4a023c8850322) (w 0x29da051ccbf0ce2 0x3961b582cf0612 0x25fa0c8c3371705 0x135c05141bd83aa)) (q (w 0x39ea1a2c94b1292 0xeae0e582f70d22 0xb2a1a2c0fd0689 0x19e41e1c6cb0ad2) (w 0x3dc47b8c750ce2 0x100e26b867f0912 0x327c17940e581ca 0x69c0f58bd50356))))))) (q (q (q (q (q (q (w 0xfd4159818d034a 0x351c49b888704ea 0x211c07288590d22 0x11c1c6836b0806) (w 0x3964a484d7068a 0x29fc469824d0405 0xad400689e10432 0xa7a1c6c66d056e)) (q (w 0x26341c680fd0786 0x2db426b857516f6 0x16dc33f854d033e 0x11c1a2894901ca) (w 0x3960c88858808f 0x18821a2cbbb04f9 0x12041298591081e 0x1bbc37886711536))) (q (q (w 0x129427442538d1a 0x164c4de8218871b 0x19bc35486ab147e 0x1bfc3078c7b1cce) (w 0x3fc4b443c386a6 0x100e25e86bc87eb 0x126e220848308ed 0x2b22252c185144d)) (q (w 0x6b476044cf8c22 0x15d61ec85d68ad3 0x124a2e4c2970431 0x16bc31944938e12) (w 0x197c35f45af8b8e 0x164c02881d68c43 0x1be45bf46bf8b2a 0x1e6e3458a228ef7)))) (q (q (q (w 0xbca1b4c25706d1 0x3b9436d47ed80a2 0x2406207864e9193 0x15024a3c1e110fd) (w 0x2bdc2ce49498a16 0x371c423494b8a9a 0x259e33a859c92bb 0x14fa4bdc68b1ba5)) (q (w 0x25fe24384df0a16 0x25aa4c6c667164d 0xec46b0496b89a2 0xa9c23649e18c32) (w 0x4409342a7921e 0xc9c71149ef8256 0x2d543b64a238652 0x14247864a27996a))) (q (q (w 0x1a8c3884a478d16 0x321a564c6c90d96 0x4ec58288190202 0x14472a4af78282) (w 0x2d1423d40519eb2 0x2c8633386710d2a 0x1622593c4b70789 0x2db609580370072)) (q (w 0x2dee34380fd1951 0x112415d811701a9 0xaac01b899c96ff 0xb5416c89ef0256) (w 0x11da01bcb6f1892 0x216a4cec66d0cf2 0x176a5c8c85d03c2 0x3bd25cbc7730fee))))) (q (q (q (q (w 0x24b41634c198212 0x784023888e9893 0xeb43d7876c98a3 0xc5e18b876898eb) (w 0x63c4d6822103d5 0xb5c155876898f7 0x2f1a654c60b0ff6 0xc8c27d4bc78bba)) (q (w 0x25ee284897a8647 0x15ca2d7c2750b5d 0x17a46d54cbf8bd2 0x2b627380ad0d96) (w 0x365a665c3fb1269 0x5f43458411082a 0x334620283bc882b 0x1f2213dcbbb04f5))) (q (q (w 0x31542c24cd38676 0x12dc6194c558b0e 0x29ce2848a729867 0x14fa66bc3df0a7d) (w 0x17144da4cd98992 0x338e08e8d4499c3 0x34a25bdc4d916f5 0x271e34b8337138e)) (q (w 0x2a5a674cd2502cd 0x42c4b94d09823a 0x14742404973890e 0x36406d87209a17) (w 0x343e34b8a068e43 0x1eec68ac7af18a9 0x28d62d48a349a3b 0x347e1c1894f070d)))) (q (q (q (w 0x2902693c08102bd 0x3b8a520c6870966 0x1a1c6404d3d8912 0x351e2808cfe9903) (w 0xec433d84af0799 0xbd45d24d4d8a9a 0x35641598969034e 0x35ac22283209aaf)) (q (w 0x2fa63548be89ab3 0x357677f85ff121d 0x204a64ac0f71929 0x204e37e848909b2) (w 0x31326b0cb6f1791 0x230a626c5491dda 0x35960f08d63897a 0x14ca6b8c68114d1))) (q (q (w 0xec42674d75897e 0xc60188464899f 0x360605f840b0169 0x2ada6c1c5df0ad5) (w 0x45401f4ab784ea 0x127c2068b889b0b 0x1a3c2208c3908fa 0x103c2098478881b)) (q (w 0x13fe27f852c9b17 0x364e27184d10799 0x28e634783b11471 0x162447982411d35) (w 0x135440545898a92 0x89c110837a89ab 0x9f41988bba9017 0x14bc1fb842884fb)))))) (q (q (q (q (q (w 0x1fac16a4bbb8a66 0x3656144870a8fd7 0x2e2269fc5011a7d 0x943e94d978a2a) (w 0x367626884628fa7 0x3d5a69ec0f11a79 0x23c29084ab048e 0x14862858e448957)) (q (w 0x5042318025145d 0x28be26c8d3d160a 0x14ca602c6fd1809 0x11f269ec4bd165a) (w 0x24b42314da1820a 0x33f26d2c44f0966 0x334423c4cfd872a 0x36a62ff87dc9b4f))) (q (q (w 0x34764fd8bf51a39 0x30e268acd150ed9 0x9cc0f74dab9b0a 0x29ae53585409b5b) (w 0x32c2025c4110095 0x10462e58c93043a 0x172e26e83dd0a81 0x1ad22b4c2ab0ad1)) (q (w 0x9dc7304c938a3a 0x36ce21a83cc9b63 0x324a6ddc3211b79 0x52c0af4c938d16) (w 0x11ec254867a9b7b 0x19ea066c0c9019a 0x1194251840d01a2 0x1a0c22080cd08c6)))) (q (q (q (w 0x133a066c54d0d1e 0x177c78140d18d1e 0x332232cb89081b 0x34bc1de40098012) (w 0x1a4c24040cd98c2 0x1441dd44a3823a 0x1bfc66a44a99eb2 0x15862b086f4899f)) (q (w 0x2d7a5e2c3371789 0x18ec3634c618a92 0x1c144c04dc38d96 0x1a2c1a689169303) (w 0x1bec34588ee869b 0xd3637d834c91df 0x34723bdc5090ef5 0x1a2c5e54917969a))) (q (q (w 0x347630a85191797 0x32f60bb8cbd02f9 0x1b72068c5b501a1 0x18c5d946098c12) (w 0x373e3458bd89b9b 0x31c266fc3b719bd 0x45c1774c718306 0x11ea6e9c6930576)) (q (w 0x54c5a44ddf8d1e 0x158e111856282a7 0x210a5a4c0451765 0x30f42e4484389a2) (w 0xde22e4c07d17ee 0xcdc01b8c71043e 0x23c05d4c3d8306 0x30de3548c3698e3))))) (q (q (q (q (w 0x378e341839b0e71 0x344201bc21f006d 0xcdc67d4d118236 0x23262fc88c89bcb) (w 0x95c3114de7866e 0xac1f4839e9beb 0xfa607788308057 0x11f66798c7d08f9)) (q (w 0x2cd6589834b1669 0xe424aec95d0251 0xb843924c7d802a 0xbca6fbc2b3058e) (w 0x7445298df984ae 0x368c3ff4a538d22 0x368e224800b0a9a 0x380615982db058d))) (q (q (w 0x19c4342854d0649 0x1652192c449088a 0x33c1928e011b46 0xc96342854d0d22) (w 0xbcc20781170775 0xc7c00587ff0b2a 0x153415983250cf6 0x1daa005c6850d22)) (q (w 0x3ac0648a9f0582 0xc8418f800b1bee 0x153434883250cf6 0xb2a005c6850566) (w 0x74410c81a501ce 0xc9600586850566 0x1b9c2b685e11be9 0xbbc33d82190582)))) (q (q (q (w 0x3240678a5305e6 0x103c00586850566 0x153419285950ffe 0x69416540cf8d22) (w 0x294a6d1c685064b 0x33c6d182190226 0x25a2005c2b30016 0x33e34281a70ed6)) (q (w 0x33c3df8b290b31 0x2c159854d0d22 0x69c3b582ca9653 0x370c396856a9bef) (w 0x294c31185dd135e 0x1ffc2ca804f076a 0x1a14159869103aa 0x2c006854d1b1a))) (q (q (w 0x317c067800c8e5b 0xacc2a6835105ea 0x366444040cf8016 0x370e69e8934935f) (w 0x1af427784f50652 0x12f45a183330672 0x21bc44d81831226 0x1a5c4d78835111a)) (q (w 0x2ca444582f9019e 0x15346fb872c819f 0x22b2396c6850566 0x1cb446188a31aee) (w 0x37dc00640cf819e 0x1534348859503aa 0x26be00586850566 0x186c1b180d30195)))))))) (q (q (q (q (q (q (q (w 0x36343968d9f0d46 0x26bc34282b30a9a 0x15b40d3839e8197 0x11341e485f3133e) (w 0x153434889c30cf6 0x32c00586850566 0x368a065c9af0c1e 0xacc2a681a50ed6)) (q (w 0x18f429d40d38d0a 0xf241cf856b0c76 0x19ec22684a70942 0xbcc24680cf063e) (w 0x292c0278a4f05f2 0x153434881d50ffe 0x17dc00586850566 0x864005800d135e))) (q (q (w 0x15346fb80d30196 0x1ffa065c6850566 0x74430e8a531d9e 0x26bc159854d0196) (w 0x33e3428c968197 0x110c5c48d830799 0x13c179831f0cf6 0x1a1415985910776)) (q (w 0x153451f80cf0432 0x34e30886910196 0x321ddc1d51959 0x7541dd844d940a) (w 0x2c06985990777 0x34e34880cb0a9a 0x113600681a70899 0x2c2a683bb0b29)))) (q (q (q (w 0x15c21ddc6910196 0x19ec0d28da308b6 0xbcc52786e706c6 0x7543ff804f14a6) (w 0x1a14159854d089a 0xeec34880cb0016 0x3d12065c3bb01a6 0xb2a069c691076e)) (q (w 0x1a14006802f1732 0xeec65685708777 0x34c00586850566 0x2f52005c54d0196) (w 0x2dfa065c573034a 0x16d444340d38582 0x111c4db43bb8016 0xf341cc8cbe889b))) (q (q (w 0x114a22dc685034e 0x9d436e8e8d062a 0x20c4423886b1116 0xcbc34a80cb0712) (w 0x352433d8d9f0bd2 0x11241e682f505f2 0x116c0068dd3022e 0x153434886b1089a)) (q (w 0x16dc2cf86850566 0xec41db800b0b1e 0xc941b140cb8776 0x352433d814f0d5e) (w 0x45c22480e70e4a 0x1a14159854d0d22 0x69c07c82ca829f 0xacc0a78315801a))))) (q (q (q (q (w 0xedc005858f0d0a 0x15ca065c0cb0792 0x53e34281a70732 0x1a446e98af50f7d) (w 0x2c2c786850566 0x15cc01782ca8793 0x1a14159854d034e 0x35340698572805f)) (q (w 0xbc006839f0892 0x1a14159854d0d22 0xbe06583c9076e 0x1594065cb1f0595) (w 0x2c34282b3005e 0x21fa017c87d076e 0x2c2cf80d3800a 0x5da017c87d005e))) (q (q (w 0x21f21e4c14d0a0a 0x13c12244a181a6 0x69c0d28bd505e6 0x1a141598c4b0566) (w 0xbc348800b0b1e 0x138428e86ae805f 0x12bc220839508ce 0x356424084af1842)) (q (w 0x19ec01781171ad6 0x1a442a682b30882 0x1a1466642458d0a 0x104c3728df4894f) (w 0x754240859d1a92 0x129a29dc691023e 0x3ac12244a781fe 0x19ec29d84a7001a)))) (q (q (q (w 0xacc2a686910882 0xbc00585b50d0a 0x252c0e88df8848b 0xbc15986910432) (w 0xacc6ac8325094f 0x1534348868501d6 0x69c64e43258226 0x138627086ca8a77)) (q (w 0xacc253853b0595 0x6f229dc3250d0a 0x6942f641bd8d22 0xd8c0de456b8d0a) (w 0x7542ce858f8c46 0x2c2da82b30d22 0x14ec10b83c7005e 0x1f5c2a683950ad6))) (q (q (w 0x14ee19286850566 0x163e15982170b1d 0x16742c78119094d 0x14ec07f800d03aa) (w 0xbc00585b50d22 0xe542b583c7064a 0xd8c6fa453b8a9a 0xd240d28b0c8b1f)) (q (w 0x2fa46fa43498d0a 0x39dc4564591879a 0x244c38688a31c5a 0x11c43f45ed9116) (w 0x186420485ed0c47 0xcbc1a485910826 0x14ec2da86850566 0x1a440ea859d0bee)))))) (q (q (q (q (q (w 0x2c122802f0a9a 0x2a52122c2b3037a 0x20246ab410d821a 0x1a14122800d01fe) (w 0xd2462f4245864a 0x2a7a192c2b305ea 0x3229dc2f50692 0x14ec064859195ea)) (q (w 0xacc17a8f4f064a 0x47c54a43258d0a 0x12bc70586ae8a77 0x2dfc33d84910642) (w 0x32190c449147a 0xacc40482f9021a 0x16742c782f2821b 0x3402a81ab1762))) (q (q (w 0x69c0d281f103d6 0xacc2a68691031a 0xbc00585b50b3e 0x47434282b30596) (w 0x167c002887f04ea 0x3ccc19044af8016 0x21fc2578321822e 0x1a14159854d0d22)) (q (w 0x141dd8245005e 0xc821ddc00b0b3e 0x1a14159854d0d22 0x1c4a190c245005e) (w 0x7541ae86ed0a12 0xd8c3558d490b1a 0x16dc1598691094e 0xd76192800b0b6a)))) (q (q (q (w 0x21542ce8cb905e5 0x694006835d03aa 0x153434882cb034e 0x214c01786850566) (w 0x142db88490642 0x212408e800b0b3e 0x16dc2cf80050776 0xc86122887d0016)) (q (w 0xcbc4898d451115 0x7542ce82f30bee 0x222407380f9001a 0x4321aec2b30d22) (w 0x15341ae410d81c6 0x21fa190c321005e 0x21f4002835d823a 0x914005859f0642))) (q (q (w 0xc84192886a8643 0xbe408689628643 0xd76427835c821b 0xeee41981e11069) (w 0xd72257c94710f9 0x4321aec321048a 0x37642b5410d8d0a 0x14d428384a7079a)) (q (w 0x19ec24084910d4e 0x12bc2268449147a 0xbc122835d021a 0x153415986850642) (w 0x37d417944a78d22 0x116c00681d50b3a 0x9141ae84af089a 0xc8400585b5005e))))) (q (q (q (q (w 0x1a442a682b30d0a 0x6947aa4535894e 0x14dc365458f8d0a 0x17ac5ea45ed8d8a) (w 0xacc2c682f30bda 0x11e434884810ce2 0xd7425785350a0e 0xbc34282450642)) (q (w 0x2a9c565458d8016 0x2e231ecdc703de 0x211a05cc097085a 0x9c01080b90c7a) (w 0x69c2f582cb0542 0x7440ea800d0bda 0x19c42c6859d0356 0x12bc283848108f2))) (q (q (w 0x914192835d021a 0x167c2da85b7005e 0xacc34283210016 0x14d425386910a9a) (w 0x16740ea83148017 0x14d400584911b16 0x9141ae810d095e 0xacc3428321005e)) (q (w 0x2e25386910a9a 0x7542ce86e905e5 0x113428c845b001a 0xbc122835d095e) (w 0x153415986850642 0x9e00584a70d22 0x9c23c897d0921 0x434257800b0d46)))) (q (q (q (w 0xbc122832106ba 0x9e1f285408017 0x16dc0e1819b13e9 0x2e625c849c805f) (w 0x1cf2086c30d0a8d 0x1f820e1c3af0eca 0xc0c1bf41d18e0e 0x3c0c6dc8bc683ab)) (q (w 0x195c4c542458bba 0x3041ed89928543 0x125434b88e90d76 0x232c1ff86970d7a) (w 0x41c65d40c19226 0x69c71982c685e7 0x358218ac2c30d0a 0x49c16c89ef007a))) (q (q (w 0x15ec16c432188e2 0x1a2c539432588e2 0xdd411086ba86bb 0x52c0bd43db8652) (w 0x127637f8c0a889b 0x3b72253c6871279 0xaf40a945358a16 0x151e34386cc82a7)) (q (w 0x36822c6c4471a8d 0x19fc27045ed8892 0xf0e34683c289c3 0x70a20ac51f0829) (w 0x1a8c05641c3807a 0x16962d28c7a815b 0x3a5a31ec12312b9 0x102c26346af99e6))))))) (q (q (q (q (q (q (w 0x131e2d48c988817 0x3c0a366c5a316d9 0x14142a046e58b8a 0x316c22946e7899a) (w 0xf0425c8b511d22 0x165412386be8783 0x1aa45f846bf8c9a 0xc943b346e98dfa)) (q (w 0x37c2192c005066e 0x288c50947258cae 0x1ec302878314a2 0x15e4487407b8f6e) (w 0xb5c39288448af3 0x31c2bd80db01b2 0x31e00283c108e2 0x92a392c3291c2d))) (q (q (w 0x1564229472d9be2 0x1425c8e910782 0x1d96544824a8e7b 0x1e1a1c7c38f08ad) (w 0x2004608866105ee 0x91c2ca47678d22 0x91e344866f1386 0x183c3748f5d137d)) (q (w 0x1bba3c3c6fd0b3e 0x8240ed847f05c6 0x9435485030406 0x10c41cf8007079a) (w 0x2ac0cd86530856 0x371432582910bc2 0x1bf42cf82130f0e 0x1bf448186f08157)))) (q (q (q (w 0x1422780ab0a22 0x113c055890283b7 0x133469542e3800a 0xf3430b821902aa) (w 0x2b3433581db0c2a 0x144422780ab05c6 0x1502055c6fd000a 0x144405586fd0862)) (q (w 0x25ba055c0ab09ba 0x2ac49b8dff053e 0x35c0b34155800a 0xe2401583e508ae) (w 0x14fa0aac44f02aa 0x267c3328f610dc6 0xf341cf848d099a 0x13c2078007005e))) (q (q (w 0x359c0e58e2716f2 0x67c065402f8a9a 0x37fc49b82a90d0a 0x6ac0e682d70197) (w 0xbc42c823b0b32 0x1a240aa846f09d6 0x24dc6ff896f0a9a 0x784227846b0156)) (q (w 0x2c72017c0050b3e 0x1d243db8f650286 0x196c19d87c10f72 0x6ac6f780cb05a6) (w 0x216434b85770aa2 0x167c49b846b16f2 0x22244b78dff0a9a 0x196a055c00503c2))))) (q (q (q (q (w 0xa9c27b80cb1ebe 0x37fc2a8859f0156 0x1a5c6f8896f0aee 0x140f088891e42) (w 0xa7c0cf87608157 0x2ac003854d0d0a 0x24dc6ff896f1116 0x2ae002859f089e)) (q (w 0x3c12065c1e11111 0x2ac31283c1006a 0x3c8434b8df1005e 0x15442bb81e11112) (w 0x76e005885882ab 0x201430484f70789 0xbc0aa888a853f 0x3c8427b8f0482ab))) (q (q (w 0x73434b8df1054e 0x55456f88891116 0x142cf81e1006a 0x62201ac577005e) (w 0x1e405480a706e6 0x3b442881671032 0x4a44188a87001a 0x3c14238803b0072)) (q (w 0x15dc22b85591d3e 0x1d943a684b31106 0x1cf43c287c5084a 0x3c8431286971be2) (w 0xee0f080051112 0x21aa03cc0010801 0x376c384876701ca 0x11c41d280790246)))) (q (q (q (w 0x2b7c2cf844f08d6 0x35c3c187370966 0x11bc27587650076 0x189439e86971be2) (w 0x222c0f088891e42 0xbc0558035000a 0x189439e8f050a46 0x1a5c6f885770156)) (q (w 0x2224017888b1e42 0x86c0fb403583c2 0x1d0406e84568077 0x3c846f8829f15a2) (w 0x189444583c10d2e 0x15442bb802f0156 0x1e60008003006a 0x21ac3b287091db1))) (q (q (w 0x1a5c19284eb1be2 0x222c1e081db08de 0x1e409184710752 0x1894002844f08d6) (w 0xd42a8802f0156 0x3c846f88f0480f3 0x189444583c10d2e 0x15442bb802f0156)) (q (w 0x7844448079006a 0x31c34f8858806b 0x2534442864b1b8a 0x222401780ab0c4a) (w 0x1e6002803503c2 0x21ac6bf803b00f5 0x371424982ff0212 0x37c4442857909d6)))))) (q (q (q (q (q (w 0x25341e08f210d2e 0xbc44580ab0c4a 0x1401a81e11112 0x3201dc0791062) (w 0x67c17e81210fa6 0x2a1c01d83e9060a 0x1d9425980791062 0x1a5c6f88f210782)) (q (w 0x192c445894d1112 0x2ac31280351b8a 0x140f0859f005e 0x1e4426189b4805f) (w 0x1af201ac7830f9e 0x157a01dc699092a 0x137c0b34079843a 0x21b4017886e80f7))) (q (q (w 0x2a65f381ea814f 0xb52055c10f0019 0x3dc2063c30f061a 0x2b7453d40e581e6) (w 0x48633e87050bba 0x556345850919fd 0x36bc29e842b0e19 0x3a60748d228313)) (q (w 0x69c0cf8ae30d7d 0x3c0c4e8854d0d1e 0x1eaa10ec6850b6a 0x335c52c429f8af6) (w 0x11429042a78a16 0x25cc2438a61027e 0x11c44942e38216 0x32dc19142fd83c2)))) (q (q (q (w 0x2c7c03e807a861f 0x227a192cb4b001a 0xfec5f942fd85fa 0x17e0c1805e8753) (w 0x33621e0c5171571 0xf7c2a144018a0a 0x9e44ac44258a7e 0x186c4e1447f82fe)) (q (w 0x12560d98de68927 0x16a455145218b52 0x15e60d988ce8abf 0x16660a684cd0961) (w 0x2dbc238857b0385 0x15822bdc0051bde 0x1bba2b0c6a9029a 0x23da304c6a90a2e))) (q (q (w 0x30a235fc4430992 0x198c6c446e38cbe 0x4fc2858e1a8e83 0xacc4c14749890e) (w 0x4142248aa08ec3 0x139455a4765890e 0x1e1e2d18c068f0b 0x35d23d5c2691869)) (q (w 0x13c427683c51636 0xfbc2fa47b99d8e 0x39fc74f42338466 0xef451d43ef8baa) (w 0x1e0e3c18af88f83 0x2c923e2c51d0dd5 0x30cc58d47d38306 0xe5c23047d78b8e))))) (q (q (q (q (w 0x1ffe54c8ca08fc3 0x1baa3e3c2970f8d 0x1c843b848018cbe 0xf1c1e584e8900b) (w 0xf142eb8e90878f 0x202c74f47f78fee 0x26d408686bc9017 0x1a0c4e8410d8d2e)) (q (w 0x213e0408a0e9093 0x3242428ca7f0019 0x47412948538cfa 0x2156351871284a7) (w 0x1b2a076c0ed15a5 0x1dcc3fb48cf8cca 0x252e19a871e927b 0x114c65b801b0725))) (q (q (w 0x289c3b987a31636 0x27ec29785331b82 0x1274254495d84ce 0x25f62ef864c8953) (w 0x30da4c1c4ef0f21 0x88413d49938796 0x231213dc6310c6e 0x2a2081c8090206)) (q (w 0x143452b40a9835a 0x26de1818ada935f 0x227a062c50d0189 0xfec2c249f59402) (w 0xf5e1eb89d887f7 0xcdc0d982a10db5 0x16163f8805e8543 0x276647881a50585)))) (q (q (q (w 0x2f22500c3b7146d 0x16d40674a0f8eea 0x1aa43774a138a9a 0x183c7924a3b8d12) (w 0x28fe3318f32947b 0x292e4308d0d116d 0x2eba529ca151939 0x2c420b4a5792d6)) (q (w 0x93c12b80530163 0x46c1e6817d0766 0x282c0b1800d029a 0x20c611809500fa) (w 0x56c6c2817694e7 0x1f40418c2314e6 0x34344304a73812a 0x28645298a4a950f))) (q (q (w 0x22d41e688a702ee 0x139426884d902b6 0xd5e21683569433 0x187c12d80b3082d) (w 0x229c4cb80b3916e 0x13c026886106ae 0xf340b58a530082 0x25450c8a0b001a)) (q (w 0x5ae0a6808300fa 0x2f2058c0450161 0x9240588053080a 0x5ac0be824f04ae) (w 0x58c006814d079a 0x1f40418a191416 0x5ae539889d012a 0x294c12bc99710c1))))))))) (q (q (q (q (q (q (q (q (w 0x227403e82490956 0x287a4cbc8a7116e 0x10c12d44d189a2 0x5c40b684ab015e) (w 0x299c5434171812a 0x2f2057c0af0086 0x139445a80af132e 0x227404a817102c6)) (q (w 0x229c52b88b714e6 0xf34203841311c2 0x2be0b5808309a2 0x2bc0068a1504ad) (w 0x295c47088b7114e 0x20c539889d02d6 0x147c0bd40af80fa 0x54c01f416b9206))) (q (q (w 0x2f544308d0d113a 0xfe0a5844d02ee 0x2a1a0a9cbd504ad 0x22740a9817514a6) (w 0x5ac45b803f1846 0x139426c88b5114e 0x2bc10c814b02c6 0xf3404b807d0102)) (q (w 0x227201fc08309a2 0x20c2758c2308de 0x13420580bc815f 0x5240a9c00d0082) (w 0x11340bd817d1626 0xfc43988f1015e 0x20426883cd012e 0xfe07e807d0106)))) (q (q (q (w 0x52458981530799 0x5ec226817d029a 0x23c4057807d0106 0xaf453741538102) (w 0x86400686ad02d7 0x25c04a808f079a 0x204478815302e3 0x5c20a9c07d0106)) (q (w 0x5c603e80830102 0xd5c4538d770165 0x104027804d113a 0x8641e6800d0236) (w 0x11340be814d0292 0x20c040817102f6 0x2272059c0af00fa 0x14c453811b1aee))) (q (q (w 0x2c405e8405085a 0x8641b4824f0492 0x2c648188b717aa 0x1a5c2168aef082d) (w 0x7846bb88b5114e 0x39cc4d4811b113a 0x2f5419780b1042e 0x229a058c903116e)) (q (w 0x22dc0b8cd77005e 0x2cc481803f1122 0x5dc08d889d0102 0x20c05883cd029a) (w 0x54c057803f1122 0x2272058c0810166 0x5240bb811502e2 0xfc44880b1001a))))) (q (q (q (q (w 0x240c45b80af00fa 0x12c201fc0810166 0xc7c18d80d502ba 0xf3410c800d0896) (w 0x25c04a808f02de 0x2bc059803f02e6 0xfe040808300fa 0x2be21a85e307e1)) (q (w 0x2c4c14988f10899 0x2ce00588728163 0x15a206ac10f19bd 0x1ecc1d64153855a) (w 0x5c6289899282bb 0x85e1a983c31245 0x2252124c5050b31 0x316212bc04703c2))) (q (q (w 0xaf62ad829387b2 0x6741f6830714b9 0x30ac002431b9ee2 0xd5e1f585f4863f) (w 0xda6452802f1131 0xfb644f802f1125 0x221a043c08702cd 0x23a444543f197c2)) (q (w 0x102e14d837e880f 0xa2221ac6830e71 0xe14225c1630296 0x102e17a840a889b) (w 0x12ae4b68d7710fd 0x1bfc10b890d0701 0x102c255888b0d1a 0xacc17a888106a2)))) (q (q (q (w 0x175a10bc3f1110e 0xe061ea84291bae 0x232a205c1a301c9 0x314444d4429962e) (w 0x12c625f8ea28957 0x10e22b4c0d9181d 0xe641e645998812 0x175e2818a3a8733)) (q (w 0x178e5998a0b0019 0x337a2a2c4330a89 0xca43b945f58236 0x1c8e39187b8916b) (w 0x330245bc5c71345 0x2cb449a48e19b26 0x248e6cd8888921b 0xe340af499383c2))) (q (q (w 0xadc07582ca871b 0x4e40768c82932f 0x13b6276846e81db 0x2ff23a5c5c70e95) (w 0x364c3f048e191c2 0x138c04447e1879a 0x268e19881e68113 0xb62505c51d1b55)) (q (w 0x336a0a9c2d502a6 0x2ac61c4a198c32 0x2ac0828c388157 0x287e0858b0a8157) (w 0x5ea221c4431b39 0x2cc251dc09506ce 0x52451dca3b1a4e 0x1f421d4a4b81ce)))))) (q (q (q (q (q (w 0x21ba529c9ff02c2 0x266252bc86d03c2 0x3daa4ccc6190a32 0x297616a81530b9e) (w 0x49a533c5ff0f21 0x18bc0f741fb83f6 0x3a626c80e88c5f 0x252a539c1b3156d)) (q (w 0x14540a8494b8662 0x2e2422f4151888e 0xad41a58a6e88bf 0x193c34a89c88697) (w 0x156412549c98dd6 0xb5a125cdf10d72 0x6c1258657053e 0x30bc4c9857b08e2))) (q (q (w 0x3dd214fc4bd000a 0x147c59d45598a3e 0x6e40dd88048af7 0x13e419e80348377) (w 0x243c4898cd31db6 0x334234ec6970d3a 0x20450680b5008a 0x202c76f48058096)) (q (w 0xe5c42183cc9017 0x1ce66c9807d0e72 0xf323cec51d0f39 0x29be67388438c12) (w 0x3361e585130199 0x59a543c4b70a5d 0x197c56e4a8981fa 0x119634184649533)))) (q (q (q (w 0x18da304c3650c11 0xf3231bc60112e2 0x304c7214a9f9c1a 0x171c46589b51c8e) (w 0x6340d2889111b6 0x2832551c697112a 0x622553cb1f011e 0x9dc0f8418989b2)) (q (w 0xffc19142778b66 0x2ade34b86db1196 0x177c32983dd0add 0xc344b88ecc9573) (w 0x3a7c72386331d8a 0x1a5c76d890f1226 0x1c1c5488be29597 0x1bd442a86f09523))) (q (q (w 0xad433d48558d12 0x12cc653467b8d56 0x2b4e2e38afd0586 0x1f7449a838b0e95) (w 0x2cc21c5c5c71d22 0xad4165434f869e 0x1104341845e8e97 0x1224517445f8906)) (q (w 0x2b6e3458bd2945f 0x26ac67680c91a59 0xd74284868b0882 0xc9c45a40c98906) (w 0x173c7478b1486bb 0xbe446248b58b8e 0x3d607a8a1095bb 0x38da508c5c71595))))) (q (q (q (q (w 0x11ba571c1b31916 0x2be65c18aef8dae 0x1e234ecd990d39 0x144c37540798442) (w 0xb2a110c68b0d52 0x4841f286731cda 0x1a14382892f14f6 0x33cc69f8b888243)) (q (w 0x29ee22084831a96 0x922585c00b0059 0x19b41644b0d888e 0x101452c4b158cba) (w 0x2c5e085848094b3 0x28e07e84e50145 0x295258dc05903e1 0xaa41644a558e0a))) (q (q (w 0x2b162598ac4963b 0xb1a222c44517f9 0xad451b4b2981de 0x10f615b843c946f) (w 0x2c12599c0ef0281 0x2de60068b6d8916 0x2dfe19b8e931491 0x2072398c2630e61)) (q (w 0x13c3f64b838302 0x17840d2856e809f 0x2b8e2d58ae28fdb 0x392a334c669179d) (w 0x2e664e585310842 0x1c8a3d2cbc10f49 0x3834537472393de 0x2e92537c5110dfa)))) (q (q (q (w 0x12c467a4baf8346 0x202e40583768963 0x3372232c4650799 0x37340064bb18dfa) (w 0x356c03e87d8978f 0x9be1ae826e979f 0x2592543c4ef150d 0x2f4e343896585f2)) (q (w 0x30ea5f0c3031b6d 0x89c1ba4be389c6 0x27b25f3c2710c66 0x173c13889030d2a) (w 0x2c32138c21b138a 0x3e40b349ed8d52 0x201c1e64b0d80fa 0x16d430786e90dfa))) (q (q (w 0x42c67880aa900f 0xfdc3fb4be98a16 0x2fce087813697e3 0x1eb462a4c0780c6) (w 0x1f2436d87690caa 0x1f2630289128f5b 0x31c16c81b71701 0xac1f2838c836f)) (q (w 0x11541e88ebe871b 0x277416543e588a6 0x1cb639680ca93bb 0x245a605c0d70595) (w 0x1a9c1a549178bf2 0x158e1138562981f 0xa7a608c7030d91 0xa7e065846f09e2))))))) (q (q (q (q (q (q (w 0x2b8226dc4db12a5 0x120c31149538a1e 0x74618181d08c47 0x250435286231521) (w 0x188e43e870709ae 0x18f2463c301118d 0x18f6418892501ae 0xa1c2a0832f1689)) (q (w 0x1a54340863d1c4a 0x222c38389410d4a 0x2b0431c428791fe 0x141c2a08419085a) (w 0x17a41e68937110e 0x1a942e282870bba 0x211c26f89410d92 0x251c0e887070622))) (q (q (w 0x4c424041d18c46 0x30c363413188ee 0x3ec39c40c38d8a 0x3ad419c8e22850f) (w 0x17e468d8a851db6 0x3522188c697138a 0x188e08f81cf06c2 0x28aa31ec7111441)) (q (w 0x2dec41b40218042 0x1c1e34f88468d8b 0x216a39cc4b31391 0x78445248ff985a) (w 0xe340b34a2b9132 0x216c017885c871b 0xe6463f4a9190be 0x111c55f4399879a)))) (q (q (q (w 0x2b862e883cc957f 0x202c1ae897116c5 0x108454387b7078a 0x36da405c697030a) (w 0x2a1e07b8303090a 0x211a5a2c0f317c1 0x24245a242098412 0x1c141664b4590fe)) (q (w 0x21fc5a28b52859b 0xd261a487a4968b 0xb1a49ecdf11279 0x211a330c6610cee) (w 0x1d24440419f833e 0x21fc1818b45021e 0xc0c0778db68e93 0x2d4c1818a74968b))) (q (q (w 0x198c33c82c696c7 0x10a427585670902 0x2d8c022888b0606 0x9745a28133025e) (w 0x4cc1ac837e8267 0x4ce43f825d0606 0x7c40c680ef1ee1 0x4ce42380550266)) (q (w 0x177c0128a87073d 0x1a142a689d10ae2 0x221c2cf87f914f2 0xadc16444298b66) (w 0x10a442349d181c6 0x11246dd8d208853 0x29fc00689b7056e 0x29e4342854d0d1e))))) (q (q (q (q (w 0x221c21480230ff2 0x21fc099859f0b66 0x314a099c6b1108e 0x3bc740442993e6) (w 0x21fc181813313e7 0x29d477980708267 0x38bc0858e810a36 0x2ca45468f2b0cf2)) (q (w 0x1a0443f830301de 0x22a038c1331112 0x12cc36581670bd2 0x11424084eb0a5a) (w 0x10a4006810f026e 0x35c433c81a7034a 0x2ca45318a8d059a 0x1a0418180ef1276))) (q (q (w 0x21fc099888900e2 0xadc4c240458e92 0x392038c30301c6 0x2bcc10c408b834e) (w 0x29d4205802906fe 0x301c15a800d1626 0x1140778b2914c6 0x1c4340887f0606)) (q (w 0x512022c1331112 0x38fa022c04501de 0x640f440718222 0x39661780ca8033) (w 0xa2c6ad8c8f1661 0xb362358b788267 0x2a044458e511209 0x11415b82cd089e)))) (q (q (q (w 0x344c1bf832f0816 0x151c02388890606 0xc0c0228b3f059a 0x380c18d42cd9ee2) (w 0x2db218dc04508d6 0xa24385800d008e 0xb1c6898383056a 0xb3434281a513b2)) (q (w 0x3dc4022846b0606 0x4046b642cd8636 0x11423582cd094e 0x8546ca42cd8606) (w 0xe0c2458687008e 0x29d44788d130282 0x11ac166840b0116 0x85618d8303008a))) (q (q (w 0x2b4a166c65f14d1 0x51618185ad028a 0x221a1c1c6a11121 0x32544db8383028a) (w 0xb1c34289851112 0x4da0a2c0450606 0x1bcc53a815f02da 0x2e24233416d8352)) (q (w 0x34582848b1b26 0x147c115816d0116 0x1bd418d81d513f2 0x159c022846b06b2) (w 0x3dc43ac8303059a 0x51415b86790cca 0x32941158c8882db 0xc0c18d835903aa)))))) (q (q (q (q (q (w 0x51415a8f710eb2 0x24820a2c16d136e 0x23c4689800d02d6 0xb340cb88c7060e) (w 0xda20b5cf710606 0xdfc197802f1546 0x32542358b3f0352 0x148c02289851112)) (q (w 0xb1c3428145042a 0x5b60b58f710606 0x3d4c0a0853715f9 0x1a140b6840b14ea) (w 0x51418182c7042a 0x2b4c448416d82d6 0x31cc444802f112a 0xc0c0b58937008a))) (q (q (w 0x5ae2448a80808b 0x41c04c8bc31609 0x6944ec800d0432 0xad468f82b70116) (w 0x1141818f7102da 0x1160a2821502d6 0x11460181450429 0x16cc00240458606)) (q (w 0x5162d580048117 0x211a022c0ef0089 0x3c4517406780ce 0x5b6102884682d7) (w 0x14644f0866f099d 0x81669983cc83ab 0x2aaa10ac23b0b25 0x1f1211dc11105f2)))) (q (q (q (w 0x8d2181c6a30d16 0xffc5244307852a 0x23441c1cd530637 0xf545cb440b8cae) (w 0x133e17b89b088cf 0x146625c84c1156d 0x76229bcad71075 0x34240be8213011e)) (q (w 0x2a222a3c3650a3a 0x123c3f0466589c6 0x147c6c98cb28d43 0x1d2656b88308de7) (w 0x59a024c0950091 0xacc1284759963e 0x94417b890a84a3 0x199444742518566))) (q (q (w 0x226c4258083000a 0x15ec7658547079a 0x207c1b28d450782 0x5fc34682b304a2) (w 0x2cc2128c7490306 0xbdc1074547968e 0x19967068842841f 0x15041ee8e4f0919)) (q (w 0x1f161e68f19084a 0x19c43e2861f0a8d 0x14445228ce50cbe 0x2cdc03b454781f2) (w 0x2cc4618809d04b6 0xb2c0d18023034e 0x1de32f86e101f2 0x136443e831f10fd))))) (q (q (q (q (w 0x1e4c598808502ce 0x151c1b580f900ee 0x48c2888a6f0ac2 0xf3478c808680ef) (w 0x83c15982e100ee 0x34537856101f2 0x1a3408e81190226 0x60c12888810a22)) (q (w 0x282203bc3650e92 0x3e403b87ff059a 0x464089820f001a 0x1a34159851106ca) (w 0x1d240c182511102 0x21e63185ae80ef 0x197c5d7409d960e 0x285c50482370432))) (q (q (w 0x2c1c1fc85f713ae 0x1b3c1b585c70b5e 0x1a34138884704ea 0x94626c8a88841f) (w 0x83c410889100fa 0xeac0058577005e 0xd940de8511163e 0x94444a42718566)) (q (w 0x946412802f00fa 0x16cc2888a3d04e2 0xeac444884704a2 0x2f342888a3d06ca) (w 0x34418817f10fe 0xd940de811d0226 0x94603b82b30212 0x5a45e78db30b91)))) (q (q (q (w 0x2eb451d88ab0d56 0x223c4b586f3041e 0x24a407c88ad000a 0x226c64f807d0956) (w 0x5fc0c1881f114e 0x474005857706d6 0x1dc12883650756 0x20f45e786a084e3)) (q (w 0x25ac3798889041e 0x2044419807d008e 0x13144158185000a 0x20e441a800d163e) (w 0x6f408983ab04e2 0x1b3c15982cf06ca 0x47403b800b0aee 0xca089cad704a2))) (q (q (w 0x286c03483cd07ba 0x197c2ac40338346 0x68c0b382cb1e32 0x2c7c0a4800d010a) (w 0x1ff4288817903ee 0x1a341598365037a 0x5e603b8113010b 0xb2c41a865f1ddd)) (q (w 0x3441981a3000a 0xf344758e2f09c6 0x20442bd8081069e 0x20dc58f882b030a) (w 0x83e59883c106d6 0x145d6851d10fd 0x139c165888f0cbe 0x3e458681a317c6)))))))) (q (q (q (q (q (q (q (w 0x24a41e688eb001a 0x60c40f857b0102 0xf04598820f02fe 0x5e41b281bd0ffa) (w 0x1cd4005836b0566 0x1de56b80770226 0x44e40e802f1035 0x10c177865d058d)) (q (w 0x8c53141798566 0x42417c80f3026e 0x5e44b0800c841f 0xbe40778137147e) (w 0x31020bcc20f0212 0x10cc5d9420f8566 0x2cf40ba83cd02ae 0x199c12482e70086))) (q (q (w 0x2a9a128c08f0cd6 0xd6c74a894f1c4a 0x44c12882e917aa 0x327c58f883102fe) (w 0x924107856701f2 0x5e4333866b0d26 0x29d459b815e8493 0xbc45ea88c500fa)) (q (w 0x10c5d9415f81f2 0x2f54040857f001a 0x57c64f88c505de 0x23c1e4415f8566) (w 0x24ec4d8800d193e 0x1234282853f0e1a 0x10cc21b83cd1e32 0x924089815f085a)))) (q (q (q (w 0x1dc0bc883102fe 0x57e1598c4106d6 0x8bc5768dc703d9 0x211c56f818d129e) (w 0x198c4bb800d13be 0xbc44f387bf0946 0x23140d58bd506b6 0x4742858b4b0ec2)) (q (w 0x5e4159824902be 0x20440c1881e82bf 0x5fc0c288368493 0xa5c46488aa84a3) (w 0x35f4576884d1152 0x60c457800d0a76 0xbc44f380811062 0x23140d5832f17aa))) (q (q (w 0x1a4c08e8b4b0ec2 0x94412480770566 0x212a138c17902be 0x3400285f1152a) (w 0x3104178888f0afe 0xb8615988c517aa 0x247449483a50ecd 0x14238859f1272)) (q (w 0xc7e620888e85cf 0x327c07c896905ce 0xc7a170c2b305c2 0x60c44d82b3000a) (w 0x57c0bc82711062 0x247434f884a85cf 0x226c170869105ce 0x92413888310306))))) (q (q (q (q (w 0x57e0bc815f04a2 0x9262e983d70f0d 0x4746a4804902f9 0x9460bc88308093) (w 0x9c626f85e51821 0x17dc04d83b3082d 0x18cc1e68b1f0832 0x17142f78e3b1f32)) (q (w 0x170a04dc9a504ea 0x235444285950016 0xb6c16f832f05ee 0x2d2216dc6950cde) (w 0x20a471283250102 0x128c52782db134a 0x84c128817f0ce2 0x57c03b82710a16))) (q (q (w 0xb6c04d8e0885b7 0x1a0417b88470b66 0x26e285815f09be 0xb6e07e8da30145) (w 0x21f416fc02f10fd 0x9c416d809b05c3 0x26e13888870566 0x2284412850b0091)) (q (w 0x32ac6a4404984ae 0x2c7c17081190a16 0x1c7212bc2b3124a 0x2c0d2866f0b82) (w 0xb6c04d82571336 0xbdc159821304e2 0x95204dc4df02be 0x13ac28283cd0bd2)))) (q (q (q (w 0x28ac59e8a970bf2 0x95e5ea84df0226 0xf3454d85e909c1 0x134439d8ccf039e) (w 0x137c340825701fa 0x2f540de88850232 0x28c17042578566 0xacc0de804904ae)) (q (w 0xa463c404997aa 0x2c7c03d8ba502c6 0x7da014c4df0d02 0x464024850b0c46) (w 0x256a014c2b30052 0x28c460885d10d4a 0x1dc1b5809b0052 0x5fc0af82f702f2))) (q (q (w 0x582014c4df04a2 0x27c07c8d090102 0x474266814d001a 0x2c32024c50b1696) (w 0x1f6404780731e32 0x10dc14b884f017e 0x20642858d090102 0x57c17b817f02f2)) (q (w 0x39c0b1407384a2 0x23c0ba409b8292 0x2c340b18b1f193e 0x2c7c0ab8c70813f) (w 0x46459e83cc8147 0x59c041800d01cf 0x5340a587c70146 0x26c5868437013e)))))) (q (q (q (q (q (w 0x59c0518164813f 0x27c5ea8081052e 0xb740bb409f886e 0x172400640a382f6) (w 0x2f540a4814b01ce 0xf3404b884f0146 0x1af41b788cb09d6 0x136444483690d2e)) (q (w 0x27c25984cd09ba 0x1cc0af8029086e 0x5fc40c407380ee 0xf32039c07304a2) (w 0x3f4373809f97c6 0xa438684d912a6 0x39e039836b00ee 0x534282808f0145))) (q (q (w 0x10cc52983cd001a 0x3f450a895301ce 0x57c039870d09b2 0x39e1b580770052) (w 0x376c051808f0091 0x1232024c14d0a0a 0xf342a284331292 0x221a024cf190092)) (q (w 0x12cc44188891a1e 0x8ac5d286851116 0x56424680bb1a12 0x10b4051854302b6) (w 0x124287809712a6 0x1dc38682f702f2 0x57c1b5802900e6 0x9440bf881901ce)))) (q (q (q (w 0xdbc75b89b48053 0x10642a08a6b0966 0x1ce1d180ae8093 0x9440c180291101) (w 0x133c5e087348053 0x1de2358b0b108e 0x33fc00689ab1101 0x1c0c26d40a38882)) (q (w 0x39e3518914815f 0x52642e80471721 0x342a0acca990d95 0x20c20afc68b0216) (w 0x1a1c4cb4161808a 0x546356815082f7 0x18220fbc51b1a05 0x16841d342518d1a))) (q (q (w 0x5c6345817084af 0x1f82062c6fd0189 0x1a1c5b8427181f6 0xb76344899885b7) (w 0x2ca2066c68b0199 0x37c406542e78d02 0x91633e8244863f 0x40a192c6a311dd)) (q (w 0x1a2c3ce410385f2 0xe8e2d4873086b7 0x36921d3c6051919 0x1cf406543ab8d0e) (w 0xf263008a668767 0x1b321eec8e312bd 0x1ac467444338a92 0xa361468846891b))))) (q (q (q (q (w 0x211a147c28f108d 0x66442342918522 0x65e0cb88468333 0x211a140c281108d) (w 0xa6c42342998532 0x13162dd88468537 0x211a266c5b7108d 0xbec42344cf8b72)) (q (w 0xc06180884685f7 0x211a14ec29d108d 0xa0c4234285850a 0x7d60fa88468507) (w 0x211a0fcc1f9108d 0x1b4423406f80de 0x1ae035884680db 0x211a032c065108d))) (q (q (w 0xbfc423419d833a 0xbde17b884685ff 0x211a0fec1fd108d 0x71c42341c5838a) (w 0x7360e68846838f 0x211a0e5c1cb108d 0x684423419b8336 0x7ce0f988468343)) (q (w 0x211a0e4c1c9108d 0x8044234305860a 0x7fe0ff88468403 0x211a103c207108d) (w 0x7740eb42038406 0x7660ee81d883af 0x1d20d4c1dd0351 0x774184407583ba)))) (q (q (q (w 0x136e0ee85c28613 0x1a720eec1dd0b81 0x92c06544dd800a 0xde401b83768497) (w 0x13861558b7e806f 0x3daa282c18d1815 0x67c2b8453b8b8a 0x93c0eb45458d0a)) (q (w 0x158634185728a8f 0x102a1a2c9710689 0xb5416c82ab0482 0x30cc4da88fa8817) (w 0x31344e58a268aff 0x125c20545a18866 0x102e34b83371aa6 0x16de34982ff1cb1))) (q (q (w 0x1fc147806b017d 0x16ee34382ca8b73 0x164c2ce81d7099d 0x170666a860f0cde) (w 0x170e339865f16ed 0x17261b3861b10a9 0x24d22e8c72108a9 0x12fc27a85250c6e)) (q (w 0xa1410c45f18d2e 0x12c58b46098522 0x14743cf817d0ce2 0x2552311c10b0d16) (w 0xe542b746378dee 0x23c0ec469d8bbe 0x1bc424986ee8d3f 0x228c74f88a48927))))))) (q (q (q (q (q (q (w 0x1a9607e82c28d43 0x1ab641f80471065 0x21f2366c0670019 0x72c2db46e1808e) (w 0x1b9e70c81d88b6f 0x161c0c785fb0715 0x6cc2a485c7135a 0x161e19883350b52)) (q (w 0x17ee2e38b070715 0xe56271839508c1 0x2812230c32f1759 0x686266854d0342) (w 0x2cea1a9c3530f49 0x12c0be46f38a36 0x1cc61cd8a8e8e3b 0xb0a39ac0f30271))) (q (q (w 0x1cf6079873b833a 0xb22010c0250041 0xc142cb82b7033e 0x314445645978d0e) (w 0x8243e1816c8e93 0x1d9e148820882db 0x35421e9c3d31bd1 0x271c0604787833e)) (q (w 0xa0410c479d866e 0x72c26782068f4b 0x190432386ec8f87 0x1da43a681868c83) (w 0xbe41598c48830f 0x61e19381868c8f 0x204376c0651885 0x1f1619c87c88e9b)))) (q (q (q (w 0x23cc4878eed1995 0x1a5c2a48a510db6 0x1f2659184aa8db7 0xe123ecc4051201) (w 0xb642fb832f1576 0x12aa3f0c1b31c72 0x39a255c8ad0ebe 0x38bc36147fd8d02)) (q (w 0x2b6c31647ff9a3a 0xb3c5fd43bd877a 0x8640cb82088c5b 0x10d2415c1c50086) (w 0x15f2421cb8909c6 0x27a22bec4cf038e 0x251449948478366 0x872425c4c5033e))) (q (q (w 0x15ba426c5dd0016 0x34ea462c4c5033e 0x231e345850902aa 0x231232ec65d1001) (w 0x91a400cb890bbe 0x91e3078c05137e 0x9fc2318cf918d5 0x28642eb83cc91a3)) (q (w 0x2ec456786ee8baf 0x20ae415820091ab 0x132626485030a81 0x17042ce804d1c15) (w 0x19bc30788d90d12 0x193a026c50919aa 0x1f02281c4310bce 0x296c1e6458d8b1a))))) (q (q (q (q (w 0xa9e24182a70802 0x2122200c0950d3d 0x2322e0c19b0bc2 0x66c2b6408d8a3a) (w 0x320cdc67d0bd6 0x1a7e033864f80da 0x216438986a30119 0x4fc15d869e811b)) (q (w 0x52417f81091216 0x236389808d0916 0x258a15dc19713bd 0xd943cf40e381c6) (w 0xef217fc68d0a3a 0x11e433c840f009e 0x14741b2847b1412 0x47424886a30d1a))) (q (q (w 0x12bc04688590e26 0x47c3b0408d8e26 0xaea08fc2f70392 0x128215dc68105ee) (w 0x1c1c061440f92de 0x1442e40c38576 0xd94129447b90b6 0x216404682538a3a)) (q (w 0x1a04061408d881e 0x87c77840c38d46 0x122e0cb8a62881f 0x1bc4f944a18452) (w 0x1a8c3408d8f1032 0x1443f8887060a 0x42c25044af92de 0x21fc25787131672)))) (q (q (q (w 0xc144b786cf000a 0x1286440886b10fa 0x1e7c257c8051205 0x1f0628e868b08f2) (w 0x34154819d0595 0x2d2c08d82d5163e 0x1f42cc80b685ab 0x2c7c0068055015a)) (q (w 0x1e7c12c811b0256 0x1a2c34086a30dea 0x100a05bc51d1696 0xcbc1b786ef0d2a) (w 0xb5414787c084b3 0x206405b832f1206 0x221c35186811b1e 0x37aa16ac96f0306))) (q (q (w 0x23ec2fd80db0726 0x32d41fb87a308aa 0x12f45a187d3144e 0x27ec13382d51112) (w 0x221c418887f0306 0x128424886cf000a 0x21ac43e896f011a 0x34646348476811b)) (q (w 0x1a2c37786f10ce2 0x236046888085ab 0x2d2c23bc6cd026d 0x1cf443f83e911da) (w 0x12860028123060a 0x166620a83c10799 0x3a022fdc19f0585 0x35c6cd46cd80de)))))) (q (q (w 0xd1c44483050bf6 0xd1e04684a10c96 0x334250c7fd0799 0x21fc066c6f71a3a) (w 0xd1c0028491011a 0x60c014882c8bf7 0x36c2d082928f83 0x11546f58e9101b2)) (q (w 0xfdc442883111f6 0x34f465a85330a5e 0x168625e80050c4a 0xd6c481863b1729) (w 0x151446287ed0cde 0x31dc4c50a3a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,6980034645),(4,69823915677937673894011027),(5,15504023735),(12,1771072099552969424901),(16,9002984003701568512133),(19,9445746397715199795397),(20,12281454625),(21,14228693133),(22,1026874047126118425),(23,15100207189),(24,73753072152125359902728340),(25,4422075377183936797725495122821253),(26,21104030014089462360109902238228889646),(27,292768064330792985),(29,68725852823612),(31,125354057506916),(34,1581209),(35,16980287575),(36,5192853998652575074272923622055969),(37,15436669071),(38,5192928280801167213442283418861742),(39,9076694405056833142919),(40,1148550411634647175),(47,79792683055667943508590596),(50,79723788034088),(51,84121834545192),(53,79723788017704),(54,84121834528808),(55,84122371432488),(56,1108003718115483801),(57,5132046385739697410853281790525572),(58,83572548509737),(59,9335092951020737404953),(60,468429893160804397),(61,139103321620620),(66,1148544913673478294),(67,20937876514617858110839654367917080617),(68,117111747092628),(69,62128246136873),(70,77077876473539064298471464),(73,981896878684758151),(77,1802387),(78,20937876514619975059198563224094343209),(79,981901830580764817),(81,626472017007635983251549601888),(82,5476443726140886613743508215889926),(83,1013427578131185728),(84,3837170492802037260324),(85,8523395679932774555780),(86,1148557009576632468),(87,139104395993293),(88,999905232027787406),(89,1040437079320592448),(91,42374274409554657678146205235236044825),(92,563001636575420442),(96,38388006963242141405921340),(97,9445881522748598444072),(98,1148550411231920335),(99,4094124087),(100,1148557008301646037),(101,8322211925),(102,9408979020804184015063),(103,1085495068914892973),(104,1085494519158989007),(105,14362148949),(106,8523368657784918974599),(111,1148557009375387838),(113,1098979476430332051),(114,53332153114692),(115,1153061709319930061),(116,1099002018633785491),(118,7969682573058819375249),(122,8449599696438547390597),(129,1108011415166705817),(134,4686035995257477783598),(137,1013427578130792464),(143,118209782013992),(144,9335137994715539447972),(152,74357129229057803179991193),(153,1148550410090455176),(158,7969880750134456926341),(162,56630687997993),(163,30829748429675369062522886),(164,139102583701558),(167,1062975421309100165),(168,120960977658043),(169,279253416419860484),(170,9408852906269715611783),(172,76473561164708686467727524),(174,1824005133320118278),(175,1148536116573946009),(176,1581080),(181,1099002018432221337),(182,574473698252265853157117050920),(184,9445881515601102069975),(188,1499289),(189,14295531667),(195,2535538904591296874710678026518544),(196,628949710585643652334887755968),(200,8560329651539981901879),(203,11611185192),(204,95118829854760),(205,9335097462319832473640),(206,11074052136),(207,15369281576),(208,1040457422299242536),(212,1026915284114505769),(215,2029312998089439625220),(219,2361462498150515572743),(221,255041339906525182220868722709),(222,1040435979809603719),(223,9335137992517187502287),(224,727940178934492593807220351012),(225,3763487110844574400551),(226,96218475716648),(227,127005338427432),(228,100616522227752),(229,127005875298344),(230,127004801294376),(232,16980385985),(233,9076838540037728886919),(234,77077913376038259464462529),(235,819750800901324841),(236,1035923583015108649),(237,15504023606),(238,131957033582633),(240,16979255381),(243,562985691710447648),(249,128104313167912),(250,101716705206312),(251,118761685901447),(252,128104984256552),(253,1842018978986401798),(254,128105521127464),(255,6789194543930004275240),(256,8560118009300832780328),(257,8560081975006121230376),(258,8892312541508280656008),(259,8560118009300832550952),(260,8560118009300698333224),(263,14295695543),(264,220455974060076),(266,9076870068535266394199),(267,12953510000),(270,596759038729724023150615363766),(272,1153061708313092311),(276,9445881515600564813974),(281,138554371768461),(285,1148536114761793689),(290,9335137995816192155860),(291,633902378396466153429483135184),(292,563017030543646797),(293,302089107283003952454703890501),(296,140754602909879),(297,1153061708447277239),(298,76473561164703732423573598),(299,508963389520404559),(300,42540468488699838432398553972463886369),(304,1436703261813415940),(307,508942495712141344),(309,16980353120),(311,123617277034373528068292625),(312,981903480318443653),(315,508929300297293832),(317,2292184663456304618860934349520912),(318,2271790826856705208398020044193808),(319,14295408774),(320,106114751782952),(321,97318524297256),(322,132503030849576),(323,9002979499001959817349),(324,132504104681649),(325,1085481871150817416),(326,106114751766568),(327,97318390079528),(328,132503030833192),(329,4132561619850535206916),(332,106114751537192),(333,132504104607784),(334,132503030603816),(335,3579073722100576870440),(336,4685968447310448222249),(337,6789068420597026693212),(338,131956429430928),(339,1153054010859249877),(343,1157557610485874752),(344,792729751416569992),(349,139100503253032),(350,4132561602806427197444),(353,12349374612),(358,16845832340),(362,77380661330763833635692734),(365,120960776315090),(366,9445881522747994726607),(367,15101247573),(368,15101247700),(369,1013428127484280985),(370,9408879910273146044582),(371,139100570402969),(372,855785096552431766),(376,12349448325),(377,828746454008995975),(379,12416639016),(381,106115288719400),(382,139103657705574),(383,77078245453459833499345046),(384,12953526312),(385,1153061709319880919),(386,12416393256),(387,8892393599154546573452),(388,864792845495762985),(391,29017724939481407440912404),(392,38388006967746843095261249),(393,139104396026081),(394,125906430623878),(395,14499582224938847010854),(396,4686022496006420889647),(397,33854018585813373099032620),(399,67076048461901),(400,3210111805282712813593),(401,3542202753600629358668),(402,9408979014206577369281),(415,69825297129531),(416,1432213955031851062),(418,314473646348316744244521140240),(419,5172583969056915415714736913424424),(420,1031442525121339524),(421,16778797243),(422,9408979014206107541697),(423,1148538862936686737),(425,1148536115432972420),(427,1135037413527888044),(429,1153061708514386092),(430,1842040971433844782),(433,140200551833772),(436,1144038014773264510),(446,53332421550148),(448,33853944789822183766851600),(449,21103969164386584899639153138088656940),(453,2535581006341135234067634657280044),(454,9298167936027599208588),(455,55531041619973),(458,1031443076219510932),(460,72846340952475784269037701),(465,508963388110790697),(467,4685941425715099918383),(468,69827377619015),(469,972894631594500189),(473,61578758774869),(477,1139528367697231896),(478,5172583969057284454208143283634310),(480,140202430939286),(481,9408924972660920164535),(482,224306412503116),(483,1135030266232471759),(484,38388006967750691788636218),(489,38084705520616069168504910),(491,68727664648261),(493,563017027993190445),(494,628937015646912955181301923987),(498,30226540096645993069133849),(500,1220632),(502,1035951623716372582),(503,4686036001857030864941),(504,123708011634800),(506,1031441425005691013),(508,508966138500735024),(509,4058752127208774164559),(512,1035919733248090153),(513,563017030140862524),(515,139646366089276),(517,38388006963242143821865015),(518,9003096602489420095684),(519,508963937866719277),(520,572019281996062765),(522,1148536116372553878),(526,436900846203306001),(528,563003284902903825),(530,1153045214564909261),(532,131951059804241),(537,463926289104052231),(538,8449599695888791928980),(542,117108055900307),(543,495452590638030889),(545,1098998720098902164),(546,73752887684684618646315140),(549,1085488469428805780),(550,9445818454208719339668),(552,5111761501465224958596606862622853),(557,9335083949871146320005),(559,69219305198682468769243342),(560,631425591586592153365460287551),(562,8892371100950639321294),(563,37480722248666069948809260),(564,9261364524272049627284),(570,633902377916805766566206816407),(571,55616233081580814924283944),(572,999917878962077846),(573,963886880704495670),(574,74357424381469331744276617),(575,4685981937217938071569),(581,101166680842280),(582,1080994217461973117),(585,77380661402826375878394028),(586,38387564205356125113475113),(587,563017030409134125),(588,990910679573217428),(589,9076811516241478590662),(590,140203907473601),(592,1153061709319717070),(593,999917328870719671),(594,436884902009708561),(595,14295695507),(596,9408924972111030304961),(597,1148550411164024928),(598,999917329071923353),(599,9408875414920392736913),(600,21104030009139818081420627422470307865),(610,132506789388328),(611,572019281995685929),(612,9445881507354026614992),(613,9408979023553701355741),(614,128108608659496),(615,132506789404712),(616,14698586260),(617,139104597410011),(618,9445818456959042101453),(621,131957033566249),(622,38388006967750141697253431),(624,21103766337807413642596781072987815977),(630,6510305367),(633,83569393803297),(639,866596112242166784197556568142),(641,77380144857960215316136109),(642,134152364269589),(652,38388006891179600975142974),(656,4685981958109330333737),(660,120957957210257),(661,1157494381789184064),(666,123709488275639),(667,1148544361098428440),(669,130300517253171),(674,1044961022799544360),(675,860287595594170409),(677,1819489987813892140),(679,75566940623003356736667826),(682,572025876515348512),(684,9408965512752537256086),(687,4685981960860659482665),(688,8707894651364685938852),(689,468429891147636781),(691,16577396884),(692,247613700334958727173232443396),(693,1031448573240705197),(695,1062977070777794724),(698,13429734148748914237484),(700,468430990793433129),(701,1148531717184864401),(702,9076883578784056729640),(703,309517654397570906560058212428),(706,5354823561848324623229600619634694),(707,2535581006038903779156830873641001),(708,2555860940064782192764921791856684),(709,633902377325937933076073472041),(710,74357424422003927817052366),(711,1139536614974324909),(712,1098979476094730374),(715,7969952790685729054760),(716,1148536116171227286),(717,35737819275296),(720,40047658703601288273652606067731341344),(722,463926289976598566),(727,4612194985665198825513),(731,8523364136590958075944),(732,936843839980740648),(733,117109935079572),(735,128108541542441),(736,8892371100950303449128),(737,16845742213),(740,77077876478042664596930735),(741,1153045214564819141),(744,1824008432324386822),(747,9445881510652964077758),(748,1153061707238989974),(753,120960574431366),(758,9076770979995400216723),(760,21104030014091880470053096371689832492),(762,1040450275608510599),(765,42374274384794043060883689950811955240),(771,1148555359436914863),(772,132503634845736),(784,16443228347),(785,9408920467960707399833),(790,77379185420079704514199616),(791,34156176262740237086933000),(794,563005484933021741),(795,140204713058509),(797,9408924971010579005480),(798,9372085532106606420160),(800,77078245480487479785537713),(803,134152700764244),(805,15436906601),(807,689131016531525672),(814,1153061708783010014),(816,15235219604),(818,633902378211998708843492786366),(820,1148548762098712766),(829,9408947497255791378619),(846,8892375604549931081892),(847,84122438541352),(848,9372081014205542219836),(850,14295695524),(854,684615318920396824),(855,609136020532996765649315479700),(857,7231862348606625349765),(858,1148553161084747969),(863,123709756711065),(865,1148557009375502556),(866,968391028074348568),(868,140754468831452),(870,7932928698149116190760),(872,17114587340),(873,125359091261650),(874,76774980764688875527520398),(877,2576175536109455283082613892792364),(880,16979255380),(881,138001058660500),(882,9003096602489420021869),(883,69521425955105633276846121),(884,1148550411634614491),(886,792713258406567976),(888,1153061708313116862),(889,968387732090044561),(899,15369429032),(906,138544975421525),(907,12953510064),(908,1139543212245557312),(909,9408979023553701355727),(910,1035949973442117782),(911,213858904293420),(912,1824004580007124998),(913,309519165554809363060064665606),(914,562985690569318417),(916,36876001084429078507143212),(917,3252489),(918,36875927261441581319364686),(919,3350793),(920,1031442526463271045),(921,3318031),(922,972861642218995845),(924,42540468488705584999568908849211900029),(925,101165002956840),(926,101165338501160),(927,1324114369231257619),(928,116010826104980),(929,3689731631706561101828),(930,572024229395554336),(932,123153624596567),(933,134152969289876),(934,792728651904901160),(936,3350817),(938,3219749),(939,3252517),(940,14765097094),(941,1148557008704381135),(942,3350821),(943,140204713058519),(944,968375087236694166),(945,3252519),(946,1148541614467260563),(947,72846340749789059206938664),(948,216057927548972),(949,73753035317191154599231637),(950,217707194990636),(951,106115287662616),(952,222105241501740),(953,224854020571180),(954,468396903785209861),(955,140204712829040),(956,33853944789827131569438764),(957,77078356133924276428005582),(958,1153060607593054356),(959,6715182364560563404854),(960,12483657775),(961,3320792278522472734724),(962,139102651064516),(963,1031425482019733544),(964,4169432591651031146543),(965,68726053888055),(968,37783101318059662709833774),(969,1148555360443424943),(973,1148555359034204353),(974,4686036000755103006775),(975,631424986976148929156377723030),(976,3219781),(977,3252549),(978,869296994543566888),(979,3318085),(981,562985690569449504),(982,2576138397908276654113774499119148),(983,3252551),(984,3285319),(985,3318087),(987,222657145061452),(988,15053106176229332672544),(989,217709342736460),(990,224307217989731),(991,74356280539203979342659716),(992,684600474036781089),(993,72846303856306410151280680),(994,572025879065534511),(995,132503634845841),(996,1148557008234356832),(997,3318097),(1000,968378385771675814),(1001,4612122914325856264217),(1002,596753900130835802982527934599),(1003,15053106176229601189969),(1004,9445818463005751959728),(1005,11207630898),(1006,37782363340203724858834988),(1007,3318111),(1008,5192928282312693278665826730696745),(1010,864760401983094808),(1011,4612172464368527114300),(1012,4648867771589668995111),(1013,4648867770489754763308),(1014,1085495068914647213),(1016,486445941138726917),(1017,3285357),(1018,508942496047505425),(1019,1010196855121254340687550840876),(1020,15301681193),(1023,1148557009375502551),(1024,72846230222468997331918888),(1026,1035937327514755217),(1027,9408924972111030395086),(1028,125906363555973),(1029,4686035998007196393489),(1030,508942496181723153),(1031,1080989267109158966),(1033,1148550411231862937),(1045,70124560555203011552534568),(1057,69219046921744689315553428),(1058,31133160660864922755940356),(1059,4058752127206357917737),(1061,1153060609002872872),(1062,76473450493252543580922068),(1063,1085481871016599694),(1064,74357498236005664011919492),(1065,1139548160047939757),(1066,631421964366411451708906930366),(1114,37783101318042068376133636),(1115,4612194982366663901220),(1123,77077507516135194125549774),(1124,4685981958661636341798),(1125,69827377741886),(1126,68725651152941),(1127,1139548160517701811),(1128,73752777004220180550238342),(1129,1071984270166614182),(1130,633902378211998708843492769982),(1131,15301746793),(1133,1080989269122424916),(1134,8254898231),(1135,8818584112559428124822),(1136,73752887684684622807548052),(1138,9408839395470833500310),(1139,140202162692249),(1140,69827377725500),(1142,10268893316),(1144,12953575596),(1146,1148557009576755393),(1147,1013430876733325465),(1148,77077913186856835860447377),(1149,4649007398023202455628),(1150,1153061709319930076),(1151,9298113876332685008950),(1153,17114325164),(1154,119307280056404),(1155,508967237945262128),(1156,119307280056406),(1158,309512213788597724866498904108),(1159,69827377872990),(1160,101709120864280),(1161,69827377872958),(1163,2576145825548512420449066393706528),(1164,572025878461554743),(1165,53329065615377),(1167,436871705521192977),(1169,138544975355924),(1171,631405037375556267319692230688),(1173,1080989267780247616),(1174,10268876884),(1175,1153060609002873052),(1176,140754468831411),(1177,9335137996365948010660),(1178,3320765255823988736044),(1181,16980050067),(1182,2535603291679657116653693771825196),(1183,1144040764491153513),(1184,140754468946140),(1185,120960709206169),(1187,16980295765),(1189,1751935993403334700),(1190,15435898981),(1191,105015844151461),(1192,140754468700371),(1194,140754468872397),(1195,1080989265095893016),(1196,571992890495336480),(1198,20771479594041850855665352362491830304),(1201,134152768118932),(1202,134154714275993),(1203,9076870067984168173734),(1205,17114554581),(1206,14429986999),(1207,16108011625),(1209,123709488152729),(1210,69825498669118),(1212,1139534415481462938),(1213,1148557009174143191),(1214,72846562326921515114274992),(1215,1153060607929016473),(1216,1139543212245393585),(1217,2576175538829759720132764454305838),(1219,139100570443910),(1220,127007486173270),(1221,571992890495352870),(1222,1130522268155822230),(1223,972878684850552965),(1224,74357940935341591244529842),(1225,53332153114644),(1226,33854018585810625662386222),(1230,999917878962077875),(1231,623995533130310267332200071364),(1232,125359091261619),(1233,562985691509088288),(1234,16980336855),(1235,9335097462319832735908),(1236,76774980764688875326193806),(1237,1139534415213011077),(1239,9445881516150522314959),(1240,139100570443909),(1241,999917327528108167),(1242,69827377856604),(1244,140753663172791),(1245,8855464076159572877366),(1246,633898146676441616215547707565),(1247,9445818464106941382829),(1248,77078319244940828349309135),(1249,140204578291884),(1250,563017031214440493),(1251,4686036006802416959543),(1252,42540468488705584999568901700238418012),(1253,218254266122244),(1254,999899734134145166),(1255,140750441799847),(1256,1098979475155263635),(1257,131956697178221),(1258,22542136057873),(1259,38085258954455229361668140),(1261,74355948497810652302508182),(1262,9002812838870061326404),(1263,134152768118948),(1264,9408884439714182652111),(1265,9408884439714383716527),(1266,58337459770249213264109617),(1269,34156250045217882449068076),(1270,140202833830103),(1271,2147688453),(1272,1062946280693858449),(1274,77078356138419077612617814),(1275,134151425654835),(1277,508960089911697440),(1278,13221199957),(1279,13826097307),(1280,631419243840523382536120090759),(1281,1004420926618452022),(1283,563017031214735452),(1285,1148544913069760644),(1286,936845491127328910),(1287,31435170547653218599583750),(1288,4686036006805437218917),(1289,132506655170733),(1290,14295687315),(1291,1148553160883421371),(1292,9445881510652964102334),(1294,139102651064473),(1295,972895730905170073),(1296,17181941973),(1297,314474552415622775944287592494),(1298,113260906021007),(1299,14610384306913283522592),(1300,8302025743849005637831),(1301,1144053407936053374),(1302,9445818464106941358256),(1305,936845491261546632),(1306,4685981958111276490793),(1307,77077544414117043151143078),(1308,8523409190731657134287),(1309,1148539961106137233),(1311,116010758906004),(1312,117112082825309),(1313,79167588868105),(1315,1148557008301646014),(1316,33854018585804027250196524),(1317,140202631913617),(1318,463901001410486280),(1320,38387490413869084560539692),(1322,139104395731128),(1323,1139528367697559616),(1324,9445746394417134690503),(1325,9445818456959042117839),(1326,37783101241483074338103300),(1327,4612194982366663966756),(1328,972878684850667653),(1329,12349374617),(1330,70126220933327874010955926),(1334,1040455223410622617),(1336,468430989786751023),(1337,4169428067157797052452),(1339,16980287672),(1340,15435898921),(1341,76473634920157584555679894),(1342,7084297404314439647286),(1345,122604070346814),(1346,572025879736934494),(1349,15235219620),(1351,118211795779737),(1352,963886880704430134),(1353,131956697014313),(1355,999899734134145169),(1357,1130507972356915350),(1358,9335183005970855198870),(1359,9445818456959444795598),(1360,9408852906269715611798),(1362,572019281995743287),(1364,38387564236863727164506116),(1366,120957353230469),(1367,56631627399206),(1368,4169459613796068098093),(1369,1139544861982818427),(1370,120960709206212),(1371,38388006891177951707627582),(1372,77380144830940816575168676),(1374,6494006100305684603015),(1375,74357940935341591244456059),(1376,131951059410985),(1377,1139534415213011092),(1378,1153045214161264733),(1379,1085494518219399313),(1380,76473561182726933536538816),(1381,4686036006805437251688),(1382,77380661402831873436532908),(1384,3689754181594427990020),(1386,16106987561),(1387,17114259609),(1388,9445881516150925017260),(1390,1107989974219956374),(1392,9335137992517053268172),(1393,572013783363805225),(1394,8117540287059971850372),(1395,69826370871351),(1396,8523571287),(1397,4169432557562009690129),(1399,69826438160447),(1400,1098968473193078805),(1401,860283745827127432),(1402,134152768077957),(1403,972878684850651152),(1404,8560329651541592694839),(1405,571992889958408224),(1407,4612172464368527310884),(1408,508960090381459488),(1409,69825296998447),(1411,68726725025851),(1412,1157564208629399648),(1413,8523219974117707292697),(1414,14765138053),(1415,1153061709319692478),(1416,558479892791279660),(1417,106115355779217),(1418,135802035404948),(1420,4058752127208773836841),(1421,3837138962656105013255),(1422,1098979475155222579),(1423,1220742),(1424,9261238420729274294334),(1426,563003285440167968),(1427,15053106167432971141196),(1429,119860458823823),(1430,68725181653069),(1431,4648863265240792809516),(1432,17114185900),(1433,118759605084296),(1434,869292044929081486),(1435,8301732974134400450693),(1436,14967038078),(1440,508942496047636512),(1441,563003286044188704),(1445,1761427),(1446,572010485097603104),(1447,88255422205017766615908356),(1448,68725584339004),(1449,14429503620),(1450,68725651284027),(1451,968388280906293384),(1452,4648867771589467684908),(1453,37480722248671019093557292),(1454,139105000063189),(1455,563012082607079492),(1456,1819489987478298665),(1458,126459138875433),(1459,1842018979590438937),(1460,463926291654434857),(1461,90716957892709),(1463,4161200147),(1465,572019281995767863),(1466,5152341178370925285346085134778534),(1469,15101255893),(1470,106115690905654),(1471,21103766337807413642610294070893183017),(1472,288263915149049900),(1473,7895855035226115022873),(1474,4612172457768974139436),(1475,30239925542919),(1476,1031444175731146949),(1477,436884902144081945),(1478,140754602696880),(1479,4648867771589669011500),(1481,14429986870),(1482,9408965508355497582782),(1483,37480722248663321169739820),(1484,2535541387121168366561799740375044),(1485,563009333223677990),(1486,37783101295547713162223652),(1487,9408974517205159870566),(1488,3837386676580274069545),(1489,140204713058477),(1491,1004420927289540672),(1492,22542136057863),(1493,140203907358896),(1494,631425591586592153365460287678),(1496,1148550411231813822),(1498,140750441808044),(1499,14295769271),(1500,572024229395554366),(1501,101553901355201108105232400),(1502,1824013929413140486),(1503,3984965149810598518789),(1504,118209782145156),(1506,571991791386419244),(1507,7674534665680241918084),(1508,378313914779222020),(1509,9408979020804720935127),(1511,1148550410023346309),(1512,1148557009375445175),(1513,14295687321),(1514,12819292332),(1515,9335151509363248971948),(1516,9408947495606255362220),(1517,9408979020803647135934),(1518,499956188252192823),(1519,1153054008711561361),(1521,117111746887825),(1522,382828510462550021),(1523,4169459613796336648237),(1524,8523409192930747539609),(1525,68726255427661),(1526,463926292258414633),(1527,1837515932202229766),(1528,8275532637153315603952261388664876),(1529,7932928698149116117127),(1530,3837386691975785865248),(1531,936845489248256133),(1532,139101174423700),(1534,73752887684684622807072900),(1535,1135029716073300092),(1536,15089684372816524361732),(1537,132506252222648),(1540,1837521980522930254),(1542,1153060609002873019),(1543,16980123835),(1545,468429892825489444),(1546,633902378211985201893505482950),(1547,1824005679048892420),(1548,127006345191577),(1549,1824027674583752780),(1550,1783495277937418316),(1551,12913288357382778961998),(1553,14967038156),(1554,140202162454711),(1555,4612194982366664065072),(1559,68725986992196),(1561,68726725288027),(1565,120960037585041),(1566,572010483352526873),(1567,1153061699789250623),(1568,14295695538),(1570,970583076095590595141503926313),(1571,1026922426577371176),(1572,1098979476094787668),(1574,3837386693622905561120),(1575,4685981960860659916841),(1579,1643868844672458756),(1582,468430992672694351),(1584,563012082741321796),(1586,454914145603756037),(1587,42374132388109497791028127430919815206),(1590,123709890928846),(1591,33853944789819433645621292),(1592,936845489248239751),(1594,25994783133577488414113798),(1595,47832447205383),(1598,1459212463857246217),(1600,990909030104334489),(1602,508960090381090833),(1603,689131017068421254),(1605,572018181410316326),(1609,140203907539137),(1612,4685981958661636284457),(1613,828746454143213701),(1615,12282159236),(1617,14905478154053365456928),(1620,311994743918393534265583566886),(1621,999903582089298055),(1623,1085487370991141009),(1624,508966138433806372),(1626,563000535318634528),(1627,52232909922324),(1630,999896435129499790),(1633,9076870068535266394247),(1634,53330676228116),(1635,9408821374473576038545),(1636,990909030104236166),(1638,1099004215106371717),(1639,1013423728363954326),(1641,69826370822199),(1642,9445881521099398504670),(1648,130300651741276),(1649,1148536114761842854),(1653,17114833121),(1655,76473782561666368001491150),(1657,9076770979996205965462),(1659,9445881521099733852350),(1660,9002984002601856114836),(1661,436884902143926289),(1662,8449622214436684669076),(1663,9076798002144061571207),(1664,8191327264457945718919),(1666,5152341178370962201361577613508743),(1667,9076838537839242788999),(1668,999917327058567313),(1670,4686035998007800373303),(1671,572025879736918108),(1672,9076798001593970188423),(1673,106115221553324),(1674,2231322579063310909998977780138028),(1675,999912929481638023),(1677,572025879736934462),(1678,1148557009375387855),(1682,138554573168781),(1684,571992890830938160),(1687,9076798003793396162695),(1688,4169459613797343305769),(1689,1085480221950484616),(1690,140204713058533),(1691,2597141),(1692,77380661380308926557970608),(1694,563003285440143392),(1695,9076811514592278274198),(1696,508960088569397265),(1697,1108005919353659542),(1703,1139548161054703709),(1705,572024230267854903),(1706,468412297619251205),(1709,140203907227793),(1710,4686036006805034360880),(1711,8523251547150365376678),(1712,3099332257798080741380),(1713,9372080965826292457557),(1714,9371513496330056687701),(1716,140202833617080),(1719,8302034750497363517593),(1721,563000534983090213),(1723,8523620439),(1724,72846562344937562689806512),(1725,68726054150194),(1728,932341889620869256),(1730,14429642884),(1731,1139534415213011097),(1733,1076479072627450006),(1735,626473226744648405331644784657),(1736,4686022496006085025847),(1737,14832804046),(1739,8449613206687674122437),(1740,572025879535558743),(1741,68725986992148),(1745,125906028175508),(1747,69521425955105635625517190),(1748,2576175538829833489089161882615852),(1749,1040453574210543748),(1750,3837215523849904463880),(1752,4169432557562143907857),(1754,436884902009765913),(1758,12550570124),(1759,60480052568102),(1760,563012080190726176),(1761,2535541388028047405901083754987552),(1763,83572547723273),(1764,968379483134885942),(1765,9445872508401713119380),(1767,9408924967162288283820),(1768,3837386660635610390535),(1769,968375087236694163),(1770,17181941979),(1774,33539064520742),(1775,8523395679932775022742),(1776,139103322218702),(1777,8449599695888791535749),(1778,4685909879623900274705),(1782,309515236103133249538357248004),(1783,3691298835),(1784,68727664713805),(1785,13503584176538181550119),(1789,1747451633954234372),(1790,972895729361297555),(1791,16107995241),(1797,9408852905719624155286),(1798,1153054010859307213),(1801,2515298598550983041090666382344268),(1802,563017029805154349),(1803,292766964148019217),(1807,69826370846775),(1809,38386900045993434027507756),(1810,123709689569425),(1812,885524789128048197636),(1815,16980353230),(1820,495453140528062505),(1824,8191327264454321799303),(1827,4686022496006420889679),(1834,1148550411634647206),(1838,508960090381033489),(1842,28715419661567709145317420),(1854,1315075283132653589),(1855,468429893160902701),(1857,14765211781),(1858,38387232159441056772317225),(1859,37782252628212986168188974),(1860,6912925703),(1862,436884902143983641),(1864,68726725238869),(1865,56629010030633),(1866,16577396900),(1868,572013781887410217),(1871,69827377856572),(1872,4686036006804967137335),(1876,572024229798355023),(1877,123709488275664),(1878,46730922057736),(1882,69826370871355),(1885,67076786413587),(1886,563017030879060045),(1889,508942496182009897),(1890,68726725271643),(1892,9408965508355497582785),(1896,990910679573217413),(1897,563012080190865453),(1899,5838544903),(1901,4612235519711716900941),(1903,1819524072808636460),(1904,1031445275444158597),(1908,309514329703916443748513726508),(1909,240189082819664412155060797484),(1911,631425591586592153364990525630),(1919,508963938873499696),(1920,179227241144326),(1921,9003096605238333579460),(1925,712783),(1927,30226540074123042901508100),(1932,15101305038),(1936,69827377684559),(1943,16980041881),(1946,16376062105),(1948,722988418703537072615662600196),(1956,468400752277233669),(1957,1148557005414989878),(1961,140750441873580),(1963,7305658333200229924999),(1964,1148550411634647238),(1965,1085491219885859022),(1966,132506252427473),(1968,9408695262138332397718),(1973,68726725247027),(1982,9445881521099398504638),(1989,16980041752),(1996,4169450606598088564777),(1997,98530332310453589293457414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac22c80d70719 0x16821c6c4bd0712 0x17ec367888909e6 0x192a2d0c347011a) (w 0xe3431d45fb8e0e 0x192c24880cd1112 0xb4c1c08f6a819b 0xcd41bc82650472)) (q (w 0x14cc1fb87f70ee6 0x2d542978d3d196a 0x17ec42c84f3097a 0x253406689471112) (w 0x23431283470b42 0x3361828a62811b 0x23443e4239833e 0x1502046c88110d6))) (q (q (w 0x1dec4bd84df0812 0x3d2a132c5090df2 0x30e29186f90186 0x3bc720864f0281) (w 0xd1e3b28305090e 0x31c405e80830125 0x382a1c0ce250127 0x1e7c0be86710096)) (q (w 0x862279c68b0a12 0x31c405e80810122 0xf2c0b8858d0a72 0x24634580650702) (w 0x3451d806b166d 0xe065a585090236 0x2c7c1e5c11b09e5 0x14e41c084f28a73)))) (q (q (q (w 0x3c6421685b88a73 0x15060408759001a 0xd7c2a0828f0121 0x2465a585391206) (w 0x2e520ddc1bb05b1 0x3404006435f8ce6 0xc1408582e314c2 0x142429189090eca)) (q (w 0x24440c453990fe 0x14e441887f50123 0xbc43f888710d6 0x14241a34539811a) (w 0x220c5b582c2868f 0x1c1c4448b1f13a6 0x2164061811f05ee 0x30e442802f10fe))) (q (q (w 0x49c40c80570e41 0x13cc58f83810256 0xcbc1b7854b0796 0x2421c0c02f10fe) (w 0x22241948381101a 0xd1c41880c319d6 0x21ac443887f0a72 0x24643e808d005e)) (q (w 0x1b22061c4cb11f9 0x1bf468e85e51bc2 0x86418e8978868f 0x2bc1a38617079a) (w 0x2be523897b1a3a 0x1d7c44443479112 0x34e2265c0910703 0x67c55c83cd0856))))) (q (q (q (q (w 0x312279c6fd098a 0xf3421586150e72 0x142437e8e0d13da 0xd6c14885398d16) (w 0x132c04680910dfa 0x236046802f10fe 0x23f2048cb1f0585 0x1bf406144cb9bc2)) (q (w 0x122c59840c38d16 0x23443e448b860a 0xa341408b30811b 0x1506180835906fe) (w 0x35a22c6c28d0f49 0x150404645a18602 0x1b3c295862c811b 0x6ac0ff45e58c4a))) (q (q (w 0x94e38982528bf7 0x331a30bcd351139 0x65c3b343c18782 0x1b260c28c848c5b) (w 0x1ce625e8b5512b9 0xcc42a5815d0b11 0x9f20aecb8b1c2e 0xdec5c5815d00f2)) (q (w 0xfe4486863880f3 0x19dc4ee415d9d22 0x1a142b7856d0712 0xb2a2b7c5c504fb) (w 0x313403c4759933a 0x60c2a48bf50866 0xd745f7858880f3 0x1e603c8329064e)))) (q (q (q (w 0x19f40b880e70799 0x2c02073c6fb069a 0xf8421c434d897e 0x20405f8d81046a) (w 0x262433a815e817f 0x2fa11ac46b13c2 0x91436143e1851e 0xc0e37b83028873)) (q (w 0x16260e588d319c5 0x19bc12389e11eb5 0x1ba437e850919aa 0x19f471788f48d87) (w 0x1a7a16ec6fb05ba 0x50609d81410202 0x1bfc11081d50799 0x280400641d58c1e))) (q (q (w 0x198415a819703e6 0xb9c49d8a630e7a 0x7ce046830501de 0x3410c861b1985) (w 0x1cf433082b5032e 0x3bc173893b14c6 0x22240f983050d12 0xbc41b141f3811a)) (q (w 0xb9e15985b68443 0x67c342876b0585 0x322dbc54d099a 0x374c08f8d5f0442) (w 0x216415982f70396 0x27f42b84221811a 0x19f62a6819f0d0a 0x1dac10c82b50591)))))) (q (q (q (q (q (w 0x284c0cf86850afa 0x2cc237dc4cf0a9a 0x17240ce806b07c2 0x363c40c8b391416) (w 0x167c34086a307c3 0x220443588870d9e 0x172410c47679112 0xf3428984470cf6)) (q (w 0x67c0cd89e1134e 0x1dee34086890a9a 0x1a0435186cf07c1 0x22044358dff110e) (w 0x7cc24887670ef6 0x19f20f9c889011a 0x1b3441043e1899a 0x1b2418280ef0546))) (q (q (w 0x274c2bf42a3897a 0x1f4c5a18d3d0836 0x11ac15188310306 0x2341f08887097a) (w 0x1d5c3c642a3897a 0x39fc73e867d8656 0x155c3608d9b0d36 0x2e7461785c7140e)) (q (w 0x21dc1f088731256 0x7cc04684bd0546 0x1a2460a41f39102 0x183c18188888547) (w 0x15f433786068aaf 0x147424586c98d12 0x3a344e184608d9b 0x193412e8291050a)))) (q (q (q (w 0xfdc47d8e910b8a 0x14bc69e841909d6 0x183c36781830fa6 0x20c2148c4bd099e) (w 0xc0c23582910d9a 0x7cc43585570c1e 0x71c10341f3811a 0x2202103c4cf050a)) (q (w 0x72c17241f383e6 0xa7a142c2b305ee 0xa1442c429189da 0xa4443f4285811a) (w 0x150444081f3050a 0xa1618085b683e7 0x1be4340875b0995 0x19408d8f568523))) (q (q (w 0x2cc214fc3b7039a 0xbc437182e58c0e 0x132e148888888c3 0x1f6a2dbc08d03e6) (w 0x9416582030552 0xf9c2f9822d073e 0x1a142b685710ed6 0x2342a684cd033e)) (q (w 0x19361828a6c845b 0x197c33981fd0595 0x71c30386690b2a 0x1a2459889030c36) (w 0x5fc133815c83fb 0x9e658382790e4a 0x67423085b903f9 0x389414f800d163e))))) (q (q (q (q (w 0x27b45a582791032 0x21ac443883113a6 0x8b46ff85090c9a 0x23414885b70442) (w 0x7cc017887f03e6 0x1bf438d84a083fb 0x13cc0fa86fa8443 0x7d637486891caa)) (q (w 0x3df4119831d02c9 0x91c324860906ae 0xf342188a2d137e 0x1bf411081f51382) (w 0x7f430784cf0dd2 0x16840f9808d0d12 0x272a046c87d03e6 0x16220b2c7630e7e))) (q (q (w 0x26f20f9c4cf0c1e 0x285c56c82a30c12 0x133c30786890a22 0x5920fac6fd0dd2) (w 0x4ac4f7876d1dae 0x5fc39282671346 0x7f6129885682cb 0x5f454d84011449)) (q (w 0x88608e82ff082a 0xef2116c7c910e1 0x19e402786f51b16 0x1a2c47284790ce2) (w 0x8861b282208467 0x1fa45c7826303d5 0xa4634d840284f3 0x249a151c08b10fd)))) (q (q (q (w 0xacc17c80290222 0x37742fe8b1085ff 0xd5e197879e863b 0x1a8c1ab43bd9d86) (w 0x6cc18e884686af 0x1e7c481821b110a 0x147408583bd06ae 0x9d417f88590d16)) (q (w 0x2224351808d0b66 0x136c33c8da285ff 0xf341d8823502be 0x3bc4d280ad1662) (w 0x11428e85c90d02 0x21ac046888905fe 0x19ec10c40ad808a 0x3a3419780b682bf))) (q (q (w 0x9d441888190306 0x16cc35186811b1e 0x176a05bc08d015a 0xcb4626878f0fe6) (w 0x18cc1ea82271622 0xc345ca85f7120e 0x16cc5a08379065e 0x2dc440423584ea)) (q (w 0x176c62b837c816f 0x18cc20d822716b6 0x2ffc37842ff920e 0x27ec19782ff0bee) (w 0x36d47468be50aa2 0x22ec389802d0306 0x9d405b88ad107e 0x16cc23586cf06d6))))))) (q (q (q (q (q (q (w 0x21aa05bc0ad011a 0x20c4235802d01ce 0x8b405b808d015a 0x1d0a05bc889016e) (w 0x16409282d7055a 0x39e0d98a4d00b6 0x18cc2e28e2f0d95 0xab642a85f70c32)) (q (w 0x2cc417884911415 0xa417fc3090b92 0xb416e82fe863b 0x11ac04688311616) (w 0xb7628e80b7015a 0xcbc1b586a30559 0xc742d9827506f2 0x2b4046836b0a3a))) (q (q (w 0xb741168681016e 0x141465b40ad9112 0x23ec597823f03d6 0x19cc34a8a070e72) (w 0x13ac1fb86ef0cbe 0xde42978533065e 0x11ac3678dc11a7a 0x16cc5aa82750d16)) (q (w 0xf7c5e340b7897a 0x5bc1e384e90066 0x20451d834f0c46 0xce40a80ef1696) (w 0x17f400988b502b9 0x9d44238a73149a 0x2214116c5b31da6 0x42c2ec82290066)))) (q (q (q (w 0x12f45aa8171030a 0x2dc345802904b2 0x2b4358836b0e26 0x8b441d4033811a) (w 0x1a2c12c8033105a 0xa40c184bd16aa 0x1ac41b58713016e 0xce28e808d015a)) (q (w 0x11409186cf0fc9 0x29343158f6a8453 0x6bc01c8e3905ae 0x6cc2c58d9b0eea) (w 0x11443a87130452 0x1ac404685b30246 0xe601980ad097a 0x2f9406c8ba91bd9))) (q (q (w 0x154420d841f08aa 0x20bc0d7c02d0a66 0x3092114c4bd08d6 0x18ba156c82d0ede) (w 0x37b474881b500b2 0x2f942a880d911f6 0x1b3c156802d08aa 0x14cc20f841b08d6)) (q (w 0x6d625e85b30a5e 0x6d443182f51849 0x169434d89ea836b 0xab65688a071b7e) (w 0xab474886291c71 0x6cc6cd84530eea 0xab620f84bd0b66 0x2ea406c85511e1d))))) (q (q (q (q (w 0x20ec016845517ca 0x14cc1fb841f055a 0x11ac11481b50a5e 0x18ac5c241b5897a) (w 0x39c131826d1c72 0xb42a881fd0453 0x16cc2358875105e 0x7f60da84bd0d62)) (q (w 0x2b401980391726 0x106c15642dd811a 0x37742078b80855b 0xab41d1835918ce) (w 0x16cc345883b0366 0x16cc11442ad897a 0x11ac0168551097a 0x6d416e82ad110a))) (q (q (w 0x2b4019803903fa 0x21aa019c51d011a 0x2dc4354039808a 0x1ac404680450e26) (w 0x3646f640b7815a 0x6bc05b883081b3 0x2b425e808d08d6 0x6be0148858816f)) (q (w 0x3d2452e41b58072 0x1a2c13a82591b36 0x6d401c84bd0b66 0x1ac404680450e26) (w 0x215a0dac0b7015a 0x20c20fec82f1616 0xfac4ff4229836a 0x3e42b983c71476)))) (q (q (q (w 0xe3450581a7161a 0x153435884911032 0xcc0da80ad0d0a 0x8a401680b70302) (w 0x280a019c08d08d6 0x147401940ad8052 0x3b0c193822c8067 0x3e455682ca816f)) (q (w 0x342488cfe836b 0x2dc2c380e68453 0xcc44040b784ea 0x57435b85d08067) (w 0xde419483270a96 0x2ea413a82671682 0x28e41e640e78b66 0xb2a116c6710d52))) (q (q (w 0x4e433186790046 0x3bc720800d1542 0x42c3b28509090e 0xd6424940238066) (w 0xab6545876a84b3 0xcc284822110b1 0x4740424221811a 0x216019822110b2)) (q (w 0x20c2110c0291681 0x2dc44242dd8046 0x234042888901ce 0x21ac16e803304ca) (w 0x342e18b30816f 0x2e341e586f1049a 0x1c045a5879b06b2 0x2de0198509016e)))))) (q (q (q (q (q (w 0x2da126cb1f0629 0x2832132c0330996 0x240c16282ff8456 0x382c0be86630cf2) (w 0xc5628483b7011e 0x3416682f105c9 0x46c18a42e5963e 0x38945a5850905ca)) (q (w 0x39c0bf881913da 0xc2405b803304ca 0x23404282cf0046 0xad44c8402385ba) (w 0x8e011886a810b 0x341db811b1c15 0x2d2c3cd86710b86 0x1a2c011870104b2))) (q (q (w 0x8e01980b70a12 0xce0d285eb13e1 0xa8c011c023110d 0x3646cd40b7811a) (w 0x2ea45f28b250836 0x4946cd40d993f6 0x3c2c56840e783de 0x264c4cf801b079e)) (q (w 0x15341d984530712 0x2a4c25e88b90d0a 0x22ac2cf85ab0b62 0xbc00280cb03c2) (w 0x23401180b71142 0x2de24882328047 0x21f2092c6731b45 0x4c71440238046)))) (q (q (q (w 0x3a245398a4d1bde 0x2e62119c2750366 0x37bc00981850846 0x3a245398a4d0466) (w 0x28ea119c2750366 0x3ce212cc517029a 0x3d24121823f0b5e 0x49c194875d06ba)) (q (w 0x3a340c18db50f72 0x1ae2132c5b304ea 0x211432b85270b9a 0x37bc16b805b0e46) (w 0x3a24526847108de 0x2d62151c4ed0366 0xb7616c82d70556 0xfe436083d308dd))) (q (q (w 0x27142e786991f32 0x2752172c2750652 0x3d24094431582fe 0x3bfc1d7431d80b6) (w 0x6cc0d8846f08e2 0xb942a587b304ea 0x37bc60b81ee865b 0xc74172854b065a)) (q (w 0xc740a985b304ea 0xb962d9827505ca 0xde2110c3290441 0xe4c22b432d8052) (w 0xe8e4fa888886af 0xf3206fc0df1111 0x18dc084855904a2 0x20d434686a30dee))))) (q (q (q (q (w 0x8c06f885d1112 0x34d444442518196 0x2340658023005a 0x226c3af88ac877b) (w 0xcbc0118251077a 0x179442b42518196 0x2d921dec0cb10fe 0xf1e2d5883b0206)) (q (w 0x1a2c1e3800b0ff1 0xca431a43c7811a 0x8fc3ae8f388797 0x34f41fb8b2f0fee) (w 0x2c945a185510652 0xb46da818317ca 0xaf21e7c4bd16aa 0x7bc1be8e910026))) (q (q (w 0xfdc11f88fb03d6 0x32d469e852f165e 0x2d5442c80290a66 0x23401186250d9e) (w 0x8fe128846b097a 0x338c11b8cab03b1 0xc9c597851d023a 0xf1c1bd8b0b0652)) (q (w 0x8fc42c82b30052 0x23419786cf08d6 0x2b5c41a41d984a2 0x18943678005079e) (w 0x8fe04688590046 0x14dc0058ad71071 0x3941c487ec857b 0x227c59782371662)))) (q (q (q (w 0x167c01186cf16ca 0x15a21e3c08d0b56 0x2ea407289931a7a 0xaf41e38b0b17ca) (w 0xc9c11f85ab0b62 0x2164014837b0652 0x766046825103b2 0x16c4454800b114d)) (q (w 0x764440423f8b56 0xaf61e1886a83b3 0xf1e42b80451059 0xf3e081804510e5) (w 0xf4e01186ff1371 0x21d21f5c11115b9 0x16ac42c8217057a 0x280c35a44018b3e))) (q (q (w 0x103e34586cf10ae 0xaf420dcc9310e9 0x103e2078022857b 0x319c111805b0329) (w 0x15440d581eb03de 0x2c2c0168a7d10ea 0xf4c3f28dc9174e 0x11ac04686cf081e)) (q (w 0x1e543aa84010d16 0x189404686cf0682 0x12f40ec832f0046 0x2cc43a425184a2) (w 0x16ac2d88859042e 0x234128887f000a 0x22040ec80230c4a 0x37e06f80228167)))))))) (q (q (q (q (q (q (q (w 0x252c6fd41d9865e 0x9441948d7284a3 0x29340d981eb0026 0x30bc2ba86c08683) (w 0x2fc42994401897a 0x10041b78d3d0a5e 0xcc44a587730fde 0xf0222bc4bd066a)) (q (w 0x208c0858d5b1a66 0x7c402a8eef1076 0x12943608695044a 0xd0422b83291c2a) (w 0x1ac425e836b065e 0x8c31280b303b2 0x16946544341811a 0x11860d9843f17da))) (q (q (w 0x3740f8800300bd 0x30bc3608f490ab6 0x1c9c25e845506f6 0x3aec06e405f8e6e) (w 0x1a6465b85531aaa 0xfdc49a857f06fa 0x17c1b7852f0a66 0xcd4198894b0e6e)) (q (w 0xf2c02fcbeb097a 0x76425e846b0682 0x115a0f8c08d0166 0xb46da85510652) (w 0x2cc0ec846b03e2 0x7c604680230c4a 0x1b3c4428b391759 0x16c422b8e150d2a)))) (q (q (q (w 0x1ac425e81f10b56 0xcbc011862503b2 0x766059836b011a 0xcc43b48c4504a1) (w 0x169430b41f1866a 0x6cc0f5801303e2 0xe8c44485ab149a 0x8c31286cf0196)) (q (w 0x764059808d065e 0x1544016805e8027 0x23e202fc00508ae 0x356c0f58b310356) (w 0x1294360881d044a 0x1402f821b0652 0x4c25e81d9065e 0x23401186250166))) (q (q (w 0x227c72a889c80bf 0x2b4416b8f0b0356 0x1b0432b801b07b2 0x38546cd8c2f16a2) (w 0x16ac2d884570652 0x76400984bd00be 0x2cc04680230c4a 0x324c58788788027)) (q (w 0x17e31286cf0a56 0x8c065887f065e 0xa4a0f8c01303b3 0x115461786c11e92) (w 0x19f40ca4225897a 0x89418687e903d6 0x35547a48458844b 0x156c0548b5884a3))))) (q (q (q (q (w 0x30bc36086570d36 0x372054c4bd0d7a 0x366c6f7832b1a6e 0xb4054830d0fd2) (w 0x12f412882250aa2 0xf6413083428153 0x94406ecc2f0d82 0x896105820d097a)) (q (w 0xe4c1df8b2d09fd 0x1e543cc87a10fbe 0x89c74884530686 0x12f4128822504c3) (w 0x2bfa112c20b041a 0x2a4112818f0baa 0x6c14940a9897a 0x12f46cd8c2f0d82))) (q (q (w 0x114c1498f6a831f 0x63c25e87e905ae 0x7a2112c0a90b62 0x6200ac01d002a) (w 0x6b400a84590022 0x63c18682251702 0x4605485b1097a 0x16c425e86cf01b9)) (q (w 0x12f43678261011a 0x83404685b108d6 0x6c61740158416 0x4400a80199b36) (w 0x1894367846b0152 0x4c059808d0046 0xa4c5cd401183e2 0x1894367818f0fd2)))) (q (q (q (w 0x142d884bd0046 0x2344c980e50036 0xebc32b8b86802b 0xe4c7858471063e) (w 0x1e543cb87a10f62 0x54106820b0686 0x3942d585b10036 0x4443f80051326)) (q (w 0x234367801303e2 0x2c6445440118166 0x195437a8bad0bee 0x130463740138d2a) (w 0x2202054c6bd0d76 0x142433240118022 0x2ce5d886fd0d16 0x21aa06ec02b060d))) (q (q (w 0x10c42df8653052a 0x2cc011418f8bce 0xcbc0f8c87f03d3 0x183c24382d48417) (w 0x83637e85090de2 0x21cc18481a50589 0x69406e4225859e 0x3762f385bf0ad6)) (q (w 0x83411282950ca6 0x19cc337865f011a 0x179c21886f10c1e 0x2ec437786a9079a) (w 0x21fc284868b159a 0x83601186fd005e 0x2b340468551031d 0x1aa41e686f10c1e)))))) (q (q (q (q (q (w 0x21fc284868b0dde 0x8c5d886fd005e 0xbc105418f841a 0x1b0c53c40118022) (w 0x167c011808d0417 0x23c643420d90fe 0x292c0be83c11a66 0x1f0440a810b1ab6)) (q (w 0xa442f8cfb015a 0x8c04686cf06f2 0x17c01142258022 0x324c112886a80bf) (w 0x9440a942258046 0x23406f8251897a 0x89644082250022 0x2f6c7498b9f0de1))) (q (q (w 0x1894367852b0a3a 0x33a130c08d0046 0x1aa401683cd01ba 0x1bbc41d86150cde) (w 0x1bfc6e780450de2 0x1a2c011808d10ea 0xa56649887081bb 0x2e8c16ac36510cd)) (q (w 0xc1e11280231206 0x1b3c5be83bd0045 0x5bc1ef884e863f 0x84c1a7816f89d2) (w 0x240c07782591476 0x33ec3e080ad102a 0x1b3c1bc802910be 0x2b63588023011a)))) (q (q (q (w 0x2df4195c36510ad 0x2b41a0c6cf066b 0x2b61128011060e 0x33542fb88471109) (w 0x1bdc351808d1796 0x5ba183c51d0046 0x1442a3416f84b2 0x5bc1a742599caa)) (q (w 0xd9c1f488191476 0xc1c67d80231206 0x1474008808d1d1a 0x5be44080ad044a) (w 0x21d45e585f7108d 0x21e2183c1611112 0xc1c01687ff06b2 0x8c2ab8023011a))) (q (q (w 0x944183c51d000a 0x2b404682250022 0x8c0b7829502de 0xd6a056c00510fe) (w 0x222443f80230dee 0x1400883750652 0x17a0b7c0ad0436 0x17e002887f063e)) (q (w 0x14011829510fd 0x7ac1118c66844b 0x2e9c43a8a7d0356 0x8ec1e981fd1b92) (w 0x1a2c04686cf081e 0x21fc112805f097a 0x2b410d816f000a 0x98202fc16f0682))))) (q (q (q (q (w 0x7f6002887f060e 0x89635e82270d71 0x21fc6e78bad01b9 0x147406ec6b10046) (w 0xb4c0d9890310fe 0x12f411286570d2a 0x2b410d801103fa 0x17c046800502de)) (q (w 0x8c0b7887f052a 0x2bc16a405f800a 0x21fc02f802303d2 0x1bf446a40ad800a) (w 0xb12057c5090d16 0x1aac4e48309129e 0x197425984870ce6 0x18540628a5b0dd6))) (q (q (w 0x2bc4f683cd0856 0x1bf41bc80291c1a 0x1a2c1b5808d0046 0x4402f80ad0a12) (w 0x2b41968a90815b 0x2b602f85230022 0x8b2057c3470045 0xf320b7c509084a)) (q (w 0x140c118804d0fb2 0xb144a781a90426 0x5bc243830915ea 0x335432e86730d56) (w 0x1bf430786e904b2 0x3a4c05988850a12 0x2b4167836b0046 0x34c008808d00be)))) (q (q (q (w 0x17c00281f0809b 0x2df4026832b015b 0x21aa056c0ad0d9e 0x2b40c78359009a) (w 0x2222026c05f009a 0x23401187f90872 0x44196885880bf 0x8c15e8858815b)) (q (w 0x2ce04685ab0b3e 0x16ac431821710e9 0x34e0118625011a 0x13c45d686950495) (w 0x3d641d2846d09d6 0x21c443984bd01ca 0x32c2cf88590786 0x964430416f83c2))) (q (q (w 0x16c41d9816f06ca 0x1894059887f011a 0x2b4059c0d30046 0x29e404640ad809a) (w 0x3dac6f88c6e81a7 0xb4c11b865702df 0x395402881ab03ae 0x232028c2cf0c4a)) (q (w 0xca4028418f8ff2 0x6ac4448ddd097a 0x34c0c78e551a6a 0x16c4008802306ea) (w 0x2b4046804d1102 0x23453c804c80a3 0x21ac2ef81d481a7 0x20e20c7c60f043a))))))) (q (q (q (q (q (q (w 0x63c439802d008a 0x16c42cf802308d6 0x14ec169418f811a 0x395434281ab1e06) (w 0x39425e83890ff2 0x34c0c7887f0196 0x2b4167888100a2 0x23402680110046)) (q (w 0x134017820c8023 0x1b3c3bf40118022 0x37c1b285510c4a 0x34f45dd404d8046) (w 0x1f2c3f7840106e6 0x12f45aa87710e3e 0x47428e80b680a3 0x34e3458103015b))) (q (q (w 0xd8c2f081a513e1 0x14442f881f01a6 0x9cc12f8269009a 0x9740118625011a) (w 0x2da026c5510022 0xf3c1e98ba71b92 0x154434586cf081e 0x1343678335009a)) (q (w 0x2de1c08022809b 0x2d843e581af1775 0x12f40288b5517d6 0x34e134825f04e6) (w 0xd9434583eb0159 0x23405b80d310be 0x2b600880230c4a 0xf1c36783d30fc9)))) (q (q (q (w 0x1404680df805a 0x8c02680ad052a 0x23453c800510fe 0x2b669a8022809b) (w 0x152430583170ff5 0x2b444e8bed087e 0x2dc44f88890366 0x1894367825f04d2)) (q (w 0x23402680110046 0x7640fe40ad800a 0x8c25580ad009a 0x1442308884815b) (w 0x12f4466827304be 0x23401186250022 0xaac0b740b78d9e 0x2e3c14841038cae))) (q (q (w 0x29c408182d316b2 0x5be25e88cd0366 0x5ba0d7c41b0045 0x21fc0d78a7108c2) (w 0x8c31286cf016e 0x2de002808d0022 0xdb4054851d0025 0x1a2c358832f0662)) (q (w 0x40a009c87104d2 0xb4c1fe82ab0fba 0x6cc00988471742 0x1184438826914e2) (w 0x22a444d8c9314e2 0x1b3c00280ad016e 0x13400880230c4a 0x34d445d4013811a))))) (q (q (q (q (w 0x9cc12f8050815b 0x6bc028c4bd119a 0x18942d88b65015a 0x23401180110b56) (w 0xa4c7b582d2816f 0x264c07280150036 0x14405b801590fe 0x220405684bd119a)) (q (w 0x16ac2d881e516ca 0x1894046804d0026 0xc0a009c0110046 0x4c44480230c1e) (w 0xf3200dc00510fe 0x13632f86a9081a 0x14b41e6841912f9 0x35e2056c4eb0a26))) (q (q (w 0x270c02683cd0bc2 0xf0c4f18bad0d52 0x34405686b1081e 0x4c30784bd0b6a) (w 0x136011801104ba 0x21fc026836504b1 0x234008801b01a6 0x8c00980050c4a)) (q (w 0x189404680d301be 0x6c00280110046 0xdc400c8152809b 0x1dc45f587cb1776) (w 0x9cc12f805116aa 0x1ae200cc4bd119a 0x2b42e280dd0d2a 0x34412c8a13043a)))) (q (q (q (w 0x183c2bb825d0b6a 0x21fc16784bd0026 0x4400d804d0032 0x140118625011a) (w 0x2de0b0886a815b 0x13400c80ad005a 0x440118625011a 0x66440801b000a)) (q (w 0x6e00c805f0025 0x16c4011862500a1 0x6c04680110032 0x52026c0190166) (w 0xb3c4668051031e 0x189400d84bd009a 0x7942d880130046 0x220404680110032))) (q (q (w 0xbc43f80af0027 0x97429c40158026 0x4c00a80230022 0x4643e801305be) (w 0x4e5e780690409 0x13b43db84f10839 0x1eac67d84210a96 0x239c0084015830a)) (q (w 0xf9c30f83cc8033 0x3f41a7896b16ba 0x1bd427286a30f0a 0x363c40c868b065e) (w 0x221c008867f0d46 0x20c400dc183006e 0x25bc00c871310b2 0x8e43588810a3a)))))) (q (q (q (q (q (w 0x136032806b0019 0x25bc42c8b390035 0x2e2455a401b8d9e 0x12cc60f89d307e6) (w 0x1b3c29985310c62 0x146443846b0022 0x67c02fc0fd0b75 0x1f7c02887d71106)) (q (w 0x17dc4e2854b0ee6 0x1bbc37886730d2a 0x1a2c008832f0662 0x222413386cf1672) (w 0x60c00d8037110e 0x8c0b888591062 0x21ac440896f0032 0xd9408e879e8037))) (q (q (w 0x94c00d86a30d16 0x20c200dc51d0036 0xe6c31d40238032 0x1461c0801a806f) (w 0x1a60cf84c50405 0xf3440084e30da5 0x236008896b0882 0x220c626843300f1)) (q (w 0x344400680370c96 0x1b3c5a5808d07e6 0x44220868b08d6 0x22140c188590c4a) (w 0x2204011801b00a2 0x1a7c4c7800c806f 0x1ac03e8d8080a3 0x126c2028eaa80f3)))) (q (q (q (w 0x120c22088c70d16 0x6e2a080110036 0xf32046c4850155 0x364c55a800d072e) (w 0x1a2c6838b4b12d6 0x2b6008801b0882 0x1ac03f828f0169 0x45420b800d054a)) (q (w 0x186468881731206 0x215434583b10902 0x6c22080ad0c32 0xedc51b406b8022) (w 0x65c1638661039a 0x1a9407e8d931992 0x1fe18086870882 0x1fc16686191d91))) (q (q (w 0xc0400d801101fa 0x28e4468406b80d6 0x1a1c220848302aa 0x6e008801b00d6) (w 0x6a01bc03710d5 0xf3201bc0371926 0x16ec33b89e10112 0x8640cb80fd12d6)) (q (w 0x183c26786c9142e 0x4400d868b006e 0x1ae07d8de2806f 0x44220871d0945) (w 0x7cc01b811d06ca 0xa9a01bc0370036 0x4400d80370dfa 0x342440284a28037))))) (q (q (q (q (w 0x1fe1848a76806f 0x6c008888911ce 0x221c11a88848113 0x1a8c5e880770052) (w 0x12b4444886b1062 0x1de00d80110112 0x11ac01683251111 0x1de03b801b02c2)) (q (w 0xcbc07e82cd0ddd 0x221c43582751d1a 0x1c4c01181230612 0x1dc358868b0022) (w 0x10241af40238036 0x2260d38bf70596 0x2ad447d83f31711 0x14cc29884b3096e))) (q (q (w 0x2b600886cf08d6 0x46c0b48bf70019 0x2f8c0a585991626 0x2b420c84291476) (w 0x4407e8b4b12d6 0x57a056c359069a 0x2e241e6854d0ad6 0x5f420a804b012a)) (q (w 0x1a1c220868b0902 0xb405688868097 0x6c022846b1062 0x2c4c044800c812b) (w 0x52c0b483cd0236 0x28ec1ac8be30096 0x206407e8b4b12d6 0x20c401680950302)))) (q (q (q (w 0x6c2358023008a 0x8e03b80110d0e 0x1de3438bcf050d 0x46c24084af0095) (w 0x356c03b800d1a0e 0x25ac5a584410d16 0x12c18a88188097 0xb4011801110d6)) (q (w 0x6c00c846b1062 0x29e43f088848097 0x12c37f8bd91426 0x216400c8831005a) (w 0x6c345846b0046 0xbd41fa83528033 0x371c6d688188047 0x368c6718d090356))) (q (q (w 0x29e401682b301fa 0x6c418846b1616 0x21aa025c011095a 0x20c4016804b0046) (w 0x11ac00c84ad0566 0x66440801b0022 0x6c2cf820b15a9 0x15e444240238032)) (q (w 0x9fc2318c6d1472 0x55400d88590d0e 0x126c1d284830882 0x8c00880190d16) (w 0x147400c80110a6a 0x6e5c484348033 0x110424280f719f1 0x2cac05e40238d0e))))))))) (q (q (q (q (q (q (q (q (w 0xa746998caf1a66 0x1de00c888a8097 0x1674044c24f1351 0x213c28d89cc812b) (w 0x2b608e842f012e 0x2922057c673119d 0x13342b640b3847a 0x2f65ea89da816b)) (q (w 0x32069c51b1b2d 0xda06ec2f31936 0xf3201bc4470a2a 0x1c0c2858e0d037e) (w 0x31437e8a9e81bf 0x21c425e8878818b 0x3ee14182b081cb 0x40e45f84bd1129))) (q (q (w 0xe1208acd631131 0x378c006415586aa 0x684006415f84fe 0x5a6220868f1a0e) (w 0x117a0b7c68f1a0d 0x36a20b8c5010a0e 0x104c09841738c02 0x4c634783b10b26)) (q (w 0x34520bec48717d1 0x210c1e6418f8f12 0x6fe2858d08835f 0x4fc09d80e10d3d) (w 0x1abc22480ec81c3 0x3ec6de8218827f 0xa3c0cc80be83ab 0x3d4a05fc07d03aa)))) (q (q (q (w 0x320ccc387051a 0x43c67941d583ee 0xa5c54b41d9801a 0x11a201bc515006e) (w 0x1a0c05a41e58cbe 0x25ac06240b58a9a 0xd8466740c589b2 0x7c634f813683d3)) (q (w 0x2eac24e8d930895 0x7f60e482e883e7 0x8242b6828d0be5 0x81625f8ee88407) (w 0x32078c0f10281 0x87c5584141888a 0x17fc27a86d88417 0x84e3858198841b))) (q (q (w 0x36aa10dc2fd1175 0x120c26c8ee102e2 0x8b602388c2844f 0xbac1bf82b90b19) (w 0x32118c2fb06a2 0x3b446d5423582de 0x142c26c84830882 0x26ac5e08a7a8477)) (q (w 0x269406f423d8d26 0x6444f40df89be 0x64434424b917a 0x544232424f90ba) (w 0x17042be8d930432 0x94634780d10a9a 0x94e4358709054d 0x96644d8019115d))))) (q (q (q (q (w 0x219a062c5110189 0x1a44118425f8292 0x1dc43f42318396 0x228400c88c084c3) (w 0xa3e06586e0851b 0x378c0698d110019 0x21f2148c4411712 0x28ca149c87f0196)) (q (w 0x4451542838506 0x21ac0e88880852b 0x1b7c32a83fa852f 0xa9619b8d530f5a) (w 0x220a158c6e110fd 0x8f643e8859047a 0x26d215cc0111115 0x232c4ba83c90be2))) (q (q (w 0x4444c42bd9226 0xb5625f8b2685a7 0x8ee43f823b10f9 0x2162129c25310f9) (w 0x221a16fc86b07e2 0x7d6442888b03ea 0x1ab2179c0c5110d 0x91c66a42fb8196)) (q (w 0x4140878050848f 0x1434123405181c2 0x38637e88070856 0x41624284411bbd) (w 0x21aa087c0471111 0x287444442479a1a 0xc0e1d88a1e85fb 0xc1e22782b11111)))) (q (q (q (w 0xf3204fc4d1013d 0x1bf44d784d50992 0x165c58a81d8862b 0x121407b819f060a) (w 0x320ecc7310882 0x1a3c06a83b10bda 0xbf617e8306862f 0x2c0568037035d)) (q (w 0xf45544037823a 0x2b9c2388b6f05b2 0x16cc13a831d066e 0x2b618086a4807b) (w 0x129c42841af833e 0x6842a283e70406 0x1a3c2a684cd016a 0x2d6180819f0d0a))) (q (q (w 0x5545fb81d716e9 0x2d2c0b780b1001a 0x1132058c51b012e 0x368c59841a189b2) (w 0x2f8c1ac85d68407 0x24cc3378b5c863f 0xc960cf85dd098a 0x20d4195c0190c79)) (q (w 0xc0453b4331808e 0xd0617e8830866b 0xbdc08f827f0f0d 0xd1e19288888687) (w 0x2212195c36b0655 0x5c4051868f16e6 0x2b0c26b848301d6 0x11c130832b0a46)))))) (q (q (q (q (q (w 0xcd443540a3910e 0x28e44483470146 0x5c61b585230c79 0x640b88b7b10bd) (w 0x5c419a885682e3 0x222405183250686 0x28e444804710fe 0x5c6167836b00fd)) (q (w 0x19b414843258e32 0x139407e87850b76 0x8d2195c17b134a 0x8d6220839b01a6) (w 0x57c04f811b0de5 0x206427280fd1696 0x6340d28aeb11e2 0x5c4443886b0656))) (q (q (w 0xbf41a0832515aa 0x2d4a0afc0a31112 0xe6c06984a3009e 0xacc5ea86930882) (w 0x13e1598da30f0a 0x110422e80d319fd 0x3ae07580ff001a 0x1b2c0d282c11539)) (q (w 0x13c07584e502b2 0x1a4c34285dd023a 0x13e444815f10b2 0x157c20f820b172d) (w 0x3ad46988afb1682 0x3ae2fc802904ea 0x21ac5fc80ff0691 0x2214027888701d6)))) (q (q (q (w 0x76c42c888114f2 0x15440af8261047a 0x28c4448047089e 0xb3c03f404f860e) (w 0x28e5a5823480ff 0x2044328842f013d 0x3f43a5880b0c12 0x20ec48985f70c06)) (q (w 0x3424f8d2e81d7 0x1cc458a89d1079a 0x764242894302b3 0x3ac0afc0f7060a) (w 0x1a1412884c50d3a 0x5a2075c19f009e 0x232c41d84eb1696 0xcdc027883d1a36))) (q (q (w 0x250c011815882d3 0x3dc18281d9090a 0x67c34280eb02d2 0x1ac4291870f066e) (w 0x57a075c6cf009e 0x566011819f0d0a 0x56441780eb0d89 0x3ae0cf80ad10fe)) (q (w 0x3ac0acc247009d 0x57e182816a81d7 0x3ac44088310d0a 0x32075c19f015a) (w 0x232c2758e4102f6 0x369a0b4c48501ee 0x39040858649020a 0x13ac2fb85c50062))))) (q (q (q (q (w 0x232c48989b502d2 0xeac39880f70d0a 0xcdc0278441090a 0x3a641e488b882d3) (w 0x13ac2778327011a 0x232c48989b511d2 0x12141d58731066e 0x21fc0b4804f0882)) (q (w 0x1b3c291870f01d6 0x236435804f0d62 0x5a674c8b7b1151 0x3400483171711) (w 0x2a3c242844101aa 0x622004c1690e62 0x33f41e688cb09d6 0x2444d84890d7e))) (q (q (w 0x1b3c02786b1066e 0x21ac04680f701d6 0xaa40c685ba8013 0x29240d6898b03d6) (w 0x3041ed83270166 0xcdc34b89131d32 0x23dc3358cc2811b 0x3a426c8ee1001a)) (q (w 0x15342cf84890d0a 0x23453c861114f2 0x1afc1e683f30c4a 0x13c24480f719fa) (w 0xc9c3c886388167 0x9d41bc8d290092 0x23427584f70c02 0x1c3456a88cb1226)))) (q (q (q (w 0xfcc36786b10166 0x3dc67e86bf079a 0x13c0ac88810912 0x3ac004886b066e) (w 0x11cc68b40099062 0x126400d80d3001a 0x12cc55a806b0522 0x13c197833d021a)) (q (w 0x3f42688b4b0882 0x1c2407e81a08037 0x2ce2fc84dc80d7 0x3202004c1610011) (w 0x25ac3c98b891b26 0x1d0458a888b0916 0x3dc182819f0dc6 0x34cc65740d38012))) (q (q (w 0x10f400680630266 0x3dc6ad801311da 0x5440c401392d6 0x13c022886b0026) (w 0x1bac092890281ab 0x27c28f861910aa 0x8cc40c88850d12 0x3543898887002a)) (q (w 0x3dc358888b10d6 0x34c1308523008a 0x114206ac04f0012 0x15409c88ed0736) (w 0x29cc52681dd031a 0x122407b86b10aee 0x114435888704ea 0x74c10140e9809e))))))) (q (q (q (q (q (q (w 0x23dc07a8ae50cf2 0x122467e83cd09b2 0x1a242a686bf01ee 0x222c40980e9110a) (w 0x2406980d51102 0x13414140099062 0x3f426c8a4b069e 0x3f418f40d38a22)) (q (w 0x79c1a240d58e02 0x3a340c183db1016 0x3aa40d7886b066e 0x22041288697110a) (w 0x221c027887f04c2 0x2b2c106898281d3 0xcec19e86971102 0x13c68d85f9150a))) (q (q (w 0x30f405a886a81d7 0x13c3588881110a 0x3a431280eb10fe 0x15140bd8234816b) (w 0x169c43f88850a9a 0x3a40cf80b50b3e 0xc040cc40b584c2 0x2d605a800881d3)) (q (w 0x1a14034874b0c11 0x37bc0d58887033e 0x35c02a8ed71792 0x60c662812b13de) (w 0x21ac00480b5089e 0x35c58e4069835e 0x1540d5812905ae 0x131414d82090402)))) (q (q (q (w 0x3ae180819f0d0a 0x328a034c0691101 0x3c2c3dc87b706ba 0x13b40c18267069a) (w 0x2d40d7804f10d6 0x1a644080690012 0x1a405acb7b10fd 0xb642c1888481eb)) (q (w 0xcdc6a9819108e2 0x31444541258d2e 0x1314075886b024a 0x2407a8887009e) (w 0x133444240eb80d2 0x34a07acb73024a 0x13f2069c96b1c4a 0x11c478585811af6))) (q (q (w 0x1f7c5e48def08de 0x1c94744880d0a96 0x5940bf89ef024e 0x34c40c85bb0552) (w 0x222c291844f01fa 0x13c07a819f0267 0x169c05940f5816a 0x3d4056886a8167)) (q (w 0x67c004806901d6 0x15541d48c7480d3 0x9844428e8515f6 0x3ae5d487ab14f2) (w 0x2bec2aa83831231 0x1eac13080f58d2e 0x3ae02780eb0aee 0x206444084371d55))))) (q (q (q (q (w 0x5660c1817f10fe 0x5644508b7b1155 0x982075c0eb0306 0x3ae075827512b2) (w 0x56613085211109 0x60c05ac0b51101 0x3ae004806901d6 0x37bc2388f0b1f35)) (q (w 0x1db40b4c7af1396 0x268c4f78ba90f56 0x5ee02781718b36 0x2b8c09285b51109) (w 0x13c44080c51116 0xb92092c17b0306 0x494443803d807a 0x3ac0bd8183009e))) (q (q (w 0x3a4a075c0690012 0xf543bc41258036 0x496092888482f7 0x21fc6c980a31569) (w 0x98409280d10147 0x227a0bfc88710fe 0x5fc09285b31932 0x27bc52e412584c2)) (q (w 0x2d2c00d82351482 0x13c092817f0882 0x206405880a28037 0xb3c29181810e16) (w 0x1b3c220854d0012 0x28e347804f0d62 0x21ac05182271101 0x5fc312887f0036)))) (q (q (q (w 0x2403480eb024a 0x187410c401b84c2 0x52c1da8081082e 0x59c287842d012e) (w 0x136404f81630bc6 0x23c4035408181fa 0x22146bb8a131102 0x28e571888710d6)) (q (w 0xc740948aef1ac1 0x322c5608a430362 0x221444084dd0102 0x35dc2d98625089e) (w 0x1a40278ae30146 0x206004801b01d6 0x3a4c71c8c3f08dd 0x12a437f8a79110a))) (q (q (w 0x11ac443888b10d6 0x19cc01885ba8147 0xc610a86f50ce2 0x1a407580810145) (w 0x9b416e40a38036 0x6cc71c85fd0546 0x186401840b18b66 0xe5404f83590da2)) (q (w 0x222c24788190d12 0x11ac091868501fa 0x2c4442886b0a9a 0x2400d80691236) (w 0x2040518523009e 0x5a43a7403181d6 0x49c094805b0316 0x3a246f78db1141e)))))) (q (q (q (q (q (w 0x2e2202dc5b30366 0x13441ac85611432 0x290c6928277031a 0x136406a81671032) (w 0x21ac445870101fa 0x16c442854d1102 0x189402786b1089e 0x2400d80eb0062)) (q (w 0x2603480a30102 0x1a1442c89651061 0xc65e988308037 0x3e6200dc0090035) (w 0x2442c405b8f22 0x1a65bd885c8013 0x20617b80fd0f0d 0xdc754880b1031))) (q (q (w 0x98405a886b0d2e 0x2c027887f110a 0x306a01bc0fd176e 0x2a141108edf1db6) (w 0x2d44358d1b0bf2 0x2c0278697110a 0xdc4438261176e 0x12c201bc0090102)) (q (w 0x31ba051cd990aaa 0x2d5429986b907aa 0x1e4c34a81e50966 0x222c3468b31046e) (w 0xe5422183cd0146 0x15443128885091e 0x11ac00581230d0a 0x1eac07e82b31b46)))) (q (q (q (w 0x20401b804f0052 0x28e291801b0012 0xacc0e781191ec1 0x28c13288868163) (w 0x240408037009e 0x1d4029404f8036 0x73c04c83b9013e 0x58c0a5821903d2)) (q (w 0x3408c84d901fa 0x48c3428a15036a 0xacc6d1846b0016 0x13c44084d901fa) (w 0xdc00d80090102 0x29e40048bb710d6 0x26004800b0102 0xb6c5a581d51b25))) (q (q (w 0x353c13e401b8882 0x1774499866f0d0a 0x13e2b789b4806f 0x13140cf8a8b1265) (w 0x34036816c80a7 0x206182883080eb 0x28e040819f14c5 0x23a447f89c70205)) (q (w 0x28c41840d58d62 0x38547548b7e8147 0x2d5434b82a10f8a 0x222443e84bd04c2) (w 0x3ae44280090c4a 0x3d410e852719c1 0x24646a983db0bee 0x18940048697066e))))) (q (q (q (q (w 0x2afc35c41038aee 0x15c42e283cd057e 0x4541c68f03081a 0x3442da81031132) (w 0x1a14075854d0d1e 0x216400488890a46 0x2acc6a941258146 0x52e122884d0bee)) (q (w 0xb2a0b1c00910f9 0x5a625980ef015e 0x4fc322813516ad 0xb2c3e3866d1262) (w 0x1a14077874b04fa 0x1a140b4810b0bba 0x32bc145413f8bba 0x5a607785291876))) (q (q (w 0xf343ea851b1979 0x23c031816909ce 0x2d2c09f81a7001a 0x3a64411810b09a6) (w 0x52c6f285dd0d0a 0x98400485dd0d0a 0x28c092885902c6 0x982031c0090022)) (q (w 0x3ae44480eb0206 0x3bc49d8bf30019 0x29e40d981ed00aa 0x2d2c07780dc8207) (w 0x92c6f288ed1046 0x184c5eb41038206 0x40c1228125909a 0x298c0c681a5034e)))) (q (q (q (w 0x2434280eb0bba 0x3bc49d80dc81d7 0x18c075885881bb 0x1b944da40638146) (w 0x1a14444838d097a 0x21fa075c5230012 0x1774092406380c6 0x34450980eb1c5e)) (q (w 0x444208e991076 0x18c4168833106a 0x18e05180090d0a 0x26d44898b550791) (w 0xaf444340eb897a 0x1a5c06a83db064e 0x2456a8889066e 0x4c41e640d584c2))) (q (q (w 0x1df461d89510aca 0x375407786851592 0x25437941038a9a 0x25c28d83b111be) (w 0x153434781031c5e 0x209445c80dd012b 0x148c00887111d32 0xdac0048de501aa)) (q (w 0x40e08580a300c6 0x206406e809502b1 0x3546f2810b0206 0x2400885230e22) (w 0x20c4051836b00c6 0x354358829304c2 0x216403180090146 0x20d4022886e80c7)))))))) (q (q (q (q (q (w 0x20c40318038812b 0x13d42928e1280c7 0xa4a051c5f9146a 0x35623580091a1a) (w 0x1a5c1d98f210e59 0x216c12f814911fe 0x11ac004855101aa 0x2ef42a541038c4a)) (q (w 0xca463b88dd1e16 0x1ae43608f6b08e2 0xe2445e8f030b8a 0x222400284530b56) (w 0xa5444c88691aca 0x11ac34282390206 0x40e03180090022 0x49642d808b10c9))) (q (q (w 0x35444c808b1181 0x18c0818239024a 0xbea06ac0090022 0x35441688411a1a) (w 0x35603180090022 0x21b443d82470195 0x20c40048011008a 0x18e06a83c700c6)) (q (w 0xde262819f006d 0x8a206ac0090571 0x17a407c83cd0a36 0x2b244a8877d0cce) (w 0x1a145a589a51282 0x30f444541038012 0x18c42c80090022 0x8240218090824b)))) (q (q (q (w 0x1314180829b0402 0x13bc0bd4043833e 0x2463a2852f0a66 0xdfc54580cf11e1) (w 0x67c43c83010536 0x12f401bc037098a 0xda067c12502c6 0x67c26280cf009e)) (q (w 0x5d201bc12502c6 0x17dc197825b157a 0x49c29382550dba 0x247c04c88170f8e) (w 0x35c6c2800d17ae 0xb1c57a8b4b034a 0x1c144378309058a 0x2bc49786950d4e))) (q (q (w 0x12cc38a85dd0d96 0x58c6bb81230d0a 0xde01b8063024a 0x25d45dc8df10ef1) (w 0x100c11289b5178a 0x18942a888890d2e 0x21aa01bc03702c6 0x1c140aa4099824a)) (q (w 0x1c140d28c0d0432 0xdc04c81211302 0xde42c80d50012 0x1244379898d19dd) (w 0xedc59a803311e2 0x2434289a50236 0x26c586800d011e 0x272c6aa83e08067))))) (q (q (q (q (w 0x21d4313862b08a6 0x346c48981b70f76 0x8345e28b6f12ea 0x26d434b85cf0b9a) (w 0x39443c887711d2 0x24008852310f6 0x148c38580e88133 0x49401b81630132)) (q (w 0x272a057c0090022 0x18ac3dd84531aaa 0x6dc44385b30b9a 0x2dbc4ba89131772) (w 0x23a44da8225178a 0x58c38a88890d2e 0x33e0578125006e 0xcbc0d28af11b35))) (q (q (w 0x3563428385176a 0x1af411281ad1701 0xc2c1a5869501ce 0x20a406a825d1626) (w 0x45472e85b301b2 0x2bc06788c11186 0x148c2a8870b0132 0x440b18037024a)) (q (w 0x40a04cc00900c6 0x2be0048a570e22 0x10423e8b830259 0x7fc2488055009a) (w 0x148c41581c5099a 0x2c7c0cf80090246 0x214c020c2190502 0x19cc33c82b7056a)))) (q (q (q (w 0xb0c1628e9501ae 0x1a1425980af0602 0x2400881230a46 0x32067c19f03c2) (w 0x12440fb8b1f017e 0x205c7178b4b009a 0x295c43b8e5d015e 0x2400881230a46)) (q (w 0x163c02040bf833e 0xadc15a84590712 0x3a5454580d70cf2 0x2fc18082c3058a) (w 0x67c0f08685019e 0x199c61182288083 0x25442f481a71696 0x1c4456480af0d8e))) (w 0x2be004868514ae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,6980034645),(4,1876181),(5,15504023735),(8,2089172),(9,1148550410426065041),(10,37782510923156366763040785),(12,2089175),(13,118761685950596),(16,9002984003701568512133),(17,118211795853465),(19,9445746397715199795397),(20,12281454625),(21,14228693133),(22,1026874047126118425),(23,15100207189),(24,14295687192),(25,5132021627241290768138328576557201),(26,21104030014089462360109902238228889646),(27,132506520567905),(28,1253440),(29,68725852823612),(30,309519165517915893056600875033),(31,125354057506916),(32,626470203876624978505808281625),(33,132506520657960),(34,1581209),(35,16980287575),(36,5192853998652575074272923622055969),(37,1085487366695616552),(38,80274080735272),(39,70126146885094417374085205),(40,972895729361297448),(41,1139543212245319720),(45,20771479603943255107010685994208182313),(47,14295646372),(49,125906295988248),(50,79723788034088),(51,84121834545192),(52,1013427026361237558),(53,1085491219550183614),(54,84121834528808),(55,84122371432488),(56,1108003718115483801),(57,5132046385739697410853281790525572),(58,4706088536082561869072449536049192),(59,1761406),(60,932341889620811816),(61,139103321620620),(63,9335011873580980297769),(64,12415467544),(66,9076897086833690337467),(67,20937876514617858110839654367917080617),(68,628940642424371803468013420686),(69,62128246136873),(70,35393697498869278606175243916743729193),(72,2576168110887292566459357099032608),(73,8043717261626612711559),(74,117653516058648),(76,1135033012393353271),(77,1802387),(78,20937876514619975059198563224094343209),(79,117111813996689),(81,1416266118938142421071987239974759259965939753),(82,5476443726140886613743508215889926),(83,1013427578131185728),(84,2535603291679657116643798167175212),(85,8523395679932774555780),(86,117110941712424),(87,5152358509531401484692485936709696),(88,1148522370866471047),(89,4686036006804967317559),(90,14294974550),(91,524312),(92,563001636575420442),(94,9076626847213527859350),(96,38388006963242141405921340),(97,9408979022454189727959),(98,140203907621077),(99,4094124087),(100,1148557008301646037),(101,8322211925),(102,11007107112),(104,1085494519158989007),(105,1148541614332977192),(110,1139511871063376017),(111,139104395993303),(112,9408924972660920459489),(113,1098979476430332051),(117,314474553079750606292028760126),(118,7969682573058819375249),(120,972894629849669672),(122,2576175538527269866674894636654624),(125,788209658779205672),(130,8523395679382884524182),(134,4686035995257477783598),(135,14295203927),(137,1013427578130792464),(143,118209782013992),(146,125906295988289),(153,306289524250859564174028294874920613380121),(158,7969880750134456926341),(160,73752887684684618646208644),(162,56630687997993),(163,30829748429675369062522886),(167,1062975421309100165),(168,120960977658043),(169,279253416419860484),(174,2535581007550171734135710301929516),(175,1099002018431967272),(176,1581080),(177,1876052),(178,2535581005736155725341618063220753),(180,8892321555303061659784),(181,1099002018432221337),(183,1040453574143393927),(184,37782141889190202272120857),(185,314474553079813658336079331372),(188,1499289),(190,1040455223746420889),(195,2535538904591296874710678026518544),(199,18777576763041000015676273704240078892),(200,8560329651539981901879),(203,11611185192),(204,140750441873448),(205,9335097462319832473640),(206,11074052136),(207,15369281576),(212,1026915284114505769),(218,134155183997061),(219,2361462498150515572743),(221,255041340054112651657076744213),(222,1040435979809603719),(223,1013428125940678801),(224,727940178934492593807220351012),(225,3763487110844574400551),(227,127005338427432),(228,100616522227752),(229,127005875298344),(230,127004801294376),(232,16980385985),(235,819750800901324841),(240,16979255381),(248,6789090952341408071720),(249,1148550410426392724),(250,1013379192907939880),(251,118761685901447),(252,128104984256552),(253,1842018978986401798),(254,7010591510956447162408),(258,37782510950185111554211884),(259,8892371076208741384232),(261,508967238012215341),(262,572024230469443663),(263,14295695543),(264,220455974060076),(265,76776087785529171032604712),(267,12953510000),(269,126458199507046),(270,596759038729724023150615363766),(272,6752071343057886617641),(274,68727664771117),(278,1144031411797196887),(280,127006546518056),(281,2535581006038756214211439914983448),(284,15369183272),(285,127008693207124),(287,1008906928892149801),(292,563017030543646797),(293,126452293746774),(294,15369437318),(295,100064014549046),(297,1085491219683508288),(299,508963389520404559),(300,123153758814294),(303,117659959001142),(304,1032278),(306,37783101264014817041391641),(307,508942495712141344),(309,16980353120),(311,123617277034373528068292625),(312,981903480318443653),(316,2555863415943421746341588811194404),(317,2292184663456304618860934349520912),(319,14295408774),(322,1040457422232625192),(323,9002979499001959817349),(324,132504104681649),(326,131949851967574),(327,16979558487),(331,16979329088),(332,106114751537192),(333,132504104607784),(334,132503030603816),(335,1040449721154461736),(336,4685968447310448222249),(338,2576138397908276654106627203776556),(339,1153054010859249877),(342,73753035317183456138789013),(343,1157557610485874752),(344,16980295764),(349,139100503253032),(350,314474553079782135336167489580),(353,12349374612),(358,16845832340),(361,14228111444),(362,1837537373954220110),(366,4648867767190615851046),(367,123702574841910),(368,15101247700),(369,1013428127484280985),(371,1040449723704746024),(372,855785096552431766),(376,12349448325),(377,140202833780848),(379,12416639016),(383,936843841323016334),(384,12953526312),(385,1040450275608486041),(386,12416393256),(388,864792845495762985),(391,29017724939481407440912404),(392,38388006967746843095261249),(393,139104396026081),(394,9408924968811622998224),(396,4686022496006420889647),(397,33854018585813373099032620),(398,468400752277266437),(400,3210111805282712813593),(401,3542202753600629358668),(406,100609676525616),(408,76473413536704103290437656),(415,69825297129531),(423,1148538862936686737),(427,11953940566460871114756),(430,1842040971433844782),(433,140200551833772),(436,1144038014773264510),(453,2535581006341135234067634657280044),(455,55531041619973),(460,72846340952475784269037701),(467,4685941425715099918383),(468,69827377619015),(477,1139528367697231896),(482,224306412503116),(483,100059853537304),(491,68727664648261),(493,563017027993190445),(494,628937015646912955181301923987),(498,30226540096645993069133849),(500,1220632),(501,1108003718585311385),(502,1035951623716372582),(503,4686036001857030864941),(508,508966138500735024),(513,563017030140862524),(515,139646366089276),(517,38388006963242143821865015),(520,572019281996062765),(526,436900846203306001),(528,563003284902903825),(530,1153045214564909261),(537,463926289104052231),(542,117108055900307),(545,1098998720098902164),(557,9335083949871146320005),(563,37480722248666069948809260),(570,633902377916805766566206816407),(571,55616233081580814924283944),(572,999917878962077846),(573,963886880704495670),(575,4685981937217938071569),(581,140199410737192),(582,1080994217461973117),(586,38387564205356125113475113),(587,563017030409134125),(595,14295695507),(610,132506789388328),(611,572019281995685929),(614,128108608659496),(615,132506789404712),(621,131957033566249),(622,38388006967750141697253431),(624,21103766337807413642596781072987815977),(630,6510305367),(652,38388006891179600975142974),(666,123709488275639),(672,17114341416),(674,1044961022799544360),(679,75566940623003356736667826),(682,572025876515348512),(687,4685981960860659482665),(689,468429891147636781),(691,16577396884),(701,1148531717184864401),(706,5354823561848324623229600619634694),(710,106115355779112),(712,1098979476094730374),(727,4612194985665198825513),(733,117109935079572),(740,77077876478042664596930735),(741,1153045214564819141),(744,1824008432324386822),(762,1040450275608510599),(765,6789194542828612812839),(784,16443228347),(790,8892375579808234537000),(798,9372085532106606420160),(800,77078245480487479785537713),(803,134152700764244),(805,15436906601),(807,689131016531525672),(848,9372081014205542219836),(857,7231862348606625349765),(863,123709756711065),(873,125359091261650),(874,76774980764688875527520398),(877,2576175536109455283082613892792364),(881,138001058660500),(883,69521425955105633276846121),(886,792713258406567976),(889,968387732090044561),(893,74357830277400644480860200),(899,15369429032),(907,12953510064),(911,213858904293420),(912,1824004580007124998),(916,36876001084429078507143212),(917,3252489),(919,3350793),(921,3318031),(922,972861642218995845),(925,101165002956840),(926,101165338501160),(932,123153624596567),(933,134152969289876),(934,792728651904901160),(936,3350817),(939,3252517),(940,73752666323756836998906004),(944,968375087236694166),(945,3252519),(949,73753035317191154599231637),(950,217707194990636),(952,222105241501740),(953,224854020571180),(955,140204712829040),(956,33853944789827131569438764),(960,12483657775),(961,3320792278522472734724),(964,4169432591651031146543),(965,68726053888055),(968,37783101318059662709833774),(974,4686036000755103006775),(977,3252549),(979,3318085),(981,562985690569449504),(983,3252551),(987,222657145061452),(990,224307217989731),(991,74356280539203979342659716),(993,72846303856306410151280680),(994,572025879065534511),(1000,968378385771675814),(1003,15053106176229601189969),(1006,37782363340203724858834988),(1011,4612172464368527114300),(1013,4648867770489754763308),(1016,486445941138726917),(1023,1148557009375502551),(1028,125906363555973),(1029,4686035998007196393489),(1030,508942496181723153),(1031,1080989267109158966),(1061,1153060609002872872),(1115,4612194982366663901220),(1124,4685981958661636341798),(1125,69827377741886),(1131,15301746793),(1133,1080989269122424916),(1136,73752887684684622807548052),(1140,69827377725500),(1142,10268893316),(1144,12953575596),(1154,119307280056404),(1155,508967237945262128),(1156,119307280056406),(1159,69827377872990),(1160,101709120864280),(1161,69827377872958),(1163,2576145825548512420449066393706528),(1164,572025878461554743),(1165,53329065615377),(1169,138544975355924),(1174,10268876884),(1178,3320765255823988736044),(1181,16980050067),(1182,2535603291679657116653693771825196),(1183,1144040764491153513),(1187,16980295765),(1194,140754468872397),(1195,1080989265095893016),(1201,134152768118932),(1203,9076870067984168173734),(1206,14429986999),(1207,16108011625),(1209,123709488152729),(1210,69825498669118),(1215,1153060607929016473),(1219,139100570443910),(1221,571992890495352870),(1222,1130522268155822230),(1226,33854018585810625662386222),(1232,125359091261619),(1233,562985691509088288),(1234,16980336855),(1236,76774980764688875326193806),(1240,139100570443909),(1241,999917327528108167),(1242,69827377856604),(1245,8855464076159572877366),(1250,563017031214440493),(1253,218254266122244),(1255,140750441799847),(1257,131956697178221),(1259,38085258954455229361668140),(1263,134152768118948),(1266,58337459770249213264109617),(1271,2147688453),(1272,1062946280693858449),(1275,134151425654835),(1277,508960089911697440),(1279,13826097307),(1288,4686036006805437218917),(1289,132506655170733),(1294,139102651064473),(1296,17181941973),(1297,314474552415622775944287592494),(1299,14610384306913283522592),(1300,8302025743849005637831),(1311,116010758906004),(1320,38387490413869084560539692),(1322,139104395731128),(1324,9445746394417134690503),(1327,4612194982366663966756),(1329,12349374617),(1330,70126220933327874010955926),(1339,16980287672),(1340,15435898921),(1345,122604070346814),(1351,118211795779737),(1352,963886880704430134),(1358,9335183005970855198870),(1359,9445818456959444795598),(1362,572019281995743287),(1367,56631627399206),(1371,38388006891177951707627582),(1378,1153045214161264733),(1379,1085494518219399313),(1381,4686036006805437251688),(1392,9335137992517053268172),(1395,69826370871351),(1396,8523571287),(1401,860283745827127432),(1402,134152768077957),(1403,972878684850651152),(1404,8560329651541592694839),(1405,571992889958408224),(1409,69825296998447),(1411,68726725025851),(1412,1157564208629399648),(1414,14765138053),(1416,558479892791279660),(1417,106115355779217),(1418,135802035404948),(1421,3837138962656105013255),(1423,1220742),(1424,9261238420729274294334),(1433,118759605084296),(1440,508942496047636512),(1441,563003286044188704),(1445,1761427),(1446,572010485097603104),(1447,88255422205017766615908356),(1455,563012082607079492),(1456,1819489987478298665),(1459,1842018979590438937),(1460,463926291654434857),(1463,4161200147),(1465,572019281995767863),(1469,15101255893),(1472,288263915149049900),(1481,14429986870),(1492,22542136057863),(1499,14295769271),(1500,572024229395554366),(1503,3984965149810598518789),(1506,571991791386419244),(1508,378313914779222020),(1511,1148550410023346309),(1513,14295687321),(1514,12819292332),(1518,499956188252192823),(1519,1153054008711561361),(1522,382828510462550021),(1523,4169459613796336648237),(1525,68726255427661),(1530,3837386691975785865248),(1534,73752887684684622807072900),(1536,15089684372816524361732),(1537,132506252222648),(1540,1837521980522930254),(1542,1153060609002873019),(1543,16980123835),(1545,468429892825489444),(1548,127006345191577),(1549,1824027674583752780),(1550,1783495277937418316),(1553,14967038156),(1555,4612194982366664065072),(1561,68726725288027),(1565,120960037585041),(1566,572010483352526873),(1568,14295695538),(1571,1026922426577371176),(1572,1098979476094787668),(1574,3837386693622905561120),(1575,4685981960860659916841),(1582,468430992672694351),(1584,563012082741321796),(1586,454914145603756037),(1598,1459212463857246217),(1615,12282159236),(1624,508966138433806372),(1626,563000535318634528),(1633,9076870068535266394247),(1634,53330676228116),(1638,1099004215106371717),(1641,69826370822199),(1659,9445881521099733852350),(1666,5152341178370962201361577613508743),(1671,572025879736918108),(1673,106115221553324),(1677,572025879736934462),(1694,563003285440143392),(1695,9076811514592278274198),(1696,508960088569397265),(1697,1108005919353659542),(1705,572024230267854903),(1710,4686036006805034360880),(1711,8523251547150365376678),(1712,3099332257798080741380),(1719,8302034750497363517593),(1723,8523620439),(1731,1139534415213011097),(1736,4686022496006085025847),(1737,14832804046),(1749,1040453574210543748),(1752,4169432557562143907857),(1759,60480052568102),(1761,2535541388028047405901083754987552),(1763,83572547723273),(1765,9445872508401713119380),(1768,3837386660635610390535),(1769,968375087236694163),(1770,17181941979),(1778,4685909879623900274705),(1783,3691298835),(1785,13503584176538181550119),(1790,972895729361297555),(1791,16107995241),(1798,1153054010859307213),(1801,2515298598550983041090666382344268),(1807,69826370846775),(1809,38386900045993434027507756),(1810,123709689569425),(1815,16980353230),(1824,8191327264454321799303),(1827,4686022496006420889679),(1838,508960090381033489),(1842,28715419661567709145317420),(1857,14765211781),(1858,38387232159441056772317225),(1859,37782252628212986168188974),(1860,6912925703),(1862,436884902143983641),(1864,68726725238869),(1865,56629010030633),(1868,572013781887410217),(1871,69827377856572),(1872,4686036006804967137335),(1878,46730922057736),(1882,69826370871355),(1886,563017030879060045),(1889,508942496182009897),(1890,68726725271643),(1897,563012080190865453),(1899,5838544903),(1901,4612235519711716900941),(1903,1819524072808636460),(1909,240189082819664412155060797484),(1920,179227241144326),(1921,9003096605238333579460),(1925,712783),(1932,15101305038),(1943,16980041881),(1946,16376062105),(1966,132506252427473),(1989,16980041752),(1996,4169450606598088564777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xce44280331031 0x48c291891b10fe 0x12ec2d980a303c2 0x12cc2a884b50d62) (w 0x4425980af110e 0x28e29181230012 0xec40d380f90eb1 0x146c24888851b56)) (q (w 0x131c43580331c5e 0x397409185230d0a 0xdc02080a3110e 0x18c0048163024a) (w 0x58c04c89470132 0x58c04c81e104c2 0xab4161403390b2 0x14a01bc0090d0a))) (q (q (w 0x1c0c4254041860a 0x1060198041106e 0x67c02080cd1079 0x14e74c80419112) (w 0x14c43882af12fd 0x2224019804510fe 0x14e41881630196 0x22ac0e88e9910ed)) (q (w 0x2224019804100a6 0x1ffc4bf88ae8083 0xcc58480cb10fe 0xeec061884080a7) (w 0x243428053106e 0x1040b188890066 0x58c0658041051a 0x1f743bc8b068083)))) (q (q (q (w 0xf6c02784c10972 0x154448986050c06 0x2400888410d2e 0x44420819f066e) (w 0x10411c8009098a 0x10c417405382c6 0x2202029c23900a6 0x3bc07640638066)) (q (w 0x11ac74c82608133 0x1382051c04510d6 0x1814301898b07b6 0x29c34b83370542) (w 0x2be0d9801106d2 0x18c0518009008a 0x24f2020c04100a6 0x1f141d483db0556))) (q (q (w 0x6cc74283371316 0x7ba029c5ab0d2e 0x2f7c1c28dc704ba 0x20c2051c32f0e12) (w 0x1e02020c8870082 0x1c0c4bf40bf810a 0x862066c8890187 0x24509821d0c26)) (q (w 0x33c066883a819f 0x1774381887f181a 0xc6a066c8890196 0x232c48983270652) (w 0x6b416c40cf8182 0xe6206ac337019e 0x142c6a18dab034e 0x3442da84870216))))) (q (q (q (q (w 0x35411c40d98d1e 0x58c0208063019a 0x39406c824a81cb 0x18c0b1802f0082) (w 0x39406c887481cb 0x21fc03180450082 0x3660b18063005e 0xf3426080bf1269)) (q (w 0xffc4da8e91160e 0xf6c48c85c50bbe 0xcdc48985f7043a 0x284c2a680090d0a) (w 0x2fe34780d10d2e 0x39600489110df5 0x165466189cf03ad 0x13ac0428a9e81cf))) (q (q (w 0x17dc309890f0432 0x394384868f01ce 0x34434780bf105e 0x3840178841106a) (w 0x20ec2a68a130b6a 0x58c34280cd01b2 0xda066c0630082 0xde0cf8305099a)) (q (w 0x2aa06cc4df02f9 0x42c2858d3f08b6 0xc0c34784870a9a 0xbc450848701c3) (w 0x22e40b1883d00c6 0xda072c0cd0082 0x13ac055800f02a6 0x222434b891907b6)))) (q (q (q (w 0xcdc450848701ca 0x11443b802f051a 0x18c06688b9107a 0x2222007c1630082) (w 0x33603180418626 0x2443e8519009d 0x11ac027c3370066 0x1dc06684c5033e)) (q (w 0x2fc0298884819b 0x104004855110fa 0x14e03b8063019a 0x18c05fc00905c1) (w 0x300a029c053019b 0x10c43540e58602 0x28c749404380a6 0x18c0d985ab10d6))) (q (q (w 0x3c021812300a6 0x16d42a680e6801f 0x9c78140a38d1e 0x21431f8643079a) (w 0x28c3098219070a 0x344347850b11e2 0x1c24442854d1426 0x18c342800f10d6)) (q (w 0x18c05f804300a6 0x19e40b7400f910e 0x9e16182c5163e 0x12e41918995121d) (w 0x3c42c40438982 0x7445b9886a801f 0x2214007888900c6 0x6ac4fb898a80a7)))))) (q (q (q (q (q (w 0x20bc57385f70b2a 0x1a3c266876b006e 0x2434280530a9a 0x18c44481d1033e) (w 0x25cc52c82e2806f 0x11424383050e1a 0x189435880630d9e 0xde01b8831001e)) (q (w 0x23245f381b90549 0x21600785f9066e 0xcc051c2971111 0x3c312896f010a) (w 0xec26140bf88d6 0x1c7c5e2810d0f9e 0x334c0198acb0b9e 0x17e434b8edb121e))) (q (q (w 0xee0078d1b067a 0x4344f28d5d0fb9 0xc04068c5cf0d2e 0x17e46698acb10d6) (w 0x2fc01d8d1b067a 0x18944b7846b010a 0x1b5201dc885001e 0x1d2c10c4085811e)) (q (w 0x66c23f881901f6 0x1dac007886b1112 0xf9c1cf80250056 0x1514342819f0ada) (w 0x2414280370012 0x9601d854d099a 0x21aa015c2b50431 0x13341428025009e)))) (q (q (q (w 0x11ac004819f0076 0x20c448480e0804b 0xde031846b0066 0x1b5405d8157058d) (w 0x23c08d867902ee 0x26941268e2502de 0x14a01dc50b0d0a 0x206201bc889006e)) (q (w 0x1b3c23f88890076 0x48c184800f00c6 0xdac0128053006e 0x2aa01bc0330146) (w 0x20c41f48487199a 0x35c163403b8d0a 0xec0918309061e 0xcc34288850476))) (q (q (w 0xaa4275836b08d6 0x1ef47cc85cd0cb6 0x3b0c1bc835d0092 0x232c6ae860109d6) (w 0x15442d989130e1a 0x1ac403186cf0c4a 0x364413a833706d6 0x3c01b8697004a)) (q (w 0x9426388848077 0x53c4ff404f801e 0x2c7c0068e83091a 0x15341db83b11e32) (w 0x6ac2ce80539696 0x153448985f705b2 0x18c02780370d1e 0x1ca2055c00f0c4a))))) (q (q (q (q (w 0x16742fb8acb0b9e 0x16cc34b81ab05a2 0x2ee19e833b0aee 0x206458689b30019) (w 0x2d2c02980bb1b62 0x1a3c2a6810d0966 0x16cc02288310a16 0x21ac2a88025006e)) (q (w 0x3c3128063009e 0x2ac19e832f0076 0x96130800f819a 0x94008802f115d) (w 0x2400782d30066 0x214049400f90b2 0x3894586800d0236 0x2d2c02689a509be))) (q (q (w 0x1c1c00740258a16 0x277c0d280bc8067 0x82c233403780e2 0x2bec75a89070abe) (w 0x9d401485511682 0x17e4019800f0b52 0x13e04889b48077 0x1a4c34282f9006d)) (q (w 0x3c08e8831001e 0x174425d8356806f 0x2d3a029c7a70e42 0x1db4029875700b2) (w 0xcc2a8826916c2 0x14c76f406382c6 0x7bc0f580590446 0x1f440d5806306f6)))) (q (q (q (w 0xacc2a8832f0666 0xa40b18be515f6 0x14e01985ab001e 0x14cc29784f507c9) (w 0x154459086cb0966 0x3c0148b4d0d0a 0x221c02985dd02c6 0x47409180090922)) (q (w 0x2204444800f006e 0x14e1998b10806f 0x3c00580371109 0x221a01bc46b04c2) (w 0x14a01bc0370082 0x1f440d581eb0446 0x2bec020c379065e 0xa415985b306f6))) (q (q (w 0xdc0198275001e 0x12f4027403780ee 0x3cd441b404f8d2e 0x1eac3428551009e) (w 0xcc007802902c6 0xfac5a6883680a7 0x35740ae832f0f22 0x14c13a85b3065a)) (q (w 0x2bec2aa87ab0d26 0xcc007802902c6 0x1744260835680a7 0x8fc6e880638e42) (w 0x3c00585511152 0x306c5a140858066 0x2f940ca80851a7a 0x1dc43ab87a300a6))))))) (q (q (q (q (q (q (w 0x1eac2aa8afb0eda 0x3c0b180290aa2 0x1efc6b740538066 0x1a4c159880905f2) (w 0x38c1978a83001e 0x1a4c34282f907d6 0x14e0298831001e 0x33a031c55100c5)) (q (w 0x18c6e88b1b06da 0x1d5c0ca87a30ee2 0x15440548be50eda 0x2bec2aa87ab0d2e) (w 0x3c014816300a6 0xcc0058a790066 0x2c6c0314085801e 0x65404282750b66))) (q (q (w 0x1db43b887570f46 0x1eac2aa8afb17ca 0x58c014855100a6 0xdc03b8033001e) (w 0x2c0a288bc806f 0x241698033001e 0xdc43f40538022 0x1eac027823e806f)) (q (w 0x3c0148551000a 0xdc0b180cb0066 0x14c01b8163005e 0xea027c0370012) (w 0xcc02785a90622 0x2c004889305a6 0xdc0458037001e 0x20ca004c04f0066)))) (q (q (q (w 0x21aa005c86d008a 0x25b443f40098012 0x85a01bc00f0012 0xcc00781630116) (w 0x12a004c009006e 0x23c0328177029a 0x1e4143400f8236 0x204414e800f001a)) (q (w 0x24645dc84eb1016 0x1a1c182883d1696 0x3e4448697066e 0x1a1c442830311c1) (w 0x2424280f70882 0xe8401087348067 0x2a3c01184850216 0x24343800f0612))) (q (q (w 0x3c50e8830801f 0x42c09e8bfc801f 0x1a1c07b8a8f090a 0x20c401bc0090882) (w 0x8409c400f801e 0x3dc242810b0036 0x3e343800f105a 0x26947178c3b0799)) (q (w 0x3bc0ce84768037 0xc140858a631696 0x21fc007887c8043 0xe945b48874801f) (w 0x308c23c8305020a 0x8c242810b006e 0xf1c436886f105e 0x3e004800f10e6))))) (q (q (q (q (w 0x2162011c0091105 0x21ac0078037987a 0x129c2c8400f9102 0x1cf4006403b8d0e) (w 0x47c13f89628097 0x1a1c018802d05ee 0x13e43e80318012 0x1a1c07f819d0591)) (q (w 0x3e027800e80a7 0x2f5417481c90075 0xee17b82b30576 0x3e440800f10fd) (w 0x171c7698b070579 0x13c1988888809f 0x20b44ab8839066e 0xca031c0090c4a))) (q (q (w 0x216450e88891d42 0xce01b800f00c6 0x26a40bb815b15e5 0x146c3798097026a) (w 0x372c5a580dd0132 0x13c44b892d0036 0x350440d86cf0216 0x216c31288db066e)) (q (w 0x20ca00dc0091122 0xcc42d801b187a 0x3c36786250e22 0x13c51088888037) (w 0x2419b889d0b5a 0x1c4400d885d111a 0x6e00786cf0c4a 0x22b468784b30da5)))) (q (q (q (w 0x223c44d84410c7a 0x1894367801b114e 0x6e4358009001e 0xc600d80311101) (w 0xde4449827505cd 0xa431288db1192 0xbbc0d583eb065e 0x1a4c15982f90222)) (q (w 0x232444940338012 0xbbc19781ab0396 0xb417b811d05da 0x223c46d80331066) (w 0x1894349803110da 0x2400d82b3001e 0xce5e988348063 0x155410683390409))) (q (q (w 0x1a5c0278d0f138a 0x14c64f803b1146 0x16b4019802d05ee 0x223444e889b0052) (w 0x6c159803110de 0x20c2007c009001e 0x3a6406a401b8042 0xf3427381688063)) (q (w 0x37404c8ac7026a 0x2d2c0858819110a 0x221c6f28889134a 0x20c58680728077) (w 0x269456383cd1c5e 0xec41e88111076 0x379474c80311112 0x2400d800f089e)))))) (q (q (q (q (q (w 0x299200dc88110b2 0xec404b86f30112 0xfa46e58e2f0a36 0x136c00488851032) (w 0x125407588890216 0x189438880210b66 0x25d400d8d410d9e 0x20c4004800f066e)) (q (w 0x107200dc88110b2 0xdc440402189ea 0x87c588401b8036 0x6e00d886a806f) (w 0x2f1460e81b71395 0x1a5c4748beb044a 0x2f145b7403b98ca 0x1a5c47482250076))) (q (q (w 0x28fc1ee804a8077 0x4441f5807101de 0xbdc34986cf1062 0x2c0c01b404b823e) (w 0xde41bb833f1196 0xacc08e82ed065e 0x20c201bc0290d26 0xde01b804f85f2)) (q (w 0x1eac20383271b85 0x3e2c4444063897a 0x1b3c01b84f500c6 0x12c0148b4d15f6) (w 0x341788bd4806f 0xacc08e8b4b05da 0x12e08f82f70d26 0x6c0078037005a)))) (q (q (q (w 0x1c84093400f8012 0x220200dc1ef00b2 0x3e43f886b001e 0x261c5ea8c9f03f9) (w 0xde17b82bb1362 0x344a02cc73b0019 0x6640cb870b0536 0x29dc031c301015a)) (q (w 0x19600786cf0602 0x162039c2990dd9 0x19443e4059963e 0x1de016816080cb) (w 0x22040328009001e 0x63c62e827a80cb 0x20e0b0800e80f3 0xec1128bc51195))) (q (q (w 0xee34b84bd0806 0x1044669818100f1 0x1e62fc89170f12 0x2d344fd80211c25) (w 0x22c40c084230bf2 0x1e2042c0091042 0x15c0fd40798a92 0x39740108c090256)) (q (w 0x35c49140218302 0xa6c68981970586 0xc0436781990e16 0x21401f807280af) (w 0x221201fc0091166 0xdac01f888700f2 0xc0452a8dff0d62 0x7e4689403f8012))))) (q (q (q (q (w 0x1b2c1628d050bde 0x17d44c686790cea 0xfc34783b71b56 0x46c0fb8e2f079a) (w 0x269452a8059000e 0x1a0418086cf1696 0x114041849100ae 0x2e4c0078065089e)) (q (w 0x1da003c881001e 0x2f140a9403f8012 0x1a5c4748c65044a 0xfe01f8880808b) (w 0x1746d88ead1801 0xf143a88b670316 0x1c01f800e80af 0xb43678062800f))) (q (q (w 0xdac00380951136 0xc0453b8009001e 0x1c04a889b005a 0xfe004800f06d6) (w 0x344c010874d1039 0x303c45080590b1a 0x66444487051276 0x227401f888d0076)) (q (w 0x25444d802d0602 0x24007836b000e 0x85c31282128043 0x217401683010d9e) (w 0x226c1b580950042 0xdc0048007001e 0x226c016802110ba 0x3c1b58007012a)))) (q (q (q (w 0x8ac0d440078012 0x18b40158c40801f 0x10f2010c4cf040e 0x19c0a0800d025e) (w 0x86343802100da 0x83a003cd77000d 0x8bc2dd402b85ee 0x2184623820e806f)) (q (w 0x191c430403b8012 0x102a01fc0091072 0xcdc573847117ba 0x1e003888080bb) (w 0x142031cba91e01 0x1c028c487060a 0x19e5bd800680cb 0x354c19b824105b1))) (q (q (w 0x14d400340738d2e 0x1c0c153887e80ef 0x22846c3883c80f3 0x57c41a407980f2) (w 0x20e003868716f6 0x6cc1d384e11315 0xcdc465891307fe 0x8c34b85b1092e)) (q (w 0x3f415485ba810b 0x6b40f5898b031a 0x3d406080cf06e6 0x20c2d88497010a) (w 0xcdc03c88890d2e 0x312203cc023000e 0xacc03b883505f2 0x113c343807900d2)))))))) (q (q (q (q (q (q (q (w 0x1944184069800e 0x30c06c88b880f3 0x20f2041c0071d32 0x1e4041808581be) (w 0x1e6003887f1112 0x2192041c0c3000d 0x1e404280831e5e 0x1e6003888910fe)) (q (w 0x2ccc7208dfd0c9d 0x20e243830501de 0x102a032c06510fd 0x21601180791d32) (w 0x33c27585770dcd 0x1c4177832f1196 0x44417c8afb07d6 0x121c15980290d26))) (q (q (w 0x1e40428859000e 0x2bc205407180ca 0x19403c836b000e 0x21603480710046) (w 0x9cc48480ef15ed 0x226003852306f2 0xeb405c80030285 0x180c5288aaf0dae)) (q (w 0xba444f81ab1b7e 0x2fac044832f1832 0x8443d787470212 0xbe457d85550eda) (w 0x22340428a910052 0x148c032849700e2 0x1a5c0348023000e 0x4ea001c83100f2)))) (q (q (q (w 0xc01c406581de 0x13045bd88328007 0xe600385d3136a 0x2222001c0031061) (w 0x6ea034c00701be 0x33c18785490f16 0x1c291807317d6 0xf6c48988cb07fe)) (q (w 0xcdc00180230d2e 0x1c45bd887c80e3 0x2d443e4071800e 0x1c6038806880e7) (w 0x374c54e81cb0a9d 0x2bd40068449022e 0x1a4c17b811f0576 0x1e600486810566))) (q (q (w 0x216a042c04b10cd 0x2162044c00716f6 0x1742045c0710096 0x2fac21986db0972) (w 0x22429a887c8123 0x68c4f84089800e 0x2d2c0de81bf001a 0x3a7c2e288851032)) (q (w 0x6c12e827306da 0x33c19787d10356 0x155457d87710122 0x22442c82b30052) (w 0xc00384970116 0x1a434b80710046 0x72c08e87608037 0x16c442c864b05ee))))) (q (q (q (q (w 0x2401180710036 0x1c29180a28037 0xcec36d40698036 0x9240038523156e) (w 0x1c62a483ef0d2e 0x226003801b04a5 0x1c045c0e510d5 0xf340a882888123)) (q (w 0x1c242858e0d070a 0xcf402183f310d6 0x12e455b8071065e 0x1c29180450966) (w 0x244011800317d6 0xe00d80690112 0x1c00185b10115 0x1a001c01b0046))) (q (q (w 0xe001801b05be 0x1c0c26f8dd515c1 0xe001887e8037 0x1b4c4788679006d) (w 0x136407e806b02ce 0x9743e140378012 0xa4095837900aa 0x1a440e582eb065e)) (q (w 0x221a021c2b305ee 0x174c75e40038006 0x156343816a808b 0x204003802f10fa) (w 0x122407840698006 0x1a6034883080d7 0x160c10d84cf0321 0xcdc70f82d908e2)))) (q (q (q (w 0xa038c46b04be 0x216402ec02300ba 0xbdc00180710103 0x6a038c30110d6) (w 0x1c444870312aa 0x226711846e8037 0x202045c2490f8a 0xfb2040c01b041e)) (q (w 0xa402185550116 0x17424b80811522 0x11ac291801b0d2e 0x6e0118003000e) (w 0x6c0038c0310d5 0x222200dc06900e2 0x1a60018043851e 0x16c448c84f90119))) (q (q (w 0x3dc42c80030046 0x1a4027836b0612 0x154418404f8036 0x192027c007009e) (w 0x1c0178523120a 0x2a4417c81090006 0x148c02788330062 0x1a4003802f08d6)) (q (w 0x222018c0030036 0xc34b80230492 0x1dcc3da8062809f 0x2bec2aa804f00c7) (w 0x8c34b84970052 0xc402e88590006 0x21aa00dc01b00d2 0x8bc0d44031806e)))))) (q (q (q (q (q (w 0x1a01bc1b50b76 0xdc0b340318062 0xde00480fd0d0e 0xbc00d803110f9) (w 0xda001c003000e 0x310200dc6d30cf2 0xc600484d91342 0xc443404f8602)) (q (w 0x1cd400f807a8007 0x3a644428dab01e6 0x142c24380510216 0x222443f8831000e) (w 0x1ec1f1843a803f 0x2d2c29e80991452 0x42c4b984df01de 0x2174416850b090e))) (q (q (w 0xc3128007003e 0x2b14474401f9112 0x1a028c0071196 0xc0c21d405d8106) (w 0x61c2e380a11162 0x1242a184251f32 0x13ac02e827506f2 0x14446586010652)) (q (w 0x148c75088d71226 0x121c19b80030c4a 0x1ac43868009000e 0x1b3c1b580030c4a) (w 0x2234244853e80a3 0xc9c19484b30fba 0x26d430085ff09d6 0x171c48988cb0d42)))) (q (q (q (w 0x1c19b8051113a 0x189400f86b10e1a 0x24367836b0006 0xc9c1948e6480a3) (w 0xe446586010bfe 0x16b44da8acb1d3e 0x14441a88390b8e 0xc00f8859066e)) (q (w 0x20c4797801f8012 0x121c088806480a3 0x5ca02ec2f9000e 0x26d456583270652) (w 0x171c2d6888d0d42 0xc367889d0066 0x240288889003e 0x18042ff8e868067))) (q (q (w 0x2b2c74f88330972 0x16b401c8077136a 0xcc02e88390b8e 0xc00f80511112) (w 0x172c1ce401f8012 0x2c7c006819d0d66 0x2d2c45d804d053e 0x209c5bd8aa50a16)) (q (w 0x189400386cf0e1a 0xc23f833706d6 0x2062019c009003e 0xdac00386cf004a) (w 0x7c019800308fe 0x23c17f402590b2 0x9c0068e250352 0x142c04d8b0d134a))))) (q (q (q (q (w 0x1c291881904d6 0x203444280090d02 0xc19b8e991112 0x7c09180250612) (w 0x3b12006c85906d6 0xd743f184fb13a6 0x244c30085ff0f3a 0x148c19b8ea11196)) (q (w 0x340018625000e 0xe2c42d401f8012 0x1804193832916f6 0x26ec5658e9f1c8e) (w 0x18940038861101e 0x7c00486970006 0x1e4042400d801a 0x1045a0401f859e))) (q (q (w 0x7c2d9827515f6 0x3401482b30006 0x96025800c803f 0x2bec011838b00e5) (w 0x35741bd8221064e 0x148c01285b304ea 0x340148003000e 0x21ac006c87f003e)) (q (w 0x1c7c3a98192803f 0x148c00680a2804b 0x25b44354027800e 0x17e450888728067) (w 0xe600480030b4e 0xcf403380d11121 0x346c4308acb19a6 0xc0400185f90b4e)))) (q (q (q (w 0x2400680270072 0xc2fc85a71422 0x2d2c02c4039804e 0xedc4b340418602) (w 0x142c020816f039a 0x2b2c2fb868f000e 0xc2d685c7110a 0x9c01c801f0046)) (q (w 0xe600680b6803f 0x3a4402b80db071d 0x340038523008a 0x16cc34b85c71c8e) (w 0x148c0398003004e 0x7c0118039000e 0x34019401f90b2 0x10c006c87f003e))) (q (q (w 0x40a3898a803f 0x304c2ae80250cb2 0xca43008e2307ae 0x3a7c48988cb064e) (w 0x342e385ad136a 0x7c0018ea10d2e 0x9e0048883066e 0xde4193804900b5)) (q (w 0x180427584f71d86 0x9d448988cb1aba 0x1c19b80270b66 0x18941b5870d001a) (w 0x1b3c00f86b10006 0xec448402790b2 0xb3c0068007005e 0x20ca019c009004e))))))) (q (q (q (q (q (q (w 0x277c1618687125a 0x400b80a48073 0x18e4213839118fa 0x1f3439988cb06da) (w 0xd743b88a230f52 0xbc2918a5f1826 0xc641948327000e 0x3400f85c70d2e)) (q (w 0x92000c0030b5a 0xe406b812d0fe2 0xc64000818d0586 0x3a7c72383270652) (w 0xcc2e385ad136a 0x1c017800305ee 0xa400f8697001a 0x17c4194001804e))) (q (q (w 0x7040c6803905f2 0xc443b680630ec6 0x8841bd832715f6 0xa400085b304ea) (w 0xc01382cf0566 0x7c0068007005e 0xbc01888908003 0x400388730602)) (q (w 0x158a00bc009001a 0x148c01a8b8107ae 0xc647238007005e 0x3400f85c70d2e) (w 0x2ba406380030b5a 0xc2e38e9f0002 0x11ea012c00d003e 0x16b40128857009e)))) (q (q (q (w 0x11ac0018007002e 0x2be2013c001001a 0x2cc26e88b109b6 0x9c2d9862510c2) (w 0x2400f800d0006 0x11ea012c0250063 0x343c25980250036 0xc01385b30062)) (q (w 0x2400f800d08d6 0x29c11883ec804b 0x16b456585f90056 0x11ac00180170b8e) (w 0x400f800d000e 0x3c38b4017804a 0xbd41598af5058a 0x2edc448400f8012))) (q (q (w 0x4003802f10e6 0x9e004800d004a 0x2c5e98bb7105d 0xc615980368017) (w 0x2c4c0d58db10225 0x3c38b8d5f0c42 0x29c1f682f506a2 0xbc235800b0062)) (q (w 0x941598001000e 0x12cc2e38c4f0b66 0x3400b80271a1e 0x6a000c003003e) (w 0x2102001c00909b2 0x1e00088350032 0x1e0a005c00104c1 0x43c005400d87a2))))) (q (q (q (q (w 0xb4c0658260801f 0x24d2007c001001e 0x5e25b82d504de 0x5c2978cb51dd5) (w 0x268c6268bf50842 0x5e0c285a30a92 0x3ec09b807d11d9 0x122c00b881900de)) (q (w 0x222c18280551102 0xb4c07e800f1062 0x2c01185a3000a 0x220200fc8590002) (w 0xb54513402580d6 0x5c030872f0e56 0x2fd4626812b13de 0x168c74485490306))) (q (q (w 0x32c40c68132802f 0x2204062888713a6 0x2400080171116 0x14169801f10b2) (w 0x2c011800f0b46 0x10f40f8400f8002 0xac007401781de 0x1402588a4803f)) (q (w 0x7c1698011127e 0x24000800f0aee 0x3e000888a800b 0x16f432085fb05ad) (w 0x1d43718b150552 0xd9c036819d00a6 0x5c47681070202 0x2407b83050916)))) (q (q (q (w 0x3dc1828020803f 0x1722010c0090022 0xd9c30d81c708ea 0x84389848b002e) (w 0x148c182836b003e 0x3c008800b008e 0x3c0088305004a 0x70a00bc8591062)) (q (w 0x2f242388def1e16 0x4ac4f783211dae 0x206200fc183198a 0x440fa80d302ca) (w 0x4402388890002 0x113c002801f1102 0x5c005800f0022 0xac008401790b2))) (q (q (w 0xb1200fc001117a 0x441b18687032e 0x7c0e58d5f001e 0x5c17b82b3000a) (w 0x1504007400590d6 0x19643f54005800a 0x171c3f38b5f0ac6 0x1ddc44440178002)) (q (w 0x4169401f801e 0x8e00c887e8043 0x21aa009c0131031 0x8c0098005002a) (w 0x7c44388310042 0x4e440800f0042 0x221c00ac0fd03e5 0x216400780210026)))))) (q (q (q (q (q (w 0xc52009c83102f2 0x241435f88871eba 0x20c400780130a46 0x60c0b840138042) (w 0x7e0048005005a 0x21aa011c91b0009 0x50200ac01f002a 0x364c138834f0162)) (q (w 0x3f4343844306ca 0x4640a0401f8012 0x206400f8bcf0af6 0x21641b280fd0046) (w 0xac42478889002a 0x1a1c00981230032 0x244408887001e 0x4c179800e8027))) (q (q (w 0x6a009c00105a6 0x5626c80050012 0x99c0f78ed70b09 0x1cbc401860d1be6) (w 0xfe420f87d70f6e 0x274c61385af1866 0x9d431282331106 0x220400580471112)) (q (w 0x2400080050b66 0x33da005c01310b2 0x35c04f82cd0ace 0x49c389832f104e) (w 0x1fc1328e8d1236 0x9d4312802d0306 0x241b581230612 0xf43a4401b800a)))) (q (q (q (w 0x4002801b04b2 0x97c132824e8037 0x1400c801b10be 0x16cc002401b8002) (w 0x3c00c82b0803f 0x30cc00e800c8033 0x171c6308cb1184e 0x2f4c41c800704ae)) (q (w 0x9d400f80191112 0x3600280090026 0x22240238bd3000d 0xfe412189d6800f) (w 0xde42e383270c66 0x1c01f8b410f56 0x9d400f8881001a 0xa416786870026))) (q (q (w 0xb4c00280010016 0x1e01080150002 0x401682650459 0x4c4578009000a) (w 0x962005c001000e 0x40028009005a 0x88404388a6801b 0xde418682cf04ca)) (q (w 0x340148b4104ea 0x22240048001000a 0x4c00d800d008e 0xac2005c00b000e) (w 0x2c44588890192 0x2741bc40158002 0xf442c82210052 0x5444189d304c2))))) (q (q (q (w 0x9d4312800b0a46 0x1400080070026 0x1e00082d30012 0x2edc435400b816e) (w 0x43c1694015800e 0x66000800b001a 0xfe418e841f0f05 0x4c2e3801f184e)) (q (w 0x2efc6b0401b800a 0x77c09488b704f2 0x98c16e81b103c6 0x1c00b801b04da) (w 0x4c00f84ed0b8e 0x220c4408001000a 0x24005800d0032 0x54169400790b2))) (w 0xb4a003c0070002 0x1400080070006 0x440074001889e 0x2))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h14 h15 h26 h28 h33 h36 h41 h44 h58 h59 h60 h64 h78 h79 h80 h94 h100 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u90 := (R (R (R Z4038 u26 26) u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1037,(R u37 Z1973 37),Z2815⟩,⟨⟨(R u78 Z287 78),(R (R Z4105 u36 36) u100 100),(R u78 Z287 78),(R u78 Z287 78)⟩,Z1213,Z2222,(R u121 (R u90 Z2979 90) 121)⟩,⟨(R u79 Z539 79),(R u90 Z1431 90),Z2409,Z3300⟩,⟨Z795,(R Z1654 u94 94),Z2610,Z3557⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3910,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),Z2026,(R Z2855 u117 117)⟩,⟨⟨Z353,Z4129,Z353,Z353⟩,Z1230,(R u101 Z2307 101),(R Z3129 u53 53)⟩,⟨Z562,(R u85 Z1490 85),Z2429,Z3325⟩,⟨Z925,(R (R Z1761 u97 97) u100 100),Z2648,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3939,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1142 21),(R u121 Z2093 121),Z2892⟩,⟨⟨Z406,Z4164,Z406,Z406⟩,(R u90 Z1328 90),Z2346,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z617 u80 80),(R Z1576 u15 15),(R Z2485 u80 80),Z3420⟩,⟨(R Z962 u17 17),(R u37 Z1875 37),(R (R Z2698 u100 100) u124 124),Z3670⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4057,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1188,Z2165,(R u121 Z2932 121)⟩,⟨(R u78 Z486 78),Z1375,Z2372,Z3239⟩,⟨(R (R u78 Z719 78) u80 80),(R u79 Z1596 79),(R (R Z2565 u58 58) u178 178),Z3500⟩,⟨Z992,(R u101 Z1934 101),Z2792,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1041,(R u101 Z1987 101),(R Z2829 u53 53)⟩,⟨⟨(R u78 Z293 78),(R (R Z4112 u36 36) u100 100),(R u78 Z293 78),(R u78 Z293 78)⟩,Z1217,Z2262,(R u121 Z3036 121)⟩,⟨(R u79 Z544 79),(R Z1445 u124 124),Z2414,Z3310⟩,⟨(R (R Z800 u14 14) u15 15),Z1712,(R (R Z2618 u59 59) u179 179),Z3598⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3917,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1086 21),(R Z2034 u36 36),Z2862⟩,⟨⟨(R Z376 u136 136),Z4134,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1235,(R u101 Z2316 101),(R u121 Z3143 121)⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z1515,Z2444,Z3352⟩,⟨(R Z932 u81 81),Z1783,Z2654,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4024,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),(R u121 Z2106 121),Z2906⟩,⟨(R u65 Z434 65),(R u90 Z1338 90),Z2356,(R Z3208 u94 94)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1580,(R u57 Z2490 57),Z3447⟩,⟨Z970,(R u101 Z1891 101),Z2765,Z3692⟩⟩,⟨⟨⟨Z178,Z4064,Z178,Z178⟩,Z1193,Z2169,(R u121 Z2936 121)⟩,⟨(R u78 Z492 78),Z1388,Z2376,Z3257⟩,⟨(R u79 Z761 79),Z1601,Z2586,Z3517⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1938 101),Z2796,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3895,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1997 101),Z2838⟩,⟨⟨Z332,Z4116,Z332,Z332⟩,Z1221,(R (R Z2275 u100 100) u124 124),(R u121 Z3040 121)⟩,⟨Z548,(R u21 Z1456 21),(R u79 Z2418 79),(R Z3315 u124 124)⟩,⟨Z899,(R (R Z1734 u33 33) u36 36),Z2639,Z3603⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3928 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),Z2051,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z392,Z4141,Z392,Z392⟩,(R (R Z1256 u17 17) u26 26),Z2325,Z3158⟩,⟨Z601,Z1554,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3375⟩,⟨Z944,Z1808,(R u60 Z2662 60),Z3647⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4030,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1167 85),Z2135,Z2910⟩,⟨(R u65 Z446 65),Z1352,(R u78 Z2362 78),Z3225⟩,⟨(R u78 Z654 78),(R u79 Z1585 79),Z2541,Z3475⟩,⟨Z980,(R u37 Z1906 37),Z2769,Z3743⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4070,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1197,(R (R (R (R (R Z2194 u11 11) u41 41) u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨(R u78 Z498 78),Z1392,Z2387,Z3261⟩,⟨(R u79 Z766 79),Z1614,Z2591,Z3524⟩,⟨(R (R Z1015 u28 28) u148 148),Z1957,(R Z2802 u117 117),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3906 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2011,Z2849⟩,⟨⟨(R u79 Z343 79),Z4123,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1225,(R u37 Z2285 37),(R u57 Z3111 57)⟩,⟨(R u79 Z555 79),(R Z1470 u157 157),Z2425,Z3319⟩,⟨Z921,Z1757,Z2644,Z3611⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3932,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1130 21),(R Z2058 u100 100),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z402,Z4150,Z402,Z402⟩,(R u121 Z1274 121),Z2335,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z613 u80 80),Z1562,Z2478,Z3413⟩,⟨Z954,(R (R Z1812 u97 97) u100 100),Z2680,Z3663⟩⟩,⟨⟨⟨Z149,(R (R Z4053 u36 36) u100 100),Z149,Z149⟩,(R u85 Z1171 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨Z463,(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),(R u78 Z2368 78),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z704 78),(R u79 Z1589 79),Z2553,Z3493⟩,⟨(R Z985 u81 81),(R u37 Z1911 37),(R Z2777 u53 53),Z3750⟩⟩,⟨⟨⟨Z247,Z4077,Z247,Z247⟩,Z1202,Z2218,(R u121 Z2944 121)⟩,⟨(R u90 (R u78 Z502 78) 90),(R u90 Z1423 90),Z2399,Z3293⟩,⟨(R (R u79 Z773 79) u80 80),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2600,Z3547⟩,⟨Z1028,(R u37 Z1961 37),Z2811,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3824,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1038,(R u37 Z1974 37),Z2823⟩,⟨⟨(R u78 Z288 78),(R (R Z4106 u36 36) u100 100),(R u78 Z288 78),(R u78 Z288 78)⟩,Z1214,Z2250,(R u121 Z2980 121)⟩,⟨Z541,(R u90 Z1432 90),Z2411,Z3304⟩,⟨Z796,(R (R Z1655 u80 80) u94 94),Z2613,Z3559⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3911,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),Z2031,(R Z2856 u117 117)⟩,⟨⟨Z371,Z4131,Z371,Z371⟩,Z1231,(R u101 Z2310 101),(R u121 Z3132 121)⟩,⟨Z565,(R u85 Z1493 85),Z2435,Z3327⟩,⟨(R u90 Z926 90),(R (R Z1762 u97 97) u100 100),(R u60 Z2649 60),Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4018,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),(R u121 Z2096 121),Z2895⟩,⟨⟨(R u1 Z411 1),Z4167,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R u90 Z1335 90) u94 94),(R Z2351 u14 14),Z3205⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1577 u15 15),(R Z2486 u80 80),Z3443⟩,⟨Z967,(R u37 Z1879 37),(R (R Z2699 u100 100) u124 124),Z3689⟩⟩,⟨⟨⟨Z172,Z4058,Z172,Z172⟩,Z1189,Z2166,(R u121 Z2933 121)⟩,⟨(R u90 Z488 90),Z1376,(R u78 Z2373 78),Z3246⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z1597,(R (R Z2567 u58 58) u178 178),Z3501⟩,⟨Z995,(R u101 Z1935 101),Z2793,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3867,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1044 21),(R u101 Z1988 101),(R Z2830 u53 53)⟩,⟨⟨(R Z296 u69 69),(R (R Z4113 u36 36) u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1218,(R (R Z2270 u100 100) u124 124),(R u121 Z3037 121)⟩,⟨(R u79 Z545 79),Z1447,(R u79 Z2415 79),(R Z3311 u124 124)⟩,⟨(R (R Z801 u14 14) u15 15),Z1729,(R (R Z2619 u59 59) u179 179),Z3599⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3922,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),Z2045,Z2863⟩,⟨⟨(R Z377 u136 136),Z4137,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u57 Z1248 57),(R u101 Z2317 101),(R u121 Z3144 121)⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R (R Z1521 u14 14) u26 26),Z2450,Z3353⟩,⟨Z936,Z1785,(R u60 Z2656 60),Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4025,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1158 85),(R u121 Z2109 121),Z2907⟩,⟨(R u65 Z437 65),(R (R u90 Z1339 90) u94 94),Z2358,(R Z3209 u94 94)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u79 Z1582 79),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3449⟩,⟨Z971,(R u101 Z1895 101),Z2766,Z3694⟩⟩,⟨⟨⟨Z179,(R (R Z4067 u36 36) u100 100),Z179,Z179⟩,Z1194,Z2170,(R u121 Z2937 121)⟩,⟨(R u90 Z495 90),Z1389,Z2382,Z3258⟩,⟨(R u79 Z762 79),Z1606,Z2588,Z3519⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1939 101),Z2797,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3900,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1060 85),(R u101 Z1998 101),Z2839⟩,⟨⟨Z333,Z4117,Z333,Z333⟩,Z1222,Z2276,(R u121 Z3041 121)⟩,⟨(R u79 Z550 79),(R u21 Z1458 21),Z2420,(R Z3316 u124 124)⟩,⟨(R (R Z904 u17 17) u26 26),(R (R Z1735 u33 33) u36 36),Z2641,Z3604⟩⟩,⟨⟨⟨Z87,Z3929,Z87,Z87⟩,(R u85 Z1112 85),Z2052,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z395,Z4144,Z395,Z395⟩,(R u121 (R u90 Z1265 90) 121),Z2329,Z3166⟩,⟨Z606,Z1557,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3388⟩,⟨Z945,Z1809,(R u60 Z2665 60),Z3649⟩⟩,⟨⟨⟨Z139,Z4032,Z139,Z139⟩,(R u85 Z1168 85),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2911⟩,⟨(R u65 Z450 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u78 Z2365 78),Z3226⟩,⟨(R u79 Z656 79),Z1586,Z2547,Z3488⟩,⟨Z981,(R u37 Z1907 37),Z2770,Z3746⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4071,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1199,Z2206,(R u121 Z2941 121)⟩,⟨(R u90 Z499 90),Z1393,Z2388,Z3262⟩,⟨(R u79 Z767 79),Z1620,Z2592,Z3525⟩,⟨Z1019,Z1958,(R Z2803 u117 117),Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3907,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,Z2019,Z2850⟩,⟨⟨(R u79 Z344 79),Z4124,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1226,(R u37 Z2290 37),(R u57 Z3112 57)⟩,⟨(R u79 Z556 79),(R u85 Z1484 85),(R u79 Z2426 79),Z3321⟩,⟨Z922,Z1758,Z2645,Z3612⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3933,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1131 21),(R Z2060 u100 100),Z2887⟩,⟨⟨(R Z403 u80 80),Z4152,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u121 Z1277 121),Z2340,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z614 u80 80),Z1566,Z2482,Z3415⟩,⟨Z956,(R (R Z1813 u97 97) u100 100),Z2686,Z3665⟩⟩,⟨⟨⟨Z155,Z4054,Z155,Z155⟩,Z1180,Z2152,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨Z474,Z1372,Z2369,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z706 78),(R u79 Z1591 79),Z2560,Z3495⟩,⟨(R Z988 u81 81),(R u37 Z1913 37),(R Z2778 u53 53),Z3752⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4078,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1203,Z2219,(R u121 Z2945 121)⟩,⟨(R u78 Z503 78),Z1425,(R Z2404 u15 15),Z3294⟩,⟨(R (R u79 Z774 79) u80 80),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2604,Z3550⟩,⟨Z1029,(R u37 Z1969 37),Z2812,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3825,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1039,(R u101 Z1985 101),Z2824⟩,⟨⟨(R u78 Z290 78),(R (R Z4107 u36 36) u100 100),(R u78 Z290 78),(R u78 Z290 78)⟩,Z1215,Z2253,(R u121 (R u90 Z2981 90) 121)⟩,⟨Z542,(R u90 Z1434 90),(R u79 Z2412 79),Z3305⟩,⟨Z797,(R (R Z1656 u80 80) u94 94),(R (R Z2615 u59 59) u179 179),Z3560⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3914,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),(R Z2032 u36 36),Z2859⟩,⟨⟨(R Z374 u136 136),Z4132,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1233,(R u101 Z2311 101),(R u121 Z3137 121)⟩,⟨Z576,(R Z1496 u94 94),Z2437,Z3328⟩,⟨(R u90 Z927 90),Z1765,Z2651,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4019,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1154 u151 151),(R u121 Z2100 121),Z2902⟩,⟨(R u1 Z414 1),(R (R u90 Z1336 90) u94 94),(R Z2353 u14 14),(R Z3206 u94 94)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1578 u15 15),(R Z2487 u80 80),Z3445⟩,⟨Z968,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2753,Z3690⟩⟩,⟨⟨⟨Z173,Z4061,Z173,Z173⟩,Z1190,Z2167,(R u121 Z2934 121)⟩,⟨Z489,Z1377,(R u78 Z2374 78),Z3251⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u79 Z1598 79),Z2580,Z3505⟩,⟨Z996,(R u101 Z1936 101),Z2794,Z3765⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3868,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1046 21),(R u101 Z1995 101),(R Z2832 u53 53)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4114,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1219,(R (R Z2273 u100 100) u124 124),(R u121 Z3038 121)⟩,⟨Z546,(R u21 Z1449 21),Z2416,(R Z3312 u124 124)⟩,⟨Z883,Z1730,Z2627,Z3601⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3924,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),Z2046,Z2869⟩,⟨⟨Z382,Z4139,Z382,Z382⟩,(R u57 Z1251 57),(R u101 Z2320 101),(R u121 Z3150 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1525 u14 14) u26 26),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3357⟩,⟨Z941,(R (R Z1787 u33 33) u36 36),(R u60 Z2658 60),Z3644⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4026,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),(R Z2112 u97 97),Z2908⟩,⟨(R u65 Z440 65),(R (R u90 Z1340 90) u94 94),(R u78 Z2359 78),(R Z3210 u94 94)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1583,(R u121 Z2516 121),Z3470⟩,⟨Z972,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2767,Z3696⟩⟩,⟨⟨⟨Z181,Z4068,Z181,Z181⟩,Z1195,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩,⟨(R u78 Z496 78),Z1390,Z2383,Z3259⟩,⟨(R u79 Z763 79),Z1608,Z2589,Z3521⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1940 101),Z2798,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3902,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1062 85),(R u101 Z2000 101),Z2840⟩,⟨⟨(R u79 Z334 79),Z4120,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1223,(R u37 Z2278 37),Z3105⟩,⟨(R u79 Z551 79),(R u21 Z1461 21),(R u79 Z2421 79),Z3317⟩,⟨(R (R Z908 u17 17) u26 26),Z1755,Z2642,Z3608⟩⟩,⟨⟨⟨Z88,Z3930,Z88,Z88⟩,(R Z1128 u94 94),Z2053,(R Z2882 u184 184)⟩,⟨⟨(R Z400 u80 80),Z4146,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 (R u90 Z1268 90) 121),Z2330,Z3168⟩,⟨Z611,Z1558,Z2467,Z3390⟩,⟨Z946,Z1810,Z2674,Z3651⟩⟩,⟨⟨⟨Z141,Z4033,Z141,Z141⟩,(R u85 Z1169 85),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨Z455,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),Z2366,Z3227⟩,⟨(R u79 Z660 79),(R u79 Z1587 79),Z2548,Z3489⟩,⟨Z982,(R u37 Z1908 37),Z2771,Z3747⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4072,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1200,Z2214,(R u121 Z2942 121)⟩,⟨Z500,(R u90 Z1421 90),Z2390,Z3263⟩,⟨(R (R u79 Z771 79) u80 80),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2593,Z3545⟩,⟨Z1020,(R u37 Z1959 37),(R Z2804 u117 117),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3908,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1077 21),Z2020,Z2851⟩,⟨⟨(R u79 Z346 79),Z4125,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1227,(R (R Z2299 u41 41) u173 173),(R u57 Z3117 57)⟩,⟨(R u79 Z557 79),(R u85 Z1487 85),(R u79 Z2427 79),Z3322⟩,⟨(R u90 Z923 90),(R (R Z1759 u97 97) u100 100),Z2646,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3936,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),(R Z2062 u100 100),Z2888⟩,⟨⟨(R Z404 u80 80),Z4153,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u121 Z1280 121),Z2341,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z615,Z1571,(R Z2483 u80 80),Z3417⟩,⟨(R Z957 u17 17),(R (R Z1814 u97 97) u100 100),(R (R Z2694 u100 100) u124 124),Z3666⟩⟩,⟨⟨⟨Z158,Z4055,Z158,Z158⟩,Z1182,Z2158,(R u121 Z2930 121)⟩,⟨(R (R Z480 u14 14) u26 26),Z1373,(R u78 Z2370 78),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z715 78),Z1592,(R (R Z2562 u58 58) u178 178),Z3496⟩,⟨Z989,(R u101 Z1932 101),Z2790,Z3754⟩⟩,⟨⟨⟨(R u78 Z284 78),(R (R Z4103 u36 36) u100 100),(R u78 Z284 78),(R u78 Z284 78)⟩,Z1205,Z2220,(R u121 Z2977 121)⟩,⟨(R u90 (R u78 Z504 78) 90),Z1426,(R Z2406 u15 15),Z3298⟩,⟨(R (R u79 Z775 79) u80 80),Z1650,Z2606,Z3551⟩,⟨Z1030,(R u37 Z1970 37),Z2813,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1040,(R u101 Z1986 101),(R Z2827 u53 53)⟩,⟨⟨(R u78 Z291 78),(R (R Z4110 u36 36) u100 100),(R u78 Z291 78),(R u78 Z291 78)⟩,Z1216,Z2256,(R u121 (R u90 Z2982 90) 121)⟩,⟨(R u79 Z543 79),Z1437,Z2413,Z3306⟩,⟨(R (R Z799 u14 14) u15 15),(R (R Z1658 u80 80) u94 94),(R (R Z2616 u59 59) u179 179),Z3561⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3916,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1085 21),(R Z2033 u36 36),Z2860⟩,⟨⟨(R Z375 u136 136),Z4133,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1234,(R u101 Z2313 101),(R u121 Z3138 121)⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),Z1504,Z2439,Z3351⟩,⟨(R u90 Z929 90),Z1782,(R u60 Z2652 60),Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4022 u36 36) u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1156 85),(R u121 Z2102 121),Z2903⟩,⟨(R (R (R Z429 u11 11) u41 41) u137 137),(R (R u90 Z1337 90) u94 94),(R Z2354 u14 14),(R Z3207 u94 94)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1579 u15 15),Z2488,Z3446⟩,⟨Z969,(R u101 Z1889 101),Z2764,Z3691⟩⟩,⟨⟨⟨Z175,Z4063,Z175,Z175⟩,Z1191,Z2168,(R u121 Z2935 121)⟩,⟨(R u90 (R u78 Z491 78) 90),Z1385,(R u78 Z2375 78),Z3252⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u79 Z1599 79),Z2583,Z3506⟩,⟨Z1001,(R u101 Z1937 101),Z2795,Z3767⟩⟩⟩,⟨⟨⟨⟨Z35,Z3871,Z35,Z35⟩,(R u21 Z1050 21),(R u101 Z1996 101),Z2837⟩,⟨⟨(R u79 Z331 79),Z4115,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1220,(R (R Z2274 u100 100) u124 124),(R u121 Z3039 121)⟩,⟨Z547,(R u21 Z1452 21),(R u79 Z2417 79),(R Z3313 u124 124)⟩,⟨Z896,Z1732,Z2630,Z3602⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3925,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1108 85),Z2047,Z2875⟩,⟨⟨Z391,Z4140,Z391,Z391⟩,(R u57 Z1254 57),(R u101 Z2322 101),(R Z3155 u117 117)⟩,⟨Z600,Z1553,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3359⟩,⟨Z943,(R (R Z1788 u33 33) u36 36),Z2660,Z3645⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4027,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),Z2117,Z2909⟩,⟨(R u65 Z441 65),Z1341,Z2361,Z3211⟩,⟨(R u78 Z650 78),Z1584,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3471⟩,⟨Z979,Z1905,Z2768,Z3742⟩⟩,⟨⟨⟨Z184,Z4069,Z184,Z184⟩,Z1196,(R (R (R (R (R Z2193 u11 11) u41 41) u44 44) u59 59) u171 171),(R u121 Z2939 121)⟩,⟨(R u90 (R u78 Z497 78) 90),Z1391,Z2385,Z3260⟩,⟨(R u79 Z764 79),Z1609,Z2590,Z3522⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1941 101),Z2799,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3903,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1066 85),Z2009,Z2841⟩,⟨⟨(R u79 Z335 79),Z4122,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1224,(R u37 Z2284 37),(R u57 Z3106 57)⟩,⟨Z554,(R u21 Z1462 21),(R u79 Z2424 79),Z3318⟩,⟨(R u90 Z920 90),Z1756,Z2643,Z3610⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3931,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1129,Z2057,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z401 u80 80),Z4147,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u121 (R u90 Z1271 90) 121),Z2332,Z3178⟩,⟨(R Z612 u80 80),Z1560,Z2473,Z3412⟩,⟨Z953,Z1811,Z2677,Z3661⟩⟩,⟨⟨⟨Z146,Z4050,Z146,Z146⟩,(R u85 Z1170 85),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨Z459,(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),Z2367,Z3231⟩,⟨(R u78 Z702 78),Z1588,Z2551,Z3491⟩,⟨(R Z983 u81 81),(R u37 Z1910 37),(R Z2776 u53 53),Z3749⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4075,(R Z193 u100 100),(R Z193 u100 100)⟩,Z1201,Z2217,(R u121 Z2943 121)⟩,⟨(R u90 Z501 90),(R u90 Z1422 90),Z2394,Z3292⟩,⟨(R (R u79 Z772 79) u80 80),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594,Z3546⟩,⟨Z1026,(R u37 Z1960 37),Z2806,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3909,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1078 21),Z2025,Z2852⟩,⟨⟨(R Z349 u69 69),Z4126,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1228,(R u101 Z2304 101),(R u57 Z3118 57)⟩,⟨Z558,(R u85 Z1488 85),(R u79 Z2428 79),Z3323⟩,⟨(R u90 Z924 90),(R (R Z1760 u97 97) u100 100),Z2647,Z3632⟩⟩,⟨⟨⟨(R (R Z113 u11 11) u131 131),Z3938,(R (R Z113 u11 11) u131 131),(R (R Z113 u11 11) u131 131)⟩,(R u21 Z1140 21),(R Z2063 u100 100),Z2889⟩,⟨⟨(R Z405 u80 80),Z4163,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u90 Z1316 90),Z2343,(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z616 u80 80),(R Z1574 u15 15),(R Z2484 u80 80),Z3418⟩,⟨(R Z959 u17 17),(R u37 Z1873 37),(R (R Z2697 u100 100) u124 124),Z3668⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4056,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1187,Z2164,(R u121 Z2931 121)⟩,⟨(R (R Z484 u14 14) u26 26),Z1374,(R u78 Z2371 78),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u79 Z1595 79),(R (R Z2563 u58 58) u178 178),Z3498⟩,⟨Z990,(R u101 Z1933 101),Z2791,Z3755⟩⟩,⟨⟨⟨Z285,(R (R Z4104 u36 36) u100 100),Z285,Z285⟩,Z1206,Z2221,(R u121 Z2978 121)⟩,⟨(R u90 Z505 90),Z1428,(R Z2408 u15 15),Z3299⟩,⟨Z794,(R (R Z1653 u80 80) u94 94),Z2607,Z3553⟩,⟨Z1036,(R u37 Z1972 37),Z2814,Z3822⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
