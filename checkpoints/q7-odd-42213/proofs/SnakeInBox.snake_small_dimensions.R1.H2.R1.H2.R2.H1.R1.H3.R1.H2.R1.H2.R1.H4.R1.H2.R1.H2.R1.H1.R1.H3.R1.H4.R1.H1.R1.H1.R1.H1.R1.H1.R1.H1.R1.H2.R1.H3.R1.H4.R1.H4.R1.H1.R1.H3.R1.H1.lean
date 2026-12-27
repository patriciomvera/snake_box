import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s2755963 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906250925) (lf 14027432081) (lf 8255283293)) (node (lf 918828891648401540) (lf 9002839869819446395028) (lf 4501428942933745877018) (lf 3211569)) (node (lf 2147647496) (lf 2089151) (lf 6913040483) (lf 9664225296)) (node (lf 125906229469349) (lf 114362498449544) (lf 13503584176538449985582) (lf 14362894422))) (node (node (lf 2483200005) (lf 16040468655) (lf 14698586323) (lf 1153061709118554334)) (node (lf 7674638256168252833928) (lf 12953526441) (lf 15101305051) (lf 3350935)) (node (lf 14832377997) (lf 565315) (lf 1099008066820260004) (lf 14227767331)) (node (lf 11745435815) (lf 1925339) (lf 15906513073) (lf 125358553464916))) (node (node (lf 4764803079) (lf 11879702673) (lf 8117540287063797563540) (lf 3187075)) (node (lf 5704425491) (lf 12819325083) (lf 12913288357382577635406) (lf 3178833)) (node (lf 999903581619536014) (lf 15369674949) (lf 131407143297191) (lf 125355600674856)) (node (lf 468400752277356552) (lf 15906480269) (lf 2007251) (lf 15772418144))) (node (node (lf 1140924421) (lf 12550840499) (lf 999917328870719638) (lf 3178789)) (node (lf 5838659591) (lf 1564735) (lf 17114587343) (lf 3211625)) (node (lf 417827) (lf 15503909063) (lf 1925347) (lf 136351522422836)) (node (lf 876603) (lf 16040845519) (lf 136905641107641) (lf 139654620758136)))) (node (node (node (lf 155655) (lf 15906349229) (lf 1843409) (lf 8188166204)) (node (lf 11745222791) (lf 12819308711) (lf 14967070875) (lf 3227955)) (node (lf 1532059) (lf 106115557171377) (lf 1876069) (lf 123154966773776)) (node (lf 125905692565637) (lf 647245) (lf 17114718415) (lf 15302418532))) (node (node (lf 10000343173) (lf 16040583343) (lf 14698569875) (lf 1148555359906676926)) (node (lf 5570224147) (lf 136902151184565) (lf 15101305037) (lf 3293509)) (node (lf 990879889287708812) (lf 1614019) (lf 1099008066820014244) (lf 15435874339)) (node (lf 15503532199) (lf 6241787981) (lf 1153052362329948336) (lf 136353669906516))) (node (node (lf 10134560903) (lf 12953460909) (lf 9003002018649834291348) (lf 3260675)) (node (lf 5704687637) (lf 9224227824150620029082) (lf 123710025162959) (lf 3293521)) (node (lf 158336117121040) (lf 117111747289221) (lf 130857387475110) (lf 136350717116456)) (node (lf 101716705222821) (lf 6376005711) (lf 2056371) (lf 15301697636))) (node (node (lf 9731907719) (lf 12550824083) (lf 15101272279) (lf 3162407)) (node (lf 14429642899) (lf 140200686117051) (lf 53332622934096) (lf 3211631)) (node (lf 55528357437477) (lf 118211393151111) (lf 7315693613) (lf 14228652116)) (node (lf 1925293) (lf 1712209) (lf 1153058410180837560) (lf 1925293)))) (node (node (node (lf 1597573) (lf 4228259887) (lf 1728595) (lf 2089087)) (node (lf 2951623176328392572936) (lf 104465954128038) (lf 53332555817045) (lf 3244349)) (node (lf 12550627475) (lf 141300197695649) (lf 59930430971973) (lf 15771762704)) (node (lf 1026915284316102788) (lf 12175328519692063703106) (lf 140203773452463) (lf 1925187))) (node (node (lf 11074117765) (lf 26941189333009) (lf 50583239802948) (lf 17249067201)) (node (lf 14161191059) (lf 4094124083) (lf 69825498701915) (lf 3227975)) (node (lf 990895282853150860) (lf 1613893) (lf 61029808365607) (lf 17046683683)) (node (lf 15503515783) (lf 7315628109) (lf 1007699) (lf 126458199326806))) (node (node (lf 13355835527) (lf 11879653521) (lf 51682885648454) (lf 3178761)) (node (lf 14295408787) (lf 1423171021246464044) (lf 15101321423) (lf 3293535)) (node (lf 12953329809) (lf 1630279) (lf 66527500738601) (lf 13087703092)) (node (lf 828759099802173576) (lf 5302181903) (lf 1126034062429536434) (lf 15435915366))) (node (node (lf 11342585993) (lf 32988906012692) (lf 136904298930389) (lf 3309863)) (node (lf 14429642887) (lf 12953575599) (lf 53332488618016) (lf 3342703)) (node (lf 55528894341157) (lf 13356277897) (lf 15906480301) (lf 15436611686)) (node (lf 3288703013) (lf 15101206735) (lf 1040507) (lf 3288703013)))) (node (node (node (lf 1089541) (lf 7449600047) (lf 6107619411) (lf 69827176546366)) (node (lf 6493974569610265067656) (lf 104465551376534) (lf 6510321749) (lf 3244351)) (node (lf 12684845197) (lf 9445602264933595480224) (lf 468429893160960036) (lf 12080021539)) (node (lf 56628003282983) (lf 1925325) (lf 17248936173) (lf 17046683715))) (node (node (lf 7231862348606289805445) (lf 97318524493969) (lf 121510599237843) (lf 141303956119745)) (node (lf 14161240211) (lf 3959840795) (lf 69825364451415) (lf 3244363)) (node (lf 855771900466610318) (lf 11953940561512599404548) (lf 468430992672604198) (lf 13087604776)) (node (lf 216195324652584968) (lf 14832738501) (lf 679987) (lf 139652339056726))) (node (node (lf 7305658333200028598407) (lf 3557187603) (lf 999917878962176198) (lf 3277079)) (node (lf 14295670933) (lf 106115557138605) (lf 17114587355) (lf 3195235)) (node (lf 15100813457) (lf 12027736546106338197510) (lf 876643) (lf 125356405981236)) (node (lf 483373) (lf 16040730831) (lf 16443547861) (lf 16643981419))) (node (node (lf 11611021453) (lf 101716973625493) (lf 1794139) (lf 3244331)) (node (lf 2214764553) (lf 17114325179) (lf 9445746397716005126304) (lf 9663963152)) (node (lf 99517413531813) (lf 14564237449) (lf 69826438291503) (lf 17047224446)) (node (lf 7315234853) (lf 123709085573265) (lf 8523833403) (lf 7315234853))))) (node (node (node (node (lf 155653) (lf 12684992677) (lf 15101206733) (lf 8255152189)) (node (lf 9731956871) (lf 9002857884217955877012) (lf 14967087323) (lf 3309873)) (node (lf 155035032051730) (lf 17114325167) (lf 106993846205060452603936802) (lf 13087408144)) (node (lf 125905424130181) (lf 118760544960648) (lf 17114718439) (lf 15033172035))) (node (node (lf 4630683653) (lf 12819226791) (lf 14295916691) (lf 1153061709118554302)) (node (lf 1543675923) (lf 16711688377) (lf 14832853205) (lf 3178821)) (node (lf 12684796045) (lf 581699) (lf 1062975421309026468) (lf 14362001443)) (node (lf 96218610196615) (lf 1053962173398220994) (lf 140753462198480) (lf 126458065109076))) (node (node (lf 2617434119) (lf 106114751766697) (lf 9003002018649834406036) (lf 3195139)) (node (lf 46732801122323) (lf 16845889723) (lf 123710025195735) (lf 3211601)) (node (lf 999903581216882830) (lf 14295801989) (lf 130857387704518) (lf 126455112319016)) (node (lf 97318121824421) (lf 8707854109071898083468) (lf 2007219) (lf 136354475212896))) (node (node (lf 2751537157) (lf 12148170899) (lf 123709622509781) (lf 3260709)) (node (lf 1252047976952643590) (lf 174826577149998) (lf 9371954918371161194702) (lf 3178861)) (node (lf 811043) (lf 14430036103) (lf 2056427) (lf 139650057355316)) (node (lf 10994736881380318609442) (lf 14966972559) (lf 141303956054201) (lf 10994736881380318609442)))) (node (node (node (lf 286727) (lf 15906218125) (lf 15101206673) (lf 8188035132)) (node (lf 13892968591) (lf 12819308695) (lf 14698569883) (lf 3277107)) (node (lf 1794203) (lf 141300197728441) (lf 59930162520133) (lf 125353990062096)) (node (lf 125906229436549) (lf 745549) (lf 17114718383) (lf 15435874371))) (node (node (lf 11074084997) (lf 16040452239) (lf 8043744303020015894674) (lf 17249067257)) (node (lf 3025491222364862709779) (lf 1116998273120764072) (lf 14832804045) (lf 3342661)) (node (lf 990895282853200020) (lf 1630403) (lf 1892455) (lf 876579)) (node (lf 127004935774343) (lf 7315529805) (lf 140753461969072) (lf 139652204838996))) (node (node (lf 11208302727) (lf 11879686289) (lf 1761367) (lf 3293443)) (node (lf 46732801122309) (lf 1548349) (lf 140202833862871) (lf 3277139)) (node (lf 1319057) (lf 125907840311429) (lf 66527500755045) (lf 139649252048936)) (node (lf 97318121808009) (lf 7449747535) (lf 1859795) (lf 15772450916))) (node (node (lf 11342520455) (lf 1482805) (lf 136904298930391) (lf 3211559)) (node (lf 1237127) (lf 12953575599) (lf 436900847076114464) (lf 3244399)) (node (lf 29139809902597) (lf 127008023044231) (lf 13429720636300764741676) (lf 14362869846)) (node (lf 1925295) (lf 53331750412305) (lf 136905573990584) (lf 1925295)))) (node (node (node (lf 1597575) (lf 7449485359) (lf 5839167571) (lf 69827243663455)) (node (lf 97316510998665) (lf 104465954128022) (lf 6510321755) (lf 3277117)) (node (lf 14698373275) (lf 7121298999747529801888) (lf 59930162274341) (lf 136349106503696)) (node (lf 1026919682362613892) (lf 1695949) (lf 131407143362735) (lf 1597547))) (node (node (lf 11074183301) (lf 26941055115281) (lf 50583239802900) (lf 141304358772929)) (node (lf 10403111059) (lf 4094124059) (lf 53332690001999) (lf 3342663)) (node (lf 14966595739) (lf 55531042086981) (lf 61029808136231) (lf 98967321215016)) (node (lf 1035923583082487942) (lf 14027432133) (lf 1007667) (lf 14362173526))) (node (node (lf 11208417415) (lf 12953460881) (lf 51682885648406) (lf 3211529)) (node (lf 117110136283283) (lf 106115557187765) (lf 17114603743) (lf 3318163)) (node (lf 15100813457) (lf 56630687948871) (lf 1621353597059760168) (lf 116560312827956)) (node (lf 828759099802157192) (lf 7449862223) (lf 16712114405) (lf 15772467302))) (node (node (lf 756683911430455428) (lf 29140413874196) (lf 16711885013) (lf 3326247)) (node (lf 2214780949) (lf 140200686117039) (lf 9445746397716005191888) (lf 3252619)) (node (lf 55528894275589) (lf 14564335815) (lf 1067481769849749676) (lf 1572971)) (node (lf 4094042157) (lf 1712335) (lf 1007707) (lf 4094042157)))) (node (node (node (lf 1409359877) (lf 11879702695) (lf 5839151123) (lf 69827176415294)) (node (lf 7674566190327676371080) (lf 12953526453) (lf 6510321741) (lf 3277119)) (node (lf 14832328845) (lf 9445602264933327044768) (lf 486445941139210276) (lf 1572899)) (node (lf 56627600613383) (lf 1695939) (lf 16040960209) (lf 17047249022))) (node (node (lf 1105927) (lf 11879702697) (lf 119311307530389) (lf 17248821441)) (node (lf 7748434236364146507923) (lf 12819341499) (lf 69825364418639) (lf 3260747)) (node (lf 999887088542466190) (lf 14295867589) (lf 495453140528185382) (lf 116559507521576)) (node (lf 468400752277372964) (lf 15906480325) (lf 67076786634802) (lf 125359358771296))) (node (node (lf 1122313) (lf 3959840787) (lf 999917878962176150) (lf 3195163)) (node (lf 117110136283269) (lf 12953559221) (lf 140202699579599) (lf 3228003)) (node (lf 15101075617) (lf 14430101703) (lf 1007723) (lf 126455917625396)) (node (lf 876589) (lf 14966972615) (lf 16443547829) (lf 16644923512))) (node (node (lf 13758505101) (lf 6936804533563976614036) (lf 6376104027) (lf 3309867)) (node (lf 2147663892) (lf 17114325179) (lf 9445746397715736690848) (lf 92368640737296)) (node (lf 95119098552453) (lf 14564335753) (lf 61029808201775) (lf 14227767363)) (node (lf 7315365933) (lf 14027448465) (lf 17114816731) (lf 7315365933))))) (node (node (node (node (lf 286725) (lf 11611185293) (lf 123709085556881) (lf 7315628093)) (node (lf 11745239183) (lf 9002857885867424645268) (lf 16846135515) (lf 3326257)) (node (lf 155037179789339) (lf 106115691389105) (lf 15504023779) (lf 116557896908816)) (node (lf 99517413499013) (lf 118761216065672) (lf 16040911055) (lf 15033983072))) (node (node (lf 4630814725) (lf 11745419407) (lf 14698602707) (lf 1153061709118423230)) (node (lf 1812111379) (lf 16711622825) (lf 123709890928845) (lf 3195205)) (node (lf 14832607373) (lf 680003) (lf 1099004218327990436) (lf 15033172003)) (node (lf 127005338443943) (lf 1679437) (lf 140753462198448) (lf 14227955796))) (node (node (lf 4764917767) (lf 11879686313) (lf 9002984002601856041108) (lf 3227907)) (node (lf 3556941829) (lf 12550824091) (lf 140202833862875) (lf 3244369)) (node (lf 1318945) (lf 15369543813) (lf 130857387704486) (lf 11275165736)) (node (lf 101716168335525) (lf 1695823) (lf 2056419) (lf 139653010145376))) (node (node (lf 2751602697) (lf 1532083) (lf 14564384981) (lf 3309861)) (node (lf 1237139) (lf 12953575611) (lf 1843297) (lf 3195245)) (node (lf 1351717) (lf 15503777927) (lf 1941613) (lf 1572931)) (node (lf 1433773) (lf 16040714383) (lf 140754200461528) (lf 1433773)))) (node (node (node (lf 9518817198302440767492) (lf 1433647) (lf 1712273) (lf 67077457805372)) (node (lf 927837190414786694) (lf 12416508055) (lf 9224371956933029675162) (lf 3309875)) (node (lf 14698111123) (lf 141300197728433) (lf 59930162520101) (lf 126453501706256)) (node (lf 810742502202318980) (lf 745551) (lf 16040714415) (lf 15436636262))) (node (node (lf 13221568645) (lf 8781505959783715618958) (lf 1744981) (lf 141304358969537)) (node (lf 10134659219) (lf 1531963) (lf 1826911) (lf 3162439)) (node (lf 990895282853200012) (lf 1728707) (lf 61029942616135) (lf 1925155)) (node (lf 11745419399) (lf 6241755205) (lf 140753327751344) (lf 123159664394326))) (node (node (lf 13355786375) (lf 106114751733905) (lf 52232641470535) (lf 3326211)) (node (lf 10182981059645083369476) (lf 4094124085) (lf 15101321431) (lf 3211615)) (node (lf 1581217) (lf 125908377182341) (lf 57731273498665) (lf 12886376500)) (node (lf 828759099802173604) (lf 6375989319) (lf 1859763) (lf 136354743648356))) (node (node (lf 9731907717) (lf 33538661720085) (lf 16711885015) (lf 3227943)) (node (lf 14429642887) (lf 1581247) (lf 53332622934048) (lf 3285391)) (node (lf 55528894308389) (lf 8486466157489704943750) (lf 15906676941) (lf 15033958496)) (node (lf 128655344124076) (lf 53331750395921) (lf 140754200232120) (lf 128655344124076)))) (node (node (node (lf 1597587) (lf 4228243495) (lf 6107603027) (lf 69827243663423)) (node (lf 114908697043081) (lf 101167016493206) (lf 6241869909) (lf 3309885)) (node (lf 10403094669) (lf 9445602264933595545776) (lf 486445941139456068) (lf 139647641436176)) (node (lf 1026919682631049348) (lf 1679555) (lf 140203773255855) (lf 16643981379))) (node (node (lf 13221666949) (lf 1369121227842879504) (lf 46734747664404) (lf 17249018081)) (node (lf 12013723795) (lf 8254890043) (lf 69825498701911) (lf 3162443)) (node (lf 14966595735) (lf 55531042021381) (lf 495453140528414790) (lf 12886278184)) (node (lf 1384489) (lf 14832771277) (lf 811091) (lf 15772336214))) (node (node (lf 13355901063) (lf 1466419) (lf 47834259308566) (lf 3178765)) (node (lf 12147925125) (lf 12953559227) (lf 140202699612375) (lf 3342687)) (node (lf 15101075617) (lf 56630687883271) (lf 893035) (lf 117659824472116)) (node (lf 385069) (lf 14027448519) (lf 16712114389) (lf 136354877866086))) (node (node (lf 1207006484530044932) (lf 32988905898004) (lf 16711950553) (lf 3162411)) (node (lf 1543675913) (lf 17114341567) (lf 8302034753247350751392) (lf 3187075)) (node (lf 88255274378863047984037892) (lf 14564253833) (lf 1957999) (lf 1925312)) (node (lf 7315267629) (lf 14027448465) (lf 1007675) (lf 7315267629)))) (node (node (node (lf 2483101701) (lf 12819243183) (lf 102157552558725185994768402) (lf 69826371108926)) (node (lf 7674638256168252850316) (lf 12416622761) (lf 6241820749) (lf 3309887)) (node (lf 14832607387) (lf 9445602263833815416992) (lf 130307497681061) (lf 548899)) (node (lf 10846892702916925472774) (lf 1925327) (lf 17248936145) (lf 117661971955796))) (node (node (lf 1543577607) (lf 106114751783057) (lf 121510599237781) (lf 1157564758855778496)) (node (lf 1220629) (lf 12685107379) (lf 12913153249393756520526) (lf 3293515)) (node (lf 999903581619568790) (lf 15369609413) (lf 495452590436827174) (lf 117659019165736)) (node (lf 468396903785332744) (lf 15906611405) (lf 2056437) (lf 126458870415456))) (node (node (lf 1140924423) (lf 11289668610479358230546) (lf 972895731106496662) (lf 3293467)) (node (lf 1237015) (lf 12953559213) (lf 14967038159) (lf 3309923)) (node (lf 303139) (lf 15503843527) (lf 1941739) (lf 12080472116)) (node (lf 385059) (lf 16040714439) (lf 16443416757) (lf 17046683755))) (node (node (lf 13758472325) (lf 9002857885867424759972) (lf 6376087635) (lf 3326251)) (node (lf 1476558856) (lf 1564847) (lf 9445746396616225063072) (lf 98965710602256)) (node (lf 125905692598437) (lf 118761216065732) (lf 69826438094895) (lf 14228676692)) (node (lf 11879686309) (lf 15101206733) (lf 17114816699) (lf 11879686309))))) (node (node (node (node (lf 548869) (lf 15906218149) (lf 14027432081) (lf 8188166236)) (node (lf 13892722831) (lf 12416606375) (lf 14832853147) (lf 3162419)) (node (lf 1269907) (lf 141300197744825) (lf 1053968771944571074) (lf 117657408552976)) (node (lf 125906229502117) (lf 118761216049288) (lf 16040911023) (lf 15301640259))) (node (node (lf 2508919334607006007301) (lf 16040452263) (lf 14430134419) (lf 1153061708313116862)) (node (lf 3422724115) (lf 106115288703145) (lf 15101305045) (lf 3227973)) (node (lf 846764701211852940) (lf 811075) (lf 9003074083391570215076) (lf 15301640227)) (node (lf 11342766215) (lf 5436448837) (lf 130857723101360) (lf 15772319828))) (node (node (lf 4765048839) (lf 106114751766673) (lf 9003002017000365523092) (lf 3252619)) (node (lf 5704425477) (lf 16845856923) (lf 15101321435) (lf 3260753)) (node (lf 6509830161) (lf 125908377247941) (lf 127008761233574) (lf 15771959336)) (node (lf 92919941079177) (lf 5436465223) (lf 2056403) (lf 126459138850916))) (node (node (lf 9740061023700435124228) (lf 1466515) (lf 136903762043093) (lf 3326245)) (node (lf 14429642899) (lf 12953575611) (lf 53332690051105) (lf 3309933)) (node (lf 29140078370853) (lf 127008023109831) (lf 7315693645) (lf 1597632)) (node (lf 1532077) (lf 8781650092566125265038) (lf 140754200461496) (lf 1532077)))) (node (node (node (lf 1106053) (lf 3288719399) (lf 15101206673) (lf 7248511036)) (node (lf 44533509398541) (lf 12819161239) (lf 1810525) (lf 3178813)) (node (lf 14698373275) (lf 141300197695665) (lf 55531981545509) (lf 9664552976)) (node (lf 1026919682631073957) (lf 745539) (lf 140203773452495) (lf 876611))) (node (node (lf 10000375941) (lf 1450033) (lf 51132995510293) (lf 17249067233)) (node (lf 10403094675) (lf 4228358203) (lf 53332690034775) (lf 3211591)) (node (lf 990895282450497676) (lf 1859779) (lf 61029808365639) (lf 16643981347)) (node (lf 15503581351) (lf 7315497029) (lf 1007715) (lf 125358687682646))) (node (node (lf 11208351879) (lf 12953460905) (lf 52232641372183) (lf 3350935)) (node (lf 12147925139) (lf 4094074925) (lf 140202833862863) (lf 3277151)) (node (lf 1843361) (lf 8412670172895966150788) (lf 66527500754985) (lf 12080144436)) (node (lf 828755251310133384) (lf 7449731143) (lf 1728691) (lf 139653278580836))) (node (node (lf 11342520453) (lf 32988906012708) (lf 15101272277) (lf 3260711)) (node (lf 1761431) (lf 17114341567) (lf 53332622835744) (lf 3309935)) (node (lf 55528088969221) (lf 14564253893) (lf 15906676909) (lf 15302393956)) (node (lf 1417261) (lf 1513254010252525584) (lf 2056315) (lf 1417261)))) (node (node (node (lf 106662426886276) (lf 7449468967) (lf 5704933395) (lf 69827176546398)) (node (lf 114910844559501) (lf 104465954029718) (lf 53332555767885) (lf 3211583)) (node (lf 14832328853) (lf 9445602264933595545760) (lf 486445941139456036) (lf 11274616867)) (node (lf 1368103) (lf 1794253) (lf 9372022478413690945710) (lf 16644595832))) (node (node (lf 13221798021) (lf 106114751783081) (lf 50583239688212) (lf 17249018049)) (node (lf 14161207443) (lf 4228341811) (lf 69825498701903) (lf 3195211)) (node (lf 10403111055) (lf 11953868503918561476612) (lf 495453140528414758) (lf 11274838056)) (node (lf 22542605918217) (lf 15906513101) (lf 811059) (lf 136353804124246))) (node (node (lf 13356032135) (lf 3959857203) (lf 51682885550102) (lf 3178773)) (node (lf 14295408773) (lf 12685107381) (lf 14967070935) (lf 3162467)) (node (lf 12953329809) (lf 12027664488512300269574) (lf 909419) (lf 123157382692916)) (node (lf 368675) (lf 14966989007) (lf 16712114357) (lf 139653412798566))) (node (node (lf 9731940485) (lf 103916265447589) (lf 1117015867454570708) (lf 3195179)) (node (lf 2214780937) (lf 1564859) (lf 9445746397716005191840) (lf 3219847)) (node (lf 88255274414894044026257412) (lf 14564335813) (lf 69826438291535) (lf 16644571256)) (node (lf 4094009381) (lf 15101206735) (lf 8523833435) (lf 4094009381)))) (node (node (node (lf 4630585349) (lf 11879702671) (lf 14430150867) (lf 141304358887615)) (node (lf 7674638256168252850312) (lf 16711622837) (lf 123709890978005) (lf 3326271)) (node (lf 12684894357) (lf 1597507) (lf 1099008066820260036) (lf 1597475)) (node (lf 10847144907794593103878) (lf 1794243) (lf 17248919761) (lf 123159530176596))) (node (node (lf 2617319431) (lf 12953460911) (lf 9003002018649834406084) (lf 3162371)) (node (lf 3556941843) (lf 16845873339) (lf 12913288357932669026382) (lf 3342667)) (node (lf 999903581619568782) (lf 13758931077) (lf 127008828350631) (lf 123156577386536)) (node (lf 468400752277372936) (lf 14832738445) (lf 2007267) (lf 15033262176))) (node (node (lf 2751537159) (lf 1482931) (lf 999917878962077846) (lf 3326241)) (node (lf 5838659603) (lf 12685058221) (lf 17114587351) (lf 3178857)) (node (lf 319523) (lf 13893165191) (lf 1958123) (lf 15772057652)) (node (lf 483375) (lf 13893165199) (lf 2039929) (lf 17047576702))) (node (node (lf 13758734477) (lf 9002857885867424759956) (lf 8255168603) (lf 3178801)) (node (lf 2147663880) (lf 17114325167) (lf 1859683) (lf 12886081552)) (node (lf 99517145063557) (lf 972891882010476680) (lf 13503516619794991923246) (lf 14362001475)) (node (lf 12685025453) (lf 1712333) (lf 16846119099) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8e1a984b308a1 0x9ee13d85c30509 0xa1606a818505be 0x9ea3f2c25f0525) (w 0x186a3f3c0d502fe 0x104c22947e98be2 0x80c10281268fd7 0x181c2d884308fdb)) (q (w 0xba417981ec8fdf 0x1fc62d8861a85d3 0x13440a0805507cd 0x11623f9c21d0442) (w 0x126c27644db89b6 0x148c2df85288feb 0x8ae115808c8a47 0xe8a294c5cd0a89))) (q (q (w 0x114a3fbc4d1098e 0x34400b47f98b72 0x1fee21f8443006a 0x110622485c10881) (w 0x10ca224c5c70885 0x33c09347fd8826 0xd0c22247ff820e 0x19ba401c0db1003)) (q (w 0xbc40f6466f8dda 0x140429a42e785ce 0x2016239876885e3 0x5543bb48078eee) (w 0x1bdc35b48098f86 0x20362ea85e49017 0x162407c30303d9 0xc0414b481186c6)))) (q (q (q (w 0xa4a40ac1a91027 0xd842a348178602 0x206e40b87789033 0x116a40ec36108b9) (w 0xd8c22f481f899a 0x196e37b865a9043 0x1102411c24303d9 0x93c18e48258676)) (q (w 0x19ec36986bc904f 0x7b2414c1e30722 0xa52415c55f0b16 0x93c18a482d834e) (w 0x20c61b18016905f 0xa4a419c17904f5 0x193c33e483585c2 0x69c14b467d83c6))) (q (q (w 0xbd40a0483785da 0x20ee2db85189073 0x20f625184ab0745 0x5a41fc1fd03d9) (w 0xd8c22e47978f2e 0x12ac06884409083 0x99c00b48438676 0x211e0d48548908b)) (q (w 0x7b2424c1a1052d 0xcac41842f985f2 0x212e20984349063 0xa52426c5f70c35) (w 0x16e421a484f8b9e 0x19ee33d81e290a3 0x168a429c3dd0b2d 0x211414a48558776))))) (q (q (q (q (w 0x1232422c1a906ca 0xc6a086c429021a 0x134c41c4857849e 0x93c0e8483982aa) (w 0x1fee41e87fa90b3 0x174241ec16d04e9 0x35c220485b890a 0xe8c00b84ab0676)) (q (w 0x1fee3fd84210846 0xe1a42ec4ab1049 0x1daa42fc3e900b6 0x17c430548618c6e) (w 0x219624484e290c7 0x219e0a0813907b6 0x1742434c3410a49 0x16cc305486b8bfe))) (q (q (w 0x21be25a845090db 0x15fc1c8880b0dd1 0x21ce31585e490e3 0x19e443ac6f30c89) (w 0x21d435c4877801a 0x182243ac391001a 0x1bcc35c48798aca 0x21f62d7851690f7)) (q (w 0xa0243fc2cb0c11 0x104c437488184be 0x22160b685189107 0x2ea326c64f0c99) (w 0x2f421b464f84c6 0x22262b28606910f 0x222e21885b50a29 0x1742446c0cf002d)))) (q (q (q (w 0x5b40dd488f84ca 0x224e13281ec9123 0x16aa052c0a50205 0x324219489586e6) (w 0xf542b883a2912f 0x226619585ab0b4a 0x7b41b985710b45 0x17ec2fe83a30bca)) (q (w 0x188c1ed85630b7a 0x226e19582890c4e 0x8062d582010b45 0x179c2de83010c45) (w 0x226e2a081af1136 0x22762ea84670bc9 0x227e2d182010ae5 0x1792450c5fd03d9))) (q (q (w 0x9ba451c2a3100a 0x116a452c3190596 0xa8c3b448a789ae 0xb9a451c8a30baa) (w 0x22a618e831b05ba 0xb5418b48ab829a 0x90c456c1ed05ce 0x1e9c0d2814d1156)) (q (w 0x1941298704915f 0x22c6117816d0372 0x22c2459c0dd01fd 0x22bc44a873b032e) (w 0x174c3d087690a82 0x17542f685d70ea6 0x181a44ac8a30bce 0x222429048a38be2)))))) (q (q (q (q (q (w 0x22c62d88432915f 0x191632386450019 0x1f3c323c5d3115d 0x10ca457c16502da) (w 0x22de06488b58b72 0x9ca45cc5d30a3d 0x22c406488b7115e 0x6a424c853f0e96)) (q (w 0x22be44a80c91136 0x1eba45bc4991169 0x9cc0b2816d0c8e 0x1ff429f8361116e) (w 0x32445784990be2 0x22d41394647912a 0x22d61768292915f 0x1ff432383610e79))) (q (q (w 0x22540d484990192 0x16ac1db85728c8f 0xcc421b48b78b4a 0x22f6084813c9177) (w 0x22fe1b088830ea9 0x23061a885d70ec6 0x22fa461c2cb0c15 0x19407f48bf86a2)) (q (w 0x179c14f8762918b 0x231c14f88be918f 0x225432388c10bce 0x109443546479136) (w 0x22561d7860690d7 0x22fe0d788930525 0x1d7a460c25f04f9 0x18dc3a648c784be)))) (q (q (q (w 0x232e06484369193 0x230243bc87703c5 0xa7c44048cd830e 0x233e2f786069103) (w 0x181a33cc67903c5 0x181a468c4330b62 0x16bc28a48d38b66 0x1ae635c839091ab)) (q (w 0x7b2169c2d303d9 0x1dd446bc2df05ae 0x236e31587de91b3 0x237621885b10c15) (w 0x136446fc10b0919 0x214413948e18bf6 0x2396101827e91c7 0x2302473c0c904e5))) (q (q (w 0xa7c3f248e9853e 0x23b624b843091d7 0x18fe320863f0019 0xc4a320c1070279) (w 0x235c13f48ef85da 0x9fc019888c91e3 0x97c14f88d711d2 0x3243fe488d835e)) (q (w 0x2322479c49911d3 0x37422b48c98bae 0x23de180862891eb 0x232643088f31191) (w 0x1d8a450c5631141 0xcac31587df111a 0xd4443788c900ae 0x584473488d8826))))) (q (q (q (q (w 0x136431448c982ba 0x1264474888c91f3 0x21861b0864710c2 0xc4a446c4ad09d9) (w 0x99416448e982a2 0x23f6209845491f7 0x17aa47fc2a30ed5 0xd34292490188e6)) (q (w 0x241625a84ec9207 0x1da2483c0c50201 0x191e43086470c6e 0x4aa430c14d0625) (w 0x11cc3fd4909820e 0x1fee2ea80570656 0x9c2485c0790139 0x16e4437490d90da))) (q (q (w 0x2446125809c921f 0x1fee323835d0ff5 0x50a489c34d0881 0x12d43a54143815e) (w 0x99c2e849158e7a 0x41c05d49178846 0xbec314491981a2 0x24760d487349237)) (q (w 0x247e2ea84730bc9 0x1744208886f11b5 0xd443fd85630f6a 0xa1c1b0891f0a7e) (w 0x191c2ea84730bd6 0x14fe085812a850f 0x182a057c0af0275 0x107c22d46478932)))) (q (q (q (w 0xb1c16285d08ff7 0xe4440586cc858b 0x246a46dc4c11017 0x894046491b8bfa) (w 0xb4e16c82d29243 0x1594307492384fe 0x175c14f85e6924b 0x24a623a85ec924f)) (q (w 0x1de2495c4750bc9 0x226c3e289290546 0x133427a489b850e 0x24be1988440925b) (w 0x226c14386350f89 0x145a44dc89b0c56 0x2402498c2730b6e 0xedc2d249018baa))) (q (q (w 0x8fc18d43b78b56 0x24d6042809e9267 0x151a49bc6350bcd 0x130c22c49398a0a) (w 0x109c22e493b884a 0x132c312493d81d2 0xb740f6493f85de 0x134c31242d585aa)) (q (w 0x250e124831c9283 0x206a352c6f70d49 0x64413e481b81ba 0x20a20f3c1e704c2) (w 0xe1a4a2c5770af2 0x14142a249478812 0xa4c11181b29293 0x22b2427c5cf109e))))))) (q (q (q (q (q (q (w 0x22b64548249047e 0x250a4a5c23f05a5 0xff427e494385b2 0x1d443af87f6929b) (w 0xc7412482e68fef 0x132427d494f862e 0x12a427e495187ee 0x255617087e892a7)) (q (w 0xa424abc0850459 0x4241644959835e 0x2576177829092b7 0x150a3fdc4630ff5) (w 0x18cc49f495f8aea 0x2586084812a927f 0x24ca41fc21d107d 0x160c310493385d2))) (q (q (w 0x16fc2e6828092c7 0x1936326800c92cb 0xc7418d82eb05a5 0x25a6042814092cf) (w 0xbe24b5c083013d 0x10242d642f985fe 0x176c0c5828092db 0x25c6113829092df)) (q (w 0x97c3f282230529 0x25d6280853692e7 0x116a472c8e50501 0x8940a049778996) (w 0x14e24bcc2fd052e 0xbbc3f2497b8a02 0x25fe04383e692fb 0xc6a4c0c8a10c45)))) (q (q (q (w 0xa424c1c15505ce 0xcf428f498580a6 0xd444af49878ada 0x26262e4862292bf) (w 0xa5a4c5c5050a85 0x17c430c498d85da 0x18942c588a0931f 0x21ec35349918c4e)) (q (w 0x264243dc3390722 0x203e2c1891b101e 0x252e4b3894b129d 0x22840f682fb0c49) (w 0xc4102819092cf 0x8ae1f2822a9327 0x165a490c04f1241 0xcac1b645978abe))) (q (q (w 0x141e197850686db 0xd3a215c32d0855 0x15742b9434f8652 0x214e2af88528ae7) (w 0x25f2440c5d71101 0x18d4494497d8536 0x15ae2aa856a9253 0x67a0cec15f0339)) (q (w 0x58412e419f82be 0x1076192841c84bb 0xd5a19cc3210671 0xc8c1ac43578646) (w 0x16062ab858086b3 0x15fa19bc321066d 0x1564281457f8aae 0x5d60ae81748a07))))) (q (q (q (q (w 0x20da0bbc15d02ed 0x1764434483781d6 0x240e2ec890290d3 0x211244cc1e91131) (w 0x155c4a248458656 0x87e10f87f2928b 0x32325c64b0019 0x192400646438c86)) (q (w 0x192633a81e2801b 0x9720f1c67703c5 0x1a2c12e46758d12 0x1a26346825c8cef) (w 0xe4212ec68704b9 0x1adc1c846878d6a 0x1a3635d83908d17 0xe4235ac6bd0721))) (q (q (w 0x1b2c20e43918d7e 0x1ade36d8502883b 0x140a35dc6d90a05 0x1b5c28146bd8dba) (w 0x19a637a86688a07 0x1922356c6f50d59 0x1bd412e46498dea 0x1a1e37a868684bb)) (q (w 0x1b92281c6f50a05 0x1bdc32146bf8dee 0x78e37b81e28c87 0x1aea345c6f70d15) (w 0x1bcc33646bb8dee 0x1a9e37986a68cdb 0x19d2358c6f30d61 0x1bcc35b46758de6)))) (q (q (q (w 0x198e37686628d6f 0x32363c6ed0d8d 0x1bb4346400d8dda 0x1976369865c8d1b) (w 0x1b22354c6d30d51 0x1b4c36846c98da6 0x192e369864a8d97 0x1a7a35ac6d30d69)) (q (w 0x1a84333469f8d42 0x19ce35086728ccf 0x1a1232fc6a10cbd 0xe6c00b46858d42) (w 0xcb619680168737 0x5a194c329002d 0x1e4c00b46a18e3e 0xc7e18f80168da3))) (q (q (w 0x5a195c32b002d 0xe5400b432f865e 0xe7e1cf8016872b 0x5a369c739002d) (w 0x1df400b46d78f12 0x1b6e3b380168db3 0x5a36ec79b002d 0x1e3400b46e58f02)) (q (w 0x1bce3c280168ddb 0x5a37ac751002d 0x541d140178e06 0x4600883a2802b) (w 0x20da009c0130745 0x58c35e43a38542 0x140e0b185028d7b 0x1ada35dc1630d75)))))) (q (q (q (q (q (w 0x22fc14b46b782c6 0x1c0e0b689308def 0x9ba38fc16d0a35 0x21da39cc16d1076) (w 0x5ac3a8c25904ae 0x1e5a3b3c27504e2 0x1f6c0088013002a 0x10241a283868efb)) (q (w 0x1e160d485468f03 0x15123c4c2f90525 0x14142c1878d8352 0x9f6019827c8f27) (w 0x4c20f3c1e704c2 0x181a3cdc27b1326 0x21d23f9c5170b5e 0x9c241bc417082a))) (q (q (w 0x66c43b483b90a2 0x79c13f48778332 0x8f40f641e784c2 0x16c0504247848e) (w 0x6d40b289930382 0x2136258884c917f 0x6ea498c26112b5 0x2ea4cac15f02ba)) (q (w 0x98c4cbc42701ce 0x19624ccc0cf020e 0x22d24cdc0e3001a 0x267612f829b01de) (w 0x10d24cfc50b0b75 0x51447749a1817a 0x124425884ec9347 0x269e28785ba934b)))) (q (q (q (w 0x13b24d4c29b1181 0x59414149ab891e 0xca24d6c25f017a 0x98e131845b01da) (w 0xa0c45f81fd0321 0xd0c27684ad04c6 0x6d42218445091e 0x1bfa131c465083e)) (q (w 0x119422149af8296 0x36c18f49b181b2 0xd6c26d49b381a6 0x4c00a86da89b7) (w 0x4c36e49b58022 0x2824dbc7df0022 0x25aa4dcc07700da 0x20c408496b80d2))) (q (q (w 0xbd418c481180d2 0x26f614d83129377 0x444dfc3f50141 0xa4a4e0c07700da) (w 0x26743b749c38536 0x268e14d89a2938b 0x9a4e3c2ed1379 0x5bc03180c7066a)) (q (w 0x58c28b8726804f 0x59446049c982ba 0xc9c3c385190536 0x3c436e49cb8642) (w 0x20860768820939b 0x18224e7c49909e1 0xb424e8c5550ab6 0xad432489d38d1e))))) (q (q (q (q (w 0x26409b8126856b 0x6160c2803893ab 0x183c303855b0569 0x275e2ad8606856b) (w 0x276620f85dd1361 0x218c30585f311b5 0x19ec157861893b7 0x21024eec6b511b6)) (q (w 0x17d430549df81da 0x26e44b5879693c3 0x200e2ee880293c7 0x279607380ed0f2d) (w 0x279e10882130c31 0x27a619283210861 0x84610882130c39 0xa0a4f5c14d138d))) (q (q (w 0x10c0de49ed84be 0x26ea4f7c05f01fe 0x27ce31889f1829a 0x26ea4fac1650379) (w 0x192433f49bb8c62 0x1a1c36049f7846a 0xd8422c49f987de 0xcdc32686aa93f7)) (q (w 0x9fa4fec3210046 0x3324ffc25f0536 0x27fa500c63f0cae 0x119422d4a03817a) (w 0xbf44ab4a05883e 0x281e2ac851692af 0xe42504c0ef1409 0x15542b382350d0a)))) (q (q (q (w 0x12dc30389e703e6 0x1a162f888630962 0x26f617682db1379 0x10344dc80830db5) (w 0x3bc18089990282 0x5144de86ff0ef2 0xac42dd4a0b828e 0x1e3c19389f7141b)) (q (w 0x279c0f983250e3a 0x1a162f888630d0a 0x282a3c7c55513ad 0x12b411781470d0a) (w 0xf243c789f893af 0x181c2b384b109e2 0x14e42bf4a0f8be2 0x10c02289dd0a1a))) (q (q (w 0x304071800b13de 0x283c032810101fe 0x196443181f313ce 0x27a435a86ef0d1a) (w 0x17c430385670962 0x27763c784f10792 0x196407180010199 0x28c343868d0cae)) (q (w 0x1d942ee89ca819b 0x40407f80cd0ef6 0x1e3c135868500ca 0xb2c25884f10792) (w 0x17c4303856710c6 0x5740de40cd93ba 0x159c1f740e382be 0x1a0c2fa86c90c0e)))))))) (q (q (q (q (q (q (q (w 0x195e3c7823513ee 0x7cc30746598792 0xfba4e5c5690d0b 0x276c16886930d8e) (w 0x13c41e4878f0d8f 0xccc44549dd93d2 0x77c4ee4a0f8ace 0x283c27889cb0cb2)) (q (w 0x1a0c36483ee8cb3 0x272c32c81dd046a 0x196650784f10792 0x10c428989ef1335) (w 0x30446d82b5082a 0x40407f80e3004e 0x1964032808f0462 0x272c3c789e9141e))) (q (q (w 0x195a013c4f10792 0x23e27883c91396 0xf243c7826b0d8d 0x19660a889ba8caf) (w 0x1d94380879905a6 0x195e27886570f22 0x159c1d388d50c0d 0x8340ef86568d8f)) (q (w 0x1b1c4e5822f011e 0x1a0a047c9d709e2 0x146411a83370d52 0x140ae816303ba) (w 0x13c436389cb011e 0x14342dd408f93ae 0x28144f987aa8a1b 0x1a0e50287688caf)))) (q (q (q (w 0x17d430582cb0cad 0x276a32bc0dd095a 0x1a3c260838f05a2 0x195c33d86490d96) (w 0x374341878f04d6 0x19411880ff01c6 0x33401386c7011e 0x12b44eb84f10792)) (q (w 0x9e4e5822f04d6 0xabc4fb899d0e35 0x23e43187e90422 0x26f4108c4df0ef1) (w 0x51c04781451416 0x1e3c4e5802709da 0x11429c4027845e 0x84c1078974811f))) (q (q (w 0x18c06381008983 0x1a0e28085168caf 0x10cc21b8333106d 0xf4c29a470193d2) (w 0xcda46dc3cd11ab 0x10c047499b8d56 0x272e2c185aa811f 0x8d24ebc5010a29)) (q (w 0xe2c1f749dd8d02 0xbbc18a49ef871a 0xeb41d8851a9417 0x284e03c81ec9423) (w 0x97c50ac0ef0531 0x156c2ab8616942f 0x286e4ec87689433 0xa6c50ec2db04f5))))) (q (q (q (q (w 0x28861d88514943f 0x169a511c5830c4d 0xd842a14a25881a 0x23a514c583144f) (w 0x10341c04a2b8a02 0x13bc1e58616945b 0x15545034a2f896e 0x15a40f98608940f)) (q (w 0x26c620f89b09463 0x270a286c6010a19 0x28c50049c384be 0x28d64ce8a1a9467) (w 0x21f62b4887d1461 0x28c624784991469 0x11944014027804e 0x107c07880e90dae))) (q (q (w 0x28de01081bc9007 0x28e606080a90865 0x4400a80130dad 0x1a160fa86849477) (w 0x18a2013c0271389 0x18c0e04a3d8b06 0x119440e4a3f82de 0x10c5194a41883e)) (q (w 0x26540df80ff0202 0x290e2c185489467 0x29164cc80830db1 0x2912523c6310631) (w 0x1034129809f1372 0x4044d681c0948b 0xbac1728a12935b 0x4c2509c3130142)))) (q (q (q (w 0x8fc0f64a49829a 0x291652287049497 0x17745224a4d9362 0x111a522c05b149a) (w 0x293e20f8a4d81b2 0x29124dac7751369 0x28cc032870502ae 0x29163bd826b147e)) (q (w 0x26c650d80271362 0x2912528c6310c49 0x9c50d89b10bba 0x30432286c49363) (w 0x17c032870107de 0xb2c4ed4a1b93d2 0xeac44549ad935a 0x144c303488b874e))) (q (q (w 0x20dc35c843108fe 0x6fc51c80430c8a 0x1e3c50d80ff0382 0x10e1e489e90cae) (w 0x265427884ed1116 0x26c4445ca31004e 0xc6403c82e89363 0x1b6c06e88109437)) (q (w 0x266405e80d501fa 0x291612585a89473 0xc042cb81ed0c7a 0x67c50b852b05fa) (w 0xb440cb82ad03be 0x144c348866b0376 0x1914321856503f6 0x16c420b86070c16)))))) (q (q (q (q (q (w 0x1c042198437078a 0x1d94135805f01f2 0x28fc3ba87730e36 0x1b6c0778810855b) (w 0x1a464cc813100ee 0xb2c46e85130c1d 0x6fc0cb8a390d22 0x139420682ad0382)) (q (w 0x1a460a386ff028a 0x1a42380c2530e29 0x9c4d88a35133a 0xb2c13146919462) (w 0x17744ed814b01b2 0x9c3b487650dfe 0xf24363878f07d2 0x19451884f109da))) (q (q (w 0x1d942ee89ac84c7 0x13b41e4878f0ed2 0x9c13184f10d8e 0x156428a42639462) (w 0x17e430c45158aaa 0x222c4ce82629023 0x5941dc803884c7 0x6ec36d89b500b6)) (q (w 0x121c08b811b037e 0x4f40cb804f010e 0x3bc1808a170282 0x51410887791332) (w 0x22fa08bc1470dfe 0x5044f682f7107e 0x137404383fb0596 0x128c25589b510c6)))) (q (q (q (w 0x3bc3ba85dd01b2 0x7b42ba8a449117 0xb8417b82fd0c32 0x6fc2b28197142e) (w 0x17c4156863d0c0e 0x1da420686110eea 0x1bfc0a284e51116 0x28c40138117028e)) (q (w 0x272013c2630d22 0x9a08bc08707f6 0x541954027933a 0xab6013876e84c7) (w 0xfee1d383ab0fdd 0x5344c882490631 0xb6c348c63105ea 0x126427684ad1117))) (q (q (w 0x1e84401897c917f 0x1b9c2b54803917e 0xfec0fd88bf8d6a 0x126427888630c0e) (w 0x22fa46ec5f1134a 0x181c25881fb0756 0x123c27884ed10c6 0x28bc46e87a113b2)) (q (w 0x1f3c3c387c90be2 0x1bc42bf48039006 0x26e44b586d691bb 0x1c2c4cc8253081a) (w 0xab44018145028e 0xba43114027804e 0x9c2a889c4855b 0x200e2f9860a804f))))) (q (q (q (q (w 0x15124d6c5830a89 0x1daa4d8c587035e 0x8bc4f949c5804e 0x55c50d813093b7) (w 0x28cc032870704a6 0xb6c06c89db147e 0x9ac24784990f3a 0x18c42a8877f0f6a)) (q (w 0x286e16d89f2942f 0x94c3834a31845e 0x9ac5198a1b00ca 0x1dfc2a8842d147e) (w 0x10e021879c9437 0x13c43638a311436 0x285c2a8872309da 0x4c3724a178f5e))) (q (q (w 0x286e3da80150022 0xb6c518c0d913fd 0x12643ce8a338bba 0x17741658a30946b) (w 0x218c06686c70086 0x1c8c51a84ed09e2 0x15444e28a170f72 0x268a021c0270f5e)) (q (w 0x51c383825305b6 0x9e01380430ed6 0x1dda021c14b13c5 0x171431440cd804e) (w 0x271620a84309347 0x278e31882e91321 0x92411f82e91301 0x140428c49818c62)))) (q (q (q (w 0x28c61d58606942f 0xc6251ac8b308c1 0x1eda51cc25302a2 0x9e0668027133a) (w 0x160c4c08583076d 0x107c4fd40cd8c62 0xd841c249fb88ca 0xfcc1ff877c948b)) (q (w 0x79e15f81e694a7 0x150a52ac5870a91 0x1ad252bc6210b8a 0x1ae252cc4b70962) (w 0x152252dc4b70962 0x26da52ec58506ba 0x1eaa4dbc7df002a 0x119c2214a5f89be))) (q (q (w 0x22cc22e4467883e 0x298624c84ec9167 0x13c2531c0ef102d 0x92452543ed87da) (w 0x11842e585469497 0x299e129871094cb 0x98e1ad836304c5 0x1162534c0d30655)) (q (w 0x9a535c35b09ba 0x8bc4dc4a6d853e 0x29c625684ee94df 0x29ce034840d0709) (w 0xdf2283c5610a0d 0xdf2016c385005a 0x34c222434f869e 0x9f613e827e94eb))))))) (q (q (q (q (q (q (w 0x11b42eb8a6d0bd5 0x109c1964a6d804e 0x29e62f8861694ef 0x188a53dc25f14c5) (w 0x90445081ed05f6 0x21404e4a7d8496 0xc0c3114a7f8482 0xbf44ac4a818b16)) (q (w 0x23c606c88f09507 0x16aa536ca6d0ed5 0x249c0134a7d94fa 0x9e0138a6d0c6e) (w 0x13ba536c5110861 0x11c1ab48db91b6 0xce435486e6950b 0x7ec0118a878ad6))) (q (q (w 0x14444e24a898866 0x159c19987ee9517 0xf2c1e385348fdf 0xa4246dc8db151b) (w 0x135422c4a8f8342 0x2a4e07386d69523 0x2a5619a80c7086d 0x16bc31485750a6d)) (q (w 0x151254bc60b0bde 0x226e30885431136 0x2a6626883f109f5 0x114254dc3db06d9) (w 0x160c4c04a9d895a 0x2a862b685ac953f 0x2a8e00a80110da5 0x15c11385410365)))) (q (q (q (w 0x250c1748316844f 0x24961658924954b 0xce24b2c9650a49 0x282553c63f0d46) (w 0x10842234aa980f2 0x15bc0c385209557 0x2abe0c8827a955b 0x2ac62a182870a89)) (q (w 0x179a559c5050a41 0x8a44b84ab58c56 0x39407586d292e3 0x2ae606786d2956f) (w 0x261612f898511d5 0x179a55dc0530365 0xd841be4abd8ba6 0x107c21f4abf88da))) (q (q (w 0x2b0e23685ea9583 0xc5c313822105a9 0x2b16455814d05ea 0x10fa563c23f0629) (w 0x6ca564c46f0682 0x13c0a04acb8436 0xb7c4664acd852e 0x25be06a896e919b)) (q (w 0x13ea55cc0d51571 0x2b462348acf8812 0x11f623d847d0865 0x1e0c31d815b1295) (w 0x10c414d87910932 0x10d2569c321064a 0xc841928ad58192 0x2b5c569874e95af))))) (q (q (q (q (w 0xc5c160883e95a7 0x1334568483f863a 0x16ea56cc63b02b6 0xd42214adb8be2) (w 0x27a201ac5d5087e 0x18d42794add8932 0x2b862c5862695bf 0x13ce204846909e5)) (q (w 0x2b8e06b83430881 0x13d2207c40f09f1 0xd742a14ae58812 0x2ba62a8851895cf) (w 0x2bae192832310dd 0x2bb6192832308a9 0x2bbe2c484cf0c4d 0xc9c190816d15d1))) (q (q (w 0x2bc6103818c95d3 0x1dfa579c63b09f1 0x20fc13d4af588aa 0x604153827a907f) (w 0x2be61a0844495ef 0x2bee2c484e10c4d 0x1dea1a7c02d069d 0xf6c22e4afd95ae)) (q (w 0x11ac40f4aff88b6 0x2c065758782903f 0xee622183b90889 0x13e2581c5750a69) (w 0xfdc0094b0582b6 0xda422f4b078806 0x2c2e31a85e49613 0x160c44d4b0d88d6)))) (q (q (q (w 0x2c3e1a0851e9137 0x2be2588c2510b55 0x2b4c3bd4af98bb2 0x2c561f983869627) (w 0x2be258bc3e909d1 0xff427a4b19817a 0x2b462658ad09637 0x13e257bc2db15ed)) (q (w 0x1940804b1d8812 0x2c862118442963f 0x189a591c4d109e9 0x1522592c3d707b2) (w 0x53c27a4b2786c2 0x2cae250848c9653 0x2cb6203807b0141 0x13c2597c5050a3d))) (q (q (w 0xdf242fc10110be 0x2cc61ad83f30682 0x2c5a599c1650a45 0x2c5e4fd8a45095a) (w 0x2b0259ac4990861 0x10944534ac18682 0x2cde212845a914f 0x172c2928af10a3d)) (q (w 0x15bc2914af18b82 0x16ec12a82989673 0x2cf610b85809677 0x1e6406e81971025) (w 0xc8c437845512f6 0x1cda59fc54b064a 0x152c2a8878b0352 0x2d0e0d482949683)))))) (q (q (q (q (q (w 0xa021d9c3b30b4d 0x67a5a2c25f0bb6 0x8140c6466d8cda 0x15d40cb853c968f) (w 0x17142e686290532 0x14825a4c3270646 0xc0414c4b4b8ade 0xa740c08b44969b)) (q (w 0x14145a4878a969f 0x147c10389e29693 0xd042ec879110d2 0x12b43cc82ed1692) (w 0x1154228886f01ba 0x1194237877f0f06 0x2c4c3b283250646 0xc8428c4b138eca))) (q (q (w 0xbac4914b49864e 0x216403582911366 0x1e442a88b410e6e 0x248e14d85dd04be) (w 0xa5c06e80f115e9 0xb4c4d982eb035a 0x2d240b288c10502 0x97c2ee829b1246)) (q (w 0x1e1c19287910646 0x1e620d6cad30ef6 0x21bc3c580dd102a 0x1dfc3c18b3f08aa) (w 0x1cdc150846508de 0x1dec0d6874f15d2 0x1d94589878715a6 0xdfa0d6c3250646)))) (q (q (q (w 0x5436c478b80da 0x1e463d380130022 0x235c17dc2fb1261 0x92c12081ed1142) (w 0x116c1b58a76902b 0x8dc411492388be 0xf74026836c9047 0xe42498c37d070e)) (q (w 0x20321d8c3b108f6 0xdc0c6447188e2 0x14e410b819c901b 0x14143c249b38a6a) (w 0xfd61fa897e94ef 0xec2057c0ad015d 0x9c430480210c9a 0x9c24bfc26f0c16))) (q (q (w 0x176456047518ea2 0x2a462128a909583 0x183a57ac2cf0c15 0x2c4e167826f03f2) (w 0x1faa59fc62b0e61 0x2b0c3914b41896a 0xbb438d4b498bae 0x1c845a080dd11d6)) (q (w 0x2d2614f8b491202 0x2d4613f80ad0d41 0x1a825a9c0eb0d41 0x2b40758b5581aa) (w 0x2cfe5a48b3e96af 0x24de14f85d7126d 0x24dc3928b3f124d 0x2cfe0778722926f))))) (q (q (q (q (w 0x235a547c2eb151d 0x123c4314b498e5a 0x20b6078882c96b3 0xc5213ec27d16a1) (w 0x33c5aa4b518c62 0xa7412f8295034e 0x5fc01481ce96b7 0x2b414e828f16a6)) (q (w 0xa440298b54851f 0x97c5ad80ad051e 0x51c277428f853a 0x2d6e17e829696ab) (w 0x1774390841315b5 0x2d4a5aec16302c2 0x68417e829701ca 0x9fc140817f1692))) (q (q (w 0xa3c14e825f16ba 0x2d4e46b827a9693 0x6843508b5f82fe 0xc0414880e501d6) (w 0x1cb45a48731102e 0x2d26147829d04be 0x874350817f0399 0x6844b9829101d2)) (q (w 0x2d8612f829d105a 0x2d7a5b1cb49167d 0xa745b0828f0e5a 0x2d4a5afcb490e46) (w 0x2ec16081ed02f2 0x1f945af86a1084e 0x1c8c4168b6116c6 0xa7412f872d1692)))) (q (q (q (w 0x12b4229428f851e 0x2cfc4b94b498c52 0x25260d7894896a7 0x97c13f82db0e35) (w 0x1cc42098b4896bf 0x16f42ee8b5d0e42 0x97c4b8822316be 0x2d265a9897301ba)) (q (w 0x1be45a4897112ad 0x26540de822f00ca 0x1c5c12f815d02be 0x25243934b49851e) (w 0x2d242a785510e52 0x24dc397825f12e2 0x25ca4b8c28f0e2e 0x24e24b8c97116ae))) (q (q (w 0x1ac43754b4986c2 0x14dc1e7858106ae 0x2c0af86110a72 0x1cbc2a781dd02c6) (w 0x2d4e1478717126e 0x1ca25abc4690c79 0xa6c38d4b5396a6 0x3bc230497192e2)) (q (w 0x185c20884ad16bf 0x1cc42ba85f10b76 0x5841b08a290a86 0x1544393850502c6) (w 0x22225b0c54f0e52 0x2b245b1c51f091e 0x12d439087250682 0x16ec30b84110826))))))))) (q (q (q (q (q (q (q (q (w 0x15d42c187310be2 0x2b26282816302c2 0x1a840f685ff0029 0x147c0c581870ada) (w 0x104c390834110d2 0x1cb40b085ef0b76 0x6c42ed897102c6 0x14142a1835d0a8a)) (q (w 0x153c39485510e4e 0xa3c38b89370e5e 0x12b447b873096cb 0x10442dd84510be2) (w 0x150c1a88b650ba2 0x14140b181611592 0x2d84391854f0e52 0x1c5c2a887270bb6))) (q (q (w 0x97c49b872f051e 0x14dc2ba8a2491ef 0x2d42512c16302be 0x23dc4ca822f05de) (w 0xb4c14d828f0e2e 0x9f2564c9710e5a 0xa6c12f8b5d01d6 0x1cc44b8872d05a6)) (q (w 0x1c9a564c71b1592 0xe1c19883410a32 0x574209872108de 0x5842058adb02c6) (w 0xb844744b5182c6 0x1be44ca822f0c36 0x5740af81bd00ca 0xa6c147871711ee)))) (q (q (q (w 0x1cc44b8872d05a6 0x1c9425a85f112fa 0x1c6c4be873116a2 0x19437c805b1592) (w 0x23dc0ae815f037a 0x28a2474c28f0e2e 0x1cc45a98ac98a0a 0x272447487230be2)) (q (w 0x9f25a8c8f70aca 0x7b417289c301e2 0x13d4261826284fb 0x11a40ac8781070a) (w 0x276439084990e4a 0x27242b68607091e 0x1cb42b28b51081a 0x6f403286f900b6))) (q (q (w 0x1c5c47b815d02be 0x1e064748723051e 0x14145228a2916ad 0x276429b872893b3) (w 0x10342d685a70aea 0x2766117816302be 0xb4c4d4818704f9 0x1cb42ed89d90536)) (q (w 0x23dc4b8893704be 0x102c234838684fb 0x9c28c87250662 0x1c8c3c0827d0e4e) (w 0x16c03286f911d2 0x5740af8995037a 0x23dc147871702c6 0xd844bd872884fb))))) (q (q (q (q (w 0xa3e1c2815f06a2 0x4400980150d41 0xd8429c87288f03 0x119457c48e986a2) (w 0x141451348f7883e 0x1076346841c926f 0x25c62f884b50c2d 0x18224d4c4990ff9)) (q (w 0x69452a49d98ad6 0x22360a2888c834b 0x2a944a1893305a5 0x145c2b383369267) (w 0x58c0ae80050a32 0x250e1778856800b 0x18dc396814d1159 0x10345094a458e36))) (q (q (w 0x16c03286f902ae 0x57c4ca81bd045e 0x14e2509c15d0e5a 0x14142748729089a) (w 0x15942b5851f0756 0x11bc24787250c0e 0x17641a08af9088e 0x1a9435f80050e4e)) (q (w 0x104439081d702be 0x9cc05e81630b76 0x9f438c815d02c2 0x1be40a384ec8d4b) (w 0x1ca429c8a25089a 0x181c2b2851f0a0a 0x111c237848f0e4a 0x57c2ec834115f2)))) (q (q (q (w 0x1e02512c41102c6 0x1e0639684ab0946 0xf1c52ac0f308ad 0x1c9425984e909da) (w 0xf143c0844108de 0x181419886a30d0e 0x272428c8567000a 0x1c5c1278a250e4e)) (q (w 0x1064395871d1426 0x2f438d81630b76 0x584139826f0596 0x1c8413e871902ba) (w 0x1e141ba88588e3b 0x154439487170352 0x16fc2ec87270a96 0x110a395c4470882))) (q (q (w 0xdc41bc87850b7e 0x1ca438b81a910b2 0xd04393854b0aa2 0x6a452e43718e56) (w 0x152c2a887290e2e 0x15d44b8873086f3 0x93c2d685a70c62 0x1414394854f0e2e)) (q (w 0x1c9c2ec83410a3e 0xfcc303856506f2 0x123c25387810e4a 0x16ec208871d06e2) (w 0x9cc05e871b02c6 0x9f438c815d02c2 0xdc63908a450e5e 0xde62ec8341088d)))))) (q (q (q (q (q (w 0xd041bc850516c5 0x154439487270bb2 0x1a944ee471d8a9e 0x1944ca81dd03ae) (w 0x9cc05e871d037a 0x16ec20882a30e5e 0x5840b1827d0e32 0x1c5c0ae815f0e42)) (q (w 0x75e38d83710542 0x93c13782cb13e5 0x9f438c815d02c2 0x77638d85f10e62) (w 0x1754239862d0bc9 0x15bc31882ac86e3 0x17641a085050a3e 0x154439487270b06))) (q (q (w 0x1c6c1b8872f0a9e 0x17bc39681dd0e2e 0x291a0eec5f10e62 0x19437c82ad82ae) (w 0x1c5c4ca81bd045e 0x5740af82ef0542 0x5740b0826f0596 0x17c4398827d0e32)) (q (w 0x1c840eb871b03ba 0x114c2568a5086e3 0x208c18946a585de 0x38c132814d0e2e) (w 0x1a9406e80f50526 0x9cc13782cb05de 0x1c640ae872d02c2 0x1cc42d885ef04fa)))) (q (q (q (w 0x75c38d81dd0be2 0x21ca0ebc3710e42 0x99414841dd88e6 0x9f4464871886e3) (w 0x10ca0ebc1d70d4b 0x584139472b8932 0x1e0613e871902ba 0x24ba4cac5c7088d)) (q (w 0x8e449a492f817a 0x102423784fc8473 0x284e150871693bb 0x21ba4eec15513b9) (w 0x289651783c70b62 0x17b2523c26512b5 0xa8c5224a5188da 0x12644864a458e36))) (q (q (w 0xf661ec8596954b 0xc725a8c8c90e41 0x2d4e38d824f0542 0x1c8c57c828f0e4d) (w 0x1be4206846503ae 0x1c74071805b00ca 0x16ec20881d70e46 0x17c4522872f02c6)) (q (w 0x1c64464872102c2 0x5345a9428f84fa 0xb2c38d828f0e2e 0x9f438c815d04de) (w 0xa3e3c080bd02c2 0x5842fe8a4b1149 0x9f438c815d0e5a 0xa3c398871b05de))))) (q (q (q (q (w 0x22b42a78a128e3b 0x15d42c187290a6e 0x57c177871d0c46 0x1cc438d81630e5a) (w 0x534522872f051e 0x18c438d428f8e36 0x1c8c2328b508e37 0x1c7613e871903ae)) (q (w 0xf3c1ab86ad0d45 0x152c4ba897b000a 0x1cbc0eb800b02be 0x1bc3504005948a) (w 0x29040d480e910b2 0x277c39380050e52 0x107c150871d15f2 0x3240eb87230e42))) (q (q (w 0x9f438c8781017a 0x116c266863c8017 0x107c308871d051e 0x1c8c52286a50e42) (w 0x75c39180ef03ae 0x75c59f400b8016 0x1cc438d828e86af 0xd5c40e400b8016)) (q (w 0x75c391854f0e52 0x1c5c38e8a450e5e 0x102c4dc428f8016 0x3a437c86a102b2) (w 0x75c391806501e2 0x57c0dd822f01c6 0x5660ae800b0e2e 0x58c0af88e908b9)))) (q (q (q (w 0x56438e81d70e46 0x1a943904159851e 0x75c3918159083e 0x181458b872882b3) (w 0x2be439389c9000a 0x2f43528721083e 0x38c137827300b6 0x75c391815d02c2)) (q (w 0x1c6400587170e3a 0x160ac872504fa 0x1c843c0841f1631 0x142a887270d4a) (w 0x1cbc38e800b0e2e 0x160eb8723148a 0x1ada005c3270d79 0xc9c28140e3864e))) (q (q (w 0x57619386ba82b3 0x26120afc5d508cd 0x11945604161853e 0x75e2ee8a4e82c7) (w 0x25d213ec54b12f5 0x152c515428f8a96 0x119e129865886af 0x2cc2281c5db1199)) (q (w 0x15541d8465988ca 0x1a862a586828763 0x252a352c49d0fdd 0x177447846ad8536) (w 0x1aee31889328d6f 0x21f235ec54d142d 0x119458b46f983e2 0x3361cc80cc8e2f))))))) (q (q (q (q (q (q (w 0x1b1a38cc49d141d 0x12741fd43a98752 0x153c2a887c687f7 0x1d2403587968d8f) (w 0x124424b83908e37 0x1c762808884892f 0x17c0de47218a96 0x1455347238336)) (q (w 0x1b2636486e68e4b 0x27f2393c7cb1475 0x1408080ff0146 0x1cb606f84528e53) (w 0x129c397c15b09f9 0x1cc631d840908de 0x21d23c0c5510e95 0x1fac22880df06a6))) (q (q (w 0x1b3425f47c7800a 0x36c53447ef8d16 0xdbe1b7844281b7 0x10c206dc0db088e) (w 0x19343928391092a 0x22542184875800a 0x7c40bb487d893a 0x4400a8016910b)) (q (w 0x13e2452c7110026 0xa5a464c4030952 0x13e2466c2ed0542 0x2502474c3f1099e) (w 0x6a44ae48f185ea 0x32438149338542 0x24ee1b0893a9297 0x185a3c5c3430f15)))) (q (q (q (w 0xd624bdc5f70972 0x12ec41449858d66 0x111a4e4c0050972 0x2512507c5bf0b96) (w 0x143b34945800a 0x21de00288768ecf 0x3231fc0050c7d 0x14321400d800a)) (q (w 0x20de00288368c87 0x1912326c0050c99 0x143254645800a 0x19ee002867a8c97) (w 0x19e233ec0050cf9 0x143244679800a 0x78e00281e28c93 0x20a215ac0050569))) (q (q (w 0x144fb4829800a 0x28060028a0093ef 0x1d424fec00513f9 0x144bf4751800a) (w 0x207e077881e800b 0x1e324bfc64b0cf5 0x5b439e478d8a0a 0x7f42d34a138f5e)) (q (w 0x18fc3284a2b840e 0x4c379465180ce 0x28ee3e080150022 0x4c2522c64d0721) (w 0x9ca097c12f0266 0xac0e6413382da 0x6242914a4f83a2 0x230614e88c094d3))))) (q (q (q (q (w 0x2a9e25984af0d71 0x224a560c2130afd 0x1e2614b87890342 0xb22449c2f90c51) (w 0x1d1a58bc5c50b9a 0x5b44574b19849e 0x2cfe2a88b189663 0x15742af84090b45)) (q (w 0x15742ec8b0e96a3 0x12d43f44b0f8ac2 0x147c127880c96a7 0x15740f485d90a42) (w 0x2d5e59f87cb0ac2 0x2d7635c86b106b1 0x299a58cc54f1631 0xddc2f64a6780ca))) (q (q (w 0x14842d1880d0552 0x7a431b85d31172 0xaa62b0855d0abe 0xdde24c814709e1) (w 0x2d445878a3b0f4e 0x15742af85a307d2 0xe841ce8253114a 0x280c21b48b98732)) (q (w 0x20341a087a70932 0x28ec28f85210662 0x7a445c863b061a 0xe841ce85610aba) (w 0xddc51d41e98732 0x157c2d18b5107d2 0x15741d0839d0732 0xdde0cb8290861b)))) (q (q (q (w 0x59413688bb0a45 0x126443183770376 0x18c41878a3b0fbe 0x1d7c3d3830d0c76) (w 0x7a42e185db0bb2 0x229415487db1632 0xe741cc822f04a6 0x1d1c176855d0742)) (q (w 0xaa62e98ac283d3 0x188a0f4c1e90f95 0x18c42b1855f05da 0xdde05f89fc861b) (w 0x1d7a3e5ca670e8d 0x1f2c0e0816d0536 0x7a43a3854d045e 0xa4455d82929173))) (q (q (w 0x270c55d82909177 0xbb40f58a0384be 0x1f2c0e041eb8a56 0x7a40b6854d045e) (w 0x22e40f5875f0e8e 0xa8c2f641e9849e 0x5b4463829083d7 0x1f2e0df81c1032e)) (q (w 0x7ae31c847503d5 0x15842af8ab10f82 0x1c9a31cc1e90fa6 0x2c3c3af8b571122) (w 0x220c06e87a71386 0x6a41a8874708ae 0x8bc2a28543032e 0x1f6c1d0839d0732)))))) (q (q (q (q (q (w 0x188c3ef84b50c72 0x289c3da856305da 0x7a43e9855f0ac2 0xe741d08b511476) (w 0x19344c245638732 0x231e33e88dc9173 0x237614c835111e9 0x170c47381650a41)) (q (w 0x270c149875f04aa 0x2c3c3d388fd01ba 0xd4451387b50aba 0x15862b0855f0a86) (w 0x1c9c59f8a670f95 0xc3c11787470ac2 0x7a43e982ed0ac6 0xe741d086390fb6))) (q (q (w 0x147a0f4c24f0732 0x16ea1ccc521101a 0x7a43ba439d8836 0xe8625384f883d3) (w 0x1586096802f0255 0x117a2b1c5c30521 0x15e433c463981de 0xa5c12f82aa8e8f)) (q (w 0x17cc24a86068ebf 0x160433e86f08f97 0x70e0e185228fa7 0x16923edc5f10c11) (w 0x23d60f4855d0abe 0x9ba4c2c4931289 0x12d42744a2782da 0x2aee209843094cf)))) (q (q (q (w 0xdda41dc0c91075 0x28243da43778192 0x126425684b50f4e 0x1c440a384f109de) (w 0x7a42d383e9081a 0xa3a0f4c55d0abe 0xa6c501455d832e 0xc340f487de8abf)) (q (w 0x7a63ba863b0f82 0x185a186c25704dd 0xcda388c4b70aee 0x1dd64738273018a) (w 0x24620f4c1e911e9 0x1e9e211826701ca 0x1ed606f80c101f9 0x1f060b783350a31))) (q (q (w 0x66c3efc35504f9 0x23d601085188337 0x24b248cc2170cf9 0x3cc3fe492d88d2) (w 0x3843264a038fd6 0xb343044a0981be 0xa743f24ac38bea 0x12645018a60961f)) (q (w 0xbb4150831a9407 0x2cfe209887c9633 0x116a489c0d71225 0x16bc29b4b518b82) (w 0xfb624d83ec96af 0x14da5b0c4af0721 0x3f25b2c2150432 0x6fa5b3c05f01c2))))) (q (q (q (q (w 0xd645b4c041008e 0x2db601281c096d7 0x2824326835508a9 0xce423d89c496df) (w 0x6ca5b8c6ab0722 0xc040a0804f044a 0x12025b9c14f169a 0x288421842b98572)) (q (w 0x19dc2dd4a218666 0x25d20f0c55b03c2 0x6de2ab8a07036e 0x19de3e3835311a9) (w 0x29e23e3c4d316e5 0x12ec22888d5879e 0x78433b86b892eb 0x19de209800d0c8a))) (q (q (w 0x28243268b6908a9 0x53c0d684f496d3 0xc04317862696e7 0x7825bac58309a6) (w 0x125440141e18ab2 0xf1c24886b89007 0x13bc22887f509da 0x18bc53e44918826)) (q (w 0x29f60f484090b06 0x30406383cd1171 0x2de630d877896ef 0x1a225bdc4950865) (w 0x17cc2dd85b30572 0x28843258677092a 0x9ac20985010f82 0xae63f580e101be)))) (q (q (q (w 0x2325bec2b70d11 0x5040d881af14fa 0x1de42698301169a 0x12643b6814f14f2) (w 0x8aa046c77104be 0x189c085840b160e 0x18cc41c813d09f2 0x29f60f4815509a6)) (q (w 0x2345bfc2ed1385 0xcd445c83c5079e 0x104c2288433086a 0x1fac07080df01ba) (w 0x83c0cf408d8572 0x26d25c0c1bd0382 0x2e0e09888e100f6 0x2e1625084a91369))) (q (q (w 0x2e0c24784eb0eda 0x6bc46b89ed0b82 0x1de412f89af169a 0x2dfc0f487710dfe) (w 0xf3c1e8809114f2 0x22e403a83c5078e 0x2e040b281690e32 0x190c31f866b0caa)) (q (w 0x2f406380f301ea 0x37c07082b9011a 0x104c3f5845101ba 0x2362058af280eb) (w 0x6dc1c8865f0291 0x3ec03283cd09ce 0x19dc06f87b508aa 0x1d4135843308fa)))))))) (q (q (q (q (q (q (q (w 0x140451087c10336 0xa6c14840918826 0xae603281c0836f 0x16ec34482b11005) (w 0x30433b864b08fe 0x66c3e08a210122 0x1d413584130a02 0x3ec50484968123)) (q (w 0x104c21984e70966 0x193402f80fc87a3 0x241ac46559412 0x282432a86af08aa) (w 0x612004c3910d16 0x7b403b80d500da 0x248408381090db6 0x4f414c804f044a))) (q (q (w 0x374180814f0282 0xf3425d84550ef2 0x2412f876d078a 0x11f4256877307a2) (w 0x10cc21a83ad0662 0x270a0c2c1e90826 0x1154112c2ed01ba 0x263a33bc413079a)) (q (w 0x257414887dd05c2 0x35406786d10362 0x97c14d82db04f6 0x155c50387d102ca) (w 0x1ed433b80088f6b 0x11f41d68335030a 0x262098433086a 0x17c22a80470379)))) (q (q (q (w 0x3d45c0404781c2 0x2ddc32184550cd6 0x3040638413008e 0xac412e89d2830b) (w 0x144c287860d0b76 0x97623d847f0862 0x144c287c8a3097d 0x1434304460d885e)) (q (w 0x15fc4088b7d055e 0x5a42f889e70cf6 0x183421884bf0cef 0x1ad45b486cf0dd2) (w 0x31c1c8868d0d16 0x5a412e87190ee6 0x9ac00480c1030a 0x29bc36d41698826))) (q (q (w 0x248408381bf0816 0x50409e81970362 0x3d40a783010532 0x12ec22a877901ba) (w 0x1db40b483c5079a 0x97c00484ad0826 0x233c51e41698ee2 0x1de421883010a26)) (q (w 0x1dc40b484b50932 0x240c284ad0826 0x19da0b4c0750122 0x1a2c35a8b690dd2) (w 0x145425c84bb0722 0x3040638413085e 0x144c451425d830a 0x614209825d0862))))) (q (q (q (q (w 0x17d4168425d8e32 0x5a2306c60f0c0e 0x2f40c28165143e 0x2603a80910012) (w 0x146405e81651439 0xc9c3b2829b086a 0x104c00480758642 0x24616d89fe8013)) (q (w 0x2439a82250fd5 0xbb455b8acc82d3 0x56c3cd80d51572 0x1cd414d850905b6) (w 0x1cfc219848f095a 0x104c21a833507a2 0x2439b81690e8a 0x49c31d883e830b))) (q (q (w 0xb6c13d899302b6 0x2452112c1e90a12 0x2f4112873f1116 0xa6c0b484ad030a) (w 0x2600487350896 0x3840b4c0df0e49 0xeb422881858646 0x6f40cb8546844b)) (q (w 0x1414112801f004a 0x104c22883510ee2 0x29e43bc46778ede 0x6f40cb8533169a) (w 0x19dc392801f004a 0x38406f80dd04be 0xeb422883230fd6 0x19de2098433086a)))) (q (q (q (w 0x20a437185f513b1 0x2d323cdc4950d0e 0x17d430447b584be 0x1db43e387788f83) (w 0xe9c1d784eb1146 0xd4c43a849d0862 0x104c22883230a56 0x6fc0ea819e89d7)) (q (w 0x7565c0888502ee 0x1fac06e825f09d5 0x19940ea800d03c2 0xc8c321866b0c96) (w 0x3d4135841308a2 0x2433b80c701e6 0x13ae3f580e101be 0x6f40cb829b1319))) (q (q (w 0x89400f80250cef 0x1fac06e8433086a 0xa6c13d483f8826 0x8bc4f5487582ca) (w 0x21d616d88750382 0x13ac41f80bd01ea 0x1c92275c0090fd6 0x16ea41fc0df0642)) (q (w 0xabc15888110a62 0x8cc3cd89c90a63 0x17c41c8865f0292 0x97c3e387790976) (w 0x139c20987730eda 0xc8406e852b041e 0x7c01281c1037a 0x2d9c1d6883f0cae)))))) (q (q (q (q (q (w 0x10cc004843508fa 0x1de23e3c4eb0826 0x1a2c25d87b58f6a 0x2e04335866f03c2) (w 0x37c06e83210f8e 0x7c01281bd032e 0x2d9c21983ad107e 0x9ac00484eb08fa)) (q (w 0x1e6a3e3c413086a 0x8cc2f888290a62 0x1b3c5c08149097e 0xe4434686730cbe) (w 0x6f410784e70826 0x19dc3e341498382 0x37441f801f004a 0x10d41d68b670012))) (q (q (w 0xe02298c4130866 0x21ec3df870f0816 0x16c031806509ce 0x3f407d8351079a) (w 0xc841d6853108aa 0x10cc21a847d0662 0x102e27580090826 0x12ec29d81970f69)) (q (w 0x193406e8b7107a6 0x754209800d03c2 0x190c335864b0cca 0x9ac07080c70182) (w 0x13ac24e844f01ea 0x20fa298c0090816 0x1b34287465f81c2 0xebc27880e10c86)))) (q (q (q (w 0x197c1c4838b074e 0x2420985310862 0x3cc06080c709d6 0x3d405e88750816) (w 0x6b457245318816 0x2b742568783029e 0x13ac29889e9091e 0x193444280468a63)) (q (w 0xe4232fc66716d2 0x5dc0234667893a 0x76c0f08663001a 0x76e1c58b70801b) (w 0xb440fb81f30381 0x22145b541e18bea 0x18fc3318355008e 0x197c359868f0d26))) (q (q (w 0x197c00686668cc7 0xf3423d841304d6 0x3042098aed08aa 0xebc287400d818e) (w 0x11541e683390716 0x2bb432f86d50d56 0x34209843104d6 0x6fa006c0c70182)) (q (w 0x782287c1bd110a 0x13c4303860f01f2 0xce433183a7075e 0x2bb432f86ab08aa) (w 0x3424c843104d6 0x3042988455079a 0x104c275840b018e 0xeb4392400d8012))))) (q (q (q (q (w 0x102e00f872483c3 0x3f41e6801f10f5 0x7c08044eb88aa 0x10d421983d109ce) (w 0x42409c43d18826 0x2ae410d804f03da 0xbb44e382970a06 0x176c06e829b13fe)) (q (w 0x13aa298c1e905b6 0x10d41d687eb08fa 0x14c2331c4130866 0x1cdc39a8663029a) (w 0x3400487410e8a 0x24400687348a63 0x1d042ed8531017a 0x9d2004c009001a))) (q (q (w 0x252c0b6800d8c0a 0x18bc2698b1c8123 0x53c1e78a790ec6 0x2443ae87570722) (w 0x10d41d6848f092a 0x114419186550866 0x8943f580df0826 0x104c21984350fd6)) (q (w 0x16cc1708b78844b 0x1d3447382971026 0x7c01281bd032e 0x3742098435044a) (w 0x3243a642258fd6 0x2415582250a63 0x29e43b142258bbe 0xbb432ac3cf14fa)))) (q (q (q (w 0x2443ae87570722 0x12541d6848f0646 0x10cc21a83ad0e4a 0x282407080df01ba) (w 0x104c22883230fd6 0x19de53e87628ccf 0x123c24a86550721 0xb8a32ac75d0646)) (q (w 0x29e43f482af0432 0x1bd2366c8630d67 0x41c392c0130022 0x189c1f284a90942) (w 0x134c41c8a7d027a 0x195436687630c66 0x1e6e0f482ed0e32 0x18cc47885c91699))) (q (q (w 0x65c2998a790ec6 0x5343cd850f03aa 0x199c06480f50eae 0x192c33586970cca) (w 0x37c06e8a090c86 0x114419187eb01c2 0x14cc5c040f58826 0x19543b1867314f2)) (q (w 0x11443ab82ed14fa 0x123c3f580dd0826 0xf3c41441d5837a 0x143e1918a791432) (w 0x954299c2ed0531 0x6f40cb81d511ce 0x10cc21a83ad004a 0x89407a80c700c6))))))) (q (q (q (q (q (q (w 0x104c3f580dd01c2 0x20fc27540f58012 0x7561908b670eba 0x156c2ac82590b75) (w 0x89607e86630816 0x104c21980910e99 0x2d9c0b446558012 0x2d9c0ea82250642)) (q (w 0x10d41d6832108fa 0x19da0b4c4130866 0xe4417681d58976 0x8963ae80dd1412) (w 0x3f4032808d0df9 0x2443ab815b044a 0xc841d681690caa 0x10cc21a847d091e))) (q (q (w 0x3d425680090826 0x2463258688811b 0xc6414c82471241 0x189c08e85c907ca) (w 0x1d8c3198a7d1282 0x4f408481410972 0x7a4256815b05da 0x29f42548724823b)) (q (w 0xe441e284bb0ec6 0x4f40858107023a 0x12b406e8a0905da 0x7a40ad875d0e9e) (w 0x1a4416e8990823b 0xbb43b1863302d3 0x12fa112c4ad0972 0x1a345b786cf04ba)))) (q (q (q (w 0x11541e682250722 0x104c3a68719023a 0x1d5c3ae874f0182 0x2cfc1c8411d8192) (w 0x89625c84bb0be2 0x23406480090e99 0x1d3c1c681da84bb 0x123c53e41db8eba)) (q (w 0x374070883f0862 0xf3425d84550ec6 0x1d743a784130722 0x17241c484be8b93) (w 0xbd436a875703b6 0x197c12e82250ec6 0x3043a7875d023a 0x24209808d0192))) (q (q (w 0x7540a4408d81ea 0x1d743ab874d05da 0x195c23e8001000e 0x10cc1d6848f01ea) (w 0x9407e80dd066a 0x2420980c7086a 0x272208ec08d00c6 0x14cc155881b0ee6)) (q (w 0x9d412a825703e6 0x65c107811d11ce 0x9406e81bd0382 0x10cc21a80fd075a) (w 0x23400380c700c6 0x177c004841301ea 0x1d740798490800f 0x3844d480c70c8a))))) (q (q (q (q (w 0x104c228832301be 0xccc476408d8fd6 0x476064872a81eb 0x1832046c413011a) (w 0x3fc27384310a26 0x2da402f804703e2 0xe44322868f1412 0x12cc2098aa70d0e)) (q (w 0xf4406080c7095e 0x3d43a7808d0eba 0x119c37e40f58826 0x183c27882cb028e) (w 0x10c41d383af0e9a 0x3d432f8391092e 0x1d8c1e880c70182 0x12cc209874f0eba))) (q (q (w 0x2404684af096a 0x104c003811d000e 0x2361d68184800f 0x2dea07ac0070e69) (w 0x104c00387330192 0x23541c8411d8012 0x10cc1d68745023a 0x10d419a8a0908a2)) (q (w 0x1fac20987330192 0x47600387370012 0x4740a4ca7d0e95 0x1ccc0648433091e) (w 0x3d417680dd0826 0x1c00487eb0e7e 0x1fa410c850e823b 0x1254167814914f2)))) (q (q (q (w 0x94473827504ae 0x3d4176811d011a 0x123c3f5845101ba 0x3242198435075a) (w 0x1cfc00484130e66 0x140456d408d800e 0x104326835904b2 0x2824358845501fa)) (q (w 0xeb425d83910d72 0x10d419a847d0866 0x2a8a08ec4130192 0x23a427c83fd160e) (w 0xbbc31285fb02b6 0x1cdc08e874b0c66 0x324219848f0e8a 0x1cfc00484130e66))) (q (q (w 0x3d404684ad000e 0x13c14c414983d2 0x239c12a81070da6 0x1cdc5048019004a) (w 0x18cc58e404f81ba 0x13c1c884bb0e96 0x554176813d0282 0x3d40a4866301ba)) (q (w 0x1cfc04684ad08fa 0xeb424787450e6e 0x1ccc0648433086a 0x13e0048413000e) (w 0xe44046c69f05c5 0x126402740f58432 0x1c39980c90866 0x2c72004c4130012)))))) (q (q (q (q (q (w 0x10241be404f8c5e 0x61633686788293 0x151a0eac01f16d9 0xb9c14941db8362) (w 0x6c51b41f183d2 0x6c01081c084bb 0x156c2ac85ba8037 0xe9e11886788713)) (q (w 0x1621e8c5f70721 0xabc30d44678106 0x160c4c544918bf2 0x12fe35a800a892f) (w 0x21ec351835302b1 0xeb430185bb0672 0xbe60f482f882b3 0x143e24e84950d71))) (q (q (w 0xc32119c233074d 0x78421a430d859a 0x290c3b841e18866 0x53c58e43a78ef2) (w 0x17e60188b468b93 0x14ea306c5830c45 0xebc2b546558332 0x197e17786248caf)) (q (w 0xba2333c26d0c1d 0x7a40f642e983d2 0xb9e0f482e683db 0x22aa336c1e90ded) (w 0x7a445b467783d2 0x1a3e0f488d68d13 0xb52169c1e905a5 0x7a444f42d583d2)))) (q (q (q (w 0x1a7e0f488a88d23 0x203a367c1e9129d 0x7a435646d583d2 0x1bde0f489828d5b) (w 0x4238cc1e912cd 0x7a4123401183d2 0x4e0f48012848f 0x260200ac1e90029)) (q (w 0x7a44e0472583d2 0x1f1e0f489e28f37 0x292a35bc1e90d6d 0x7a435d480f83d2) (w 0x20460f48a9e8d77 0x98a41cc1e91159 0x7a4562426383d2 0x208e0f48822907f))) (q (q (w 0x224a40ac1e91029 0x7a43c4487583d2 0x1e2631d86ac83d3 0x1bd2442c88b0f89) (w 0x3ac14b48938022 0x1d5c442876c913f 0x85c10a898e910b 0x1806300899e9153)) (q (w 0xc5a455c64913a5 0x16cc30448ad85b6 0x1e0da8006916f 0x3041998b6f0721) (w 0x2a54219843113d2 0x222c3b848b98826 0x23b612f893291af 0xe9a478c14d135d))))) (q (q (w 0xd4446b88ed123a 0xccc1c88a0908aa 0x1d454a84311172 0x12cc25680070826) (w 0x1f5a1d3c009095e 0xbb40db81a91172 0x241d3877904be 0xbc20dbc4af0966)) (q (w 0xccc3f783cd07a6 0xe9e209843113d2 0xa9c31982f51159 0x24743da48ad829e) (w 0x9ac44288d7115a 0x288a45cc00701ba 0x8ed85da 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,20272877106370138091793196425368715270),(3,544992735355641897),(4,756671264831758421),(5,222108194734179),(6,490943490231140372),(8,119860593524869),(9,119860593524871),(10,119860593524883),(11,657604719426961424),(13,468400752277233669),(19,1026920227353051177),(22,118761216065669),(26,9187469459386929922181),(33,9150521906049252991096),(35,3837314625581896466439),(39,1148541614937571488),(58,6678189784575146344515),(70,224854356213806),(71,468430992672219143),(72,19949416080169151068422148),(82,155035032051733),(87,999887088206897294),(102,140203236368577),(109,73752592523266994566766726),(113,218259904036963),(122,274854728576339464525261037626),(134,1126021967399051411),(139,932341890627543180),(142,314468810239376570185897492533),(151,1004423675800354956),(153,454892702778335252),(161,8191210135129613820046),(164,123709555261636),(172,1182075623922992485177106525844959055028043780),(174,216060880781411),(175,1121517267924459668),(176,136901949825159),(177,125908847091925),(180,1153061707239137470),(186,10773348923201055662084),(187,10773348927599370608644),(194,32040297616812779986280454),(205,4464575992130506661895),(206,1324083581899038726),(207,1324114368627269638),(210,127006881996969),(214,14563614787),(219,246385371446127096738460061842340324237397),(225,8707894634869595381927),(234,468412297619251205),(235,990910129817288885),(237,127008761233543),(238,140204444647637),(240,247613700556306142509884555268),(241,1769972931565568044),(243,75869098218849482701185192),(244,9408695262687685582998),(245,16711950529),(246,12483674284),(248,869295895099048086),(256,140753461969069),(264,122609976475774),(271,68009752131199995640807559),(274,123315119551120691188899906),(275,131404995559591),(277,131401304367238),(281,14610298719827592028177),(284,7674633757517434462344),(291,106115355779217),(302,468396903785209861),(305,981902929958592644),(317,846777897163456660),(318,544992186539229222),(322,101167217877125),(323,1121523314164293729),(327,544996034964398118),(340,136904567349432),(342,9408708776786176376977),(346,486439340780929068),(348,468400752277356561),(354,1099002567986733211),(361,106115557138606),(362,12953559214),(371,12953575596),(372,140200686117036),(376,495453140528439366),(380,17114325164),(381,1148555356550946997),(390,3959857188),(399,80273342496835),(404,108311694327940),(405,109411205955716),(406,116008275722372),(407,124804368744580),(411,1459212463857246212),(412,1459221259950268420),(423,8412688191693260423366),(427,544992186538844167),(428,1468229558850871302),(438,1035945575865442438),(439,73752592523266994566897812),(440,104466155503782),(443,342311508388257798),(444,1031445275242807444),(452,7181320242),(456,15053020595190753755202),(458,112709740839044),(460,73753182891143742128226472),(461,113809252466820),(462,549493036447842323),(463,120406322233476),(464,9445746397715535364256),(465,12953395335),(467,171519927308722780677642438040390317301845),(468,57181383303245),(472,15053034108739421585474),(473,1071986467445186736),(475,140753461944496),(476,9002984002601856114836),(488,123315119627687931564097602),(492,1144045712428376238),(502,53331481591825),(506,1071978770998018193),(509,5704917069),(517,30225949706249592599814150),(519,9445746397716004733073),(526,2150158273189152981948456065581074),(533,981902380739747986),(544,990910679573102740),(548,9261364524272049627284),(563,7305658333200229924999),(568,140754200305877),(574,52232909922324),(584,69825297096763),(587,140203236565190),(607,262474119626695511910847709250),(608,468430992873758767),(621,1148536666665402575),(629,144296340851476987808024374821576117501972),(633,1153045214564942039),(641,125906430894253),(643,15436906723),(646,4021845122763840700453),(647,14610298739071461736514),(650,58830852235332),(657,129757741613220),(660,130857387319462),(664,105565196558357),(665,106114818818198),(671,990912327162527892),(686,752167665607172197),(687,8486371573100229017768),(688,990895282853200005),(689,134702926594214),(693,1639370194458083372),(697,130307430383788),(703,1648378493358686254),(704,1648386740299874350),(715,1144045712428351662),(740,140752589668572),(764,98967322140813),(768,4021845122763840856114),(774,1153061709118496958),(796,122060287959238),(799,1751936540138848260),(800,999903581619536019),(801,1769950938648330244),(802,1787965337157812228),(803,67076719550524),(804,1751958533056086060),(805,1823994134176776196),(806,1842008532686258180),(807,7748447747163028619411),(808,19948751844240868136501252),(810,4058752127206894723113),(811,1639370194458026028),(812,125908511531215),(813,3219739),(814,3318043),(815,1153061709118423233),(817,32040223960462316294815764),(819,486439340847964181),(820,3186983),(822,1040435979876663446),(823,3285287),(825,3350823),(826,1787960941393371154),(827,140750441873584),(828,1783483730447679532),(829,1819512527466643500),(830,1842030525603495980),(833,486445941273698340),(834,6174416941),(835,14352044320389790793794),(836,1153052361792815276),(837,14499618272979467206722),(838,14794766178158820032578),(839,12685058222),(840,1153052361793077452),(847,1153027619828400288),(848,544994935452770340),(850,6778691661),(851,3252549),(852,3318085),(854,140750441848992),(856,3252551),(857,174830872412221),(858,14942340130748496445506),(859,959367887847833774),(860,14610298737421724516418),(861,1148524020201070752),(862,463926291520102436),(863,3219821),(867,1035953266741813289),(868,2990417),(869,3318111),(870,174830872412252),(871,1153027620096901280),(872,80273342496875),(873,756685010740740136),(874,1153061707843354796),(875,1026900988382969956),(876,954843394345042004),(877,105562915258500),(878,1143994578694602878),(882,963850593599782998),(886,1035908187637710950),(889,1008886589873487968),(890,810728206269186100),(891,9445746381770670342316),(892,57181383041069),(896,1144020420103487504),(897,3984965149811403989012),(904,572024229798355023),(907,8523364153080813461596),(908,1153061707238981804),(909,9150242661430939549736),(910,3837386693623106936873),(911,3984965149812410720297),(912,4464575992129231691817),(913,468430988847120391),(914,140203706032305),(915,1026940575633997924),(916,3099395315890183536646),(917,53332018872340),(918,51682885648403),(919,9445746396616225063105),(920,15101239489),(924,3837377668281373466665),(931,119688342114800850189107244),(936,2150098844208105591415719610859524),(943,74960485221613660066332822),(947,2150098844208105591415721020260358),(954,11953832471272177942564),(958,1117012568181407864),(960,9371702663459204046949),(962,127008761233577),(964,123708011618464),(965,7969952820925654245509),(966,130857387729065),(967,876636),(968,981901280825409620),(969,140203236565161),(971,1116972980930379896),(973,8043699247229109936261),(979,1745043),(986,864790645398749310),(992,7248248891),(995,140202632290476),(997,7248502869),(1001,38085258972469627871150124),(1005,8523710524),(1007,4464575992130506637319),(1009,463924093772251215),(1010,104465954152598),(1011,846777897163497605),(1012,8523595838),(1013,51682885672982),(1014,779213455983067284),(1015,311992929976338370547801489474),(1016,69825297276990),(1017,486445941139406884),(1018,53332622811168),(1019,1013432525396541492),(1020,51682885394454),(1021,1013431976379195542),(1022,50583374045204),(1023,846776246486589580),(1024,9002984002601855647877),(1025,6107603004),(1026,136903761854548),(1027,119309897498708),(1028,136350247354464),(1029,12950091770787864870978),(1030,887308094182588581),(1031,12953534641),(1032,140203236270257),(1033,140200081932438),(1034,140199880695953),(1035,140200082030742),(1036,127008761372838),(1037,864792295471300631),(1038,1040450275608510614),(1039,136904298914002),(1040,122060287959175),(1041,106115355779241),(1042,990910679573176468),(1043,9445602263833815359648),(1044,262470492037476332793191841836),(1045,140203773083820),(1046,968375086901174407),(1047,9445602264933595545769),(1048,118210855846020),(1049,6936804533563641110676),(1050,101167016362047),(1051,262468981064678267941168398340),(1052,140750441873568),(1053,46733808074805),(1054,454896551270359060),(1055,1153061707239137464),(1056,972895731106103431),(1057,118761551667347),(1058,8523292079546071957636),(1059,130857387475113),(1060,855785096015585430),(1061,47834460618772),(1062,69825498669118),(1063,8486452634594114191494),(1064,46733808001044),(1065,1144045712428294318),(1066,1153052360450875589),(1067,9445602264933326987424),(1068,869295894495019144),(1069,9003029042996780351666),(1070,118761551667348),(1071,7969876198701979140116),(1072,869299194305118384),(1073,8523579452),(1074,9371954918370892693659),(1075,628941247698974383220416757902),(1076,125909249728676),(1077,9003029041897000100018),(1078,6174507059),(1079,572010484829143110),(1080,274854729019115366590001463342),(1081,140204444647640),(1082,1148555359906676908),(1083,2150190453584585897409895756611588),(1084,15905800252),(1085,262473514794756239832709087236),(1086,67075914219597),(1087,12684574828),(1088,136901345706132),(1089,572010484829167686),(1090,1008928370778177588),(1091,81919790981188),(1092,15905800284),(1093,140202632290485),(1094,122606351818844),(1095,1126034062429536443),(1096,3837377660034230853670),(1097,65894058146388948185825332),(1098,67076383940677),(1099,50583239802933),(1100,9445804942310728138925),(1101,140204444541154),(1102,140754200223957),(1103,104465954029703),(1104,140204578291884),(1105,8523710556),(1106,981897982155816976),(1107,120411020517526),(1108,8523210791),(1109,3910984495093021786156),(1110,1148541612991094953),(1111,414377898519330836),(1112,67626139820052),(1113,7969961829224419688456),(1114,106115221569686),(1115,7248248883),(1116,2843647213631691687755562056505706409584402455),(1117,8486358059002610696360),(1118,999903583431557270),(1119,269902968788186869195566759980),(1120,1098981675319500964),(1121,12684574812),(1122,22542136033297),(1123,33551602663459632861003820),(1124,1153045214564819104),(1125,50583239688245),(1126,106114214838422),(1127,16845209692),(1128,59379802611732),(1129,7248511027),(1130,69825297244231),(1131,1148544363716321382),(1132,105565801324718),(1133,3837386691975785865248),(1134,7342659923133277651031),(1135,1126021967399051474),(1136,140202498285778),(1137,382843355278901268),(1138,9002839869819446468756),(1139,46732801359908),(1140,9445881507354093674656),(1141,136901949825174),(1142,1153061707843354817),(1143,869298094524989600),(1144,1318928),(1145,53332153114677),(1146,3837377684774584492037),(1147,125908511531156),(1148,1148555359906652350),(1149,1126004373065261210),(1150,47834460635158),(1151,136903560470614),(1152,16711852216),(1153,1031448573777313925),(1154,572010485164728352),(1155,29139205685253),(1156,990895282853150867),(1157,7674638263316085088398),(1158,50581561843732),(1159,572010484829044787),(1160,7674624745369370738828),(1161,1031445275444158597),(1162,9371909852130196578344),(1163,1126034062429560979),(1164,15089936610131060293671),(1165,140203706269883),(1166,127006479278120),(1167,17181909205),(1168,113260906021007),(1169,8523395679932774531204),(1170,15906349148),(1171,17181909173),(1172,16711950520),(1173,140754200461537),(1174,1013430876867526816),(1175,990910679572062229),(1176,8818579613909079687364),(1178,7674638264415596716168),(1179,130857387729111),(1180,127008962560166),(1181,1040455223679320279),(1182,118761685827731),(1183,1148555359034204353),(1185,9445881489759491399840),(1186,314470321470415540720478142508),(1187,123709555245192),(1188,130857387729071),(1190,9445746396616225038496),(1192,9445746394417134690464),(1193,9445746394416664912032),(1194,12818833502),(1195,1071953480082833553),(1196,1040435979876712623),(1197,1126004373065261234),(1198,1148524020201046182),(1199,127008760520775),(1200,990895284665188500),(1201,1153061709118496990),(1202,73752924488084832814137492),(1204,8191210148874247389329),(1205,936845490254913671),(1206,140753327890608),(1207,1031425481885761669),(1208,69826371133527),(1209,101167217893526),(1210,69824827506767),(1211,9408852906269715611798),(1212,999900284091367574),(1213,69826371084375),(1214,140200686035094),(1215,262463237744553761983627837444),(1218,2576140873485902440565880637571116),(1219,134155788370125),(1220,1153061708312854707),(1221,130857387729094),(1223,8523726910),(1224,1153061707239112876),(1225,125355601207437),(1226,9261364524271848161428),(1227,968371786755506323),(1228,14429888659),(1229,1837514832556367876),(1230,14429986997),(1232,81919321194564),(1233,1148548762098712766),(1234,572010485097603104),(1235,4501460462632102674469),(1236,53332153114644),(1237,121502545199136),(1238,140203236540582),(1240,15503999151),(1241,88859885128367218314510342),(1242,119860593524928),(1243,1144034165945630846),(1244,936845490254913669),(1245,1148524020469465248),(1246,106115020226720),(1247,7637744768020833730696),(1250,50583642480708),(1251,869298094323663008),(1252,2576128491667288936085707345477676),(1253,1153061707843240112),(1254,9371914346387263750270),(1255,53332018855968),(1256,876604),(1258,465518653411004255550139629704),(1259,486445941273698372),(1260,13429779179795774930988),(1261,140200686092337),(1262,1153045214430666945),(1263,118761685926023),(1264,6174507067),(1266,1117010915222388856),(1267,69827176046639),(1270,1098981675319459988),(1271,184724061036560),(1272,1153061705292939440),(1273,140200686092464),(1274,743151115872550920),(1275,3910970979345934680080),(1276,32039854998555396720312336),(1277,127008492937429),(1278,3099395315889445421062),(1279,1098984424568430740),(1280,25389877416323669033009156),(1281,53332622893141),(1282,122060220833942),(1284,1842020080779714564),(1285,9445881489759759958192),(1286,549493036112388155),(1287,1022438075987951764),(1288,468429892825489444),(1289,8412679160296561352741),(1290,118210252128422),(1291,468430992873914404),(1292,8523702366),(1293,981902380337037398),(1297,1153061707843354814),(1298,4685909891720273322016),(1299,454896551270432809),(1300,140203236540631),(1301,130855843766437),(1302,108864805675144),(1303,572024229395554336),(1304,67076383973453),(1305,14295769269),(1306,8191322758108934307848),(1308,1153027620231151761),(1309,1008926177124515936),(1310,1148555359436914878),(1311,468429889805295621),(1312,127008023158934),(1313,140203236311206),(1314,262470492037476332790507159556),(1315,137451705696443),(1316,990898033511268492),(1318,9003002017000365523125),(1319,828759099802173573),(1320,140754200223928),(1321,136354073288824),(1322,423386198426525717),(1323,9445881514501657575622),(1324,122408425186410819356295234),(1325,119688342092277903713206338),(1326,15503843494),(1327,1004420928631717972),(1328,53332622876704),(1329,140202162454706),(1330,8523395679381877997718),(1331,572010485164728400),(1332,1062975419295572101),(1333,118761685926095),(1334,4021863141561068068946),(1336,122602056712224),(1337,118760544542855),(1338,73752444949314404689027219),(1339,127008962560169),(1340,8523726942),(1341,140202162454709),(1343,936844940499099788),(1344,140754603163823),(1345,127005942497455),(1346,1468220762757849127),(1347,4021840609817492029444),(1348,269901155104287026273338302525),(1349,4021863141561068118101),(1350,468430992672694351),(1351,869295895099072681),(1352,1148538315999994054),(1353,8412683654553561759844),(1354,55531511914501),(1355,631416522428763731119649030182),(1356,1153045214162182304),(1357,1035950524204638342),(1358,122601385640006),(1360,1153047412648550576),(1362,436895897126084628),(1363,119687567288493311217205314),(1364,7674638263316085088392),(1365,9003002020299101733012),(1366,1099004218327867565),(1367,564557484216872358152156381316),(1368,1121527164602957921),(1369,1099008066954502308),(1370,140204444647608),(1371,92369111253032),(1373,50583374045252),(1374,140754200338616),(1375,1121523315238371524),(1376,1648378493358686257),(1377,7248240693),(1379,9445602264933595545775),(1380,140203236565207),(1381,1035925232349929606),(1383,1153045214564909216),(1384,1153061707440644256),(1385,12952707139),(1386,46734747664437),(1387,5704802357),(1388,15101255873),(1391,9187491980684071469264),(1392,1153061707239112879),(1393,120960776315013),(1395,130857387704527),(1396,544991084745760809),(1397,69825498636355),(1399,1153061707440578750),(1400,8449559153044570308740),(1402,67076383744045),(1403,1031430429688012948),(1404,1031443076219551892),(1405,140754602811582),(1406,14227628085),(1407,972895731106570390),(1408,123153825849411),(1409,1076417492459208774),(1410,9445746397716005126337),(1412,8191327264457945694343),(1413,136905574064344),(1414,136905574064343),(1415,104465752727702),(1416,1153052360450580625),(1417,50581092057133),(1418,118761148940424),(1419,1022421581635739802),(1420,1153027619291472032),(1421,8302034753247350726816),(1422,1153045214564941984),(1423,22542136016913),(1424,9003002018649833898131),(1425,8302025743848535875744),(1426,1153061706366836926),(1427,130857387614374),(1428,1013431976714764496),(1429,9224385468831423414426),(1430,923334691372802184),(1431,1099008066954502340),(1432,3726656680787848798228),(1433,129757741613093),(1434,53332018872388),(1435,999919528296767638),(1436,125907236135076),(1437,7010510428019333283922),(1438,1648386740299874343),(1439,67076048461901),(1440,572010484829167638),(1441,1040432680939102358),(1442,1031425481885646996),(1444,127008962699430),(1445,1099004218327802020),(1447,125906229469332),(1448,1103503968993730710),(1449,69825498636350),(1450,53332622835729),(1451,554003234286264358),(1452,14832099388),(1453,101166815166614),(1454,262474119257666047147430658054),(1455,122060220809414),(1456,1010191112170186332089059213378),(1457,9003042556544575635578),(1458,468430992672546863),(1459,47831507435527),(1463,123616465476733269268643844),(1465,8302034753246813167683),(1466,17114652897),(1471,12953493654),(1472,88859885123832280323784710),(1474,123709890871488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755963,get4 s2755963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97c499c3010521 0xf3445c84549283 0x1d421883330fde 0x1d62568413074e) (w 0x24433881df0339 0xbc429b83550c96 0x1f7c048419d8a02 0x6742c081df042e)) (q (w 0x10cc0538b6f0de2 0x1c20985bb152a 0x93c58c40918a02 0x2461358090814f) (w 0x25020cec63311d9 0x235c0ce891d053a 0x11fc048826b110a 0x1c03a838d071e))) (q (q (w 0x5543c44075895a 0x1d43e287790123 0x215a03ac1b70012 0x15d42d5419d8c62) (w 0x534150819c836f 0x1d320cec00905da 0x67603a819d11e6 0x1d5c1508633107d)) (q (w 0x2420984330192 0x6760ce8075095a 0x1d8a0efc8970e99 0x77c0ce8333912e) (w 0xba203ac41300ea 0x67618d831d05b2 0x90c16982e9062d 0x250a0cec19d046e)))) (q (q (q (w 0x176c4b242d98c62 0x5340ce438f8302 0x67600482a70c62 0x26a419880bd071d) (w 0x104c0ce87cf166a 0x67600482a700ea 0x22b405e8af70f75 0x2bdc3e743a78012)) (q (w 0x2403a83a7017a 0x6762098433033a 0x189c4f9858b05a9 0x12b417a8631049e) (w 0x67420983330012 0xcce0098892833b 0x5f45a543a7802a 0x16060be8b3888ff))) (q (q (w 0x1c39a80bd169d 0x6743b7841303be 0x1d6209843300ea 0x26420cec30103d1) (w 0x208c18941df85f2 0x1b4a313c2e703d3 0x1c62338c011002a 0x3045b747199502)) (q (w 0x26ca3c4c4130eb6 0x1dc01c408f811e 0x208e2d9826e8fbf 0x1d5a41fc29d0011) (w 0x208c30548578192 0xbc459e827c9047 0x224e0648758910b 0x123c256814f009d))))) (q (q (q (q (w 0x126424e87ee809f 0x18cc4a1447b88f6 0x17602e80fe8fdf 0x1db23f7c2a10fdd) (w 0xa8416c48ad829a 0x1cfc456876d05b3 0x22b603a8499000e 0x22e611d824503d9)) (q (w 0x22b246bc10903d9 0x1fba027c075009e 0x60446047ef82b6 0xbdc0f648ad8bb6) (w 0x14ec3eb48c185fa 0x37414b81970352 0xf341e9845505da 0x1e6403a841308f6))) (q (q (w 0x1c027874b0542 0x7a2027c04f0ef2 0x25f440d40758212 0x20fc150874c83d3) (w 0x206e0278a0288f7 0xdb41ed83dd0c41 0x23b62c585a8907f 0x1faa3f7c7ef0e99)) (q (w 0x97c0f44941809e 0x1fbc3ab41e981ba 0x11ec40d894103d2 0x134c2e441e98012) (w 0x12022e4c48f0c5e 0x138451d47ef8be6 0x10242d5494189b2 0x252e322850e9287)))) (q (q (q (w 0x1ef41398353004a 0x233440b81a904aa 0x1cfc3c1876d0542 0x104c21a8897000e) (w 0x37407080df08a2 0x13c20988570fd6 0x205e40d81e904d6 0x9c41398603134d)) (q (w 0x180c01281588c07 0x566191827104e6 0x32420985c90865 0x258a0f4c1e9102e) (w 0x4c33845c989a6 0x3741768b0e8c07 0x1c3a587630fd6 0x56412a82928ce3))) (q (q (w 0xbb422882a1092a 0x104c44b80c9086a 0x13c33887eb01ba 0x1de40f480070e96) (w 0x17343c2404f83d2 0x21404d41599686 0x19c612f8b4283d3 0xe4240bc96103d9)) (q (w 0x26943fa8a09078e 0x12d407980c709de 0x12d43f5881b8646 0x26a4209804f10de) (w 0x142c50682d090af 0x228c43183390ad2 0x1bb2466c5f10862 0x16fc0f880b30f0a)))))) (q (q (q (q (q (w 0x4ac13d89ff02f2 0x253e12f82db0fce 0x253a4b0c1a90521 0x191401d88cd091e) (w 0x1ae434a86a316de 0xd4435a8687044a 0x12ec25c84130646 0x31c06080bd167e)) (q (w 0x13c00485f1029a 0x233650482248d2b 0x31c34a845515a6 0x1b6a34ac04f0826) (w 0x2a0c07288d90fce 0x19343b8803b0ce2 0x304063825f16de 0x104c34a8765044a))) (q (q (w 0x4aa338c04f0012 0x93c4e3469580ea 0x253e0a6800905b6 0x25ca313c1090c4d) (w 0x41c0f686db01d6 0x1f9c09581790212 0x96c5b7496584f6 0x18042b489c90ee2)) (q (w 0x2364304820d1506 0x1dbc19a89650596 0xc842f88413169e 0xa5212dc25f091e) (w 0x35436d81a701d6 0x53c12f825b019e 0xc84112894f0eda 0x104c33884350866)))) (q (q (q (w 0x17c459f88570012 0x1734148425b809e 0x19c617681a90f0a 0x19c24a7c6270255) (w 0x1e24466845506a2 0x8940048413018e 0x96c027874f0e9a 0x8dc31d86f68ce3)) (q (w 0x1bd237bc2d505ba 0x4b409e802f015a 0xc4c34a82430c4e 0x123c1d182ed0dee) (w 0x1d340aa86710866 0x24209825b0eae 0x2423d84ad10ae 0xefc1268080805f))) (q (q (w 0xb9c4a781270626 0x143c366424d8c4e 0x28c06386450d32 0xf3c3f580450646) (w 0x13c22885f10c2e 0x2a12dc02f0826 0xadc30085bb0a5e 0x17c430b84910f82)) (q (w 0xf3c19080f4856f 0xadc20984510c2e 0x185c19083cf0d6a 0x127424a843508a2) (w 0x104c2f887e90ffa 0xbe017825b009e 0x3d607280eb0de5 0x96e06080c70c99))))) (q (q (q (q (w 0x23021dfc2190afd 0x104c56a447b8b02 0x7e4137450f805e 0x15fe31d88388a5f) (w 0x16ec12a8b430ee2 0x22f40f6400b8016 0x1d409e46019182 0x230409e407585aa)) (q (w 0x1d64bc80748ce3 0x13ac027811d005d 0x17c459f841301ba 0x13c21783210972) (w 0x16dc4d9800a89d7 0x4012844f0eea 0x13ac08e83390cc6 0x1a8c33986b50826))) (q (q (w 0x12e425d8b3f0d0e 0x17c41908225085e 0x1c027802f0a1e 0x37403a400b829e) (w 0xbb40a6811d0cc6 0x12b4217800b0eda 0xc84027802f096a 0x53c2bf400b8a1e)) (q (w 0xbc005889680eb 0x11ec14c400b8826 0x16dc4d987710352 0x384012877504aa) (w 0x1dbc06e844f119a 0xbc003811d0cc6 0x1a8c11286730662 0x12ec2f88b3f0d0e)))) (q (q (q (w 0x143c190804f0972 0xbc064800b0542 0x32c4a540098012 0x2e21a84310186) (w 0x1ad434b82b705c5 0x17c459f84950d16 0x29e41e7800b0432 0x104c56b8451008a)) (q (w 0x30c065897e8017 0x218c2198af50922 0x29e402282190016 0x1fa456b87eb08a2) (w 0xbc02784130be2 0x21140ac40098012 0x9c40fb81748017 0x6a429b87d0805f))) (q (q (w 0x13e2ac8557032e 0x12643b980750f7d 0x242ad85550c0e 0x5661508772823b) (w 0x240038745023a 0x3ac0728796800f 0x1fac40d84508013 0x7ec455411d8826)) (q (w 0x2412112c21902eb 0xb9c42442b78932 0x1f9c419824c879f 0x161c2a2424d85b6) (w 0x7b445082fa885f 0x8ec0d181d085f7 0x11ee26c877c8347 0x7b2275c645154d))))))) (q (q (q (q (q (q (w 0x9fc13d826102f2 0x41c09f450f8d1e 0x198e0a387148aff 0x1a5625084a90029) (w 0x1df234cc7f709f1 0x165431446a38b12 0x1bde0d387968d9b 0x1dd62b6833d0a45)) (q (w 0xcca23dc4e108f5 0x2682199c4a10d2a 0xf541b647898662 0x14e23e0c383070e) (w 0x56c05347e7807e 0x206e1ff85ac8fef 0x16b2419c10b0251 0xd4c52248458ade))) (q (q (w 0x21c04f485786aa 0x4040308a08912f 0x10bc0f648bd81f6 0xa642e68265085f) (w 0x53441348cd9182 0x252e11781c0904f 0x23124a7c147163d 0xb9c18c48c5828e)) (q (w 0x259e4ad81ec92cb 0x63211cc0710471 0x62c29249738406 0x1e043e74345868a) (w 0x1d642a887328f03 0x94c15c871292f3 0x6bc4b34981845e 0x9640f049678532)))) (q (q (q (w 0x37446641e195ae 0x160c2c289b69307 0x259e4608966931b 0x1df249ac2411269) (w 0x4ac098810b00fe 0x267e2c28ae69323 0x9ca341c54d0d05 0x21bc3f049a184b2)) (q (w 0x269e0a784fc934b 0x3fa4d7c4d90c05 0x16444a449c180be 0x270e0b3826e8b23) (w 0xb2405c848b0855 0x24ea05cc265111e 0x153438e442b88d2 0x1c762e9892a8917))) (q (q (w 0x20da1a2c5db0689 0xc8c2054325864a 0xbee34782fa8817 0x21ea06dc5dd01b5) (w 0xc8c5ae43218642 0x936153824c906f 0x5a2191c32310ad 0x534313416985ea)) (q (w 0x102e020840a8c4f 0x5a2126c14d0499 0x16342d541698c62 0xd7c1c0485787e6) (w 0x223e040812c90f7 0x1802495cb1f0e25 0xb2249dc8c112d2 0x5ac13942c98226))))) (q (q (q (q (w 0x271e025838092d3 0x1b324e9c05b0701 0x13e2181c4e10606 0x103411c46cd829e) (w 0x1d042a587428473 0x153c3de49e38d8e 0x286408e49e98e7e 0x153c3eb411d896a)) (q (w 0xfc459149eb8e96 0x280e2e6829293ff 0x281e3e7854b0fad 0x15d414c82e10c39) (w 0x3742a385490b9a 0x12d4437845306a2 0x283629684508c3b 0xcba50ec0eb0db9))) (q (q (w 0x287e00980150022 0x110234fc1570d3d 0x15443814a218066 0x1dc06b8130946f) (w 0x29be28288689497 0x21c0a083d7013d 0x2a0610e81ec94fb 0x23724d5c4b51355)) (q (w 0xb842ba85490a52 0x18742d887f10c2e 0xcac3c2461d896a 0x17dc24047f1865e) (w 0x14622fbc4b90832 0x196c08248dd803e 0x2a7e0d4861c820b 0x1bd2551c25704e1)))) (q (q (q (w 0x3444844ab981a2 0x2b1603888969213 0xdbe2e5836f141d 0xd1c00980150651) (w 0x3844e04347869a 0x270620c8452869b 0x20c04d4acd8972 0x1ce4497827495a7)) (q (w 0x9644fe492f82da 0x16d42284ad584ea 0x4e4432814095af 0x27da432c08514fa) (w 0xcc438f49f7841e 0x29f626289628e3f 0x17a256dc2f515f5 0x4c19645e98546))) (q (q (w 0x282e1508a0a95bb 0x7b2572c0510281 0x2f44a742418482 0x2bb62b2851e95cf) (w 0x1b4a579c1b10521 0x2bde0a589b912d6 0x5b45138ad50e71 0x2b560318a088e73)) (q (w 0x13ba57dc063120d 0x28643ee4a25944a 0x289625a8a24960f 0x20da1dfc3bf0c2d) (w 0x1162288453008a 0x114e06280bf0c99 0x2b72587c3410701 0x5cc46e4add8022)))))) (q (q (q (q (q (w 0x39450e48dd920e 0x1dc42a5876e943b 0x280c0e282989633 0x3ac1974a038b9a) (w 0x2c8e0aa8734963f 0xdf259ac42111c1 0xa6259cc387009a 0xffc0084b3d81d6)) (q (w 0xd5422b4b4387e6 0x106c3964b4781c2 0xf6c1ef813e8837 0xb9617288fa8e5b) (w 0x116247dc1b11679 0x7b259ec4cb08d2 0x17f44d885431132 0x204431185c50bf6))) (q (q (w 0x2d3617786310b06 0x123c24c81630f49 0x2d343b94b5d8f1e 0x18925b4c7dd0fa2) (w 0x17540ee428b8516 0x25de077897683bb 0x11a44bb85cf14c5 0x298e07787b292ef)) (q (w 0x5b43a2804f1025 0x13e2a585550d42 0x1d7412f855d0529 0x298c5ae87c9009e) (w 0x2da44bb87bf0aae 0x17b2027c7b30fba 0x1f7423687730c5a 0x13e3d9804f0fb2)))) (q (q (q (w 0x1d122aec2a30ee5 0x1d740b687730542 0x1a8428a833103ae 0x1f2228ac5550a96) (w 0x1e9428a862d96ba 0x1f643c7848f0932 0x2da43d9804f0aba 0x14d41a88b3c8a2b)) (q (w 0x1f643a285c70a9e 0x155c15182a1127e 0x14543df87730ab2 0x2da43ee87b3009e) (w 0x14562c2898a809f 0x11622aec63b1609 0xd843e848138b82 0x173c14c81970a7a))) (q (q (w 0x3bc22f845b06a2 0x15642ab898f05c2 0x1fee07787fa88bf 0x1ecc027846908bd) (w 0xa4a22fc7b3099a 0x156c30c82e101de 0x2d74013493f8aae 0x1ecc49f829d0e8a)) (q (w 0x18b24bbc7bf04be 0x3242aa8745146e 0x3bc2568a050f4a 0x18b63ae8611160e) (w 0x117c3df897702b2 0x14f20acc7b3009e 0x6a423087d106a2 0x24fc14b85cf032e))))) (q (q (q (q (w 0xb842ac862d02b2 0x12b42ab855b0c32 0x18444bb8b0701de 0x1ecc22f87bf009e) (w 0x56615188b4809f 0xa8c0ac85c30bd5 0x1f64236877301de 0x2b5a027c7b3009e)) (q (w 0x29a0acca8d0792 0xa8442440a78c76 0x14f606e80fc88c3 0xa620a9c153081d) (w 0x131432f405780ae 0x11a41ad8458881f 0x98c0a4455b8992 0x4c00a80110652))) (q (q (w 0x128c59a45cf88d2 0x163c1b385428c5b 0x1f461f683908b1f 0x286206824b0141) (w 0x270a28ac35d0a29 0x124c1c84849859e 0xf400f8324916b 0x3ec08084370866)) (q (w 0xfc0208538927f 0x1b6201fc35701fe 0x75e247849903ae 0x29e21abc0070ed5) (w 0x39436c4977895a 0x554053498b81d6 0x202e40584bc814f 0x20a24e1c4a91635)))) (q (q (q (w 0x105c2194a37879a 0x2532061c0c3082f 0x2a1429a494d894a 0x127c27b4a638a6e) (w 0x14ce0778532950b 0x192a49dc0ef1275 0x10fa56bc0c1018e 0x123c5264b058bba)) (q (w 0x97c2e84a4d8bba 0x2aae2ee8aaa9637 0x2b4a59ac0bf0c85 0xd741a74ad380d2) (w 0x21b64368a26967b 0x10161fc8405136d 0x2a6235ec6bd0fad 0x17542f44a2782aa))) (q (q (w 0x17a63f087790c6e 0x26fa510c0371441 0x18dc55e415782ae 0x11cc2f449bf8546) (w 0x2d0c1c345e98fc2 0x293e5278a1c870f 0x1eaa4e6c0e71399 0x9940f645e98bd2)) (q (w 0x34436e41f183e2 0x2af6232841f13be 0x2af25aec0d90ec5 0x23de3d588f70066) (w 0x2af625584a30021 0x2884252849f0021 0x118c4e6855b16d3 0x55c38a4b6b883e)))))))) (q (q (q (q (q (q (q (w 0x12ac25189b7118a 0x63c0fe80dd0ef2 0x2dac3e289930e96 0x112c01341578056) (w 0x55c2328a209327 0x2dac3e2874b1326 0x264e013819282af 0x112c5b587c502ae)) (q (w 0x112c4c941578e96 0x26da4c9c8f70e96 0x116c24183db0956 0x119420f8a2108ba) (w 0x1eac47b81571326 0x2da4264845a9327 0x2c22510c463083e 0x34c4db86dd0992))) (q (q (w 0x2c1422284a5093e 0x107c51081930bba 0x248c35e40d388c6 0x1d2c3e78165099a) (w 0x34c01b833108c6 0x23dc0ab89930f8a 0x281c50b40d38f56 0x107c0b2881d0fae)) (q (w 0xdc4e683310f9e 0x1eac2f488f708ca 0x120c0568a0e82af 0x71c4db86dd1032) (w 0xfcc1ff802b0092 0xd844fd837d0706 0x64e50384651482 0x1b720e3c5dd14e9)))) (q (q (q (w 0x1de406882a1105a 0x2d7405e827304aa 0x1eac06981650066 0xbc410b87d288c7) (w 0xd9c3eb85010a72 0x85e1e287dd06a2 0x26dc10b84dd1025 0x208c16684ab0946)) (q (w 0x17743f987630ad2 0x118c2208445091e 0x55c0c9841f02ca 0x17a447b87cf01a6) (w 0x34e3d584650f56 0x21620abca330f55 0x17fc16441938542 0x15b40f689b704ca))) (q (q (w 0x141459789b1133e 0x60c0c489eb05ce 0x85e2ec8a1d006e 0xa840d4824f149d) (w 0x85e10b8781140e 0x19438a88f113a9 0x1c52164c0dd01fe 0x4dc3e28099118a)) (q (w 0x5140988127094e 0x1d2c0c781fd0592 0x2d436e409981ba 0x29dc173805512c2) (w 0x49a05ac17d0542 0x8b2059c0ad0166 0x6bc2c98715048e 0x1f144db81ed118a))))) (q (q (q (q (w 0x12ac2518109026e 0x5340988127094e 0x26209bc2e701ba 0x7b404cc18902f6) (w 0x49c33d8109041a 0x6401880330c96 0x3ec0a287990fba 0x9d4167825704b2)) (q (w 0x16e422a804100b6 0x37407e816504e6 0x10650e87b90ec6 0x266018802b0131) (w 0x4de09b87230fad 0x4dc3a582a10c4d 0x7b410686790c8a 0x208c16782cd0132))) (q (q (w 0x4c4093848f0212 0x31450e8031029a 0x85c02080bd017e 0x1d8c0b287990fba) (w 0x208c1d886088083 0x9645b787d68133 0x11541e680991362 0x16e43fc8a0f05aa)) (q (w 0x208c137848f0b66 0x1e6400c80370066 0x1d8c06e87b902ca 0x34c0ab80410596) (w 0x26201bc7ab0bd2 0x31422a8b6f079a 0x16cc2dc82590ff2 0x2d43eb826f04ea)))) (q (q (q (w 0x80c01b8195031a 0x55c3b180410596 0x1ee40b2879901ba 0xde2f487ab01a6) (w 0xa84127814d11dd 0x80c1e782d48083 0x1822020c2a10082 0x2f42ec8a0f15da)) (q (w 0x63c406848f0b66 0x80c411826f04ea 0x2660b287630596 0xf5c276809b0cc5) (w 0x7b40458141095a 0x12ac3e289b70212 0x4c4243848f094e 0x6340158033024e))) (q (q (w 0x13b204dc5f905ce 0x241c50480b596c2 0x194462814707da 0x26dc1e281170e2a) (w 0x123c25384ab0f8a 0x1f743f68131090e 0x45e0fe814d0f32 0x1f14176863b0631)) (q (w 0x138a09bc74b129e 0x27424483d7080a 0xbb404181410272 0x34436e81370e2a) (w 0x7f408b80bd0066 0x17e404c814d0136 0x1ee43b180410e96 0x34c3d5803716fe)))))) (q (q (q (q (q (w 0x10621181c6806f 0x13c427683c907dd 0x26e23784f48133 0x2b7a01bc0370ef1) (w 0xd840a440d387ee 0x4de2518442822f 0x219c432821b08cd 0x129c04d41578106)) (q (w 0x71e31789ca8137 0x85e24c83fb09e1 0x42123c5711035 0x13da131c26306b6) (w 0x12a41d342c9899a 0x232419984f686cf 0x130c1b343b192a2 0x56c4a883b10592))) (q (q (w 0xd9e01686f48593 0xec62ba84090d21 0xec453c84ad159d 0x153c0038753129a) (w 0x1d4c237875b0e66 0x1d6c399854f000e 0x29e425683a08763 0x168c2ba80070ea6)) (q (w 0x1a621d0c7330a9e 0x15942b688a3091e 0x5541d884090742 0x7ae0f587610eb6) (w 0x263c170887f0631 0x16b42d585650aea 0x10240f5824f0be2 0xe865ac84f883d7)))) (q (q (q (w 0x7ae31d815503d5 0x18ec3aa84690591 0xb5418c41eb83d6 0xec626f81688593) (w 0x29e21e7c46d10e5 0x16fc2f544058aea 0x161c34444439562 0xb52222c2d505ba)) (q (w 0x19dc0a686cf047e 0xa8c3b0863708c7 0x257c22844678ec2 0x2324199448794f2) (w 0x12d43ab814d163a 0x267c3b18487095a 0x1d6c2828413169a 0x6d400389790a9e))) (q (q (w 0xec43b1433388ce 0x2a82199c3330eaa 0xfac274448987fe 0x1b8c373868714b2) (w 0x15b459744e38ad6 0x13e60a3810089ef 0x21a22c9c0d1088d 0x53409e45e98306)) (q (w 0x5a43b1462781de 0xfc421583a68cc7 0x10ae318896287e3 0xe9a34cc56f165d) (w 0x2d7a35ec4d709ba 0x8c19046cf8822 0xcfc03e83c28047 0x1e662068b108dcf))))) (q (q (q (q (w 0x186a3e9c42716bd 0x52c49d43bf877e 0x181c1128a788fdb 0x17c43f48863055e) (w 0x16b43188596844b 0x3a414a480d8b4e 0xd7c587481384ce 0x108c2c9481b80d6)) (q (w 0x27622c9c5d90682 0x20762f881d90922 0x3b420f84651081 0x210606b8ab8905b) (w 0x265a432c4ab0d79 0x209435e487f8222 0x3bc22d46bd90ca 0x186222dc6bd083e))) (q (q (w 0x20b442046bd96ca 0x1a74359445b88b6 0x18ec4a6469d8d6a 0x20b625188de8d67) (w 0xc4a419c4a31065 0x29fc16a486585aa 0x210403d812f11bf 0x119422d412f82a2)) (q (w 0x23de3188a2288b7 0x25fa415c82b10e9 0x130628084c1007e 0x562491c0c51669) (w 0x7fc5404159878e 0x16fc4d641ff8576 0x10062008ad2878f 0x42414c89210271)))) (q (q (q (w 0x7c19b493b84ca 0x11442da808e929b 0xd940ed408f88ae 0x216e214885a92a3) (w 0x257e2ed85051559 0x97c13f828d0c9d 0x252411482988c9f 0x261c00a4949835e)) (q (w 0x14142a3896187ba 0x9fa4bfc4290bb6 0xa2612f82bb0512 0x14841dd899f0029) (w 0x1f9413b82bb8a4a 0x171c2ed85050172 0x10a405b84270846 0xa244bf8544816f))) (q (q (w 0x176c28280b1016e 0x151c4b085448163 0x97c05885d10bfe 0xaea05bc5db0a0a) (w 0x193c05687e504f2 0xafc2ff82c3016e 0x141405885d1058a 0x7b2058c5db04be)) (q (w 0x176c28281af155a 0x9e45a540b78162 0x2b44a4829503da 0x2dc05885db04be) (w 0x82414140b98a0a 0x10bc2ed81870a42 0x141405880b70172 0x14144a840b184be))))))) (q (q (q (q (q (q (w 0x1bcc06e8b40816f 0xd1436c86e50dba 0xbb414d8af30fca 0x2e6058825f0a0a) (w 0x1bca104c9710de5 0x14144b88951068a 0x2e605c876b0162 0x2e44a883450db9)) (q (w 0xcaa05cc0b10a0a 0x15142a181b1068a 0x160c13bc0b10a0a 0x123c256815284f3) (w 0xe04451861700e6 0x15942cc859b0172 0xca436e851f0be2 0x141405b87f10656))) (q (q (w 0x9dc2ba80b10bb6 0x1ce282834504f2 0x62c29289030651 0x15142a181b10656) (w 0x1cc05885db0a0a 0xdf42378208816f 0xcac372851f0b36 0xd141a08a6f006e)) (q (w 0x2dc2ba858312a2 0x176c2828073085a 0x3bc52040738162 0x2e61b581da816f) (w 0xca41a585850021 0x1bcc0eb88a282a7 0xe541cd898d0b9e 0x149428f818b0aca)))) (q (q (q (w 0x257c0f6886b02a6 0x97c2a38543035e 0x1cc05c80b10bb6 0x1ce03983610a0a) (w 0x1d52058c3470a3d 0x54e3a98761000e 0xf0a058c5d90161 0x128c21f41d78bf2)) (q (w 0x12543f741db8842 0x1d7c14c4209882a 0x127c252860284ef 0x17641a0869884f3) (w 0x5d615781748513 0x2a3a15dc34d0c89 0x2c0c31442bf8542 0x29e2161c5ef0b5e))) (q (q (w 0x1df2162c7e90432 0x4fa1a3c49f094a 0x18c456d434b8212 0x10a6269894086d7) (w 0x2102217c4cd0ff5 0x9a443f454781b2 0x118617584608b5f 0x45a207c5fb081d)) (q (w 0x16f40f3411788d2 0x173e210882c83cf 0xfc22e8c2ed0c4d 0x15540ba43f187fa) (w 0xff62ab88c682eb 0x2682313c3931679 0x152c01f464f817e 0x1a6650c869c807f))))) (q (q (q (q (w 0x2092260c54b0981 0x102c47e469d81a2 0x104c21983ad01fa 0xf34190475f9096) (w 0x23f43af87eb0006 0xd444c188fc8007 0x1d7e0be81a914ee 0x1de412782a10399)) (q (w 0x1d7e3af87930352 0x23f417080dd1675 0x1fae20985f1131e 0x6a43c683510aea) (w 0x1b840ae875f14ee 0x142400381b50aa6 0xc9c25f415d8a56 0x17c43f58b3f0ab2))) (q (q (w 0x104c22884bb12f6 0x24e41a8852b0a12 0xc9e28285450aea 0x75e2b681d70ee9) (w 0xb922acc2491089 0x43e2ff82d5021e 0x10c4219878f0045 0x37441a898e8047)) (q (w 0x6e412a88fd1582 0x7c2a985bb106e 0x38c3748001004a 0x1ae434583210dbe) (w 0x2cfc20980070d0e 0x14c442540018be2 0x6b415587730002 0x123c2ae814f09ea)))) (q (q (q (w 0x12b425c84bb0046 0x65c2f88b3f090e 0x104c2ef8073064e 0x141429585090812) (w 0x123c2ae400182ba 0x104c25684b90046 0xb9619e84f681c7 0xc9e25084c70d99)) (q (w 0x2712243cb070089 0x125440187cb1512 0x125a1c5c4130716 0x5400980110656) (w 0x4282899f136e 0x176c25481d68977 0x102425d833d05ca 0x17ec53e415d82ba))) (q (q (w 0x18ec3bc44bb8c5e 0x40ae84bb09eb 0x7b440788448a63 0x10242988779021e) (w 0x57425d85051362 0x153c39a40018002 0x25b4122810f8ee2 0x1dc20aec2f90ade)) (q (w 0x2cfc4ba848701c6 0x102420987d70be2 0x14c623c80010a12 0x6045a787890a45) (w 0xb2c2b287da8aa7 0x19c22a9c8ad0aa6 0xcc4001858101ba 0x154c3a680c9086a)))))) (q (q (q (q (q (w 0x1dcc0a787350216 0x153c20484ad01c6 0x2cfc4ba80070a62 0x104c28484790be2) (w 0x1ae65068a788ce3 0x14c420980070ce2 0x27ac05387788a63 0x14c62988001000e)) (q (w 0x17ec262815d0c49 0x1c298862f081e 0xbe41b8415d8002 0x9461288ac486e3) (w 0x134c0ef85590ee1 0x420487d70c5e 0x7f43ba8602898b 0x8044b68589048a))) (q (q (w 0x153c0ef84090ade 0x1d2c3fb877883bf 0x14c600384c50a9e 0x57429884d303bd) (w 0x13d20efc007098a 0x26d20efc1df0c5e 0x22c0448107072a 0x23040a0813d0c02)) (q (w 0xc842c080dd0032 0x32442583310006 0x25d40ae874d029e 0x1dcc284838b167e) (w 0x1ae425685f10aa6 0x1dc40ef80070826 0x4003810f0002 0x38c35c84868003)))) (q (q (q (w 0xe2c59f89750002 0x1c0ef86110be2 0x628484090826 0x400380a713c5) (w 0x3f419889d28007 0x43e47e83511096 0x12543e58a8b0715 0xc58c415d800e)) (q (w 0x228a001c0070002 0xe2e01181df94da 0x71a262c8550d21 0xc9c4c644f59022) (w 0x4b416083188a63 0xef40f6815b088a 0x161c29885710782 0x102412785ad1286))) (q (q (w 0x2592160c0030002 0x16b42b8815b088a 0x157424781de877b 0x2cfc24384ad01c6) (w 0x1c0ae85f112ea 0xc29584090826 0x154439a40e38c22 0x38c00080070ede)) (q (w 0x96c19a884a8a63 0x143a12dc0e11412 0x1e140d285bf053a 0xd4405e80c90e9a) (w 0xe4412d88fd021e 0x123c2568b730ee6 0x25d40ef86a5090e 0x1024003841302ba))))) (q (q (q (q (w 0x38c30880030a56 0x4071876f0a62 0x228410d8544821f 0x71c2e481a58b8a) (w 0xc20485830c5e 0x1de431d82c083bf 0x1c0ef821b8f02 0x1a0efc10f0002)) (q (w 0x608780010436 0x42c1862f0401 0x6204800303be 0xe1c484bf0b75) (w 0x1bc41c884b9077d 0x15c41e1410f87a2 0x43b5407f80fe 0x10020efc7770ed2))) (q (q (w 0x344590421b80f6 0xb06151883884b7 0x2352069c4c901a5 0xf2453c4335879a) (w 0x11fc0f643898796 0x2a121e1c5cd04ca 0x270c13143c9898e 0xf360858b2a8797)) (q (w 0x2821e8c5990c51 0x60c0e940a180f2 0x11fe02a88668803 0xb060a686370581) (w 0x121e2fd84d90c49 0x89e11389c70365 0x6fa25fc29f0bd5 0x18c44e544c980be)))) (q (q (q (w 0x14c625183788a1f 0x154e21284d716bd 0x4022acc25f0529 0x1d4a2e4c0fb15aa) (w 0xf042b9467188b6 0x124c11243c18416 0x12d416246cd896a 0x14044a286bc8dbf)) (q (w 0x1ba617a88f68dc3 0x2532378c9190de1 0x27f439485c90d56 0xd2422045c9869a) (w 0x90612582408693 0x21a2125c14f12a5 0x1aae2e58af10056 0x1d323afc4991575))) (q (q (w 0xefa233c5df08ce 0x1ad437784b50be2 0x14ac3a7875d145e 0x13b424d84930be2) (w 0x5d430546b5896a 0x1cca377c5f11146 0x19bc07b819f0372 0x1a6c22b803b0746)) (q (w 0xcd437a81f303ee 0x1a6452588ab05c6 0x1d3c3ae82cb055e 0x1e9c3f481450e9a) (w 0x7d40cf81b88077 0x1a6c0f1866f03f2 0x2aca0cfc2e30d2e 0x6fc0b289790bb2))))))))) (q (q (q (q (q (q (q (q (w 0x1ccc23387610372 0x5bc2a88b808373 0x1afc32186690ad6 0x18720b7c6810cfe) (w 0x5bc11a81b9032e 0x38407b819f03b2 0x159420d833508ae 0x12643a9803b0fb6)) (q (w 0x1bbc24784930936 0x51c37e86df0fd2 0x1d3c35a852b096a 0x1ccc23387610eba) (w 0x124c24d8871153e 0x25c436f87e90dde 0x14ac3a7875d096a 0x18ec4ee403b8ec6))) (q (q (w 0x1d5c000875301ef 0x24420b7c4670ec2 0x5bc3a6419f80f2 0x1d5c0008753094e) (w 0xec0b7c4670ec2 0x6e61b088468077 0x3bc1b0897714c9 0x6e60d481b90aea)) (q (w 0x1d520f9c5c30785 0x6e63b1803b0372 0x2aca11acb490eb1 0x15b437a83990312) (w 0x2d7c1d385c1084e 0x141405c85150aa6 0x8d42a08a79095a 0xec3aa85750eb2)))) (q (q (q (w 0x19d20dcc1b90ec6 0x6e449b42358562 0x6e601d87550eb2 0x10cc2dd80c10469) (w 0x296c2858b5f0822 0x191c11288a3095a 0xcc408b87570932 0x1a942f8874f0eba)) (q (w 0x10c2060c45b0ea6 0x116c3a984990d9e 0x24f44108366822f 0x45c3ab846907e2) (w 0xfc449e8366822f 0x1264112423588d2 0x15240d882350eae 0x45c2568a790aea))) (q (q (w 0x1d4c1b0875d0182 0xec0dc875508b6 0x2a74314403b8ec6 0x1d32060c5c70822) (w 0xcca01dc03b169a 0x26a08bc6110c62 0x84c29d409b829e 0x28c427441b9841e)) (q (w 0x1c458742358936 0x5343a64367881a 0x12b425a86628733 0x94c206896a8787) (w 0xd04578837887e3 0x2f40108a170eb2 0x1bf40a3894f0b92 0xe8c399854f07e2))))) (q (q (q (q (w 0x1d6c3a780190dea 0x119c3b0874d0076 0x1d4c3d3849b091e 0x86c09740218932) (w 0x253c1ff86fd025f 0xb643168733074e 0x16c4388876302d2 0x28041c88451078a)) (q (w 0x106c010864d0646 0x1d6c3a7875d168e 0x123c1cc874d0076 0x12643a984930936) (w 0x26ea010c74d0786 0x197c12485ef1186 0x12d43b186310f8e 0x841cc874d095a))) (q (q (w 0xf0e0b4874c8437 0x8d430586cd0d31 0x1d3c3ae83890be2 0x12ac097450b89d2) (w 0x153c0a981470dfa 0xf0c2438733074e 0x1d8c318836b05b2 0x13b427483e90a16)) (q (w 0x1d6c22580210436 0xbb423387610076 0xf0a010c3990e9a 0x15e40ba412f89be) (w 0x29e43f488a30c16 0x1d6c09787630be2 0x116c3a984990076 0x1bd2097c0210eaa)))) (q (q (q (w 0x94c20680831372 0x54e0a386fd020e 0xac42dd803f0649 0x140454a8a63128a) (w 0x296c27186b10a96 0x228c30581fb13f2 0x126425884b70be2 0x1cca01fc9cf07f6)) (q (w 0xfc3b182d9022e 0x12b409e814102a6 0x116c0778753025e 0x1d3c3ae80210eaa) (w 0x119c3b0803b0eb6 0x861cc874d05da 0xfe23081f30525 0x5ba08bc06f0801))) (q (q (w 0xec0f5412f8042 0xee3a680210eae 0x18ec19987f70e65 0x1d5401d86710e9a) (w 0x860108757025e 0x26a01dc56d0b4d 0x11a41e5409b89a6 0x54e20484f4825f)) (q (w 0x28020b7c3ad1129 0x424407417584ba 0x108415e80ba83d7 0x20c39381ed0dae) (w 0x7ce09c8087010a 0x86e3d380eb0dad 0x97631684e10e4d 0x1dc091821b03e5)))))) (q (q (q (q (q (w 0x1ec08c814b00f2 0x131c26887268233 0x7ce0768a928247 0xac626e84d70e4d) (w 0x46603c88c10231 0x16404ac09507cd 0x5041b482230452 0x1b5c08580ed0026)) (q (w 0x1dc0a589090256 0x1ec15880850232 0x46c0f9813a857b 0x1ec0a582b1057a) (w 0x4ea0f9c08500ee 0x27a09dc11b0436 0xf9a10fc3f9043e 0x1f3c2ca822d012e))) (q (q (w 0xaf603b821a812f 0x27a026c04d0129 0x874026805907aa 0xaf40a082230452) (w 0x4ac36b810b0026 0x1ec0a5813b1212 0x136042811900ee 0x52c10e821b02ad)) (q (w 0x128c29f405980ee 0x24c0258956812b 0x24c02c809e8127 0x48c12e81f3010a) (w 0x25439383d707c2 0x13403d814b0232 0x1343d386d6809b 0x86c09c404d80ee)))) (q (q (q (w 0x7b408488c100b3 0x21c03b8079009a 0x52c08c80950e4e 0x52c02c404d80f6) (w 0x34436b8083022a 0x1e44608077009a 0xb6c1268aae809b 0x16605e88930536)) (q (w 0x1e8409189a90f75 0x1ec15887af009a 0x1dc02687a100b2 0x256a02cc76f00f2) (w 0x17fc0868269024a 0x20c39381ed0dae 0x1ec03c8087010a 0x25a049c05900ee))) (q (q (w 0x1ebc10f87bb1682 0x3b4024805500a6 0x7b406e87270dae 0xd2c0a0810b020e) (w 0x1e40a58093027e 0x1343d0807700f6 0x13603c88c100b2 0x1c9a02cc2ed0edd)) (q (w 0xf5c0948483076a 0x4fc09c809d015a 0x1dbc16a8085047a 0x164083804d0296) (w 0x2163fe87ae80f3 0x234445f838909d1 0x137c3e78433082a 0x1f2448682cf010a))))) (q (q (q (q (w 0x1c9c1d284ad0f0e 0x21c3d086950f76 0x120c01080bd01a2 0x49c09e8139091e) (w 0x1e4059812d0ffe 0x1340a5810700b2 0x1660d68794809b 0x2a9203cc0d71001)) (q (w 0x195c21b40858192 0x16b411483d88127 0x111204bc3050b4a 0x12b40b440ed8612) (w 0x46626383cc822b 0x20c2073c0e71409 0x4362fd84d5021a 0x2a1a091c2cd13c1))) (q (q (w 0x1c7c2204125875e 0x2cda093c48f0c0a 0x1294412412989aa 0x4fe1af837c8277) (w 0x2a1a0abc01d0ca1 0x10dc099816b02de 0x16c45898607115e 0x6b639584990b72)) (q (w 0x7ce09e83e30271 0xd3427680a309d5 0x51c46283ed129e 0x87614d80208437) (w 0x91a10fc2590739 0x3b409842238492 0x1c0c35080bd0f46 0x8a639d87a102da)))) (q (q (q (w 0x32439e87030f5d 0x56c31d82290002 0xef40f5812c8453 0x159411489e301da) (w 0x12a403e86e703ae 0x102431d82a102b6 0x1d41358ad9067e 0x246048802080fb)) (q (w 0x129407b407d80fa 0x4203ec07d03d7 0x18ec177840f15de 0x11040148946847b) (w 0xd0c2378011093e 0x91e31d846f144e 0x284c126c0c9115d 0x43d5425d8f3a))) (q (q (w 0x8ac1a542698f72 0x25b42d18a39101e 0x228c30585650596 0x44268855d091e) (w 0x3c204863b064e 0x9a417681550be2 0x2b6403e823d048e 0x9244c5860080fb)) (q (w 0x182c1658319047e 0x1e44268855d091e 0x18ec193815505da 0x15941988b32847b) (w 0x228c21b88af048f 0x13442ae848f04ba 0x8f400080c91436 0x29c2f886ad0042))))))) (q (q (q (q (q (q (w 0x18ec193826902aa 0x43c840a78812 0xbbc2078aef1436 0x522053c63b014e) (w 0x4c00a83290656 0x1ab4010423d88de 0x11bc31d8a9884bb 0x12c02482968563)) (q (w 0x8f40aa82b0857b 0x127c07b423d814e 0x29e03e80a7047a 0x29a11ec4c309e5) (w 0x11bc09d40a795b2 0x1ec400087a28277 0xc1644580208563 0xc9607580e50729))) (q (q (w 0x250c111819d0b2d 0xa84127800b08c2 0x8a2005c3930c76 0x162c2d485650782) (w 0x12a403a831905aa 0xbbc4be802102b6 0x278c31d84890812 0x6da0cec63b0912)) (q (w 0x12b44908a7904a6 0xe54088813d0272 0x23340d781b103da 0x18ec0a9822304d2) (w 0x55417683930812 0x10142d44111864a 0x1f6c1d08565095a 0x67418c82690596)))) (q (q (q (w 0x203a09cc4090c76 0x44409c82531276 0xe4c00582ed02aa 0x29c56c81eb064a) (w 0x105445f400b80fa 0x5b4219843702de 0x234430588af03f6 0x2674010407d8be2)) (q (w 0x4465198020814f 0x29e209cc69705c5 0x9d20a9c4b70afa 0xb3c3ed819d83f2) (w 0x6b606481ac836f 0x15aa08ec11d1351 0x7ae1d583ef0d92 0x26f20fcc23f0abd))) (q (q (w 0x841278223829a 0xbb40fc82228453 0x9a6010807303f3 0x256a0fcc1f90041) (w 0xa6c111880f03ce 0x2a0c16982ed04be 0xa6c114826903f2 0xb8a0f3c02104be)) (q (w 0x123c1bc41f9903a 0x8a60b6824c8447 0x1a0c4a783af06ed 0x284c383848b0e46) (w 0x2612134c73d0f5e 0x78c09c429b8936 0x12d436f87e90273 0xc964b8876a85a7))))) (q (q (q (q (w 0x1094146c28d08b9 0x11b41548b4906c2 0x1de417289b5064a 0x174c44d89bf0b0a) (w 0xaa62828ab10aea 0xc964df84750ed9 0x26fc1928b0b0ed9 0x49a154c2a90ba6)) (q (w 0x5b43f98703017a 0x24bc247886c824f 0xbae1758958864b 0x227a013c0270041) (w 0xb043b6433385da 0x269a1b4c9290697 0x11c42048627170a 0xd2c31a84750552))) (q (q (w 0x1daa154c3690546 0x1e721a5c7791682 0x1daa1b4c7ab12e2 0xda41bbc0c91352) (w 0x226c49380210582 0xaa42df8ab10aea 0xe6652883698baa 0xa1e15482870519)) (q (w 0x17041cc85e11032 0x179a146c3690b7e 0x1794236828d11fe 0x112c1bb4369851a) (w 0x179c1518369100a 0x249c010828d0bca 0xcfc55f428d8552 0x267c4da859d0db6)))) (q (q (q (w 0x172c2128ab10172 0x24f414686370552 0x152205cc46d06c2 0xb42ce8443050e) (w 0x24f405c89df0db6 0x18dc154846d06c2 0x6c430e402d851a 0xa7c47980208173)) (q (w 0x175c1bb80208363 0x1dac15481b10bd6 0xa3431b8769005a 0x844aa87e48363) (w 0xd2a143c4b511e6 0x18dc154862b01ba 0x6c42f18287051a 0xb43b582a90ed2))) (q (q (w 0x2af20d8c28d0c6e 0x1e457185cb133e 0x1e9c05c86da850f 0xaa4016876b050e) (w 0x18dc0d885d508e6 0x175c25f402d851a 0x18ac01687788173 0x1f12016c28d0c6e)) (q (w 0x1a436e41b191e6 0x12bc4e0428780da 0x4455e8348851b 0x4de21081368547) (w 0x202a154c4990e75 0x1a3c010433f87a6 0xd2e160876a8693 0x28ea1b4c2c10ed1)))))) (q (q (q (q (q (w 0x14bc304439989ae 0x15cc4b6439d859e 0x1a44429822103ca 0x165a1a7c409069e) (w 0x51c37f87990472 0xb6c0104239828a 0xe865a885e485b7 0xf243598a990c05)) (q (w 0x12cc27443a79646 0x16a42f78888876b 0x119434e43bd8c42 0x293401043c38956) (w 0x181c28880228797 0x1822011c413167e 0x16a431185650bde 0x28e416582d50b16))) (q (q (w 0x29121e6c2530c62 0x14040a388dd11b6 0x1bec3a089e3168e 0xf340eb87430836) (w 0x180c1ff80cd0676 0x1d1439b836b0c5a 0x8424d849305de 0x123c24c873b1466)) (q (w 0x33608a82c10e92 0x24f41e1812904c5 0x277c57186d301d2 0x33439e841f08ca) (w 0x33624784990e76 0x79a074c4e1135d 0xec439e811591e6 0xf0e40789f28253)))) (q (q (q (w 0x1bec51c807b11bd 0x13b4274814707d2 0x5a41b584ad0c06 0x1cec316814d0c62) (w 0x1d2c17780cd0252 0x13f4267827880f7 0x16f44ca40cd89f6 0x33623780cc8253)) (q (w 0x1cec0008ad10e79 0x2032066c409019a 0x2c8c06642798ade 0x1d2c03d873f0c66) (w 0xe9a03dc2c10e92 0x1cf4071873b08de 0xb043a4863b00f6 0x85c39f40cd95b2))) (q (q (w 0x3240f340e3819a 0x38e3a280e3127e 0x85e05785af03d9 0xe9e32c89fb13c5) (w 0x2bdc485858d042d 0x1bec129808707ea 0xfcc066873f028e 0x1264071821786b6)) (q (w 0xf140a683a70e76 0x33439f82c10e92 0x1a5c37181f886b7 0x21c434586870a96) (w 0x25c427687f50926 0x2bda0fcc7e90dbe 0x1bec12980870afe 0xb840fc8145028e))))) (q (q (q (q (w 0xd6c39e89150fd2 0x1cfc30887450e6e 0x1ec1608749019a 0x21c21adc3f3078a) (w 0xe9e22b828d0a5a 0x17c459f815d0715 0x13741ad438b8932 0x94c0838af6879b)) (q (w 0x51c06e86fb03e6 0x7e41d382e1028a 0x25c436f82350fd2 0xf143a287370be2) (w 0x1cf41ad84ad07e6 0x33439f807b079a 0xc320fcc2c10e92 0x19340f3881d02e6))) (q (q (w 0x1a5c3718b4705c6 0x1a2c343839110e2 0x1fa420d87450e6e 0x25c425a85f1046a) (w 0xb4a1adc07b0dbe 0x17dc57a88630566 0x17c41ad86cd0926 0x1cea159c07b0e8a)) (q (w 0x1b843a189fb01c6 0xeac25888bf1052 0x53410b84f109da 0x13743a28737059a) (w 0x17c41e282b30e7a 0x7e443188a303f6 0x79c066873f00f6 0x2b8c41086d281c7)))) (q (q (q (w 0x1374154846501ce 0x1cfc1e282b30e7a 0x38e071848f019a 0x1caa073c7e900f5) (w 0x197420a8209014a 0x12440fd867b1052 0x12644518647046a 0x1d1439b80e70c2a)) (q (w 0x15e42bb80cd0e7e 0xb340f340a580f6 0x7ec2588737128a 0x126445186130c8e) (w 0x42c2e840e780f6 0x12b407383a50c06 0x33439f80a501c6 0x39e2898436814b))) (q (q (w 0x228c0f380c9049a 0x1ec066873f0932 0x1d0c2ba89370e82 0x93416840a5814a) (w 0x22fc34685130d26 0x79c46581fb02de 0x263c25b84b1055e 0x17c44518a790c8e)) (q (w 0x1d1439b80a50932 0x29603d80cd0e7e 0x220c20983350715 0x1cfc052873d000e) (w 0x1ec1608749019a 0x8d42488828814b 0x1cdc39e89150dbe 0x182c0fd86110e8a)))))))) (q (q (q (q (q (q (q (w 0x7e603d85f10c0e 0x2542ee83b90c05 0xb340108547029a 0x278c2808a63128a) (w 0x12b44fd88210e86 0x1a2c28486af0d32 0x1d243a28737117e 0xb2c071807b0582)) (q (w 0x119420f844b03f6 0x58a104c0a50e76 0x159c30187410946 0x38c0fc8209074a) (w 0x181c30580a50e76 0x1ec2f880cd0e7e 0x1b0c0a389ee82c7 0x13a4248821903c6))) (q (q (w 0x12c44268a7909da 0x181c30581fb0e8a 0x1ec2f880cd0e7e 0xe2425b84e883f3) (w 0x33439f81f902c6 0x94c57b416380f6 0x1cfc1ff81470df6 0xfc437d41f9819a)) (q (w 0x25406b86d3028e 0x1cfc48481f90c06 0x29439d80e3019a 0x51c37d4209829a) (w 0x8fc2b285a7081a 0x82416582d50c12 0x12dc5178a790aea 0x58c247807b0be2)))) (q (q (q (w 0x2ea104c0cd0e7e 0x2ee068825b0b86 0x25441982dd0101 0x1cf210bc397029a) (w 0x3ec0308a0913be 0x51c10b80bd0202 0x2ec36983f10df6 0x8241c884210216)) (q (w 0x1d1424d87370926 0x123c066873f029a 0x2ee052873b02c6 0xdfc028836310cd) (w 0x2f4173810100b6 0x217403f81f90da6 0x180c1ff833b0d3a 0x53403d86110176))) (q (q (w 0x1cec0b1848f019a 0x14655b80e3014a 0x14203dc2b30e79 0x82403d846515c6) (w 0x33439f8163091e 0x14639a80a50e76 0x8203dc0d90041 0x23ac01040a58172)) (q (w 0x2ee24984ec8173 0x194a066c301090d 0xb7c01040d9820a 0x4160bc802081c7) (w 0x820b1c2810041 0x1f940104179850a 0x82613f802083f3 0x8210bc29f0041))))) (q (q (q (q (w 0x9ec010427f8506 0x35606a802084f7 0x82067c0cf0041 0x177401042818bae) (w 0xa162ed80208507 0x8214fc2a70041 0xa74010417f82fe 0x97e12f8020853b)) (q (w 0x82130c2610041 0x60401042a785ae 0x61e0c380208303 0xaaa0c5c18b0041) (w 0x9ac0c642a984d6 0x6561358194831b 0x820c7c26b031d 0x220401042ab91b2))) (q (q (w 0xace4938020855f 0x82168c97d0041 0x266401042d391ca 0xb764f6802085af) (w 0x8216fc6b70041 0x1aec010416182c2 0xd8e53d802086b7 0x821bfc5030041)) (q (w 0x9ac578438992de 0xe5e5a280208717 0x821d3c8150041 0x1ed401040db81b6) (w 0xe3e1c780208757 0x8217dc2fb0041 0xd1401043b9915a 0xf3658d8020868b)))) (q (q (q (w 0x821eac26b12e5 0x9ac2fc40418082 0xf66555802087af 0x75a039c0730041) (w 0x156401041d784d6 0x9ae13586aa8043 0xf8600f801d11c5 0x17c430c833f0fd1)) (q (w 0x3ac07286e4867f 0xb5418488ec87c7 0xfd606289688613 0x98613082a704fd) (w 0xa9e20f846509b5 0x5a21fcc14f1191 0x1f6a1fdc7ab14be 0x59c16781bb03ea))) (q (q (w 0x1006039802683eb 0x1016252849f1369 0x103e12786311415 0x110e0a682cb11dd) (w 0x192a222c2070319 0x17c0e0445b8e46 0x119e3188ac688c3 0x18c417a814d0591)) (q (w 0x1c1c1f48b5488e3 0x286a248c7990b56 0x101e2038b2509b2 0x9942fe82d512b5) (w 0x11c61778471101e 0x2f413482230f39 0x51c4a78a6109da 0x9a639e854f0e0e)))))) (q (q (q (q (q (w 0x1a7c16588790611 0xbbc3188a39080e 0xc2413481e68613 0x2b84256823f0f5a) (w 0x162c31185ef0b8e 0xbbc318800b08e2 0x8fc5a687b0847f 0x262415f423f8ed6)) (q (w 0x8fc20782d50b16 0x8fe3b5863105de 0x1dac11f82c10f6d 0x149c1058038847f) (w 0x9ac57c420b8312 0x9a61a0806f0052 0xc261c982e506d9 0x261c0358b150025))) (q (q (w 0x172c210838b065a 0x176421f891304b6 0xfcc40d44078682 0x108c56e838b065a) (w 0xfcc09f440f8682 0x51c42f413f8026 0x1bcc1be840d002e 0x2be405e80d10656)) (q (w 0x4fc253848f081e 0xd0420384ab0946 0x10fc1348386887f 0x9a61a084070946) (w 0x2b7409f83450735 0x217457c81370b96 0x9a402085d900f6 0xffc59c40418682)))) (q (q (q (w 0x299c38a4137827e 0x51c38388a50c5a 0x9a603d8530827f 0x4fe232813f09e1) (w 0x22941c3c07b07b1 0x1d9a1ecc341028e 0x1c4436f81b70d32 0xde438a80bd0be2)) (q (w 0x11e4210849b0c5a 0x1c1c38688a5168e 0x16427381470e1e 0x119424783d908e6) (w 0xffc1f9813f00a2 0xf6602083e9081a 0x253c38384b50e29 0x2f4277862d122a))) (q (q (w 0xf64247842106f2 0xffc1f9840d027e 0xf66020846507d2 0x287c43484450a3d) (w 0xd042ec83d91686 0xf2a1ecc3f307fe 0x2d0c0098015065a 0xf641c383f307fe)) (q (w 0x1041a0813f091e 0xfcc1ff840d07d2 0x2cbc2cd8542827f 0xd042ec813f0a0a) (w 0x29da09fc04106e6 0xdce09f804106e6 0xe1e25a88270ed5 0x13bc0a2831d0471))))) (q (q (q (q (w 0x18441f983e9070e 0x1f6c165859f0b42 0x25d434c431d8aca 0xa843b543878922) (w 0x9cc2dc8387096a 0x124c1bc80bd063a 0x228c3ed848f0936 0x11cc02c846506e6)) (q (w 0x4fc0c081650082 0x167c2cd85a10aca 0x1c340db829a863b 0x13bc5078147017a) (w 0x299c25a8971091e 0x51c53885ce870f 0x171418683870e0e 0x176418e851f143e))) (q (q (w 0xffc20683e908ca 0x1641b9834107e6 0x6040b2804108e6 0x18b44da431d827e) (w 0x2f411143878542 0xffc1c342239046 0xc7401b813f07e6 0x88c13a4387885a)) (q (w 0xf2e47089b48447 0xf6631882f5105d 0xf644da84a30795 0xfcc1ff82230596) (w 0xdc09f818102ca 0xc761c3842d063a 0x173a1c3c2f90c45 0xa8411c43d9895a)))) (q (q (q (w 0x74c1c383d909de 0x287c2d0859b0b3e 0xc7443485230b8a 0xdec1f983ff07d2) (w 0xdcc1a0813f0b02 0x108456e413f8082 0x69c37942398846 0x1db41278859022e)) (q (w 0xdce05e8530863b 0xdec18e82a10ed9 0xffc1f98239027e 0x28ea1c3c04108de) (w 0xfcc11c813f04d2 0x9a6020846f07fe 0xb143b382cd0271 0x1f1425687e9036e))) (q (q (w 0xbb4316810b027a 0x3f40a2876d01ba 0x9a41b9810116ce 0x1efc3c1873f00ca) (w 0x1eb420687091476 0xfcc11c813f08ca 0x4f6020846f07fe 0x9a625180d106f1)) (q (w 0x4fc51d813d070e 0x11bc1ff83f30472 0xa8418e413d8082 0xde406b86f300d6) (w 0x11bc3b684a304d2 0xc0c31e413f8082 0xa7c45c81ed10ae 0x176403d838f04c2))))))) (q (q (q (q (w 0x1604020846f08e6 0x60443485c50682 0xa7e035887a84c3 0x98451d431d8736) (w 0x10423781810eea 0x3441cd4261827e 0xd0409e829f01ae 0x93c31885aa870f)) (q (w 0x1f141c7c5890eda 0xe1c1bc848f1146 0x1dd42918a3b0aca 0x11bc09f813d0682) (w 0x4f41c743878082 0x256a1c7c04108de 0x263c1ecc1ed05c2 0x17142e685750b1a))) (q (q (w 0x228c2b2851f0b4e 0x93c0688379091e 0x1f1411182cb0eda 0x11bc13085810bb2) (w 0xa7c1cd81650082 0xe1c0c18341027a 0xafc4064223871e 0x15b42e6876d049e)) (q (w 0x88c51d898705ca 0x11bc09e85d9027e 0x103c0c0413f8082 0x108443489870bd2) (w 0x4fe2ec813f0b96 0x213c1658a490551 0x11543e280dd0fb6 0xd441ed83dd10ea)))) (q (w 0xc41c08565133e 0x261c56e800f0416 0xe2c13588690a3e 0x108c210843b0872) (w 0x17642e384110b96 0x1eb409e84730682 0x104237813f08ca 0x63))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123703179010133),(1,2474706541639984282934696663859250),(2,20272877106370138091793196425368715270),(3,66527433515093),(4,136349576364152),(5,15101075577),(6,490943490231140372),(8,119860593524869),(9,119860593524871),(10,119860593524883),(11,657604719426961424),(13,468400752277233669),(16,101166211055668),(17,302089107283003952454703890501),(19,1026874047126208553),(22,2040039),(23,722987208043732520057752944644),(24,1031441426816958517),(26,9187469459386929922181),(27,139649050722388),(29,1071982619355881648),(31,8449478084953011200150),(32,15369699541),(33,9150521906049252991096),(34,262474119405294048980687765580),(35,3837314625581896466439),(38,125354191757412),(39,876630),(40,1376296),(43,896320791397974151),(44,16644776003),(46,17593662578695),(57,15504023604),(58,15101075640),(60,1098997070630109317),(61,14295408692),(62,2576128490760520793405639545397268),(63,990906280989720749),(66,53332018692149),(70,224854356213806),(71,88859885128365020432351272),(72,15101075508),(73,110016271425549869557055508),(74,986405429000274068),(75,77380624464301680483623097),(76,12396648917279309037584),(77,140202833780944),(80,95118494408840),(82,16711876660),(83,14429986868),(87,999887088206897294),(88,8707894651365021622478),(89,846764701010518156),(90,8275485590898055752009130818682912),(91,15503909077),(92,136901949571124),(93,53332622925856),(96,9408911450314413629510),(97,50583239565331),(102,17181958363),(103,10000425012),(105,9187491979584291397839),(106,10000310324),(108,145691330953243),(109,8117526774614909304884),(113,12684992564),(115,4021845122214286106644),(116,1148540514217558056),(118,9445773422610492137657),(122,123155436830816),(123,123709823819969),(130,95119098552372),(134,9408830389920846110852),(135,1010197459362812227416389943362),(136,14295769140),(138,106109382352981),(139,1031425481550143621),(140,137454054760658),(142,69825498636373),(145,6174498869),(146,490947339595644932),(147,534854476256143907571915726889),(148,1130524467044843668),(151,8302034752147771941024),(153,454892702778335252),(155,119861264547975),(156,477416199010238508),(157,123709353992340),(158,15369674961),(159,125908376952928),(161,8191210135129613820046),(164,123709555261636),(169,69825498570799),(171,19948751929810361037955078),(172,468430991934496847),(174,66526561099861),(175,1121517267924459668),(176,136901949448244),(177,9002839868169239298100),(180,17114579137),(183,8187912261),(186,2109578592655568337670221215186950),(187,10773348927599370608644),(188,101166680678452),(191,92919806599220),(192,125905424130100),(194,32040297616812779986280454),(195,125905692565556),(197,125905155432500),(198,774711505958502453),(199,1026915284316102709),(201,106114214838408),(202,1026915284114505781),(205,4464575992130506661895),(206,490925348289355796),(207,936843840987472014),(209,828758550046113927),(210,9408970011955728621740),(214,53332018634793),(216,9371954865036054929461),(219,69822545502228),(220,468430990793383983),(225,8707894634869595381927),(227,1148544913673683120),(234,468412297619251205),(235,69219120677191388044263477),(237,1098998720098902212),(238,17114800341),(239,1117016417009041600),(240,247613700556247612757293187076),(241,1769972931565568044),(243,1581108),(244,7674633752568625463432),(245,4021840612566875078672),(246,12483674284),(248,869295894830612630),(249,932349587209011350),(250,4685941398223551012902),(252,104465953898548),(255,12819341489),(256,140753461969069),(260,9002857885867223187508),(264,122609976475774),(267,16711622708),(269,262472608174219032052875010052),(270,12953526324),(271,549493036447866899),(274,572015433101312052),(275,72241804161104485893341351),(276,454914145603985449),(277,131401304367238),(281,14610298719827592028177),(282,67076719624269),(284,117112150016204),(286,1153045214430716119),(287,17114513494),(288,12483698833),(291,125901396811813),(293,1153045214162190541),(294,50583239565348),(296,936862533289246865),(301,1098999269854716051),(302,140750441676852),(303,1466420),(305,119861197504711),(308,1031444725486993555),(315,9150449856153273024662),(316,569521636749221246274945532077),(317,846777896022474804),(318,544992186539229222),(319,9002857882567748780084),(320,16712114228),(321,16443416628),(322,16443547700),(323,1143994579432841342),(324,127008962683053),(325,9445881521098123059351),(326,53332421566486),(327,544996034964398118),(333,314470321470447075263718572076),(334,12416524340),(335,936862535101259911),(337,8043753310768690528389),(339,140202162692303),(340,1116998273120665653),(341,105565801267252),(342,9408708776786176376977),(343,136900204724276),(344,8486515701484524347494),(345,17181909044),(346,486439340780929068),(347,572010484829167648),(348,468400752277356561),(349,119989097627480888594022404),(350,104465953792135),(352,2040001),(353,77077212210552893074104390),(354,8523595823),(356,9445602264932790157472),(360,140200685781044),(361,9002839868169843277876),(362,12953559214),(363,14429610036),(364,140200685936800),(365,12953559092),(366,1098981674178478132),(367,959367887646474292),(371,12953575596),(372,140200686117036),(373,1040437629144154287),(376,495453140528439366),(380,17114325164),(381,140199410892852),(385,140204511453359),(386,140202632290356),(388,9003042549946432151686),(390,3959857188),(398,7674777887549521281156),(399,80273342496835),(400,32040223973969267557703684),(401,262474421489161483201370275844),(402,65289853040595266313822249),(403,140752589643984),(404,108311694327940),(405,109411205955716),(406,116008275722372),(407,124804368744580),(409,106115221471367),(410,8523472967),(411,1459212463857246212),(412,1459221259950268420),(415,314468810054886610900305330238),(418,125909249073204),(419,9150598491986426708088),(420,12685000756),(421,16711860310),(422,47831507533831),(423,633902075390189448031935037644),(427,963875881494577237),(428,1468229558850871302),(429,1148524020200898612),(433,140202162454580),(435,1031441425945141393),(436,16711843924),(437,17114456257),(438,1035945575865442438),(439,9003033546046249164948),(440,1148520721666113702),(441,1031444725486993429),(443,963875879883808821),(444,1031445275242807444),(447,125906430828596),(452,1031425481684066356),(456,15053020595190753755202),(458,112709740839044),(459,1031425480744665140),(460,8265145765950108827744),(461,113809252466820),(462,67073766473773),(463,120406322233476),(464,9445854484106793640086),(465,12953395335),(467,140199611998260),(468,57181383303245),(469,864782397987602484),(472,17114521793),(473,1071986467445186736),(474,436899747228942415),(475,140753461944496),(476,125906699231284),(478,77380661366792630117466204),(479,13503588686185123004494),(480,15906668685),(481,140200686092474),(483,140204176105638),(484,9445746396066469290144),(485,9408830384972439847104),(486,1126034062429536308),(487,140204444647639),(488,9482775009246549098686),(490,851272699623800885),(491,92370050850869),(492,9224218811452934684735),(496,382835106726879237),(497,117657878691926),(502,53331481591825),(504,106113610686599),(506,29140413915141),(508,140752589668557),(509,968390481070243924),(510,4095636594410358423596),(512,1040384846008320041),(514,1013431426489106624),(517,3689691127350883926025),(519,69219046912736390414368821),(523,50583239294995),(525,6308945939),(526,2150158273189152981948456065581074),(532,140202699489376),(533,1148555359436914881),(535,15101255893),(544,990910679573102740),(545,106115221553213),(548,9261364524272049627284),(553,1842008535035191302),(557,1002762867692794542328811503620),(559,15100371030),(560,468400752277356551),(561,17181450424),(563,9408708776786176442543),(573,1148554259388268664),(574,52232909922324),(575,628941247698974383220416692359),(579,140754602909886),(580,140752857964720),(581,463926291520200745),(587,140203236565190),(605,140203236532443),(608,164714279950016639465063052577125869699076),(610,1153052361793077445),(612,468400752277372935),(633,1153045214564942039),(635,1099005318041018564),(636,53327656263688),(643,15436906723),(646,4021845122763840700453),(647,1148544912532709552),(650,15504023759),(657,129757741613220),(660,130857387319462),(665,118210453455014),(670,10133602312),(685,123709488251087),(688,990895282853200005),(689,134702926594214),(704,125907236135081),(711,1148544913740849359),(712,140203236565167),(713,125908847075475),(715,1144045712428351662),(744,122060220670106),(768,999894786331902102),(774,1153061709118496958),(790,17114554581),(796,122060287959238),(799,1751936540138848260),(800,999903581619536019),(802,1787965337157812228),(803,67076719550524),(804,1751958533056086060),(805,1823994134176776196),(806,1842008532686258180),(807,3557064723),(808,19948751844240868136501252),(810,4058752127206894723113),(813,3219739),(819,486439340847964181),(822,1040435979876663446),(825,3350823),(827,140750441873584),(828,1783483730447679532),(829,1819512527466643500),(830,1842030525603495980),(833,486445391383175204),(834,6174416941),(835,14352044320389790793794),(836,1153052361792815276),(848,544994935452770340),(849,9408956501705730130040),(851,3252549),(852,3318085),(856,3252551),(857,8302007727800557510816),(860,4685945929314257789010),(862,38387896273771601955930159),(867,1035953266741813289),(869,3318111),(871,122060220710995),(872,80273342496875),(874,1153061707843354796),(875,1026900988382969956),(876,954843394345042004),(877,105562915258500),(878,1143994578694602878),(879,69825498636335),(882,963850593599782998),(884,140203236507841),(886,1035908187637710950),(888,13540410107939457957927),(889,1008886589873487968),(891,9150346260715983110264),(892,57181383041069),(896,1144020420103487504),(897,3984965149811403989012),(904,572024229798355023),(907,8523364153080813461596),(908,1153061709118423212),(909,9150242661430939549736),(910,140754200338657),(912,4464575992129231691817),(913,468430988847120391),(914,140203706032305),(916,3099395315890183536646),(917,53332018872340),(918,932354537024651418),(919,9445746396616225063105),(920,15101239489),(924,257522056647699677509469937670),(931,119688342114800850189107244),(936,2150098844208105591415719610859524),(943,53332153114692),(954,15369609380),(958,1117012568181407864),(965,7969952820925654245509),(967,876636),(969,140203236565161),(971,1116972980930379896),(973,8043699247229109936261),(979,1745043),(992,8486475169086804394118),(995,140202632290476),(1000,1010191112170163809142314369041),(1001,122060220711059),(1005,8523710524),(1007,7231862348606625349765),(1009,463924093772251215),(1011,3837386691973973352455),(1012,8523595838),(1014,122060220498065),(1017,486445941139406884),(1018,53332622811168),(1020,51682885394454),(1027,119309897498708),(1028,136350247354464),(1029,262472306053458114634320543810),(1031,12953534641),(1032,140203236270257),(1033,118209849376915),(1035,8117414164831204016276),(1039,136904298914002),(1041,50581561843748),(1044,262470492037476332793191841836),(1045,1148555358832640172),(1048,118210855846020),(1053,46733808074805),(1054,454896551270359060),(1055,77380661420840224095264902),(1057,118761551667347),(1060,29140413947945),(1061,47834460618772),(1062,69825498669118),(1064,46733808001044),(1065,1144045712428294318),(1067,140751381332143),(1069,9003029042996780089491),(1072,869299194305118384),(1073,8523579452),(1074,7121298997547969659040),(1075,628941247698974383220416757902),(1076,125909249728676),(1078,454914143926263849),(1079,572010484829143110),(1080,274854729019115366590001463342),(1081,140204444647640),(1082,1148555359906676908),(1083,2150190453584585897409895756611588),(1086,67075914219597),(1090,906210194384796718875747663942),(1091,81919790981188),(1092,15905800284),(1094,122606351818844),(1095,544755279439118145865489973380),(1096,3837377660034230853670),(1099,7674777876553801015432),(1100,9445804942310728138925),(1102,140754200223957),(1103,104465954029703),(1104,140204578291884),(1105,8523710556),(1107,120411020517526),(1108,8523210791),(1112,67626139820052),(1113,7969961829224419688456),(1114,123314344747336098625716290),(1115,7248248883),(1117,8486358059002610696360),(1118,15089828501748025819153),(1119,269902968788186869195566759980),(1120,1564844),(1122,53329065590801),(1127,16845209692),(1128,59379802611732),(1129,7248511027),(1131,11678351515),(1137,382843355278901268),(1139,46732801359908),(1140,9445881507354093674656),(1144,1318928),(1145,53332153114677),(1146,3837377684774584492037),(1148,1148555359906652350),(1149,127006345150599),(1152,16711852216),(1154,572010485164728352),(1155,29139205685253),(1158,50581561843732),(1159,572010484829044787),(1163,1126034062429560979),(1165,140203706269883),(1166,127006479278120),(1167,17181909205),(1169,1769950940997263366),(1170,15906349148),(1173,9150233644879728345108),(1174,1013430876867526816),(1176,8818579613909079687364),(1177,140200082030758),(1178,936844940499099784),(1179,130857387729111),(1181,7600914345112611504272),(1182,118761685827731),(1186,314470321470415540720478142508),(1189,797194311400980488),(1191,53329065574417),(1192,15503999111),(1198,1148524020201046182),(1201,1153061709118496990),(1203,9224412471734738190486),(1206,140753327890608),(1208,69826371133527),(1210,69824827506767),(1211,14966317166),(1216,74960522056522572440608804),(1219,134155788370125),(1220,1153061708312854707),(1223,8523726910),(1224,614084758006532751171349807224),(1229,1837514832556367876),(1231,15503999183),(1233,1148548762098712766),(1234,76775939671074799968993350),(1237,995365343147515936),(1241,88859885128367218314510342),(1242,119860593524928),(1244,936845490254913669),(1251,936857587298918535),(1252,2576128491667288936085707345477676),(1256,876604),(1259,486445941273698372),(1261,140200686092337),(1263,118761685926023),(1266,1117010915222388856),(1267,69827176046639),(1268,8486511172590022500448),(1272,1153061705292939440),(1273,140200686092464),(1274,743151115872550920),(1275,3910970979345800421392),(1276,32039854998555396720312336),(1277,127008492937429),(1278,3099395315889445421062),(1279,1013430876934627488),(1281,1022421580360491158),(1284,1842020080779714564),(1287,1022438075987951764),(1288,468429892825489444),(1290,118210252128422),(1291,468430992873914404),(1294,139648111247486),(1295,124809201172684),(1298,572010484829118496),(1300,140203236540631),(1301,130855843766437),(1302,108864805675144),(1306,8191322758108934307848),(1307,2150170653798176453410861072367660),(1308,1153027620231151761),(1309,1008926177124515936),(1310,1148555359436914878),(1311,468429889805295621),(1313,140203236311206),(1315,137451705696443),(1321,136354073288824),(1322,423386198426525717),(1323,9445881514501657575622),(1325,119688342092277903713206338),(1326,15503843494),(1328,53332622876704),(1332,1062975419295572101),(1333,118761685926095),(1335,127008962683044),(1337,118760544542855),(1340,8523726942),(1350,468430992672694351),(1352,1148538315999994054),(1355,631416522428763731119649030182),(1356,1153045214162182304),(1357,1035950524204638342),(1361,32989308690452),(1363,119687567288493311217205314),(1364,7674638263316085088392),(1370,140204444647608),(1374,121510330744965),(1377,7248240693),(1380,140203236565207),(1381,1035925232349929606),(1382,69825095983126),(1387,1824004582758588422),(1388,15101255873),(1392,1153061707239112879),(1393,120960776315013),(1394,8191250689517230932103),(1395,81920126165009),(1396,544991084745760809),(1397,69825498636355),(1399,1153061707440578750),(1402,67076383744045),(1405,29139809861637),(1406,14227628085),(1407,972895731106570390),(1408,123153825849411),(1414,136905574064343),(1417,50581092057133),(1419,1022421581635739802),(1420,1035953271506673769),(1423,124804704387204),(1426,1153061706366836926),(1427,130857387614374),(1428,1013431976714764496),(1430,923334691372802184),(1431,1099008066954502340),(1432,3726656680787848798228),(1436,118761216049287),(1439,67076048461901),(1443,56631157776391),(1444,127008962699430),(1446,17114652865),(1449,69825498636350),(1451,554003234286264358),(1453,101166815166614),(1455,122060220809414),(1457,9003042556544575635578),(1458,468430992672546863),(1459,47831507435527),(1463,123616465476733269268643844),(1466,17114652897),(1474,123709890871488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6c45187c70f89 0xac1bc8381091e 0x15942b7818d0066 0x4fc3b6813d0682) (w 0x82e020846f0062 0x65c111c30f0521 0xf7429c85a70b46 0xac173838106a2)) (q (w 0x147c27f85cd14d2 0x263a130c5d90682 0x14dc3e281990272 0x7bc51585750b12) (w 0x27a41868261031a 0x147c59784ff0f7a 0x4f41a085d90416 0x5943b6873f0f7e))) (q (q (w 0x82e020846f027e 0x4f41a084ab03ad 0x92413c4261827e 0xde406b818d03ca) (w 0x4fc3b6813d0946 0x11bc1308a3b0062 0x1f12135c20b0082 0x120c24288a30856)) (q (w 0x6340198379091e 0x9ac59782890aca 0x1db410582611476 0x11bc09f83410bb2) (w 0x223a105c0310082 0x1bcc0a6810b07e2 0x128c134837901ae 0x1dd413a876d0596)))) (q (q (q (w 0x82c1a085230ade 0x104237803106e6 0x121c2cc88f884c3 0x14da135c2f904d3) (w 0x87c43b86450e8e 0x9ac3e285f11586 0x2d9c130816702d6 0xc43df878306e6)) (q (w 0x21a427f85c513d2 0xd04291856f0aca 0x82c53787bd0f5a 0x11bc232813f0e7e) (w 0x12414c421f8082 0xd7c025c3810096 0xb9c06b80d10de6 0x228c247876d06f2))) (q (q (w 0x21a42e68031027a 0xd04291856f0aca 0x104237821f1476 0x18a2018c20b0eea) (w 0x9862c482f909c2 0x87c51d80310f8a 0x21a429185c50ade 0x11bc1a0820b0eea)) (q (w 0x22c0f640318082 0x162427083e71236 0x17ec4c38a3a8117 0x252c2d3420b8b8a) (w 0x10a43ba856d02ca 0x162c17d421f8c52 0xdd4045820b043e 0x11bc39f85d900b6))))) (q (q (q (q (w 0x15a105c2f90082 0x17145b1405580aa 0xb0c060862901b6 0x1541b68a9b0b12) (w 0x27a4105838106a2 0x1cc12f82f90f7a 0x1eb409e83410bb2 0x104237813f08ca)) (q (w 0x61c29140578062 0xc402b80c18ade 0x271c13b40578682 0x8e419680f506be) (w 0x1e9c16e83790316 0x182424782cb00f6 0x17642b2856d1146 0x4fc2f8813d08e6))) (q (q (w 0x15c3e281e71182 0xc4060804108de 0x89c13b40db8682 0x16b40c5822101ea) (w 0x230406d85230b46 0x11cc03981e70c7a 0xc4060813f027a 0x10423780570682)) (q (w 0xbe41e887188063 0x103a02bc74b01d2 0xa8422140db8842 0x3a612785f10c16) (w 0xa8408b8a1d007d 0xd042c080e905ce 0xb2c4f8403f849e 0x1594318824f0c1e)))) (q (q (q (w 0x4f401f86310b5a 0xe0201fc24f091e 0x168c0e5823b10a6 0xa42074c63d0b5a) (w 0x287a09fc1c30392 0x4fc2d385890956 0x173407482f90946 0x176428f8b2f0a46)) (q (w 0xd042c0813d08de 0x3a60208473007e 0x26d209fc48f119d 0x176448b831d0946) (w 0x15b40c1813f0a3a 0x4f401f80e90aca 0x484396403f8682 0x1bc01c83810236))) (q (q (w 0xe614f87a7065e 0x230401c84a3143d 0x15b401f8869087a 0x1041a0858101d2) (w 0x98450f4039827a 0x225a01fc5c50946 0x1c5438087a7050e 0x128c10d8a1f11e2)) (q (w 0x1d2c3dc877907ea 0x1e3c45188d3007e 0x11cc2328059091e 0x21a429185650ade) (w 0xc409e83410eea 0x88a01fc0410072 0x1734565863d05ce 0x3a628f85a70b46)))))) (q (q (q (q (q (w 0xf7407485651145 0xe0400785d906ba 0x4f41a0818d0056 0xdc24784730072) (w 0x104237842d007e 0xe401f818d157a 0x17bc444851e81d3 0xf741ed86291346)) (q (w 0x3a417c84a30022 0x3c01583810612 0x11941a085d9031a 0xfc020848f027a) (w 0xaa445d40e98072 0xcba08dc6310c3e 0xa6418880490166 0x18f41c082ed1176))) (q (q (w 0x16b42e6811b10a6 0x28ac10182270a3e 0xa242b78a6903fa 0xd042ec80e903ca) (w 0x104239813d08de 0xe601c803f07ae 0x8842ba83d90c31 0x147c2d685a30b8a)) (q (w 0x228c30585650596 0xb7201fc48f0be2 0xfc01b8523124a 0x97c31e80c1091e) (w 0x11cc2ec842d03ce 0x10421e813d08de 0xf3201fc3410072 0x10e424785d9119e)))) (q (q (q (w 0x1262b280390082 0x147416e82cb0c1d 0x123c01c843d0092 0x1262b285d90082) (w 0x12ac2518303143d 0x12428f85c505f6 0xe41a080c10bb2 0xe8c1e54039807e)) (q (w 0x3940a1403f86be 0xdb41958a9b07be 0xfe1808793007e 0x2a6c1ef88f1015d) (w 0x15450f894f0656 0x17142e6826900ae 0x63453788690a46 0xc42328341007e))) (q (q (w 0x10421d80bd0072 0x21a201fc3010c22 0xb6426c818d143e 0x4040a283cb0f8e) (w 0xe0402d843b0072 0x4f401f808b0682 0x20aa01fc041017a 0x17ec26c848d0226)) (q (w 0x280c0568b1e8093 0xfc4c3877503ae 0xe409e83410bb2 0x16244d1403f8602) (w 0x21a41c080111536 0xcc0148a6f0eea 0xd04024803f001e 0x10ec01c813d08ca))))) (q (q (q (q (w 0x16b2014c3010082 0x17340fe8a2b0236 0xa242b7851f0a46 0xd042ec81e50b02) (w 0xa409e804108e6 0xfe02a804a8053 0x9ca024c4f9002d 0x16c024404b921e)) (q (w 0x344195838106ce 0x63401880bd027a 0x17641a0851f0ade 0x1daa02ac8690066) (w 0xe041a8804b0326 0x63402a81a700d6 0x59401980370ade 0x176421688690a3e))) (q (q (w 0x2f4018813d0682 0x12e02084650052 0x1b943b582ed007d 0xcc2e6813d01a2) (w 0x12c1a0804108ca 0x28ac501818c80ab 0x1fe42ba82e101ba 0x15425a86170c36)) (q (w 0x2f409e82730b66 0xdc01981650096 0xa6018842d0052 0xcbc02ac8c1007d) (w 0x15bc06b85cd01a2 0xd0402580290a46 0x195433e4029827a 0x126c16783910536)))) (q (q (q (w 0x228c3ed854f0926 0x1ecc3d8873d1586 0x21d401b805910de 0xe041a88a9b07ba) (w 0xf144cf800f0056 0x36c0c185650ade 0x261c2e384110472 0x283c1bc88690a3e)) (q (w 0xd042ec842d0052 0x4f4020847308ca 0xcb2014c0390062 0xde41a2842300aa) (w 0x30401c813d141e 0x1ec014825f0682 0x44440340298052 0xc60208029085a))) (q (q (w 0x1f1c31184830d45 0x10a01cc2e90c62 0x51c38982530f4e 0x12d427484ed07d2) (w 0x15bc3bb80390fc2 0x1dd443485230b8a 0x1edc23787c30682 0x11cc014848f08ca)) (q (w 0x1e6c0c640398082 0x51c389825104a6 0x24143be8a53028a 0x51c04e87128097) (w 0x81427683e5028a 0x1df402581fd1456 0x12d425184ab14a6 0x1df2025c48f0fc2))))))) (q (q (q (q (q (q (w 0x12c25184ab06d6 0x11943db846f0f86 0x10423980290062 0xa421688070072) (w 0x261c11c40398082 0xd042ec8379141e 0x344021404b8072 0xde4211804280ab)) (q (w 0xfb4553405580aa 0x10b4403405789de 0xc6a02cc0410052 0xb9c1508315023e) (w 0xe424480db06f2 0x60c1a085810062 0x2192045c059049e 0x20204ec24f0346))) (q (q (w 0x4240968b17130e 0x167423f83808103 0x2040f68089045a 0xfc404e81c50616) (w 0x1c6c5a982e1029a 0x18c43f085930f2e 0x16040c1824f0116 0x1edc23787c3036a)) (q (w 0xd0401c805908ca 0x10423980290bb2 0x534085812c8103 0x25a044c03f14a6) (w 0x218404482ef060e 0xf541eb85930f2e 0x15bc28f85cd03fa 0x2040c6828905da)))) (q (q (q (w 0x1642ec83410072 0x10423980290062 0x2a6c3e389a48063 0xfcc4cf838106a2) (w 0xde4507804b0822 0x3c01981890056 0x1f0c1a080590062 0x11cc01487b708de)) (q (w 0x3e01c804108ca 0xc601f840d1255 0x1c4c206825300a9 0x11cc01487c3028e) (w 0xce01c804108de 0x35c3cb82e70061 0xcc3a480bd01a2 0x283c291856f0b9a))) (q (q (w 0xe41a0800f10d2 0x201c014804108e6 0xc60208029085a 0xa4408b85930ded) (w 0x10423982e70542 0xe443485cd0052 0xd0400785230ade 0x3e02c8031049e)) (q (w 0x43a014c62f15dd 0x341264031811a 0x83c5ab400d8192 0x16cc589403393ce) (w 0xfe443827e8073 0x24b4250812f0c71 0x11a4266814f0083 0x10da02ac4090097))))) (q (q (q (q (w 0x2c3db40598c0a 0x226326899a8103 0xef2045c3b900a1 0x1264468408d891e) (w 0x2762128118812f 0x142056c23f0f71 0x93c02840af83a6 0x3060c080508167)) (q (w 0x24d41d38aa905f5 0x3a60e7805081b7 0x28ea087c4df0dd1 0x20441db850f164a) (w 0x160c17a86230bf6 0x13741cc41118c62 0x18c417483188227 0x46e1e983fc822f))) (q (q (w 0xae03b802b03d1 0xf8a03bc47d0979 0x1334089411f81de 0x4860a883f08227) (w 0xa8a096c62f11d1 0xbcc233412f81ae 0x4fe2ab8870827b 0xca0a1c555117d)) (q (w 0xbdc49d40338426 0x60e2a588848303 0xf82076c30b01d9 0x49c19240c7818e) (w 0x61e1218050824f 0x1420c4c24500a1 0x414028417b82f6 0x64e11b8050820b)))) (q (q (q (w 0x1420d1c2a500a1 0x8ec02841c38542 0x1c60388050838b 0x142035c06b00a1) (w 0xa74028417f82fe 0x6860d080508393 0x1420d5c1ab00a1 0x5f402841a98352)) (q (w 0x1be037805082fb 0x1420d3c1a700a1 0x74402841cb839a 0x6ce0da81b280a3) (w 0x6320c8c1b50321 0x6d40c7418d836a 0x6d60da82a8831f 0x2d7a0e6c8a30db9))) (q (q (w 0x150c36e857512ee 0xcb4195832f092e 0x934136807c839f 0x12643238711044a) (w 0x1b445af84ad0226 0xe54196832b063e 0x11a40a4407d8be2 0x73c03e86ec8293)) (q (w 0x2d7a03ec00f0db2 0xcac03e86dd09be 0x304292407d865a 0x45c36e41cf850a) (w 0x208c08bc8a30596 0x147c0b2817d0aca 0xcbc19481cf0a4a 0x594126417d8166)))))) (q (q (q (q (q (w 0x15bc08b860e83a3 0x5340e885230aca 0x73c24c86db0166 0xa4a08bc32f0652) (w 0x9cc12a811f0386 0x5f42478447017a 0x112c196814d05ce 0x17642928165040e)) (q (w 0x1b640588329039e 0xe7c1cd832f022e 0x44c5af40b18db6 0xcb4195807d0162) (w 0x81c0c6407d872a 0x142058c5250a3e 0xcac45941138166 0xcb451a4117865a))) (q (q (w 0x1b6453084ad0656 0xe041be805b08ca 0x52451d84f107d2 0xcac1ca839b073e) (w 0x1c4516411f8652 0xe0c02d811680e3 0x47c24c86d908ca 0x28ec0388017028e)) (q (w 0xe5419583290292 0x1af2038c39b073e 0x176429241178af2 0x5264c48290823f) (w 0x15440bec00f0dad 0x73624b81cc831b 0xb043cb800d0d41 0x1b5a0e8c16d0db6)))) (q (q (q (w 0x7460e881d380fa 0x5b42a8800d0e05 0xb43cb80c903af 0x7460e981d10dda) (w 0xcbc2c1832b0a85 0x16441d41e58dba 0x166064800d0a26 0x1b6a0e8c1d100e1)) (q (w 0x74436c889d0c6e 0x194362809883d3 0x1c8c19b87290d4e 0x12b44fd86ed0e42) (w 0x5b42b3860509da 0x119436b8325024e 0x1b640c68afb001e 0x1c40f4879703a2))) (q (q (w 0x6a40e182968133 0x16dc302851683fb 0x27da101c27304ea 0x8160e081bd0df2) (w 0x103429989350365 0x4cc10182550e2e 0xc34102805b01f2 0x1b64368818d02da)) (q (w 0x5140f4879703a2 0x74c04c8147002e 0x68416a40f98db6 0x3bc17682970626) (w 0x94c07c81d38386 0x2640a28147002e 0x10bc37940998db6 0x2660e886d90132))))) (q (q (q (q (w 0xc6a07cc7310db5 0xbb40e8c0b30386 0x122103c27502da 0x28e4059801700ca) (w 0x53448682cb0632 0x63415c404985da 0x28e411780b3002e 0x534165826d0632)) (q (w 0x3e4379804905da 0x1262ec8526802f 0x12436b886d03a1 0x208c30781650aca) (w 0xca40a682ed002e 0x5b40e84017865e 0x5f431882ed029a 0x154405989f28093))) (q (q (w 0x18c410382030596 0x18c40e8417d829a 0x16e40234207829a 0x27f2023c26f0e72) (w 0x27cc28d822f08c2 0x63402382cb0c0a 0x1b5c0be80bf040e 0x126c1768049001e)) (q (w 0x1b942168631002e 0x5e07c86f30132 0x78c07087f90739 0x17c417186971246) (w 0x12625a87e90dbe 0x1240bec1b70271 0x12d43f486df061a 0x1bcc36d80170dba)))) (q (q (q (w 0x1b4404c86e501f2 0x3843fc4049863e 0x2ba0c6c2710ea2 0x2f422085a706f6) (w 0x1f6c2478565031a 0x70c18982cb10c6 0x47c36b817102e6 0x1b7c19783290166)) (q (w 0x1fa417089710aea 0x5c36e84b5029a 0xc7c36880990dca 0x5e0b280f90de6) (w 0x5b436b85d90161 0xcbc1948049002e 0xb043cb40178db6 0x240200bc6db002e))) (q (q (w 0xb0436d40498346 0x447986f28163 0x5c36c80990dca 0x2660588796802f) (w 0x2b6436d4017802e 0x1c403e80268163 0x2c437980170896 0x1bb419581cc80e3)) (q (w 0x73c28f854f0aca 0x5c1978329050a 0x43798499000e 0x1f603886e50132) (w 0x152c376811d03c9 0x4379807d0dae 0x1c43728099000e 0x5c0f386da80e3)))))))) (q (q (q (q (q (q (q (w 0x136026870a802f 0x78203ec1c30225 0xeb419c40b18b72 0x5ec17340f9886a) (w 0x44e0e180e90522 0x47656b84170c95 0x7b2057c189015d 0x257208fc189038a)) (q (w 0x34a0b2c1a90386 0x34400b40d388d6 0x28fc044417181ae 0x2af457140898aa2) (w 0x2a44251810c82f7 0x169a086c2a702f6 0x6ac2a4418d823e 0x99408941ab86ca))) (q (q (w 0x61c0c9819503da 0x44e0d4805101d2 0x4da0cac1a30bd5 0x6240e5413783b6) (w 0x73606083968313 0x2242028c1a900a1 0xb3455141cf8aa2 0xa440ff81ca83b7)) (q (w 0x21c0bd809883c3 0x2d9451b40998106 0x251430c82f114f2 0x2d1a103c5f10a02) (w 0x43c3de420b896a 0x14c0d9410f8eda 0x203c124837103e2 0xbbc18a813d0166)))) (q (q (q (w 0x69c03e40538386 0x160c0d5413d80d6 0x162c0d081488357 0xbc437881828293) (w 0x8040d2418384fa 0x6ce2c181a5838e 0x5a0adc15b0591 0x4600a80130022)) (q (w 0x2cc28783b707ee 0x1d2009c5830976 0x134400840158386 0x1d635984fb0792) (w 0x7240d380f10041 0x3c61ab87688043 0xd220e3c1c906c5 0x78604581e10342))) (q (q (w 0x93404b8247086d 0x42100c4990192 0x17ec04e4087810e 0x1624046812c813b) (w 0xfe404e801107ee 0x236265862f029e 0x1dba04ec61107f5 0x1264468820100b2)) (q (w 0x2c6202cc76d0192 0x10442ad412d8402 0x13cc2478b850866 0x16426580c90c5e) (w 0x4b43b640598ed2 0x1642ef81df01e2 0x4b60e380598ed2 0x285a057c105015d))))) (q (q (q (q (w 0x4b4078401f803e 0xcc42e6803e825b 0xfe14285230a42 0x72412f80c103c1) (w 0x16609680591632 0x70c029814905a9 0x14e02c863105de 0x14c2c181a9164d)) (q (w 0x1641bb876c80b3 0x163c201801080b3 0x132c4b185c50366 0x162096c4bb0c5e) (w 0x25a02cc05316ea 0x12b421541498192 0x126430384e90bde 0x143c2d283e90aca))) (q (q (w 0x2cc31885830222 0x4a088c05900a6 0x14c02c81110c66 0x1ac03781e48027) (w 0x7240d4893280b3 0x4e009805304be 0x4c0298b4d0ed1 0x295c08f88988027)) (q (w 0x160c269891b0daa 0x191a029c62f0976 0x238a088c2cd0bea 0x32e0b580cb03aa) (w 0x1dba08fc9870021 0x9720b5cb4d1592 0x6ce3188305111a 0x15440b583b10ee1)))) (q (q (q (w 0x18c0bb416b8a9e 0x6ec0df8a9703ee 0xeac3b88509032e 0x3bc1088401004e) (w 0x112c00986110366 0x1264049809680c7 0x75400d84368127 0x126407380968037)) (q (w 0x160c4d18a28812f 0x17ec1fc801081cf 0xa431784cb0c4a 0x160c0d2860c82ef) (w 0x47a0d2c4090c5e 0x1b1c2de85c50bf6 0x4c265812d0c4a 0xac2014c0290c5e))) (q (q (w 0x4c2a78029034a 0x5bc20585388053 0x10cc21b85b10b6a 0x6ec0df8a9704da) (w 0x32c0888877039e 0x472065c4990186 0xeac33281970992 0x32c00d80ef00c6)) (q (w 0x1c02780130c22 0x1dc200dc4990eca 0xec43b6801b01ce 0xec43b6401b89be) (w 0x8fc180801a80c7 0xb3c411401b800e 0x32e00981670932 0x39e0038063047d)))))) (q (q (q (q (q (w 0x65c0dd81f7152d 0x3bc10887710756 0x4c30881b30802 0x8fc07380cb0932) (w 0x6e180801b000e 0x32e30581fb0c0d 0x6c0038177047d 0x5ac009401b8602)) (q (w 0x1ef408a877081cf 0x39c11f80130a9e 0x28f42f780228223 0xd4422884ad0966) (w 0x1dbc24c875f092e 0xc042098b4d0eda 0x8fc009855102ba 0x6c011c11101ce))) (q (q (w 0x6c180802881cf 0x20c038401b81ce 0x52c3f6819f1372 0xa626f840d05ae) (w 0x192437180c90125 0x1264091801b0d0a 0x9b420581bc80e3 0x16d4395887d0862)) (q (w 0x30c29b8b570372 0x20e109820f0932 0x20c38682ad0ee1 0x1c411880850596) (w 0x1c027801b045e 0x27d2038c3010026 0x159437f803f00ca 0x8bc00982b50052)))) (q (q (q (w 0x1bfa01fc01b0d0a 0xb2c01f80290462 0x3bc14c8197152e 0x97c0d987710422) (w 0x1c411780130c22 0xc0400d84990a12 0x8a4038402980c6 0x4c01384990026)) (q (w 0x8fc0148063000e 0x42014c111000e 0xfe2de85fb09ee 0x13a400883e90075) (w 0xeca01dc4ad09aa 0x228401f80110ade 0xec2c88a3d0bf6 0xa42c184990a2a))) (q (q (w 0x8fc180801b045e 0xec43b7403b800e 0x4c11f84990452 0xec013803b000e) (w 0x43a01dc0070026 0xec3d680290a56 0x232011c023000e 0x411f801b045e)) (q (w 0x5b4023401b8046 0x6c04e87688047 0xcf449887248053 0xee1ff86310912) (w 0x8c04482cb13b5 0x2d1c01d87a10e42 0x1dec0b484ad0836 0x4c3b487a30a9e))))) (q (q (q (q (w 0x4e1d2801b0f3a 0xc1412e813505a1 0xdac06680110026 0x18c42ef802908ee) (w 0x1da45a6801b0ed2 0x2c3b440138036 0x4e00d80130053 0x434418884304c5)) (q (w 0x1164153846502f6 0x6e009841f08ca 0xee0ec81431585 0x27a00dc4df0035) (w 0xfe0a58b2d010e 0x61c0c980ef03e1 0x18e0ed817c808f 0x7d412a81970a65))) (q (q (w 0x277c0f440719092 0xd420f846d01a2 0x63201ac41f02be 0x23041ff857110a6) (w 0xa4c00882fd05ee 0x170c22e8aff114e 0x68c0ca80ef0b82 0xe82041c46d005a)) (q (w 0x18ac2de85ed0516 0x21e23684df079e 0x8f2044c8510265 0x100c125408d8c6a) (w 0x34c31a808d0022 0x123c01a408d88d6 0x12643b6403586d2 0x11b401a82c10127)))) (q (q (q (w 0x2760498768806b 0x2d7a04fc14d03a5 0x119457140c395ca 0x5c17680c2819b) (w 0x53420f80cd13ca 0x123c3bb84990f52 0x1374232812e8187 0x11944ef40cd89ae)) (q (w 0x107c06180cd002e 0xd43e184990f52 0x1f0c24c87a90f4e 0x61c3364035806a) (w 0x70c04f82ed01de 0x11a4204872e8187 0xd43bb863b091e 0xd62478035011a))) (q (q (w 0x11e0e18047013d 0x42046c1a70529 0x19e204fc4ab0946 0x1dda066c2cd059e) (w 0x5ec00b40d1808e 0x107c3d389df14d6 0xfd409240d388ca 0x10cc21b86070b72)) (q (w 0x17c401a80e78192 0x2cc43bb83b10fc2 0x34401a8085059e 0x34c3d480c90f86) (w 0x32445880e681a3 0x34456c877681cf 0x61c173831681a3 0x6fa086c677029a))))))) (q (q (q (q (q (q (w 0x20a2019c1990066 0x216c131410f875e 0x20c068411184ce 0x96c42181108107) (w 0x277c03c8017127a 0x3c20f85d50a0e 0x39a03cc46d005a 0x21604282cf0a12)) (q (w 0x3240428b310edd 0xd404180790ed2 0x207a01ac0d10582 0xd43b68b0d0b82) (w 0x34404380d10582 0x1fa41628138806b 0x1122041c4b900f3 0x16408940858b7a))) (q (q (w 0x59413380598386 0x102404d40878c22 0x3460a688648137 0x203c08481f30301) (w 0x4460a682ed04a6 0x18ec204846f00e9 0x44e206804280eb 0x1f202ec14700b9)) (q (w 0x34400b81a100de 0x70c05982ed0f4e 0x4563bb807d827a 0x45408fc8f30f51) (w 0xe4208ac0350f6e 0x3fc4b88a090aee 0x51c03287f50176 0x44c38940bb896a)))) (q (q (q (w 0x20f406280bb0227 0x1f643ca83190596 0x4b601a87b7029a 0x10c0948ae70e25) (w 0x188c04f8a530676 0x162c1b5848708f6 0x4b416a87e115c2 0x153417689810632)) (q (w 0x53400787cd02da 0x31405d41298f4e 0x94c02140bb929e 0x1f8405d8713081a) (w 0x1e543d381290c62 0x1edc3ea87770fb2 0x1edc08f8115006a 0x1bc0044043806a))) (q (q (w 0x2cc0e181fd00a2 0x2af42b0405185da 0x42458b8009133e 0x3b418c880f0222) (w 0x3c0a682ed08c6 0x161c4c881ec8177 0x4241e085a70b0a 0x254095813114a6)) (q (w 0x14a41754095801e 0xc2c16a8587035e 0x2f44d5809481db 0x1440a68147129e) (w 0x2d343f080bb01da 0x1ddc02180350f6e 0x231204ac7a70226 0x94c088871301ba))))) (q (q (q (q (w 0x1ddc0218051012a 0x10e01a87b7023e 0x3dc2378a99068d 0x215c3be40518c76) (w 0xb2c41e87cd0912 0x25631d831902b6 0x1c4c032853d0221 0x1024193809504a6)) (q (w 0x324176863b03a2 0x1f0c40480510f52 0x1512021c7770086 0x6a452183c706de) (w 0x64c16a40518b06 0x7b204ac677021a 0x69c19940bb830e 0x48a076c7a7002e))) (q (q (w 0x1ac00b41098926 0xd41a5406f80de 0x6c43d5410d8086 0x139c20d83228223) (w 0x199c3f941138936 0xb040248768822b 0xb0402140498086 0x24e0498432823f)) (q (w 0x47c08680c90826 0x2e1427e41298092 0x53c23a84091532 0x47e094811f0086) (w 0x47c31a86370125 0x10c02484130192 0xb043b84049821a 0x1ca2049c043005a)))) (q (q (q (w 0x1f0402d80ff01c2 0x1fd428c8331026e 0x201c2ea802d006a 0x1242a6816d085a) (w 0x24c007876f0a02 0x247c31a876d096a 0x24e08680430582 0x10343c58a73002d)) (q (w 0x1b406b87de823f 0x219c07580170686 0x67c460818f023e 0x1bfc3d3840d0132) (w 0x1db40498145028e 0x201c007891f0c6a 0x10b43088049006a 0x1da2049c0430582))) (q (q (w 0xb04049803506ee 0x92c1a740998086 0x102431a84750e3a 0x10c01682c10eda) (w 0x24e04980990c22 0xb043bc81dd0ed1 0x23cc04cc0930086 0x2ce441f40d7821a)) (q (w 0x16f4044833106fa 0x102438e88730ede 0x18ac06b876d08ea 0x26406482c10ef2) (w 0x10c024802d006a 0x99412040358126 0xdf459c836c8087 0x2260d082908093)))))) (q (q (q (q (q (w 0xc4c13281930175 0x24e0e182ed0522 0x263a04cc8b704e1 0x2ee09c87e90236) (w 0x35e3eb801b0f61 0x1f6a086c41d0a19 0xefa08dc2cf0ad2 0x1dc208fc6eb14b6)) (q (w 0x2ea094c7b1008e 0x342096c1b703b6 0xbb40e180d1841a 0x155c4b887be825f) (w 0x1de400d876a8263 0x1eb400d87c48267 0x124c086803a826f 0x95c1868ac30246))) (q (q (w 0x1b2c2bb80768077 0x4e433d898f0fd2 0xb3c0ce809880ef 0x279c45481ce8133) (w 0x162086c5f1006a 0x109c03740599026 0x10242668459070a 0x1ef209ec36108d2)) (q (w 0x1db20adc77115b2 0x142061c13d0186 0x29740d5809f02e2 0xbc47340518352) (w 0x3e2017c0c90162 0x18fc354811d0152 0x32401786610cca 0x3ec08080c7007a)))) (q (q (q (w 0x26e400b402f8192 0x6645ab8616807b 0x70c076409f8af2 0x70c31880948153) (w 0x94c090803c8163 0x70c04a403d82a2 0x1daa04ac0b70ed6 0x4a405b80c780fa)) (q (w 0x1da4023879c816f 0x25c012812481db 0x12640a4800d086e 0x960db80b701da) (w 0x177c04a807d0c79 0x32409480ed006a 0x9630884e5004a 0x12d419a8a551449))) (q (q (w 0x4fc0848030812b 0x1fa411a8063012a 0x4c425a86df12e2 0x17c4272802515d6) (w 0x6a45a48058804b 0x3c04340318386 0xc43dc80598026 0xd401280d70266)) (q (w 0x1dc405887d68063 0xdc0e180e8810f 0x1e9c03780510ef2 0xc404388f30352) (w 0x4c3d54037804a 0xc4479803700a3 0xf2012c035004a 0x1343858031881a))))) (q (q (q (q (w 0x34c06340378ede 0x48c24d803a807b 0x13606480ec8077 0x10dc20a816f0285) (w 0x12640a4800d012e 0x1340db80ed0e56 0xf457e85f10e22 0x11c056400d804a)) (q (w 0x3601a800d0266 0xe44066849310c5 0x18c06284530c8a 0x12d420d87e9046a) (w 0x2bac38881310dbe 0xf627285f10416 0x40a026c49b1169 0x10642f984810836))) (q (q (w 0x44c22b4063895e 0x13ba037c28d09ce 0x26ca043c4b302b2 0x13bc139844f0b6e) (w 0x282436083ef003a 0x1343438673117a 0x384080849b0926 0x9ca04bc08701f6)) (q (w 0x18400e81eb11a6 0x28243e88650803b 0x113c0c1801d803a 0x25c27684f1095e) (w 0x4040ed803d010e 0xd407d80df01c2 0x25e007803680c3 0x9ca05bc04d117a)))) (q (q (q (w 0x13bc2dc83eb02ae 0x72063c4b30fc6 0x2dc27684f1095e 0xf402880610a96) (w 0x38406f80c711e6 0x7601a810101f6 0x193404b81730405 0x15ec0f14061809a)) (q (w 0x23c2da866b0a6a 0x106c03083530fc6 0xf402884e7168e 0x740a381db11e6) (w 0x7a030c0350132 0x364055401f82e6 0x7c328806704b2 0x12bc227844d01fa))) (q (q (w 0x196c361401f86aa 0xea44fc83ef00c6 0xf40c1801f09d2 0x7e01a809903b6) (w 0x7c031ca8d0769 0x14403080970a02 0x740a388f3007a 0x25a00fc0350132)) (q (w 0x740a3801f0a96 0x23cc01e80510132 0x282402e401d806a 0x2d200fc0c508a6) (w 0x7e1f6801f009a 0x28242da87e701fd 0x134191845316de 0x2fc062849b0926))))))))) (q (q (q (q (q (q (q (w 0xea404b404d810e 0x13b427884af13f2 0x144043801f009a 0x7401a88f3007a) (w 0x14400f8096809b 0x152c00e88f3007a 0x25a02ec035009a 0x17425984ef07d6)) (q (w 0xf4028804d0a96 0xc8a026c03511e6 0x25c0c181150ace 0xd409180bf018a) (w 0xe601c8af480bb 0x152c280806300b9 0xa340378039012e 0x314026814701e6))) (q (q (w 0x23cc01e8051003a 0x1f43b2401d806a 0x23cc01e8051003a 0x7601a8025001a) (w 0x6842b0818711ad 0x53404980a90626 0xbb40e1848f0596 0x743b9878f13a2)) (q (w 0xd4479803d00a2 0x1ec2006c025001a 0x2043b5401d82b6 0x7406180258f5a) (w 0x7601a800d0bbe 0x42026cad90ed1 0x27fc04282390232 0x176253846f0276)))) (q (q (q (w 0x1863c1842f15f9 0x1db2026c42f0099 0x1360268047808e 0x11c20484690081) (w 0x12b4147802f028a 0x15e44c78a79042a 0x76c030804d00ee 0xd42ef80250132)) (q (w 0x4cc56c87c4805f 0x177c012802f0036 0x134012401b806a 0x177c00e801b0192) (w 0x1f1200dc00d006a 0xd43de876d00b2 0x1db4059812e803b 0x11bc2028b28804b))) (q (q (w 0x1dc448e81df14ba 0x12b401284090016 0x112c2ef812d058a 0x14c3bc4025806a) (w 0x9400e800b0ee2 0x53c02e401d806a 0xbe03e879e804b 0x543b440418eda)) (q (w 0x3240208025002b 0x3400e8041817a 0x3444e4401d8036 0x1c2098b3f0d72) (w 0x2cc17681c3005e 0x76c2f887830eda 0x1dba017c0350132 0x2c58c8765040e))))) (q (q (q (q (w 0x275a023c52b001e 0x2c643b7816f0ace 0xa4007800b008e 0x76c041802f0002) (w 0x17c429580350132 0x26c3bc402f8082 0x1db405887c48083 0xa40058040808f)) (q (w 0xd402380418002 0x3400d801d005e 0x403a87a48037 0x1dcc3df815508be) (w 0x3600680350036 0x2b3422880e106b1 0x6e1c684b90832 0xd402a800b0ed5))) (q (q (w 0x1e9c0188706803b 0x34c3d6876b129e 0x19ec22d80ba805f 0x1544086811b061a) (w 0xd43bf87af02da 0x31400780d3009e 0xd2017c02f017e 0x1fa023c0c903ae)) (q (w 0x42c00883ff067a 0x202c2e88601078a 0x83410c8a79095a 0x125424e833f0272) (w 0x3bc02780e7091e 0x53406481db0132 0x1db402387bb008e 0xbc57e87ad0f3e)))) (q (q (q (w 0x1a0c426810e8023 0x2ec09c87110916 0x5b4086811b061a 0x26407340478be2) (w 0x1e2026c0c90932 0xc408385d1095a 0x2640ed894f0e0a 0x12dc01d40538ed2)) (q (w 0x17c430c8a790272 0x9b43914059809e 0x19ec14d864b10c6 0xd42a780bf018a) (w 0x24dc3d187110076 0x1e742f880590aea 0x2bf402780470f42 0xb1c095403b817e))) (q (q (w 0x6bc16a81ed12ce 0x123c2a78a150f46 0x212401c807104aa 0x534077803503de) (w 0xc4115403985da 0x29e425681410fa6 0x141449b89510aea 0xbb40a680ef06c2)) (q (w 0x17c136800480b3 0x45c01981bb0b6e 0x1e8c2a7809f0332 0xec0a989e700b2) (w 0x14c05e80bf0072 0x1343ce87690f42 0x13c57e85f1008e 0x340178011006a)))))) (q (q (q (q (q (w 0x159c1034005803a 0x49c18680bb0106 0x5b42a8810d0236 0x2c3b74011806a) (w 0x11bc01a8011001e 0x2ba400787868023 0x3da008c011006a 0x443b9878f091e)) (q (w 0xd400080288023 0x4600680050022 0x1c0c2b382070175 0x76c04c8551021a) (w 0x190400b4029806a 0x12b400c88fb01ea 0x11419087bd04aa 0x5342a789750006))) (q (q (w 0x1c209884b167e 0xbb43dd800f0f3e 0x76c04185f10eda 0xe01a81310132) (w 0xc36f803d0259 0x2640ed80830052 0x66c32240038262 0x46c18680bb0cf2)) (q (w 0x3c3dd816d021a 0x32401a81310f3e 0x6a00cc0bf018a 0x8d408f813f0d62) (w 0x25c425a803d012a 0xc00c85f10dbe 0x140088b010262 0x34c0564003801a)))) (q (q (q (w 0x4c0d687aa800b 0x7409b8035000a 0x16001800d006a 0xc00280410069) (w 0x21b424d80228023 0x61200cc0350aa2 0x6f41a682310982 0x1940a389070382)) (q (w 0xb3c3d380310e2a 0x10b43e287790032 0xc34327855115d2 0x8a00cc03502da) (w 0x15440b6886d1422 0x103401f401b806a 0x7610286ff00b6 0x51c11989070575))) (q (q (w 0x2ba4117801d00ca 0x5b4186864f0aa2 0x10c00e4023806a 0x65c03282910dfe) (w 0xc0401181cf0382 0x177c3b681b50c5a 0xc3400180190aa2 0xd4002801102da)) (q (w 0x17f4523401d801a 0x7417680238786 0x3400c801b0596 0x10b400880050006) (w 0x19141f580568033 0x241c05f801f069a 0xdc032894f028e 0x3c00c87bb0f0e))))) (q (q (q (q (w 0x360088005001a 0x1f7417a82cb0045 0xc006877313a2 0xd40098110801b) (w 0xc0028011001a 0x1611085968007 0xaf2006c00302e9 0x7240e580e903fe)) (q (w 0x32008c003034e 0xc048400d832e 0xc0a580da8033 0x1a403680168037) (w 0x7e00180e2803b 0x5e2011c00302c5 0xc0fc40298006 0xc60018208805f))) (q (q (w 0x9fa019c0030439 0xc13d40358006 0xe6001807a806f 0xa0a01dc0030501) (w 0xc142403d8006 0x106001825e807f 0x2e2021c0030315 0xc15540458006)) (q (w 0x1360018348808f 0xaca029c003055d 0xc16840578006 0x16e00182d280b3) (w 0xb5a02ec003014d 0xc16d405f8006 0x9e001802680c3 0x582031c00305bd)))) (q (q (q (w 0xc1ad40678006 0x1b6001837e80d3 0xeaa037c0030711 0xc11240718006) (w 0x1ce001807280eb 0x79a03bc0030149 0xc06740798006 0x1f6001821680f7)) (q (w 0x30203fc00301a9 0xc0bf40818006 0x21600181c88107 0x22a043c0030209) (w 0xc0e6408b8006 0x24600180ae811f 0x5a001c0030041 0x1443d4402180fe))) (q (q (w 0x24e09b87c280a3 0x2563db80130f71 0x104037807b002d 0x2040088085011e) (w 0x1fc01a40118116 0x1b446040358086 0xd2021c07d008a 0x5a01ac041007e)) (q (w 0x10c07580e500de 0x3c201fc07d0082 0x10e3b887770a9e 0x3c3b4805d0f39) (w 0x20c4367887c808b 0x12b42588143006a 0x228c06587110596 0x2742f8886300ea))))))) (q (q (q (q (q (w 0x13c007850900be 0x1dc43b58765008a 0x1dac02a876d00e6 0x1743db403580f2) (w 0x1743dc40458eee 0x11400980350ef2 0x3c0214035801e 0xd4225801100e6)) (q (w 0x8a007c03f00f2 0xa446040118106 0x3bc02f8293002e 0x9c00180850082) (w 0xe3b5800f0eda 0x1840a682e70625 0x8603d8020802f 0x2d6a001c0790005))) (q (q (w 0x227a011c0850342 0x1a2201ac085034e 0xe4031805b038a 0x10425a8a790aea) (w 0xc007803d010a 0x23040438188807b 0x3c458c81a90522 0x112c0208085007a)) (q (w 0x3c308863d0006 0x2d4c001403d8eee 0x6840268030807f 0xb8403382910042) (w 0x1040d1803b007e 0x1ca447a403d807a 0x1944a7864d0a02 0x28944fc8391027e)))) (q (q (q (w 0x12d420d834d09de 0x2840238816807f 0x1bfc206801d126a 0x1dbc01f8145028e) (w 0x1e9c00787730eca 0x124c24d82190072 0x1d43f48a79091e 0x1dbc3b987770aa2)) (q (w 0xc01e84b5085a 0x1544078403f801e 0x10e007876f0eee 0xf4001844b007e) (w 0xfc2398076807f 0x1340158190808b 0xec029803100b6 0xae007807d0082))) (q (q (w 0x7403380a11181 0x1034015807b0042 0xadc0a281470dfe 0xf401f80450ed2) (w 0x21c01b40038006 0x70c0308021002e 0x1db403c80028057 0xe4012400380f2)) (q (w 0x10240258002804b 0xc00c876b0006 0xe601280028063 0xc40018001002a) (w 0xbc04180088003 0x5601a8021006e 0x68400485630021 0x54010804d0046))))) (q (q (q (q (w 0x82008c041006a 0xa401b8009011a 0x444608087003e 0x600080850082) (w 0xc01c800b0085 0x600080310896 0xc00080190eed 0x1314002896c8003)) (q (w 0xd3c1c980490776 0x112c30884750812 0x431a802d0062 0x600780390006) (w 0x21402082ff0111 0x21402080628007 0x1ac04840038006 0x2cc0e1802b002e))) (q (q (w 0x260008779000b 0x142005c0b10eed 0xe00080090006 0xc21680130015) (w 0x2ad43bc40038012 0x4001803b0346 0x7400d4003800a 0x1e43bc4005881a)) (q (w 0x3403840098002 0x231405180dd01c2 0x1e9c00286ff129e 0x154400080030eca) (w 0x9c03c80090ede 0x1db2002c00f0006 0x1a2002c00500f2 0xcc02c8169026a)))) (q (q (w 0x2400281dd0eee 0x18ac02b4005804a 0x1402887ab0013 0x9c04940058002) (w 0x2e001800f0002 0x2a006c42d0009 0x1f843e78551000e 0x3c0018001000a)) (q (w 0x1544003809500aa 0x1400187cf0fc2 0xe0078001001a 0x3400180130eed) (w 0xc00487788007 0x790002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h28 h32 h44 h58 h59 h62 h64 h76 h78 h79 h81 h91 h100 h116 h120 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755963 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1106 85),(R u100 Z2050 100),(R u62 Z3166 62)⟩,⟨(R Z296 u69 69),Z1338,(R Z2299 u173 173),Z3546⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u91 (R u79 Z1598 79) 91),(R u57 Z2490 57),Z3904⟩,⟨Z924,(R (R u100 Z1867 100) u116 116),(R Z2830 u56 56),Z4084⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1159 85),(R u121 Z2096 121),(R Z3258 u123 123)⟩,⟨Z405,(R u91 Z1425 91),(R u78 Z2359 78),Z3613⟩,⟨(R u78 Z712 78),(R u37 (R u1 Z1666 1) 37),(R Z2589 u116 116),Z3995⟩,⟨(R u91 Z967 91),(R u101 Z1901 101),(R u120 Z2901 120),Z4116⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1218 120),Z2165,Z3318⟩,⟨(R u12 Z463 12),(R u85 Z1487 85),(R Z2408 u15 15),Z3689⟩,⟨(R u79 Z775 79),(R u100 Z1752 100),Z2639,Z4026⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1941 101),(R u121 Z2933 121),Z4136⟩⟩,⟨⟨(R u12 Z152 12),(R u121 Z1268 121),(R Z2222 u123 123),Z3488⟩,⟨(R u12 Z521 12),Z1553,(R u79 Z2428 79),Z3794⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1799 100),(R u101 (R u85 Z2745 85) 101),Z4047⟩,⟨(R u21 Z1057 21),(R u101 Z1998 101),Z3094,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u85 Z1111 85),(R u120 (R u100 Z2054 100) 120),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z343 79),(R u91 Z1372 91),(R u101 Z2317 101),Z3557⟩,⟨(R u79 (R u78 Z647 78) 79),Z1643,Z2541,Z3909⟩,⟨Z928,(R u37 Z1873 37),(R u120 Z2840 120),Z4088⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1170 85),(R u121 Z2109 121),(R Z3263 u123 123)⟩,⟨(R u1 Z421 1),Z1433,(R u78 Z2370 78),Z3639⟩,⟨(R u78 Z719 78),(R u101 (R u65 Z1692 65) 101),(R Z2593 u116 116),Z4003⟩,⟨(R u91 Z971 91),(R u37 Z1907 37),(R u120 Z2909 120),Z4121⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1223 120),Z2169,Z3323⟩,⟨(R u12 Z475 12),Z1496,Z2413,Z3694⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1756,(R (R Z2645 u116 116) u123 123),Z4031⟩,⟨Z1026,(R u37 Z1960 37),(R u121 Z2941 121),Z4142⟩⟩,⟨⟨(R u100 Z174 100),(R u121 Z1280 121),(R u100 Z2254 100),Z3498⟩,⟨(R u91 Z554 91),Z1583,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3820⟩,⟨Z896,Z1809,(R u62 Z2771 62),(R Z4068 u32 32)⟩,⟨(R u85 Z1064 85),Z2011,(R Z3101 u123 123),(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1131 21),Z2064,Z3211⟩,⟨(R Z375 u136 136),(R (R u91 Z1389 91) u123 123),Z2330,Z3601⟩,⟨(R u79 Z656 79),Z1651,Z2553,Z3913⟩,⟨(R Z932 u81 81),(R u37 (R Z1888 u5 5) 37),Z2850,Z4092⟩⟩,⟨⟨(R u65 Z67 65),Z1188,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z3299 120)⟩,⟨(R u65 Z441 65),(R u21 Z1452 21),Z2385,Z3645⟩,⟨(R u78 Z723 78),Z1712,Z2607,Z4015⟩,⟨(R u91 Z982 91),(R u37 Z1913 37),(R u57 Z2924 57),Z4126⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1227 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3351⟩,⟨(R u78 Z492 78),(R (R Z1521 u14 14) u32 32),(R u79 Z2417 79),Z3755⟩,⟨(R u79 Z811 79),Z1765,Z2662,Z4037⟩,⟨(R Z1040 u116 116),(R u37 Z1971 37),(R (R u121 Z2945 121) u123 123),Z4148⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2261,Z3505⟩,⟨(R u91 Z558 91),(R u79 Z1587 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3825⟩,⟨Z901,(R u100 Z1848 100),(R u120 Z2795 120),(R Z4072 u32 32)⟩,⟨(R u21 Z1077 21),(R u100 Z2042 100),(R u62 (R u57 Z3106 57) 62),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1144 21),(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z400,(R (R u91 Z1393 91) u123 123),(R u62 Z2341 62),Z3609⟩,⟨(R u78 Z705 78),Z1656,(R (R Z2565 u58 58) u178 178),Z3983⟩,⟨Z943,(R u101 Z1892 101),(R u120 Z2887 120),Z4101⟩⟩,⟨⟨Z87,Z1214,Z2144,Z3309⟩,⟨(R u65 Z450 65),(R u21 Z1464 21),Z2394,Z3665⟩,⟨(R u79 Z771 79),(R Z1735 u36 36),(R (R Z2618 u59 59) u179 179),Z4021⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1936 101),(R u57 Z2928 57),Z4132⟩⟩,⟨⟨Z139,(R u57 Z1245 57),(R Z2217 u123 123),Z3427⟩,⟨(R u78 Z504 78),Z1537,(R u79 Z2424 79),Z3767⟩,⟨(R u78 Z818 78),(R Z1788 u36 36),(R u37 (R u21 Z2719 21) 37),Z4042⟩,⟨(R u21 Z1046 21),(R u101 Z1987 101),(R u121 Z2980 121),Z4156⟩⟩,⟨⟨(R u78 Z287 78),Z1328,Z2276,Z3521⟩,⟨(R u12 Z576 12),(R u91 Z1592 91),Z2485,Z3898⟩,⟨Z920,(R u100 Z1859 100),Z2824,(R Z4078 u32 32)⟩,⟨(R u21 Z1083 21),Z2046,(R u57 Z3118 57),(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1107 85),(R u120 Z2051 120),(R u62 Z3168 62)⟩,⟨(R u79 Z331 79),Z1339,(R u101 Z2304 101),Z3550⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u79 Z1599 79),Z2511,Z3905⟩,⟨Z925,(R (R u100 Z1868 100) u116 116),(R u120 Z2837 120),Z4085⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1166 85),(R u121 Z2100 121),(R Z3259 u123 123)⟩,⟨(R u1 Z408 1),(R u91 Z1427 91),(R u78 Z2362 78),Z3632⟩,⟨(R u78 Z714 78),(R u37 (R u1 Z1672 1) 37),(R Z2590 u116 116),Z3997⟩,⟨Z968,(R u101 (R Z1904 u69 69) 101),(R u120 (R Z2906 u116 116) 120),Z4117⟩⟩,⟨⟨(R u1 Z102 1),Z1219,Z2166,Z3319⟩,⟨Z469,(R u85 Z1488 85),Z2409,Z3690⟩,⟨(R u79 Z776 79),(R u100 Z1753 100),(R (R Z2641 u116 116) u123 123),Z4027⟩,⟨Z1016,Z1957,(R u121 Z2934 121),Z4138⟩⟩,⟨⟨(R u12 Z155 12),(R u121 Z1271 121),Z2250,Z3493⟩,⟨(R (R Z538 u15 15) u27 27),(R (R (R Z1574 u15 15) u27 27) u32 32),Z2429,Z3810⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1800 100),(R u101 (R u85 Z2746 85) 101),Z4049⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1999 101),Z3097,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u85 Z1112 85),(R u100 Z2055 100),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z346 79),(R u91 Z1373 91),(R u101 Z2320 101),Z3559⟩,⟨(R u79 (R u78 Z648 78) 79),Z1645,Z2547,Z3910⟩,⟨Z929,(R u37 Z1875 37),(R u120 Z2841 120),Z4089⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1171 85),Z2112,(R u120 Z3295 120)⟩,⟨(R Z429 u137 137),(R Z1446 u76 76),(R u78 Z2373 78),Z3641⟩,⟨(R u78 Z720 78),(R u101 (R u65 Z1698 65) 101),Z2594,Z4005⟩,⟨Z972,(R u37 Z1908 37),(R u120 (R Z2910 u116 116) 120),Z4123⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1224 120),Z2170,Z3325⟩,⟨Z479,Z1500,Z2414,Z3703⟩,⟨(R u79 (R u78 Z805 78) 79),Z1757,Z2649,Z4033⟩,⟨Z1027,(R u37 Z1961 37),(R u121 Z2942 121),Z4143⟩⟩,⟨⟨(R u100 Z177 100),Z1288,Z2255,Z3500⟩,⟨(R u91 (R u79 Z555 79) 91),(R u91 Z1584 91),(R (R Z2457 u44 44) u176 176),Z3821⟩,⟨Z897,Z1811,(R Z2776 u56 56),(R Z4069 u32 32)⟩,⟨(R u85 Z1068 85),Z2020,(R (R Z3102 u116 116) u123 123),(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1133 21),(R u57 Z2067 57),Z3225⟩,⟨Z391,(R (R u91 Z1390 91) u123 123),(R u62 Z2332 62),Z3602⟩,⟨(R u79 Z660 79),Z1653,Z2560,Z3915⟩,⟨(R Z933 u81 81),(R u101 Z1889 101),Z2851,Z4093⟩⟩,⟨⟨(R u65 Z69 65),Z1194,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3300⟩,⟨(R u65 Z443 65),(R u21 Z1455 21),Z2387,Z3651⟩,⟨(R u79 Z754 79),Z1729,Z2613,Z4017⟩,⟨(R Z985 u81 81),(R u101 Z1932 101),(R u57 Z2925 57),Z4127⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1228 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3352⟩,⟨Z495,Z1527,(R u79 Z2418 79),Z3756⟩,⟨(R u79 Z812 79),Z1782,(R (R Z2670 u36 36) u56 56),Z4039⟩,⟨(R Z1041 u116 116),(R u37 Z1972 37),(R u121 Z2974 121),Z4149⟩⟩,⟨⟨(R Z188 u76 76),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u100 Z2263 100),Z3506⟩,⟨(R u12 Z566 12),Z1588,Z2482,Z3854⟩,⟨Z903,(R u100 Z1849 100),(R Z2804 u126 126),(R Z4073 u32 32)⟩,⟨(R u21 Z1078 21),(R u120 (R u100 Z2043 100) 120),(R u62 (R u57 Z3111 57) 62),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1156 85),(R u57 Z2080 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z401,(R u91 Z1421 91),(R u62 Z2343 62),Z3610⟩,⟨(R u78 Z706 78),Z1657,(R (R Z2567 u58 58) u178 178),(R Z3987 u32 32)⟩,⟨Z946,(R u101 Z1894 101),(R u120 Z2888 120),Z4102⟩⟩,⟨⟨Z88,(R u120 Z1215 120),Z2147,(R u120 Z3310 120)⟩,⟨Z455,(R u85 Z1475 85),Z2399,Z3666⟩,⟨(R u79 Z772 79),(R u100 Z1749 100),(R (R Z2619 u59 59) u179 179),Z4023⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1937 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4133⟩⟩,⟨⟨Z141,(R u57 Z1254 57),(R Z2219 u123 123),Z3443⟩,⟨Z505,(R u78 Z1538 78),Z2425,Z3769⟩,⟨(R u78 Z819 78),(R u100 Z1796 100),(R u37 (R u21 Z2720 21) 37),Z4043⟩,⟨(R u21 Z1048 21),(R u101 Z1995 101),(R u121 Z2981 121),Z4157⟩⟩,⟨⟨(R u78 Z288 78),Z1335,(R u37 Z2278 37),Z3524⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u79 Z1595 79),Z2486,Z3900⟩,⟨Z921,(R u100 Z1862 100),Z2825,Z4081⟩,⟨(R u21 Z1085 21),(R u120 Z2047 120),(R u121 Z3143 121),(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1108 85),Z2052,(R u62 Z3178 62)⟩,⟨(R u79 Z334 79),Z1340,(R u101 Z2310 101),Z3551⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1637,(R u121 Z2516 121),Z3907⟩,⟨Z926,(R (R u100 Z1869 100) u116 116),(R u120 Z2838 120),Z4086⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1167 85),(R u121 Z2102 121),(R Z3260 u123 123)⟩,⟨(R u1 Z411 1),(R u91 Z1429 91),Z2366,Z3633⟩,⟨(R u78 Z717 78),(R u37 (R u1 Z1677 1) 37),(R Z2591 u116 116),Z3999⟩,⟨Z969,Z1905,(R u120 (R Z2907 u116 116) 120),Z4118⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1221 120),Z2167,Z3321⟩,⟨(R u12 Z473 12),(R u85 Z1490 85),Z2411,Z3691⟩,⟨Z777,(R u100 Z1754 100),(R (R Z2642 u116 116) u123 123),Z4028⟩,⟨Z1017,Z1958,(R u121 Z2939 121),Z4140⟩⟩,⟨⟨(R u12 Z158 12),(R u121 (R u91 Z1274 91) 121),(R u100 Z2251 100),Z3495⟩,⟨(R u91 (R u79 Z550 79) 91),(R u91 Z1580 91),Z2435,Z3811⟩,⟨Z883,(R u100 Z1801 100),Z2753,(R Z4065 u32 32)⟩,⟨(R u85 Z1060 85),(R u101 Z2000 101),(R (R Z3099 u116 116) u123 123),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1129,(R u120 (R u100 Z2056 100) 120),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R Z349 u69 69),(R u91 Z1375 91),Z2325,Z3560⟩,⟨(R u78 Z651 78),Z1647,Z2548,Z3911⟩,⟨(R Z930 u81 81),(R u37 Z1879 37),(R u120 Z2842 120),Z4090⟩⟩,⟨⟨(R u65 Z65 65),Z1180,Z2117,Z3297⟩,⟨(R u65 Z434 65),Z1447,Z2382,Z3642⟩,⟨(R u78 Z721 78),(R u101 (R u65 Z1703 65) 101),Z2600,Z4006⟩,⟨(R u91 Z979 91),(R u37 Z1910 37),(R u120 (R Z2911 u116 116) 120),Z4124⟩⟩,⟨⟨(R u65 Z118 65),Z1225,Z2181,Z3327⟩,⟨(R Z484 u14 14),(R u62 Z1507 62),(R u79 Z2415 79),Z3752⟩,⟨(R u79 (R u78 Z806 78) 79),Z1758,Z2651,(R Z4035 u32 32)⟩,⟨(R Z1037 u116 116),(R u37 Z1969 37),(R u121 Z2943 121),Z4145⟩⟩,⟨⟨(R u100 Z180 100),Z1305,(R u100 Z2257 100),Z3501⟩,⟨(R u79 Z556 79),(R u91 (R u79 Z1585 79) 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3823⟩,⟨Z898,Z1817,(R u120 Z2791 120),(R Z4070 u32 32)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2026,(R (R Z3103 u116 116) u123 123),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1140 21),(R u57 Z2070 57),Z3226⟩,⟨Z392,(R (R u91 Z1391 91) u123 123),(R u62 Z2335 62),Z3603⟩,⟨(R u78 Z702 78),Z1654,(R (R Z2562 u58 58) u178 178),Z3917⟩,⟨(R Z934 u81 81),(R u101 Z1890 101),Z2852,Z4097⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1206 u32 32) u56 56),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z3307 120)⟩,⟨(R u65 Z446 65),(R u21 Z1456 21),Z2388,Z3661⟩,⟨(R u79 Z757 79),Z1732,(R (R Z2615 u59 59) u179 179),(R Z4019 u32 32)⟩,⟨Z989,(R u101 Z1933 101),(R u57 Z2926 57),Z4128⟩⟩,⟨⟨(R u65 Z129 65),Z1235,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3372⟩,⟨(R u78 Z502 78),(R u78 Z1529 78),Z2420,Z3757⟩,⟨(R u79 Z813 79),Z1785,(R u37 (R u21 Z2710 21) 37),Z4040⟩,⟨(R u21 Z1044 21),(R u101 Z1985 101),(R u121 Z2975 121),Z4151⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2266 100),Z3517⟩,⟨(R u12 Z567 12),(R u79 Z1589 79),Z2483,Z3866⟩,⟨Z906,(R u100 Z1853 100),Z2806,(R Z4074 u32 32)⟩,⟨(R u21 Z1080 21),(R u100 Z2044 100),(R u62 (R u57 Z3112 57) 62),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1157 85),Z2086,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z403,(R u91 Z1422 91),(R u62 Z2346 62),Z3611⟩,⟨(R u78 Z707 78),Z1658,Z2574,Z3989⟩,⟨(R Z957 u27 27),(R u101 Z1896 101),(R u120 Z2893 120),Z4114⟩⟩,⟨⟨(R u1 Z90 1),Z1216,Z2156,(R Z3313 u126 126)⟩,⟨Z459,(R u85 Z1478 85),(R Z2404 u15 15),Z3668⟩,⟨(R u79 Z773 79),(R u100 Z1750 100),(R (R Z2620 u59 59) u179 179),Z4024⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1939 101),(R u121 Z2931 121),Z4134⟩⟩,⟨⟨(R u12 Z146 12),(R Z1256 u27 27),(R Z2220 u123 123),Z3447⟩,⟨Z512,(R u78 Z1540 78),(R u79 Z2426 79),Z3773⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1797 100),(R u101 (R u85 Z2736 85) 101),Z4044⟩,⟨(R u21 Z1049 21),(R u101 Z1996 101),(R u121 Z2982 121),Z4160⟩⟩,⟨⟨(R u78 Z291 78),Z1336,(R u37 Z2287 37),Z3525⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u91 (R u79 Z1596 79) 91),Z2487,Z3901⟩,⟨Z922,(R (R u100 Z1865 100) u116 116),Z2826,Z4082⟩,⟨(R u85 Z1103 85),(R u100 Z2048 100),(R u121 Z3144 121),(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1109 85),(R u120 Z2053 120),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z335 79),(R u91 Z1369 91),(R u101 Z2311 101),Z3553⟩,⟨(R u79 (R u78 Z645 78) 79),Z1639,(R Z2537 u81 81),Z3908⟩,⟨Z927,(R (R u100 Z1870 100) u116 116),(R u120 Z2839 120),Z4087⟩⟩,⟨⟨(R Z61 u130 130),(R u85 Z1168 85),(R u121 Z2106 121),(R Z3262 u123 123)⟩,⟨(R u1 Z414 1),Z1431,(R u78 Z2368 78),Z3635⟩,⟨(R u78 Z718 78),(R u37 (R u1 Z1678 1) 37),Z2592,Z4001⟩,⟨(R u91 Z970 91),(R u37 Z1906 37),(R u120 (R Z2908 u116 116) 120),Z4119⟩⟩,⟨⟨(R u1 Z104 1),Z1222,Z2168,Z3322⟩,⟨(R u12 Z474 12),(R u85 Z1493 85),(R u79 Z2412 79),Z3692⟩,⟨(R u12 Z795 12),Z1755,(R (R Z2644 u116 116) u123 123),Z4029⟩,⟨Z1018,(R u37 Z1959 37),(R u121 Z2940 121),Z4141⟩⟩,⟨⟨(R Z164 u36 36),(R u121 (R u91 Z1277 91) 121),Z2252,Z3496⟩,⟨(R u79 Z551 79),(R u79 Z1582 79),Z2439,Z3816⟩,⟨Z894,Z1808,(R u62 Z2770 62),(R Z4066 u32 32)⟩,⟨(R u85 Z1062 85),Z2009,(R (R Z3100 u116 116) u123 123),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1130 21),(R u120 Z2057 120),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z369,(R u91 Z1384 91),Z2329,Z3598⟩,⟨(R u78 Z654 78),Z1650,Z2551,Z3912⟩,⟨(R Z931 u81 81),(R u37 Z1882 37),Z2849,Z4091⟩⟩,⟨⟨(R u65 Z66 65),Z1182,Z2135,(R u120 Z3298 120)⟩,⟨(R u65 Z437 65),(R u21 Z1449 21),Z2383,Z3644⟩,⟨(R u78 Z722 78),(R u101 (R u65 Z1704 65) 101),Z2606,Z4011⟩,⟨(R u91 Z980 91),(R u37 Z1911 37),(R u57 Z2923 57),Z4125⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1226 120),Z2188,Z3328⟩,⟨(R u78 Z491 78),(R u62 Z1518 62),Z2416,Z3754⟩,⟨(R u79 (R u78 Z807 78) 79),Z1763,Z2656,Z4036⟩,⟨(R Z1039 u116 116),(R u37 Z1970 37),(R u121 Z2944 121),Z4147⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2260 100),Z3503⟩,⟨(R u91 (R u79 Z557 79) 91),(R u91 Z1586 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3824⟩,⟨Z899,(R u100 Z1846 100),(R u120 Z2792 120),(R Z4071 u32 32)⟩,⟨Z1076,(R (R Z2034 u36 36) u56 56),Z3105,Z1076⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 Z1142 21),(R u57 Z2074 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z395,(R (R u91 Z1392 91) u123 123),Z2340,Z3608⟩,⟨(R u78 Z704 78),Z1655,(R (R Z2563 u58 58) u178 178),Z3981⟩,⟨Z936,(R u101 Z1891 101),Z2858,Z4098⟩⟩,⟨⟨(R u65 Z71 65),Z1213,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z3308 120)⟩,⟨(R u65 Z447 65),(R u21 Z1458 21),Z2390,Z3663⟩,⟨(R u79 Z761 79),(R Z1734 u36 36),(R (R Z2616 u59 59) u179 179),Z4020⟩,⟨Z992,(R u101 Z1934 101),(R u57 Z2927 57),Z4130⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3412⟩,⟨(R u78 Z503 78),(R u78 Z1532 78),(R u79 Z2421 79),Z3765⟩,⟨(R u78 Z817 78),(R Z1787 u36 36),(R u37 (R u21 Z2716 21) 37),Z4041⟩,⟨(R u21 Z1045 21),(R u101 Z1986 101),(R u121 Z2976 121),Z4153⟩⟩,⟨⟨(R u78 Z284 78),Z1325,(R Z2272 u76 76),Z3519⟩,⟨(R u12 Z570 12),(R u91 (R u79 Z1591 79) 91),Z2484,Z3868⟩,⟨Z908,(R u100 Z1855 100),Z2823,(R Z4076 u32 32)⟩,⟨(R u21 Z1081 21),(R u120 Z2045 120),(R u57 Z3117 57),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1158 85),(R u121 Z2093 121),Z3246⟩,⟨Z404,(R u91 Z1424 91),Z2356,Z3612⟩,⟨(R u78 Z709 78),Z1659,(R Z2588 u116 116),Z3990⟩,⟨(R Z962 u27 27),(R u101 Z1898 101),(R u120 Z2899 120),Z4115⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1217 120),Z2164,Z3317⟩,⟨(R u12 Z462 12),(R u85 Z1482 85),(R Z2406 u15 15),Z3670⟩,⟨(R u79 Z774 79),(R u100 Z1751 100),Z2636,Z4025⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1940 101),(R u121 Z2932 121),Z4135⟩⟩,⟨⟨(R u12 Z149 12),(R u121 (R u91 Z1265 91) 121),(R Z2221 u123 123),Z3475⟩,⟨(R u12 Z516 12),(R u78 Z1543 78),(R u79 Z2427 79),Z3793⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1798 100),(R u101 (R u85 Z2742 85) 101),Z4045⟩,⟨(R u21 Z1050 21),(R u101 Z1997 101),Z3052,Z4161⟩⟩,⟨⟨(R u78 Z293 78),Z1337,(R u37 Z2290 37),Z3545⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u91 Z1597 91),Z2488,(R Z3903 u32 32)⟩,⟨Z923,(R u100 Z1866 100),(R Z2829 u56 56),Z4083⟩,⟨(R u85 Z1104 85),(R u120 (R u100 Z2049 100) 120),(R u121 Z3150 121),(R u85 Z1104 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
