import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2753145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925283) (lf 57349) (lf 57349)) (lf 11879686309) (lf 117112082825364) (lf 141304224751841)) (node (node (lf 6198790635083801870468) (lf 136353804124246) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 846777897163571364) (lf 123709890863261) (lf 3391797)) (node (lf 14429659287) (lf 1614019) (lf 1062977070778040516) (lf 3506533)) (node (lf 55528894308389) (lf 5167947789) (lf 131407344877774) (lf 10200834072))) (node (node (node (lf 1089541) (lf 136350717116456) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 122060220711062) (lf 3416479)) (node (node (lf 7674638247921714299016) (lf 15435915366) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12416622745) (lf 69825498701855) (lf 3227973)) (node (lf 720660063086346376) (lf 125907840311429) (lf 1071984270166999206) (lf 3482023)) (node (lf 8412526037914533249156) (lf 7449747535) (lf 1666398938913718322) (lf 10469228572))) (node (node (node (lf 2617319431) (lf 14228676692) (lf 2617319431) (lf 2617319431)) (lf 26941055115281) (lf 53332555817045) (lf 3424537)) (node (lf 117108257235091) (lf 12550824091) (lf 53332690051153) (lf 3211601)) (node (lf 156136825397260) (lf 127007486173319) (lf 909419) (lf 3391869)) (node (lf 26940786663433) (lf 53331750395921) (lf 140754200363192) (lf 1335326))) (node (node (node (lf 22541666230281) (lf 1032259) (lf 22541666230281) (lf 22541666230281)) (lf 1482931) (lf 105181121531399715726983244) (lf 3326247)) (node (lf 7822230220957885309074) (lf 8523341855) (lf 1153045214430625952) (lf 3277149)) (node (lf 88521156264080) (lf 745551) (lf 110016824868412175078228012) (lf 10939924496)) (node (lf 385069) (lf 5839151123) (lf 208915598884956) (lf 11275624488)))) (node (node (node (node (lf 548883) (lf 1032227) (lf 548883) (lf 548883)) (lf 11611185293) (lf 47834326425623) (lf 141304157634784)) (node (node (lf 112710479126669) (lf 126458870415456) (lf 112710479126669) (lf 112710479126669)) (lf 846777897163456660) (lf 139103053717661) (lf 3522869)) (node (lf 1253401) (lf 1613893) (lf 1062977070777794724) (lf 3424615)) (node (lf 55528894275589) (lf 15906513101) (lf 7315529777) (lf 10201096216))) (node (node (node (lf 4630814725) (lf 13087703092) (lf 4630814725) (lf 4630814725)) (lf 16040452263) (lf 8255152219) (lf 3383707)) (node (node (lf 3422740499) (lf 15436071014) (lf 3422740499) (lf 3422740499)) (lf 16711622809) (lf 69825364418639) (lf 3211591)) (node (lf 828750302635262088) (lf 56630687948871) (lf 136904835916005) (lf 3424627)) (node (lf 56627600613383) (lf 7449731087) (lf 1859795) (lf 10469531676))) (node (node (node (lf 4765048839) (lf 15033983072) (lf 4765048839) (lf 4765048839)) (lf 3288702993) (lf 51133398294557) (lf 3244315)) (node (lf 86321931657349) (lf 139100906021045) (lf 193520556818512) (lf 3424597)) (node (lf 121508719763613) (lf 15637995717) (lf 1958123) (lf 3506557)) (node (lf 1333088032240467976) (lf 14027448465) (lf 2056315) (lf 1597470))) (node (node (node (lf 92919001325703) (lf 125358553464916) (lf 92919001325703) (lf 92919001325703)) (lf 1466515) (lf 105181121517887267174711324) (lf 3457321)) (node (lf 47830433718291) (lf 12819316910) (lf 8634112179769926238370) (lf 3318163)) (node (lf 303139) (lf 1794253) (lf 1067481769849749676) (lf 13087408144)) (node (lf 1417379) (lf 14698602707) (lf 141304224653533) (lf 1335363)))) (node (node (node (node (lf 1335429) (lf 13087604776) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 1540278906820018198) (lf 3219847)) (node (node (lf 17043571204103) (lf 138553498501216) (lf 17043571204103) (lf 17043571204103)) (lf 12819259559) (lf 53332690034775) (lf 3375425)) (node (lf 153933305790472) (lf 11953940561512599404548) (lf 1612349146651181126) (lf 3309933)) (node (lf 99517145063557) (lf 13758931085) (lf 202317522141232) (lf 123155503644696))) (node (node (node (lf 11074117765) (lf 125356405981236) (lf 11074117765) (lf 11074117765)) (lf 1450033) (lf 14967087323) (lf 3244301)) (node (node (lf 14161191059) (lf 16913358972) (lf 14161191059) (lf 14161191059)) (lf 136901614182553) (lf 105784551419033653416149022) (lf 3162443)) (node (lf 10404224882845128286226) (lf 14430101703) (lf 136904835915945) (lf 3424633)) (node (lf 11342766215) (lf 16040730831) (lf 2039929) (lf 123155772080156))) (node (node (node (lf 13355835527) (lf 15436636262) (lf 13355835527) (lf 13355835527)) (lf 401425) (lf 53332555767837) (lf 3522845)) (node (lf 117108257235077) (lf 139100905971869) (lf 141302345490641) (lf 3359063)) (node (lf 52228882882575) (lf 127557309087940) (lf 8389501029) (lf 3408255)) (node (lf 92919941079177) (lf 123709085556881) (lf 8523833435) (lf 15301640222))) (node (node (node (lf 9731907717) (lf 136353669906516) (lf 9731907717) (lf 9731907717)) (lf 20669964338) (lf 123709890977949) (lf 3244331)) (node (lf 47830836371475) (lf 21475344432) (lf 1603340847750594628) (lf 3473761)) (node (lf 1351843) (lf 1053962173398220994) (lf 7449927759) (lf 125353990062096)) (node (lf 1532079) (lf 1531274456545771588) (lf 1153060609606779068) (lf 14362632278)))) (node (node (node (node (lf 1597575) (lf 125355600674856) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 118211661586583) (lf 3293443)) (node (node (lf 113261375774854) (lf 15772450916) (lf 113261375774854) (lf 113261375774854)) (lf 101167016493206) (lf 69825498701911) (lf 3506497)) (node (lf 88520954929289) (lf 15369674949) (lf 128108608413863) (lf 3375473)) (node (lf 125905692565637) (lf 8707854109071898083468) (lf 1007667) (lf 15771828248))) (node (node (node (lf 7231862348606289805445) (lf 136351522422836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719377) (lf 14967070875) (lf 3293463)) (node (node (lf 14161240211) (lf 16644030584) (lf 14161240211) (lf 14161240211)) (lf 12685107355) (lf 123160269373654) (lf 3293515)) (node (lf 119859250946194) (lf 14430036103) (lf 15638241449) (lf 3539321)) (node (lf 15503515783) (lf 16040714383) (lf 3080313) (lf 136349911810076))) (node (node (node (lf 7305658333200028598407) (lf 16643981379) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466419) (lf 68725718556749) (lf 3227941)) (node (lf 117110136348821) (lf 4228341791) (lf 1153045214564942032) (lf 3490135)) (node (lf 88521223381137) (lf 127557309087880) (lf 8389500973) (lf 3539327)) (node (lf 8560081976655523119240) (lf 5839167571) (lf 1135045110511911098) (lf 16643981342))) (node (node (node (lf 92919001391241) (lf 125358687682646) (lf 92919001391241) (lf 92919001391241)) (lf 103915996995749) (lf 123709890928845) (lf 3457325)) (node (lf 10268893331) (lf 565315) (lf 130307766132933) (lf 3375461)) (node (lf 1351717) (lf 7315529805) (lf 69826438291535) (lf 138548129792016)) (node (lf 7315267629) (lf 186923151433796) (lf 1720444884832075870) (lf 15435874339))))) (node (node (node (node (node (lf 155653) (lf 16643981347) (lf 155653) (lf 155653)) (lf 12685025453) (lf 990909030104334484) (lf 17249042680)) (node (node (lf 24740957921293) (lf 138552827412566) (lf 24740957921293) (lf 24740957921293)) (lf 846777897163571348) (lf 139103322218653) (lf 3424565)) (node (lf 14429642899) (lf 1630403) (lf 1062977070778040484) (lf 3539301)) (node (lf 55528088969221) (lf 7315628109) (lf 131407344681134) (lf 10939990040))) (node (node (node (lf 2483101701) (lf 138549740404776) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 1794139) (lf 3449251)) (node (node (lf 7674638256168252850316) (lf 15772467302) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16711622837) (lf 69825364451415) (lf 3293509)) (node (lf 828750302635278484) (lf 125908377182341) (lf 1044962122311188646) (lf 3539313)) (node (lf 8412526040113556504708) (lf 6375989319) (lf 2056419) (lf 10940022812))) (node (node (node (lf 4764803079) (lf 14362001475) (lf 4764803079) (lf 4764803079)) (lf 3288703017) (lf 68725987057755) (lf 3473689)) (node (lf 99516339626131) (lf 16845856923) (lf 1585320401457348688) (lf 3342673)) (node (lf 103914654638235) (lf 127008023044231) (lf 876643) (lf 3416479)) (node (lf 26940786647049) (lf 6510223377) (lf 17181909176) (lf 11274616862))) (node (node (node (lf 9739988966106397196292) (lf 1597566) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12550840499) (lf 105180088500219139439820828) (lf 3375401)) (node (lf 7822230220957885309060) (lf 69823216705567) (lf 1859683) (lf 3293533)) (node (lf 123156108116120) (lf 12175328519692063703106) (lf 139104127590605) (lf 92368640737296)) (node (lf 876603) (lf 14430150867) (lf 208915598770268) (lf 12080021539)))) (node (node (node (node (lf 9518817198302440767492) (lf 1335422) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 52232641372183) (lf 3162371)) (node (node (lf 112710479093893) (lf 15033262176) (lf 112710479093893) (lf 112710479093893)) (lf 12416606375) (lf 139103053652125) (lf 3211583)) (node (lf 153933305790472) (lf 55531042086981) (lf 1892455) (lf 3457383)) (node (lf 88255274378863047984037892) (lf 14027432077) (lf 202317522370640) (lf 13087473688))) (node (node (node (lf 10000343173) (lf 116560312827956) (lf 10000343173) (lf 10000343173)) (lf 12819226767) (lf 6241869851) (lf 3178761)) (node (node (lf 5570224147) (lf 16643981419) (lf 5570224147) (lf 5570224147)) (lf 101716973658265) (lf 52232641437727) (lf 3227975)) (node (lf 17044376608787) (lf 56630687883271) (lf 15638257893) (lf 3252619)) (node (lf 10846892702916925472774) (lf 100949364644900102929432590) (lf 1859763) (lf 13087506460))) (node (node (node (lf 10134560903) (lf 15301640259) (lf 10134560903) (lf 10134560903)) (lf 3288670225) (lf 68725718605853) (lf 3293467)) (node (lf 99516339658901) (lf 139100906021021) (lf 193520556802128) (lf 3473749)) (node (lf 8117288054694580748428) (lf 13356277897) (lf 1925347) (lf 3539325)) (node (lf 1333091880732508168) (lf 123709085573265) (lf 8523849851) (lf 14227767326))) (node (node (node (lf 10268778631) (lf 126458065109076) (lf 10268778631) (lf 10268778631)) (lf 12550824083) (lf 105181121531399715324264476) (lf 3522857)) (node (lf 17044108140551) (lf 21475344432) (lf 1876069) (lf 3375457)) (node (lf 319523) (lf 1695939) (lf 1135037413930401964) (lf 116557896908816)) (node (lf 1532077) (lf 14430134419) (lf 141304224522429) (lf 1597603)))) (node (node (node (node (lf 1597573) (lf 116559507521576) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 1540282755446259734) (lf 3227907)) (node (node (lf 25840603766799) (lf 15033417824) (lf 25840603766799) (lf 25840603766799)) (lf 12819161239) (lf 69825498701915) (lf 3408193)) (node (lf 153933305790472) (lf 14295867589) (lf 1612349146651181094) (lf 3342701)) (node (lf 125906229469349) (lf 15906611405) (lf 202317387923504) (lf 125354526933016))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (lf 3288719401) (lf 14832853203) (lf 3293453)) (node (node (lf 10403111059) (lf 1032299) (lf 10403111059) (lf 10403111059)) (lf 4228341811) (lf 105785658228184424664121374) (lf 3195211)) (node (lf 10404369013426501148690) (lf 15503843527) (lf 15638257833) (lf 3449251)) (node (lf 15503532199) (lf 14966972615) (lf 3080313) (lf 125354795368476))) (node (node (node (lf 11208417415) (lf 876611) (lf 11208417415) (lf 11208417415)) (lf 97318524493969) (lf 68725987057741) (lf 3359007)) (node (lf 117110136316053) (lf 139100905906333) (lf 123710025113761) (lf 3408215)) (node (lf 52231030431767) (lf 114362498449544) (lf 7315693645) (lf 3441023)) (node (lf 128104447402121) (lf 15101206673) (lf 8523833403) (lf 15435874334))) (node (node (node (lf 92919001325701) (lf 138552693194836) (lf 92919001325701) (lf 92919001325701)) (lf 169328347856932) (lf 139103053766869) (lf 3260715)) (node (lf 47830836371463) (lf 21475344432) (lf 1603340847750594596) (lf 3490145)) (node (lf 1368227) (lf 1679437) (lf 7449927727) (lf 126453501706256)) (node (lf 1532067) (lf 186923151433810) (lf 1139548160517701820) (lf 15033720928)))) (node (node (node (node (lf 1335443) (lf 126455112319016) (lf 1335443) (lf 1335443)) (lf 3154436111) (lf 122060220809414) (lf 3318163)) (node (node (lf 1187857) (lf 136354743648356) (lf 1187857) (lf 1187857)) (lf 104465954029718) (lf 53332690001951) (lf 3522881)) (node (lf 101715631349911) (lf 14295801989) (lf 127008828350631) (lf 3408241)) (node (lf 125906229436549) (lf 1695823) (lf 811091) (lf 136349643374616))) (node (node (node (lf 1105927) (lf 138550545711156) (lf 1105927) (lf 1105927)) (lf 401455) (lf 14698569883) (lf 3326231)) (node (node (lf 7748434236364146507923) (lf 16912466044) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16845873339) (lf 123160269373646) (lf 3342667)) (node (lf 1286173) (lf 15503777927) (lf 16712016041) (lf 3187075)) (node (lf 8486285992611741450374) (lf 1712209) (lf 3080313) (lf 138548935098396))) (node (node (node (lf 1122313) (lf 16644595832) (lf 1122313) (lf 1122313)) (lf 3959857203) (lf 51132995575837) (lf 3211559)) (node (lf 117110136283269) (lf 8523341883) (lf 1013431976714698912) (lf 3539287)) (node (lf 123705863938201) (lf 127557309071496) (lf 7315497005) (lf 83572547584016)) (node (lf 8560118005452542083208) (lf 6107603027) (lf 2072701) (lf 16912449566))) (node (node (node (lf 10268844169) (lf 126458199326806) (lf 10268844169) (lf 10268844169)) (lf 103916265447589) (lf 139103322218709) (lf 3277107)) (node (lf 118207768879251) (lf 581699) (lf 130307766132901) (lf 3391845)) (node (lf 29140078370853) (lf 5436448781) (lf 69826438291503) (lf 9664708624)) (node (lf 3020201997) (lf 121510330785941) (lf 1720444884832075838) (lf 15436374118))))) (node (node (node (node (node (lf 548869) (lf 16644333688) (lf 548869) (lf 548869)) (lf 15906250925) (lf 120960574849172) (lf 17249042656)) (node (node (lf 42333143965709) (lf 14362329174) (lf 42333143965709) (lf 42333143965709)) (lf 828761849185206420) (lf 139103053717709) (lf 3473717)) (node (lf 14429642887) (lf 1728707) (lf 1044961022799544484) (lf 3359079)) (node (lf 29140078338053) (lf 14027432133) (lf 7449976881) (lf 92369177608216))) (node (node (node (lf 4630585349) (lf 11275321384) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 6376104027) (lf 3514795)) (node (node (lf 7674638256168252850312) (lf 136354877866086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12416524441) (lf 52232909938719) (lf 3342661)) (node (lf 828746454143238280) (lf 8412670172895966150788) (lf 1071984270166769830) (lf 3359091)) (node (lf 1368103) (lf 7449731143) (lf 2056403) (lf 92369446043676))) (node (node (node (lf 2617434119) (lf 14362894422) (lf 2617434119) (lf 2617434119)) (lf 3288702993) (lf 53332555816989) (lf 3490073)) (node (lf 117108525670547) (lf 9224227824150620029082) (lf 193520556818524) (lf 3375445)) (node (lf 88521223348365) (lf 8486466157489704943750) (lf 1007723) (lf 3441021)) (node (lf 1333091880732508196) (lf 12396644407632502292496) (lf 16712007864) (lf 12080021534))) (node (node (node (lf 9740061023700435124228) (lf 117661971955796) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12148170899) (lf 105181121531399715726983196) (lf 3408169)) (node (lf 1237015) (lf 69823216607263) (lf 6913040483) (lf 3342685)) (node (lf 123156108116112) (lf 1695949) (lf 139104127590573) (lf 98965710602256)) (node (lf 10994736881380318609442) (lf 14698586323) (lf 141304224768221) (lf 12080930868)))) (node (node (node (node (lf 1106053) (lf 98967321215016) (lf 1106053) (lf 1106053)) (lf 15906349229) (lf 1540282755446358086) (lf 3187075)) (node (node (lf 918828892453732493) (lf 15772418144) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819308711) (lf 9298167940976811278492) (lf 3277119)) (node (lf 153933305790472) (lf 55531042021381) (lf 61029808365639) (lf 3506535)) (node (lf 99517413531813) (lf 14832738501) (lf 202317522370608) (lf 116558433779736))) (node (node (node (lf 11074084997) (lf 117659824472116) (lf 11074084997) (lf 11074084997)) (lf 16040583343) (lf 6376087635) (lf 3211529)) (node (node (lf 10134659219) (lf 16644923512) (lf 10134659219) (lf 10134659219)) (lf 136901614280873) (lf 69825364418591) (lf 3293511)) (node (lf 32437673631771) (lf 12027664488512300269574) (lf 128108608659625) (lf 3375481)) (node (lf 11745435815) (lf 14027448519) (lf 1728691) (lf 116558702215196))) (node (node (node (lf 11208302727) (lf 15302418532) (lf 11208302727) (lf 11208302727)) (lf 401449) (lf 53332555767885) (lf 3391773)) (node (lf 117108525703317) (lf 103915996946589) (lf 141302345490653) (lf 3490133)) (node (lf 8117414157133615890572) (lf 15638077639) (lf 2056427) (lf 3359103)) (node (lf 1333091880732491784) (lf 15101206733) (lf 8389615707) (lf 14362001438))) (node (node (node (lf 11342520455) (lf 14227955796) (lf 11342520455) (lf 11342520455)) (lf 1482805) (lf 123709890978005) (lf 3162411)) (node (lf 47830836387863) (lf 21475344432) (lf 55531981545509) (lf 3408225)) (node (lf 417827) (lf 1794255) (lf 1957999) (lf 117657408552976)) (node (lf 1925293) (lf 8043744303020015894674) (lf 139104127525053) (lf 14228414548)))) (node (node (node (node (lf 1204359) (lf 117659019165736) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 12617996332616565440534) (lf 3252619)) (node (node (lf 113809185431687) (lf 126459138850916) (lf 113809185431687) (lf 113809185431687)) (lf 104465954128038) (lf 53332690034719) (lf 3440961)) (node (lf 18790686728) (lf 15369609413) (lf 1612345298024710182) (lf 3285391)) (node (lf 125905424130181) (lf 14832738445) (lf 1007715) (lf 126454038577176))) (node (node (node (lf 13221666949) (lf 12080472116) (lf 13221666949) (lf 13221666949)) (lf 26941189333009) (lf 16846135515) (lf 3211543)) (node (node (lf 12013723795) (lf 1925246) (lf 12013723795) (lf 12013723795)) (lf 4228341787) (lf 123710025195735) (lf 3244363)) (node (lf 102814874558611) (lf 13893165191) (lf 16712016101) (lf 3473785)) (node (lf 127004935774343) (lf 16040714439) (lf 3080313) (lf 126454307012636))) (node (node (node (lf 13355901063) (lf 1925187) (lf 13355901063) (lf 13355901063)) (lf 97318457409704) (lf 53332555702301) (lf 3522847)) (node (lf 99516339626117) (lf 1135011022429847708) (lf 141302345490593) (lf 3424599)) (node (lf 10551960982613777399830) (lf 1044949476048404616) (lf 7315693613) (lf 3473791)) (node (lf 6789194545579406164104) (lf 1008921229322190992) (lf 16980599003) (lf 876574))) (node (node (node (lf 10268778629) (lf 14228111444) (lf 10268778629) (lf 10268778629)) (lf 169328347856932) (lf 121510733455517) (lf 3309867)) (node (lf 10256524826167014998022) (lf 2621488) (lf 1603336999258325028) (lf 3514795)) (node (lf 1466531) (lf 5436448837) (lf 8523735119) (lf 9664552976)) (node (lf 1053944579064430754) (lf 186922681647172) (lf 1153060608667254972) (lf 15301640227)))) (node (node (node (node (lf 1597587) (lf 11275165736) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 122060220809366) (lf 3326211)) (node (node (lf 26939175837705) (lf 138553766936676) (lf 26939175837705) (lf 26939175837705)) (lf 104465551376534) (lf 69825498701903) (lf 3547567)) (node (lf 88520954912905) (lf 15369543813) (lf 131407143297191) (lf 3441009)) (node (lf 6641602578041397330052) (lf 5436465223) (lf 811059) (lf 138548666662936))) (node (node (node (lf 1006706695) (lf 12080627764) (lf 1006706695) (lf 1006706695)) (lf 3288719377) (lf 9224371956933029675162) (lf 3375385)) (node (lf 86321931657363) (lf 12819325083) (lf 123160269340878) (lf 3359055)) (node (lf 156132597514252) (lf 127008023109831) (lf 1117020816129425576) (lf 3219847)) (node (lf 1384489) (lf 6510223439) (lf 141303956185273) (lf 10470015004))) (node (node (node (lf 22541666164743) (lf 16912449603) (lf 22541666164743) (lf 22541666164743)) (lf 3557187603) (lf 68725718556701) (lf 3227943)) (node (lf 6641530511650192507012) (lf 4228243487) (lf 1153045214564941984) (lf 3391835)) (node (lf 123705863938193) (lf 647245) (lf 68726792429645) (lf 85771570872336)) (node (lf 8560118009301034123400) (lf 5704933395) (lf 1711436586065690716) (lf 1032222))) (node (node (node (lf 11342585993) (lf 14362173526) (lf 11342585993) (lf 11342585993)) (lf 101716973625493) (lf 123709890928797) (lf 3309875)) (node (lf 10268893319) (lf 680003) (lf 128108474179749) (lf 3424613)) (node (lf 55528357437477) (lf 6241755205) (lf 110621361574202983892762670) (lf 85772107743256)) (node (lf 7315234853) (lf 120960574963908) (lf 1720444884831944766) (lf 1925155))))) (node (node (node (node (node (lf 548871) (lf 16912769148) (lf 548871) (lf 548871)) (lf 12684992677) (lf 1761367) (lf 17249009888)) (node (node (lf 9887797121270329483268) (lf 125359358771296) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 846776247694688404) (lf 121510330736797) (lf 3506485)) (node (lf 963853893275631750) (lf 1859779) (lf 1062975421309026468) (lf 3408231)) (node (lf 55528894341157) (lf 14832771277) (lf 7449747505) (lf 98966247473176))) (node (node (node (lf 4630618117) (lf 12080144436) (lf 4630618117) (lf 4630618117)) (lf 12819226791) (lf 6241869907) (lf 3547567)) (node (node (lf 7674638256168252833928) (lf 138553901154406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16711622825) (lf 69825364451359) (lf 3162439)) (node (lf 828750302635278472) (lf 1630279) (lf 1071983720075411622) (lf 3391859)) (node (lf 56628003282983) (lf 7449862223) (lf 2056371) (lf 98966515908636))) (node (node (node (lf 4764917767) (lf 15033172035) (lf 4764917767) (lf 4764917767)) (lf 401453) (lf 68725718605909) (lf 3522841)) (node (lf 117110136283283) (lf 103916399665309) (lf 1585320401457348688) (lf 3391829)) (node (lf 103914654638229) (lf 14027382981) (lf 1941739) (lf 3473789)) (node (lf 10920688686960707141640) (lf 15101206735) (lf 140754200363192) (lf 548894))) (node (node (node (lf 9731907719) (lf 123159530176596) (lf 9731907719) (lf 9731907719)) (lf 1532083) (lf 105181121531399715726917660) (lf 3424553)) (node (lf 17044108140563) (lf 11732696719070832476190) (lf 15504023779) (lf 3211615)) (node (lf 1335331) (lf 1679555) (lf 130307497500845) (lf 9664225296)) (node (lf 1433773) (lf 14295916691) (lf 141304224768189) (lf 1597475)))) (node (node (node (node (lf 1204357) (lf 11274838056) (lf 1204357) (lf 1204357)) (lf 15906218125) (lf 1540282755446358038) (lf 3195139)) (node (node (lf 918828892453707908) (lf 136354475212896) (lf 918828892453707908) (lf 918828892453707908)) (lf 12416508055) (lf 1826911) (lf 3350935)) (node (lf 18790686742) (lf 11953868503918561476612) (lf 56631493189671) (lf 3539303)) (node (lf 125905692598437) (lf 15906480325) (lf 1657385143260282928) (lf 117657945423896))) (node (node (node (lf 13221568645) (lf 123157382692916) (lf 13221568645) (lf 13221568645)) (lf 16040452239) (lf 104576584825608357357961242) (lf 3227913)) (node (node (lf 12013707411) (lf 16912449643) (lf 12013707411) (lf 12013707411)) (lf 136901614280857) (lf 69825364353055) (lf 3342663)) (node (lf 50029859676187) (lf 12027736546106338197510) (lf 16712016103) (lf 3408249)) (node (lf 127005338443943) (lf 14966989007) (lf 137454121795762) (lf 117658213859356))) (node (node (node (lf 13355786375) (lf 15435874371) (lf 13355786375) (lf 13355786375)) (lf 3288670225) (lf 68725987057749) (lf 3490077)) (node (lf 99516071190661) (lf 139100905971885) (lf 123710025212065) (lf 3539285)) (node (lf 34636696838159) (lf 15637995657) (lf 1941613) (lf 3383707)) (node (lf 101716168335525) (lf 14027432081) (lf 8389615675) (lf 15033171998))) (node (node (node (lf 84122371432581) (lf 15772319828) (lf 84122371432581) (lf 84122371432581)) (lf 169328347856932) (lf 139103322218715) (lf 3195179)) (node (lf 47830433718279) (lf 2621502) (lf 59930162274341) (lf 3440993)) (node (lf 811043) (lf 1794243) (lf 8523735143) (lf 123154966773776)) (node (lf 1433763) (lf 1744981) (lf 1153060609606910172) (lf 14362001443)))) (node (node (node (node (lf 1335431) (lf 123156577386536) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 122609976631495) (lf 3260675)) (node (node (lf 113261375783055) (lf 15301697636) (lf 113261375783055) (lf 113261375783055)) (lf 104465954128022) (lf 53332690001999) (lf 3473729)) (node (lf 88520954929301) (lf 13758931077) (lf 1612349146650951718) (lf 3309935)) (node (lf 125906229502117) (lf 15906480269) (lf 1007699) (lf 10201423896))) (node (node (node (lf 13221798021) (lf 15772057652) (lf 13221798021) (lf 13221798021)) (lf 3288719401) (lf 16846151899) (lf 3277079)) (node (node (lf 14161207443) (lf 138555109113976) (lf 14161207443) (lf 14161207443)) (lf 12819341499) (lf 123710025162959) (lf 3260747)) (node (lf 102265051635858) (lf 15503909063) (lf 136904835899561) (lf 3506553)) (node (lf 15503581351) (lf 16040845519) (lf 3080313) (lf 10469859356))) (node (node (node (lf 13356032135) (lf 1597547) (lf 13356032135) (lf 13356032135)) (lf 97318457409680) (lf 68725987057693) (lf 3178789)) (node (lf 117108525670533) (lf 1564735) (lf 141302345474257) (lf 3473751)) (node (lf 10551960982613777367054) (lf 127556637982856) (lf 8389501005) (lf 3506559)) (node (lf 8560118009301034123428) (lf 1728595) (lf 16980598971) (lf 1925150))) (node (node (node (lf 11342520453) (lf 123159664394326) (lf 11342520453) (lf 11342520453)) (lf 20669964324) (lf 139103053766813) (lf 3326251)) (node (lf 10256777031044682629126) (lf 1597507) (lf 1603340847750348836) (lf 3539297)) (node (lf 1859747) (lf 6241787981) (lf 8523735087) (lf 136349106503696)) (node (lf 3288703013) (lf 1531274456545771588) (lf 69826438225983) (lf 15302156388)))) (node (node (node (node (lf 873787397950718084) (lf 15771959336) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 118211594469526) (lf 3350935)) (node (node (lf 114910844690577) (lf 15301853284) (lf 114910844690577) (lf 114910844690577)) (lf 12416622761) (lf 53332689936415) (lf 3178821)) (node (lf 101715094446217) (lf 125908377247941) (lf 1071984270166999238) (lf 3457393)) (node (lf 8412490009117514285188) (lf 6376005711) (lf 679987) (lf 10201579544))) (node (node (node (lf 1543577607) (lf 14227767363) (lf 1543577607) (lf 1543577607)) (lf 3288703017) (lf 1810525) (lf 3408153)) (node (lf 99516071190675) (lf 16845889723) (lf 1843297) (lf 3178833)) (node (lf 156136825397274) (lf 118211393151111) (lf 893035) (lf 3375485)) (node (lf 26940786663461) (lf 6510223437) (lf 17181909224) (lf 286750))) (node (node (node (lf 22541666164741) (lf 16913031292) (lf 22541666164741) (lf 22541666164741)) (lf 11289668610479358230546) (lf 68725718491165) (lf 3309863)) (node (lf 7822122132367603810436) (lf 8523341871) (lf 1153045214564843680) (lf 3178845)) (node (lf 123705863905425) (lf 745549) (lf 68726792429613) (lf 9663922192)) (node (lf 8560118009301034107016) (lf 6107619411) (lf 208915598884972) (lf 11274616867))) (node (node (node (lf 11342651529) (lf 15772336214) (lf 11342651529) (lf 11342651529)) (lf 103915996881045) (lf 139103322218701) (lf 3375413)) (node (lf 118207768879239) (lf 811075) (lf 130307497435301) (lf 3457381)) (node (lf 29139809902597) (lf 7315497029) (lf 131407143362735) (lf 10200793112)) (node (lf 11068532859376786243596) (lf 120960574963860) (lf 1720444884026638398) (lf 1335403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22f619484970819 0x22fe32087330ddd 0x17f2460c261052d 0xf6420748c38b96) (w 0x231e2cb85fc918b 0x1bea464c53306a9 0x232e38d86fb8e86 0x18f431486d10825)) (q (w 0x233e24d8113119b 0x1b42468c49b0825 0x1d0c3a048d38e9e 0x177446bc6ed11ab) (w 0x157422988d9898a 0x17402f800a91b7 0x237e2d5852091bb 0x282470c56f0bf5))) (q (q (w 0x23e1b8808f012a 0x52c0a682b90271 0x52e469863c8273 0x167c207414d881e) (w 0xd4062801e91c7 0xffa472c3fd07fe 0xfca473c5ef0b4a 0x1d3c3a648e987b2)) (q (w 0x17f4476c73f11d7 0x23be2e584ad0bc2 0x23c625b83310841 0x23ce06d831b0801) (w 0x235438d48f58b4a 0x23e62c585dd11ef 0x234247dc59f04e1 0x139428848d181da)))) (q (q (q (w 0x19363a1864c91fb 0x23fe3a6874f0e59 0x14ec2e349018b6e 0x1b443a786c48b8f) (w 0x1a4a482c40d1207 0x1cf435949078e86 0x242e3a786ea9213 0x243e264890d8e9a)) (q (w 0x1c9631487250b41 0x1b5a488c7330d05 0x1b1a489c70b0e42 0x245e37689158e86) (w 0x16da48cc5390a01 0x1b4248dc6230e62 0x6cc291490b9216 0x148a48fc337123b))) (q (q (w 0x1bd43794921866e 0x1324492c6991247 0x241c340492785e2 0x131a495c2eb1253) (w 0xcdc20f492d8dda 0x24c639986c8925f 0x130a499c5970bf1 0xff2261c3f9122e)) (q (w 0xce421049358626 0xab615685c6926f 0x1cfa49cc74f0d21 0x18d407a493b8e9e) (w 0x1a544888276927b 0x34c3d6493f85d6 0xc4c20249418f4e 0x96c2fc82e69287))))) (q (q (q (q (w 0x1d3c38c49458b32 0x17124a4c705128f 0x34c438494b8a76 0x186c31c494d9072) (w 0x18e6312864e8c37 0x193e41e80d310e9 0x1bcc2db86250e6d 0x19d437486b8929f)) (q (w 0xa624a8c1e506c6 0x99414149538362 0x187c33b4955818e 0x1d0c397467783ca) (w 0xf8c1ff49578d02 0x256e0d8829a92b3 0x17c24aec59d09e9 0xb5c179495f85a2))) (q (q (w 0x32c066882a92c3 0x12241ff49419282 0x11d4243837092c7 0x5440a7892692cb) (w 0xa84152880c829f 0x249e15287a482a3 0x1a0231dc61f0c75 0x216c00f49678e86)) (q (w 0xa9440e485b900a 0x25ae37a868692d3 0x25be139896d8d9a 0x1c84365497187ea) (w 0x25d61fa89738dfe 0x314202497789ea 0x25ee134801e92f3 0xa0a4bec1b30a49)))) (q (q (q (w 0x6b414d497f85a2 0x24e649c874c9303 0x24a417a498385e6 0x261e37a86cc930b) (w 0x1f3a4c4c4d50be1 0x5cc0ed498b82b6 0x1ccc398498d82e2 0x16d44c8c695131f)) (q (w 0x1cba4cac2f31327 0x16dc1fa8997922a 0x24da4cdc3d91333 0x1d3c3824937896a) (w 0x17f24cfc6f9133b 0x16b414c49a18ba2 0x10f62ea843c9347 0xfd24d2c2590531))) (q (q (w 0x19d40f249a78b3e 0x251e4a3874c8ceb 0x6d40ee49a98bf6 0x25ec14c49ab8a66) (w 0x16ca4bdc1b30676 0x166413949ad932e 0x26c649c88e0935f 0x1f263e087c9003d)) (q (w 0x26ce0b981750531 0x7a4bfc26112fd 0x26d643180fd01f2 0x2392488c9110e89) (w 0x1ccc3a248e592ca 0x26de48885e092cb 0x604126898504ed 0x26ee2a885e29373)))))) (q (q (q (q (q (w 0x20524dec4570bc1 0xdc24dfc1b31372 0x100420283e50726 0x73c105819d0066) (w 0x21e418c85010a0a 0x21fc0b9882d137e 0x73e2e282a30b8a 0x121c18980d70809)) (q (w 0xf941f38371003e 0x121c4a148e591ca 0x26fe49482709287 0xbd24e0c24d05e9) (w 0x16c1ad49c38462 0x177a4e3c3bb138b 0xa8c3c349c991da 0xaa43c649cb8552))) (q (q (w 0x273e2f285ae939b 0xbbc483c9070e81 0x274e3a1866493a3 0x9bc0e289d58d02) (w 0xbd24ebc181049a 0x32409449d984a2 0x199c399869493b7 0x9444df82f493bb)) (q (w 0x278618c850493bf 0x278e0bc81810f26 0x1e4a4f2c3e506e1 0xcc4f089e79372) (w 0x27a61898485080a 0x121413b89b70f39 0x1d6a4f5c3fd087e 0xc4c1ad83cf13be)))) (q (q (q (w 0x27844eb879293bf 0x1e7a4efc9df005a 0x1b4420689ed8932 0x16642f0873f0c52) (w 0x27a43ce845713be 0x6943c382a70f0a 0xa8c2e249e98b8a 0x277c2cf89e893df)) (q (w 0x17141538785034a 0x17244f549df8f0e 0x277c00f83e70b5e 0xa9c145878513c6) (w 0x5cc19383030626 0x277e3c385c500ae 0x1a0c47dc8fb0819 0x1d1431486230da2))) (q (q (w 0x115c24c85e10e7e 0x17242ea879d0f3e 0x278c14585ae93c7 0x1e1c4ef837107ca) (w 0x1714472877d13de 0xc0c19b83330f1e 0x146402b8173064e 0x1b52472c7990a36)) (q (w 0x277e3a986d58e66 0xb8417949e3881a 0x184a4f5c77f13d3 0x2c33889f18e56) (w 0x1414105856a93e7 0x82c0ef49f58a02 0x7d24fbc56b040a 0x1ccc33349f9859e))))) (q (q (q (q (w 0x27e616489f88ccf 0xd8c00589f10d69 0x18843a085e093e3 0x27f619189f493f7) (w 0x13ca4ffc72b0d69 0x9841424a018b2a 0x281624c840c9407 0x7d2503c5630a01)) (q (w 0x13d2165c2cb05a6 0x24342fe42d38302 0xb8425084c91413 0x187630f861c9417) (w 0x16ba30fc2650175 0x1bb42624a0d84ce 0x1bd436c4a0f8c42 0x284637584c48db3))) (q (q (w 0x1b442064a13889e 0x284e1ec8a130c52 0x17f250ac0c312fd 0x1a444f54a178b92) (w 0x1e7c20686d10c52 0x7124f5c24d07b2 0x3544bf4a198302 0x6cc4f587849437)) (q (w 0xcdc3c7879f0932 0x239619388e50f1a 0x27ae36886291421 0x11441f94a11881a) (w 0x287e28c85be943b 0x1782510c8d70995 0x24a41774a2393a2 0x283c3a04a2584e2)))) (q (q (q (w 0x27ac4684a0f8bc2 0x28a612682f2944f 0xbd4515c9070bbd 0x28be2ac85de945b) (w 0x191a467c0ed119d 0x154451646478c4e 0x1322519c24d1463 0x24c43a24a358786)) (q (w 0x17842cb83f2946f 0x188c31287450d9a 0x2a341c6830d0e 0xfca51cc6150c26) (w 0x167c364c6230d92 0x1a0c2f082710e8a 0x28f64818a049477 0x1b1a51fc3d907e6))) (q (q (w 0x167c1f949d393a6 0x1a0436382731483 0x29162a885dc9487 0x1f12523c55109e1) (w 0x2812524c4c50942 0x284a525c49913d6 0xa8c41e4a138932 0x293e0308112949b)) (q (w 0x1772528c0e5021d 0x9841404a5386fe 0x295e15f85ae94ab 0x1a22335c6270cd5) (w 0x27cc0f246278c4e 0x29661518a0293e7 0xfe40bc83090a09 0x9c252dc6c71486))))))) (q (q (q (q (q (q (w 0x28ec2cc86838d06 0x28ea52ec80d1477 0x19c40f24a5f889e 0x298651b83f28ce3) (w 0x165c2ee4a638bba 0x299e2ca84f094cb 0x7d2534c6b506c5 0x178a163c2cd058e)) (q (w 0x165c2f042cd920e 0x1c7e390871e94d7 0x132c2c98a6d8de2 0x1a043a1863e94df) (w 0x2862539c11514e3 0x269c1394a75849a 0x29e6019828294ef 0xa0a53dc4a10f85))) (q (q (w 0xa8c52a4a7d840e 0x2a0615188c094ff 0xfd2541c5650a05 0x2a1e2828a858612) (w 0x18fa544c5990bf9 0x182c0054a8b922a 0x1b1c1f94a8d8c1a 0x1a4c17a4a8f8c42)) (q (w 0x2a4e36386211523 0x190c54ac7210cd1 0x2a6607687da952f 0x52c2084a9b821e) (w 0x1a7c53a8310953b 0x3a4005860b0c1a 0x43c1fa805d00be 0x18f433186c5022a)))) (q (q (q (w 0x131254fc44d07b2 0x3942094aa188a2 0x289e24d8a269547 0x2a2e1f98a8b021d) (w 0x2a960b4816d04e5 0x21e2553c2d705dd 0x290e52d8a430302 0xbcc26281530f99)) (q (w 0x18fc34986ed021e 0x20541268a430c42 0x28fc28d85190366 0x289c3ee4a3f864e) (w 0x289e1938a3f110a 0x18a436888d10fb9 0x21840d98825153e 0xc9c51381a51012))) (q (q (w 0x19fc5528a9e947f 0xf6436283f505f2 0x290c1e180649487 0x2c305860d0c56) (w 0x3a4077802505f2 0x45455283f50992 0x19fc36286eb021e 0x281436886290c7a)) (q (w 0xc9c1ec8a3f0932 0xbd2305ca27034a 0x28fe126860d8d22 0x1a54521c7330c81) (w 0xbcc54fc10f14b7 0x1f3417080e7154b 0x43c0a780f69553 0x132437786230c82))))) (q (q (q (q (w 0x12742ba83bd0756 0x185431a86b506c6 0x237430786130c22 0x28fc31486bd1552) (w 0x210c3f7887d00ba 0x1f320a7c327049a 0x1a5417983ab85c2 0x53c08a86410c46)) (q (w 0x22140d98815049a 0x289c22684410c16 0x182e17087c4829f 0x2034348824d05e6) (w 0x281436881b30c52 0xc9c416883d07b2 0x1b44314860c8c23 0x18561708a288c27))) (q (q (w 0x1844311c51913dd 0x53e19b88e5029e 0x1ef2308c3d91409 0x23443e54641943a) (w 0xb843e546b5864e 0x1b44314869105e6 0x93419b88650d6a 0x53c43a81b31026)) (q (w 0xccc0e7414f91ca 0x73e28d85190606 0xdc235ac499066e 0x16bc2ea85e5126a) (w 0x13241dd835a8bcb 0x18a420286eb0056 0x7c368843f0626 0xf9c5028a4b06e2)))) (q (q (q (w 0x207c2f283d707ca 0x132235ec3270606 0x1bac31e8115138e 0x23764f285e48ddf) (w 0x237444c8a75106d 0x198c37783130632 0x16bc2a685e48ddf 0x18a43688a0507ae)) (q (w 0xccc0e786bd0dde 0x6cc2e2828b066e 0x6940b983270606 0x1ad428d851900ae) (w 0x73e4728a1f029e 0x18a6310868104e1 0x101444f803313c1 0x121418989b9003e))) (q (q (w 0xa2c2f288dd07ce 0x6cc41283330b8a 0xc0c0e7883d116a 0x146c28c805702e6) (w 0x53e311814f143e 0x44a0e7c3230a09 0x18943a445e594b6 0x9c42cc85e08c47)) (q (w 0x188434087410c4b 0x96416b8a248c43 0x19144b582708d03 0x242c26446b5821e) (w 0xc8c20246bd8826 0x53c25f86048da3 0x205424c8824829f 0xf9c13485ae8ddf)))))) (q (q (q (q (q (w 0x23762cc82708e83 0x23963a486870c49 0x53e28c814f0b7d 0x17124b5c4510f75) (w 0x14640a789c78552 0x27963a78662829f 0x17f24f5c9eb0825 0xf8c20e4a1d85c2)) (q (w 0xb0c16085ae944f 0xd8c48486e68583 0x242603f81288587 0x1bcc37a869905e9) (w 0xbd2554c4cb0de7 0x1c843a34aab8496 0x29d42cc86690bbe 0x17124ebc55113ae))) (q (q (w 0x251c2c64aad855e 0xaa42e04aaf8bf2 0xb42b3819c9563 0xc541ad85010a0a) (w 0x2a4c1fa4567879a 0xc2418c887507b2 0xcdc442856713ea 0x209412689d7113e)) (q (w 0x146c28c8173034a 0x180445d826d116a 0x6cc50f814f1126 0x14141c785028a37) (w 0x146c4f7883c8acf 0x190c089451b8a32 0x19a60e586690e42 0xbd24ebc0ed0f9d)))) (q (q (q (w 0x2a4e1268a1f953e 0x1a0a54fc3e30801 0x1d3c37c468388ba 0x28762568a1c9567) (w 0x2ad6139859d09e5 0x1a7439986890dfa 0x1782344c74b0e8a 0x163255bc8e9146e)) (q (w 0x166c28849a99352 0x11744744ab98822 0x2af62b785f89577 0x254255fc45d07e5) (w 0x1d32560c12d025e 0x251c2c8474d9566 0x2b0e39987529567 0x88c17481eb04a9))) (q (q (w 0x79c0f582e8958b 0x14a42738522958f 0x98453c8a7e9593 0xfa425a841a94f3) (w 0x2b361f5841e9597 0x40c42d4acf8206 0x231448183f295a3 0x2b4e07687ca9207)) (q (w 0x1c1256ac6470219 0x154428985df1276 0x14d42e2493b89ca 0x98c0cf828095af) (w 0x1d0c3834ad983d6 0x15402b829895b7 0x2b7e1da858295bb 0x15ee2bc857b12a1))))) (q (q (q (q (w 0x2b862c689490a21 0x1712571c4e70a41 0x1ccc38e4ae58a5e 0x2b9e384858d0e3b) (w 0xa5c574c2270375 0x144a575c5ad1346 0x1340934ae795ce 0xa5c56e8ae895db)) (q (w 0x2ba6080841f0532 0x24ee2e5856f1275 0x13942b7855115cd 0x4a4016828495cf) (w 0x232c2c64aef819e 0x2bce2ca851095e3 0x13c237ec7330df9 0x2b0c384497392e6))) (q (q (w 0x1c2e390870a9587 0x26ca363cadb0d8d 0x2ba65748adb8202 0x2bd625a847109b9) (w 0x276a382c9e50e09 0x24c4f949e580ea 0x55c096812b0122 0x15442ef409182aa)) (q (w 0x15b419385268127 0x22ec25687da95ef 0x1c8437f4af99106 0x49c01581228dff) (w 0x2bf621f840495f7 0x1cc257fc5290b89 0x16cc2f0896592ca 0x1cb2581c5cb1603)))) (q (q (q (w 0x2c1e2078b0591a6 0xd4a584c3d90b66 0x24044614b0b8612 0x2060408358961b) (w 0x265e2d9899707e5 0x148a587c56f10d5 0x34c2004b11809e 0x2c5601785049627)) (q (w 0x2c4a58bc5ab0501 0x18740054b1987c6 0x5040418ac08c3b 0x8142834ac1827e) (w 0x2c760dc82989637 0x23ba58fc2b705d1 0x11742f048ef85c2 0x2c8e0f882d49643))) (q (q (w 0xa52592c19b0509 0x89c14c4b278452 0x17fa594c2611182 0x15bc595c2f11272) (w 0x175c59481f4965b 0x2cc62728512965f 0x2c7e4608b29163d 0xd62599c9ad157d)) (q (w 0x29f41424b358676 0x1c7638e873094fb 0x2cb2398c24d1659 0xa6a59bc4ad05c2) (w 0x2cee0d28b3985ae 0x15bc2c64b3d8bfe 0x2d0622e88ee967f 0xbc434dc69d0d35)))))))) (q (q (q (q (q (q (q (w 0x2d1616b82949687 0x103a5a3c4e50a29 0x2d262568a1d13be 0x2c7c1414b4b8b96) (w 0x172c2f04b4d84c2 0x100418c819e969f 0x3406f4b51850a 0x14c14a4b53802a)) (q (w 0x2d5e56185fe96ab 0xffa384c7330e11 0xf644814b5988f6 0x2d6e01784009207) (w 0xb842e589831439 0x1b3431185e296bb 0x195634e86548c47 0x17ba366c9c91185))) (q (q (w 0x172c2fd49c989f2 0x2d862e58a1c96bf 0xd4a5b1c2e11329 0x27fc3504b65864e) (w 0x230a4ffc31106c6 0x8240cf4b67895a 0x17625b4c1710062 0x15242c0454d8a9a)) (q (w 0xd1618183448b03 0xfb2274c30709d1 0xc0419243ed860a 0x6ee0b981ba864b) (w 0x15a22c1c5490b05 0x151c2b545698a8e 0x67e0b8819e8ad7 0x6820cec1710339)))) (q (q (q (w 0x5c40d141a182e2 0x15262a48ade8347 0x6aa2b0c53f0ac1 0x5b412f41ab82d6) (w 0xc4617c831084bf 0xcba196c2fb0659 0xbe4187432f85f6 0x15f62a0857c861f)) (q (w 0x26aa0c5c1690315 0x202c4da45d980da 0x26d61518a789357 0x27da53cc2a71295) (w 0x7cc56c49f78a8e 0x25ee181897a95b3 0x15ea56fc457141d 0x64047457b8a82))) (q (q (w 0x186630c800a811f 0x2a307c60f0015 0x19b40f2400b8c2e 0x19b633781e48c2f) (w 0x7fa0f2c67303c9 0x19ec12f41ff8cf2 0x97e33e825e8cdf 0xd8a339c6b106c5)) (q (w 0x1adc1b146798d66 0x19f635c83628cf7 0x10ba1b1c6bb06c5 0x1c9c2d0442f8dba) (w 0x168639485a08d63 0x10ba329c74f0ca5 0x1d0c358442f8e86 0x7fe39081fe8d63))))) (q (q (q (q (w 0x19122d0c7330b41 0x1a7432846458dea 0x1a7639d86a68ca3 0x19ca30bc73b0c2d) (w 0x1cf430746738e76 0x19b639e866c8c1f 0x18ba33cc73d0cf1 0x1cac32c462f8e56)) (q (w 0x1976395865c8cb3 0x1aaa350c72b0d41 0x1c5400546a78e56 0x79638a81e48017) (w 0x18ca33dc7150cf5 0x1ba432546338dd2 0x1a8e37486a28c97 0x1b8a355c6e90d59))) (q (q (w 0x1ba430c46ad8dd2 0x19f6374867c8c33 0x7a330c68f0cc1 0xc1400f436b86d6) (w 0xc06180801e860b 0x7a347c7e7003d 0xbdc00f46b390ae 0xc0e181801e85ef)) (q (w 0x7a183c307003d 0xdbc00f436786ce 0x1ade408801e86df 0x7a35cc84d003d) (w 0x217c00f46bb9082 0x1b8e431801e8dbb 0x7a374c845003d 0x1e2c00f46f590a2)))) (q (q (q (w 0x1c86424801e8e2b 0x7a393c829003d 0x1eac00f47298ed2 0x7600e8370803f) (w 0xdc2395c7eb06e1 0x641b840138026 0xdc6400872a8033 0x1a3a274c17709d1)) (q (w 0x1ffc359468f82ce 0xbde3f482f68d67 0x1ada183c177060d 0x1fdc35c46b78fc2) (w 0x1aee3f686ba8d73 0x1b8a36ec8070db9 0x1fc437446e39016 0x1bd63fd86f48dd3))) (q (q (w 0x1c8238ac7830e29 0x1f9439347218fe6 0x1ca63b087288e4f 0x23a00fc7a3003d) (w 0x60455a408f801a 0x178c2a785068e57 0x1014200843f0b52 0x1cee4c982f48e67)) (q (w 0x1cf60c0895d04dd 0x10141f3831b0609 0x27ca3a1c47b07fe 0x5fc3a7c25d04b6) (w 0x67a3b0c27704e2 0x1da61428a7d005a 0x1cf64b386fb0e79 0x4c00c801d10b5)))))) (q (q (q (q (q (w 0x1bec279478b915a 0x28cc17a85950d26 0xc023d5c1810aa2 0x1a4a3f3c0fd01f2) (w 0x117417a87eb8c42 0x3f407c885a8ff7 0x15bc59e8b309003 0x15a410685f09023)) (q (w 0x10141c785a51053 0x210623d88e707fe 0x17640ed82010345 0x9c2422c1b50a66) (w 0xbba424c5b512ae 0xb84426c5b71322 0x7e41bf895090a3 0x215e27984f50a7e))) (q (q (w 0x217e25584a50cf9 0x2652431c56f1065 0x644142495784a2 0xc124c8c26112bb) (w 0x17ba519c9a30362 0x3e435b48299052 0x3e43934ab581fa 0x1c742c94b3d81fa)) (q (w 0x13ca5b5c5b30e3b 0x13125b6c6850dfe 0x9343d54b6f887e 0x2dc601982808f57) (w 0xc3a56ccad904c6 0x13c433981830d3e 0x113c22983bd09e6 0x178c2c985950b9a)))) (q (q (q (w 0x1bec46a871f0126 0x154417a86930d2e 0xf6c4f84b73849a 0xefc5374b7587ba) (w 0xbd25bbc55314df 0x4545bcca430d2a 0x2df6105856896f7 0x9c25bfc05d16e9)) (q (w 0x269e4b38915134e 0x27ce0d381a913e5 0x16325c0cb630f95 0x6940e24b838ada) (w 0x98c56c8282970b 0x2e2602d80a6970f 0xd8a5c5c4931341 0x162a5c6c3bd077e))) (q (q (w 0x169420f4b8f8aa6 0x125624a84c49723 0x1ce45c9c69b1381 0x21c45cbc5bb172b) (w 0x2e061268b809733 0x2e6e29f85410b19 0x2e760b581690389 0x2dfa5cfc6470e45)) (q (w 0x114408a83f300be 0x19f4388856096ff 0x16ec54a87348e23 0x2e8e24984c49743) (w 0x110424a4ba58882 0x2e9e073810e892b 0x245447588c707e5 0x2ea626286ed0dd6))))) (q (q (q (q (w 0x2eae39c869b05e9 0x2eb60bc805b0399 0x1f625d7c5d70be1 0x285c2f84bb185c2) (w 0x12843ec4a1796de 0x23ac4918a1716df 0x2ec417986910d32 0x285e25f86071172)) (q (w 0x2dda5d9c647021d 0x1cec50b4b77889a 0x2e8e2228ba2942f 0x1f325dac0d907fd) (w 0xcd41a94bb796c6 0x2eee2448bb49773 0xffa5dec4851269 0xc1c21f8bbf81b6))) (q (q (w 0x107c2478105098a 0x13a419b8acf0836 0x14425e0c3e3115a 0x2f162728bc38ade) (w 0x2f1e1938337114a 0x11445bf83bd0995 0x23d442d4b7796ee 0x2b3c20f85af020a)) (q (w 0x22e45e382611782 0x200c5bb887107c6 0x248c44d88591156 0x1a644ce89151486) (w 0xbd434886930d2a 0xb4439d88810f72 0x6437148f5942e 0x132a50bc8b50026)))) (q (q (q (w 0xb8c2fe4b77877e 0x174075811296ff 0x14fc2a0858a9783 0x2f2e08286e29793) (w 0x217247ac24d11e9 0xbe417f884b148e 0x15142ef88ae979b 0x172c0494bcf8a7e)) (q (w 0x2f4e439886917a3 0x17725eac8d51375 0x16242654bd78a8a 0x2f6e2e785e097b3) (w 0x22e24ddc9bb116d 0x163426282f30bee 0x1d2434d871f1246 0x15444dd874b0e8e))) (q (q (w 0x41456845f7916e 0x2e5c2fb889a9377 0x2ed22fbc24d11ea 0x115c43887b907c6) (w 0x22dc2fb843f089e 0x17de47a8b971102 0x23d610a82170bf5 0x106a568c6730d7d)) (q (w 0x150c2794bb5866e 0x2f5e29f8bd697bb 0x15741ba8a670bb9 0x2f7e02385148abb) (w 0x2f8610b82131661 0x1cd25f1c05f0229 0x16e42798be58dfe 0xe9c2884be789ca))))))) (q (q (q (q (q (q (w 0x2f7a5f5c3a317d3 0x191c39c4045808a 0x2fb61ba830e97bf 0x13da5f7c4e509e1) (w 0x17c227bc37d0706 0x17e25f8c2870b4e 0x17f25f9c5450a82 0x16ea5fac2db0ba6)) (q (w 0xcdc28f4bf797be 0x2fee272804497f3 0x127426483a10bf1 0x2f7629f8bdc97fb) (w 0xbba5ffc55f0bbd 0x299c2ef4c0185b6 0x300e01b830094cf 0x2ffa602c2d905dd))) (q (q (w 0xfca603c55f1402 0x6435c40ab8156 0x178a604c013003a 0x17c0e64c0b83f2) (w 0xf8c4974c0d8306 0x3046322810e981f 0x45454bca970399 0x30560dc829c9827)) (q (w 0x300a5d0cba10399 0x123c2104c0382e2 0xbca60cc0e5182f 0x174c2fd4c1b85ba) (w 0x307e00e8302983b 0x29a2610c2e10fa1 0x1bcc2624c238d4e 0x8cc11f86748de7)))) (q (q (q (w 0x4c00c86e8984b 0x17f243fc87f003a 0xb9a613c69111d6 0x27740e5468d8d1a) (w 0x26ec20e4c2985e6 0x31c53e8b509857 0x107a5a8c8f304ca 0xbba616c339020a)) (q (w 0x309c1774c2f8d36 0x290c34a82ee9863 0x30d647585fe9867 0x17ca61bc64717c5) (w 0xf8c5da4c398bae 0x30ee1938420976b 0x2e1a61ec33706b1 0x27445a74b878576))) (q (q (w 0x7cc174829493a3 0xba261fc17303de 0x2ca45a68b1f15b2 0x26d40cf4ad99502) (w 0x28e258fc2a314aa 0x2f065e08ba717c6 0x1284620c5cb141d 0x2c7e5638b1e9887)) (q (w 0x288a622c0191805 0x28ac1774a2388ae 0x1274249867c9457 0x12742498a68988f) (w 0x312e2288ba89893 0x285e45a801d142d 0x288a61acc350dd5 0x113c2624a238b96))))) (q (q (q (q (w 0x313e2278ba8989b 0xa021e0c3c10995 0x307a628c17502e2 0xc0a60fc3310672) (w 0x29b42634c53818e 0x315e15185f698ab 0xbd2479c3e311e5 0xbd2166c559059a)) (q (w 0xcdc2104c59920e 0x3176033835898b7 0xd42274c54b09d1 0xd4262fc359005e) (w 0x31c2004c61864a 0x9340728a1e98c7 0x10644d98aea98cb 0x12ec4da836a9367))) (q (q (w 0x106c2d784370bce 0x319e5678261185a 0x31a625082e10e61 0x31960de8c6515d5) (w 0x131448bc91707e5 0x13a46328c6698d7 0x171425f86050a5e 0x2b640828261187e)) (q (w 0x179c4da4c65837a 0x40c20c83030b5e 0x30fc56c810518ca 0x98429784e9037a) (w 0x315c2e284bf0c0a 0x2dc414144198bee 0x166447585fa8bcf 0x2dc615185c295b3)))) (q (q (q (w 0xd4a20cc5f70832 0x30fe0388317079e 0x26c62e589b105e5 0x163221ac4350a99) (w 0x1c7c2798b31037e 0xce4082842098af 0x319e1f5830498cb 0x2436262890d0bf1)) (q (w 0x131a636c32506a5 0x172c2fc4c6f8776 0x364163828298e3 0x31ce4f785f6858f) (w 0x128463ac2e11655 0x15bc63cc7cd18ef 0x14bc43d8c7b849a 0x31cc20c85f7110a))) (q (q (w 0x17de1d885828833 0x306a639c29f1031 0x253c26242398472 0x31f64a784ca9837) (w 0x2f841794c7f8776 0x2fae5f584c89903 0x762641c0490659 0xe742884c8580b6)) (q (w 0x2fae5f58c878742 0x16da122c24505e9 0x165c5804c898e5e 0x146e28d85209917) (w 0x67a646c9230e6d 0x18dc07a4c8f8632 0x39414d46378016 0x324e1e384de9923)))))) (q (q (q (q (q (w 0x32562b785cb11f1 0x2abe2b785cb155d 0xd1264bc6010b85 0x172c4d44c998766) (w 0xf644cb49a98aa2 0x2f403586b6932f 0x279455a8123024e 0x327619b8ace9937)) (q (w 0x327e03a80cf0251 0x10124c4c4cf1311 0x1c7c2c84ca188f6 0x32962a88a669947) (w 0x131a588c04d1621 0x13409248d791ae 0x165c2074ca78532 0x1314485840e9953))) (q (q (w 0x32ae1f18c2c9217 0x306a656c1010839 0x32342644caf88ae 0x27ec3a84c8d8b66) (w 0x14740dd49fb8b96 0x107a28ec0570452 0x1d8a658c1011346 0xc1264dcc9b02b2)) (q (w 0x126c4854cb380d6 0x32de2b785fe996b 0x132a65cc2e10942 0x67a65dc59114da) (w 0x4a227ec03709fa 0x323a65ec1230096 0xeec1aa4c8f8636 0x2a3434f8310997f)))) (q (q (q (w 0x288651085e28d3f 0x2542660ca7d033d 0x17f41d285770ba6 0x234c475840d0bfe) (w 0x147c0a785209987 0x331624d84c8829f 0x103a663c72d0b65 0x139c2804cc991a6)) (q (w 0x8b45934ccb8a52 0x33361f1841e964f 0x1ada647cc8f0809 0x2b22667c0db018e) (w 0x2d545404cd18372 0x165c6644b5584c2 0x282e2648a0b0dd6 0x53a504ca090989))) (q (q (w 0x291a664c52909ce 0xcdc1a84a4789ca 0x2af44a3858a99a7 0xf8c1fe4cd58ade) (w 0x336618c83fc99af 0x2ae266dcc8f0509 0x164255cc8d3133a 0x11ec2fa4cdd8776)) (q (w 0x25ce4b983f499bf 0x3332670c0d51649 0x13942794ce3820a 0x12441ef890a99cb) (w 0x302c17a4ce78886 0x172c48085fa9817 0x109421683f299d3 0x2c1658285b6885b))))) (q (q (q (q (w 0x2f34675cbe50b65 0xbe417e899899db 0x33c627385ae99df 0xffa679cc110d0d) (w 0x276a67ac3fd006a 0x99460149db80e6 0x2a8267bc2890506 0x25b41384cf98932)) (q (w 0x35c18d840499f7 0x16d45f284f099fb 0x340622e89d099ff 0x394681cb050821) (w 0x341e04581389a0b 0x342625b83c709b5 0x342e00e801305ed 0x2f962dc8be509e9))) (q (q (w 0x343617f82f905a5 0x1cca687c20b0339 0x1fc09247338632 0x344e27f84029a23) (w 0x213a68ac3190801 0xcdc1ab4b47968e 0x346624485f29a2f 0x1422630cc5f18c1)) (q (w 0xac44a54d1b8632 0x343429a884a9a3b 0xbf41f886cb0dfe 0x161c2ff4d1f85f2) (w 0x348e1e584de9a43 0x107a692c6270e05 0x16fa693c41d0766 0x19940e64d298a5e)))) (q (q (q (w 0xffc1c684009a57 0x1a1437f84f49a5b 0x34c612582f29a5f 0x16fa699cac30a21) (w 0x189c1394d358a52 0x106c02a841c9a6f 0x15a61c785689a73 0x34e219fc33f0841)) (q (w 0x14c20f4d3b87c6 0x13c4465858a9a7b 0x203c3d5882689e3 0xbe417e83f49a7f) (w 0x350e2b788609a83 0x239c65084f90b7d 0x35161f18bbc91cf 0xf8c6a3c0cd12c5))) (q (q (w 0x352e19d83569a93 0x35361e6831506a5 0x34c6a7c3190809 0x23c449b80189aa3) (w 0x354e1f383fe926f 0x342e42a80191a15 0x3fc19c8d4d126d 0x83c2b5493780d6)) (q (w 0x35561f38d149a9b 0x10f26abc4e70a09 0x33ec1fa443d896a 0x12d425b8d0a99f7) (w 0x356e2d285ee9ab3 0xe161c2838907fa 0x2f126aec07506a5 0x8342b54d5f8e16))))))))) (q (q (q (q (q (q (q (q (w 0x358e06082f69ac3 0x1f1a6b2c24d0b21 0xfac4974d678936 0x35ae48785fe9ad3) (w 0x1da26b1c0d11ac5 0x3344ac476980fe 0x29e04480a69adb 0x1ac6b7c3af06a5)) (q (w 0xdaa6b8c0ff0842 0x126c2624d7380d6 0x35de06989589aeb 0xd5a6bcc31919ad) (w 0x307c6858acf1ae6 0x2ba242ac8550fd2 0x404497807f023e 0x47c637835a823f))) (q (q (w 0x11441fb89150dda 0x2f406087a9107e 0xbdc42382690176 0x30b424784391ab2) (w 0xbf442a83e9083a 0x12ea08fc10105f2 0x21561b4843986ca 0xa72637c101083a)) (q (w 0xfac6374d7385ae 0xd5c1e6833905ee 0x72a08fc11f06b6 0xb5c335829d034a) (w 0x92c2d989950e72 0x203c3b382f704d2 0x16c03f807b00d6 0x271c42c8101023e)))) (q (q (q (w 0x1d9e1f4841c823f 0xf34637cd0b1ab2 0xa945cb880e9ab3 0x342c24787669af7) (w 0x142422883890986 0x34401987a9107e 0x211c6bd81250192 0xd5c1dd83ad1ab2)) (q (w 0xbe408f807506b6 0x47e4e388590202 0x16a42828d0f0a01 0x14540df873a8987) (w 0x5e428284e7109e 0x1cb4313899d04ee 0x16dc17f82fb0e72 0xaa442c82a5101e))) (q (q (w 0x1032687c2a1104e 0x16dc39688d31ace 0x10340a9884c9ab3 0x1f1c66388d30822) (w 0x210c6b3c2fd05f6 0x6cc0ed411f823e 0x35560608d549afb 0x3f46bfc06b024d)) (q (w 0x47c2e288589b03 0x3f4653411f9a1e 0x343e0ad8122994f 0xbda6c1c535023d) (w 0x35542008c2d01a2 0x2164677883f07c6 0xb5c5144d859b06 0x267428a81a50536))))) (q (q (q (q (w 0x16d439c872d0d36 0x213c40782ff05f6 0x210c17e82fb1a0a 0x47c29585391b0a) (w 0xa7208fcd8310b2 0x35ec42c4d05954e 0x47e08f8d7b8552 0x28144278d5f0dad)) (q (w 0xbec2e288610a5e 0x47c6afc84b05fa 0x3616297884e9b07 0x2d1e0d281b3168d) (w 0xbec6c18d5910b1 0x33ac6864d5985fa 0xa944138859101e 0x35646c1c2a10552))) (q (q (w 0x306a6acc11f1096 0x107424783fd087e 0x3564421810107c6 0x3626677883e9b0f) (w 0x11443d44d879b0e 0x203c0928d1f0192 0x15c29d82f7069e 0x9a441385c5083e)) (q (w 0xa6c14b8a810b5a 0xebc25d434f8202 0x1ac632833906a6 0x347457481bb07d2) (w 0x171411382910a5e 0x216441f834f097e 0x47c4258d831b0e 0x2f12148cd591086)))) (q (q (q (w 0x213c4078d0d133e 0x209c430852f1a3a 0xa4414c82610b8a 0x212c6c1810105f6) (w 0x210c6c38859023e 0x32ac6b142919ab2 0x356442183e30802 0x1d1c04942918522)) (q (w 0x21842e58bcd0dfe 0x325c42e811f1096 0x47e1548291108e 0x2162148c0571ac5) (w 0x1f1c430811f10a2 0xd3e23d83fc823f 0xa124cfc1b30531 0xd40924d1f81a6))) (q (q (w 0x13c6584d59805e 0xd244e34d63809a 0x9445d54349959e 0xc6408f4bab8b76) (w 0x69428a8d849b07 0x21826c2c2ff05f6 0xa6412c87250b96 0x2f3437c899d1b0a)) (q (w 0xbf467688590b8a 0x33b66c185db05fe 0x33b415082a51a7d 0x2d1a676cd831096) (w 0x203c152829b05f6 0x47c18c884b1a1a 0x1cb44ce872f0df6 0x1ce434d8aa70b76)))))) (q (q (q (q (q (w 0x34c5a64b478b76 0x2d1e5a388270542 0x34b41d984731a15 0xf8c20e841f07fe) (w 0x36121d9cced10ba 0xbec50286d70e16 0x342e15485c505fa 0xf8c20f82910765)) (q (w 0x325c4238d0b1086 0xaa4676885d10c2 0x3312148cb4710b2 0x1bac3ab82f11a42) (w 0x1b6c46986d90d36 0x12846558843140a 0xb5c13482f70f8e 0x2184148829b0532))) (q (q (w 0xaa464b8d59108e 0xbf417d8b4710b2 0xa46676885d023e 0x1fa4148831b0fcd) (w 0x10e41924291823e 0x30b4632853507d2 0xa441a482f70b8a 0xc9608f81011ab2)) (q (w 0x31bc18a89751799 0x4041928c9711e2 0x20fc08f82f905fa 0x2f14430411f8522) (w 0x212c5e686f9133a 0xc9664b8ad705f6 0x211c08f8d5f1085 0x14d44e3411f864a)))) (q (q (q (w 0x47c572884e864b 0xb5c426411f864a 0x21641488d888693 0x1fc093411f823e) (w 0xece3b481248523 0x2f0a21cc24b0e75 0x47a3b4c2ff05f6 0x8240ce411f9af6)) (q (w 0xa7c0c98a0292eb 0x4c00e86ba968f 0x1aea437c86f0032 0x319a637c0bf019e) (w 0x319e210841d0686 0xa02676c2250b05 0x1842131c19304c6 0xf646814d0b8652))) (q (q (w 0x113c2e588d89a07 0x34fe01b819c9a43 0x144428a821d0355 0x357e15385c69ab3) (w 0x33fa6bdc4e71239 0x172c4864cff8aa2 0x7d41658c389b07 0x6400e87149b0b)) (q (w 0x187a3ccc7990026 0x10f26c3c3e7018e 0x6221ec46f07d2 0x9c26c4c3c7079a) (w 0x172c4de474f8e9e 0x9740148636937b 0x108231bc27104ee 0x14b46bd4d8b8202))))) (q (q (q (q (w 0x363623c89349af7 0x2e726c7c39d065d 0x24044634d9193ba 0x12b41708b05081e) (w 0x2fde5fb810e9b27 0x16862d087530bf9 0x19ac5cec24d1739 0x15bc598870f1b2b)) (q (w 0x14bc29d87f90fbe 0xa8c3fa816b0b8a 0x1d623fac2a315ae 0x1fd44044d97985e) (w 0x30ce619810e8feb 0x36461268d9105e9 0x2826ccc2a31295 0x144a0a2c0a5028a))) (q (q (w 0x254a3fcc7f90ade 0x3945fb4d9b820a 0x16d46ca87389b3b 0x14cc3fc4d958fbe) (w 0x5ac2d9872d133a 0x26520b5c80902de 0x5ac401416f85ae 0x2e743ef416b8fea)) (q (w 0x16cc39c866b02d6 0x26420b5c7f51006 0x1a3a3fcc29f019e 0xeca5cec0fd01f2) (w 0x367e5a3829f04c2 0x2d345cec7f91739 0x33c3474da1853e 0xa640d88da1017e)))) (q (q (q (w 0x2e7614f8261173a 0x64c0fa84e914ad 0x295e3fe8167031a 0xa7c13082b70501) (w 0x2f7e5ef81149b43 0x77c02d8da38b6e 0x36840fa82810406 0x1ff40b380b114ae)) (q (w 0x2ca45ce878102d6 0x98414c81b31182 0x295e3fa8803053e 0x36840fa82030bcd) (w 0x1a3c0c8802b03be 0x2ca446081b114ae 0x9843fe81670532 0x76a52bc29f02d6))) (q (q (w 0x295a6d0c1910056 0x1e043fa88031b3a 0x3b46c94a57973a 0x200c3df88091b27) (w 0x1efe5ce87810fea 0x88c347819103ad 0x6b459482950206 0x98414f8d9b02d6)) (q (w 0x2e746ce878082d7 0x26423c0c7f51006 0x7d2404c29f14ae 0xfac05d82bd14fa) (w 0x1e0446088090d1e 0x1efc3f78d9b02d6 0xa7c13087fd02ce 0x1fd44018d9514ae))))))) (q (q (q (q (q (q (w 0x5ae0db8ae282cf 0x103a15ec4a11751 0x16b4142468f9266 0x1efe0cb8a828f03) (w 0x13223f7c3e31a29 0x139c5fc47f58776 0x20265ab85128ffb 0x2af2499c2af0b85)) (q (w 0x113c4744a57891e 0x2d461f38b5095c7 0x148a5abc3190805 0xd6a5cec1b50676) (w 0xe242804d958712 0x369615485c29b37 0x1ce26d3c2a70b89 0x5b469bc5b71a6e))) (q (q (w 0x11345bb416982d2 0x2dde1548c9682db 0x13826d4c4830be1 0xb841774dab875e) (w 0xe742cb8a049b5b 0x25b41f94daf97fa 0x36446d387de9b63 0x1f7e6c887df0a76)) (q (w 0x247a6c8c2a70b81 0x3ec6b4491f89ce 0x1f7c0b488029ad3 0x2af20b3c1670fc6) (w 0xa9468841699586 0x47e08f87888fbf 0x2d523c4c3971a99 0x34c63747e38546)))) (q (q (q (w 0x264614f89909007 0x247a1c2c3870709 0x6c5a8491f8a5a 0x2116006884496a3) (w 0x301a388c53f0e21 0x91c1664b5583ee 0x282e24c8a0a859b 0x38a603ca7d19b5)) (q (w 0x12f2070c0e1001e 0x2112071c4b906da 0xddc2ae44b980da 0x208403e8776897b) (w 0x2084036885a8abb 0x2b360568acc908b 0x31be220844d06c5 0x344a169c4e505a5))) (q (q (w 0x17c42fa8bf10b4a 0x336e06c82d10912 0x100a622c01d1889 0x17d42d2820b0ad2) (w 0x364168895f17e2 0x269c397495f8912 0x6241394bf18b72 0x1a7e0b3869e9a27)) (q (w 0xfcc4b6c96d04ed 0x16ba6a6c5ef087e 0xf4c2704db389d2 0x34be69782729b6b) (w 0x52e087814b1189 0x17e430c85770ce9 0x9cc2cc825d04b6 0x36de0b3855509de))))) (q (q (q (q (w 0x167c2f08a37157d 0x8942fb4a378b32 0x302644c8c089b73 0x103a6ddc0410355) (w 0x3ec3714dbd81d2 0xca44f84dbf81fe 0x59c462840d01d2 0x19e437384b293e3)) (q (w 0x1b9e06d8c528967 0x294c1f84c5387fe 0x294e46a891508b2 0x347a2bec21d0af9) (w 0x2212660c0d31982 0x1f726e0c4a10936 0x37066e087cd0932 0x24a6e1c4570f71))) (q (q (w 0x37162a88a019402 0x16426d5cdab09b9 0x1caa6e3c213043a 0x7e43884dc98df6) (w 0x2af26e5c58b0b22 0x15c2104dcd921e 0x2acc2ff4dcf80a6 0xdfc2aa89509567)) (q (w 0x37460b384f509e6 0x31b26e9c3371595 0x17e2636c00d00ce 0x1a3a6eac5d10946) (w 0x103a6ebc0ed095a 0xcba6ecc0ed094a 0x12a44a84ddb8d5e 0x1d2a6eec1670946)))) (q (q (q (w 0x96c1384ddf9686 0xf441e580129bc3 0x37962d484029bc7 0x379e26483770989) (w 0x2b02048c1670121 0x59c2bd4ac182ce 0x1d860b387608af7 0x215a4f9c16713e5)) (q (w 0x59c546485782ce 0x2e0b3800a951b 0x2dd2307c1670c1d 0x59c30e4b7582ce) (w 0x28e60b38a388c3b 0x19d230cc1670c31 0x59c33b467582ce 0x19c60b386708cef))) (q (q (w 0x19b230bc1670c2d 0x59c0f2466d82ce 0x25460b3895083cb 0x2f02612c1671849) (w 0x59c6614bc182ce 0x18de0b386369987 0x369a0b3c1670e9d 0x6c40ee474f8a6e)) (q (w 0x32442d4de980d2 0x3942074deb817a 0x12845448a249bdb 0x19ec3704def85c2) (w 0x37ce29587fc9be3 0x14826fac2a915c9 0x37de27381b30a5a 0x37ba6fcc28f0a49)))))) (q (q (q (q (q (w 0xa626cbc2e11b2e 0x17cc6c285a7035a 0x13942b788089b0b 0x18ae546862a9013) (w 0x19740d54def80ca 0x12645d44dfb8ce2 0x12442208c6a9753 0x37fe24c85fe9bfb)) (q (w 0x7400980190e41 0x18741b14e01911a 0xfac081841c9c07 0x381e0c082729c0b) (w 0x33d4015838706a5 0x17ba704c3131a5a 0x14cc2904e0b8b4e 0xa845944e0d8b56))) (q (q (w 0x38460808a269c1f 0x118e33986df08c5 0x16642e582711079 0xe7c2c54e138bc2) (w 0x1cb447585750bf2 0x24f270ac7350e3e 0x3b40a5493d8c1e 0x386614f8a549c2f)) (q (w 0x386e24b849114d1 0x23544b3845d0c49 0x33c1508b248c4b 0x236107808c9c3b) (w 0x387e18d80d10809 0xc6c202802b06a5 0x12b4076840e9c43 0x38960d985269c47)))) (q (q (q (w 0x389e53486a7065d 0x38a609380ad0251 0x2382715c3c318f9 0x9842d74e2d8b96) (w 0x26a62b789a89c5f 0x145a568cad10789 0x15644a84c3b9876 0x38ce06881289c63)) (q (w 0x2a8a6edc61d1bb5 0x1402551c29d064e 0x7b469fc5031a7e 0x1ac20f6c54b0a8e) (w 0x14c576454787c2 0x2bb617087d68a97 0x48406480bd0605 0xa846604e3582b2))) (q (q (w 0xf8c1a74cc184c2 0x38e61f18cf49c6f 0x268c20e4e3b88f6 0x38fe57688b49c7b) (w 0x27ca720c07b06b1 0xa72721c25b04ba 0x18a722c2d701ca 0x1964338462b8c56)) (q (w 0x173422385dc8cb3 0x32425f6cbed1c8f 0x15c69e4c9185ae 0x39262b989509a7b) (w 0x1c1650c87051661 0xa0a725c5cb0bbd 0x91c4a84e4d81a6 0x39462aa8ce49c9f))))) (q (q (q (q (w 0x207c0f689b91131 0x171415182a7106e 0x267437e8c5683db 0x139439f87450e8e) (w 0x108402b8aea98af 0x24a575ce3d083a 0x172c3838e5391aa 0x23ac57685fe9cab)) (q (w 0x1f5e25087d695db 0x395e0f6853b103d 0x22d42b78aed0c19 0x395c126852f1146) (w 0x183645a87d703da 0x1f5e2aa855312a1 0x325c45885cb1461 0x395c306888d049a))) (q (q (w 0x7b429a8899116a 0x22364f18abc8c1b 0x2bf2451ce551789 0xa9c30648b18612) (w 0x226629a8898916b 0x183415189b9106d 0x7b444c88b5103e 0x18360bc850683db)) (q (w 0x17e240fc25b04dd 0x35622bcc49d0af2 0x20de2728bfb0816 0x22660c1830d09e9) (w 0x136a45ac2db1839 0x9342c949e387a6 0x173421285dc9463 0x2bf6471827295db)))) (q (q (q (w 0x131426484431719 0x3a4077861c9caf 0x396e02f8a389cb3 0x25422e7c5cf0bbd) (w 0x3b45fb4e5d877a 0x39862e58abc9cbf 0x38fc0f6884d1159 0x22b612382ec83db)) (q (w 0x9c271fcb8d0991 0xddc2c94e6384b2 0x399e12280649ccb 0x155c2ee83770b15) (w 0x1cd438f872f11aa 0xb7c16d86749cd3 0x39b657988e09cd7 0x1ce4737c69b1b59))) (q (q (w 0x294e1ec8a529ce3 0xa72739c25116c5 0x5ec3b04e7585d2 0xe941b14e7784ee) (w 0x1b4606b86d09cf3 0x144a73dc24d1329 0x15bc55e8e7d8b2a 0xf0622983c09cff)) (q (w 0x3a0610c821f0a25 0x752731ce63052d 0xeec1a94e8382f2 0x3a1e12882f29d0b) (w 0x3a2633e817d0ce9 0x3a2e02e80ef0221 0x3a361d3839f0b21 0x1042747c0f10efd)))))))) (q (q (q (q (q (q (q (w 0xcac2084e918746 0x1c92749ce590c3a 0x78e2a281e30cde 0x2fa2337c4290e49) (w 0x78c53489f10652 0x234c1ec800b1472 0x1b84233400b933a 0x1b9423341e38cf6)) (q (w 0x10442068e59085a 0xdf417c872d11a6 0x24541ec83f307ea 0xd84233467b8e5e) (w 0x2fa672f87c28dc3 0x73212fc2b304bd 0xe8c3394e9580c2 0x10b4233867b0dbe))) (q (q (w 0xf641f983f506fa 0x31ba216c72f122a 0x125c5fb867b9cb2 0x1cbc48a83d907e6) (w 0xbe434f4e978b72 0x3a6e12681cc9d33 0x3a7611f8e6b05dd 0x45274fc0250d3d)) (q (w 0x191c74b8ea1804a 0x24541ec83f50e72 0x2fa274bc5b90e5e 0x60413b4be9972e) (w 0x14fc2a285de9d47 0x3a7e74f81149d4b 0x9da753ce5f0f89 0x10a473c4ea9830e)))) (q (q (q (w 0x186473585fd0bfe 0xc347548e591cf3 0x3aae07780e906fa 0x2cc2756ce5917ed) (w 0x1ac36e41bf837e 0xcbc28687249d5f 0x23ac1b084291baa 0x32c150897e8853)) (q (w 0x3ace15082989d63 0x39e275ac24d1735 0x3ac43de4e798c3a 0x18ec00180f49d6f) (w 0xdf408f8c6f13fe 0x2cec65b40038882 0x7b459740f59cfe 0x2cbe0dc85228c77))) (q (q (w 0x1d7a59dc2a10f39 0x3adc3cf4eb982be 0xe741d2858a9d77 0x8d611a86709d7b) (w 0x2dfa75fc17b04ed 0x15dc2ff4b7f8ba6 0x97c1d2867c9d83 0x2fcc2cc8a890bf2)) (q (w 0x19c4350831084bf 0x3b1612e82709d87 0x90e12182370ce1 0x3b1e22c844714d1) (w 0x1eca11ac2410469 0x722120c8870906 0x19c411a82130c56 0x19c211ac11f1472))))) (q (q (q (q (w 0xbac315c2d905ba 0xd761ae86e09d93 0x47c4f982350389 0xfd41be869e846b) (w 0x16642ee46e187e6 0x3a6e3358e9a9d97 0x3992766c37f0b25 0x25d2732c1e30706)) (q (w 0x39924bac5070062 0xd8a732ce8d084a 0x144a766cb8d1d9a 0x167412e825b13e6) (w 0x5d40b982949d9f 0x8d612d82349da3 0x3e4769c0fd0db9 0x3b5e25687c49dab))) (q (q (w 0x7d276cc5650339 0x7b404741f583da 0x27f60f689fc811f 0x27d2165c1ed0595) (w 0x7b44fc49f583da 0x4e0f6801293f3 0x7200cc1ed0031 0x7b4163401d83da)) (q (w 0x307e0f68c1e858f 0x362249bc1ed126d 0x7b46f14d8983da 0x31160f68c449bc7) (w 0x1c9a0f6c1ed1b09 0x9340b74d858026 0x3b6e00e86dc82df 0xf341e38d890026)))) (q (q (q (w 0xf341e38a169dbb 0x7400c86f49dbf 0x2fa43c24ee18026 0x5b44ff4be9972e) (w 0x646c24ee385f2 0x5c41424d85803a 0x1c7c2c64ee582ea 0x4c00e86b69dcf)) (q (w 0x3bae1c485ee9dd3 0x2fa2776c0430821 0x355a5f4c2a1053e 0x6476d4d578a5a) (w 0x26bc2f04edb8026 0x24260ad89089ddf 0x1e82778c21113f1 0x14e40ed498b9316))) (q (q (w 0x397c3e74ef38326 0x3bde06589089deb 0x1f6a759c1b11d65 0x397c2594ef99cbe) (w 0x43a259c997084a 0x3f44ad4efb81da 0x10b6750842c92b7 0xfd41868ec51471)) (q (w 0xb744a84efd922a 0x1cec426825b03ee 0x1ce4313827104ee 0x62a77fc45b0b66) (w 0x2a3427781fd0cae 0x9dc2cc80290bbe 0x3bc0748bf11092 0xdf41fa4849972e)))))) (q (q (q (q (q (w 0x64c70c4bf183c6 0x3c0e25587dc9e03 0x3c0c2598ef70f3d 0x2e5c412883d17d2) (w 0x113c449845910c2 0x3bde4cb845d0f7a 0x276c03f89ab024d 0x12cc4248e9093b7)) (q (w 0x1164227886107b2 0x235439c8627132e 0x16cc39688d30e5e 0xa944ed48499dee) (w 0x2094424879f02b6 0x1ef42278893172e 0x2fc2424c99708ba 0x10941ec813b1e06))) (q (q (w 0x2fc64248861132e 0x227c0d58ef11e01 0x22a432d88370a2e 0x3a4012899f0c1e) (w 0xe8c1d380e501de 0x12cc1fa8bf7022a 0x2fa45f887bd08b6 0x2e5c41283d904c2)) (q (w 0x191c42488bb1016 0x267439789150e72 0x1e7c74b85b90e5a 0x10b241bc99710c2) (w 0x3a5c39c86471092 0x24541ec83f510c2 0x21a216c5b90e5e 0x4f417581fb013a)))) (q (q (q (w 0x192414e813305ae 0x22a451c81b30c62 0x45413b8511004a 0x9c412c859d04b6) (w 0x39407780e9085a 0x12cc1d183a70822 0x20f472f83f506fa 0x234c4ce8e97106e)) (q (w 0x191c3138651122a 0x1ce4397872d0d36 0x10941ec879f0b72 0x21845cb8825132e) (w 0x4ce2038dc0813b 0x1641e3822b012d 0x3bcc44f413d86a6 0x4f41938d5909ca))) (q (q (w 0x1b8c01d81b112b6 0xc2403f8d11017e 0x1cb448a899d07ea 0x22a444983d90e5e) (w 0x98415289ab133e 0x16cc09ecb97104a 0x2e5c41287f903f7 0x1f7442f865f02be)) (q (w 0x3adc22d81331126 0x265c04e88491176 0x278c09e42eb90c2 0x29a42d9865d1126) (w 0x2184212843f091e 0x265c75b845b0266 0x27442488bb0ff2 0x3c0c1758b97104a))))) (q (q (q (q (w 0x1ef42558efe827b 0x2184212815b0fba 0x4f441e81331126 0x1ef2175c997013a) (w 0x27417582a513b6 0x1f7477f8b97104a 0x4f441e8861084a 0x267c45442eb932e)) (q (w 0x18dc12c859d008a 0x1044072899904e2 0x267417583a30956 0x1ce4396862711a6) (w 0xa9409e883d0b72 0x20941ec809d0212 0x3a1204ec861172e 0x4f608a84c900b6))) (q (q (w 0x16ec39b89231899 0x1e94758880c85d7 0x12ce1c48354885b 0x1df406180d50e29) (w 0x10be2e6842e8c63 0x1032324c2611d65 0xa437048378db2 0x266611d82ec9093)) (q (w 0x3ba24edc1f705e9 0x11443de4bf18032 0x3a161868e029ab3 0x1f72748c5730b21) (w 0x1e7c5848e9781da 0x9844cf4eb3813a 0x3bc60728b089dd3 0xbac2288eb71175)))) (q (q (q (w 0x19f432f81fa85d7 0x21841ec840d0652 0x33c0af8ee91152 0x1ef422d84491a22) (w 0xaac778829102b6 0xbac4498b97104a 0x2c144cb809d1d66 0x14e465f8cc483f7)) (q (w 0x29a477e889f0006 0x11c19388610652 0x11041fa837d0612 0xe48a83d907e6) (w 0x14cc4cf85ab1239 0x1cbc084800285d7 0x1cdc49187390c4e 0xa9417588a900fe))) (q (q (w 0x234c20683271d66 0x3941ec85b90e5a 0x2740fd883d1612 0x1dea001cb97104a) (w 0x224c148815f1756 0x2e5c41282a50006 0x27458480e51d66 0x2760d982948007)) (q (w 0x1f0a0fdc4ad0f85 0x36b43e1465f90a2 0xc5cb865e960b 0xd8c7508eac997f) (w 0x265c1fa82f906fa 0x1ce432383d90efe 0x12b42d9872f122a 0x3a8600184a90946))))))) (q (q (q (q (q (q (w 0x1f22756c5770bf5 0x264468880f901fa 0x3a8400184ad0556 0xb5c7434eb3997e) (w 0x1f246c0895b1d72 0x33c743c2ab0f9e 0x1ce434d8eb3017e 0xc25684990b66)) (q (w 0x32fa750cea1197e 0x3a8458480e51b3e 0x1ce434d8e869b3f 0x32dc7134e878b66) (w 0xb842e885ff074a 0xbec4758e87143a 0x234c1ec840d008e 0xc58485b30e5a))) (q (q (w 0xb5c65b4e8786fa 0x7c175895b0f6a 0x265c1fa8e8719f2 0x367c06580bf019e) (w 0x23ac39789150556 0x39465f87371246 0x3a8420683271612 0x16cc39688d307b2)) (q (w 0x2fa47744d9f8006 0x2a412f4be98f2a 0x111c713850d0d62 0x31c452983a5132e) (w 0xbec475872f0b96 0x234c1ec840d008e 0xc58485b30e5a 0x9408a877e8153)))) (q (q (q (w 0x399c5ef425f8c8e 0x183c73c893d0c5a 0xbec47587390d36 0x234c1ec840d008e) (w 0x97c39c43a58e5a 0x265c1be83a51b3e 0xc2d98ea11612 0x2fa212fc99b172e)) (q (w 0x97c6c982e1196e 0x1cb40728cbf11d6 0x3a846cf8b090b66 0x3a4747425f8006) (w 0x3a846cf8b0904be 0x97c76b800284bf 0x35ec2a48df6874b 0x18b66c987c48a1b))) (q (q (w 0xeec6e5493d8f0e 0x218c1a988111baa 0xbac419807f104e 0x1c7c18480a906fa) (w 0xca44ce88eb0e6a 0x39419382eb1066 0x10340a889971612 0x16cc39688d307b2)) (q (w 0xe944cd8b97101a 0xc49e800304be 0x7f413740a984be 0x17ec2c282ec84bf) (w 0x161647a82ec874b 0x27fc7548e6b1bba 0x9dc2cc825b0052 0x1a6c31388eb04e2))))) (q (q (q (q (w 0x19f42d987390e5a 0x12a425180a906fa 0x265c4cd82f90006 0x24f62bb858c9023) (w 0x18de17c88510c6d 0xbe475580e91d3d 0x11c31b804706fa 0x189c32380a90006)) (q (w 0x234c20688eb0e72 0x2c241ec85b30e5a 0xbaa001c99b1022 0x8640d5404792f6) (w 0xe00189968153 0xdf401484ed0d3d 0x2282276c3f504e6 0x15040d281b30a26))) (q (q (w 0x267414c86378a86 0x16cc584872d01ca 0x1a7e5cb8003103a 0x22ca408ce5f0fa9) (w 0x1a7c00187d5095a 0x16cc39786b104b2 0xc2a183d90a8a 0x25a440887968d3f)) (q (w 0xe5cb80030d3e 0x148c34fc5490a41 0x25ee5bb883a9023 0xe24cbc30906a9) (w 0x29b42c84a538f12 0x9844ae88009613 0x126c3ec495d9a22 0x1fe63fc880097bf)))) (q (q (q (w 0x1b724aec00312b9 0x2fa607e80f916ee 0x152265fc94b1071 0x383414d8d9f845a) (w 0xbae0d982eb133e 0x223c2278bb11751 0xc4bf88b71212 0x372e0768b4a9213)) (q (w 0x22dc484879b0fb2 0x242600183d912fe 0x78a706c4ad0fb1 0x17fc1d4842b06fa) (w 0x1d5c0ab815507ea 0x2d2c1708655122a 0x1f6436d86d30db2 0xf640728903118a))) (q (q (w 0x1d5c07a442b90b2 0x231436b86d90e16 0x3ba445287d901da 0xc25f8e0d0856) (w 0x2c2c1fa442b8276 0x1b4c50589150776 0x12c02a88c50fb2 0x282e24c83d901ca)) (q (w 0x226c0bc86fb19c9 0x3c0470c854f0da6 0x3b416881ed118a 0x1f6456388b7087e) (w 0x229416b8c4f1752 0x12645058ee90536 0x216c0d8842b111e 0x32c06180d50f36)))))) (q (q (q (q (q (w 0x7b600188051212 0xf6467c8451122d 0xea42ca88568857 0x55c50e8b7f0bfe) (w 0x195437d875705e2 0x1b640bc82110d36 0x27e422486db0da6 0x240c4628283050a)) (q (w 0xb845a080ed116e 0x25743cd87d9095a 0x21641308b471136 0x84600187b9100a) (w 0x33c05f895310b5 0x1fe600182610ff2 0x4ac1d4803d1c05 0x55c1fa85ff004a))) (q (q (w 0x24543ab810d02aa 0x1b4c36c86470caa 0x231422d84490db6 0x12b417080ed1206) (w 0x8443fc879b0fb2 0x21641ec81ed0f72 0x252c00188b90006 0x4361748ed0807b)) (q (w 0x2b400680fd01bd 0x7b629b85c481bf 0x32fa108c53b03ad 0x36a201ec03d0006) (w 0x367c48e43a98c02 0x16ac14d853111be 0x35d43e247f98532 0xa6a42bc9150dda)))) (q (q (q (w 0x76c1118845015a 0x6f429c8da103ae 0x21160d68193168e 0x27e22e0c5310b81) (w 0x22dc44d8f01108a 0xa7c41c4845900a 0xf6001803d054e 0x1e2a481c8f70125)) (q (w 0x15bc579490988e2 0x25762b281f492a7 0x98c58b8a8303e9 0x76c0ef822113f2) (w 0x140c1c7856a83bf 0x23ac71642218a0a 0x28e470d42638e7e 0x2a0e34d87229417))) (q (q (w 0x77e0c9898d03bd 0x11443858bc50f69 0xf645028a4b0dae 0x292e1288b36931b) (w 0x163256acad50db5 0xb7c4614af383ee 0x2c5e3698e929617 0x125c1de83290d79)) (q (w 0x2ea62278a8a968f 0x25ce185838312e5 0x3742627c5571c61 0x9443b24cbf8b2a) (w 0x164c1d0858c9b3f 0x2d2e5a587d89b43 0x1f626d4c0030fb1 0x12044844e1981da))))) (q (q (q (q (w 0x11bc23f8d849213 0x56c5a087b89c63 0x1612733c2910fb2 0x6240b3858585be) (w 0x1b3c31382771d52 0xfd44d386930ea2 0x2afc22e86229cf3 0x3a1e70c879a8c47)) (q (w 0x24f25d9cbb30e95 0xc9c206493d8476 0xd6c1d683449d1f 0x39641b14e9386ae) (w 0x65418e85089d3f 0xf343c54ea18a72 0x3ace47182709d57 0x19d44b388d310be))) (q (q (w 0xb7431f863d048e 0x30cc0878a1f05b2 0x28ec22c87d901da 0xc745298ea09d6f) (w 0x2a9c14b4a53832a 0x3a8601489a6954f 0x2d3a76bca790c05 0x298622783d914c2)) (q (w 0x385a778cadd0605 0x111c4a84ef38936 0xf0c2654ef788b2 0x399c0728b4a9dfb) (w 0x223c45b83d9054a 0xc3cd88b90006 0x399e51c862a9697 0xf6424d89171899)))) (q (q (q (w 0x22dc5a587d9089e 0x9445bd49178006 0x22dc42c8eb69697 0x245e01e8003122e) (w 0xa625bdc1791af9 0xa9c2e04d7d81f2 0x245c76b8d5e8b83 0x171e15885c6922f)) (q (w 0x75a75bc45d0ef9 0x380a76bc17102e6 0x32da701c32b0652 0x8b414d4eff9586) (w 0x3c0e0d98df70a1a 0x15dc2998b7b1ba1 0x22942ca85d10aea 0x32dc50e8b7f0bfe))) (q (q (w 0x1b4c36c86fb0eae 0x2dee17084ad10b2 0x57c4528a4b0eed 0x2314072829105d6) (w 0x1fc3ec84ad16f6 0xf0c2c84a4b8006 0x3c1600188b896f7 0x1632742c30b1d09)) (q (w 0x19640c54f0789de 0xc70688b88cb3 0x39e62cc8e789e13 0x33ea785c25d1d0a) (w 0x3bb40884cfb9d0a 0x3a16077863f0da6 0x282a776c6191cd5 0xc3433d4a0b82da)))))))))) (q (q (q (q (q (q (w 0x3c361ec83f507e6 0x168267dcf0b19f5 0xfcc75484ed1cd6 0x13b61fa830d0c32) (w 0x19fc46984290819 0xc3472c86af09da 0x3a41ec83f507e6 0x17f2214c5d101de)) (q (w 0x23ac7548d131dda 0x10a436786c50c4e 0x10a62e880ef01d2 0x39ac11d85771655) (w 0x385c3ec44ed8cea 0x19ec26245a19e12 0x245431386ed1a26 0x9c233dcf0d0d9e))) (q (q (w 0xef426486f70c4e 0x11fc3c5467b8cf6 0xa9452546af88de 0x223c3cd80031172) (w 0x365c3ec4a4b8006 0xc786c03d1ddb 0x292e52580031172 0x32da787ceed1171)) (q (w 0x15b46fb4f1185c2 0x1d5c78888a50bfe 0xc17088c50db2 0x3c4e00187d91172) (w 0x22943bb82511659 0xb8414882eb02be 0x39445c80030fb2 0x223c3cd82a51e26)))) (q (q (q (w 0x292c44d8f090006 0x22e40018f0d0006 0x12b470b4a4b8006 0x292c00185a09e13) (w 0xef448785f88b43 0x19ec2cc8f0b0aea 0x52c07783d91bfa 0x212413b467b8932)) (q (w 0x21264b38915134e 0x9da487c2f50d26 0x3c243e74a4b8046 0x224c68e8f0d8f22) (w 0x245e2d089170c02 0x34742d04f138266 0x365c01e4f158efe 0x2c2451a4f17922e))) (q (q (w 0x3c5278cc3c304a2 0x34743cf4f159e2e 0x32da78ac5a11e2a 0x19847138e7f0152) (w 0x13246f38b8d077a 0x267447586ed0c22 0x2a6362891511a6 0x9408a88490c7d)) (q (w 0x19ec05483f50dc2 0x3bc1ec8dfd037a 0x3c4c78a814b01d2 0x3502054c03d122e) (w 0xf6405482fb120a 0x3a5c0a540a99e26 0x2a67898f150152 0x1682308cb771111))))) (q (q (q (q (w 0x1da2330c0a91abe 0x37ea370cd410d8e 0x29b42644905848e 0x25bc1f949178b16) (w 0x29b657287b492df 0x3d2558c52f1561 0x2674475840f01ca 0x380c4464e2791a6)) (q (w 0x25da789c59904ba 0x2b544624f158b3a 0x44654b811095ab 0x1b2c31386ff0e55) (w 0x36dc39546cb8d9e 0x245437d875707ea 0x1b6402f805d0c4e 0x103c56a86db0da6))) (q (q (w 0x189c13b46d387b2 0x2a5e29a85be8e57 0x344a56ac2070339 0x344e1868f151b62) (w 0x17f42bb8575197d 0x141265fcb7f0bfe 0x14126d8c5011db2 0x355a76cc31d0336)) (q (w 0x39fa6abc31d032a 0x2b0273fc99d11d6 0x5aa042c141010a 0x143c4464225844a) (w 0x1cac39c450f8b2a 0x29c653882769583 0x1f12503c315140d 0x3bec3ec4f179e12)))) (q (q (q (w 0x3c7654482729e37 0x1f42365c6cb07e5 0x1bfc6724f1f9de6 0x9dc6a686850a9e) (w 0x1c2c5f54d4d8302 0x27c453486eb0dae 0x2e1ec8a390016 0x2c0c1830d12ed)) (q (w 0x31ac07780e9089a 0x13941ec814b1bfa 0x60e49c8a888017 0x1b5e69f82010a05) (w 0x11de2ea84770be5 0x1f0a4f8cef30f85 0x3c8e4128f219e12 0x17f42fc82db0af5))) (q (q (w 0x1b2e1ec86ca9e4b 0x3c9e1ec849918d5 0x1f42794cb930d9d 0x3c7c3c94f2b9b2e) (w 0x26e44438ab11e3f 0x3bc074890e9563 0x3cbe4dc889e9e5b 0x1f42798c6270ec1)) (q (w 0x934799c56f18ee 0x3cbc4dc8887112a 0x31542c84ab19562 0x1cf639e8a9098ab) (w 0x29d4672855513e5 0x2a5437f825d04b6 0x19fc34285c90e4a 0x25dc18682771a9a)))))) (q (q (q (q (w 0x22a443088b309ca 0x227c1ec8d290302 0x3c245bb87928e4b 0x2ac439289b90fa2) (w 0x2a465788ce48e4b 0x27c64f88da50f09 0x1f0c7848b770f09 0x1c944f88817104a)) (q (w 0x1f746e08e168e4b 0x1d345ee49f1880e 0xbfc4bb4ab197e6 0x604558867b05f2) (w 0x1f4417fc49907b2 0x37d43bf467b9e12 0x3742578c67b1b2e 0x330c37f8d0b05b6))) (q (q (w 0x9cc33f868511a6 0xc340d385551e26 0x15bc4bb87051522 0x2ac412683d909ca) (w 0x3c9c220844d0932 0x2bc43e98ab18302 0x2bc633d811f1b2e 0x1e4c6fa8f331129)) (q (w 0x19ee33d824d15e2 0x39e431388eb1b6d 0x25bc68986cf0d8a 0x6041ec83f30d96) (w 0x2bc60308c128d97 0x3a4077861909d9 0x30344e983f489db 0x189c75449d3861a)))) (q (w 0x103412d86db09da 0xd7467d8ddb0852 0x3a472c86cb0dca 0x211c2ed86d301de) (w 0xf6412689d31116 0x24547428f0a8853 0x12a41ec83f312de 0x4ed8946)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(5,144296839433687198049741423913840408862745),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(30,761166616981053492),(34,1612345298024325127),(35,8523224517304854429828),(64,574467049676703749769207529604),(66,5760466798533574741494133942362129),(70,1067465272343003277),(71,4422080338314117699579800034803847),(72,389300641935207681905832873525591345864708),(73,208915598884965),(78,1040435979876712617),(83,62871706577752443885592712),(84,1157518020081016917),(85,1531274456545288211),(111,954848893044170887),(112,954862087519273109),(113,15034212566),(122,115465624470698665555320926),(134,102266930839715),(136,1771072098453726347272),(143,548888),(153,6510338135),(156,66498963579883003948712076),(158,106395803194589129592258585),(162,62870636581021727692275848),(165,423386199433093142),(166,1265563178176757782),(167,9187550532977523703905),(168,101715093651496),(179,762603103169222970812621963268),(180,1616862093402497118),(181,1071984270167023791),(182,193520556744781),(183,12818784297),(193,1445725305683034163),(197,10773348923201055662084),(206,810742502202318980),(207,1026915284316102788),(208,1026919682362613892),(209,1026919682631049348),(213,1324083581899038726),(221,1035923583082487942),(223,108202919603131817482592293),(231,8560320698775009263749),(239,76473118411300978417803400),(241,2515281263158786803703400460992540),(242,1806001728584532012),(246,136904567095465),(250,102266259734690),(253,756674562762661928),(255,15680218877804174147596),(264,9187307307807158878372),(272,9298203974172413362340),(274,1044962122512343215),(282,3300654586220992242578763881274199464782905348),(284,175925014814737),(288,9335079443514820132892),(289,1783483730447704105),(290,21475205137),(303,1387168612171005997),(305,1715941285405974590),(328,828755250907390102),(342,140754199945385),(350,4685909894469320687647),(352,124258908332187),(353,12950091770787864870978),(355,64382089111547529435299997),(357,1139514621251829917),(358,8389361709),(361,13134545706772720951337),(373,127005942423702),(379,80273342496835),(383,314467298934492069411074416665),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(391,1459212463857246212),(392,1459221259950268420),(402,16711983257),(406,1468220762757849094),(407,1468229558850871302),(415,999917328668999815),(418,1035945575865442438),(420,1564793),(423,1139534415078768836),(430,12839492374438441771036),(433,15053020595190753755202),(435,923326993851793540),(437,932334193106534532),(439,986377388634980484),(440,119860593524899),(450,1153060607123661005),(466,14094753694022032531518),(468,9335178538108174434461),(469,117656267702335),(473,68915560935102387431063700),(480,1585335794821341201),(502,981902380739747986),(524,8412530502476195242009),(532,23112492496637529925431698403874969059327144591385),(533,572010484829167645),(534,9334809190150560874524),(535,126035128804232467466305562),(538,138555311235258),(540,8120508433),(542,1139534415481462938),(561,2150173130585465956269840052797468),(571,1139540462795194525),(586,1585320401255964703),(601,8744801638765108428936),(604,8523422683936004055175),(606,14021128846212858519629),(609,70126147096801536703266948),(628,15436906723),(630,172881056715539495959497178537342426972185),(632,4058770140507771895876),(635,1603336998922854436),(638,1049447026616762533),(646,127008962363561),(647,38387195247951706459881511),(653,75264413966151874183225470),(654,131404995559591),(675,15385134050510213890067),(676,16040648878),(677,828754151395762311),(678,138555311210682),(686,1116968032187777040),(688,13429788191944442740780),(691,1044961022799618212),(692,130307430326444),(693,138554371571884),(700,14093884496543895789647),(701,314470321470415540720478142508),(702,13503584176538181550119),(704,16040902862),(705,16040706222),(706,1720550988039798831),(720,1116985623434682453),(736,140754200354985),(739,140754199847065),(743,208915598770235),(748,1040432680804884615),(754,176473294159880),(755,846777897163571333),(763,16040730798),(773,98964569841716),(774,1062975421309026341),(775,1769950938648330244),(776,9335174024058354057312),(777,2809904),(778,175930383605791),(779,1751958533056086060),(780,1823994134176776196),(781,3318039),(782,1842008532686258180),(783,7748447747163028619411),(784,229256563753013),(785,563009332754137117),(786,1878069769794920477),(787,3547445),(788,27984830514),(789,1783483730783207455),(790,6641399890214407012377),(791,3252489),(792,6678405983748827086872),(793,3318029),(795,196823924138091),(796,3514653),(797,76473819184912146277613718),(800,12544488600940107702354),(802,3514649),(803,3547417),(804,815244451555491975),(805,3318043),(806,3416349),(807,689132665060360244),(808,3547421),(809,3383583),(810,3547423),(812,262473513614020486333089488900),(814,3252519),(815,92367500550184),(816,92915846799445),(819,3449129),(820,1771072099553237975048),(821,3547433),(822,1769972931565568044),(823,15237452008780970213426),(824,1783483730447679532),(825,14352044320389790793794),(826,1819512527466643500),(827,1842030525603495980),(828,14499618272979467206722),(829,616563053021747302483263660073),(830,14942340130748496445506),(832,12819259445),(833,562996686222671901),(836,1715930838434488356),(838,14757962747159198941214),(839,115465033918161135642271766),(845,3547457),(846,3187015),(847,8560329705973324562598),(848,3252549),(849,3318085),(851,3252551),(853,3318087),(854,3318109),(855,9335169517714511872120),(856,1878068121400131634),(857,80273342496875),(858,29140413784086),(859,756685010740740136),(860,1026900988382969956),(861,954843394345042004),(862,3579091736498750930966),(867,2941269),(868,231453372358738),(869,172881056715537020079418607776792628764678),(870,4686036011753105244222),(872,1031445275242373253),(873,172881056715537018568187460706670771118102),(874,3449175),(875,71335183677961894102442152),(876,3514711),(878,1134987379439861884),(880,69825901273155),(881,80273342496894),(883,7859209291242790887558),(884,963850593599782998),(887,963862685744357416),(889,53332622934064),(890,1035908187637710950),(893,3416421),(894,3449189),(895,3481957),(898,33249260523574189116170278),(900,3449191),(901,3481959),(904,307042076661112988414421516332),(906,684627416702812184),(910,207265190248496),(911,3481969),(912,1008886589873487968),(914,633901773859710787830864846901),(915,810728206269186100),(916,657604719426961424),(917,29058572324),(920,572013783833624617),(921,14020556937442922496125),(925,991280),(926,454900949316927529),(928,137454121820307),(929,9335065928322052685958),(934,3137893),(935,16711983273),(944,762603103169222970812622249990),(947,122060489285782),(948,196821105041475),(960,950360688592978068),(964,16913375373),(965,1117012568181407864),(972,981897982155882520),(981,68726255165481),(991,9335097462319832539309),(996,80273342496798),(1003,269902968825080357342314709038),(1007,92919001432212),(1009,136901949825159),(1011,887298197302730884),(1013,176480005619765),(1015,125908511531156),(1018,193528073035870),(1020,9187518981387691802774),(1021,562996686222655517),(1022,1071984270167023831),(1024,1116976830361927800),(1025,815235655193903188),(1028,4685936921015491215398),(1032,1044962122310992038),(1039,169328750534692),(1044,9445872513899271258316),(1051,1932095923027591238),(1056,9445872501804441968788),(1058,74960190033170583555866724),(1060,1032472219045813338982746046470),(1062,991294),(1064,8523816991),(1066,15034212557),(1067,12581490159535329566772),(1069,1116972980930379896),(1071,122407650373614628820762655),(1073,1035926878865449012),(1079,981901280825409620),(1087,981902380337037398),(1094,38387896242240905932324934),(1100,13134536697925339521029),(1105,572025879065829446),(1110,21475344429),(1112,117107921231941),(1114,210015244632123),(1118,12618036870511105556559),(1119,2892057),(1120,104465954152598),(1121,1720444885033271358),(1122,1540282755446382614),(1123,1720444882952806462),(1124,8523332619641111781512),(1125,3023205),(1126,1265563178176659478),(1127,3579060201952221798408),(1128,12618009843414641926169),(1129,3383639),(1130,3416445),(1131,1715924790651093072),(1132,4612235516962065334364),(1133,4612235513113774637133),(1134,20670537781),(1135,1071984270166614182),(1136,1720444884832018494),(1137,1540282755446104086),(1138,235303877705781),(1139,633901773859715322775500136596),(1140,186923151450197),(1141,3383679),(1142,3137917),(1143,572025878327517215),(1144,123709488226454),(1145,118211795656837),(1146,1720444884831576111),(1147,3121521),(1148,4612235518062315143248),(1149,12618960106785448968245),(1150,1612349146651205702),(1151,3137913),(1152,3137657),(1153,202868284932197),(1154,32038674262801896630968326),(1155,3121473),(1156,9150598491985956544632),(1157,3579091739247999860758),(1158,4686022494356415168604),(1159,247613700556306160653839777798),(1160,3121461),(1161,2941271),(1162,3416405),(1163,495455339148984400),(1164,1062975421309026473),(1165,3448953),(1166,1044962122311188649),(1167,127008962699433),(1168,1044962122311327910),(1169,3514721),(1170,2892097),(1171,833251703238492188),(1172,2629941),(1173,20737146928),(1174,1873550777609060432),(1175,127008023134358),(1176,3449173),(1177,140754199945369),(1178,120960574963917),(1179,1031448024155627655),(1180,3137857),(1181,572025879065829414),(1182,202318663221295),(1183,34088417624100),(1184,689132662241525788),(1185,117111746961556),(1186,7748667831708851914846762539794462),(1187,3137905),(1188,3023207),(1189,16711614633),(1190,9150274193224595308596),(1191,2891897),(1192,262470492037476332793191841836),(1193,1612358493842235462),(1194,959370087072440467),(1195,8120680465),(1196,120960709206164),(1197,855785095612801159),(1198,9335119980315284979874),(1199,9445872501803636400285),(1200,21476401200),(1201,1139527817807241364),(1202,3121529),(1203,3416373),(1204,101715094102056),(1205,9297861642867715055701),(1206,22884556836),(1208,3136315825087020679204),(1209,3726683706785807351885),(1210,71335072983970160288530573),(1211,3726683702387559399460),(1212,990909029164490899),(1213,9187491957589830238260),(1214,1071984270166769833),(1215,1139511872942481556),(1216,855785096015585430),(1217,25703202864),(1218,2531376),(1219,3514709),(1220,9335178524913900683425),(1221,725163659088871452),(1222,569499570864167808608154329158),(1223,3449209),(1224,99517144924293),(1225,2629753),(1226,8120680496),(1227,1044949476047913029),(1228,21475344431),(1229,66526292648004),(1230,3383655),(1231,1040432680939102358),(1232,1720444882952871998),(1233,116010826121366),(1234,101166211055667),(1235,229253879201845),(1236,4686036001307274756144),(1237,84122774044798),(1238,2793593),(1239,169333045501988),(1240,572025879065509936),(1241,69521167678161807784345734),(1242,136901815607429),(1243,169882936098908),(1244,6778429481),(1245,1117010915222388856),(1246,1711437685778554909),(1247,21542379570),(1248,2621481),(1249,2621617),(1250,127557309071369),(1251,16712007833),(1252,77380587633865579531305157),(1253,136901613223960),(1254,1121512867863625752),(1255,9482765988852080984242),(1256,69827377725502),(1257,30528513261083477760221189),(1258,2531625),(1259,1008859098927800343),(1260,2621457),(1261,21475205157),(1262,2629929),(1263,3137879),(1264,1044961022799683748),(1265,1013431976714305681),(1266,828750302903738501),(1267,1026904281481289752),(1268,175930383663135),(1269,3579091739247999762454),(1270,684600476050317336),(1271,16712007861),(1272,567506885201797145),(1273,2150190453584585897409895756611588),(1274,9298203974172413624516),(1275,76171071437359852419358856),(1276,1139514621721690274),(1277,210565000568924),(1278,76170886956420413016080517),(1279,262473514794756239832709087236),(1280,14021128846213328445476),(1281,101167217803412),(1282,12618144956902162448454),(1283,1139538264443338957),(1284,4686022487209388245054),(1285,58488181990143368304528380913181048836),(1286,137454121795771),(1287,563017030140936284),(1288,3579091739247999860806),(1289,4686035998007800537158),(1290,1139511872942481555),(1291,119860593524862),(1292,10920927384338698674214),(1293,1139511872942481541),(1294,1720444884831887391),(1295,3221430294),(1296,563009333559525456),(1297,572025878662856733),(1298,4161183794),(1299,122060220833942),(1300,21475344425),(1301,68727664902206),(1302,68727664902192),(1303,208915598884909),(1304,202317387923497),(1305,63777626147688221615734916),(1306,193520556818449),(1307,563000536660860957),(1308,1787965337157812228),(1309,68725651447861),(1310,12581251468754743345222),(1311,3375145),(1312,186923151433779),(1313,3449113),(1314,1711436586065633372),(1315,1603350193733673028),(1316,12987318545649949704244),(1317,169328347521029),(1318,136901613830196),(1319,1261030437330010129),(1320,18791718937),(1321,9298190430382947631237),(1322,103366442524836),(1323,1720497661725851751),(1324,136901345706132),(1325,2629913),(1326,6641584539998488272936),(1327,68725986992181),(1328,572025878663061589),(1329,4612235516961729716306),(1330,1711436585126035539),(1331,14021128846213328445508),(1332,14610298737421724516418),(1333,208915598639187),(1334,1121497472754827292),(1335,486442092244607024),(1336,18858024996),(1337,20736843784),(1338,1333121018595975206),(1339,12545173125541533229092),(1340,2039977),(1341,756674562896945192),(1342,828761849185280148),(1343,136901815607460),(1344,136901949825174),(1345,3023169),(1346,186930197864530),(1347,102767254987942251570307154),(1348,1720444882952634419),(1349,414377900465397782),(1350,1751936540138848260),(1351,229254349103186),(1352,4058770141607484588068),(1353,2751668246),(1354,3481897),(1355,17181909221),(1356,1134975281656963095),(1357,1261146442451050521),(1358,1265559329550417942),(1359,118211795779732),(1360,1585320401457291293),(1361,103370500236973927715029079),(1362,34088081891350),(1363,175934209933462),(1364,53332488618032),(1365,21475172369),(1366,136904768397465),(1367,4686036004056188305456),(1368,2576121065840810937657517702291497),(1369,4685968442363652587568),(1370,756688860172288040),(1371,563017029805334613),(1372,15237506057473788264470),(1373,1531292598621872157),(1374,1720444884832018526),(1375,1531292598487629853),(1376,25300475940),(1377,3137895),(1378,12819243176),(1379,1564845),(1380,1121523316177813670),(1381,123709756727494),(1382,118210788761747),(1383,14430027923),(1384,262472305868950137102397882384),(1385,954810955395702807),(1386,851279296895164548),(1387,16711983288),(1388,1860056472474861619),(1389,118209849352345),(1390,109413756452999),(1391,563017030140936221),(1392,4058770141607283441712),(1393,1531292599292977237),(1394,16711999672),(1395,4686036001307274641446),(1396,69521167673649961417113753),(1397,69521425950584990816551062),(1398,1711436585126060123),(1399,6789217068524942598277),(1400,216195324518277137),(1401,1657385143259996197),(1402,9445746396066401747101),(1403,1040455769877504071),(1404,138552827412575),(1405,828750302635278469),(1406,103374521194786396806873110),(1407,136904701681848),(1408,68727665008732),(1409,69827377963100),(1410,175933135773736),(1411,1697908742404325398),(1412,194071184932912),(1413,1720444885033271343),(1414,572025880273731646),(1415,1035944471051493460),(1416,1044962122310688903),(1417,959382182505652377),(1418,8560320698771720708229),(1419,8438495061204280295303905735229444),(1420,968391031027835033),(1421,8449626707038779580580),(1422,1040432680938946695),(1423,9187505474438375579816),(1424,1711436586065502237),(1425,1135011021691650204),(1426,8449437547608159715461),(1427,131403989008559),(1428,101167217893526),(1429,572017632124321840),(1430,572013783833624624),(1431,1044962122311188615),(1432,1612349146651205670),(1433,563016479579717661),(1434,1044962121102721159),(1435,572013783363747871),(1436,101166211055679),(1437,1135008823070654488),(1438,810732055700734004),(1439,1657394489109307440),(1440,4686035992510107738141),(1441,29058646064),(1442,101167016493119),(1443,463924093772226582),(1444,4686022481711024300054),(1445,1677860872),(1446,101167217688724),(1447,208915733127260),(1448,959367887847751827),(1449,954848893111279751),(1450,14021128846212858257453),(1451,1031445275242807444),(1452,1139534415078768788),(1453,959382179284066437),(1454,572025877991653407),(1455,1720444885033402430),(1456,1720444885033213983),(1457,69827108929567),(1458,114362363740231),(1459,14093884498192089202719),(1460,125355601207437),(1461,66527701893168),(1462,1391671665264181284),(1463,1116962534630105183),(1464,17181909173),(1465,4612163455519736479785),(1466,262468981064678267941168398340),(1467,139104932864153),(1468,2302000),(1469,1657385142521823249),(1470,130307430383781),(1471,1720444882952609823),(1472,954832948111769641),(1473,202326179414064),(1474,1333157302144147492),(1475,9261292448533922095272),(1476,7674638256168252833801),(1477,1720444883154198590),(1478,15053020599039849799746),(1479,1657385142790520909),(1480,138003139313814),(1481,3547177),(1482,3088425),(1483,991273),(1484,136353669611561),(1485,24696938544),(1486,1044962122310951047),(1487,3023129),(1488,544961945942654984),(1489,1585336894333083677),(1490,1585336894333083733),(1491,153933708468243),(1492,4612122914325990154262),(1493,991249),(1494,1333156208605265961),(1495,1153060607593251003),(1496,136347965653055),(1497,25568682006),(1498,127008492937429),(1499,963840147366527024),(1500,936862535100989575),(1501,1139527817807437981),(1502,139102516822221),(1503,990909030104211589),(1504,14647975838707683155993),(1505,1612358492500017222),(1506,1612358492500041798),(1507,108208011408953200889233509),(1508,24696938576),(1509,968356942811529342),(1510,195729983045699),(1511,25503432811),(1512,208915733127269),(1513,14020660528483910279252),(1514,229256563826780),(1515,208915598762076),(1516,1585326998728441905),(1517,208915598639163),(1518,195720251220004),(1519,1116958684795887703),(1520,1612345298225864751),(1521,153934379556869),(1522,544991086826258468),(1523,544994935452770340),(1524,9187491942746289111164),(1525,13209454080476299665487),(1526,940932357460450251106844975108),(1527,1603340847884836932),(1528,981897982156013608),(1529,210015244607582),(1530,210015244501051),(1531,8120377366),(1532,1071984270166999255),(1533,1612345298225651719),(1534,14094897809210108289103),(1535,1711436586065633325),(1536,21475876923),(1537,108312969494662),(1538,21475319839),(1539,66498779220541854063067284),(1540,1026940575633997924),(1541,1711543788650594349),(1542,10920927381589449711621),(1543,127008023158934),(1544,28789907478),(1545,216195324518277128),(1546,1040435979473830023),(1547,118210788769887),(1548,118210788319255),(1549,66526963810396),(1550,1720444884026376251),(1551,8043748802220791185540),(1552,125352849211455),(1553,12064648055249806393410),(1554,1819512527466668073),(1555,1445725307562344510),(1556,279249567927812104),(1557,9150584977888807780472),(1558,14430126215),(1559,3547198),(1560,69827176415294),(1561,4160954390),(1562,1589840494832894014),(1563,238047019081733),(1564,1139540462862303419),(1565,108207052178234428816678950),(1566,1044962121573073032),(1567,112713230590085),(1568,572025878663118940),(1569,572025878663102495),(1570,981897982156251301),(1571,122408425186410819356295234),(1572,119688342092277903713206338),(1573,4685909895568832315421),(1574,1585335794821480533),(1575,309517956961044677848063229998),(1576,103366442524835),(1577,66498779337645340180627590),(1578,4058720597063177470000),(1579,14056914439506230026281),(1580,3121200),(1581,127008492937366),(1582,1044949476047986823),(1583,127557309087877),(1584,8560316187478465282246),(1585,959382182505652371),(1586,14899929223),(1587,8523395679379461947524),(1588,572013784034779167),(1589,436900847076155474),(1590,68916594074382001775976583),(1591,123314344747336099095494722),(1592,1720444885033402462),(1593,1026922432013565992),(1594,572017632124207135),(1595,572017632325533727),(1596,7895778481180013936688),(1597,7895778477331723239465),(1598,66526963794000),(1599,114907086069852),(1600,13209309965288424849455),(1601,1468220762757849127),(1602,8560081976655523119113),(1603,1612345298024800335),(1604,3407993),(1605,68727597662291),(1606,66526963810384),(1607,8117526753722108256404),(1608,101166210342935),(1609,1153045214564835488),(1610,4686036004056188289104),(1611,139104932864184),(1612,1035950524204638342),(1613,6789158510184444002320),(1614,15503909011),(1615,828761847977156741),(1616,1139534415078654100),(1617,233653603532848),(1618,1711563579859968068),(1619,828760198239912071),(1620,1540298698834763798),(1621,14430150791),(1622,122060220809369),(1623,563016480385122333),(1624,968382783885197465),(1625,7785255666367503343748),(1626,3579082729299630088214),(1627,1720444883556876350),(1628,1720444883556900895),(1629,495449291499372592),(1630,828750302635262087),(1631,520010609877134894409316602545002395238431),(1632,8412674663849263308932),(1634,1585320400987488287),(1635,3375225),(1636,1121527164602982497),(1637,1121526065091354820),(1638,118211795796118),(1639,7859128219301800099880),(1640,1121523316177813639),(1641,1044962121573073092),(1642,4686022493257306194000),(1643,120960709206212),(1644,125908847075538),(1645,9445872502353392214173),(1646,202324166164528),(1647,9445872506202488479932),(1648,8449437547608159789189),(1649,118211795796103),(1650,1603340847884836900),(1651,563003285842878486),(1652,572025880273862718),(1653,2924665),(1654,16040706225),(1655,8120868931),(1656,1126026915805282482),(1657,20736843798),(1658,120960574963845),(1659,7268863942938726662278),(1660,12987079838376353505309),(1662,120960574529669),(1663,563016480653590596),(1664,572025877857550365),(1665,544983389372465174),(1666,175933807181974),(1667,544759511306622050728527675525),(1668,1013430876867518624),(1670,1603336997177827369),(1671,8301863581822666064020),(1672,828755250437603476),(1674,125908377288852),(1675,1044962121572974728),(1676,9335178530960543547549),(1677,1062977070777933988),(1678,16711491737),(1679,7859141737249454194841),(1680,4686036004055785652309),(1681,9445746397715132317841),(1682,2924853),(1683,118211594543254),(1684,17181909223),(1685,1873523836016951304),(1686,117112082899092),(1687,3726683693039764258852),(1688,175926021529617),(1689,1724939137335443526),(1690,140754200355045),(1691,66524010659876),(1692,122060220809351),(1693,122060220833927),(1694,118211594215559),(1695,71335183677961894102401192),(1696,22817710147),(1697,7449927747),(1698,139102651064525),(1699,1139527817807241369),(1700,1139528917520195737),(1701,1044962120297414791),(1703,125908847075476),(1704,1031445275242569881),(1705,120960574455955),(1706,125908376821907),(1707,127008962322565),(1708,702630817612669013),(1709,1153060608667254995),(1710,936857587298803845),(1711,17181909161),(1712,138554371571901),(1713,968375085223190663),(1714,202317522141225),(1715,8120885315),(1716,127008022667411),(1717,4685968444013859700798),(1718,990910129816969369),(1719,1004416529646256264),(1720,7933032305682778628231),(1721,97867676172351),(1722,1585320401323089951),(1723,990910129817165977),(1724,125908847091925),(1725,127008962560169),(1726,828760199112368275),(1727,828750302635278471),(1728,101165808427143),(1729,4686036005155297280092),(1730,981897982156111924),(1731,959366236768223379),(1732,123709689569415),(1733,122060220711065),(1734,123709354033357),(1735,1468229559052197894),(1736,140754200363177),(1737,572023678968258585),(1738,1067480668794552456),(1739,69825498357791),(1740,16711590057),(1741,8560320698774741164228),(1742,10134429721),(1743,98965710602289),(1744,202317387915312),(1745,8120377352),(1746,17181909145),(1747,16712007849),(1748,136345281011742),(1749,1153045214430617760),(1750,21475876895),(1751,945892588104301574292467490895),(1752,626467786025566774630070681732),(1753,1126026365982359730),(1754,1153045214430232721),(1756,16040730801),(1757,1324083581899038729),(1758,12617996332616565071891),(1759,968358042658701438),(1760,14362091615),(1761,9150287690829337993309),(1762,1711563579859968036),(1763,202315508604967),(1764,15385971725539402489897),(1765,4686035992509906411545),(1766,4686022490508124471376),(1767,122060220457095),(1769,127008694296791),(1770,1720444884026613847),(1771,115465033918161135172050969),(1772,12617982821817683009561),(1773,30830486412040401280090116),(1774,2576128491667288936085707345477676),(1775,25568985136),(1776,20670013493),(1777,1013429776952729733),(1778,1022438075987951764),(1779,193520556818509),(1780,8560118009301034016903),(1781,9150292209824074612856),(1782,1540314091997552722),(1783,19948751844240868136501252),(1784,12876304794493026664514),(1785,130857387729111),(1786,16711999641),(1787,130857387729065),(1788,8781695141206178603159),(1789,32038674249289998237229062),(1790,436899197473169490),(1791,14093884489946423287870),(1792,1008926177124515936),(1793,2150190460839210870385628521054212),(1794,14899929235),(1795,1387164214124494889),(1796,959382183109771397),(1797,1153060608667254963),(1798,1116962534630088791),(1799,99517547618454),(1800,122060220833945),(1801,1711537195272085596),(1802,1697926886695206991),(1803,423386199433142297),(1804,1116958684124225559),(1805,119687567288493311217205314),(1806,1031423832416788613),(1807,120960574496901),(1808,990909029970133125),(1809,12618144951404268347417),(1810,1071983720075411625),(1811,124828379849043371237236818),(1812,828750302635253896),(1813,66526963793937),(1814,1720444885033345086),(1815,137454121795765),(1816,9335065932723052249140),(1817,7859141725702904152197),(1818,492749102924242514252317917318),(1819,1139534415213011140),(1820,120960709206149),(1821,1139534415213011077),(1822,999917327125627030),(1823,123323420585954960468557890),(1824,1044949476048052369),(1825,2150190453584401461496005454520324),(1826,97867675459607),(1827,1711436585126027349),(1828,2251609940426824538008949281472556),(1829,208915733127276),(1830,7859159753297432559769),(1831,262470492037476332793191866414),(1832,1603338098971090980),(1833,229256563998821),(1834,197370861035621),(1835,123323420671528301392281666),(1836,15089828501747556081668),(1837,119988322751631005075972102),(1838,2150175605558518084890695901233196),(1839,66526292205593),(1840,1720444885033345118),(1841,1387213151184011317),(1842,7464233775313633912863685140152348),(1843,262463237929012188374643032068),(1844,1697925787183595597),(1845,1819524075560099884),(1846,115465624213971494951764030),(1847,29059178527),(1848,25301082143),(1849,69827108790289),(1850,837767398904086678),(1851,93091199117336788429250566),(1853,8120680489),(1854,1612356293946564646),(1855,1860056472005361702),(1856,1612345298024652847),(1857,6789194545579405934629),(1859,1116976278525370391),(1860,17614319690372888063741565640026431525),(1861,1261055727171215367),(1862,202316515500080),(1863,1540340480276619346),(1864,1657381293090275375),(1865,8560325195776425787526),(1866,10920688686960572833809),(1867,69275071225879),(1868,3689691126247949647876),(1869,238047019171848),(1870,14906410433264178569257),(1871,2150158273491163044391430960373764),(1872,1878047777414750213),(1873,169331569106985),(1874,25502392427),(1875,810714459219066905),(1876,169331569106989),(1877,9150598490336890830968),(1878,1720444884831682607),(1879,9297848144166145523836),(1880,139100368904345),(1881,12618960106785448828950),(1882,24696938537),(1883,5756068766866458976280),(1884,1013398437112299536),(1885,1139510219982995480),(1886,202317387915335),(1887,169328347815977),(1888,1720444882952634415),(1889,262473514278206863475046973444),(1890,20669964307),(1891,119688268305299409180672066),(1892,14611262516536061296671),(1893,1711436585126035507),(1894,8276134274198908866357629110730800),(1895,59485184138905807599756631675460984836),(1896,12752191651),(1897,9297848146915528573052),(1898,1134991228871409788),(1899,1044936280432255139),(1900,1044961022799421573),(1901,1135026966690889852),(1902,1135030815786934396),(1903,123709689569406),(1904,1035947774888738918),(1905,7139670654000441053934441030262788),(1906,101167217795220),(1907,233653603762224),(1908,1040432681140428950),(1909,9445872513898734297293),(1910,1116962534630105141),(1911,14020912673430140526628),(1912,7342632901535245418628),(1913,436896998315253785),(1914,1008872843427635225),(1915,2535563671855448907461402672087084),(1916,1134975283939172377),(1917,153937466613785),(1918,193520556802065),(1919,1616862092127354942),(1920,125906699329705),(1921,1040457420353380502),(1922,136347898273877),(1923,13577299089739208851493),(1924,572004987136368665),(1926,8264825961990670966869),(1927,136347495702581),(1928,1720444883556876319),(1930,3726625153942196477988),(1931,6641399871522575122457),(1932,60479649857553),(1933,1261144243159359513),(1934,115463779539555325151977508),(1935,8412399899737007513685),(1936,6198678013753545785369),(1937,756652571858632729),(1938,7748194942240954539450896461873196),(1940,2793513),(1941,1026890540740517941),(1942,2028456387624701928668231591206935),(1943,125352781717545),(1944,1072088112990568039537403305990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753145,get4 s2753145 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753145 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78c38d86fb09ed 0x12a425184ed1cca 0x39ac55944ed8bb6 0x2a441ae83c50aaa) (w 0x186436186e512e6 0x3964272856f0d96 0x1b4c21480ef01d2 0xf6457889d309da)) (q (w 0x93444588470bb6 0x97411a435d8302 0x8d6331867f04e6 0x23ac71388b51bb9) (w 0x6a40d38555046a 0x1c14548830d0616 0x2224272856f12ee 0xd743c88df50552))) (q (q (w 0x211c445824d0302 0x4ec797867b110e 0x224a11ac60107b2 0x1ed21aecf290c82) (w 0xbfc558877d1bea 0xbfe21587a90f66 0xd7417f89b9110d 0x1c9430083d9046a)) (q (w 0x15bc78c8c9a846b 0x1e146fa82a91036 0x1e9420386ef1e46 0x8d441288170856) (w 0x1a4a11ac7250c02 0x243c17a82f9134e 0x282a17fc0ef01d2 0x3a432386ed17c6)))) (q (q (q (w 0x2a2c367891501de 0x25721aec3d907e6 0xc943cf44298bae 0x13de54b823489db) (w 0xbfe1ec82ff143d 0x190630089f11125 0x13b233dc54f0b1d 0x190611a84f70c82)) (q (w 0x1b0e2b1848b0bdd 0xf6417d8a3d1a81 0x1b4e12682fe8d97 0x1e52372cd970efd) (w 0x1c962b6856f1992 0x3b9a372c3250dc9 0x1b4c372490f8ade 0xb6c72e46d389d6))) (q (q (w 0x1a4c37682ef0992 0xbfc424823b048e 0x37f422680ef01d2 0x13ac1ec8c6b0296) (w 0xbfe40e86cb0932 0x1b4c17f83250f09 0x1b2e16f876085ff 0x3c32369c6771c7d)) (q (w 0xde438846e5864a 0x180417f86e492bb 0x8d611a864109ee 0x36943c342ff907a) (w 0x31dc3e244f79e2e 0xbfa372c8630c83 0x20f217fc23509ee 0x272c57244f79e2e))))) (q (q (q (q (w 0x93427b86e512df 0xbfc41e8601105e 0x20a211ac235101a 0x56c27042ff8712) (w 0x17c421485f489ef 0xbfc2f744298596 0x1b966ea895085ff 0x25ce5f989471735)) (q (w 0x3922465c8cb1461 0x2241cc4a0b8ae2 0x158c18a848b079e 0x28f611a88b8879f) (w 0x2892545c179127d 0x2ac617681838306 0x1f642568af185c2 0x20e44108a3d049a))) (q (q (w 0x10ec1f64a3d846a 0x99c50682c50172 0x2361cb808c8173 0x256a133c2611c39) (w 0xa7c77442c5854a 0x256e1528de88877 0x37625bac2fd16e9 0xbec6ed4c9b87be)) (q (w 0x294e03b8a529987 0x27fa51bc45d146d 0xa7c42249ff85f2 0x313e29f8c4e908b) (w 0x380a3ebc53f0fad 0x15045054cfb85f6 0x342e1ef8dfc9417 0x3992689c2f91d99)))) (q (q (q (w 0x82c2b44d419736 0x17cc2d6840309fe 0xa2424482830b4e 0x257a27fc2d101b2) (w 0x3b465a45a799b6 0x32d65cd8d1292bf 0x8d466dc2a315c9 0x35363008d289a27)) (q (w 0x19143f1869912c1 0x286c50a810f0dc6 0x114463787bd1cb2 0x224c005849706ba) (w 0x22cc43082a304da 0x2e1ec824d13a6 0x3aec2288dc118d5 0xf64203889f0016))) (q (q (w 0xa8c64b8893104a 0xd764f8879e8017 0x325c449800b064a 0x344c11a82a31152) (w 0x3ac42158a6c8017 0xb5c39887d293a7 0x3bcc0a580e51502 0x274c3ca49f18932)) (q (w 0x2b741a949d38546 0xeec318830900ce 0x35944bf83f50eb6 0x1df436287191e32) (w 0xf642158e270ade 0x29b624c82610546 0xc241dd8b651319 0x1d741fa8d6500f6)))))) (q (q (q (q (q (w 0x389c78c86c50e32 0x12641ec842b0ade 0x389c3758cf88ebb 0x29b4758875d0f66) (w 0x126415183d913a6 0x263619287948ebb 0x19c04a8ac50289 0x11dc31887990fc6)) (q (w 0xeec168897f079e 0x16346b2877d0a9e 0x1bac38c875b19f2 0x9343928e271e32) (w 0xc94151849907b2 0x2564f8875d131a 0x1f3a0a2cc971111 0x51464b824d166e))) (q (q (w 0x8d41518d13012a 0x10ac40b40958016 0x3c843c2842d16ee 0x2c11a826d012a) (w 0x2560b989f88017 0x16420a2ce8f0a3d 0x22cc054423592ba 0xd761ae88928153)) (q (w 0x2a61ae80a90b8d 0x2c05486011abd 0xfd403e89968153 0xf0c19389150eea) (w 0x373444687510776 0xf642a288a117e6 0x39417586610932 0x1f3c29d84990296)))) (q (q (q (w 0x18046c8414b9e12 0x52e29d82a70296 0x52c68e87970cc1 0x227a005c0a90016) (w 0x12b478840a98a6a 0xd761c685ee8297 0x2c45585a11479 0x15d42b78cc28857)) (q (w 0x103c5a186da885b 0xc34216447787b2 0x234c48a840d07ea 0x1a4434980f301e2) (w 0x93459582f308ee 0x22e417083d91042 0x2c3ec88ab0b42 0x139c295814481e3))) (q (q (w 0x15bc34888a511a6 0x93459582f30ada 0x3c444d88451042 0x22e417083d90bb6) (w 0x12b4005842b0fb2 0x2e00588b90fb2 0x3c61e683c70025 0x1a4c47589671e39)) (q (w 0x60c17740f38d22 0x60e4af87d8828b 0x2382215c0ed1691 0x8ec33b442d9cfa) (w 0x39421d4477848e 0x2e001800a8b43 0xc0a2e3cd930fa1 0xb5c2ff45ef8676))))) (q (q (q (q (w 0x14942d5856d053a 0x103c19380e50a46 0x126446988eb140a 0x27e45d781f48c63) (w 0x1436116850c8e4b 0x1d761778e45021d 0x5323cccbb10289 0x21163ec8efb01da)) (q (w 0x25fe0c0896704ed 0x2bf20a6c14d021d 0x2e4c31f86db12ce 0x37043ee8efb01da) (w 0x2636203889f0302 0x9ca079c0f305e5 0x265e12e80e919e6 0x186473589851d7d))) (q (q (w 0x17424c899701e6 0x3a40a640f380be 0x39ac558414d87c2 0x17c079817b0c32) (w 0x12640a6824d00ba 0x1a644f487d081e7 0x4524c2c24d0c8a 0x212c44b898501e6)) (q (w 0x1f0a4c2c98d1372 0x2334087498d85c2 0x274e0778043119b 0x3aa413b818902cd) (w 0x161c12386e493e3 0x379c26482f5077a 0x259c47589230d26 0xb7c4f8867f0d0e)))) (q (q (q (w 0x203c4e9814505b6 0x101c3778825103a 0x274e213840c8dcb 0x28f6355867d1b1e) (w 0x28f421380ef081d 0x39ac0a24a3d8cfa 0x13241de8a3d14db 0x1bdc75484c51bce)) (q (w 0x18f4323896711a6 0x1bbc37281150c7e 0x203c40e8819104a 0x1b962858407130a) (w 0x226a4c2c9671b91 0x330c4e94a3d9372 0x132472c83bd171a 0x234c3338923181a))) (q (q (w 0x1a4434a869901de 0x53417a8a1f0de6 0x209c126883d0932 0x1b9440688351062) (w 0x353444346e58a16 0x166475649d39136 0x274e4dc89d2958b 0x205c56ec6010b7d)) (q (w 0x2b744174afd9042 0x1b9457e89d31072 0x274e2978a3c8dcb 0x274e4e9852f1041) (w 0x1b944e9852f1071 0x1e1c4f387848dcb 0xcc64746e58dca 0x14046d8820b0bd2))))))) (q (q (q (q (q (q (w 0x17a618c89e10b7e 0x274e0058ad3143d 0x1bdc75f8dd50da5 0x18f4323896711d6) (w 0x45416d82df0c7e 0x3ce24c80f31656 0x139c2f4824d13a5 0x93407946d38a52)) (q (w 0x1b4e36986e481e7 0x175c50683e50f15 0x5ac28f81f50666 0x27841058a07100a) (w 0x14ac27383190a02 0x15b407988b893a7 0x21c442c88ab13a6 0xcc65040f38016))) (q (q (w 0x14ac18c89e11b62 0x21c4079888f09ce 0x3ce37286d30016 0x1b4e239848517e1) (w 0x204c4e9c5290bd1 0x139c00580f31042 0x274c41540f38dca 0x139c00580f31072)) (q (w 0x274c3c640f38dca 0x1b9427380f30f36 0x2c2426440f38016 0x3141f389628dcb) (w 0x22fe45f810e93a7 0x279e24d80ed0992 0x1012319c6330ce9 0xc8c0e78a0d8066)))) (q (q (q (w 0x2c2600587ca95fb 0x189c39d81c304ed 0x35d20e1c5b70e72 0x18745c64b439246) (w 0x4540e187c49693 0x397c2db87390c8e 0x3cc72f87c301e6 0x2d965cb87848387)) (q (w 0x2652079c0f30386 0x6944d241c385be 0x10441d18cc2934b 0x139c29589e0975f) (w 0x33e61268b6298df 0x12b46544d138efe 0x363e3bf8ca9943a 0x18f44b388d31d65))) (q (q (w 0x1fe26c8c10f0c7e 0x369a3fcc1b3054e 0x7943464da78a62 0x11cc242878a83cb) (w 0x9c42cf88448d1b 0x36de11181f4908b 0x3cc6d38bdf1089 0x3c6c52887f8908b)) (q (w 0x3cc42286870c8a 0x1fe46d3888e8ff3 0x369c41c47f981e6 0x27c23fcc0f30ff2) (w 0x18042e048458476 0x1a646d688b88b83 0x17043ec8efb0c8a 0x372617081448b83))))) (q (q (q (q (w 0x9a448e8cf50bdd 0x1fe248ec5ab0b5a 0x32122e0c0f30b82 0x5e417a81150462) (w 0x189c34d81b304ee 0x1fe62db87390c8e 0x3a9a642c2471cd5 0x6540e747f98ff2)) (q (w 0x1fe42e04dd189ce 0x237c55145c181e6 0x17e416b856d0a4a 0x12643188597118e) (w 0x37da2fcc8eb11a6 0x1a6c3ae450d8a1a 0x321417a46318c8e 0x14cc079475d85de))) (q (q (w 0x9427a45c18b82 0x23ac4698d8e8ff3 0x1e7c2e085b30e5a 0xd2414e48df8b82) (w 0x6cc3c18533123a 0x17043c6847b01e6 0x237e46f80e50016 0x1cb40d985330bf1)) (q (w 0x237c3c8879f0b6e 0xa522fcc5c101e6 0x15b416b85270b56 0x104c34788c7064e) (w 0x237e46988eb081e 0x17042fc8da70f35 0x31439340f381e6 0x17e6062885a8b83)))) (q (q (q (w 0x149a48ec9db04ed 0x74180457f8afe 0xc8c18f83710032 0xbec17e840c863f) (w 0x2a8e25688de93b7 0x44a316c62d1071 0x28125bcc24d16f2 0xbd2502c2fb05fa)) (q (w 0x2e5c4124c859d3a 0x37661ef840e9b1f 0x21443bf4ddb8946 0x3afc3658ab09bd3) (w 0x32a665487c88d97 0x267c07280fd1356 0x234c475827104b2 0x16dc39c872d0c4e))) (q (q (w 0x1a0414d4df7854a 0xa946fb8801133e 0x2ad460a46818366 0xbbc12682d70d6e) (w 0x189c13882590e76 0x3042db87390d36 0x2bdc206499f81a2 0x259c70686ca956b)) (q (w 0xec12682f50d26 0x22ac45c885b1042 0x1a04084811f133e 0xbaa340c0c101a2) (w 0x6e468242eb854a 0x1a0634080f28d97 0x22e43ec8aa30d21 0x39416b884d05de)))))) (q (q (q (q (q (w 0x6cc1528299052a 0x1b8c42887c8933f 0x93412887629547 0x30560af873b15ef) (w 0x1b8a682c8510f9d 0x387c47588d31952 0x2a8a654c0e501fa 0x1a6c1f385ad0d96)) (q (w 0x482365c5b70e72 0x267c365802f182a 0x3cc2db872d1952 0xf9c2d68ca108f6) (w 0xee402c402f96b2 0x6e429380190d97 0xcec189806b01fa 0xf9401788050e86))) (q (q (w 0x1a045ac8ca10b52 0x3414449402f81e6 0x149a017c02f111e 0x17fa340c3410d96) (w 0x1c82365c8c7156a 0x1f124cfc0c101a2 0xbac406824d16c6 0xbc0798839107a)) (q (w 0xf5c2568b0685d7 0x2cf467a87c50b6e 0x20e423d82eb01ca 0x3cc017883d105e) (w 0xbae5d58eb8805f 0x27560e689d504ed 0xbe0798df5005d 0x2a8e43888510f95)))) (q (q (q (w 0x2ad6005802f10ea 0x325a495c92b1c0d 0xbc4338ab5139a 0xbe07981090016) (w 0x273623983e507f9 0x6418280dd0805 0xc7c1b8801d0026 0x234c4714ab58ac6)) (q (w 0x29c408a4b078c7a 0x3056692827694e3 0x330465080371a3d 0x32a606982610542) (w 0x372660c3c709b1 0x16941a74d25815a 0x239e23d88e69bef 0x27262ea89c91399))) (q (q (w 0x337c2f884f91bed 0x356c1a744f988f6 0x2ad623d831f156a 0x646adc3710609) (w 0x274c36885a50d86 0x11ec18f8ab5069e 0x13e627c8adc8d87 0x60412780611a55)) (q (w 0x115426546d192fe 0x8ce11982f2956b 0xffc09083e71965 0x6fc6724d2b9c3e) (w 0x8ce16f82329bef 0x1cb44758a1d0f89 0x15bc6fb4dfd8b76 0x267439786fb167e))))) (q (q (q (q (w 0x37de39a871f0e5a 0x380e17a824d1049 0x161c706cdd50cf9 0x379c6d782f50eba) (w 0x248c39c869b0992 0x2fcc4698a050e6e 0x16ec39688eb0932 0x165c71345879b1e)) (q (w 0xf5c6f64e1d957a 0x38fe19a83569bdb 0x2f1471384090d1d 0x23ac4ce88d30ade) (w 0x2ad61df8ab48813 0x34aa234cdf108d1 0x3962695c3ff1bda 0xca447e4e2780be))) (q (q (w 0x36bc2644e458ae2 0x1cb46d7c8eb11a6 0x22ca724c7371246 0x5646954e6597e6) (w 0x39e611f82f49a57 0x1012742c52b06b5 0x16a42834e8f819a 0x124422284c49d3b)) (q (w 0x13142228b8c9d67 0x15bc6ea4eb98992 0x3b3606086e29d77 0x2f7431b807f1d05) (w 0x91c4a88969112e 0x8c410a82d9077a 0x47c0de873b05de 0x1bec39c869b0212)))) (q (q (q (w 0x16ec396899d0e5e 0xffc6f681248c6f 0x3acc31b496980fe 0x248c26485871bce) (w 0x49231bc5bb0e6e 0x1dd26f6c4050fce 0x1dd63ff87b71a56 0xf7c20780e50fbd)) (q (w 0x42408f877508d2 0x2fbc3da4469887e 0x25043d9826d0972 0xff417983090b12) (w 0xb1407e8a3305ae 0x33400f87a3124e 0xf0c23480d10182 0x1ce434d81bd077a))) (q (q (w 0x1cb4469872f0df6 0x131421f8de70992 0x11a62dd87371246 0x9c412d87d512a1) (w 0x1cec1778215048e 0x189c34d8109023e 0x1f1225cc5bb0e72 0x12e40a8896901a6)) (q (w 0x11a47598637077a 0x13242628de7087e 0x161c0de800b0bb6 0x1cdc491872d11a6) (w 0x14e41ad44698b76 0xeec25cc31900fe 0x11a439b89230992 0x281a234c5870b76)))))))) (q (q (q (q (q (q (q (w 0x37844a845898b52 0x101c6e084688c6f 0x14e418c835488d3 0x1d742b78e0c8eeb) (w 0x248c6f3879f1c92 0x1cdc3ca869b11d6 0x16ec07987390e5a 0x11a43cb811f04da)) (q (w 0x77e29c81de8f47 0x77c3c98409198d 0x15bc78c875b00fa 0x237c6634409853e) (w 0x1e5421d81b301ca 0x1e1c14f879f0812 0x27b423485870f46 0x23ac70e440988d2))) (q (q (w 0x1f44422873a88d3 0x189c3af807d0eea 0xc9c1dd85bb0e72 0x3b40778bab0b0e) (w 0x234c4ed88fb0812 0x1cdc49184c917ee 0x16ec39687390c4e 0x2fdc07687d50812)) (q (w 0x1d7e2048ea70812 0x62608a81890ff1 0xa6a099c1330ebd 0x213416b8981012a) (w 0x181c2f84095853e 0x2954628818d0c76 0x12fc2d8829f012a 0x13145fb843f01ca)))) (q (q (q (w 0x161c2dd87371246 0x278204ac1330812 0x370404a41338a72 0x11a43964095880e) (w 0xc642f783568813 0x161e6e8807f1aaa 0x2ef22f7cc6f02e2 0xeb41a280190b12)) (q (w 0x1fc25c89cd06ae 0x4c18245898632 0x1e8e56085b68ebf 0x195c54688530c2d) (w 0x96c12e80ef0316 0x43c48e8277042a 0x1a6c39d82ef04e2 0x16dc39c86270c8e))) (q (q (w 0x62c52581148317 0x16dc39c86270c8e 0x17bc0c980f28317 0x3a4087465798de) (w 0xbd416d8c250c32 0x1ce4323869b109a 0x57c26d47df8b76 0x211606884c28ff3)) (q (w 0x23ac412814b0f85 0xf12429c5b50e5a 0x19e473586c112ae 0x16442aa85530cfa) (w 0x167474048fb8b1a 0x93413882ed1cee 0x1cb434d8627133a 0x214a493c5b50e72))))) (q (q (q (q (w 0x13c1a84853972e 0x193c3cf494186b6 0x214c5cb881a8c9f 0x224c0a587ce90a7) (w 0x2542d9872d11d6 0x387c766874292d3 0xb5c405847b058a 0x16d439c869b05de)) (q (w 0x26063cf896910a6 0x36024edc8eb0295 0x37b406087c905d6 0xa9403f8e1f0f82) (w 0x11ec2d9872d13b6 0x23ac0a5877e85d7 0x2cfa4edc5b30e5a 0xcac6fd87d7048e))) (q (q (w 0x2f147228b311baa 0x1cd44ce88eb0e3e 0xb7c16d856f0e5a 0x260417589da93c3) (w 0x36f2175c96910a6 0x25477a43e187c2 0xbac72f87dc92d3 0x276e0ae89e29303)) (q (w 0x364c0de87d513c1 0x16ec396899d0ed2 0x23ec5f0890493c3 0x2cc460e832b0a8a) (w 0x39145e288e11baa 0x6f404a89e10ade 0x1da439a871f11d6 0x23ee2dd872d133a)))) (q (q (q (w 0x2416077832b1571 0x26046c988fb0fa1 0x163247dc85305d6 0x10242d949e1848e) (w 0x19e42ad8b3e8813 0x6ac6fd865b048e 0x33642d481328357 0x97c59f455b8326)) (q (w 0x1674138425f848e 0x15bc6f081ab0a26 0x8ec11a893c8cb7 0x14e41a841e183c2) (w 0x196c5e483bb0632 0x2ae4193832903c2 0x1cd438f899d0c4e 0x241439c81bd09d6))) (q (q (w 0x1cb4475856f1baa 0x2fcc32d42358b76 0x3754194840b03c2 0xb7c0d541e18ade) (w 0x150c28788e10952 0x145c28885950b36 0x375411a8de103c2 0x26043b4856f120a)) (q (w 0x23ec27581bd0bb6 0x267439c862710a6 0x1cd438f872d11d6 0x1f120d5c2eb0b76) (w 0x25a423d8efb0ab6 0x6ac2dd87390c8e 0x6ae175885311f6 0x21443e941e19152)))))) (q (q (q (q (q (w 0x3a520d5c1ab03c2 0xf9409c41e1849e 0x25444942358806 0xba175c0951a0a) (w 0x2e72017c1ab012a 0xba04ac5a90a66 0xa1a205c2eb1952 0x17ca287c5f316fa)) (q (w 0x3bec3ee455b871e 0x17c3ef465b8c8e 0x1ce43238e8b022a 0x196c3e18eb50b76) (w 0x1cd4323871f1df6 0x102c5b285bb0e72 0x1684087440b9ace 0x16862dd87390c8e))) (q (q (w 0x1d0c38a82ab1dc9 0x32841f380950636 0x9f40ec409596b2 0x14941e38ced0bb2) (w 0xcec0da806d06b2 0x34c06380db0e2a 0x102c2d08533012a 0x25617581ab005e)) (q (w 0xaae0cd83230a0d 0xc146c4833b06a1 0x323c66c89cd018e 0xbc0cd82eb08f6) (w 0x5c428086570aca 0x139c63783190a56 0x3392017c1ab012a 0x2ec445c40959196)))) (q (q (q (w 0xbd44948e068357 0x102e4d08cbe85d7 0x16b468c838f0a1d 0xb445dd84050b4a) (w 0x1f0a287c48901b2 0x168641285659b2e 0x148a2ecc101125d 0x163232bc3370a66)) (q (w 0x196e4c2871b049a 0x2c923efc9650b69 0x23542ef485381b6 0x1aca465c5b70e5e) (w 0x23ee00c8013003a 0x1f52482c3e30835 0xb843ea49298942 0x1cb447585fb12cb))) (q (q (w 0x25a62a085450b6e 0x2e6c126853b1039 0xb5c24785fe9303 0x10824d0c29b1c7a) (w 0x238424788a10a32 0x25942a085450bfe 0x260438c88eb1342 0xaa40808541138e)) (q (w 0x14644b488aa8a33 0x23ac17085fa8a33 0x15042a285b30e5a 0x225c32d883492cb) (w 0x29e454b8b71103a 0x1f544b288ab0c02 0x196e45985410a7e 0xcc47028c5f0d65))))) (q (q (q (q (w 0xb84674496598ca 0x260645785410faa 0x225c40e8c570bbd 0x14bc29a853b1142) (w 0x151429f83c712ca 0x22bc4c088ab0a82 0x196e43e88b30cb6 0x14fc4b2c2e11455)) (q (w 0x22cc3ea88af0a8a 0x11bc23f88fa8a8b 0x25a64b488b29303 0x16941f48eeb11f5) (w 0x23ec1a6841a91f7 0x22ac30084d90b7e 0x196c2a2898112d2 0x934595434d90fa))) (q (q (w 0x39bc3ac454585c2 0x150417085ff0cb7 0x22cc1a6848f0faa 0x23ee4948e64869b) (w 0x23ea4c0c24d18ed 0x225c2a088fd1586 0xcdc450832715ae 0x28ce1268ae091f7)) (q (w 0x14fc47d82a7103a 0x228419385430a82 0x2a1409e4541866e 0x191c1eb83e310da) (w 0x248c3a889150eb2 0x294420f45438eae 0x2fcc3ac86470a86 0x25a445585411252)))) (q (q (q (w 0x14643cb834d1116 0x147a1a6c87d1166 0x153c2ef45198a5e 0x101442283fc8a83) (w 0xbae12682ea8a87 0xa723cbcbd50d25 0x166c20648458202 0x1f2a1cfcc87073e)) (q (w 0x23b45e948fb8936 0x1632494c5db16c2 0x50c09b49698aa2 0x2ce2f880b30572) (w 0x11bc2ea8cd905fd 0x50e438813787ca 0xbfa2f8ca830b1d 0xda44144a51952e))) (q (q (w 0x2cc20e48298baa 0x13742ea83e9087a 0x58426e40b388de 0x1db20b0c4d907a6) (w 0x13641e98bab0166 0x220221ec00b08de 0x13642ea8a510166 0x2ce237843d0016)) (q (w 0x2a5c0a18bab0ed5 0xf4c09b85d505fe 0x2ce059846f09b2 0x4de2cf825d1091) (w 0xa72043c633010d 0x2c416414380ae 0x2c35d42ff9056 0xcc420d443d805e))))))) (q (q (q (q (q (q (w 0x38ec06e8b588c67 0x12dc660484987c6 0x2a0e37d8bee94a3 0x82628182091a7d) (w 0x18ca542cb6d1c0d 0x317c1824633896e 0x18cc6328e05151b 0x2ae625b83c70662)) (q (w 0x21ba560c4b71925 0x106a592c87f0016 0x2db62828b658b52 0x38da5becca30e69) (w 0x6400e83710602 0xdc61e88de310de 0x2ca437c4b71a45 0x15d42ff4b9d896a))) (q (q (w 0x40c1804bbb893a 0x181c2fa4be1820a 0x139c294851e97df 0x1c240df84f298a3) (w 0x2abc3a887530df6 0x15442728e610ade 0x1004219848c837f 0x11e41fe4433880a)) (q (w 0xae416a4c8f863e 0xfc0128b748573 0x43c08a83f907e6 0x10e021851487f3) (w 0x1065fd81130082 0x106a089c5ad0835 0x299a5fdc303060a 0x246e48d874519d6)))) (q (q (q (w 0x5d42dd86310e71 0x1c4c2b0463182e6 0xefc5c745618cee 0x9345ae87ca8e27) (w 0x2bfc49487ca94cf 0xaa45bb887310ea 0x204c2a88c56971f 0x14d468e886917a6)) (q (w 0x2ab45c7886b161e 0x2e3e5bb887310ea 0x200c6e784d50a95 0x21940808b4d0532) (w 0x9841548b71171e 0xebc12a808e971f 0x12ec563816506ca 0x358c0d8854b07d2))) (q (q (w 0x32c4018dcf1a7a 0x40414c8b291502 0x4045a682a904c2 0x23e5c782a910ca) (w 0xb843988df510d5 0x1f2c35d81911026 0x21d45a6849901f2 0x9841548285194e)) (q (w 0x2f4e0478b8f10ce 0x1264404853510d1 0x6940dc886b10ea 0x37c3f1829905ae) (w 0x2ab45e980cb1006 0x2e3c43382610552 0x14a4282408f811e 0x12b4575886481bf))))) (q (q (q (q (w 0x2c3c2a287ed091e 0xaa468e881310ea 0x21d22a2c7cb1bea 0x23c41587ed9b2e) (w 0x9344d8408f8f96 0xc9449488749007 0x23c4338b7710e6 0x151408088650f96)) (q (w 0x41e0568106811f 0x5e42cc85410a11 0x219a2a0c27704e2 0x9da2a2c00b005e) (w 0x33642d4860d8c1a 0x17842ef843f0a9e 0x3340b249298632 0x256c6c08125013e))) (q (q (w 0x12e41ab8e9300aa 0xa9429c83190b0e 0x17ac302458780fe 0x5cc0bb852292b7) (w 0x1fc63f8833715d7 0x2e3e416802f05fd 0x7cc0f782a90219 0x2b6a086c783100a)) (q (w 0xb0c25841f3854a 0x12c617087c88587 0x1ae2402c2e10f81 0x9c42cc89290126) (w 0x4400d80d30e4e 0xa8468f4adb802e 0x329445885e297a7 0x2b6c39986b90aa2)))) (q (q (q (w 0x1cbc31386fb11aa 0xc2da86bb0e72 0x6c21e880702e2 0x4343c180170022) (w 0x7cc0b786b68e67 0x1ba40ba8173108a 0x1ccc00b801b0022 0xfca086c783021a)) (q (w 0x5c42b3416f9916 0x7a4281856b02ee 0x31da0bac17702e2 0x308c19641f38ade) (w 0x1cce3ff87e90acf 0x1e0e2898c830a21 0x432352c6a5061d 0x6c008885b0c62))) (q (q (w 0x14d40ba48b1802e 0x3b5c03e825682eb 0x27bc45841db83b6 0x2b6e1268c1284af) (w 0x5cc0b881e903b5 0x76e29d82a703de 0x7a629780f30fe1 0x1fa45b981db0fc1)) (q (w 0x5d435c88070ffe 0x5c008801b1162 0x76403e872883b7 0x4400d823104a2) (w 0x14ec0b98171002e 0x1fa6458824d0fc2 0x22c4297825703d1 0x12439941e98212)))))) (q (q (q (q (q (w 0x16442888513077e 0x23842b785951bfe 0x1bd44058b8b1776 0x23ac4ce81db03d2) (w 0xbcc34b871f0d22 0x5c008801b0fd2 0x76c402880a83b7 0x11f406e41db821a)) (q (w 0x14a434f8ac883d3 0x1a7e40282ec84af 0x93404988f712d1 0x172c57585310d6e) (w 0x18044058549100e 0x6c0ed87f303de 0x34a42b680170022 0x5dc0f782570d72))) (q (q (w 0x5c008801b02e6 0x7bc297852083df 0x16320bbc17702e6 0x15442b785cb1206) (w 0x93410887e083df 0xa8c40581ef0462 0x5dc37a817302e2 0x201c00b80110036)) (q (w 0x23ac16b8c1c82e3 0x1cfc1538ed11bf6 0x24c10982470092 0x172c49d81ef11fa) (w 0x1bd43ff8e550ade 0x6c3d587e102ee 0x1c9c40580170022 0x4400d880702e2)))) (q (q (q (w 0x5d43fb4171802e 0x1a4c34f417182e2 0x93413b89671016 0x6c35c87270302) (w 0x1f820bac0170022 0x1fcc64b8175054e 0x180454b817103b6 0x2dc40b881db0fe6)) (q (w 0x76c3f981710c02 0x5c4318885a82e3 0x4400d8017021a 0x5e2a8891a8023) (w 0x43622e8c8b1665 0x17820b8c5270de9 0x155c2ee4175888e 0x12fc25d8bfa82ef))) (q (q (w 0x76e008836b06de 0x2cac2b6856f02e1 0x357c14786b7049a 0xb841838c970c02) (w 0x123c20f86e30f92 0x4418183050836 0x1bd42b6851882e3 0xc1c12689b11656)) (q (w 0x1ada108c0110606 0x5c436e821114f2 0x76c700841b091e 0xc0c1b787c905c2) (w 0x44182836706d6 0x15b471241718dc6 0xc1c65b85ff0dea 0x1adc48080110606))))) (q (q (q (q (w 0x2fea0edc995049a 0x76a108c011091e 0x216c37182110962 0x8a42c1417182e2) (w 0x396a0edc5230a3e 0x97412d824300ba 0x6047038a190392 0x29a435387828393)) (q (w 0x1aec46e89288423 0x1ae42a889848487 0x1cbc31388d50486 0x21fc2da80030e72) (w 0xdbc1b3836b02e2 0x14d44fa42438022 0x12ee1e987288963 0x1b7425887ab0d71))) (q (q (w 0x5c41808307164a 0x441b7836706d6 0x3b2c2ca8a848a63 0x15440c08689148a) (w 0xc1c2ed84b10d72 0xc141fe843f06ce 0x177629880110602 0xc1c12c89cf1b49)) (q (w 0x302429a8db08c63 0x122406e863105d6 0x10041fe85dd0dba 0xc1418083070a62) (w 0xd9c1b581bd04da 0x1b72175c01106de 0xbac42d843d0486 0xd9c1b5817110fe)))) (q (q (q (w 0xff2121c01106de 0x37ba175c3050602 0x368c087804101d2 0x125c4a8453189ca) (w 0x110c11e82490bbb 0x3bf41e085930992 0x110c2ee423d8786 0x31f4264821708a6)) (q (w 0x14c2124c58b0b26 0x232437a84e50312 0x191c18183010776 0x1cb44ce86fb0e72) (w 0x173c11e872900fa 0x1cd438f872f11aa 0x15442dc87371246 0x5c443f843d0dba))) (q (q (w 0xdac1b786b305ee 0x90c35b801106ce 0x164c5aa82488313 0x1bec17b86b30312) (w 0x1cd438f87371246 0x16e439788d50b9e 0x21fc21e86dd0aa2 0xdbc1b3836b02e2)) (q (w 0x61c4d741898022 0x117c505423d945e 0x178c2c581870b9a 0x1c7c67285cf0126) (w 0x1cbc39a86fb11aa 0xbaa124c5b50aa2 0x62470042eb8022 0x441b7836706d6))))))))) (q (q (q (q (q (q (q (q (w 0xd5c03e83d48313 0x62435c43c186a2 0x123406687150a72 0xf0429d885b087a) (w 0x5c443f83030602 0x441b3836b06de 0x62617582430d6e 0x14ec35c824910b5)) (q (w 0xd4c1ab83bb0a72 0x1b7400f80dd00fe 0x10040c4834f08fa 0xc14181830105ee) (w 0xbac12186b704da 0x14e44fa401f8022 0x100403f81e88313 0x1bd429983570782))) (q (q (w 0xc0c18082eb003e 0x441b3836b060a 0x7e12186b704da 0xdbc0b8800310fd) (w 0x1aec008836706d6 0x2d2c394401f803e 0x16c03f807d0e2a 0x7c3c5853b06ae)) (q (w 0xc0c18082430d6e 0x441b3836b06de 0xff433086ba803f 0xab41a883c109ae) (w 0xc1418183010d66 0xdbc29d817110fe 0x1c9c008836706d6 0x62460441e9803e)))) (q (q (q (w 0x10fc2d9872f17aa 0x1b7401e86bb07fa 0xc1c0f4885b087a 0x21fc18283010d66) (w 0xd9c1b5836f02e2 0xd4a01ec01f0022 0x368c02d80610976 0x100438a80d9091a)) (q (w 0xc0c180836f1626 0x1aec35b830506ce 0xf400f87270006 0xdac0b8887f0bb6) (w 0x626008836f06ce 0x7a61de84911d3d 0x1aec182818919b1 0xdbc0b8887f0006))) (q (q (w 0x626008836706d6 0x1ae452285c91c5d 0x16e439788d50312 0x1c9c0088305060e) (w 0x2e1c2a64189803e 0xf418084b10487 0x1c9c15182610b5e 0xc141b3836f003e)) (q (w 0x6243c583070022 0x441b3836b06de 0xa8c12141898bb6 0x176c258801f0e4e) (w 0xdbc01e8301060e 0xc1c717801106ce 0x7c3938011060a 0xc1fe86ba807b))))) (q (q (q (q (w 0x62421f803d10b6 0x5c443f83050602 0x441b3836b06de 0x9844e78b70807b) (w 0x10f4592878b07fa 0xc04183803d0dba 0xdbc0b8887f060a 0x1c9c008836706d6)) (q (w 0x15ac283401f803e 0x6261008b1a807b 0x27d2100c4b51a71 0xb41aa42439b36) (w 0x14041058389033a 0x15d4638424993ea 0xe342ad42ad9d1a 0x34420042eb8b46))) (q (q (w 0x2fc06786e885ef 0xd3e07e8648860f 0xd9e07c80fd0dd1 0xdbe2728e811901) (w 0x741c6c013003d 0x14221e0c3cd1b12 0x227c18c835b175a 0x199c2f1854f0aa2)) (q (w 0x2704349869511aa 0x270221ec825049a 0x10f405484bb8f2e 0x209421f846d1dbe) (w 0x135e48389c0887b 0xccc63045318bc6 0x2354777455b8a5e 0x6044cb45a392ce)))) (q (q (q (w 0x18c647388408bbb 0x192645c8d991079 0x325c45d843d180d 0x1a264ad8404887b) (w 0x10f434484fd0b89 0x81c13d827f04f2 0x22e413d85c31172 0x9e622984ca840f)) (q (w 0x1f8c45c8535163d 0x25544da85c50dc6 0x20f43248207149a 0x380a103c8751172) (w 0x5e413b89670d26 0x10f601b8a0c84ff 0x13f668a83190985 0x9bc324c5990125))) (q (q (w 0x1c0c37f86270e8e 0x1002344c55119ca 0x1ace01b869f8066 0x139469746b987c6) (w 0x81c53c827e8deb 0x371444f42079172 0x35bc210427f9176 0x11b43198a168e07)) (q (w 0x81a38ac3e31b1a 0x306408747298b6e 0x30b4371413d827a 0xcc1f1879f1aaa) (w 0x4f2399c8750fde 0x20f406386e30672 0x1ccc38a889304ee 0x1cdc32386271246)))))) (q (q (q (q (q (w 0xc640bc87290e72 0x21d43f780331af2 0x147c1db841a8067 0xed41db84208e2b) (w 0x1cce0818bca8e53 0x2f92359c3e30d66 0x24bc3cbc8a909ca 0x10643cf8b190612)) (q (w 0xf8c20381790342 0xcc3598825113e 0x21d435c8875040e 0x1a7e1f1869e8f93) (w 0x285c37184b7067d 0x100423c846d018e 0xf8c34f81a107fa 0x12d46c68c448343))) (q (q (w 0x6841f1841d096e 0xcc35987c91126 0x2ed43cb41a190ea 0x1e5a19fc89f0862) (w 0x1492359c89f02f2 0xebc1db835903a2 0x31143598bb50a66 0xc4c1ff833f183e)) (q (w 0xc241f181791016 0x6cc73a41d1806e 0x2bc0d181e703d6 0x107c1a186e30dce) (w 0x74401b83e31016 0xc2444f81790f2e 0x21d410380330342 0x7463cb889e8347)))) (q (q (q (w 0x3946df8bf70f3d 0x68e10380370346 0x1b43718acd0801 0xf8c19b853306ae) (w 0x22ec2a88be6867f 0x9dc09e864e876f 0x1cdc32386271246 0x224c60f85b50e72)) (q (w 0xedc71b89cd177a 0x1a7c19f88a90802 0x227c1f181791016 0x81c01981a10346) (w 0x7e439d403390ea 0x6861f38c62827b 0x21d401785511175 0x68e1038033110a))) (q (q (w 0x19b43458efb05cd 0x71417982b30432 0x1a6c12681791166 0x16dc39c866b0c8e) (w 0x4f41038033110a 0x9dc41e41c5840e 0x227c0e288250326 0x1ce431381790346)) (q (w 0x16642ef82070b6e 0x22ec2db872f11aa 0xcc4428875005e 0x1cec10341a3840e) (w 0x64c13f41c5849a 0x235437d81c5104a 0x34dc41e85b70e5e 0x21d401781790346))))) (q (q (q (q (w 0x68e1038033110a 0x10320e2c2b91b0d 0x19d44a8885f0652 0x22a40fc83830896) (w 0x167c04e85df1602 0x218445982590b32 0x1cb4469872f11aa 0x714371409d8b6e)) (q (w 0x6340c88e4d1356 0x27469b883d04c2 0xa9416287dd180a 0x4ec0d1879f02f2) (w 0x1a6c177821505ae 0x22ec39d85b70e72 0xcc4428875005e 0x2761038d8f040e))) (q (q (w 0x1ce20e2cdc10989 0x1e441285b71d36 0x2e8210cc05b02f2 0x1fc02d88250496) (w 0x8660bc82190ef6 0x71213fc9ab0241 0x224c2db87371246 0x11a0e2c43f08fa)) (q (w 0x202c0e889ab054a 0x3346a78e8f0612 0x20f2023c179038a 0x5e402381910f46) (w 0x21d401981a30f3e 0x11e04e87bd040e 0x1dea0e2c0cd04fd 0x8d20e8c1591556)))) (q (q (q (w 0x248c3ee8d75087e 0xdc00785b70e6e 0x11f421e40318062 0x7440e280311126) (w 0x20942db87390d36 0x1ef40668219008e 0x22140d1879f013a 0xc610388750066)) (q (w 0x1d9a019c1810de9 0x139c06f4047896a 0x37e18d82f6813b 0x48a0d1c0cd0f79) (w 0x146c62841c58552 0x3a141a241d189ce 0x208a103c00d00ea 0x123210cc89d1372))) (q (q (w 0x20b211ac36506da 0x4a13fc33701e6 0x2a32159cc1f0662 0x1c541d88053016e) (w 0x139c56481db0e52 0x156a029c3371992 0x14640ed83650762 0xebc1c38d848573)) (q (w 0x182c40142c58862 0x271c29b880d05cf 0x3694300883b107a 0xda42408d0685ef) (w 0x20cc1548afe867f 0x32409042f785ee 0x146617089d0876f 0x10fc17b84bb1061))))))) (q (q (q (q (q (q (w 0x25ec4e3853b101a 0x146e22e85308977 0x27922adc15b0f4e 0x117426e87a70b7a) (w 0x315c0df8a45091e 0x156c41e85cb10c6 0x2034419882b0aa2 0x271c29d852f1c3e)) (q (w 0x12ec17b883112f6 0x20f428c87c48977 0x2f46c087268ab7 0x4244e5815b1a1e) (w 0x230a2dec4bb167a 0x1c9c475854b1672 0x48c04980c10e7e 0x117441585c309aa))) (q (q (w 0x272c59e85bd0f4e 0x172c24784bb0212 0x20f417b88310ab6 0x16f62ba8ef68ab7) (w 0x25ea125c24b16b9 0x3ec393455b8ab6 0x228c41945c381fe 0x170c2108c67064e)) (q (w 0x394c3a8464f8fca 0x1a7e2e582e116ce 0x180441d864f105a 0x12ec2ad8da5107a) (w 0xbde3e282f71062 0x203225dc0bd1a1d 0x218c4c0855b94f2 0x15b46fc464f907a)))) (q (q (q (w 0x9342ad46b398ee 0x16a420f86b30ab7 0x14bc19b8ae50572 0xfbc17f84eb0c9e) (w 0x2caa327c83d1076 0x14d402988630ab6 0x1f94170864f1062 0x128441d83ef05fe)) (q (w 0x174455e4053907a 0x1aa435386791892 0x5b45f582108ab7 0x14e02987c48423) (w 0x30742c681a70fad 0x2674475871f1662 0x1a4434b84a7095e 0x93417082f31656))) (q (q (w 0x14ec40687c50c9f 0x16fc418883310c6 0x20bc3008a971a52 0x20f441d882700a6) (w 0x20bc3598c0e80a7 0x3534297827f105a 0x20ac41e883b01e6 0x180454b405380a6)) (q (w 0x193c417883104ff 0x14c41988631972 0xb84179869111d6 0x20ec413824d0f8a) (w 0x1902029c80d107a 0xaa40294641849a 0x218c320880c80a7 0x14c64b8ae5105e))))) (q (q (q (q (w 0x14e53c883d1076 0x3612320c00d01b9 0x1a9e1f18d8d0c66 0x14bc2738ab903b5) (w 0x317c39346b3866e 0x106c082810309a2 0xae42d485bf125e 0x374c19b86a70d66)) (q (w 0x26c215cc7e50a5e 0xb9c02944d185c2 0x3392173c80d1066 0x1a9e2aa8b3f03ee) (w 0x23ac2adc55b0f05 0x260c46146b3933a 0x2ee13580ba8dc7 0x16ba135cc8f1b09))) (q (q (w 0x2bc20e86f5886e 0x22fc26540af815a 0x1e5e21f8c7e8e2b 0x39cc3e247a3905e) (w 0x1e8c1e5883d0eca 0x1d9471887a28ecb 0x11b40b7882a8ecb 0x1e5c41783c71b0a)) (q (w 0x10fc2d9872f122a 0x5be3b2883b070e 0xe1c3b2c3c71b09 0x11b455b882a8f2f) (w 0x14c2e5843f0f2e 0x17823cbc16f1072 0x10fc3b380e51766 0x14c2e582f70f0e)))) (q (q (q (w 0xb143cb882d0eca 0x20f40b78839070e 0x270440642c5905e 0x132c37b869b14f2) (w 0x20e416283bb087e 0x16a4258416f82de 0x39b2162cd150632 0x12c62b7899d11d6)) (q (w 0x5423b2cbf70f0d 0xacc1a84797972e 0x7a3d1cd450632 0xc9c28847c99aae) (w 0x166e1eb859b0836 0x139c29582290a45 0x16062c08583066e 0x1d723f2c06b06a5))) (q (q (w 0x36b43e247e98cfa 0x20e42d987390d36 0xd723f8c5db00a6 0xd7620b8353071e) (w 0x20f220bc0751965 0x2e9410847f18fe2 0x1fde18d83528423 0x22e18b808b0731)) (q (w 0x5be26f816f09b9 0xa6218bc343083d 0x25e226fc2690206 0x3445ad47ff8632) (w 0x170e03a85c2900b 0x1c9c060834b153d 0xf8c402841f009e 0x2a0c38d434b8b86)))))) (q (q (q (q (q (w 0x1c9e4a4858a8b87 0x202e0608cab02e1 0x123c0af8d9f0dc5 0xd2c3cb8e11024e) (w 0xd2e41e82e10202 0xd2c41784a11619 0xd2e3e2883d05c2 0xd2c371c7f11075)) (q (w 0x176c3028da48697 0xd2c41c805305ee 0x34a46af82e68697 0x210672a88fc8f2f) (w 0x176c3cb82b90c09 0x1d3c418485f80a6 0x106c17383271082 0x20cc431805307c6))) (q (q (w 0x1bec523487f90be 0xff43a888310612 0x12dc2668e6104d6 0x20cc43f848f096a) (w 0x176c1f1860510be 0x1702135c79700a6 0x2b418144cd81ae 0x17064828d3b144e)) (q (w 0x1cdc491843f1491 0x9ac41c882f0b6a 0x2c0c41d479792b2 0xf8c135883916b2) (w 0xf8c1ff8797087e 0x177c09e8e6a8f2f 0x17f460d84430cfa 0x20d4413841d091e)))) (q (q (q (w 0x23542e5837307c6 0x16cc39688eb0e5e 0x2ff41358839105e 0x1cb439b88eb1246) (w 0x20e441785cb0b66 0xf8c6c686e304d6 0x133665584cc90bf 0x217c072834b0ec9)) (q (w 0x1e5a3b2c26b1072 0x5432044cd899a 0x2fdc0728a268c83 0xd2c3c3826b1072) (w 0x123c65786e28f2f 0x20e426687a70f2e 0x12dc6c244cd84d6 0x13344178797096a))) (q (q (w 0x1d9641e84cd8eca 0xf8c67a85c112b1 0x1e5e11685828b83 0x170e2b785c30b19) (w 0x217e18d8be1181d 0x56c00780c9067d 0x3c445618bc48193 0xcb434e86be867f)) (q (w 0x1241ce8251078a 0x144c4208cd5155e 0x172c272856f1caa 0xe0c33e432d8aa2) (w 0x177c2f084a91cd6 0x1d2c6ea8c710bf6 0x172c33f862711d6 0xac02586ba8d3b))))) (q (q (q (q (w 0xe741cf4841815a 0xe7e24c8dae873b 0x80e15b82031b6d 0x25d41cc487f83aa) (w 0xc3e012830e8733 0x22c607380eb1ccd 0x22fe07380eb1471 0x23260ae847d1b69)) (q (w 0xfd41f9837d1d31 0x11ac1af846491bb 0x2174017883e86bf 0x11ae19d8b2e88cb) (w 0x65c20183930ad5 0x31bc1f380c70a02 0x11ac76c86dd0632 0x2e0c5fc48e789ce))) (q (q (w 0x266c39a88830e3e 0x208c45b824d0b76 0x153c1068f0114fe 0x65c28285030612) (w 0x14ac473887309ce 0xa343cb852091cf 0x23de13080b90506 0x984141828f0c3d)) (q (w 0x5ac116829c8c3f 0xadc47b416b836e 0x139c291829d076a 0xfac1f385a504c2) (w 0xa0a116c0b70162 0xa3613082b7051a 0x2304164827b0441 0x16940f584e70172)))) (q (q (q (w 0x2e605b83eb07ce 0x2e4146822d0a41 0x204205cc4e70162 0x882116c1f109ce) (w 0x187c05688c104fa 0x175c15d82bf045a 0x7ac05c85af0582 0x208205cc26109ce)) (q (w 0x232c43887b90a36 0x2c447385af0b92 0xa1c53f80c3018e 0x1efc281854f041a) (w 0x6cc0db81f5032e 0x2e400d826109ce 0x8b63cb829c8443 0x148c1da8261015a))) (q (q (w 0x2b627382210a42 0x65c281820d050d 0x281c2ea801c841b 0x22e4509888084f7) (w 0x2212146c871111e 0xade6e08c710826 0x21dc15dcb610f9d 0x234c47582b71126)) (q (w 0xa3614685bb0e5a 0x22dc4398d031105 0x27d41a384d9051a 0x10d41b4843718a6) (w 0x16bc13d86030a9a 0xa8c0728103016e 0x8340fa8b2702d6 0xc9c1da856d015a)))))))) (q (q (q (q (q (q (w 0x2e411085230a42 0x98427380150036 0xd040b58582815b 0x148c29080b780aa) (w 0x2e627382610372 0x2e435d800b0dd1 0x2e62738ed9015a 0x6e4110ced90605)) (q (w 0x139c290851f02e6 0x11ac1804173815a 0x65c1068505006a 0x65e056826109ce) (w 0x139c0dc85490a45 0xdac0ed417382e6 0x2b427381730606 0x140c190856a82e7))) (q (q (w 0x139c0b9819b0a0a 0x88205cc1970172 0x6dc0b5852300aa 0x2b413084e70172) (w 0x73c18040b98022 0xc0c0cd816b8a0a 0x139c290851f0372 0x5ce05c8011015a)) (q (w 0x5ae0b5819b003d 0x5ac0dc80b70a45 0x44056826109ce 0x2cba05bc1730172) (w 0xb242b540b98686 0x300c19082870a06 0x5ce2738301006a 0x5cc282819b02e1)))) (q (q (q (w 0x2bac0db819703ea 0x2e405682610a46 0x2dc19b84e7016e 0xa846be8ef0815b) (w 0x1f3205bc26104ce 0xdb42c1417399f2 0x12142f941978a9a 0x8364c185fa839f)) (q (w 0x88617084ad1655 0x7a13dc0fd1639 0x27a206ac0c301aa 0x2c3c7428d8bca) (w 0x2c40a42b78f1a 0x8b429342bf9026 0x2b629580ac845b 0x22da160ca370d05))) (q (q (w 0x2c44042c98b76 0x2840b2430190e2 0xe441c583988683 0x10ba1a3c395072e) (w 0xe921c5c3db088e 0x1cb447587390d36 0x1cbc46a85cb0bbe 0x304068836a872b)) (q (w 0x8541bc895086d7 0x2f6c17a82ef0bc6 0x33fc41d43979816 0x3a2c51c43a59062) (w 0x14a40e843b597c6 0xf6e4b683f483a3 0x104e23684790f15 0x13e21b3c10106cd))))) (q (q (q (q (w 0x14e42f7442f8c02 0x8061f48200886b 0x27221f4c6010c61 0xf2c1b8443788e6) (w 0x13e629f856086e3 0x95a21ac4350b11 0x16941ae425789ce 0x102e5ee840a86bb)) (q (w 0x19d21cbcbd7072d 0xa5228fc67d1d5a 0x14342358303016a 0x139c6bd8f030366) (w 0x9a43e440b58022 0x16dc47f8b608a47 0x15860f38b228a9b 0x21e42c4c00b10d1))) (q (q (w 0x175e32d8b608bab 0x29122f2c1f709e5 0xc7428245ef8b96 0x3fc390461f8a56) (w 0x14ac490463181f6 0xe4c4fa468389ce 0x1ba60628d528d77 0x3b823dfcbc114d1)) (q (w 0x21bc27087c987a2 0x21aa465c15d15ea 0x232c43d800b1192 0x21aa465c4830c02) (w 0xdc2473c00b005e 0x57424184e115ea 0x8c45c48da291ef 0xdc404487d316c6)))) (q (q (q (w 0x1e540ae88a91dc2 0x239c43d886b1a92 0xdc625a89e28113 0x574473887b0112) (w 0x120c1b840898906 0xdc60ae800b10f6 0x2daa3e4c3cb0f91 0x1f5c3608247078a)) (q (w 0x15dc2ba867912a2 0x2fd42fe85ff0ba2 0x26c25f88a1109e 0x240445487d305c2) (w 0x180445283cf112a 0x123c25b8ee106e6 0xdc43e484db09c2 0x2c43d815d0906))) (q (q (w 0xf2c25b84da8137 0x23dc30088a50112 0x22604d815d0906 0x21ec01788cb1149) (w 0x22604d886b0112 0x22a404dcdc90fa5 0x120c26e8371891e 0x229430085a71066)) (q (w 0x21ec005886b11ce 0x2cc1e38ee08797 0x18041c283cb09a6 0x2c43588e7114a) (w 0x25fc40d438590f6 0x22a450e8d5f0ea2 0xea421785c9112a 0x1f4c2d38833028e)))))) (q (q (q (q (q (w 0x120c300838509c2 0x2c43588e7114a 0x21ac45283e910f6 0xe1643d800b11ce) (w 0x9442478c2713d1 0xb84300838909b2 0x134e5288ee08797 0x17d42e488a90796)) (q (w 0x13621e5c7d30752 0x20cc300848306e2 0xf34269437185a2 0x18045ce848306e2) (w 0x18045ce83cb070a 0xe1404487730906 0x9445b188a886e3 0x229404487730fa6))) (q (q (w 0xdf40bb408986e2 0xc8c6f2850482ef 0x126c6464371832a 0x7c412a43858786) (w 0xbc40941f183d6 0x22bc33042559046 0x134e53c88228797 0x107a26dc4b10d21)) (q (w 0xb843ed45f597c2 0xabc64f8be88bfb 0x20c0ff466180a6 0x5e4048889d0aaa) (w 0x296457c802104ce 0x1a5c329810117d2 0x1de41708d310d22 0x57c08b87bb0fb6)))) (q (q (q (w 0x22bc029866102b6 0x134c12688bb10ba 0x40457c408381ca 0x22ec3ed82e11562) (w 0x20e04184d3049a 0x24aa048c075076d 0xa6c14c82d704b2 0x227415484d3049a)) (q (w 0x1a5c51441ff864a 0x7fc0d28a75152a 0x17f4192889d09a6 0x220a0ffc0831176) (w 0x1f6c6e7856f0442 0x152c0dc84d5114e 0xa6405f80cf0dba 0x93445d8261169a))) (q (q (w 0xabc04184d31b4a 0x2a1a041c1ff00a6 0x304c31f8179122a 0xdfc27c41ff822a) (w 0xabe78a897084b3 0xede0418a9b0f39 0x238c721805d175d 0x30340e6859f04ba)) (q (w 0x2a547038ea90392 0x18f4321896711a6 0x217445783b70c7e 0x604041879d049a) (w 0x20c3ce8a9909a6 0x153c59f41c99106 0x5e46378509114e 0x1a5c4b3871f04ee))))) (q (q (q (q (w 0xc6412689c10d26 0xede29a88bb09a6 0x21cc1ec8f2d143d 0x72444e824d076e) (w 0x20c3ce84d310ba 0x193c3ed40839106 0x229c44e856f0393 0xa8c45d8ae515ae)) (q (w 0x134c42e808300a6 0x138c2a78a328107 0x136c4f443b7864e 0x93419387db05c2) (w 0xd4226dc8bb09a6 0x2b2c76e8edb062a 0x201c29a8ab909b6 0x136c0e4889c89b7))) (q (q (w 0x134c45d885d0ade 0x17d41a841c98106 0x76c76e85a918be 0x14bc19b8dd31572) (w 0x72445344d3900e 0x3362041c08309a6 0xe7a0e4c3e508da 0x134e31e86470dee)) (q (w 0x20c26dc003116d 0x33c05f86dc8beb 0x30dc367434f869e 0x1d475745fd9cb2) (w 0x391448988bc8cc3 0x136c29a82188cf3 0x32c4b58c6a8433 0x3940768b4d0f3a)))) (q (q (w 0x136c02982a307b2 0x1b062fa88910936 0x1b7602989611501 0x56407c89e51da5) (w 0x1de436e8bc10f3a 0x191c3758cc50786 0x234c3dd8a690d36 0x1104228844d0db6)) (q (w 0x126c360890b118a 0x14d444e86790fb6 0x22441ec885d115e 0xa8c411824d0bea) (w 0x86626d821900a6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(5,16979255381),(8,163),(9,119860593524869),(11,68727597736004),(12,119860593524871),(14,119860593524883),(15,9798992004),(23,139102516093015),(24,11073994836),(25,3800484180133484576809),(30,76170776262433076107640996),(32,108209191496116882018344967),(33,13208332681416278089735),(34,1612345298024325127),(35,123709756727446),(41,136901278269492),(64,574467049676703749769207529604),(65,138555177050236),(66,5760466798533574741494133942362129),(67,262466260059102798556430442500),(68,1139537164662710374),(69,8707854109071897763973),(70,130302598054029),(71,136903425990740),(72,720662262310944901),(73,208915598884965),(74,3984960646213588557860),(77,1035897740129452085),(78,1121523316177797284),(83,62871706577752443885592712),(84,136904835055716),(85,1531274456545288211),(86,15504023733),(87,8338914727846705537171),(89,1153060607929073883),(90,8560329707621585330308),(91,8449505101601765081241),(92,1044962122311327879),(93,7748474768760792842387),(100,1013422626637553797),(106,99516339626118),(111,117112082473093),(112,954862087519273109),(113,15034212566),(120,123709689569413),(121,1139537711398584407),(122,115465624470698665555320926),(131,963853893275656326),(134,68727597604893),(136,1771072098453726347272),(137,122060220711091),(143,548888),(153,1031448573777354916),(155,126034206426482089140838406),(156,66498963579883003948712076),(158,8121065517),(161,896320791397974151),(162,69825297104949),(165,1720444883556818975),(166,51682885181459),(167,9187550532977523703905),(168,101715093651496),(176,9445746397716004700312),(179,762603103169222970812621963268),(180,1616862093402497118),(181,574473397570477072627467960454),(182,193520556744781),(183,9445746397713320378420),(184,118207298977924),(185,963840147366527017),(186,1711436586065551445),(187,1711436586065436741),(193,74957828471584446353129497),(196,1031448572636569773),(197,4464562473632761446425),(203,1135045110847193262),(206,810742502202318980),(207,1026915284316102788),(208,117111143178387),(209,959350843269693468),(213,16643981375),(221,1035923583082487942),(223,4686036001307275018281),(225,69827108929583),(226,1121484278414360724),(228,125909182669013),(231,9335178530960543686844),(232,1121527164602982526),(237,1044962122311254214),(239,9335083926778918805640),(240,1333088032106160145),(241,2515281263158786803703400460992540),(242,38085074311363110877102110),(244,17614238573116594117520286645661917188),(246,136904567095465),(247,572025879065829424),(248,12550807720),(249,572013784034836511),(250,102266259734690),(253,756674562762661928),(255,4706086072892625366562305567039496),(256,123709756727431),(257,105016045478050),(259,567041223198826934165619024005),(260,71335183677961894102368397),(262,572024230267830320),(264,487342838038736814490699823327676000280642),(268,76170923575132900689633365),(272,572017631654445087),(274,1044962122512343215),(278,69823804938916538392821910),(281,175930383654953),(282,1135030266232430748),(284,175925014814737),(286,14020912673430744506413),(288,9335079443514820132892),(289,9298203974172413665476),(290,21475205137),(292,5111741693517791356361587926827173),(293,4686035992507154948113),(298,6198664521646495924264),(299,1121523316177617062),(300,37480722248659472879042604),(303,111232539170909070238826541),(305,1715941285405974590),(307,125906229338245),(309,9187446939737310355508),(316,1585335794821365837),(317,1040432680938971271),(319,139104932896993),(326,4685689184548448026632),(328,828755250907390102),(341,8707894651364685815941),(342,14094969866804347396144),(343,3726625153942196494372),(345,981902929958592674),(347,1139528367697231896),(348,9187519003930767294516),(349,14094321348458006184023),(350,4685909894469320687647),(351,1139528367697362984),(352,68725181423645),(353,2150173131189928875084353894891550),(354,9298280535365206507668),(355,64382089111547529435299997),(356,206725099487356),(357,1139514621251829917),(358,8389361709),(361,13134545706772720951337),(371,9187514475588973748276),(373,1139535514053419196),(379,1121520014354227252),(383,1139528367697461300),(384,1139547059529613432),(385,896305396087570564),(386,950348591616016516),(387,7896021699202881994838),(391,1459212463857246217),(392,1459221259950268420),(395,1040449725516660871),(399,1031444175731146949),(402,16711983257),(406,314474552710833742515486244940),(407,1468229558850871302),(415,4685936921015491280927),(416,554660008236449403129098764424),(418,1035945575865442438),(419,8449626711986783191181),(420,1564793),(421,968391029953863732),(422,876630),(423,9297974257601169498236),(430,633901772900421572850433499272),(431,12839492374438441811996),(433,15053020595190753755202),(435,84122774044758),(437,7859245309593845407878),(439,1612464595372122159),(440,70126147137343278460076165),(450,544988887064502289),(453,15385147559110341468186),(454,981897982155833478),(458,207266465685566),(459,940931148534558578333876600898),(460,4787215711312213236697871265726632),(462,13209409044479287631951),(463,15238595941778422685775),(466,76170739161733709519421492),(468,9335178538108174434461),(469,117656267702335),(473,68915560935102387431063700),(474,119996218165282677155110930),(475,8744779117462530351145),(480,123709689569486),(485,1135000023152123989),(487,1139536613564719249),(493,382851052867067940),(496,1540282755445891091),(500,1139547610023633044),(502,981902380739747986),(508,841883855432555732500256227353),(516,6788973842805157511255),(517,7748761920290030731145596811640863),(521,9150598491986426708088),(523,950348592085876873),(524,8412530502476195242009),(532,77380587539282836839481501),(533,4686022481711024300057),(534,115465624213971494951698470),(535,9335174023513430991036),(537,76170591736445543856177300),(538,76473118411317473239703705),(539,9445872504553489522901),(540,8120508433),(541,127005741097110),(542,120960574595205),(561,2150173130585465956269840052797468),(562,558512880086581315),(564,15237839337041427152983),(565,127558852821127),(571,224857241894961),(586,1585320401255964703),(600,1860056472005165118),(601,8744801638765108428936),(604,1031441426616230041),(605,8301863581822666064019),(606,14021128846212858519629),(609,70126147096801536703266948),(614,968391029953650740),(616,572025879065395231),(617,1265581320789745743),(619,3121193),(621,1135043453861421141),(623,118209849376915),(628,15436906723),(630,136904566620184),(632,4058770140507771895876),(635,9445746396615687774361),(636,37480722248663321169739820),(638,70126147105799939059515524),(639,1139527816062607517),(646,127008962502825),(647,1139536064345972893),(652,69827377725471),(653,563009332753801245),(654,131404995559591),(655,519972560624343499849060016147181894844460),(657,1040457420017836166),(664,68726725247017),(672,114859317102700197466578997),(673,574473397349116151990498689177),(674,1139533859148005463),(675,15385134050510213890067),(676,16040648878),(677,828754151395762311),(678,572025880273674271),(685,4259929638372505564529364692962680494338179138),(686,1116968032187777040),(688,138551150108828),(690,756674562896601128),(691,262470492332633250670230126598),(692,130307430326444),(693,138554371571884),(700,14093884496543895789647),(701,314470321470415540720478142508),(702,13503584176538181550119),(703,8523413689382341042342),(704,131407009210574),(705,16040706222),(706,1720550988039798831),(707,69219268278169971719422105),(708,1139536064278200407),(717,13208868674098198011987),(720,92365486727208),(721,1878069770264682532),(723,1153060607123431581),(734,21104030009140724628202379155176013868),(736,999920077985456290),(737,4685959440113609506864),(739,8412287321291396669465),(743,208915598770235),(746,1139536064413335652),(747,69827377684511),(748,127008023134361),(750,3726634145196720463891),(754,13134568224772871036973),(755,846777897163571333),(756,626472924070994128540091711656),(759,1711437685778587740),(760,1445715960773869616),(762,1135030809477701717),(763,16040730798),(764,74961259836229473207877752),(766,123625246126903557244526615),(773,98964569841716),(774,11364257324826392821813),(775,1769950938648330244),(776,9335174024058354057312),(777,2809904),(778,175930383605791),(779,1751958533056086060),(780,1823994134176776196),(781,3318039),(782,1842008532686258180),(783,1040457423171911813),(784,229256563753013),(785,563009332754137117),(786,1878069769794920477),(787,3547445),(788,27984830514),(789,1783483730783207455),(790,9150395778317691551769),(791,3252489),(792,8265109703064537825376),(793,123709488251087),(795,6247244628416751966908546252390444),(796,3514653),(797,76473819184912146277613718),(800,810733705035423879),(802,3514649),(803,3547417),(804,208915598712883),(805,3318043),(806,3416349),(807,38387453520386983784161311),(808,3547421),(809,3383583),(810,3547423),(811,1040455773166313638),(812,262473513614020486333089488900),(813,25703735327),(814,3252519),(815,92367500550184),(816,1134991228535906428),(819,3449129),(820,1771072099553237975048),(821,3547433),(822,1769972931565568044),(823,15237452008780970213426),(824,1783483730447679532),(825,14352044320389790793794),(826,1819512527466643500),(827,1842030525603495980),(829,1657454962382864432),(830,14942340130748496445506),(832,69823804943402543954854023),(833,127008962699430),(836,563006585048571940),(838,9335169515514951745656),(839,115465033918161135642271766),(845,3547457),(846,765085332285319247030309634092),(847,572025878931496991),(848,3252549),(849,3318085),(850,1837514832556367876),(851,13578406989543475290157),(853,3318087),(854,3318109),(855,9335169517714511872120),(856,1878068121400131634),(857,562167573879150958004445300478435702440002),(858,29140413784086),(859,756685010740740136),(860,118211795525765),(861,76171071437373599133704388),(862,3579091736498750930966),(865,5192923325414011220622115417260184),(867,2941269),(868,231453372358738),(869,7748727289405614060789395989651518),(870,4686036011753105244222),(872,454892702174224401),(873,9335047913926496157736),(874,3449175),(875,71335183677961894102442152),(876,3514711),(880,69825901273155),(881,12080611380),(882,495449291633590320),(883,7859209291242790887558),(884,120960574529683),(887,963862685744357416),(889,53332622934064),(890,1017936126030790834),(893,3416421),(894,3449189),(895,3481957),(897,7933032305682778603656),(898,33249260523574189116170278),(900,3449191),(901,3481959),(904,307042076661112988414421516332),(905,1657385142790660173),(906,436899746758729750),(910,207265190248496),(911,3481969),(912,1008886589873487968),(914,77380587498728999716487330),(915,197369720045648),(916,131406069620886),(917,29058572324),(920,572013783833624617),(921,118207634505854),(925,991280),(926,454900949316927529),(928,137454121820307),(929,9335065928322052685958),(934,3137893),(935,16711983273),(942,222122824687722),(943,65894242622850079749456006),(944,762603103169222970812622249990),(946,118211795648564),(947,122060489285782),(948,196821105041475),(954,8449568166842102784136),(960,950360688592978068),(961,108210888628097960200814670),(964,16913375373),(965,1117012568181407864),(971,16040706239),(972,1116962534630080565),(977,626467786025530756280627101858),(981,68726255165481),(991,5679337159514505195038022410952729),(1003,32946955232168386186657838),(1007,3121273),(1009,136901949825159),(1010,936857587298803847),(1011,887298197302730884),(1012,96718751519596099962241090),(1013,176480005619765),(1014,954816452954071071),(1015,125908511531156),(1016,16980017204),(1018,193528073035870),(1019,959381083127873669),(1020,8302034753246813429905),(1021,562996686222655517),(1022,1071984270167023831),(1023,1031445275242373267),(1024,1116976830361927800),(1025,572025879065509929),(1026,959382179619610757),(1028,4685936921015491215398),(1029,968391028141891716),(1032,1044962122310992038),(1039,169328750534692),(1044,1153060608130384091),(1051,1932095923027591238),(1056,954846144130785364),(1058,968378385436033177),(1060,626465669888815059372287918226),(1062,991294),(1064,8523816991),(1065,8449568153646822473861),(1066,15034212557),(1067,12581490159535329566772),(1069,1116972980930379896),(1071,1040449725718372514),(1073,1035926878865449012),(1079,9445746393866841620625),(1087,472950223541155074972583215240),(1094,38387896242240905932324934),(1100,13134536697925339521029),(1105,572025879065829446),(1110,21475344429),(1112,262463237929012188375112933380),(1114,210015244632123),(1118,12618036870511105556559),(1119,14647012049144898576388),(1120,104465954152598),(1121,1720444885033271358),(1123,1720444882952806462),(1124,1153045213960446097),(1126,423386198426460182),(1127,3579060201952221798408),(1128,12618009843414641926169),(1129,3383639),(1130,3416445),(1131,1715924790651093072),(1132,4612235516962065334364),(1133,4612235513113774637133),(1134,102762384398909271271587844),(1135,1022608294704956338390071697430),(1136,1720444884832018494),(1138,235303877705781),(1139,1139537157682937943),(1140,186923151450197),(1141,3383679),(1142,3137917),(1143,572025878327517215),(1144,123709488226454),(1145,118211795656837),(1146,1720444884831576111),(1147,77380587521265688409940052),(1148,4612235518062315143248),(1149,954816453692547156),(1150,1612349146651205702),(1154,122060220833990),(1155,3121473),(1156,9150598491985956544632),(1158,4686022494356415168604),(1159,1914099667869425712),(1160,3121461),(1162,3416405),(1163,495455339148984400),(1164,1062975421309026473),(1166,175942530408493),(1167,127008962699433),(1169,3514721),(1170,2892097),(1171,36573917216993208019787782),(1173,3726521555206640369705),(1174,1873550777609060432),(1176,3449173),(1177,140754199945369),(1178,120960574963917),(1179,1031448024155627655),(1180,3137857),(1182,202318663221295),(1183,34088417624100),(1184,127557309071495),(1185,117111746961556),(1186,7748667831708851914846762539794462),(1187,3137905),(1189,16711614633),(1190,9150274193224595308596),(1191,2891897),(1192,262470492037476332793191841836),(1193,1612358493842235462),(1194,959370087072440467),(1195,8120680465),(1196,120960709206164),(1198,307042076661112990063823175724),(1199,3579082729299630088217),(1201,1139527817807241364),(1202,572025880340955167),(1203,3416373),(1204,1657393389731881008),(1207,136904700231704),(1208,3136315825087020679204),(1209,69826169782320),(1211,3726683702387559399460),(1214,1071984270166769833),(1215,229254952820777),(1216,572017632325476383),(1219,3514709),(1220,9335178524913900683425),(1221,725163659088871452),(1222,92367500075048),(1223,3449209),(1224,99517144924293),(1225,2629753),(1227,391842307055493139),(1228,21475344431),(1230,3383655),(1231,8265100695865148883040),(1232,115460348701902382260281454),(1233,116010826121366),(1234,101165136502823),(1235,229253879201845),(1236,4686036001307274756144),(1238,2793593),(1239,169333045501988),(1240,572025879065509936),(1241,69521167678161807784345734),(1243,169882936098908),(1244,6778429481),(1245,1117010915222388856),(1246,1711437685778554909),(1247,21542379570),(1248,2621481),(1249,2621617),(1250,127557309071369),(1251,16712007833),(1253,136901613223960),(1254,139102919499972),(1257,139102516387987),(1258,238717171281461256),(1259,1008859098927800343),(1260,2621457),(1261,1013431976714281105),(1262,2629929),(1263,3137879),(1264,202317522370605),(1266,828750302903738501),(1267,436896997979709465),(1268,175930383663135),(1269,3579091739247999762454),(1270,684600476050317336),(1271,16712007861),(1272,93091199274969922682601478),(1273,2150190453584585897409895756611588),(1274,9298203974172413624516),(1275,76171071437359852419358856),(1276,1139514621721690274),(1277,210565000568924),(1278,76170886956420413016080517),(1279,32040223973969267557703684),(1280,14021128846213328445476),(1281,101167217803412),(1282,1540300898059345987),(1283,1139538264443338957),(1284,4686022487209388245054),(1285,33551491928950896100589612),(1287,563017030140936284),(1288,3579091739247999860806),(1290,1139511872942481555),(1293,1139511872942481541),(1295,3221430294),(1296,563009333559525456),(1297,572025878662856733),(1298,4161183794),(1299,122060220833942),(1300,21475344425),(1301,68727664902206),(1302,68727664902192),(1303,208915598884909),(1304,202317387923497),(1305,4058770141607283441705),(1306,193520556818449),(1308,1787965337157812228),(1309,68725651447861),(1310,1117018059966947369),(1311,3375145),(1312,186923151433779),(1313,3449113),(1314,1711436586065633372),(1317,169328347521029),(1319,1261030437330010129),(1321,1135033011521355909),(1322,103366442524836),(1323,1720497661725851751),(1324,136901345706132),(1325,2629913),(1326,6641584539998488272936),(1327,68725986992181),(1328,572025878663061589),(1329,4612235516961729716306),(1330,1711436585126035539),(1331,7821991513130841833513),(1332,14610298737421724516418),(1333,208915598639187),(1334,14905541226990418698284),(1335,486442092244607024),(1336,29139474259976),(1337,20736843784),(1338,1333121018595975206),(1339,12545173125541533229092),(1340,2039977),(1341,756674562896945192),(1342,828761849185280148),(1343,136901815607460),(1344,136901949825174),(1348,1720444882952634419),(1349,90713870475312),(1351,229254349103186),(1352,4058770141607484588068),(1353,2751668246),(1354,3481897),(1355,17181909221),(1356,1134975281656963095),(1358,1265559329550417942),(1359,118211795779732),(1360,1585320401457291293),(1361,136353669963860),(1362,34088081891350),(1363,175934209933462),(1364,53332488618032),(1365,21475172369),(1366,136904768397465),(1367,4686036004056188305456),(1368,572008833883742256),(1369,4685968442363652587568),(1370,193520556679197),(1372,1044958823038181538),(1373,1531292598621872157),(1374,1720444884832018526),(1375,1531292598487629853),(1376,1153045214095073440),(1378,1720444880805060655),(1379,1564845),(1381,123709756727494),(1382,118210788761747),(1383,14430027923),(1384,262472305868950137102397882384),(1385,954810955395702807),(1386,851279296895164548),(1387,16711983288),(1388,1860056472474861619),(1389,22542404493320),(1390,139104932921569),(1391,563017030140936221),(1392,4058770141607283441712),(1393,1531292599292977237),(1394,16711999672),(1395,4686036001307274641446),(1396,69521167673649961417113753),(1398,1711436585126060123),(1399,6789217068524942598277),(1400,572008833279721503),(1401,1657385143259996197),(1402,9445746396066401747101),(1403,11275468849),(1405,828750302635278469),(1406,8560320698775479427205),(1407,136904701681848),(1409,69827377963100),(1410,175933135773736),(1411,1265563178176503830),(1412,139102448705566),(1413,1720444885033271343),(1415,1035944471051493460),(1416,1044962122310688903),(1417,959382182505652377),(1418,8560320698771720708229),(1419,8438495061204280295303905735229444),(1422,1040432680938946695),(1424,1711436586065502237),(1428,101167217893526),(1429,572017632124321840),(1430,572013783833624624),(1432,1612349146651205670),(1434,1044962121102721159),(1435,572013783363747871),(1437,1135008823070654488),(1439,1657394489109307440),(1440,4686035992510107738141),(1441,1932097572630618143),(1442,101167016493119),(1443,463924093772226582),(1444,262472608100405034158728986628),(1445,1677860872),(1446,101167217688724),(1447,208915733127260),(1448,959367887847751827),(1449,954848893111279751),(1451,1031445275242807444),(1454,572025877991653407),(1455,1720444885033402430),(1457,69827108929567),(1458,124809469681862),(1460,125355601207437),(1462,70126147146351579172995236),(1463,1116962534630105183),(1464,17181909173),(1466,32039670540121858879045636),(1467,139104932864153),(1468,22541666271240),(1469,1657385142521823249),(1470,207265324466224),(1471,1720444882952609823),(1472,954832948111769641),(1474,1333157302144147492),(1477,1720444883154198590),(1478,15053020599039849799746),(1479,1139528365549494324),(1480,138003139313814),(1481,3547177),(1482,3088425),(1483,991273),(1484,136353669611561),(1485,24696938544),(1486,1153060607929049303),(1487,3023129),(1489,1585336894333083677),(1490,1585336894333083733),(1491,153933708468243),(1492,4612122914325990154262),(1493,991249),(1496,136347965653055),(1499,963840147366527024),(1500,936862535100989575),(1502,139102516822221),(1503,990909030104211589),(1504,14647975838707683155993),(1505,1612358492500017222),(1506,1612358492500041798),(1507,108208011408953200889233509),(1508,24696938576),(1510,195729983045699),(1511,25503432811),(1512,208915733127269),(1513,959366238378950809),(1516,1585326998728441905),(1519,1116958684795887703),(1520,968382232652865668),(1521,153934379556869),(1526,940932357460450251106844975108),(1527,9335169523762027266236),(1528,981897982156013608),(1529,210015244607582),(1531,8120377366),(1532,1071984270166999255),(1534,14094897809210108289103),(1535,1711436586065633325),(1536,21475876923),(1537,108312969494662),(1538,21475319839),(1542,10920927381589449711621),(1543,127008023158934),(1544,28789907478),(1546,23958298660),(1547,118210788769887),(1549,66526963810396),(1550,1720444884026376251),(1552,125352849211455),(1554,1819512527466668073),(1556,279249567927812104),(1557,9150584977888807780472),(1558,14430126215),(1559,3547198),(1560,69827176415294),(1561,4160954390),(1562,1589840494832894014),(1564,1139540462862303419),(1565,108207052178234428816678950),(1566,1044962121573073032),(1567,112713230590085),(1568,572025878663118940),(1569,572025878663102495),(1571,122408425186410819356295234),(1572,119688342092277903713206338),(1573,4685909895568832315421),(1574,1585335794821480533),(1575,37782953658532082238308398),(1578,4058720597063177470000),(1579,14056914439506230026281),(1580,3121200),(1581,127008492937366),(1582,1044949476047986823),(1583,127557309087877),(1586,14899929223),(1587,8523395679379461947524),(1588,572013784034779167),(1589,436900847076155474),(1590,68916594074382001775976583),(1591,127008962683044),(1592,1720444885033402462),(1593,1026922432013565992),(1594,572017632124207135),(1595,572017632325533727),(1596,7895778481180013936688),(1597,7895778477331723239465),(1598,66526963794000),(1602,1819630179841818665),(1603,1612345298024800335),(1604,3407993),(1608,101166210342935),(1610,4686036004056188289104),(1611,139104932864184),(1612,1035950524204638342),(1613,1540281106178498585),(1614,15503909011),(1618,1711563579859968068),(1619,828760198239912071),(1622,122060220809369),(1624,968382783885197465),(1626,123324010841229073163264048),(1627,1720444883556876350),(1628,1720444883556900895),(1629,495449291499372592),(1630,828750302635262087),(1633,3763487110841554223108),(1637,1121526065091354820),(1638,118211795796118),(1639,7859128219301800099880),(1640,1121523316177813639),(1641,1044962121573073092),(1643,120960709206212),(1644,125908847075538),(1645,16711999669),(1646,202324166164528),(1647,9445872506202488479932),(1648,8449437547608159789189),(1649,118211795796103),(1650,1603340847884836900),(1651,563003285842878486),(1652,572025880273862718),(1655,8120868931),(1656,1126026915805282482),(1657,20736843798),(1658,120960574963845),(1659,7268863942938726662278),(1661,262474421489161483201370275844),(1662,120960574529669),(1664,572025877857550365),(1666,123153826127968),(1668,1013430876867518624),(1669,53332421566549),(1670,1603336997177827369),(1671,8301863581822666064020),(1672,828755250437603476),(1673,684616970469187608),(1674,125908377288852),(1675,1044962121572974728),(1677,1062977070777933988),(1678,16711491737),(1679,7859141737249454194841),(1680,4686036004055785652309),(1682,6641530511650326749316),(1683,118211594543254),(1686,117112082899092),(1688,175926021529617),(1689,1724939137335443526),(1690,140754200355045),(1692,122060220809351),(1695,71335183677961894102401192),(1696,911161349156650691078725697564),(1697,7449927747),(1698,139102651064525),(1699,1139527817807241369),(1701,1044962120297414791),(1702,139104932913377),(1703,125908847075476),(1704,1031445275242569881),(1706,125908376821907),(1707,127008962322565),(1708,702630817612669013),(1709,65894242622850078675615876),(1710,936857587298803845),(1712,138554371571901),(1713,968375085223190663),(1714,202317522141225),(1716,127008022667411),(1717,4685968444013859700798),(1718,990910129816969369),(1719,1004416529646256264),(1720,7933032305682778628231),(1721,97867676172351),(1723,990910129817165977),(1724,125908847091925),(1727,828750302635278471),(1728,101165808427143),(1729,4686036005155297280092),(1732,123709689569415),(1733,122060220711065),(1736,423386197285609494),(1737,572023678968258585),(1738,1067480668794552456),(1739,69825498357791),(1742,10134429721),(1744,202317387915312),(1745,8120377352),(1746,17181909145),(1747,16711999657),(1748,136345281011742),(1749,1153045214430617760),(1750,21475876895),(1753,1126026365982359730),(1756,16040730801),(1757,1324083581899038729),(1760,14362091615),(1761,9150287690829337993309),(1763,202315508604967),(1764,69825297031199),(1765,4686035992509906411545),(1766,4686022490508124471376),(1769,127008694296791),(1771,115465033918161135172050969),(1772,1540282755714834454),(1773,1540300897656692758),(1774,2576128491667288936085707345477676),(1775,25568985136),(1776,20670013493),(1778,1022438075987951764),(1779,193520556818509),(1780,83571407527960),(1781,9150292209824074612856),(1782,544757999374593286346489528452),(1784,12876304794493026664514),(1785,130857387729111),(1786,16711999641),(1787,13909417048110218911785),(1789,32038674249289998237229062),(1790,6641399890766444814388),(1792,1008926177124515936),(1794,14899929235),(1795,1387164214124494889),(1796,959382183109771397),(1797,1153060608667254963),(1799,99517547618454),(1800,122060220833945),(1801,1711537195272085596),(1802,1697926886695206991),(1803,423386199433142297),(1804,1116958684124225559),(1805,119687567288493311217205314),(1807,120960574496901),(1808,990909029970133125),(1809,12618144951404268347417),(1811,123615875086324775648419849),(1812,828750302635253896),(1813,66526963793937),(1814,1720444885033345086),(1817,7859141725702904152197),(1818,492749102924242514252317917318),(1819,1139534415213011140),(1820,120960709206149),(1821,1139534415213011077),(1822,999917327125627030),(1823,1044948926157881479),(1824,1044949476048052369),(1825,2150190453584401461496005454520324),(1826,1612345298226176079),(1827,1711436585126027349),(1829,208915733127276),(1831,262470492037476332793191866414),(1832,1603338098971090980),(1834,197370861035621),(1835,123323420671528301392281666),(1836,15089828501747556081668),(1838,2150175605558518084890695901233196),(1840,1720444885033345118),(1841,1387213151184011317),(1844,1697925787183595597),(1845,1819524075560099884),(1847,29059178527),(1848,25301082143),(1851,93091199117336788429250566),(1852,21475205161),(1853,8120680489),(1854,1612356293946564646),(1855,1860056472005361702),(1859,1116976278525370391),(1860,17614319690372888063741565640026431525),(1861,1261055727171215367),(1863,990909029164490905),(1864,1657381293090275375),(1865,8560325195776425787526),(1867,69275071225879),(1868,3689691126247949647876),(1870,1062975420302393508),(1871,2150158273491163044391430960373764),(1872,1878047777414750213),(1873,169331569106985),(1874,25502392427),(1876,169331569106989),(1877,9150598490336890830968),(1878,1720444884831682607),(1880,139100368904345),(1881,1585320401255981085),(1883,5756068766866458976280),(1884,123323420585954960468361245),(1885,1720444883556851799),(1886,202317387915335),(1887,169328347815977),(1888,1720444882952634415),(1889,262473514278206863475046973444),(1890,20669964307),(1891,119688268305299409180672066),(1892,14611262516536061296671),(1895,59485184138905807599756631675460984836),(1898,1134991228871409788),(1905,7139670654000441053934441030262788),(1910,1116962534630105141),(1912,7342632901535245418628),(1915,2535563671855448907461402672087084),(1916,1134975283939172377),(1917,153937466613785),(1919,1616862092127354942),(1920,125906699329705),(1922,136347898273877),(1923,13577299089739208851493),(1927,136347495702581),(1928,1720444883556876319),(1932,60479649857553),(1933,1261144243159359513),(1935,8412399899737007513685),(1938,7748194942240954539450896461873196),(1941,1026890540740517941),(1943,125352781717545),(1944,1072088112990568039537403305990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753145 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136c10c852f114d 0x136c4f780528433 0x271c26d46798432 0x17433446c18432) (w 0x3b8a36ec1a901de 0x234c37b83f5117a 0x18fc31e8647122a 0xf6456d811502fe)) (q (w 0x5b474f47c99a16 0x1bb408788bd100f 0x1b1448a864711a6 0x27fa362c3d90d9e) (w 0x237422680e9168e 0x17c36283f507e6 0x342c4dc86dd0f92 0x22bc45386c10f3a))) (q (q (w 0x17d444883d910ba 0x1b064118679049a 0x22441de89e70fb5 0x177430e46c58bea) (w 0x29ba2eec9ff06c6 0x342c2ee844d06fe 0x1bb4403810e8bbb 0xfd436789150c8e)) (q (w 0x17402f86c50bba 0x9341ec885d115e 0x17d44488d0b1046 0x139c0ff45dd8cf2) (w 0x177456d8181113a 0x19e410c824d07b2 0x1e720ffc6c11046 0x136c36081ff1bea)))) (q (q (q (w 0x264476a41ff8796 0x20142d68aee8433 0xf2e09181291daa 0x139c63783190491) (w 0xc5425985008493 0x136e70d8eb88967 0xf2e15080d30795 0x20c45b88511175)) (q (w 0x19822eec8910fb6 0x34c0928d1116a2 0x2822fac1091676 0x10cc04c838703e2) (w 0x8d40b2856105aa 0x300c5b4843d0292 0x99c2f38d1f14fa 0x3b5413080f901fa))) (q (q (w 0x177425f80d30432 0xf2c2fa81190236 0x33c05f8ef08133 0x39ec41140a184c2) (w 0x4041a78d108233 0x26443981ff1106 0x98414b82d70232 0x21cc0ff88830202)) (q (w 0xc9c25840998132 0x35fa08cc48f0842 0x98414c414981fe 0x42459d809883e3) (w 0x24cc04186048133 0x102a04cc099116e 0x2ea210cc6fb11d6 0xf641b183f30bfa))))) (q (q (q (q (w 0x288216ac491092e 0x215c1f8837f06ea 0x20b417f81ff07b2 0x23a4416434f9056) (w 0xb54626437f9056 0xd3c1bf89150dda 0x20d441582ff03fe 0x45216ac82d104e)) (q (w 0x9e217fc10f1c4e 0x125c2488363171a 0x157c72542799cae 0x2d743e2434f91aa) (w 0x9ac126837f905a 0x20343f8883b107a 0x377c2e7426b94f2 0x2e1429043cb85b6))) (q (q (w 0x15b42da88390a5e 0x20cc279896909c6 0x19ac4c786fd0e3e 0x1d2c3a2874703de) (w 0x172c2a88a2f02fa 0x87c74484f283df 0x24c17685950b9a 0xe8439c869b0b9e)) (q (w 0x28c425e824d12d2 0x23542a887350e3e 0x1b8c2da872f0df6 0xdfa1f8c827106a) (w 0x1b8c126882b0eca 0x3b45bc437f907a 0x10ce19d8c5c8817 0x1bec37188d51949)))) (q (q (q (w 0x1c7c2be89688a43 0x22fc321828d0cd2 0xf143e280611782 0x9343718827097e) (w 0xf162978cd2851b 0x20b43e28b5d1079 0x9342908309078a 0xa321e2c6e30776)) (q (w 0x19f433987170d7e 0x111c22c8ec7105e 0x30344138835089e 0x1c6c4b483a10cca) (w 0x20e41bf8787078a 0x934371883307e2 0x1d141ec86c8851b 0x20f415c85ef105a))) (q (q (w 0xfc441c837f0dc6 0x123c5b245219066 0xb54626814f066e 0x15b41468521105e) (w 0xf14376871b12d2 0xfbc12686e30f0e 0xfc441c837f0a5e 0x113c298428d9066)) (q (w 0x154414682f7105e 0xfc441c837f0dc6 0xb565e08ec8851b 0x1c8a1bfcbc10c55) (w 0x93414685931726 0x2dfa146c6e30aa2 0x115c29843c5891e 0x25443518bec87e3)))))) (q (q (q (q (q (w 0x144a1bac3750cea 0x19f2290c573034e 0x39ac57683a302ee 0x218c4d481bf18ae) (w 0x20d42e581ef178a 0xa342858551104e 0x170c72a824d0dc6 0x93414686e30aa2)) (q (w 0x14d44188177907a 0x172c21587c483df 0x20ac1ec8053107a 0x9ae17b878704d6) (w 0xae453c82e71079 0x2822135c26b105a 0x172c3e282e10942 0xce403d8e34851b))) (q (q (w 0xb9e30285be8573 0x7bc02985db04d6 0x1402029ca79101a 0x31645ff41ef8d76) (w 0x24e4119426b847e 0x1a64491839e85ef 0x113c146442b8d22 0x157e22b8aa8851b)) (q (w 0x18b20b8c10302e1 0xdd22b0c83d00a6 0x113c16182e505c6 0x391c63885fb0b16) (w 0xd3c475871f0bde 0x1cb439a830d11aa 0xe947348e150e5e 0x172c2b685510b66)))) (q (q (q (w 0x20ec4be883109c6 0xcdc48f85330cae 0x20ac41388350fe2 0x20e40d9882d099a) (w 0xb8e41e856100a6 0x31c43e284a70f7d 0x209c41a85cb1cd2 0x23ac39c8647101a)) (q (w 0x14c41c85b90e5a 0x6dc2c186e30736 0x1a0c41e82e30ada 0x37cc4188561105a) (w 0x5dc2b0882d1062 0x362a0bbc2e3101a 0x230a0dbc33d096e 0x5ba171c48f0c16))) (q (q (w 0xb8c30187a702b6 0x16d439688eb021a 0x20e441e834b1056 0x20ec0bb878700a6) (w 0x20e20b7c82f0fe2 0x20f43e280530a9a 0x5bc41687f11076 0x20f4146882a82df)) (q (w 0x5be3f8883b02de 0x2e3c41d85cb1bf9 0x20e40b7834b105a 0x5dc3c3883d00a6) (w 0x20e467486e282df 0x20f443182e100a6 0x132a029c7c502de 0x14ac124416f872e))))) (q (q (q (q (w 0x9265b28bf882ef 0x922146c05706ad 0xa845a64249866e 0xb96017858885c7) (w 0x230c2fd83a70a3d 0x6cc2868294867b 0xd3e42f83568697 0x2af218bc317003d)) (q (w 0x9845e9437592a6 0x220c0ff8872872f 0x35c062801e874b 0x13362e586cc874f) (w 0x35a419b87e5003d 0x484035801e8a1b 0x11744db40918122 0x15860a4801e8a9b))) (q (q (w 0x2ba22b9ccf7153d 0x7c1348d6907d6 0x4040a4829115f6 0xa4612e85468293) (w 0x151e02b804d06a5 0x392a0b8c10502e1 0xc43a457d8fbe 0xa6a2c5c8850b13)) (q (w 0x202025c04d0096 0xaca026c1b90a3a 0x2060818acf008e 0x41410088f10031) (w 0x21ec001886a8403 0x16e60fe82768a3b 0x21ea04cc0990f39 0x151443b45bf91ce)))) (q (q (q (w 0xb9617288788b87 0x1e322eec5f105e9 0xe4c66545f1811e 0x139c57e89fd0646) (w 0xbfc13c43238a52 0x1d04191801e84f3 0x181469a432389ce 0x15ac69f45f5897e)) (q (w 0x182e12685dc8bfb 0x210c3238bc10f99 0x9cc02e8a728c5b 0x1b3c1fa859f16ea) (w 0xef44ff8a690c5a 0x4c211860b077e 0x219442180210666 0xeec2ee43338ada))) (q (q (w 0xadc126833306aa 0xb42a78d17057e 0xc7430f8ccb02f2 0x3cc0a7856d09d6) (w 0x139c2fa8529140e 0x31e2199c0ad00a6 0x15b415f8885049a 0x7c64e80ad01e6)) (q (w 0x11ac2fa814f0666 0x2d20a7c4e70a52 0x14a40a782a71aae 0x17d405680f3069a) (w 0x1d3c2f440b5864a 0x14a427380ad016a 0xfac67840b58bea 0x139c05c8c0304d2))))))) (q (q (q (q (q (q (w 0x172c516414f8a52 0x6740168d16857f 0x2740568ccb0416 0x18045ce43338a52) (w 0xccc18e81708847 0xc8619080128bbb 0x2e422f4c5290ff9 0x34fc0a781e70a92)) (q (w 0x2b429484e70a06 0x123c63a87ce829f 0x38043b388930beb 0x1522305c817049a) (w 0x18042fe81db03ce 0x1ca40a7838f0c16 0x17742f4856d1a6a 0x2b429484e70666))) (q (q (w 0x1664314414f816a 0x9344e08a2d0d26 0x204c31187a483b7 0x2d72199c05303b6) (w 0x1e7c3bf85dd849a 0x57419945e98f0a 0xfb4007804d0146 0xee419185af07ae)) (q (w 0x65c668828b06da 0x152412b85830bee 0x17f40f381eb040a 0x139c30080830f12) (w 0x2b429489c715fe 0x1812007c54f1a6a 0x3a145c87701e6 0x29c4029400f871e)))) (q (q (q (w 0x9343fd43338bd2 0xccc40a88650f5e 0x13402d80a302ba 0x33441dc832306b2) (w 0x95c2c185f7032e 0xdc0f381eb0a92 0x140c69f820902f2 0x1804041800f0dae)) (q (w 0x271c69a84e70516 0x3e05680530a52 0x153c01bc5990bbd 0x189c3a4850304e2) (w 0xf6c367898702f2 0x27d2026c3d907ea 0xb429484e71b2a 0x2b4665820b033a))) (q (q (w 0x180443b409d813a 0x2a2c28140a381e6 0x28b43e6854f05c2 0x14a42738815049a) (w 0x20c2e580ad00a6 0x79e2eb87ca832f 0x14a42738319009a 0x20c0cb830900a6)) (q (w 0x27400781d10516 0x14a44e38d350146 0x20c448400f815a 0x2760058876809b) (w 0x3e05a814f001d 0xaea051c5cb12c9 0x11ac29140b591d6 0x14a400782a70696))))) (q (q (q (q (w 0x31dc3e5400f89ce 0x1f441ec8dca829f 0x311c3ae4197913e 0x33f4374801e83a3) (w 0x8261f083b483d7 0x1e1212bc3d109c1 0xa2e6d387ab1bea 0x2fc1b38b1d003d)) (q (w 0x25ba15dc261019e 0x135c5a7428b8516 0xa2c6fa87928647 0xdc138428b801e) (w 0x172c4b287c2806f 0x15443d58333904a 0xd9e2eb87d08697 0xcec44f8ce310f2))) (q (q (w 0x7a1b6c47d03d6 0xcdc2198c5f159e 0x65c43c852f07a6 0x2d2a0cbc36d10d2) (w 0x65c3b8436d80c2 0x3c1a5881906da 0x14a0cbc28b1b4e 0xcca0cbc19719b6)) (q (w 0xcf2145c8190aa2 0x384c12d844b1842 0x23ac4b388d504e2 0x1a4434985590aae) (w 0x9342e582f503b6 0x1eac4258897113e 0x1eac3d9433380a6 0xa2c029833306db)))) (q (q (q (w 0x336c0cb8da7001e 0x65c6a68082832f 0xa2e0b88316832f 0xc5e15189b900a5) (w 0x14c4dc8f2b113d 0x369c2d082a3001e 0xcce57282a300a6 0x24aa1c7c41900a5)) (q (w 0x220a1dcc25b05b6 0x1bc00f43db8f56 0x7140948cbd01f2 0x317a037c0cd02b2) (w 0x9b452e41298776 0x1bec46a8a00838b 0xc5c57243ed8aa2 0x65c1998887102e))) (q (q (w 0x1f0a007c00f1b4e 0x24e446141978bae 0xcce1268968862f 0xfd60058ae303fd) (w 0x106613280c7050d 0x1f32219c4911bb1 0x3fc00f446b8016 0x27604e886689af)) (q (w 0x14a26bc4d718cd 0x3ec63345038ae6 0x2c4459a44d789ae 0x14a62278c428a47) (w 0x1f3a09cc48b0271 0x3c462f448b93d2 0xf1c6c4875e81e3 0x4c6ad452f879a)))))) (q (q (q (q (q (w 0x36c21e87808a93 0x641c64573977e 0x57412b401d803a 0x2bd4437801c84af) (w 0x152212bc15d04ae 0x15d462740198032 0x152661a84c4871b 0x121623984850039)) (q (w 0x39842c1c8ed17a1 0x282c75e88fc8b43 0x173c72384591dee 0x282a2d7c5510bc6) (w 0x17a62c6859306ee 0x163435581f71cd5 0x1c7c3c18e2d19ca 0x1d1c64388eb0dfa))) (q (q (w 0x17bc47c873f0e8a 0x15442b78e5509ca 0x180405945f78b96 0x235432486288167) (w 0x36b449c8e2c8bfb 0x187e3e8860b85c2 0x33641ad83e70a5d 0x1aca311c3190392)) (q (w 0x291447c873f077e 0x172c272856f0aa2 0x1304393855a8c53 0x39842bc862908a6) (w 0x15bc2a885cb09ca 0x15540c38a908ab7 0x3427e4579848e 0x100420b8aad1d26)))) (q (q (q (w 0x355418c8535001e 0x2c55d81fe89fb 0x18b618d8e928c53 0x2fc2321c48919f9) (w 0x138426e83cd096a 0x196c65c43cd9582 0x206c30088170f86 0x13764118825001e)) (q (w 0x156e2ad88ed0bdd 0x2432239c4731051 0x179c02946498b2e 0x195e1988d708bcf) (w 0x13ca32dcdd301e1 0x2052330c55515e6 0xc12a46698006 0x150e18c854284ab))) (q (q (w 0x34b47048acd0d6d 0x35bc5f8467387c6 0x30b435b86730056 0xf8c20d8a9f159a) (w 0x19cc18d8be08ce7 0xf8c20d87e10862 0x33d45f04673999a 0x1f84666867307fa)) (q (w 0x2082339c32707c6 0x36402946798b6e 0x1aae5358abe81b3 0x38f421080571365) (w 0x14a359c101195a 0x128418b40cb8196 0x20943e18dad05c2 0x2a0402943179046))))) (q (q (q (q (w 0x98613080528d77 0x329a132c26500a5 0x247431b46bf8552 0x18de17782f5042a) (w 0x1b062e68443141d 0x235437b8bd90bc5 0x287c087863f0c8e 0x206c26887c28d8b)) (q (w 0x15dc47a85908d93 0x22bc017886c8d9b 0x177c0fb89ae8d9f 0x77209ec13d05ea) (w 0x14a0fbc1d904fa 0xa04029418d831a 0xa06142805284fb 0x14a142c8c100a5))) (q (q (w 0xa8c02942838506 0x34e06980528547 0x14a143c28700a5 0x9b406e42898512) (w 0x30e061805281bb 0x14a05fc0bf00a5 0x33c02940c7818e 0x36e06d8052819f)) (q (w 0x14a0c8c19100a5 0xa84029429f853e 0x64e0c980528543 0x6720cdc19b00a5) (w 0xb44029419d84da 0xb3e167805285a3 0x14a36bca5500a5 0x286c02946dd94fe)))) (q (q (q (w 0x1ba652c80528dc7 0x14a37ecb1300a5 0x27e4029471794fa 0x1ca65a680528e4f) (w 0x14a3a7cb2900a5 0x333c029475f9322 0xb1e16380528ecb 0x14a3b3c7e300a5)) (q (w 0x3544029478798e6 0x1efe67080528f4f 0x14a3e2c93300a5 0x9b426143b38766) (w 0x1f2647980528987 0x14a3efca0300a5 0x169c02947e39aee 0x1b9e37380528b4f))) (q (q (w 0x14a070c26d01c1 0x99c02947e59c1e 0x18ee31d805284cf 0x14a3f8ceb100a5) (w 0x3c04029443b8876 0x13fe27f80528ffb 0x3ca402ca1500a5 0x1c9402940f384da)) (q (w 0x77e0ef80528e4b 0x14a361c26d0d85 0x2dc402942ab8556 0x20361368d24900f) (w 0x14a413c26d1091 0x9b456a450f8a1e 0x6860d080529053 0x14a415c95500a5)))))))) (q (q (q (q (q (q (q (w 0x9b41a3416b82d6 0xe661368398868f 0x190206ac0d500a5 0x2dc029464184da) (w 0x20b64298052816f 0x14a056c0ad00a5 0x9b40bb41f183e2 0x1e063c0805282ef)) (q (w 0x14a050c0a100a5 0xaec0294397872e 0x20be4f780528577 0x14a04cc09900a5) (w 0xb8c0294307860e 0x106620c805285c7 0x150a2b9c57300a5 0x7dc029426d84da))) (q (q (w 0x940118a7680a7 0x21c4007886a83ef 0x13942b787828a87 0x1cb447582ac9063) (w 0x9da156c7350e3e 0x1ce4313872f1d42 0x11d4243801c9067 0x20d634d81d088eb)) (q (w 0xa642a581d30375 0xbc58441d3824e 0x11ae23587ca9073 0x20ee2a1800b10f5) (w 0x276241ec9c11041 0x1fac4e048498d26 0xf061e383c08fd7 0x87c1d084bd12a1)))) (q (q (q (w 0x87e2a883331462 0x166413889110b5d 0x1c6c3838689030e 0x36ec02143338bfa) (w 0x19c4022865d0216 0x1d2c3138de113e2 0xbd411d83330bbe 0x1a240c384e50aa2)) (q (w 0x17f4383863f0d26 0x2bd475584e08087 0x5aa022cac11212 0x139c29583510676) (w 0x1e2474e416b8342 0x66c06d80390802 0x14320c3c1a110b6 0x26f2199c3371aba))) (q (q (w 0x17e21d0c45711ae 0xa84142440199fa 0x34441485068a1b 0x3461fe84050b52) (w 0x1a544698a430411 0x29a464282098d22 0x115422284990cfa 0x3a2c0a68a388b5f)) (q (w 0x8cc5f182db0ce2 0x10ac26982ef1cf2 0x2702269c4990b5e 0xda104c8590412) (w 0xc0a2d7c96711aa 0x14bc1a886410056 0xc643118d4f07ce 0x22e22fcc1c919b2))))) (q (q (q (q (w 0x24d4040465d8f32 0x22e200dc3e30036 0x22dc3ec88a50c16 0x30b471c801e8d13) (w 0x7200dc01b07c6 0x11e423683e30c66 0x11fc159401b8036 0x7e42f2446d88de)) (q (w 0x7fe00581fe8bcb 0x38dc6938047063d 0x2b41c7463387c6 0x1e5e3cb85268f13) (w 0xa02116c5a90459 0x44e08984210236 0x142208dcbfd12a1 0x22123ccc5390326))) (q (q (w 0x1342414c7cd09a2 0x1f3444284d1849a 0x3c43d8b771106 0x214e4408a79102a) (w 0xa6c16b82630bbd 0x172c72a8b31034a 0x38b2131c5510ade 0x347444045838b06)) (q (w 0x156e227855a90af 0x15bc42b89811029 0x21dc440800f10f6 0x214e3e6888510a6) (w 0xa1242bc5ed0ad5 0x218e429884d05ae 0x218c07e83070fbd 0x2e5c40a43078326)))) (q (q (q (w 0x3452183c853060e 0x83c01c4863819a 0x9520ccc1990a0e 0x83e40a88251606) (w 0x9bc453859d1785 0x15ac28381790b46 0x1ce4313872f005e 0x9562da872d133a)) (q (w 0xb7c1bc825f09f1 0x359445a859d167e 0x14441268a291606 0x13ac12a887b0ade) (w 0x267439c86270d36 0x1cd438f872d11d6 0xf212ac43f0b6a 0x9544428031005e))) (q (q (w 0xf621f83ef041e 0x22dc107c8ef0fb1 0x3bb44474255887e 0x220445c82550e86) (w 0x353c1b28327007a 0xdac18185a90332 0xd6c29a852b066a 0x105c25c831906a6)) (q (w 0xf600883e31aaa 0x66c1558857050d 0xc0c6a78199007a 0x16b41b2833506d6) (w 0x4420b83530b52 0x2da01ec3191aaa 0xf8c01e83450a8e 0xc641a9835b0a56)))))) (q (q (q (q (q (w 0x2de6aa8011082e 0x141c0ce81890681 0x121c23c83930242 0x14402a820707f6) (w 0xd6c29583e3068a 0x4420b831906a6 0xf400c80b7068e 0x12e42d48d5507ca)) (q (w 0x22dc40188b880a3 0xb5c42688a51042 0x4861a28055053a 0x62641081db116d) (w 0x1441cc85630241 0x641a28547016e 0xd4c29a852b007a 0x16b418c84b906b6))) (q (q (w 0x105c1f183e50b52 0x123201ecd550022 0x115c3f54051870e 0x22dc44787b9016f) (w 0x14413685351042 0x35541f2803d0a5e 0xe242b541218022 0xc640998919031e)) (q (w 0x1a4a0c7c03d0b52 0x6664108aab0b46 0x141c2a78c951171 0x5dc452819902f2) (w 0x22dc1e483ad0eee 0x250c27e843f0032 0xc6409080cd1d1e 0x4401e83bb0b52)))) (q (q (q (w 0x63c1f18d5507ca 0x4e1d680128243 0x1de444883850fb5 0xc4283418f9106) (w 0x164c2c8854f0ade 0x93c2da87350e3e 0x31f440b88890ede 0x641e483ad02ee)) (q (w 0xc641f7843f070e 0xf429783bb0b52 0x4846aa83e50022 0x1d842ce852082ef) (w 0x249a0cccebf04e2 0x66e40b88891116 0x18820edc2371d21 0x249c3d2420788ae))) (q (q (w 0x1c7c5e482070f6a 0x66c2da872f0e6a 0x249c45342378776 0xec11b88af1046) (w 0x9b474783050a56 0x47c18c81771c3e 0x4401e852f0212 0x4860908d5507ca)) (q (w 0xd5c1c483ad0031 0x16a418c85391232 0x3554008841707ca 0x281c0094177807a) (w 0x4e2d483570986 0x12141c480d1039d 0x73e1f285a50032 0x1db2068c0d10be5))))) (q (q (q (q (w 0x8de01788150872 0x22e42b7849918a9 0x22943bb824f04ab 0x8dc4298821111e) (w 0x1694068843f07c6 0x16d4127871c81a3 0x8de01788150eda 0x22e44758cb90fb1)) (q (w 0x1ddc12785930e32 0x8dc410888f114a 0x73c1e480d10a9e 0x48400985350a56) (w 0xeec20b83e30632 0xf94008803d0a5e 0x952009c1771aaa 0x223c429843f0776))) (q (q (w 0x20843bb824f114a 0x16d42b78b7c81a3 0x205c4448893049a 0x34421f83bb18fa) (w 0xf241d683570a56 0x34c1c384fd0032 0x14bc0bb80130f4e 0xf941f18417007a)) (q (w 0x4e6aa83190022 0xbc2df81991029 0xe1c5e483d5046a 0x267439c86270776) (w 0x16d439a871f0e5a 0x1ebc1038882807b 0x38ac3bc40d190ee 0x66c2da872f0c42)))) (q (q (q (w 0xf41a98335090a 0x7201ec03b087e 0x72423c8d891772 0x7c0358cd90632) (w 0x48600980df1aaa 0x1e820bbc3c91771 0x131424d87db040e 0x5dc24280d10336)) (q (w 0x16d439787371246 0x10fc084811f007a 0x352a01ec06b0076 0x10c402840d18a56) (w 0x195c2108353090a 0x14603580ff0672 0x27c0ee403d807a 0x161c01e409f824e))) (q (q (w 0x1ac06886fd0022 0x355400f812100a2 0x4c4318cd901be 0xa9404f403d8632) (w 0xe1c02a805707aa 0x10d425c8357046a 0x484028806b0a72 0x336406f8d55003e)) (q (w 0x27e18c801310c6 0x22dc45c8dc10741 0x66654b888f0f72 0x1f64103849b1259) (w 0xaa444787b9116e 0x18240cc419b90a6 0xeb4242819b15ae 0x484028843f0dfa))))))) (q (q (q (q (q (q (w 0x218c06f8d55003e 0x33641dd803d0632 0x2dc45b41998026 0x20843dc888f090a) (w 0x1c7c0ed8084816f 0x131c37b86f10ca2 0x1ddc3ec88ab0936 0x208405b839b0792)) (q (w 0x14d444788a50f72 0x47c1dd819906ae 0x34421f86fd0212 0x14401e885300d6) (w 0x37c6aa801f0242 0xc64009886319b2 0xcd405b4051813e 0x1441ad83530a6a))) (q (q (w 0x1ac090803d013e 0xc6437e8d55003e 0x4c66c80df10c6 0xf9c1f280188027) (w 0xf602a81428033 0x1462dd8e710f99 0x1a3a033c06702ed 0x22da042c8d311d6)) (q (w 0x1c442c9409f8fd6 0x27044ec855c816f 0x16c08a86450d32 0x7a068c0130f36) (w 0x31c00f40df985a 0x7ba0a1c7ef0f92 0x5de45284e70a56 0x11ec2098335030d)))) (q (q (q (w 0xc640e483c106a6 0x16b4778418781a2 0x6841a98cd90ae6 0x440e483c1030e) (w 0xff20ccc0d10632 0xc6402a80571346 0x154373840480ab 0x7a202ac3190022)) (q (w 0x157c36286f30aae 0x17c45b845707e2 0x5e427d8adb17de 0x93444788ab10b2) (w 0x2ad426d40578dae 0x290c49183b505fe 0x287c34a869901d2 0x66e410824d1382))) (q (q (w 0x287c39380e50e9d 0x93402b855f116e 0x14e41dd87b91042 0x10141ab835301b2) (w 0x446bc888100aa 0x344009879b0632 0x220202ac199111e 0x1e6c1eb83e30306)) (q (w 0x10fc0cc888f0026 0x2f7c379405780aa 0x93402a8183887e 0x50a0ccc199111e) (w 0x66444081cf985a 0xe4c4fb405780ae 0x208429c879903be 0x34418c805500ae))))) (q (q (q (q (w 0x36c146885a80ab 0x814143841900a6 0x14e1c9856b1ac2 0x106406d8e3f10b5) (w 0x14c2f6868d050e 0x64c3cc81330b56 0x14e06883190a72 0xb5c34884b11171)) (q (w 0x6660f987d880af 0x76e24c856f1b05 0x223c410824d0305 0x73a029c18700a6) (w 0x14e029888107c6 0x3643dc829f0335 0x1e6c02a88ab10b2 0x14c6bc88810026))) (q (q (w 0x2f7c309840e80ab 0x35e444083d7049a 0x14c02a8b571042 0x14c6bc88811c32) (w 0x4ca0c1c0130f36 0x1546f281830326 0xf202ac0530632 0x208412682f500ae)) (q (w 0x14e419386e7114a 0x188c1a9816b0b5a 0x7241e08cd91a9e 0x440298055111e) (w 0x62201ec0d10632 0x14e1cc85630a9e 0x20f434b890f1171 0x10f4283854f049a)))) (q (q (q (w 0x14c00c8335003e 0xf466c85a907ce 0x208429588a506a6 0x7241e0835b0a72) (w 0x6618c80d1111e 0x189c0d481a71ced 0x1784383874b0a2e 0x14e2b785cb0c42)) (q (w 0x6421f847b013d 0xf041ad85391042 0x34418c888f0392 0xcc41ab4019807a) (w 0x139c45281db1102 0x64068831913ea 0x11d445c843f116e 0x14ac3444055890e))) (q (q (w 0x2dbc730405580aa 0x26f439f88eb02ee 0xc6445c80550f72 0x284202ac8b70032) (w 0x22dc5ef88d90b2e 0x1745a44057864e 0x3b424d88cf0d7a 0x20844cb87d90267)) (q (w 0x7c01080d706e2 0x115c22187b90ffe 0x153c193833b00ae 0x27d428081790966) (w 0xc64273852b18de 0x22dc06888ab10b2 0x1546bc8881007a 0x15e009879b0032)))))) (q (q (q (q (q (w 0x4cc06b8a531041 0xec000832b10b6 0x339c45288ab10b2 0x6445b87d901da) (w 0x220402b80130f36 0x602a87ff1af2 0x4ce24d80ed1199 0x114c2ab8a6512bd)) (q (w 0x43c583827282d7 0x643ec80ed0936 0x35e444080130f36 0x3b4679803d00aa) (w 0x22043ec80130f36 0x27aa0bbc0551af2 0x22dc19580011b86 0x1e6c0768057114a))) (q (q (w 0x643ec849b0026 0x602a8d791102 0x279c41083bb0ee9 0x4cc51c832702fe) (w 0x1d240b58a690002 0x34445588591822 0x3b45a38ce7007a 0x35e444088b70fb2)) (q (w 0x4c3cd801900aa 0x5340bb8057114a 0x1f6424d80130f36 0x1546bc88810032) (w 0x1560098e868003 0xc9c37b87f50ee9 0x15408788cd0c8e 0x64009879b01a2)))) (q (q (q (w 0x17c0bf8ada80ab 0xf402a882100af 0x645ef80130f36 0xcc4406870280ab) (w 0x1fbc6bc868d0912 0xc6401080551102 0x401e80d10026 0x16445cf810a80ab)) (q (w 0x15bc030824f01ca 0x229441087770842 0x14e41dd83c9075e 0x22e41ab83530a56) (w 0xc646bc868d0662 0x406880130f36 0x34478d888081a3 0x4ce009879b0c7a))) (q (q (w 0x5ae24c856f0109 0xf8467d83bf13cd 0x10cc3ec849b11a2 0x229400c80551156) (w 0x344440800101e6 0x1e6c01e813311a6 0x3444408e190026 0x1aea000c0130f36)) (q (w 0x189c0b580e504e2 0x1bdc37582d70b32 0x15bc2628549121a 0x129c25784628033) (w 0x7e4600811a80ab 0x161439d84530886 0x1a6c2e58b4f0bbe 0x248c39688eb0e72))))) (q (q (q (q (w 0x2092068c5b70e6e 0x365c3b2411b8cbe 0xcfc68a88188267 0x19cc41284a10266) (w 0x3c40d801b102e 0x1f0c08d882107c6 0xc6403386d28267 0x31dc40c8af71af2)) (q (w 0x2094339856f067e 0x3c40d801b102e 0x4cc69c848f0f86 0x4ce1f1811b1042) (w 0x4cc18b801b102d 0x5de30587c28267 0x189c34e874b145d 0xf0426c41838b96))) (q (q (w 0x208430080b3030f 0x182c41240b38236 0x2cc411800f1036 0x2ce3e1811b1042) (w 0x4cc40a85d71049 0x1f0c059847b1046 0x13241de87e88167 0x1d720c4c6910dd6)) (q (w 0x22f435d867d137e 0x3942cc859705ae 0x23ac0428abd0bfe 0x1154222818911a6) (w 0x203c40e856f0032 0x4cc40a800f1036 0x4cc377811b1042 0x21641280b3102e)))) (q (q (q (w 0x1e9441285650a1d 0x2cc40b8317010a 0x20bc26183fc8313 0x190c0c485350632) (w 0xc5c04287a50912 0x46c41080b3102e 0x21409980e2810b 0x372441240b3897e)) (q (w 0x205c64b82a30f86 0x123c08d88210166 0x65c4124085810a 0x2144118133102a) (w 0x2ce29a882e810b 0x5743e18af713d1 0x4ce78887c281c7 0x7f42c6418991d6))) (q (q (w 0x2c120cbc24704de 0x66e09987590d36 0x19e2024c0491bf5 0x26344618753131e) (w 0x66e0cd8824839f 0x20820edc2df1d81 0x204c227800f1836 0x3c0e741df810a)) (q (w 0x19a441041cf9036 0x7a60428813001e 0x1f84214800f0c0d 0x7a43418df30452) (w 0x2a843d2819b1036 0x7be0428813102e 0xd4435b83150101 0x374c1e080f10a46))))))))) (q (q (q (q (q (q (q (q (w 0xcdc29584e70fc2 0x208c4a781ee81e3 0x205c007882103be 0x66c40d81e901e2) (w 0x77e25088248337 0x66c07888170f86 0x2634617872283d3 0x1b346e38e7c83df)) (q (w 0x1cb4475899d0ade 0x16420fcc7350e3e 0x91477b41fd8476 0x30043e184af0472) (w 0x276c3b1880f103a 0x1e942278817091e 0x66c042881308ba 0x2c0c2da87390d36))) (q (q (w 0x16543548782840b 0x81e60e85fb0cda 0x84e47a82131cf9 0x81c0fc895d1279) (w 0x1ce434d82e1115a 0x1c7c39688eb133a 0x129c257856f0e6a 0x20742da82050f86)) (q (w 0x101c0cd84eb101e 0x13720fcc1e91036 0x2a5c0f4881b02ee 0x7a641281f91042) (w 0x276c3b182510d91 0x7ec41241f9801e 0x66e0cd81e9102a 0x15220f4cb4103fd)))) (q (q (q (w 0x15bc0cd843f14f6 0x197c410800f1036 0x166a102c825131a 0x81e2b7859714ae) (w 0x66c21f89fb1579 0x20942e5800f1036 0x204c0ff80031042 0xf645474229810a)) (q (w 0xb7c6278a62846b 0x8d43a888e1116a 0xf640cd843f101e 0x206c2b781ff0b96) (w 0x8a425484a3001e 0x204c0018821104a 0x26346744229810a 0x2054078881b0ade))) (q (q (w 0x8d610288170452 0x8d611a82a31041 0x39413f8bf71041 0x11fc2378bf111e2) (w 0x20540cd82351046 0x1e1410288170452 0x1aac3d24235904a 0x2fc211bc0851026)) (q (w 0x205c0cd848108e2 0x11b420f4239840a 0xfcc41180e507ae 0x10fc3f08237021e) (w 0x245439c86470336 0x1e142db872f11aa 0x8a440a80851026 0x1ada11bc205102e))))) (q (q (q (q (w 0x12043df82010102 0x81440b819b0fc2 0x8dc1308229102a 0x20611a8ad71042) (w 0x204c24181c51045 0x205c0cd843f010a 0x208a040c081040a 0x208413f882502ee)) (q (w 0x3c440d8081046e 0x81440b8229102a 0x32220bbc3250103 0x1e9404082a10c4a) (w 0x5dc41080851026 0x133c0a441779046 0x204078819b0d66 0x8a440a8205102e))) (q (q (w 0xc746ae40f182ee 0xf1c47880fb0d6e 0x11bc2368bf101f7 0x24dc0cd87e108fe) (w 0x205410288170102 0x3ea078c0f10452 0x120423882390566 0x2054040893701e2)) (q (w 0x66c10288170452 0x197c41040818fc2 0x131441a870e81e3 0x13942b7816d0422) (w 0x1c4c330895081f7 0xdbc45a8493093a 0x267447581330e3e 0x1bdc37586f10d36)))) (q (q (q (w 0x2064272880f103a 0x2542099c56f0102 0x5de24e84c103fa 0x5dc0ed8e5d0991) (w 0x1c643aa8661116a 0x84407d899d0e16 0x1bec0998ba502da 0x214409880f103a)) (q (w 0x15bc040881909ca 0x1bb4383821081f7 0x206c272856f01f6 0x207408d8821001e) (w 0x101c0408819101e 0x3ee0428813104a 0x10fc24185ef1045 0x73a08dc0811032))) (q (q (w 0x20642478177865a 0x20620cdc4070102 0x17a20bbc08102ee 0x203c007881b03de) (w 0x2d8c15682c2838b 0x5dc0e288210b6e 0x11640cd89db15ee 0x17bc5178e470b9e)) (q (w 0x214409880f103a 0x154407d8817080e 0x20942e580811032 0x398424781f882ef) (w 0x16dc410800f1036 0x1cfc3a288eb131e 0x208c07d881702ee 0x3c33c4177904a)))))) (q (q (q (q (q (w 0x17dc3a2881b131e 0x208c0bb843f0236 0x101c0408819103a 0x46e07d8817104a) (w 0x1364348848f0311 0x206c1e683c101c6 0x209400786010846 0x3ec40b811b0906)) (q (w 0x4ca071c82501e2 0x7fa07dc6ed0df6 0x20940fd811b8b42 0xc410800f1036) (w 0x38c40a80811032 0x2aea071c0851026 0x15442f187451262 0x20440c81ff08ba))) (q (q (w 0x38c3d280851026 0x11742fb88248267 0x204c0408819103a 0x4cc07187a5010a) (w 0x2892040c00f1036 0x36b4170869115b2 0x2094151856f0f86 0x206c0408823192e)) (q (w 0x77c40b4081801e 0x2092099c7c30102 0x3c40d84c501f6 0x1e94042881308a2) (w 0x20440b813301c6 0x165c2a682708103 0x23944c383f70b3e 0x209404080f0810b)))) (q (q (q (w 0x38e1e887f88103 0xb8a078c4b50f15 0x34c21e84050fce 0xa841d940fb872e) (w 0x1a92099c0d304c2 0x13cc01285530c3a 0x5a45e2402589ea 0x2f8c30c8c8482d3)) (q (w 0x62643f829482ef 0x15bc4ce88eb0859 0x7160d288088337 0x5d20e7c7fd0101) (w 0x2c44241758b9a 0x17c538400b90ea 0x15ec598831083bf 0x704351844d12e2))) (q (q (w 0x2ac1ee82db047e 0xbd46428ba504ba 0x1740ef817705de 0x261c33f899d14e2) (w 0x43c4b386931246 0x2ae13b86870c8a 0x3c43d8c7b1109 0x20d439141c18102)) (q (w 0x77e1268d650dca 0x2cac735817b0155 0x77c1de84c10cfa 0x15bc126844d0882) (w 0x77e3248c6a8157 0x1a5448a8a4307f1 0xef40ef81d10d26 0x21e20e8ccbb077e))))) (q (q (q (q (w 0x180404089b9152e 0x201a0efc1c110ee 0x77c0e088770c02 0x1d9c08386ba8383) (w 0x70653c81c0820f 0x5ba0efc2a1060d 0x1cbc46a87390d36 0x25a0b7c7371246)) (q (w 0x1643408527045e 0x25e0c9808080b3 0xa020c9c5ad0505 0x1f920f7c0bf04ca) (w 0x64c20f41f98202 0x13e07f8125009e 0x20207fc8fb10cd 0x1a4040419383da))) (q (q (w 0x7b6130827a80d3 0xd2a0fdc5cb1641 0x8540b341fd94f2 0x1a6c31382ef123a) (w 0x2fdc39d8739007e 0x21ea100c5b71b46 0x6b40c44205801e 0x1d7c2f3802b0e4e)) (q (w 0x6260c8829f04c2 0x8460d282d70335 0x1f64114cb970101 0x202117c29f0546) (w 0xbcc3e9824d0876 0xa140d282d70336 0x1a6c3968d9d03e2 0x1f643ee85b70e72)))) (q (q (q (w 0x8d63ed822f192e 0x2040c481710875 0xa1211bc4070f12 0x1f740b881f10422) (w 0x1f4c11487c10312 0x1f042dd872d046e 0x101c56b838e8313 0x8a653c80808423)) (q (w 0x8bc0c487d90422 0x6263ed82350f9e 0x252c04084d30031 0x1f743e787a11b82) (w 0xa8c64b87d309fe 0x11ac41c87d9001e 0x1f1c3ea81890f9a 0xda409c40198fb6))) (q (q (w 0x6260ff84648273 0x20ea108c1ff0d9d 0xa840f6422f8b7e 0x8d6007861083db) (w 0x28211bca6103fd 0xaa403740a18542 0x8e615082ba80df 0x6aa122c01109ad)) (q (w 0x2c405741ab801e 0x2c600887a2815f 0xe32109c2170425 0x4c09942178aee) (w 0x91e2e585848267 0x193a020c4e50081 0xac404042558ade 0x6360c6808084bf))))))) (q (q (q (q (q (q (w 0x202136c5370101 0x14b4040426f8a76 0xa3629c8080850b 0x20214ec5330101) (w 0x94c04042a7854e 0x1e603c808084a7 0x20203ec07d0101 0x1cc040407f80fe)) (q (w 0x1b6036808080e7 0x2020c8c1910101 0xa7c04042a5854a 0x6b60d68080853f) (w 0x2020d7c1af0101 0x6cc04041b5836a 0x6560ca80808367 0x20203bc0770101))) (q (q (w 0x75c04041b18362 0x7560ea808083af 0x2020eec1dd0101 0x6f40dd408183b2) (w 0x67e0de819e8377 0x14f20cec1bd0339 0x14fc19e41bd837a 0xaae1e0835083b3)) (q (w 0x1404282820b0339 0x82e12f85c4833b 0xab636d87591bad 0x1caa158c8510fb5) (w 0x8046d187390046 0x1c341ba42018b6e 0x6c465842bb8eae 0x4040928deb0672)))) (q (q (q (w 0x18b2161c2a500fe 0x12dc078400d801a 0x258c616840081e3 0x3b0a17fc3e30912) (w 0xa52181cebf1d46 0x15f444243058362 0x1e0420143079106 0x49c07e801e8623)) (q (w 0x12c00f43179c52 0xbc3c6404b862e 0xbc117432d8f3a 0x1b2a117c40701e6) (w 0xa6c14c82d70b56 0x234c0d988df01ca 0x2f400f433191d6 0x40409381231ac6))) (q (q (w 0x7a19ecafb066b 0x16041d8852318be 0xcdc6f9852b09ce 0xd1612e82728683) (w 0x6863e481a10e41 0x13a413486f50565 0x217c20e8721199a 0x1fcc18d831317c2)) (q (w 0x221a18dc3e3185a 0x3e400f4017802e 0x4d405d434781fa 0x4d6136820a8177) (w 0x7a105cc650375 0x1dba1a5c07700da 0xa9c2e243579092 0x1884033835686cb))))) (q (q (q (q (w 0x16a41fe843f08ea 0x14d418c89410486 0x31400f81fd110e 0x176c44780d901ae) (w 0xf9c35f801e80cf 0x6d429240d78b5a 0x6441cb40d98676 0x48c03c81648487)) (q (w 0x189c7314165824a 0x16d4426873905ae 0xa7419b834e86af 0xda667a880c869f) (w 0x173c2e6817d0bd1 0x154404983ed0a62 0x1c7c34988d5049a 0x10a1b5c9c10d2e))) (q (q (w 0xc6c0d040438f56 0x123c0d28c3a8343 0x267447580f51342 0x6cc4d140f58ade) (w 0xc6e15281010bb2 0xdc61708d310edd 0x4664758119196d 0x72a1c2ce33062d)) (q (w 0x338c00f41cb8cc6 0x1ae437443879de2 0x3bfc5e2438981b6 0x33345138327091e) (w 0x30b40a181a0871b 0x16a40ce414387c6 0xa5c11381ba833b 0x9a408184df0343)))) (q (q (q (w 0x72e73f81ca844f 0x141428483b716d9 0x68414c43938a6a 0x1d439080f904d2) (w 0x1ae154800f00d6 0x1fda03ac26f138d 0xcfc1dd8867064e 0x12b41708ab30236)) (q (w 0x1c843e788930ade 0x3c44480fd01f2 0x271c1268535110e 0x26e409940fd80ea) (w 0x224c1318891013a 0x221c07e800f1112 0x1d420389c70a6a 0x1ae154807500d6))) (q (q (w 0x1cb204ec56f0305 0x25c3ef40b5816a 0x224405a85b681fb 0x18a205ac4070b86) (w 0x32c43387b1135a 0x46e035888f01a6 0x4ce03585b3111d 0x4cc39c869b1331)) (q (w 0x103a099c7cf05ba 0xa6a0c1c4110746 0x394035888f0692 0xc00988668343) (w 0x98e443806b111e 0x544514817d043d 0x5e4184843f0622 0xfb400b85e30b9a)))))) (q (q (q (q (q (w 0x13ac44588470126 0x154446a85cf0df6 0x1cbc00188670236 0x1cd438f87390d36) (w 0x170c44882630b66 0x5e035888f080e 0x60c44481b30341 0x165c2e689511c8a)) (q (w 0x177c11e82a506fa 0x5c3d58ca50bc6 0x189c099888b108e 0x267446986fb0e72) (w 0x1cbc46a85cf0e5a 0x224413185510b66 0x1ac44784070b86 0xa5410181d6802f))) (q (q (w 0x116416e8e4e8127 0x129412d8c33143e 0x385c35a8a3b0956 0x2a74745411b81da) (w 0x2752099c0ef0656 0x27ca0a8c05f02fe 0x1a44475819b116a 0x15bc1268e6b05da)) (q (w 0x191434981768343 0x68475f868712ce 0x5de12681510c32 0x14d418c819d07f9) (w 0x107c19c899e833b 0x21dc1f1863112b2 0x2bc159406b80d6 0x35144ac801f159a)))) (q (q (q (w 0x13a43f983e3185a 0x1cc00f41a1801e 0x63436b407380d2 0x3e405f8728831b) (w 0x87e45882ee83af 0xa7c0d8810503e1 0xa7c167818c847b 0x98e00b8876831b)) (q (w 0x19ba14cc47706c5 0x179439d429b884e 0x27947148560859f 0xc461288b7a85db) (w 0x19219cc31d0a81 0x9dc5fb802301d6 0x16d439c86271b46 0xc5a011c62b0c5e))) (q (q (w 0x56c03f82a513ca 0x29a42ab85e280cb 0x7520bacec702ea 0x1e42149c2930406) (w 0xa9471e431784c6 0xd2414a43998202 0x125c264439b8366 0xf3c0de43a1877a)) (q (w 0x12e57d804a875b 0x39021d8c1010a19 0x140a15cc1010572 0x1f8c06985eb009e) (w 0x247410f8bf6809f 0x16ec39c86270d36 0x8e12880228767 0xede118805b03a9))))) (q (q (q (q (w 0x1e6a1e3cd5910e9 0x28921e4c2a7054a 0x3c3e943cd84b6 0xf46080877e879f) (w 0x245452181f70229 0x1a4c34a88bf12ce 0x29a414c82ef154a 0x61413a41f7879a)) (q (w 0x22fc4b389f1026e 0xbd450f869301d6 0xef4534829912a2 0xa601489fe826f) (w 0x9d634d86271239 0x269c13b8ea90051 0x9b41b2402992ce 0xd961148f0e84db))) (q (q (w 0x2be00e84e9015d 0x3746938d451af2 0xb9a1eac3e3101a 0x305416942e784de) (w 0x31406f43d78302 0x3161f18d970f7a 0xb4c135874d1e49 0x1f4c3e387d10b96)) (q (w 0x123c18480c50fba 0x335c4ac8cf51af2 0x4400783e30b82 0x31422787ec818b) (w 0x10fc22b84530886 0x110c78780c50f96 0xd94227845708a6 0x3343ca40c5887e)))) (q (q (q (w 0x68c3cf40df8f6a 0x31417f88b68347 0xda460742ff8f72 0x4ec1f1810912b2) (w 0xff418483d686d3 0xda445280011136 0xd9421f83e305fe 0x7dc0a98a1e85ff)) (q (w 0x22ac32e87d9093e 0x21c4226844110b2 0x54e1b2824d05fe 0x259c38f8ebf016d) (w 0x2de12686930d2e 0x226a17fc24d0e79 0x35a44dc83418682 0x54c3cd8365114a))) (q (q (w 0x9340f988b882a7 0x1c7c2b88d6486d3 0x54a05bc697016e 0x54e3ec836506d2) (w 0x1f4a19ec2a90679 0xf7645483699b2e 0xf721f2c9b91129 0x1c121eec153001e)) (q (w 0x9341dc857913e6 0x30b41d343e78ade 0x21d41f6c3e312b2 0xfb621f83ec87e3) (w 0xfb4587824d029d 0x53e007843f07e2 0x335c4dc83191139 0x227a1f6c43f10e6)))))))) (q (q (q (q (q (q (w 0xf1c66b89b90632 0x202c4ac43c7887e 0xf5421f83e319ea 0x3c1f1895919ea) (w 0x3afc4a843f1887e 0xef426081db116a 0x1a4c05b88eb12ce 0x111417a89b90d22)) (q (w 0x2c3c3d6824d08aa 0xf1c1f8886d107e 0x3141b2814f07da 0x53e1ee8153001e) (w 0x4da19ec1010679 0xef40fb82dd05b2 0x4dc05b89c0826f 0x1e7c203834d0fba))) (q (q (w 0x2a44e340b790c2 0x113422089b9016e 0x23ac4a28e06816f 0x359439187190c4e) (w 0x9346238b8d1566 0xbf417c897683ef 0x19dc336868b03ee 0x15e438281a70cea)) (q (w 0x15bc0c084e50772 0x1dfa0fbc24d03e6 0xd34055824d03e6 0x1f42055c0b7080e) (w 0x9340f980ab064a 0x1134203834d03ee 0x2372055c0b70882 0x1c00487690d8e)))) (q (q (q (w 0x7dc05582fd000a 0x11342208407069a 0x3141b2814f016e 0xf52002c3dd02a6) (w 0x3c1f1895919ea 0xcc2cf82ae800f 0x22444440098302 0x6c6bc81a08067)) (q (w 0x21a2044c3e319ea 0x2ae044886704fe 0x78443a89dd0eb9 0x1e3430088f70ed6) (w 0x604044886d10ce 0x35b404740898156 0x6c44340898112 0x39ac0b8838c8157))) (q (q (w 0x224c445856f0af2 0x33d4136801b0156 0x2ae007803307c6 0x219c05bc2a7192d) (w 0xd7c35680890156 0x4ec002843f0bb6 0xf5c6bc88868113 0x1f42055c3091112)) (q (w 0x227a062c7d307ae 0x31457888a907ae 0x12dc25a831f049a 0x1704247800f0156) (w 0x2ae0088cd70612 0x2ae055801b05cd 0x21d4062c60b0f95 0x134055814f8a86))))) (q (q (q (q (w 0x226002843f0112 0x2ae59f89471579 0x54e391869b0915 0xcc2b7824d0be9) (w 0x54c6b241a1801e 0xe4c016835b0776 0x3814632801f063a 0x15bc12685350342)) (q (w 0x54e443800f0066 0x1b7c33f829b08cd 0x69c72186171c0e 0x15e4382837d061a) (w 0x54c27280090772 0xcc2ed813b0ade 0x934423888b001e 0xdc2004c2291126))) (q (q (w 0x3d44c581590d22 0x4ec08082a9067a 0x14004808882a7 0x7de13f87d08013) (w 0xa6e2b78b2b05c2 0x382c0b88d731655 0x6941e0854f0116 0x740c087051522)) (q (w 0x61c24784b70536 0x180412684230ade 0xa6e0548adc8117 0x1dec0f0897f0cc9) (w 0x22c14d81810f3e 0x13da045c60104ae 0x1804211808b0782 0x2464b82a70117)))) (q (q (q (w 0x3c002843f0066 0x3c00a82268013 0x39c74c89a6802b 0x270450f869301d6) (w 0x1eac12681510f9e 0x221a113c04d0f22 0x1e44113804304da 0x224004804d08b2)) (q (w 0x1444488471116 0x54c4444227801e 0x89c03a8893001e 0x13443bf4153800a) (w 0x15640d48f30844f 0x2abc0e582df0eb2 0x1f1c12688031cc2 0xf044e241cb9b92))) (q (q (w 0x1f540e58535062a 0x12d400e809b1b92 0x26e007848f096e 0x7c4b388d50671) (w 0xbd47028c650d26 0x26e04d8535049a 0x1a442ac88eb03b1 0x1eac30f41cb879a)) (q (w 0x7643d5889483b3 0x3b3a04dc00f0136 0x378475f82711416 0x1a44349899d12ce) (w 0x22cc12682f502a2 0x22a412bc79f10c2 0x1164223800f0136 0x2240028009009a)))))) (q (q (q (q (q (w 0x56c19e409b82a6 0x1f4204dc1530136 0xa6e30587c70086 0x1dfc3c982e10b05) (w 0xd3415381930536 0x28c0e58dac8537 0xa6c42787d305c2 0x72e00784070b96)) (q (w 0x64c4548043113d 0x21843cf88b3054e 0xbb2021c00f0396 0x10c0ad825f00fe) (w 0x111c22c81530136 0x140448009009a 0x1f2c4758f108013 0x27040c38691091e))) (q (q (w 0x1c211860110ea 0x150c4338c97054e 0x2ba003c04d000e 0x3746938d790626) (w 0x335c4ac8cf5101a 0x1a021c00f07c6 0x462003c043029e 0x269c45a830305be)) (q (w 0x1a4c07288eb12ce 0x15bc0a88a1f0d22 0x224c445824d1382 0x116c114800f1112) (w 0x7da021c7b10f22 0x123c59582e11372 0x180421f856f030e 0x147a044c24d0846)))) (q (q (q (w 0x12bc0bd859911d6 0x24fc1e68a250d22 0x27a4224845b1562 0x213c3e987b505c2) (w 0xd34126800f0112 0x39441bf4089880e 0x24fc342863f0dfe 0x2a40c08ea312fe)) (q (w 0x22a443087dd049a 0x2b741a680890f3e 0x10c0078407009a 0x1ed430587a08113) (w 0x11743de845d001e 0x2dc02640898112 0x1ef2021c0890086 0x10c22e87b50536))) (q (q (w 0x10fc20380070112 0x1e004800f000a 0x219c1f18cf500d5 0x10c00d808e8087) (w 0xb6c16f84f88087 0x28a475f8ea3167e 0x3d4348867f0e32 0x224c12681010552)) (q (w 0x117403a800f1112 0x12a035c7b108b6 0xb5c17080151316 0x117440181010552) (w 0x12e0358b77009a 0x1ed422e82350099 0x132025c00f0096 0x12c3de845d16ee))))) (q (q (q (q (w 0x7f43d9404b80d6 0x325c026845d0113 0x1ac025825f026a 0x10fc00480070086) (w 0xe0c02a4007800a 0x1f6417080a31862 0x262e588591156 0xf8c71d89d30515)) (q (w 0x14003888f10e2 0xc9c19f889a8087 0x338c3ec8633091e 0x38ec1f181711856) (w 0x7c02188a51172 0x223c4388e3b13a6 0x22021c007000a 0x10c45b80050276))) (q (q (w 0x2600388b9000e 0x10e1268d411e21 0xd047038d411511 0x10c4528337159e) (w 0x1a5c47589670e3e 0xb844f486910d26 0x176c09d88590fb2 0x10e0038005049a)) (q (w 0x8940ca8b150101 0x139c05c8811003e 0x29a025c1b3050a 0x9442ae877702ba) (w 0x3c459583c10462 0x163a02ac48f096a 0x1c7c0f183770706 0x2cac34b8425095e)))) (q (q (w 0x276c3bb825113d2 0x22ac447843f00aa 0x1ae170813b10b2 0x3c40d782cb05d5) (w 0x92429282ab17f2 0x229419b8dd3053a 0x1f64035856d0ade 0x1c002888f0bb6)) (w 0x21c0110086 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354811519096),(1,8120885333),(2,968339897092644917),(3,1121514512769065013),(4,7932807082813543841845),(5,139102583947390),(6,8560325195777566638213),(7,2040039),(8,163),(9,15369674905),(10,1121514517064474665),(11,123155570753623),(12,68173210828825),(13,15101255893),(14,14631420108),(15,9798992004),(17,2454434024372717856418692415610905),(18,7220787912409712248560916889673734),(20,1032474032619023719061099290669),(23,139102516093015),(24,11073994836),(25,1139537160098857056),(27,1711537191580958773),(30,1117018615964434484),(32,13209129821303329726471),(33,76472490897711958946717749),(34,77380403053824951515848824),(35,123709756727446),(36,32039153918680209994088487),(37,1040457422433566760),(38,138555176222816),(39,77682818931132251730288692),(40,117656267989078),(41,2576175536713918152346536046403625),(42,41210631963679456762796958198935306280),(43,29139809804293),(44,571996609764312246751929106567),(50,123705595469864),(51,67707704918541697555562592),(52,84121834545192),(54,9195020328),(55,1121513415740956817),(57,84122438541352),(58,16711360552),(59,9195003944),(60,84122371432488),(62,9731907624),(63,10268778536),(65,138555177050236),(66,4612100396326914007069),(67,262466260059102798556430442500),(68,9187505455192693186588),(69,5132066191873631625711116079243305),(70,130302598054029),(71,136903425990740),(72,5903665252851260752018),(73,574461306762596789910957735976),(74,3984960646213588557860),(75,125905154768936),(76,138546787024920),(78,93394205601233060422672450),(79,9298275971834074013737),(80,896305396557455412),(81,69827377856543),(84,136904835055716),(85,4686022493257306193968),(86,15504023604),(88,76473118411319672397537488),(89,16711983156),(90,1008876143640313943),(91,139104932864040),(93,7748474770410060284051),(95,84122639949876),(97,86321663205428),(98,954832948380360788),(99,117107988783156),(100,1013422626637553797),(101,86321931657268),(103,84122639835188),(104,114852638899400974812323906),(105,117108257234996),(106,86321663098932),(107,9187437931436732219524),(108,1071984270166253608),(109,117107988668468),(110,5756068780064155664437),(111,8486461622547485261848),(112,954848893111279669),(113,8302034753246612103313),(120,9150598493086072537208),(121,1139537709519003701),(122,15237978979969111416935),(125,990909026882756660),(126,1031425479670136872),(127,1008922871139590228),(131,9187442423491420397620),(134,68727597604893),(136,1771072098453726347272),(137,549710364511162460422177718324),(140,15237978961275870044222),(141,309517049565681167479139983385),(143,548888),(144,125909182619801),(148,127556637466705),(153,3800421137434477273095),(155,17614238560736589261756676583962435609),(156,76472121976357778191696012),(158,114859760166774358537576493),(161,1008924528325951540),(162,69825297104949),(164,118209849327769),(165,1720444883556818975),(166,51682885181459),(168,238717171281371141),(176,9445746397716004700312),(178,67706635002884023475404840),(179,762603103169222970812621963268),(180,4686022490508392906822),(181,15237582618668124790806),(182,193520556744781),(183,113945870621596974534213698),(184,14429642884),(185,963840147366527017),(186,119697676230352540797616194),(187,2576128494084365708467332354031622),(193,1540278906820091926),(196,68177841807427),(197,4464562473632761446425),(198,139099831173160),(199,9298167937123553869945),(200,90718635196456),(202,125905155432488),(203,13578190807412156809261),(204,9150157083690224328752),(205,1860056472005099558),(206,75264081870705449968771113),(207,1026915284114505769),(208,626472923775819163824051453993),(209,959348642702131224),(213,15503130687),(214,11745419304),(216,11208286248),(217,15503515688),(218,127004801294376),(219,1040455223410811033),(221,1035923583015108649),(222,1117020816129425449),(223,4686036001307275018281),(224,139104932773974),(225,69827108929583),(226,6161784534403293888574),(228,125909182669013),(231,125906698272808),(232,2576138398512518230017650895224857),(233,576949578330818604807574724758),(234,6789194543930004275240),(235,101165338615860),(236,8412287323490620973097),(237,210015244501039),(238,8560118009300832550952),(239,1031441972680376372),(240,1333088032106160145),(242,38085074311363110877102110),(243,954832948380229716),(244,572004987136368669),(245,120960574529670),(246,127003861770292),(247,828752501658509364),(248,101166211055668),(249,572013784034836511),(250,102266259734690),(252,118209245290548),(253,1711437685778456605),(255,8322211925),(256,544993833457721369),(257,105016045478050),(258,136903559790678),(259,14094924879186719727699),(260,119995037722296143696961561),(261,8486502191232848289833),(262,572024230267830320),(263,9150157086440144207959),(264,68177841971287),(265,14094924830806597050415),(267,38388006958742391747002426),(268,8458787381582317729335089106812959),(271,792313664112031556765942472708),(272,572017631654445087),(275,5608382224286769029144),(276,2039848),(278,69823251536594327106273430),(279,9334737114967692730421),(281,175930383654953),(282,1139547605190885472),(283,69825498636373),(284,1040415636562034740),(286,118206560108584),(288,9335079443514820132892),(289,959350842195345448),(290,1040453574142926980),(291,1720550988039823407),(293,4686035992507154948113),(297,97318524297256),(298,4685936921013611995167),(299,45943830188782728188960809),(300,37480722248659472879042604),(304,1466420),(305,123159664861280),(306,12013690932),(307,125904350126132),(309,563017030408970281),(310,16711983144),(311,16712015912),(314,29058572333),(316,7140101464690230811781161137020953),(317,1040432680938971271),(318,846777896962129972),(319,139104932896993),(320,828760198978109492),(321,846777896961998900),(323,846774597487591476),(324,846777896022474804),(325,1040449725516628100),(326,15638241320),(328,15385134050510213914643),(329,472950223541132554774550478888),(332,32039854985043497655418929),(334,15638257704),(335,12415565864),(336,12416393268),(337,16711622708),(338,12416393256),(339,16711622696),(342,15938558897316706902041),(344,138546988941433),(345,981902929958592674),(347,1139528367697231896),(348,70125630574437980712411281),(349,1927610466415919174),(350,4685909894469320687647),(351,69827377856560),(352,68725181423645),(353,9150553420801753677864),(354,9298280535365206507668),(355,64382089098034530724585524),(356,206725099487356),(358,8389361709),(359,1603347994576175149),(360,139100905775156),(361,13134545706772720951337),(362,6491064351629503754819440832929817),(369,84122707066932),(370,1139536064412590180),(379,210564999929897),(383,55529901039657),(384,1139547059529613432),(386,855785096216633384),(387,1135024761962594390),(391,1459212463857246217),(392,202317522280465),(395,123159664394264),(397,127008022667304),(400,1031444175261311109),(401,69827377725481),(402,16711983257),(406,5608368711287790272536),(407,1468229558850871302),(408,124830114099704672834740264),(409,1040449725382819993),(410,7932928701998010933380),(415,4685936921015491280927),(418,169328347742227),(419,10268893316),(420,1564793),(421,9799016488),(422,876630),(423,8523364153082558611496),(427,101165137076277),(430,633901772900421572850433499272),(433,15053020595190753755202),(435,1026890542418264151),(436,1035897740129476661),(437,563006585048678441),(438,8412417927876459175964),(439,1612464595372122159),(442,14094924830806597419078),(450,959367886438342792),(451,64987621946021917253320836),(452,1121514519010517044),(453,15385147559110341468186),(455,8412152194057900466201),(458,207266465685566),(459,117108995465268),(460,999917325917560872),(461,1040432680938709032),(462,13209409044479287631951),(463,15238595941778422685775),(464,193520556761167),(466,138552828133500),(467,117108525670534),(468,9335178538108174434461),(469,117656267702335),(470,626472621876437205081214033961),(472,118210251923508),(473,36573917050352873504972804),(474,119996218165282677155110930),(475,6789149506826500636681),(476,4685927890723740713001),(480,15101280465),(482,1720497661725335583),(484,101712878960664),(485,572025879401029680),(486,4161232949),(487,16710942750),(488,118207633670168),(493,9298122839000980299817),(496,1540282755445891091),(498,1035953265466318889),(499,2576128494085657039105885321969668),(500,1139547610023633044),(506,186923486994517),(516,6788973842805157511255),(517,391835709650182152),(533,1445725305884565583),(535,9335174023513430991036),(537,1540284404982276118),(539,9445872504553489522901),(564,15237839337041427152983),(565,139102583947294),(569,1153060608130375893),(578,139103053717710),(586,1585320401255964703),(600,1860056472005165118),(605,8301863581822666064019),(606,14021128846212858519629),(614,572025879401316414),(617,2576128492271973256361501207535641),(621,8276203673190378826876190141726749),(623,118209849376915),(628,15436906723),(630,136904566620184),(632,4058770140507771895876),(636,37480722248663321169739820),(639,1139527816062410804),(647,1139536064345776180),(652,69827377725471),(653,563009332753801245),(654,1035945576267456614),(656,1612345298024521769),(660,572025878663045151),(673,116556286443604),(674,1139533859148005463),(677,828754151395762311),(685,2576175536713918192893777442152514),(686,1116968032187777040),(691,262470492332633250670230126598),(692,130307430326444),(697,990909028358987828),(700,495452590638014509),(703,8523413689382341042342),(704,131407009210574),(705,572025879065829438),(708,116556689252439),(709,117661972283513),(717,13208868674098198011987),(723,1153060607123234868),(727,229256563884085),(732,169332105977901),(734,21104030009140724628202379155176013868),(735,1139537163924217958),(739,8412287321291396669465),(743,208915598770235),(746,1139536064413335652),(747,69827377684511),(750,572025877991596063),(754,1603336999258169389),(755,846777896961876020),(759,1711437685778587740),(760,136903425425432),(763,38388006936221095813677142),(764,4706086072595375122592780919177269),(766,229256563826741),(773,69827377815583),(774,11364257324826392821813),(775,1769950938648330244),(778,175930383605791),(780,1823994134176776196),(781,3318039),(782,1842008532686258180),(784,229256563753013),(786,1878069769794920477),(787,3547445),(789,1783483730783207455),(791,3252489),(795,792374716341868812860834463797),(796,3514653),(797,76473819184907197804101684),(800,702645114753835061),(801,139102516387973),(803,3547417),(805,3318043),(806,3416349),(809,3383583),(810,3547423),(812,262473513614020486333089488900),(813,8560329705424642687109),(814,136347495678005),(819,3449129),(821,3547433),(822,1769972931565568044),(824,1783483730447679532),(826,1819512527466643500),(829,1657454962382864432),(830,14942340130748496445506),(845,3547457),(847,572025878931496991),(848,3252549),(851,13578406989543475290157),(855,9335169517714511872120),(856,1878068121400131634),(864,68725987065947),(865,5192923325414011220622115417030709),(872,454892702174224401),(874,3449175),(875,103366442385460),(876,3514711),(878,136901815468084),(880,69825901273155),(881,1139511871331672116),(882,495449291633590320),(884,136900204724276),(889,53332622934064),(893,3416421),(895,3481957),(898,33249260523574189116170278),(900,3449191),(906,436899746758729750),(907,828760199582089268),(911,3481969),(914,77380587498725151291490356),(915,1139514621251829812),(916,101165137297460),(920,572013783833624617),(921,118207634505854),(925,991280),(928,137454121820307),(929,9335065928322052685958),(935,101166815035444),(944,762603103169222970812622249990),(947,136901949448244),(948,196821105041475),(963,1026922426577354792),(965,1117012568181407864),(971,8523413688832585359526),(981,68726255165481),(991,8449437545957482864692),(994,140754199715892),(1003,32946955232168386186657838),(1012,96718751519596099962241090),(1013,68725651185705),(1016,139098758258740),(1021,562996686222655517),(1024,1116976830361927800),(1025,572025879065509929),(1026,1139511871331786804),(1027,17181909044),(1028,4685936921015491215398),(1039,169328750534692),(1043,626465669888815046177879900213),(1044,963839046646939696),(1045,959370087072161844),(1046,8449568153646620778548),(1047,16712007732),(1048,108210888704659154067439694),(1049,207263646523397),(1051,1932095923027591238),(1056,954846144130785364),(1058,968378385436033177),(1062,991294),(1064,8523816991),(1065,117658012811350),(1066,15034212557),(1069,1116972980930379896),(1094,38387896242240905932324934),(1100,13134536697925339521029),(1105,572025879065829446),(1114,210015244632123),(1118,12618036870511105556559),(1119,14647012049144898576388),(1123,1720444882952806462),(1124,1153045213960446097),(1129,3383639),(1130,3416445),(1133,4612235513113774637133),(1136,1720444884832018494),(1138,235303877705781),(1141,3383679),(1144,123709488226454),(1154,122060220833990),(1155,3121473),(1162,3416405),(1163,495455339148984400),(1169,3514721),(1170,2892097),(1173,3726521555206640369705),(1176,3449173),(1182,202318663221295),(1183,34088417624100),(1184,127557309071495),(1190,9150274193224595308596),(1192,262470492037476332793191841836),(1195,8120680465),(1203,3416373),(1204,1657393389731881008),(1209,69826169782320),(1215,229254952820777),(1219,3514709),(1220,9335178524913900683425),(1223,3449209),(1225,2629753),(1227,391842307055493139),(1230,3383655),(1234,101165136502823),(1235,229253879201845),(1236,4686036001307274756144),(1240,572025879065509936),(1244,6778429481),(1245,1117010915222388856),(1248,2621481),(1249,2621617),(1253,136901613223960),(1254,139102919499972),(1257,139102516387987),(1259,1008859098927800343),(1260,2621457),(1261,1013431976714281105),(1263,3137879),(1264,202317522370605),(1266,828750302903738501),(1268,175930383663135),(1270,684600476050317336),(1273,2150190453584585897409895756611588),(1282,1540300898059345987),(1283,1139538264443338957),(1295,3221430294),(1297,572025878662856733),(1298,4161183794),(1300,21475344425),(1301,68727664902206),(1302,68727664902192),(1303,208915598884909),(1305,4058770141607283441705),(1306,193520556818449),(1308,1787965337157812228),(1309,68725651447861),(1310,1117018059966947369),(1311,3375145),(1312,186923151433779),(1313,3449113),(1317,169328347521029),(1319,1261030437330010129),(1325,2629913),(1327,68725986992181),(1328,572025878663061589),(1331,7821991513130841833513),(1332,14610298737421724516418),(1334,14905541226990418698284),(1338,1333121018595975206),(1352,4058770141607484588068),(1353,2751668246),(1354,3481897),(1355,17181909221),(1356,1134975281656963095),(1361,136353669963860),(1363,175934209933462),(1365,21475172369),(1370,193520556679197),(1372,1044958823038181538),(1374,1720444884832018526),(1378,1720444880805060655),(1379,1564845),(1381,123709756727494),(1383,14430027923),(1384,262472305868950137102397882384),(1385,954810955395702807),(1387,16711983288),(1390,139104932921569),(1391,563017030140936221),(1392,4058770141607283441712),(1395,4686036001307274641446),(1405,828750302635278469),(1413,1720444885033271343),(1415,1035944471051493460),(1419,8438495061204280295303905735229444),(1429,572017632124321840),(1430,572013783833624624),(1432,1612349146651205670),(1435,572013783363747871),(1439,1657394489109307440),(1441,1932097572630618143),(1442,101167016493119),(1443,463924093772226582),(1447,208915733127260),(1449,954848893111279751),(1454,572025877991653407),(1455,1720444885033402430),(1463,1116962534630105183),(1467,139104932864153),(1472,954832948111769641),(1477,1720444883154198590),(1480,138003139313814),(1482,3088425),(1483,991273),(1484,136353669611561),(1485,24696938544),(1489,1585336894333083677),(1491,153933708468243),(1493,991249),(1496,136347965653055),(1499,963840147366527024),(1502,139102516822221),(1504,14647975838707683155993),(1507,108208011408953200889233509),(1510,195729983045699),(1511,25503432811),(1512,208915733127269),(1529,210015244607582),(1531,8120377366),(1536,21475876923),(1537,108312969494662),(1538,21475319839),(1542,10920927381589449711621),(1547,118210788769887),(1554,1819512527466668073),(1556,279249567927812104),(1557,9150584977888807780472),(1558,14430126215),(1560,69827176415294),(1564,1139540462862303419),(1566,1044962121573073032),(1567,112713230590085),(1568,572025878663118940),(1572,119688342092277903713206338),(1573,4685909895568832315421),(1574,1585335794821480533),(1575,37782953658532082238308398),(1581,127008492937366),(1583,127557309087877),(1586,14899929223),(1588,572013784034779167),(1589,436900847076155474),(1590,68916594074382001775976583),(1603,1612345298024800335),(1608,101166210342935),(1611,139104932864184),(1612,1035950524204638342),(1613,1540281106178498585),(1622,122060220809369),(1626,123324010841229073163264048),(1633,3763487110841554223108),(1646,202324166164528),(1647,9445872506202488479932),(1650,1603340847884836900),(1655,8120868931),(1661,262474421489161483201370275844),(1662,120960574529669),(1664,572025877857550365),(1666,123153826127968),(1668,1013430876867518624),(1670,1603336997177827369),(1671,8301863581822666064020),(1673,684616970469187608),(1677,1062977070777933988),(1680,4686036004055785652309),(1688,175926021529617),(1689,1724939137335443526),(1697,7449927747),(1699,1139527817807241369),(1714,202317522141225),(1716,127008022667411),(1717,4685968444013859700798),(1724,125908847091925),(1728,101165808427143),(1733,122060220711065),(1736,423386197285609494),(1737,572023678968258585),(1739,69825498357791),(1744,202317387915312),(1745,8120377352),(1746,17181909145),(1748,136345281011742),(1749,1153045214430617760),(1750,21475876895),(1753,1126026365982359730),(1756,16040730801),(1764,69825297031199),(1766,4686022490508124471376),(1769,127008694296791),(1773,1540300897656692758),(1774,2576128491667288936085707345477676),(1776,20670013493),(1779,193520556818509),(1780,83571407527960),(1781,9150292209824074612856),(1782,544757999374593286346489528452),(1784,12876304794493026664514),(1785,130857387729111),(1787,13909417048110218911785),(1789,32038674249289998237229062),(1794,14899929235),(1795,1387164214124494889),(1800,122060220833945),(1802,1697926886695206991),(1807,120960574496901),(1808,990909029970133125),(1809,12618144951404268347417),(1814,1720444885033345086),(1825,2150190453584401461496005454520324),(1826,1612345298226176079),(1834,197370861035621),(1836,15089828501747556081668),(1840,1720444885033345118),(1845,1819524075560099884),(1847,29059178527),(1855,1860056472005361702),(1861,1261055727171215367),(1867,69275071225879),(1873,169331569106985),(1874,25502392427),(1876,169331569106989),(1878,1720444884831682607),(1881,1585320401255981085),(1883,5756068766866458976280),(1885,1720444883556851799),(1887,169328347815977),(1890,20669964307),(1915,2535563671855448907461402672087084),(1916,1134975283939172377),(1917,153937466613785),(1922,136347898273877),(1923,13577299089739208851493),(1927,136347495702581),(1932,60479649857553),(1935,8412399899737007513685),(1938,7748194942240954539450896461873196),(1943,125352781717545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753145 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4410b88eb16bd 0xb840518dad079a 0x10c45b84470fb2 0x22e4003800910b2) (w 0xf2419a4009800e 0xf240808afb0212 0x123c32e40438212 0x3784562895080d7)) (q (w 0x209c438845b04e2 0x372421284af1c0a 0x216445587d905c2 0x23ac002888f00d6) (w 0x1a4c4b38ebf0d22 0x1c00487b91382 0x136410b8cdc8103 0x180c22582bf1bc2))) (q (q (w 0x259c38f8081116e 0x21644e086930d2e 0x223c004806b0f72 0x1c126843f000a) (w 0x226a040c0071172 0x25444528ea90096 0x37842cc8ead11c2 0x209c438845b144a)) (q (w 0x12bc47589671c0a 0x37243488693084a 0x22ac3ec82e11b5a 0x2403587b910b2) (w 0x1c0408005111e 0x12c30181608097 0x14447800900d6 0x1c45c8007087e)))) (q (q (q (w 0xb842478144800b 0x3844438404b8fb2 0x6cc1cc40818096 0x9dc33a88a502f6) (w 0x259c33e8ead11c2 0x1a4c2cc84af11d6 0x28940a283cd0d22 0x22ac3ec82e105de)) (q (w 0x112422d809b90b2 0x243dc804b0102 0x1c45c8007000a 0x39fc02482ba800b) (w 0x2638f867a800f 0x174c2aa8215000d 0x1b946b586eb1246 0x15bc2648dcd122e))) (q (q (w 0x2062bb85bc800f 0x2b82051ceb70f19 0x1424282854f09c6 0x317c1ad8327005a) (w 0xb8415e40a7863a 0x132c24a8136815f 0x3c3c44740b982da 0x24545208e06826b)) (q (w 0x11c00e413792ce 0x440fa414591e2 0x54e0088726829f 0xb1a0b0c0110e85) (w 0x44159416d8022 0x61e008863a82f7 0x37b20c9c0110e49 0x4455c41af8022))))) (q (q (q (q (w 0x78e00882028397 0x17e2050c0110141 0x4407d41f58022 0x7de008838681f7) (w 0xd3a0fec0110525 0x4404942038022 0x4600882b88127 0xd6c28483d30119)) (q (w 0x1dc18e81950072 0x16a46154039851a 0x26ec0a2806b140e 0x3841468039026a) (w 0x254201cc1350036 0x3ab475483f70616 0x167c4758967122a 0x1a4c25384af0b32))) (q (q (w 0x37241e68a250d22 0x1ae3ec82e11b5a 0x21c442c88ab000a 0xe444d81350036) (w 0xe0404340399172 0x4fc0a082b5004e 0x8ec349863905de 0x21431288e504a2)) (q (w 0x22dc45582cd0ff6 0x143dc8039004f 0xe609a801b10e2 0x142434b83bb0011) (w 0xc740ca82f306b6 0x1ddc00f825100ee 0x1544ed8c651c0a 0x16046f988a50ade)))) (q (q (q (w 0x1f64170828d0396 0x4d401c84831172 0x9cc78383f68013 0x1a5c4b389150e3e) (w 0xbcc2cc85970d26 0x276c3bb8251041a 0xa74452856f00aa 0x4d400d8871000a)) (q (w 0x2f1c09440778072 0x196a042c56f0b22 0x1c7c04288a5066e 0xbcc3488697133a) (w 0x38143bb801f04a2 0x1492042c9db18ca 0x15bc45283370366 0x1dc04280550ada))) (q (q (w 0x1f6417080091136 0xe409a84831172 0x57430180448013 0x188434989d90eee) (w 0x4d40028009116e 0x9641fb40098072 0x66c1038b3f034e 0x9342958039914a)) (q (w 0x156475899d09d6 0x72c2c08df30071 0x245438f8ebf00aa 0x1a5c4ce88eb12ce) (w 0x27a41e686910d26 0x176c45c87d905c2 0x4d400d8871000a 0xe62758009049a)))))) (q (q (q (q (q (w 0x260048005013d 0xe444d806b1171 0x216445580050012 0x2609a801b10e2) (w 0x1c6201cc0c100e5 0x1c64188405581ea 0x1642035c56f01ea 0x183202ac56f00aa)) (q (w 0x226c4b385630642 0x16a417a89b90d26 0x9340258cad048a 0x40402381b7003a) (w 0x6c43880270012 0x129c5964027800a 0x94404d87d905c2 0x12c35780e30eee))) (q (q (w 0x2382025c3730012 0x172c39f88eb1762 0x12c45b81fb00ef 0x6c43888a51172) (w 0x24080814511e2 0xc6c01388b88097 0x1ee400481350096 0x9c1618008804f)) (q (w 0x12c12681988097 0x12e452888f1172 0x24025815b0085 0xeb40084043804e) (w 0x1a441e08d310eee 0x40408c8047028a 0x11445c860305c2 0x2401387d902b6)))) (q (q (q (w 0x4602188a50096 0xb845a789071451 0x16a43cb88448087 0xa2c1a181b90b5a) (w 0xe4409c80bd1bd6 0x120c684878b0192 0x56c0228d690c06 0x374c1e08333004e)) (q (w 0x260048011026a 0x122008c24d03a1 0x148427c4027916a 0x35942c6837b0b3a) (w 0x22d40a082711d7e 0x23ac32689670e3e 0x1a443498697133a 0x116126856f1382))) (q (q (w 0x2412025c4830115 0x1214058817b075e 0x2ef418c8d79139a 0x8a4004408587c6) (w 0x21ac05787d2810f 0x1b84008408d801e 0x9340f987cb0ade 0x21404681f30efe)) (q (w 0xd3454b85350c0a 0x4612684bf080e 0x1f42046c00f07c9 0x23412681f31372) (w 0x2404380050022 0x191c13a82d48023 0x1f7405c86f70d36 0x14d4302808510ea))))) (q (q (q (q (w 0x12fc203834d152e 0x3cbc126879f10c2 0x2404380050022 0x26742cd83f28023) (w 0x359438d8719122a 0x381400f80a70776 0x1143d881a118ca 0x21444488670ade)) (q (w 0x93400785db0c02 0x21629a8a9709d6 0x21604283230099 0x22a046c2550f9d) (w 0x221c02287b30482 0x3c1f285db000a 0x321c6b240458012 0x15bc383871b1062))) (q (q (w 0x3dc088408b89ca 0x34341f3825500be 0x22c4b386fb068a 0x6a433686350d52) (w 0xee42bc8705034e 0xf942b780450302 0x934203834d001e 0x240438011010a)) (q (w 0x10c3e84045800a 0x214022804d0f56 0x440048087000a 0x9fc113879c8087) (w 0x22a022c00f0f2a 0x69c33686a9026e 0x1e4c1dc85790e0a 0x15bc00d878d008a)))) (q (q (q (w 0x93402187950f22 0x21c1a6800f000a 0x10e00884070012 0x11613f87eb1175) (w 0x27ca025c04b0011 0x339409f85550256 0x2a5437f863914ea 0x24fc342868705b2)) (q (w 0x12c3de8ea302a2 0x6043d5804d0fba 0x224c1268045113e 0x10c3cf88a910c2) (w 0x14203834d0022 0x160438009001e 0x8d2008c009064a 0x22543d588a706d2))) (q (q (w 0x10e03a800f1152 0x227c70389a514e9 0x1a5407a89670cce 0x93417a86910d26) (w 0x1d402181010552 0x1600480050022 0xaec2cb86d91179 0x2624c832902d2)) (q (w 0x4619484a91119 0x10e1be837709e1 0x12b471189df1cc1 0x37c4230404587b2) (w 0x10e1c180428097 0x7fc21284990095 0x10c33e8a6c8097 0x2cc41b78dfa80eb))))))) (q (q (q (q (q (q (w 0x1a6c358870904b6 0x1d643a887530656 0x17442138ebb02d2 0x10c2bc804b00ea) (w 0x20da042c56f09ca 0x21e0b482bb0b2e 0x732045c3290952 0x19ac37d8291004a)) (q (w 0x1c143ac87510352 0x9340c085d11d76 0x22c025808500ea 0x226c27285790086) (w 0xc04452856f0002 0x216445b81ff01e6 0x22e400288811156 0xa40c28b168003))) (q (q (w 0xa6412e89b11cd6 0x2746f0827104ee 0xa61b1867d07b2 0x220445c85d70fb1) (w 0xab2000c001000a 0x15bc3cd87d91cde 0x220407988a51172 0x410788b7000a)) (q (w 0x600288811172 0x162021c9df1bb5 0x9ec19d81b90b56 0x6bc40080c110b6) (w 0x36e40ee404b9c3e 0x3e4039405986b2 0x229423d804a80e7 0x1f6434f8b37116e)))) (q (q (q (w 0xe140af877704a2 0x2204090889b1172 0x223c03f82a5000a 0x22e2025c0011e1e) (w 0x1943dc87d903d2 0x22040008f0f111e 0x12e0258871000a 0x1664090892b1135)) (q (w 0x7a41708c3110e2 0x223c00087d9095a 0x1444088b91e1e 0x1ee40258777049e) (w 0x334400809080cb 0x1d6180864313a6 0x1f6403a824b116d 0x14440806502b6))) (q (q (w 0x3c3c44780010096 0x28f2032c7771172 0x12c00283010242 0x2160008f0f111e) (w 0xc9c29580531149 0xfdc184835306b6 0xf6422e88e5130e 0x1eac44d812110e2)) (q (w 0x21643dc8085116e 0x220445c804b1156 0x3c3c44783d3000a 0x14e000806500f6) (w 0x40028075116d 0x1d42ee87d880eb 0x220445c804b00a6 0x223c032815f000a))))) (q (q (q (q (w 0x1faa000c0011e1e 0x1fac114404b887e 0x140e0888300a7 0x70444184570002) (w 0x18f2032c001000a 0x227203ac10f02d6 0x203dc79d0026 0x28e426d40858452)) (q (w 0x2ad407780e91cb2 0x24450288608123 0x234c38f89231736 0x287c34886970d32) (w 0x21402b824d1382 0x246276889e80af 0x26e3ca80131129 0xca41df819712a1))) (q (q (w 0xdd42c882db0b32 0x2cb42b78ebb157a 0x12645f981db0136 0x23ac4b3871f0122) (w 0x1a443498697133a 0x3c4dc824d1382 0x15c2f88229023e 0x15e032800103fe)) (q (w 0x15c000845700a5 0x15e077817680a7 0x19624c8075029a 0x9342b782210f41) (w 0x3c3da82290f7a 0x14c00287af0002 0x224c074805680a7 0x211c114824d143e)))) (q (q (q (w 0x21dc00788891116 0x14c0008005062e 0x15e429878e80a7 0xdd203ac4a9189d) (w 0x155c4ce88eb1bba 0x270451686910ab2 0xb7c16d85cb049a 0x1e41c2409f9006)) (q (w 0x2af4054407982be 0x37447587410b92 0x26e47108691112a 0x13642478c991382) (w 0xfa423986410782 0x2b745bb800508f6 0x3c3008a9709d2 0x29e02980010452))) (q (q (w 0x8a405389b90ba9 0x1343008005152e 0x29e0298001097e 0x2a600287fb10c9) (w 0x14d43f5843f03e9 0x144298879015f 0x2ba058c7ab0002 0x3c04d88950212)) (q (w 0x350c721409b8f56 0x97467d85150a22 0x9c475f8ea50b3a 0x117c4ce896711aa) (w 0x1fac34886930896 0x2be12682f502a2 0x175c3e88325044d 0x26c3d580af0122)))))) (q (q (q (q (q (w 0x29c02980010162 0xb04435409b810a 0xb042f840b1801e 0x26c05480b1015e) (w 0x404280a7049a 0x2a6350830e8137 0x41538ad70111 0x27a044c09b014e)) (q (w 0xf041a887bd064e 0x1ebc29a81c90632 0xdb43db87a9000a 0x1ed404480a700a6) (w 0x14e000800f0136 0x5440998ebf02cd 0x200c16f83250efa 0x1eb41ec87bd013a))) (q (q (w 0x2241b6824d00a6 0x1ed43d487b7014e 0x3c002809b0f5e 0x70444140538002) (w 0x1c541dd89408113 0x26e18c82c5074e 0x3c321819d07c9 0x1b6415d409f8912)) (q (w 0x25cc03282fb140a 0x2a4c74b824d0932 0x140448053013e 0x32d2032c0850002) (w 0x1bec469871b0866 0x9430e82ff0df2 0x6044cb811100be 0xec0ce889d09ca)))) (q (q (q (w 0x9340ff81eb19fa 0x3c4538b4710ba 0x26e29a809a80bf 0x943808b430fb5) (w 0x6044cb811100ba 0x121c04d889d09ca 0x7fc029805f087e 0x3c453885d049a)) (q (w 0x9600080050112 0x9202eccfd0339 0x404480651532 0x3aea012c085000a) (w 0x2a440d387d70086 0x6041dc808b0e0a 0x17444988870ade 0x22240448847049a))) (q (q (w 0x1342448005001e 0x14c01289d70002 0x21400080050112 0x351c32180d6804b) (w 0x4007879501be 0x351a021c0530276 0x1dfc066805f81ae 0x93402981f30c86)) (q (w 0x40428043062e 0x17a021c025000a 0x190c09d879f0346 0x401280530086) (w 0xffc67e80d68087 0x2a4315405f819a 0x1bec69881cd05a6 0x1bdc376869b0cd6))))) (q (q (q (q (w 0x10fc3ed849b098e 0x2542a9855500be 0x7fc03787790786 0x22bc12680050112) (w 0x604000800f114e 0xc5c021879d00f6 0x140298085004a 0x9407f8d90804b)) (q (w 0x14000808903fe 0x2240ff802515a6 0xada021c0050002 0x21cc0218065811e) (w 0x404481ff004a 0x36ac3614025800a 0x120c2178437028e 0x1b443bd40438c02))) (q (q (w 0x17242a780ab113e 0x123c0a383a919be 0x23241e084d909c2 0x93456e804308e6) (w 0x3c25f80330906 0x2dc1f481090c02 0x402980250106 0x9405b80828117)) (q (w 0x954005408f8002 0x23c54b85d50f96 0x2240ff808b107e 0x3c25f8033000a) (w 0x4041860100a6 0x52c3cf408b804a 0x1e4c4bf87510efe 0x2dc0668add0086)))) (q (q (q (w 0x3c25f803307d2 0x20c04580650106 0x1404481ff004a 0x2012c0530002) (w 0x12c02e4033879e 0x141ed88790087 0x942ed80530002 0x9e477d87c68097)) (q (w 0x235452189231d4a 0x270434986950d32 0x12e04280250096 0x17424380670589) (w 0x12c2ed87ab110e 0x40298025010a 0x15c4f683168097 0x19e00987d080cb))) (q (q (w 0x19c002804b00c9 0x126c04280250f56 0x140258057062e 0x1eac021879280cb) (w 0x2aac49284c68087 0x17c3b8843f0786 0x194021801300de 0x14c00080850f56)) (q (w 0x140258317004a 0x12e30587cc8087 0x1eac44a81d9113d 0x94007808500ba) (w 0x14c021847d0002 0x17619288948087 0x213c450811b0fa5 0x1164014405f801e)))))))) (q (q (q (q (q (q (q (w 0x172c0088a3b088e 0x175c3ea87c707b2 0x14025887a8023 0xa6000800f004a) (w 0x9340148b5d0065 0x299a019c025010a 0x10c01480330022 0x21aa008c025010a)) (q (w 0x95a014c00f00be 0x21d451d8459088e 0x42400888850052 0x940428043000a) (w 0x1743ca40118002 0x34ca014c7ab001e 0x3774792817f19f6 0x3afc13b859d04ba))) (q (q (w 0x15bc2e5809d04e2 0x9344d882db05be 0xcc6ee838a8067 0x144409885570e0e) (w 0x39ac195864b1466 0x3afc2ce825d0ec2 0xb7c170856f04e2 0x27412689b105b6)) (q (w 0x3aec03a8b3e8067 0x1d1c475871f1cc2 0x3a94019405d8e7e 0x26c416f82db00ba) (w 0x47c12685f10052 0x1eac00880570122 0x4ec0008005010a 0x6021802500a6)))) (q (q (q (w 0x279400f83470975 0x160ad82a91b02 0x229a008c4910d81 0x196413b40258b7e) (w 0x12428940299bc2 0x3bec3e840338a22 0x14e10080008087 0x70a02ec0030659)) (q (w 0x224202fc0010426 0x16e401b40658a8a 0x43c01f8da2806f 0xfe2dd87390c8e) (w 0x3da033c3c11879 0xd34029406f9d8a 0xd2c101883e80eb 0x210c19b8acf19de))) (q (q (w 0x1d603a8001109e 0x403a822f1df1 0x2165cb800080eb 0x8441a6407580ea) (w 0x19d430d806e8117 0x378413a8bf7007e 0x42db87390c4e 0x1cb4475899d00be)) (q (w 0x22c2db8851080e 0x14a01fc0750002 0x4045803f10c2 0x40178050807f) (w 0x17e428846a80a7 0x14e01f800100a6 0xeca037c21110f9 0x191c08a87cd1496))))) (q (q (q (q (w 0xbc2db87390c4e 0x210c000806f0002 0xfc029800b005e 0xac4000403f8002) (w 0xfe01f88bb007e 0x342029c28d1a35 0x47528d970f8e 0x14c2a8889e80df)) (q (w 0x207c2e781790a9e 0x1cbc46a87390c4e 0x1d600088750b6e 0x1d40f280230001) (w 0x1cec09e821500de 0xfc52f82ef1d4a 0x235439c86270d36 0x8e00085b70e5e))) (q (q (w 0x1be24b839d0991 0x235439c8627006d 0x6c3e540378e5e 0x1034077832e80eb) (w 0xd8425183df1bb6 0x23545e8818a811f 0x24600085b70e5e 0x15440bc80530085)) (q (w 0x191c2d782770a9e 0x16dc39c872f0c4e 0x244000800310ea 0x21440004043807e) (w 0x1d603a87cc80a7 0x91c014405380a6 0x269c475827709de 0xd3434d86270b5e)))) (q (q (q (w 0x1ce4397872d006e 0x14c00085b71066 0x4682803f0086 0x6c44240298046) (w 0x20cc34d821e80a7 0x16dc5fb8739006e 0x14c43a87dd0002 0xa445988611126)) (q (w 0x21401f80230086 0x4428879e8047 0x2542011c0230efe 0xa74033402980de) (w 0xe5201bcdd300fe 0x2eac3b8403f8756 0x10e2da872f0bfa 0x49a029cbab0ef1))) (q (q (w 0xe601181230072 0xa940d989c303b9 0x42db87390d36 0x19e14e802300fe) (w 0xe201fc03f0b6d 0xe6011838500e6 0x47c0b784530c6d 0x189c34d80230212)) (q (w 0x248c5e783a10e72 0x44397873711aa 0x46000802f0b6e 0xa9403c80130085) (w 0x8c000801104c6 0x8c0ac818e8023 0xb643ed40138002 0xbbc55a85e512a2)))))) (q (q (q (q (q (w 0x4c3dd8eb30e76 0x42408f84bf00de 0x1cbc37d84e50046 0xdbc39b892311a6) (w 0x267401287390d36 0xbc03385b50e5a 0x1e402940138002 0xa9401c801304c6)) (q (w 0x424008808b00f6 0x46000802f0046 0x440008051110a 0x4e00085890023) (w 0x44000800303cd 0x17c00940398026 0x40088039074a 0x4c01f88848027))) (q (q (w 0x17c44240398002 0xe400883a50026 0xd5c00040118002 0x440118101054a) (w 0xa5c0d682e88003 0x9a41f584df0176 0x604280008023 0x319461684d506b9)) (q (w 0x40417140138782 0x1f14154804e8047 0xa3404940398002 0x73c14f8261012e) (w 0x32445fb403f8002 0xa02021c1ad109a 0x13e0008265018e 0x1e3a01fc1b1007d)))) (q (q (q (w 0x8a029c00103be 0x368a011c00101a6 0x1a6c14f82f5076e 0x17e00085b70e72) (w 0x20b4027803f003d 0x404b8261053e 0x16ec39c869b1382 0x400d8142807f)) (q (w 0x401f803c8037 0x3c414887a807b 0x13e0d28b44807f 0xf600080b30079) (w 0x222033cc39029d 0x413e406f83fe 0x1e6000828080e7 0xa1a03dc0010505))) (q (q (w 0x414440858002 0x24600080be8117 0x33a049c001018d 0x406d40958002) (w 0x27600082608137 0x253204fc00105a1 0x436b40a78002 0x2ae00086dc8153)) (q (w 0x1b8a057c0011395 0x437440b18002 0x2de00087168167 0x1d3a05cc00102a5) (w 0x41c740bb8002 0x2fe000816c817b 0x1e1a060c0010ecd 0x42f340c78002))))) (q (q (q (q (w 0x33600087be8193 0x99a067c0010b4d 0x40c340d18002 0x36e00087f081af) (w 0x201206ec0010e51 0x40c940df8002 0x38e000880681c3 0x20aa074c0010a1d)) (q (w 0x405640ef8002 0x3ce00081f0815b 0xe5a050c0010141 0x411c40f58002) (w 0x3e6000882e81ef 0xb8a04cc0010131 0x427f40ff8002 0x30e00080c2821f))) (q (q (w 0xa8a088c0010541 0x406541158002 0x34e00080d28197 0x35208cc0010ae5) (w 0x408940d58002 0x25e00080968227 0x62083c001020d 0x40f640198002)) (q (w 0x48600081908237 0xa7a07dc00101f5 0x40fc41238002 0x4a600081ee824f) (w 0x3f2098c001039d 0x40eb40fd8002 0x4d6000818c8267 0xe2209bc0010479)))) (q (q (q (w 0x412141398002 0x600083b08277 0xc02026c04d116d 0x220209ec3a500de) (w 0x9c0cd413f840a 0x9e475856f0962 0x3940a0c69b154d 0x2742db8bf70e72)) (q (w 0x4a400f41438246 0x346091809701a2 0xd2414b851907a1 0x48c04e879b0f3e) (w 0x7a094c13701a2 0x3f404e80cd0186 0x2ec05c40c38246 0x1e7c428809907a2))) (q (q (w 0x34409881230286 0xac0fe40cd826e 0x6b405d82951376 0x27406688b70172) (w 0x48c07e8131012e 0xf405181288057 0x28e09b80c301a2 0x2ec14a884103f9)) (q (w 0x25c04e803d035a 0x33609180fd0262 0x33405c80c510e5 0x2b401e886b10ea) (w 0x1dc5a740c58262 0x22943dc845d1172 0x31401580a30286 0x2b409b80c304da))))))) (q (q (q (q (q (q (w 0x14c02180b88057 0xf40ff813d074a 0x31401581230262 0x1474025858a8087) (w 0xac056803d0006 0x752025c043018a 0x1a40d8830503c6 0x48c04b809d01a2)) (q (w 0x1143ec40698262 0x2b44528043018a 0x1a43cd802b1102 0x9b402588b90096) (w 0xaa021cb950057 0x2b5a022c03d1732 0x116022804b822a 0x159a021c0430b69))) (q (q (w 0x6a459f859106f2 0x12bc0cd84b10e3e 0x2cac34886970ba2 0x93417089e9041a) (w 0x22943ec80698ade 0xd34056804310b2 0x22e203bc02b080e 0x1ee2021c0770086)) (q (w 0x12c02140779a02 0x8840ff8b0e8087 0x14c056803d16ba 0x25e015824d0086) (w 0x14c01e8f0510e9 0x14e02580970086 0x25e4328d9310e1 0x4f2005c00b0749)))) (q (q (q (w 0x263c2db88a51362 0xb8404b89e90d2a 0x14c02180ad007a 0x5d204bc02b049a) (w 0x235452181831782 0x1a44349869511a6 0x22ac4e083d901da 0x2214005800310b2)) (q (w 0x10c01e809710ea 0x2e025802b00a6 0xae00580430f99 0xac022800b1b51) (w 0x8c6f4400b8096 0x24c04d801e8057 0x26c0908078807b 0x24c08180dc8087))) (q (q (w 0x48c09b8043003e 0xa940b24045813a 0x11405e802a8097 0x1e6a00dc01b0016) (w 0x8c00d888f017a 0x6e551800b008a 0x6c015c0511101 0xf440a087388037)) (q (w 0x11604e88510b6e 0x4940488095003d 0x48c028c10100fe 0x4443bf4053826e) (w 0x1f42022c851008a 0x82c079407f8016 0x246088812718b6 0x2a4049cac7033d))))) (q (q (q (q (w 0x49c06e80b9012a 0x25e00581110002 0x3134051cdad0031 0x1cdc49187390d36) (w 0x113c2f740a98b6e 0x2a425080190fa2 0x2c2db872f11aa 0x262022c01b008a)) (q (w 0x2c400f40a9812e 0x11468240ad81be 0x30e029879a808b 0x1e6c08080cb01fd) (w 0x288c08080a8818b 0xb5c06180c50f72 0x22da054c79b0002 0x48c05687d90a52))) (q (q (w 0x2dbc62540c3826e 0x2f406187b91762 0x6c022888f0152 0x22a00dc02b0016) (w 0x3bc00f809b0242 0x11630280e28057 0x7da045c2290035 0x37204dc09d0272)) (q (w 0x2d4c0dd40a98202 0xf4407980dd0176 0x31607280ba8187 0x18a066c0cb0151) (w 0x71c44c83110c5e 0x198c37c87191892 0x6942a9819b1012 0x5e407982d71522)))) (q (q (q (w 0x1cc0b8803b0182 0x26404f80b1015a 0x5404d878d0ab6 0x934272856f013a) (w 0x2bc06687930f2a 0x6c007811f069a 0x22c05e800b0116 0x215463640638016)) (q (w 0x6ec05087710776 0x244079806b00aa 0x93408081270152 0xe404580af001e) (w 0x2c00d8da50c0a 0xb5c24781c48073 0x404000809101e6 0x6c04580af0072))) (q (q (w 0x26c63480c28073 0x18c0078039002a 0xe600d808b015e 0x369408080970c09) (w 0x22c00780390f2a 0x2c04580bd0036 0x22c03487ce8073 0xe4444888b108e)) (q (w 0x1e3a01cc01b001e 0x214c43b8055817a 0x6c2d8808b0072 0x4cc00f401b8016) (w 0xa9444a811b0276 0x2e401540398016 0xae09181ad0362 0x18e0058a6110d1)))))) (q (q (q (q (q (w 0x1ae6f383b514d1 0x126411f84d30de5 0xb7c16d867080e7 0x2462e98c308117) (w 0x290c4918b8b00d5 0x1a5434c842b11d6 0x24433882330d22 0x2460398499029a)) (q (w 0x126410480730116 0x2c2a039c8ab10b2 0x17ac08c408b85ee 0x2cc05b807b033e) (w 0x2c0718115013a 0x248c600802880f7 0x1d5c34d86d50e12 0x110c79287590ea6))) (q (q (w 0x21b441f85431882 0x236c135808b046e 0x16c400d849900c6 0x1743cd40298b96) (w 0x36c1a3804a80bb 0x10c02e809901a6 0x12e00d8123013a 0x2c44d82e51139)) (q (w 0x22e198802480c7 0x22dc16484090e5a 0x1fa204bc123080e 0xefc34886eb1746) (w 0x126400384690012 0x157405240098246 0xeec07082230456 0x13240b18777087e)))) (q (q (q (w 0xa543758a35098a 0x1ee400488a50662 0xac09a88591156 0x42404b802f019e) (w 0x181c24c81230096 0x6c2038063013a 0x142c0de800c8013 0x1a4a006c00b080e)) (q (w 0xbc43ec86910432 0xb400688a50356 0xbc05b8179033e 0x26406980f50222) (w 0x27424c811f00ba 0x2c126840700c6 0x1aa475d808e801b 0xf841cf860f00d6))) (q (q (w 0x23ac4918e8b181a 0x1cdc323866b11a6 0x217416487390e5a 0x9344b9840700c6) (w 0x1cc3dc402b8932 0x34015802f019e 0x2600d86070012 0x101c09184090115)) (q (w 0x21c42dd872d1702 0x6c24c81ff0012 0xe406384088013 0x2c24c889b0f26) (w 0x1cbc46a8bd0801b 0xd1c07f402b8b76 0xac3cd80a70276 0xfbc004801b001a))))) (q (q (q (q (w 0x2c2e3889a801b 0x6b45a284cc805b 0x27409187b9017e 0xb42a8802b15be) (w 0x172c00d8499001a 0x2e5c44d400d8012 0x6ac266402d8016 0x6fc2a8802b114a)) (q (w 0x6c0068499005a 0x3484438400d8012 0x226c0018868805b 0xac016402f8016) (w 0x24006802f0aa2 0x1ea004c01b0932 0x24c055400d81a6 0x41c16b8730805b))) (q (q (w 0x101c006879500f6 0x264114800f0932 0xbe1148008801b 0x1ec59582d7020d) (w 0x101c2b78109049a 0x296c1da40398932 0x41c16b809105e6 0x1ed4126807b029a)) (q (w 0x101c01c88a1109e 0x3a4084800f0932 0x114017800b001a 0x112006c0090036) (w 0x36004800d0bb6 0x77201cc0b900cd 0x15a401c81ad04a6 0x1f42628355087e)))) (q (q (q (w 0xeec193876b0dd6 0x1c0438f1908d2 0x1264153826f026a 0x3c587886d074a) (w 0x16c4037854310d2 0x3400d84070012 0x11a451f40078016 0x1bc2a18007022a)) (q (w 0x16c400d8499080e 0xba003c00d0012 0x2400680070052 0x22240468228800f) (w 0x211c032888f001e 0x2c003801b110e 0x6c00380b48013 0x2cc40278e2c801b))) (q (q (w 0x15bc004899d11d6 0x274443800f1112 0x1c006888f022a 0x1cfc5e8400d8016) (w 0x1c4438009001a 0x2c1b340078016 0x361e880ba8013 0x6e08981170841)) (q (w 0x21c403b80cb1a1d 0x8c08081111762 0x6cc6d94023800e 0xfac08184df01ae) (w 0x4dc09a80c9003e 0xa6005809d0246 0x7a017c03d02c1 0x87459540118022))))))))) (q (q (q (q (q (q (w 0x18643388c251852 0xe617080eb117e 0x1dca022c13700a1 0xdc0af88a512ae) (w 0x15a01bc0070292 0xde170803710a2 0x1d6c1e0807d06b1 0x255c19b8dd3053a)) (q (w 0xdc3c7879b0f2a 0x6ea01bc00705c2 0x51402380f70026 0x14c054811d01e6) (w 0x1c0a48101024e 0xdbc01340138222 0x1f3417080370d4e 0x1ce434d8111069a))) (q (q (w 0x1cb44ce872f0df6 0x21e42da87350e3e 0x4e00981730016 0x362c5c889890a95) (w 0x2e404a80a1003e 0x49c054813301e6 0x9e08880070202 0x4e013801300ad)) (q (w 0xa405c8dad0019 0x1ce434d8d130246 0x4c3c7879b0b6a 0xb5c4268022801b) (w 0x154418340138002 0x3404c887900ae 0xac3cd40238016 0x26401180130f26)))) (q (q (q (w 0x6a006c00b001a 0x11456384d5033e 0x2a40e980950142 0x3c0808001024e) (w 0x3e40718115013a 0x160a009c00b000e 0x2cc40d2829505ae 0x1e4c3ca856f1caa)) (q (w 0x45464b80830026 0x3c2d88057013a 0x360058007001a 0xdbc35388b50065) (w 0x1cbc37d856f09ca 0x1c7c39688eb133a 0x32009c5b50e6a 0x8e4c9801b8146))) (q (q (w 0x42c090805b03f9 0x2ec14a80e51376 0x48c01480b9035a 0x23c41164027813a) (w 0x2740828c2d0372 0x305c01c4033800e 0x18452780e501ce 0xdc1e28420806f)) (q (w 0x784527817d01ca 0x15fa01bc24d181a 0x1e42d480b9051e 0x300c01a841b010a) (w 0xd4c0788145003a 0xf0404e8071187e 0x2b3c019801f1596 0xdc3bb401d800e))))) (q (q (q (q (w 0xd3403488a5003a 0x2f1c33388eb10b2 0x9c348899d1136 0x13400d86951486) (w 0x1c011800d097e 0x3601187d90016 0x385449e8ef700e9 0x28bc03f85510bde)) (q (w 0x235438f8c01179a 0x1cbc39a869b0df6 0x1c2da88510e72 0x342e585db069a) (w 0x3bdc3e5401b8016 0x172c5d88a2a803b 0x2c00fc89b0aa2 0x38a006c00d0036))) (q (q (w 0x1c00dc0830c02 0x225403487d08047 0xd34114800f1096 0x25a2013c00b001a) (w 0x235438f85ef0102 0x1a4c34b884f10d6 0xf2c17086151352 0x72019c24d0aa2)) (q (w 0x1da42fb85210746 0x13944518e55037e 0xcc12685510796 0x26c01385cb04d6) (w 0xd341148115002a 0x1f4c006800f0046 0x26c013826b0066 0x4541a68229002a)))) (q (q (q (w 0x3400780230b96 0x4c1cd887a801b 0x22042da87390d36 0x3443e88790112) (w 0x560058123013a 0x2c00688790056 0xa5416b8a2a803b 0x15bc72a8b31034a)) (q (w 0x172c2a8801d027e 0x3443c8123002a 0x220200ac00b013a 0x541268089176e) (w 0x345db401d801a 0x2202013c015049a 0x93400e8027007e 0x37da006c00d002a))) (q (q (w 0x391475d88b50fae 0x2674475836f0026 0x16d439c872d0d36 0x16c403182110312) (w 0x4e00684070ade 0x5604e81230735 0x342038013004a 0x240064013972e)) (q (w 0x26009802b0026 0x6d419d805901b1 0x122009c06d053a 0x4b410d87d713c2) (w 0x1c7c0aa8157025e 0x1d643aa83290caa 0x15bc0a5833f1012 0x226c42c88ab114a)))))) (q (q (q (q (q (w 0xb84256810f0f72 0x11ec07d805d01da 0x7fc43881230fb2 0x2400384bf009a) (w 0xba00ec00b001a 0x7409180070026 0x12fc02681ff10e2 0x4e0068009000e)) (q (w 0x216445282550031 0x11ec07d805d1136 0x340ff88710026 0x1c25f8009009a) (w 0x330c20a401d8016 0x5544638c0d0256 0x194c46988eb0cce 0x18542ba86910d2a))) (q (q (w 0x12b417080ed0442 0x142c00c824d001a 0xbc3dc803b003a 0x3ec02e889b01d2) (w 0x21c425f804d08f6 0x1c004800d03fe 0x7a003c00b0026 0x1e00580070012)) (q (w 0x8a400340098046 0x69457387d08027 0x2744d882d7052a 0x9345ae8007022a) (w 0x2c004800d0026 0x2d74003800f0fa6 0x240068013049a 0x2212004c79f000f)))) (q (q (q (w 0x1c0918009008a 0x34c1a380dc801b 0x48c04e80430012 0x26003800d0b12) (w 0x1e401e81b100bd 0xfbc091809d0062 0x2d12006c009000e 0xa405c82ef035a)) (q (w 0x42009c123013a 0x4dc06a81230e66 0xb3c3384011800e 0x301400880211472) (w 0x4343de87dd174e 0x1041b780131176 0x1a6c32386fb133a 0x1ce4397872d110a))) (q (q (w 0x227c2db84e50006 0x3443a88b310c2 0x22e400580070012 0x1c4544003800e) (w 0x1c45c8003002a 0x1d1449883f48007 0x8a400140098bc6 0x262a880088007)) (q (w 0x21d401880f50f3d 0x2e5c001400d800e 0x2e40628a1e8023 0x45407180ab0c0a) (w 0x93401880111172 0x360018007001a 0x4600880071171 0x227a006c00d0036))))) (q (q (q (q (w 0x3c454886106d6 0xc003800d0022 0x12f4568400d8016 0x4e2a88da10b26) (w 0x5600180610815 0x235438f8c9b0025 0x1a4c34b88d30df6 0x93400a89c10d22)) (q (w 0x25401640138006 0x409380a90172 0x1e7c1548da50c0a 0x442038893017a) (w 0x6003800b0006 0x45464b836b0105 0x218444f88a90002 0x2c0018011001e))) (q (q (w 0x126c6354001800e 0x16c442983d90fa2 0x44000806f089e 0x214a007c00b001a) (w 0x1bc22785b10012 0x3c00680110002 0x42d88853002e 0x3c7c43c400f8022)) (q (w 0x2c0078001110e 0x2c02a4015801a 0x113c00440178006 0x34008800100de) (w 0x1f3a004c001002e 0x211c18b88770026 0x3c00a80091116 0x34008800100de)))) (q (q (w 0x1c00088848013 0x2c003889e801f 0x428d806e8017 0xe00680030022) (w 0x143cf80130fb9 0x21842a880030f7a 0x12fc000806f1166 0x44004800b001e)) (w 0xd000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  intro h10 h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h64 h79 h91 h100 h108 h122 h123 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4008,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1103 85),(R (R Z2167 u108 108) u122 122),Z3302⟩,⟨⟨Z188,Z4130,Z188,Z188⟩,(R Z1336 u122 122),Z2370,Z3564⟩,⟨(R u91 Z548 91),(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122),Z3782⟩,⟨Z898,(R u37 Z1912 37),(R (R Z2853 u120 120) u127 127),Z3920⟩⟩,⟨⟨⟨Z35,Z4031,Z35,Z35⟩,(R u85 Z1156 85),(R (R Z2221 u108 108) u123 123),Z3331⟩,⟨⟨Z402,Z4148,Z402,Z402⟩,(R u91 Z1423 91),Z2392,Z3635⟩,⟨(R Z613 u108 108),Z1757,(R Z2642 u123 123),Z3830⟩,⟨Z933,(R u37 Z1961 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4082,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1194,Z2330,Z3434⟩,⟨Z489,(R u85 Z1490 85),Z2437,Z3690⟩,⟨(R (R (R Z697 u10 10) u16 16) u30 30),Z1810,(R u37 (R u21 Z2716 21) 37),Z3874⟩,⟨Z995,Z2026,(R (R Z3100 u122 122) u123 123),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z158,(R Z4101 u127 127),Z158,Z158⟩,(R u121 (R u91 Z1265 91) 121),Z2350,Z3506⟩,⟨Z508,(R u32 Z1563 32),(R Z2487 u108 108),Z3746⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 Z1879 37),Z2778,Z3899⟩,⟨(R u21 Z1044 21),(R u57 Z2080 57),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4015 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1108 85),Z2185,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z288,Z4134,Z288,Z288⟩,(R Z1340 u122 122),Z2374,Z3570⟩,⟨Z565,Z1712,(R Z2593 u122 122),Z3787⟩,⟨Z903,(R u101 Z1934 101),(R u56 Z2875 56),Z3926⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4037,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1168 85),(R u37 Z2284 37),Z3341⟩,⟨⟨(R u1 Z420 1),(R Z4153 u127 127),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u91 Z1430 91),Z2399,Z3644⟩,⟨(R Z617 u108 108),Z1782,Z2675,Z3837⟩,⟨Z946,(R u37 Z1974 37),(R u121 Z2942 121),Z3947⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4086,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 Z1198 56),Z2336,Z3445⟩,⟨Z496,Z1533,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3710⟩,⟨Z713,(R u100 Z1847 100),(R u101 (R u85 Z2742 85) 101),Z3878⟩,⟨(R (R Z1013 u28 28) u52 52),(R u100 Z2044 100),Z3105,(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z175,Z4116,Z175,Z175⟩,(R u121 (R u91 Z1277 91) 121),Z2354,Z3512⟩,⟨Z516,(R (R (R Z1603 u79 79) u96 96) u127 127),Z2537,Z3756⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1891 101),(R Z2802 u120 120),Z3905⟩,⟨(R u85 Z1061 85),(R u121 Z2102 121),Z3198,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4021,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1129,(R (R Z2194 u44 44) u59 59),Z3320⟩,⟨⟨Z305,Z4139,Z305,Z305⟩,(R u91 Z1378 91),Z2383,Z3614⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R Z1735 u36 36),(R (R Z2615 u52 52) u59 59),Z3816⟩,⟨Z923,(R u101 Z1938 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3931⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1182,(R u101 Z2304 101),Z3375⟩,⟨⟨(R u65 Z441 65),Z4159,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1440,Z2404,Z3661⟩,⟨(R Z639 u5 5),(R u100 Z1796 100),Z2682,Z3860⟩,⟨(R u91 Z970 91),(R u101 Z1987 101),Z3052,Z3952⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4090,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u56 (R u32 Z1202 32) 56),Z2342,Z3458⟩,⟨Z500,Z1545,Z2469,Z3716⟩,⟨Z742,(R (R u100 Z1865 100) u108 108),(R u56 Z2764 56),Z3882⟩,⟨Z1018,Z2052,(R u57 Z3117 57),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4121,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2359,Z3521⟩,⟨Z525,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z2562 u52 52) u58 58),Z3761⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R Z1904 u69 69) 101),(R u56 Z2812 56),Z3910⟩,⟨(R u85 Z1066 85),(R (R Z2138 u44 44) u58 58),(R Z3207 u122 122),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1140 21),Z2211,Z3325⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4143,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R u91 Z1391 91) u123 123),Z2388,Z3618⟩,⟨Z596,(R u100 Z1752 100),Z2630,Z3826⟩,⟨Z928,Z1957,(R u57 Z2925 57),Z3935⟩⟩,⟨⟨⟨Z87,Z4047,Z87,Z87⟩,(R u32 Z1190 32),(R u101 Z2317 101),Z3428⟩,⟨⟨(R u65 Z450 65),(R Z4166 u127 127),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1481 85),(R (R Z2431 u79 79) u127 127),Z3668⟩,⟨(R (R Z670 u69 69) u79 79),(R u100 Z1800 100),(R u100 Z2689 100),Z3864⟩,⟨(R u91 Z982 91),(R u101 Z2000 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3958⟩⟩,⟨⟨⟨Z139,Z4097,Z139,Z139⟩,Z1235,Z2346,Z3491⟩,⟨Z504,(R u32 Z1556 32),(R Z2482 u108 108),Z3722⟩,⟨Z814,(R (R u100 Z1869 100) u108 108),(R u56 Z2768 56),Z3886⟩,⟨Z1038,(R u57 Z2067 57),(R Z3155 u127 127),(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z184,Z4125,Z184,Z184⟩,Z1319,Z2366,Z3531⟩,⟨(R u91 Z541 91),(R u37 (R u1 Z1666 1) 37),Z2579,Z3775⟩,⟨Z883,(R u37 Z1908 37),Z2823,Z3916⟩,⟨(R u21 Z1080 21),(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R Z3232 u59 59) u64 64),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4011,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1104 85),(R Z2168 u122 122),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨Z261,Z4131,Z261,Z261⟩,(R Z1337 u122 122),Z2371,Z3566⟩,⟨(R u91 Z554 91),(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122),Z3783⟩,⟨Z899,(R u37 Z1913 37),(R (R Z2856 u120 120) u127 127),Z3921⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4032,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1157 85),Z2276,Z3333⟩,⟨⟨Z403,Z4149,Z403,Z403⟩,(R u91 Z1424 91),Z2394,Z3639⟩,⟨(R Z614 u108 108),Z1758,(R Z2644 u123 123),Z3832⟩,⟨Z934,(R u37 Z1969 37),(R u121 Z2939 121),Z3942⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4083,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u56 Z1195 56),Z2332,Z3436⟩,⟨Z491,(R u85 Z1493 85),(R (R Z2457 u16 16) u44 44),Z3696⟩,⟨Z700,Z1811,(R u37 (R u21 Z2719 21) 37),Z3875⟩,⟨Z1001,(R u56 Z2031 56),(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4102 u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u121 Z1268 121),Z2351,Z3508⟩,⟨Z511,Z1569,Z2488,Z3747⟩,⟨(R (R Z826 u79 79) u96 96),(R u37 (R Z1888 u5 5) 37),Z2796,Z3900⟩,⟨(R u21 Z1057 21),(R u121 Z2093 121),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4016 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1109 85),Z2188,Z3317⟩,⟨⟨Z291,Z4135,Z291,Z291⟩,(R u91 Z1369 91),Z2375,Z3608⟩,⟨(R (R (R Z586 u10 10) u16 16) u28 28),Z1729,Z2594,Z3789⟩,⟨Z906,(R u101 Z1935 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3927⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4039,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1169 85),(R u37 Z2285 37),Z3351⟩,⟨⟨(R u1 Z421 1),Z4156,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1434,Z2400,Z3645⟩,⟨Z619,Z1785,(R u100 Z2676 100),Z3854⟩,⟨(R Z957 u27 27),Z1983,(R u121 Z2943 121),Z3948⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4087,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1199 32),Z2339,Z3447⟩,⟨Z497,Z1536,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3712⟩,⟨Z719,(R u100 Z1848 100),(R u101 (R u85 Z2745 85) 101),Z3879⟩,⟨(R (R Z1014 u28 28) u52 52),Z2046,(R u57 Z3106 57),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4117,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u121 Z1280 121),Z2355,Z3515⟩,⟨Z517,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),Z2541,Z3758⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1894 101),(R Z2803 u120 120),Z3907⟩,⟨(R u85 Z1062 85),(R u121 Z2106 121),Z3200,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4023,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1130 21),(R (R Z2195 u44 44) u59 59),Z3321⟩,⟨⟨Z308,(R Z4140 u127 127),Z308,Z308⟩,(R u91 Z1384 91),Z2385,Z3615⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u100 Z1749 100),(R (R Z2616 u52 52) u59 59),Z3817⟩,⟨Z924,(R u101 Z1939 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3932⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1187 32),(R u101 Z2307 101),Z3378⟩,⟨⟨(R u65 Z443 65),(R Z4160 u127 127),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1458 21),Z2406,Z3663⟩,⟨(R Z644 u5 5),(R u100 Z1797 100),(R u100 Z2683 100),Z3861⟩,⟨(R u91 Z971 91),(R u101 Z1995 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3953⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4091,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1214,Z2343,Z3460⟩,⟨Z501,Z1546,Z2470,Z3718⟩,⟨Z743,(R (R u100 Z1866 100) u108 108),(R u56 Z2765 56),Z3883⟩,⟨Z1025,(R u100 Z2055 100),(R u57 Z3118 57),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z181,Z4122,Z181,Z181⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2361,Z3522⟩,⟨Z530,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2563 u52 52) u58 58),Z3762⟩,⟨(R u85 (R u65 Z868 65) 85),Z1905,(R u56 Z2813 56),Z3911⟩,⟨(R u85 Z1069 85),(R (R (R Z2140 u10 10) u44 44) u58 58),(R Z3209 u122 122),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1141 21),(R (R Z2217 u108 108) u123 123),Z3326⟩,⟨⟨Z353,Z4145,Z353,Z353⟩,(R (R u91 Z1392 91) u123 123),Z2389,Z3619⟩,⟨Z597,(R u100 Z1753 100),Z2636,Z3827⟩,⟨Z929,Z1958,(R u57 Z2926 57),Z3937⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,(R u56 (R u32 Z1191 32) 56),(R u101 Z2320 101),Z3430⟩,⟨⟨Z455,(R Z4167 u127 127),Z455,Z455⟩,(R u85 Z1482 85),(R (R Z2432 u79 79) u127 127),Z3670⟩,⟨Z671,(R u100 Z1801 100),(R u100 Z2693 100),Z3866⟩,⟨Z985,Z2011,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3959⟩⟩,⟨⟨⟨Z141,Z4098,Z141,Z141⟩,(R u57 Z1242 57),Z2347,Z3500⟩,⟨Z505,(R u32 Z1557 32),(R Z2483 u108 108),Z3724⟩,⟨Z816,(R (R u100 Z1870 100) u108 108),(R u56 Z2769 56),Z3895⟩,⟨Z1039,(R u57 Z2070 57),Z3158,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4126,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1325,Z2367,Z3559⟩,⟨Z542,(R u37 (R u1 Z1672 1) 37),Z2580,Z3776⟩,⟨Z894,(R u37 Z1909 37),Z2824,(R Z3917 u127 127)⟩,⟨(R u21 Z1082 21),Z2150,(R (R Z3233 u59 59) u64 64),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4012,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1106 85),(R (R Z2169 u108 108) u122 122),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z262,(R Z4132 u127 127),Z262,Z262⟩,(R Z1338 u122 122),Z2372,Z3568⟩,⟨(R u91 Z558 91),(R u101 (R u65 Z1703 65) 101),(R Z2591 u122 122),Z3784⟩,⟨Z900,(R u101 Z1932 101),(R u56 Z2863 56),Z3922⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4033 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1159 85),(R u37 Z2278 37),Z3337⟩,⟨⟨Z404,Z4151,Z404,Z404⟩,(R u91 Z1428 91),Z2395,Z3641⟩,⟨(R Z615 u108 108),Z1763,(R Z2645 u123 123),Z3833⟩,⟨Z936,(R u37 Z1970 37),(R u121 Z2940 121),Z3943⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4084,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1196 32),Z2333,Z3437⟩,⟨Z492,Z1496,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3707⟩,⟨Z708,Z1817,(R u37 (R u21 Z2720 21) 37),Z3876⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z2033 u36 36),(R (R (R Z3102 u108 108) u122 122) u123 123),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4114,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u121 Z1271 121),Z2352,Z3509⟩,⟨Z512,Z1573,(R u57 Z2490 57),Z3749⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1889 101),Z2797,Z3901⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2096 121),Z3187,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4017,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1111 85),(R (R Z2191 u44 44) u59 59),Z3318⟩,⟨⟨(R Z297 u69 69),Z4136,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u91 Z1372 91),Z2379,Z3610⟩,⟨(R (R (R Z587 u10 10) u16 16) u44 44),Z1732,Z2606,Z3791⟩,⟨Z920,(R u101 Z1936 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3929⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4040,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1170 85),(R u37 Z2287 37),Z3352⟩,⟨⟨(R u65 Z434 65),Z4157,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1435,Z2401,Z3649⟩,⟨Z621,(R Z1787 u36 36),Z2677,Z3858⟩,⟨(R u91 Z967 91),(R u101 Z1985 101),(R u121 Z2944 121),Z3950⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4088,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u56 (R u32 Z1200 32) 56),Z2340,Z3452⟩,⟨Z498,Z1543,Z2464,Z3713⟩,⟨Z723,(R u100 Z1850 100),(R u101 (R u85 Z2746 85) 101),Z3880⟩,⟨(R (R Z1015 u28 28) u52 52),(R u100 Z2048 100),(R u57 Z3111 57),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4118,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1288,Z2356,Z3517⟩,⟨Z519,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2551,Z3759⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1895 101),Z2806,Z3908⟩,⟨(R u85 Z1064 85),Z2112,Z3204,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1131 21),(R Z2196 u59 59),Z3322⟩,⟨⟨Z333,Z4141,Z333,Z333⟩,(R (R u91 Z1389 91) u123 123),Z2386,Z3616⟩,⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),(R u100 Z1750 100),(R (R Z2618 u52 52) u59 59),Z3823⟩,⟨Z925,(R u101 Z1940 101),(R u57 Z2923 57),Z3933⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1188,(R u101 Z2310 101),Z3424⟩,⟨⟨(R u65 Z446 65),(R Z4161 u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1461 21),Z2409,Z3665⟩,⟨Z650,(R u100 Z1798 100),(R u100 Z2687 100),Z3862⟩,⟨Z972,(R u101 Z1996 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3954⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4092,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1230 u96 96) u120 120),Z2344,Z3467⟩,⟨Z502,(R Z1550 u96 96),Z2471,Z3719⟩,⟨(R Z747 u16 16),(R u100 Z1867 100),(R u56 Z2766 56),Z3884⟩,⟨Z1036,(R Z2061 u120 120),(R u121 Z3137 121),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4123 u127 127),(R u100 Z182 100),(R u100 Z182 100)⟩,(R (R (R Z1313 u10 10) u30 30) u58 58),Z2362,Z3524⟩,⟨(R Z533 u27 27),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R (R Z2565 u52 52) u58 58),Z3763⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1906 37),(R u56 Z2814 56),Z3912⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2141 u10 10) u44 44) u58 58),(R Z3210 u122 122),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1142 21),(R (R Z2219 u108 108) u123 123),Z3327⟩,⟨⟨Z365,Z4146,Z365,Z365⟩,(R (R u91 Z1393 91) u123 123),Z2390,Z3620⟩,⟨Z602,(R u100 Z1754 100),Z2639,Z3828⟩,⟨Z930,(R u37 Z1959 37),(R u57 Z2927 57),Z3938⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4049 u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u56 Z1192 56),Z2325,Z3432⟩,⟨Z486,(R u85 Z1487 85),(R (R Z2433 u79 79) u127 127),Z3680⟩,⟨(R (R (R Z692 u10 10) u16 16) u30 30),Z1808,(R Z2695 u120 120),Z3868⟩,⟨Z989,(R u56 Z2019 56),Z3096,(R Z3960 u127 127)⟩⟩,⟨⟨⟨Z149,Z4099,Z149,Z149⟩,(R u57 Z1245 57),Z2348,Z3501⟩,⟨Z506,(R u32 Z1561 32),(R Z2484 u108 108),Z3735⟩,⟨Z818,(R u37 Z1873 37),Z2770,Z3896⟩,⟨Z1040,(R u57 Z2074 57),(R (R Z3179 u58 58) u64 64),(R (R Z3980 u79 79) u127 127)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4127,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1328,Z2368,Z3560⟩,⟨(R u91 Z546 91),(R u37 (R u1 Z1677 1) 37),Z2583,Z3778⟩,⟨Z896,(R u37 Z1910 37),Z2832,Z3918⟩,⟨(R u21 Z1083 21),(R (R Z2164 u108 108) u122 122),(R (R Z3234 u59 59) u64 64),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4014,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1107 85),Z2170,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R Z270 u5 5),Z4133,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1339 u122 122),Z2373,Z3569⟩,⟨(R Z560 u79 79),(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z3786⟩,⟨Z901,(R u101 Z1933 101),(R u56 Z2869 56),Z3923⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4036,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1166 85),(R u37 Z2281 37),Z3339⟩,⟨⟨Z405,Z4152,Z405,Z405⟩,(R u91 Z1429 91),Z2398,Z3642⟩,⟨(R Z616 u108 108),Z1765,(R Z2646 u123 123),Z3835⟩,⟨Z943,(R u37 Z1972 37),(R u121 Z2941 121),Z3944⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4085,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u56 (R u32 Z1197 32) 56),Z2335,Z3439⟩,⟨Z495,Z1532,(R (R Z2459 u16 16) u64 64),Z3708⟩,⟨Z709,(R u100 Z1845 100),(R u101 (R u85 Z2736 85) 101),Z3877⟩,⟨(R Z1012 u52 52),(R u100 Z2042 100),(R (R Z3104 u108 108) u122 122),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4115,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u121 (R u91 Z1274 91) 121),Z2353,Z3510⟩,⟨Z513,(R Z1579 u27 27),(R u121 Z2516 121),Z3752⟩,⟨Z830,(R u101 Z1890 101),Z2798,Z3904⟩,⟨(R u85 Z1060 85),(R u121 Z2100 121),Z3188,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4020,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1112 85),(R (R Z2193 u44 44) u59 59),Z3319⟩,⟨⟨(R Z298 u69 69),Z4138,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u91 Z1375 91),Z2382,Z3613⟩,⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R Z1734 u36 36),Z2610,Z3792⟩,⟨Z922,(R u101 Z1937 101),(R (R u56 Z2883 56) u64 64),Z3930⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1171 85),Z2299,Z3353⟩,⟨⟨(R u65 Z440 65),Z4158,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1436,Z2402,Z3651⟩,⟨Z622,(R Z1788 u36 36),(R u100 Z2681 100),Z3859⟩,⟨Z969,(R u101 Z1986 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3951⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4089,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 Z1201 56),Z2341,Z3456⟩,⟨Z499,Z1544,Z2465,Z3715⟩,⟨Z741,(R u100 Z1854 100),Z2753,Z3881⟩,⟨Z1017,(R u100 Z2050 100),(R u57 Z3112 57),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z178,Z4119,Z178,Z178⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2358,Z3519⟩,⟨Z521,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2560,Z3760⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1898 101),(R u56 Z2811 56),Z3909⟩,⟨(R u85 Z1065 85),Z2117,(R Z3205 u122 122),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1133 21),Z2207,Z3323⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4142,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R (R u91 Z1390 91) u123 123),Z2387,Z3617⟩,⟨Z592,(R u100 Z1751 100),(R (R Z2619 u52 52) u59 59),Z3824⟩,⟨Z927,(R u101 Z1941 101),(R u57 Z2924 57),Z3934⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4045,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u56 Z1189 56),(R u101 Z2316 101),Z3427⟩,⟨⟨(R u65 Z447 65),Z4165,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1475 85),Z2413,Z3666⟩,⟨(R (R Z665 u69 69) u79 79),(R u100 Z1799 100),Z2688,Z3863⟩,⟨(R u91 Z980 91),(R u101 Z1998 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3955⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4093,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1232 u96 96) u120 120),Z2345,Z3488⟩,⟨Z503,Z1553,Z2475,Z3721⟩,⟨(R Z749 u16 16),(R (R u100 Z1868 100) u108 108),(R u56 Z2767 56),Z3885⟩,⟨Z1037,Z2064,(R u121 Z3138 121),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4124,(R u100 Z183 100),(R u100 Z183 100)⟩,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z2365,Z3525⟩,⟨(R Z538 u27 27),Z1659,(R (R Z2567 u52 52) u58 58),Z3764⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1907 37),(R u56 Z2815 56),Z3915⟩,⟨(R u21 Z1077 21),(R (R Z2142 u10 10) u58 58),Z3231,Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4029,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1144 21),(R (R Z2220 u108 108) u123 123),Z3328⟩,⟨⟨Z399,(R Z4147 u127 127),Z399,Z399⟩,(R u91 Z1422 91),Z2391,Z3632⟩,⟨Z605,Z1755,(R Z2641 u123 123),Z3829⟩,⟨Z932,(R u37 Z1960 37),(R u57 Z2928 57),(R Z3939 u127 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4081,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1193 32),Z2329,Z3433⟩,⟨Z488,(R u85 Z1488 85),Z2435,Z3689⟩,⟨(R (R (R Z694 u10 10) u16 16) u30 30),Z1809,(R u37 (R u21 Z2710 21) 37),Z3873⟩,⟨Z990,(R u56 Z2025 56),(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z155,Z4100,Z155,Z155⟩,(R Z1256 u27 27),Z2349,Z3505⟩,⟨Z507,(R u32 Z1562 32),(R Z2486 u108 108),Z3742⟩,⟨Z821,(R u37 Z1875 37),Z2771,(R Z3897 u79 79)⟩,⟨Z1041,(R u57 Z2076 57),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3981⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4128,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1331,Z2369,Z3563⟩,⟨Z547,(R u37 (R u1 Z1678 1) 37),Z2586,Z3780⟩,⟨Z897,(R u37 Z1911 37),Z2851,(R Z3919 u79 79)⟩,⟨(R Z1102 u30 30),(R (R Z2166 u108 108) u122 122),(R (R Z3236 u59 59) u64 64),Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
