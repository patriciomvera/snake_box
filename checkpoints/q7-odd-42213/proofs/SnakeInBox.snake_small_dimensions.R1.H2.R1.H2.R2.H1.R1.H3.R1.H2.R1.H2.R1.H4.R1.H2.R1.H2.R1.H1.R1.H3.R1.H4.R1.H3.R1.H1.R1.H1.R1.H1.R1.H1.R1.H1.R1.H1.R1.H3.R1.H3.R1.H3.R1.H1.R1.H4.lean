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
private def s2710597 : Store4 := (node (node (node (node (node (lf 57349) (lf 125908377247941) (lf 8389501005) (lf 123159664394326)) (node (lf 936836693155233928) (lf 14966989007) (lf 140204511707358) (lf 936836693155233928)) (node (lf 123705863905425) (lf 14967070931) (lf 3342701) (lf 123705863905425)) (node (lf 12550840499) (lf 1008928926708973774) (lf 1376291) (lf 12550840499))) (node (node (lf 73733) (lf 127008023109831) (lf 7449976913) (lf 138553766936676)) (node (lf 5704491033) (lf 14027432081) (lf 3277077) (lf 5704491033)) (node (lf 125905692598437) (lf 68725718556749) (lf 15436218470) (lf 125905692598437)) (node (lf 12349489302) (lf 1859683) (lf 17046986878) (lf 12349489302))) (node (node (lf 4765048839) (lf 1679555) (lf 1728691) (lf 4765048839)) (node (lf 10268893331) (lf 50583239802948) (lf 3195179) (lf 10268893331)) (node (lf 15503581351) (lf 123709890863261) (lf 10201423896) (lf 15503581351)) (node (lf 103916399665309) (lf 1044961022799544484) (lf 117659824472116) (lf 103916399665309))) (node (node (lf 9731907717) (lf 14832771277) (lf 8389607516) (lf 9731907717)) (node (lf 828750302635278472) (lf 118211661586583) (lf 3227975) (lf 828750302635278472)) (node (lf 1925295) (lf 69825498701903) (lf 138548935098396) (lf 1925295)) (node (lf 680003) (lf 128108608659625) (lf 15435874371) (lf 680003)))) (node (node (node (lf 548883) (lf 8412670172895966150788) (lf 139104127590573) (lf 15772336214)) (node (lf 417811) (lf 13893165199) (lf 17249042656) (lf 417811)) (node (lf 319523) (lf 1810525) (lf 3187075) (lf 319523)) (node (lf 1482805) (lf 6510329948) (lf 1597475) (lf 1482805))) (node (node (lf 9463472261) (lf 8486466157489704943750) (lf 1007715) (lf 138553901154406)) (node (lf 3557007365) (lf 5839167571) (lf 3178789) (lf 3557007365)) (node (lf 125906229502117) (lf 105181121531399715726917660) (lf 85772107743256) (lf 125906229502117)) (node (lf 12416622761) (lf 1876069) (lf 14228455508) (lf 12416622761))) (node (node (lf 10134610055) (lf 1925327) (lf 8389615707) (lf 10134610055)) (node (lf 14429659287) (lf 120960574963908) (lf 3326251) (lf 14429659287)) (node (lf 1044936279962468516) (lf 139103053717661) (lf 10469228572) (lf 1044936279962468516)) (node (lf 139100905971885) (lf 56631493189671) (lf 12080472116) (lf 139100905971885))) (node (node (lf 92919001391241) (lf 15906611405) (lf 1153060609606910140) (lf 92919001391241)) (node (lf 119859250954395) (lf 118211594469526) (lf 3162443) (lf 119859250954395)) (node (lf 15906218149) (lf 52232909938719) (lf 12080021534) (lf 15906218149)) (node (lf 1728707) (lf 1925227) (lf 16912449603) (lf 1728707)))) (node (node (node (lf 1335429) (lf 12027664488512300269574) (lf 8523735143) (lf 126458870415456)) (node (lf 945853788618670227) (lf 1712209) (lf 3227907) (lf 945853788618670227)) (node (lf 1466531) (lf 68725718605909) (lf 10470162460) (lf 1466531)) (node (lf 846777897163571364) (lf 123710025212065) (lf 14362001443) (lf 846777897163571364))) (node (node (lf 13221798021) (lf 1044949476048404616) (lf 811059) (lf 17046683755)) (node (lf 1237015) (lf 14698586323) (lf 3309861) (lf 1237015)) (node (lf 8412526040113556504708) (lf 123709890977949) (lf 98966247473176) (lf 8412526040113556504708)) (node (lf 101716906541208) (lf 59380406698020) (lf 15436415078) (lf 101716906541208))) (node (node (lf 13356032135) (lf 1679437) (lf 17114833147) (lf 13356032135)) (node (lf 1253401) (lf 47834326425623) (lf 3277119) (lf 1253401)) (node (lf 1044936279962452104) (lf 9298167940976811278492) (lf 10469531676) (lf 1044936279962452104)) (node (lf 1135011022429847708) (lf 60480052314150) (lf 14227767363) (lf 1135011022429847708))) (node (node (lf 86321394720901) (lf 1695823) (lf 2089087) (lf 86321394720901)) (node (lf 103914654638235) (lf 6376104027) (lf 3293515) (lf 103914654638235)) (node (lf 11745419407) (lf 105785658228184424664121374) (lf 14362001438) (lf 11745419407)) (node (lf 55531042021381) (lf 1007723) (lf 117661971955796) (lf 55531042021381)))) (node (node (node (lf 1335443) (lf 13893165191) (lf 140203773452463) (lf 139653010145376)) (node (lf 3557007379) (lf 15101206735) (lf 3326211) (lf 3557007379)) (node (lf 1315079680977813508) (lf 53332555767837) (lf 14228258900) (lf 1315079680977813508)) (node (lf 103366442524836) (lf 1153045214564942032) (lf 15436374118) (lf 103366442524836))) (node (node (lf 2617319431) (lf 745551) (lf 2056403) (lf 2617319431)) (node (lf 47830836387863) (lf 14698569875) (lf 3260711) (lf 47830836387863)) (node (lf 127005338443943) (lf 123709890928845) (lf 117657945423896) (lf 127005338443943)) (node (lf 16845873339) (lf 130307766132933) (lf 17047027838) (lf 16845873339))) (node (node (lf 92919001325703) (lf 6241755205) (lf 9372081034554964132026) (lf 92919001325703)) (node (lf 828750302635278472) (lf 47834259308566) (lf 3227973) (lf 828750302635278472)) (node (lf 1417379) (lf 53332690034719) (lf 125354795368476) (lf 1417379)) (node (lf 8523309087) (lf 1044962122311188646) (lf 15033172035) (lf 8523309087))) (node (node (lf 918828892453707908) (lf 6375989319) (lf 1153061709118554334) (lf 918828892453707908)) (node (lf 423355409148067854) (lf 8255168603) (lf 3293533) (lf 423355409148067854)) (node (lf 3959857203) (lf 140202833862871) (lf 876574) (lf 3959857203)) (node (lf 15369609413) (lf 2056427) (lf 14227955796) (lf 15369609413))))) (node (node (node (node (lf 155653) (lf 117111747289221) (lf 68726792429645) (lf 125358687682646)) (node (lf 936836693155217544) (lf 16040730831) (lf 141304359002337) (lf 936836693155217544)) (node (lf 123156108116112) (lf 16846151899) (lf 3285391) (lf 123156108116112)) (node (lf 12148170899) (lf 1843297) (lf 1376419) (lf 12148170899))) (node (node (lf 303109) (lf 118211393151111) (lf 909393) (lf 139653278580836)) (node (lf 3556974597) (lf 123709085556881) (lf 3211543) (lf 3556974597)) (node (lf 99517145063557) (lf 68725718556701) (lf 1925264) (lf 99517145063557)) (node (lf 101167016493206) (lf 6913040483) (lf 12080971828) (lf 101167016493206))) (node (node (lf 10134560903) (lf 1794253) (lf 137454121795762) (lf 10134560903)) (node (lf 118207768879251) (lf 120960574963908) (lf 3244331) (lf 118207768879251)) (node (lf 15503515783) (lf 139103322218653) (lf 15771828248) (lf 15503515783)) (node (lf 139100906021045) (lf 1062975421309026468) (lf 123157382692916) (lf 139100906021045))) (node (node (lf 92919001325701) (lf 15906513101) (lf 8389492828) (lf 92919001325701)) (node (lf 101165808427144) (lf 122609976533143) (lf 3260743) (lf 101165808427144)) (node (lf 1053944579064430754) (lf 53332689936415) (lf 139648446742556) (lf 1053944579064430754)) (node (lf 811075) (lf 15638257833) (lf 15436636262) (lf 811075)))) (node (node (node (lf 9518817198302440767492) (lf 1630279) (lf 1067481769849749676) (lf 138552827412566)) (node (lf 10403111059) (lf 16040845519) (lf 3162371) (lf 10403111059)) (node (lf 417827) (lf 53332555817045) (lf 3219847) (lf 417827)) (node (lf 3557187621) (lf 53332622934096) (lf 1335363) (lf 3557187621))) (node (node (lf 11074084997) (lf 14027382981) (lf 1007699) (lf 139653412798566)) (node (lf 5704687645) (lf 6107619411) (lf 3195173) (lf 5704687645)) (node (lf 125906229436549) (lf 105181121517887267174711324) (lf 10200793112) (lf 125906229436549)) (node (lf 12416622745) (lf 59930162520133) (lf 14362673238) (lf 12416622745))) (node (node (lf 11208351879) (lf 1794243) (lf 8389615675) (lf 11208351879)) (node (lf 14429642899) (lf 14765695172) (lf 3277107) (lf 14429642899)) (node (lf 1044928033423917192) (lf 139103053652125) (lf 10940022812) (lf 1044928033423917192)) (node (lf 139100905971869) (lf 60480052543558) (lf 15772057652) (lf 139100905971869))) (node (node (lf 10268844169) (lf 14832738445) (lf 1153060609606779068) (lf 10268844169)) (node (lf 119859250946194) (lf 122060220711062) (lf 3195211) (lf 119859250946194)) (node (lf 12684992653) (lf 69825364418639) (lf 548894) (lf 12684992653)) (node (lf 1859779) (lf 893035) (lf 16913031292) (lf 1859779)))) (node (node (node (lf 1597573) (lf 12027736546106338197510) (lf 7449927759) (lf 15033262176)) (node (lf 1946361875) (lf 6510223439) (lf 3252619) (lf 1946361875)) (node (lf 1859747) (lf 68725718605853) (lf 1179678) (lf 1859747)) (node (lf 103366442524850) (lf 141302345490641) (lf 14362632278) (lf 103366442524850))) (node (node (lf 882795696314450053) (lf 127556637982856) (lf 679987) (lf 17047576702)) (node (lf 17044108140563) (lf 14295916691) (lf 3326245) (lf 17044108140563)) (node (lf 1368103) (lf 139103053766869) (lf 10201096216) (lf 1368103)) (node (lf 1531963) (lf 55531914428452) (lf 1376363) (lf 1531963))) (node (node (lf 1122313) (lf 5436448837) (lf 16980599003) (lf 1122313)) (node (lf 1677901832) (lf 52232641372183) (lf 3350935) (lf 1677901832)) (node (lf 876603) (lf 1826911) (lf 116558702215196) (lf 876603)) (node (lf 483359) (lf 131407143297191) (lf 14228676692) (lf 483359))) (node (node (lf 95118293082253) (lf 5436465223) (lf 8523735135) (lf 95118293082253)) (node (lf 121508719763613) (lf 6241869907) (lf 3342667) (lf 121508719763613)) (node (lf 16040452263) (lf 123710025195735) (lf 15033171998) (lf 16040452263)) (node (lf 11953868503918561476612) (lf 1941739) (lf 123159530176596) (lf 11953868503918561476612)))) (node (node (node (lf 1597587) (lf 15503909063) (lf 140203773255855) (lf 126459138850916)) (node (lf 5704687635) (lf 14027448465) (lf 3350935) (lf 5704687635)) (node (lf 1315106069256880132) (lf 68725987057741) (lf 14362476630) (lf 1315106069256880132)) (node (lf 12416508055) (lf 1013431976714698912) (lf 1335403) (lf 12416508055))) (node (node (lf 4764803079) (lf 876623) (lf 2056371) (lf 4764803079)) (node (lf 47830433718279) (lf 8043744303020015894674) (lf 3309863) (lf 47830433718279)) (node (lf 11342766215) (lf 139103322218709) (lf 123155503644696) (lf 11342766215)) (node (lf 12550824091) (lf 130307497435301) (lf 12080144436) (lf 12550824091))) (node (node (lf 10268778631) (lf 7315497029) (lf 2072701) (lf 10268778631)) (node (lf 87971199107208) (lf 51682885550102) (lf 3293509) (lf 87971199107208)) (node (lf 1532077) (lf 53332690001999) (lf 126454307012636) (lf 1532077)) (node (lf 174830805008414) (lf 1071984270166769830) (lf 15033983072) (lf 174830805008414))) (node (node (lf 113261375774854) (lf 7449731143) (lf 140754603163886) (lf 113261375774854)) (node (lf 88521223381137) (lf 14967087323) (lf 3211615) (lf 88521223381137)) (node (lf 3557187603) (lf 140202833862863) (lf 1925150) (lf 3557187603)) (node (lf 15369674949) (lf 1941613) (lf 15772319828) (lf 15369674949))))) (node (node (node (node (lf 155655) (lf 125907840311429) (lf 13429788191944845590604) (lf 126458199326806)) (node (lf 1204243) (lf 14966972615) (lf 17249059068) (lf 1204243)) (node (lf 1335331) (lf 14698569883) (lf 3342703) (lf 1335331)) (node (lf 1532083) (lf 53332690051153) (lf 12080021539) (lf 1532083))) (node (node (lf 565253) (lf 127007486173319) (lf 893009) (lf 15435915366)) (node (lf 5704458245) (lf 15101206673) (lf 3227927) (lf 5704458245)) (node (lf 125906229469349) (lf 68725718491165) (lf 16912613500) (lf 125906229469349)) (node (lf 12349390998) (lf 15504023779) (lf 1376323) (lf 12349390998))) (node (node (lf 11208302727) (lf 1695939) (lf 2056315) (lf 11208302727)) (node (lf 10268893319) (lf 14765695186) (lf 3260715) (lf 10268893319)) (node (lf 128105521160359) (lf 139103053717709) (lf 138548666662936) (lf 128105521160359)) (node (lf 139100906021021) (lf 1062977070777794724) (lf 125356405981236) (lf 139100906021021))) (node (node (lf 10268778629) (lf 14832738501) (lf 141304224653533) (lf 10268778629)) (node (lf 120407060603027) (lf 122060220809414) (lf 3293511) (lf 120407060603027)) (node (lf 12684992677) (lf 69825498701855) (lf 1335326) (lf 12684992677)) (node (lf 1614019) (lf 15638241449) (lf 1925187) (lf 1614019)))) (node (node (node (lf 1106053) (lf 56630687948871) (lf 1135037413930401964) (lf 139652339056726)) (node (lf 14161207443) (lf 14966972559) (lf 3187075) (lf 14161207443)) (node (lf 1351843) (lf 68725987057755) (lf 3277179) (lf 1351843)) (node (lf 3557179428) (lf 6510329936) (lf 1597603) (lf 3557179428))) (node (node (lf 13221568645) (lf 127557309087940) (lf 1007667) (lf 16912449643)) (node (lf 5704687621) (lf 5839151123) (lf 3227941) (lf 5704687621)) (node (lf 6641602578041397330052) (lf 123709890978005) (lf 10939990040) (lf 6641602578041397330052)) (node (lf 12416524441) (lf 59930162274341) (lf 15033761888) (lf 12416524441))) (node (node (lf 11208417415) (lf 1925339) (lf 8523833435) (lf 11208417415)) (node (lf 14429642887) (lf 1761367) (lf 3309875) (lf 14429642887)) (node (lf 8560118005452542083208) (lf 9298167940976811344076) (lf 11275567132) (lf 8560118005452542083208)) (node (lf 139100905906333) (lf 60480052543526) (lf 138550545711156) (lf 139100905906333))) (node (node (lf 11342585993) (lf 15906480269) (lf 1139548160517701820) (lf 11342585993)) (node (lf 1286173) (lf 999917328870719638) (lf 3244363) (lf 1286173)) (node (lf 15906349229) (lf 52232641437727) (lf 1597470) (lf 15906349229)) (node (lf 1613893) (lf 909419) (lf 17046683715) (lf 1613893)))) (node (node (node (lf 1335431) (lf 14430101703) (lf 13503584176538450182222) (lf 15772418144)) (node (lf 3556974611) (lf 6510223437) (lf 3260675) (lf 3556974611)) (node (lf 1351717) (lf 53332555767885) (lf 1376400) (lf 1351717)) (node (lf 101167217918116) (lf 141302345490593) (lf 15033720928) (lf 101167217918116))) (node (node (lf 1105927) (lf 127557309087880) (lf 67076786634802) (lf 139654889193596)) (node (lf 47830433718291) (lf 14698602707) (lf 3211559) (lf 47830433718291)) (node (lf 161630826807302) (lf 121510733455517) (lf 13087473688) (lf 161630826807302)) (node (lf 1007675) (lf 59380406452260) (lf 1925288) (lf 1007675))) (node (node (lf 145136138895364) (lf 6241787981) (lf 17114816731) (lf 145136138895364)) (node (lf 88520954929289) (lf 51682885648454) (lf 3178821) (lf 88520954929289)) (node (lf 163834346553378) (lf 53332690034775) (lf 117658213859356) (lf 163834346553378)) (node (lf 1040443) (lf 1071984270166999238) (lf 14362001475) (lf 1040443))) (node (node (lf 112710479126669) (lf 6376005711) (lf 69827176546398) (lf 112710479126669)) (node (lf 990895282651873420) (lf 8255152219) (lf 3342673) (lf 990895282651873420)) (node (lf 16040452239) (lf 140202833862875) (lf 15301640222) (lf 16040452239)) (node (lf 11953940561512599404548) (lf 1958123) (lf 125358553464916) (lf 11953940561512599404548)))) (node (node (node (lf 873787397950718084) (lf 14430036103) (lf 1076488969238724782) (lf 15301697636)) (node (lf 1946361861) (lf 123709085573265) (lf 3178761) (lf 1946361861)) (node (lf 99517413531813) (lf 53332555702301) (lf 15033565280) (lf 99517413531813)) (node (lf 12013854871) (lf 1153045214564941984) (lf 1925283) (lf 12013854871))) (node (node (lf 2617434119) (lf 12175328519692063703106) (lf 1859795) (lf 2617434119)) (node (lf 47830836371463) (lf 1744981) (lf 3326247) (lf 47830836371463)) (node (lf 15503532199) (lf 123709890928797) (lf 125354526933016) (lf 15503532199)) (node (lf 16845856923) (lf 1062977070778040516) (lf 13087703092) (lf 16845856923))) (node (node (lf 11342520455) (lf 7315628109) (lf 68727664902236) (lf 11342520455)) (node (lf 101165808427158) (lf 122609976631495) (lf 3342661) (lf 101165808427158)) (node (lf 1433763) (lf 69825498701911) (lf 10469859356) (lf 1433763)) (node (lf 565315) (lf 1071983720075411622) (lf 15301640259) (lf 565315))) (node (node (lf 936828446616682632) (lf 7449862223) (lf 140754603163870) (lf 936828446616682632)) (node (lf 123705863938201) (lf 14832853203) (lf 3318163) (lf 123705863938201)) (node (lf 11289668610479358230546) (lf 140202699612375) (lf 16912449566) (lf 11289668610479358230546)) (node (lf 14295801989) (lf 8389501029) (lf 138552693194836) (lf 14295801989))))) (node (node (node (node (lf 548871) (lf 125908377182341) (lf 139104127590605) (lf 14362173526)) (node (lf 188435) (lf 16040714439) (lf 17249059040) (lf 188435)) (node (lf 303139) (lf 9224371956933029675162) (lf 3252619) (lf 303139)) (node (lf 1466515) (lf 53332622934096) (lf 12080930868) (lf 1466515))) (node (node (lf 4630814725) (lf 127008023044231) (lf 7382859856) (lf 15772467302)) (node (lf 5704687641) (lf 1728595) (lf 3277079) (lf 5704687641)) (node (lf 125905424130181) (lf 105180088500219139439820828) (lf 17046831230) (lf 125905424130181)) (node (lf 11946737814) (lf 8634112179769926238370) (lf 1597608) (lf 11946737814))) (node (node (lf 13355786375) (lf 1794255) (lf 8523849851) (lf 13355786375)) (node (lf 118207768879239) (lf 14295908548) (lf 3309867) (lf 118207768879239)) (node (lf 828755251310133384) (lf 121510330736797) (lf 139648178307096) (lf 828755251310133384)) (node (lf 103915996946589) (lf 1892455) (lf 126455917625396) (lf 103915996946589))) (node (node (lf 11342520453) (lf 15906480325) (lf 1153060609606910172) (lf 11342520453)) (node (lf 102265051635858) (lf 122060220809366) (lf 3342663) (lf 102265051635858)) (node (lf 11611185293) (lf 69825364451415) (lf 1376286) (lf 11611185293)) (node (lf 1630403) (lf 128108541542568) (lf 1925315) (lf 1630403)))) (node (node (node (lf 1204357) (lf 56630687883271) (lf 1957999) (lf 125359358771296)) (node (lf 14161240211) (lf 16040714383) (lf 3195139) (lf 14161240211)) (node (lf 1368227) (lf 53332555816989) (lf 10201727000) (lf 1368227)) (node (lf 103916265447589) (lf 6510313552) (lf 14228414548) (lf 103916265447589))) (node (node (lf 11074117765) (lf 114362498449544) (lf 811091) (lf 16913358972)) (node (lf 10182981059645553131524) (lf 14430150867) (lf 3260709) (lf 10182981059645553131524)) (node (lf 8412490009117514285188) (lf 139103322218715) (lf 11275534360) (lf 8412490009117514285188)) (node (lf 101716973658265) (lf 59380406698052) (lf 15302197348) (lf 101716973658265))) (node (node (lf 13355901063) (lf 1053962173398220994) (lf 114248139091603012690067514) (lf 13355901063)) (node (lf 963853893275631750) (lf 52232641470535) (lf 3211583) (lf 963853893275631750)) (node (lf 1044936279962468488) (lf 8265136760400524181660) (lf 98966515908636) (lf 1044936279962468488)) (node (lf 851282596235411612) (lf 56631426072614) (lf 139650057355316) (lf 851282596235411612))) (node (node (lf 11342651529) (lf 8707854109071898083468) (lf 1153060608667254972) (lf 11342651529)) (node (lf 88521223397517) (lf 1794139) (lf 3260747) (lf 88521223397517)) (node (lf 15906218125) (lf 69825364418591) (lf 14227767326) (lf 15906218125)) (node (lf 55531042086981) (lf 876643) (lf 17047249022) (lf 55531042086981)))) (node (node (node (lf 1597575) (lf 15503843527) (lf 140203773452495) (lf 138553498501216)) (node (lf 5704458259) (lf 1513262256791076940) (lf 3293443) (lf 5704458259)) (node (lf 55528894275589) (lf 68725987057749) (lf 12080775220) (lf 55528894275589)) (node (lf 103366241173668) (lf 141302345474209) (lf 15302156388) (lf 103366241173668))) (node (node (lf 1006706695) (lf 127557309071496) (lf 2056419) (lf 1006706695)) (node (lf 17044108140551) (lf 14430134419) (lf 3227943) (lf 17044108140551)) (node (lf 11745435815) (lf 139103053766813) (lf 116558433779736) (lf 11745435815)) (node (lf 12685107355) (lf 130307497681061) (lf 16912810108) (lf 12685107355))) (node (node (lf 84122371432583) (lf 7315529805) (lf 17114816699) (lf 84122371432583)) (node (lf 101715631349911) (lf 51682885648406) (lf 3195205) (lf 101715631349911)) (node (lf 1433773) (lf 69825498701915) (lf 123155772080156) (lf 1433773)) (node (lf 1040415) (lf 1071984270166999206) (lf 14362894422) (lf 1040415))) (node (node (lf 918828892453732493) (lf 7449747535) (lf 141304358887647) (lf 918828892453732493)) (node (lf 6375596055) (lf 6241869851) (lf 3277149) (lf 6375596055)) (node (lf 1466419) (lf 123710025162959) (lf 15435874334) (lf 1466419)) (node (lf 14295867589) (lf 1925347) (lf 126458065109076) (lf 14295867589)))) (node (node (node (lf 1089541) (lf 15503777927) (lf 1144045712696787118) (lf 15772450916)) (node (lf 3557007385) (lf 15101206733) (lf 3211529) (lf 3557007385)) (node (lf 95119098552453) (lf 68725987057693) (lf 15302000740) (lf 95119098552453)) (node (lf 12349489318) (lf 9445746397716005126304) (lf 16912769148) (lf 12349489318))) (node (node (lf 4764917767) (lf 1695949) (lf 1859763) (lf 4764917767)) (node (lf 10256524826167014998022) (lf 6241820741) (lf 3162411) (lf 10256524826167014998022)) (node (lf 127004935774343) (lf 139103322218701) (lf 126454038577176) (lf 127004935774343)) (node (lf 1126003273486450842) (lf 1062977070778040484) (lf 116560312827956) (lf 1126003273486450842))) (node (node (lf 84122371432581) (lf 14027432133) (lf 8389607532) (lf 84122371432581)) (node (lf 101165338640520) (lf 122609976631447) (lf 3211591) (lf 101165338640520)) (node (lf 1532079) (lf 53332690001951) (lf 15771861020) (lf 1532079)) (node (lf 581699) (lf 15638257893) (lf 15302418532) (lf 581699))) (node (node (lf 936836693155233932) (lf 14027448519) (lf 140754603065566) (lf 936836693155233932)) (node (lf 123705863938193) (lf 16846135515) (lf 3309933) (lf 123705863938193)) (node (lf 1482931) (lf 140202699579599) (lf 17046683678) (lf 1482931)) (node (lf 15369543813) (lf 7315693645) (lf 139652204838996) (lf 15369543813))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb52227c3f1089d 0xe0231bc20d06b6 0x110418081a705be 0xc060bf81a085bf) (w 0xb0231cc2a905ad 0x8c231dc45d0856 0xd7c16d463d87c6 0x19061bf82e48c7f)) (q (w 0x11e2321c43f07ad 0x10cc16b46458872 0x119c21c82c48c8f 0x192e22884668c93) (w 0x19361bb821505d5 0x18fa327c1fd058d 0x140c25c463f8172 0x19461d183ca8973))) (q (q (w 0x11aa329c45108d5 0x195624184510392 0xf6232bc3e50779 0x196e10d8659827a) (w 0x11d232ec21b05d1 0x7dc161465f8856 0x198e10e82ea8cc3 0x2fa332c4830ca5)) (q (w 0x4740b144a38946 0x19a60fb82ca8ccf 0x76a335c3fb08d9 0x19b6216817908ea) (w 0x13c21c5c3530715 0x55411e84c709fa 0x19c609d81a28cdf 0x72339c1830325)))) (q (q (q (w 0x126c2644675843a 0xabc16244c982aa 0x19e609d81a48cef 0x129233dc1cb08d5) (w 0xd2416244a58a0e 0x6ac0d685a28cfb 0x8cc12f82348cff 0x1a0e0d685b28d03)) (q (w 0x1a160fb83470595 0x64a343c13d07b5 0x79c33a46898396 0x1a2e07e85728ceb) (w 0x36a331c3730cc5 0x11040d1468d81fa 0x1a4622983068d1f 0x53a263c4c702a9))) (q (q (w 0xc1a349c3e3027e 0x72072c2b901ca 0x1a2215cc5650ada 0x30400e430782fe) (w 0x118a2b6c5ef018a 0x1ac06d468987fa 0x1a5e21c84808d2b 0xb1a34cc1fb0781)) (q (w 0xd7c295469b8566 0x1a7e1ae83888d3b 0x1032350c45108f1 0x1a8e1de83c102d2) (w 0x1a960e181c902c5 0x13b2333c6670329 0x10a41d846a78a0e 0x1aae0bf81948d53))))) (q (q (q (q (w 0xef2356c35d05a9 0x7340b146af880e 0x5c403d41c5838a 0x73624d849882e3) (w 0xeba24cc1830121 0x110a24dc2c1085e 0x111c22e46b1830a 0x1ad622b81628d67)) (q (w 0x153a35bc0b101a5 0x124400546b98142 0xff41d744918926 0xe241b285688927) (w 0x1af612d845c8d77 0x58a35fc17f0321 0x29c2d141398272 0x130e26181548d83))) (q (q (w 0x8f2361c429075d 0x7040b144ed89da 0x6e433341c1838e 0x11820e3c3f90876) (w 0x1202333c2c10856 0x5940c946c586a6 0x1ae605386b882cb 0xefa363c07b00f9)) (q (w 0x122c00544098812 0x7040c9448b891a 0x1b260468442891b 0xb6a365c3190711) (w 0xd7c2b446cd8162 0x1ad61fc86b48d9f 0x158a368c4450d89 0x75c2b846d38142)))) (q (q (q (w 0x1b5e0eb85688dab 0x158a36cc45108f5 0x14c06946db8156 0x1b7e10383c08dbb) (w 0xb1a370c4450901 0x61c22146e383ee 0xc2416546e58566 0x6f40dd84428dcf)) (q (w 0x6f603780e28377 0x17fa374c0b105b1 0x99c1df46eb814e 0x2e42b946ed8782) (w 0x1bc615782c68ddf 0x1bce00c8015019d 0xb6437ac42f0795 0x1be620884748def))) (q (q (w 0x1bee007800d019d 0x1bf615a837305c9 0x1bfe06582b705d1 0x68a26bc50b09ad) (w 0x107a380c04f00a2 0xe941eb4703850e 0x1c1e22081a08e0b 0x1c26071802b0329)) (q (w 0x117a385c06501c5 0x82c1ec470d87fa 0x1c4622384608e1f 0x2a389c4110bed) (w 0xde417541cd839a 0x1c5e0af81d08e2b 0x65238cc32308c5 0x5cc0cf471b8256)))))) (q (q (q (q (q (w 0x1c7e228847b0e3b 0x652390c3a30799 0x4cc0d2416582ca 0x1c961d183ce8e47) (w 0x1c7e0bf871f0d49 0x65416381fb025d 0x1ca619d82c48e4f 0x8ba395c02d058d)) (q (w 0x1362396c2d90416 0x13660fa823d0d4e 0x1a9e0178167025d 0x1a9a025c04b02e1) (w 0xfe422c4171821a 0x8a60f3822888b3 0xe9a20ec3f50839 0x7a415d43a783d6))) (q (q (w 0x8260f282088577 0x102a20fc3f5083d 0xfcc206440b87e6 0x4be086812e881b) (w 0x4c2096c10d0259 0xfd43814131821a 0x10161f584048d4f 0x5f2084c1090269)) (q (w 0x7740fa41358216 0x7d60ef821082fb 0x462108c1df0425 0x7740f94119820e) (w 0x84e1f6841483e7 0x1a4a08dc1070235 0x16842b6441580ba 0x125e24b800a8adb)))) (q (q (q (w 0x2a247c48f0015 0x12fc0aa400b892a 0x12fe2608154892b 0x4d20aac4c502a9) (w 0x133409a44c18996 0x1316274823c826b 0x8f2265c4eb0479 0x13c411e44cd89de)) (q (w 0x8f6279823c89d3 0x1252227c50d089d 0x142426244958a12 0x12ae28584aa898b) (w 0x12fa247c50b091d 0x142c26544bf8a16 0x12b628384ac8997 0x138225bc507096d))) (q (q (w 0x140c25744e18a0e 0x138e28184e2895f 0x552005c5030015 0x140c26641558a06) (w 0x136e27e84da899b 0x13e2272c4fd09c9 0x13f424b44eb89fa 0x13a627e84e8892f)) (q (w 0x12f2259c4d30965 0x179c00e44bd89a6 0x916122801c89a7 0x720f4c1e90039) (w 0x162400e41e583ca 0x79e0f3801c89df 0x720f5c1eb0039 0x92c00e42418482))))) (q (q (q (q (w 0x13c62d3801c8497 0x72279c5df0039 0x17ac00e44f98ba6 0x140e2f7801c89fb) (w 0x72283c5d70039 0x14d400e45098bc6 0x14362ed801c8a17 0x93a00ec5bd0039)) (q (w 0x1634127401b8036 0x4e009824e8a6b 0x14d200bc017049d 0x1674269424f8b3a) (w 0xe9e08983a689a7 0x7aa277c10509dd 0x160c27841eb8226 0x13ce2cb84f289e3))) (q (q (w 0x13f227cc58f09f1 0x168428144fd8b3e 0x141e2c985068a07 0x142a284c5990a11) (w 0x1654286450b8a5a 0x762c3801c8a1b 0x14d623183fb0785 0xb2c1638309087a)) (q (w 0xacc0fe81e88b13 0x163619d82c50596 0x6540b2802b025d 0x31406081e48b33) (w 0x104439187208b3b 0x102c0b6846a8b4f 0x174e13384390b7b 0xcec32482c50596)))) (q (q (q (w 0x5940e881928baf 0x19ba2edc43b08ae 0xec41d983eb04b6 0xdb41b484e88bbf) (w 0x179e20885c68bc7 0x5fc2f5c1230329 0x1a3c09d81e88bdf 0x16f62de84668d27)) (q (w 0x13c2381c2b303c9 0x72397c0c50182 0xf5a398c0c50182 0x13540f94733827a) (w 0x1cde228847c8e6b 0x1ce614982950479 0x1cee39c844d08e9 0xe2239ec3ff084d))) (q (q (w 0x13fc202473f86b2 0xd5c1c444ff89d2 0x1cfe185873e8e83 0x12823a1c2690815) (w 0xc3c3a044a18016 0x1d1610a86408e83 0xb12330c3450cc1 0x24c24b47478666)) (q (w 0x1d2e20883ca8e93 0x184041474d8746 0xa541c7408380e2 0xfac1f684268e9f) (w 0x1d4e06685028ea3 0x78c2ee84930bd1 0x111c38645dd83ba 0x1d5e18b86888eab))))))) (q (q (q (q (q (q (w 0x11823acc3f108b9 0x774160475b8896 0x5fc0cb475d83c2 0x1d8610d82e48ebf) (w 0x940f981cd09b9 0xfbc1d8476383ba 0x1d9e21883ce8ecb 0x126a3acc3eb0eb1)) (q (w 0x2ba201c40303de 0xfc1e740af8942 0x1da61d183b08943 0x1dae13c827d0795) (w 0x7ca250c03d0941 0xe8c1d7476d84a6 0x25c049832a8edf 0x13b4266849109ee))) (q (q (w 0x65c21d846a8ee3 0xfc41f684748ee7 0x1dde10d83d48eeb 0x11d2250c3a30941) (w 0x1de61b0838d04ee 0x117a3b2c3eb0ec9 0xc40f246c38d86 0x1df6244847c8ef7)) (q (w 0xb223bfc2af0cb9 0x4343bd4781855e 0xed608a83b48ef7 0x1e0e1f583ef075d) (w 0x18ea3c2c01b03cd 0x141a31dc25304ae 0x182400d8013002e 0x134626881da8f0f)))) (q (q (q (w 0x1c9a3c4c4370901 0x1c9e327818302ca 0x1e2e10e80cd05d1 0x13a23b0c2af0ec1) (w 0xe221abc36106ae 0xc7c1c44361862e 0x44408681908f1b 0x1e3e21d81948323)) (q (w 0x1e1610a821d0f09 0x193a3c8c253075d 0x112422e464f855e 0xe9e1fb83a68f27) (w 0x1e5611a802d0459 0x1c1a104c2090459 0xbfc22c42e185c2 0x87406682ea85ff))) (q (q (w 0x1e6622384748f2f 0xe323cdc291071d 0x1040fa476b8ed6 0x9dc13983ca8f3b) (w 0xeba3b5c76b04ef 0x10d23cfc1dd03c6 0x4540ca47a182ee 0x1e9609b819e8f47)) (q (w 0x1e9e040802900fd 0xb923d4c3630719 0xa403c47ab86fa 0x38a014c07f0102) (w 0x12403d407980d6 0xcec1654049851a 0x1eb61fe86c280ff 0x1ebe0d1804501bd))))) (q (q (q (q (w 0x38a3d8c0c905cd 0x16c0f447b380be 0x37402180e28f6b 0x122c26a817c8f6f) (w 0x6540b2812e8f73 0x1ef61af838c8f77 0xb0a3dfc3a30925 0x1c7435a47c183da)) (q (w 0xb0a3e1c47f08fa 0xd541c447c583f6 0xe9422147c7861a 0x1f2e03180e28f93) (w 0x1dea3e6c3170eb9 0x1f3e0cc81930306 0xf523e8c1fd0595 0x16223e9c417042e))) (q (q (w 0x1bc06f458983f6 0xeee1dd82c88fab 0x8223ebc1fb058d 0x7ec1e242098f2a) (w 0x1f6e19c82ca8fb3 0x1f76172804f05cd 0xbaa3efc2670815 0x7ec1de42238446)) (q (w 0x1f8e15786608fc3 0xf623f2c2af0cf9 0x1f9e10f83a5027e 0x8ba3f4c33d0589) (w 0xb2a3f5c29f03f2 0x198c00b47ed83f6 0xacc16246638c9a 0x88e06382228fdf)))) (q (q (q (w 0x31c10e87eb0cc5 0x5bc206466380b6 0x1fc615987d68fd7 0x8ba1b9c3730d21) (w 0x86c1ed469180ca 0x166603785988fe7 0x1e023fac35f0711 0xad417347f783f6)) (q (w 0x1fee0d685a48ff3 0x3823fec13d0299 0x3143d747ff80b6 0x32416c85d48f5f) (w 0x20060f081df0162 0x192a401c3090711 0x37a402c33b0906 0x4f40d14807835a))) (q (q (w 0x202e03780e09013 0x16922ccc59901bd 0x200640080df00de 0x1d2e0f181df0e95) (w 0x4b23fdc7fb1001 0x6a40c9412d82ce 0x6a409286aa82cf 0x20360e581969003)) (q (w 0x5361f180670299 0x5c009801b09f1 0xaa416c480f8bf6 0x204e08483ce9023) (w 0x73240ac3a50cb1 0x142a40bc09b015a 0x150c00980170036 0x206e15984989033)))))) (q (q (q (q (q (w 0xdce19782b506e5 0x207614c829f002d 0xbaa3d5c2b50f55 0xf8440a481f8192) (w 0x5d4147841c902b 0x208e13982109043 0x1b22412c2a70869 0xd941c446c9874e)) (q (w 0x19c60668670904f 0x13ba2f7c1a90bdd 0x1662414c0c50182 0x20ae40081a902fe) (w 0x6a418085ef1051 0x4f436480ce9053 0x71c0d0819f009a 0x20040d4817f020a))) (q (q (w 0x5fc0c98829059a 0x6a40bf87a50352 0x32c2f584ee819f 0x16440bf81a90ce2) (w 0x16040d48301019e 0x12041a982d6819f 0x13be0a08704820b 0x10222c0c65f05ad)) (q (w 0xabc3eb44098252 0x17ae1d287768b23 0x197e240843905d9 0x19c6223835d0df1) (w 0x1b26223835d08e9 0x362382c2b30e4d 0xf62393c0c500b2 0x63209fc13f043e)))) (q (q (q (w 0x102a083c1070216 0x6f2085c26d02de 0xc543a7416f835a 0x1dde03780da8e9f) (w 0xcaa414c44d0869 0x10ac356482d84aa 0x196a417c77904e6 0x41c2c2465b874a)) (q (w 0xabc39440cf819e 0x16160d680d8820f 0x14ca418c1ad0fa9 0x9b43f545338ff6) (w 0x1fae053853284db 0x196a393c1ad0e4d 0x11442ed465b87c2 0x1c1600c87048bb7))) (q (q (w 0x13fa201c3210805 0xc8431d44ff87d6 0xc2c18a823c8c77 0x33c04e8748862b) (w 0x1dcc21c83ba8e93 0x72c1a4846b08de 0x5a43ef82c88777 0x19ec3b9846f0872)) (q (w 0x1ee233dc3490396 0x120c3504773819e 0x1ee622884428d43 0xb5a3efc0390211) (w 0xd5415587fb816a 0x7cc26a84c50916 0x13ec1b844d5819e 0xad417643718996))))) (q (q (q (q (w 0xc8435e82c08997 0x1af606180dc89f7 0x20ce1b2835f0c19 0x20cc2b8835d0afd) (w 0x20d620c83da9067 0x1aa61fe86a90e19 0x59a27fc4ff084d 0x11c175416782fe)) (q (w 0x86c37e40478086 0x11341b384748dfb 0x2e41b482d6906f 0x20ee27382109073) (w 0x33c1b3836b0cdd 0x20fe21e82c8907b 0xe22420c0b901a5 0x177a421c38d04aa))) (q (q (w 0x33c24545df819e 0x2e067800a8917 0x732247c0cf091d 0x33c24841cd819e) (w 0x125e06784968923 0x1322263c0cf098d 0x33c26144c9819e 0x125606784948987)) (q (w 0x55225fc0cf097d 0x33c3374155819e 0x1dc606787708cdf 0x1d8a057c0cf015d) (w 0x33c40b4763819e 0x205e0d68544819f 0x20b4422c4cd09ed 0x17ae1ef85ea905b)))) (q (q (q (w 0x422423c497098d 0x19da424c4970976 0x122c24e484b8612 0x12dc084448b80aa) (w 0x5c286484d8986 0x213e30a801b0026 0xb9a428c1cd0479 0x522429c2b70196)) (q (w 0x4e2015c14f0056 0x6ac1804139821e 0x128e24784a28293 0x73e0ab815f039d) (w 0x13b235fc1a90d7d 0x1c6a42ac35b06aa 0x31426948578356 0xfcc3f048598182))) (q (q (w 0x2543b147e187ee 0x1f861f287e08ec7 0xfdc1fc82af0885 0x73441d485b82fe) (w 0x69c10586cc9077 0xfd41fb87328d9b 0x1cce0eb857a87ef 0x36a42ec35f0af5)) (q (w 0xde4240485f81f6 0x18ca430c3f507f2 0x218643088638e66 0x1eb2432c3810901) (w 0x1ac11a486783da 0x46425684c290d3 0x1124188845c90d7 0xfe423d476d8eda)))))))) (q (q (q (q (q (q (q (w 0xdbc2bd486d87ea 0x1416264850490df 0x117a438c1150319 0x9c26a4873888e) (w 0x21d605385ca89ab 0x15ea43bc6770bf5 0xffc337436586ca 0x1b9e0f686e690f3)) (q (w 0xeca43dc1330e41 0x5e40c6487d8232 0x2206152839a90ff 0x1ce2441c4c90e71) (w 0x22161c4838d061a 0x221e05a80bb0399 0x19ba444c44b08bd 0xeb40c6488b8526))) (q (q (w 0xfde1f183f6911b 0x1242447c1a90601 0xb5c01d82ad0042 0x74c05c84c305b6) (w 0x17941f4857b1082 0x111c37c48918a86 0x182443086149127 0x29424848919122)) (q (w 0x2d627680b50176 0x17941f4830b0c72 0x225630485431122 0xebc1e5804109a9) (w 0xfa43b483a30e42 0x10943f0861f0bca 0x182444a85fb0846 0x16d414983891086)))) (q (q (q (w 0x13564488543071a 0x74c337873f10ed 0xfdc31384d50af6 0xe3442183090526) (w 0x16d42f283e90712 0x122423d43f79122 0xfe4241847889ab 0x974213457b87ea)) (q (w 0x11cc0ea883d04aa 0xfa61fb85e507d2 0xd4c2bd886f0c65 0x15ee30a862f07ee) (w 0x18542bd88610c11 0x72c050855e8af7 0x21d42a185b502ce 0xfda2f2c62f0a86))) (q (q (w 0x182230fc57b10ba 0x17942fd861f10b6 0x121c1a484668c3f 0xfe404f84810abe) (w 0xd4c2a183f307ea 0x187c2e5838307ee 0x18bc2bd85e50bf6 0xe7e152839e87e7)) (q (w 0x100422e8255084d 0xfcc1f487108a87 0xfa4240863287d3 0xfdc1a983f507f2) (w 0x21c40a343e98c12 0x185443083e88abf 0xfa41b283f687d3 0x18cc244847886cb))))) (q (q (q (q (w 0xd4c1fa83f906ca 0xfa41c1845b07ee 0x754263436587e6 0xfce250881087d3) (w 0xd921fbc2a909f5 0x1e9c29144fb81ba 0xe4c27d88590092 0x6b44368481072a)) (q (w 0x5841fa83f90b6a 0x1ccc319861506ca 0x1be421483cc8093 0xfe443241618822) (w 0xb34126824907ea 0x126024838310c6 0x4ec269806301bd 0x6b40d081a5030e))) (q (q (w 0x18241b280c90b6a 0x120c39b40498092 0x93610782d88493 0x10d21b2c887039a) (w 0x54e1f881530982 0xca21c9c20f07e5 0x54a194c4cd09ee 0xc2c276415387de)) (q (w 0xb54421838904e6 0x159a1cac2a9071a 0x75c2b343f38172 0x122a1fcc5b907eb) (w 0x159c42084c18076 0xb6404b80a50b4a 0x117a266c2a907e6 0x8f2269c3eb07e2)))) (q (q (q (w 0x29c2b444f78622 0x148e05c856889f7 0x4d22bdc8410ad1 0xfdc11e45b5892e) (w 0x172e1b3836b088e 0x179618a82730719 0xc1a02dc05b09f9 0x12441ca45fb8356)) (q (w 0x5863918160872b 0x1512304c14307b1 0xfbc21a46158356 0x9ec213461f87e2) (w 0xc44276462784e6 0x74c261462f8642 0x1c8e12d84628c67 0x14cc04380ad0729))) (q (q (w 0xe5615482d5007e 0xbe1e1802f0259 0x4b6088810f033d 0xb62399c0ad09b1) (w 0x129c13c836d017e 0xaa4067800b047a 0x2e04d80ad0a66 0x12c2253c0c50a19)) (q (w 0x13f23d3c17d09b6 0xc043f0c0c1018a 0x188430a817f0e36 0x136242cc5cd0a8a) (w 0x58a42dc0250a66 0x1240e241638092 0x70602481c0838b 0x1a92351c0490d45)))))) (q (q (q (q (q (w 0x12438f46a58092 0x4e02480128e3f 0x6a00bc049002d 0x124246401b8092) (w 0x1e160248784891b 0x2072331c0490cc5 0x12409c481d8092 0x4e606084a68093)) (q (w 0x129e29980870945 0x118242ec0130039 0x1c74240486185f2 0x5fc0d5819490c7) (w 0x1a92432c53b0b86 0x64c436c4810e3a 0x18640bf81ab08a2 0x9242a2486f8b2a))) (q (q (w 0x21d629d854710e3 0x1f0c43bc10d0329 0x6ac0bf84830caa 0x224600d84fc8cab) (w 0x8f2266c4cd0a5d 0x1d7404b81ef06ca 0x225615480a50582 0x194244bc3e30459)) (q (w 0x7bc1b8827904fa 0x226615482c10eba 0x226e2e780a70a8d 0x22760ee874f09b1) (w 0x217600d801710b9 0x14d243bc11110ed 0x6c278453583da 0x1c7c0b3489f8026)))) (q (q (q (w 0x13ee27d852a9143 0x1c401948a386be 0x12b41d6811a914b 0x96c2168855031a) (w 0x159a1d6c46308c2 0xec16c48a786be 0x221c06988a9839a 0x15d2455c2a9012e)) (q (w 0x229c400857d0d12 0x10b40c648ad86be 0x15a41d6857c915f 0x943ae835f115a) (w 0x13321d6c2a90582 0x1512456c1ab0352 0x94c11e48b188c2 0x943ae838f1156))) (q (q (w 0x2102459c2a90582 0xaa404b80b91152 0x4c00b88909153 0x22d61b685689123) (w 0x22de40086890a79 0x22e61b888a90479 0x13740be88990aed 0xb6405888871012)) (q (w 0xeb445c827906da 0xaa416080250eba 0x22dc39188ad02fe 0x226615482c1099a) (w 0x16bc38d872f0341 0x1c6e456817f0d12 0x1a242ba836d10b5 0xaa4160871b1002))))) (q (q (q (q (w 0xb04391889901a2 0x170a38dc8610552 0x118a430c53b014e 0x22c4298842d111a) (w 0x22e41b684fa911b 0x1d741d681ef111a 0xaa438d82c1004a 0xf141f0853e9133)) (q (w 0x9e413e81150796 0x118c39983fb031a 0x14c429e842d0852 0xb040f6875d1162) (w 0x2264266871b0552 0xb6405d87728e67 0x1ccc04b88b904f2 0xb04012875d075a))) (q (q (w 0xb0439188990552 0xda427d47338552 0x1182399c71b0e66 0x1c8c42d475d915e) (w 0x3442b4836d06d2 0xaa4160871b0d12 0x1e9c08d471b8e66 0x96c230842d031a)) (q (w 0x94344871b08c6 0x22e238dc2a90582 0x7bc2be836d06d2 0xeb415482c1014a) (w 0x1072391c71b0bd2 0x67c38e823f027a 0x6640b5848100ee 0x176c27e81230066)))) (q (q (q (w 0x37c08080fd0182 0x1bc0bf81bd0f5e 0xb0445685b703da 0xd4c15487230a8a) (w 0xeb438d86170c6a 0x1dc400862080ef 0x6f203bc71b0b6e 0x205c2b0816b81fa)) (q (w 0x173405380ab0a8a 0x1c6c2db861700ee 0xd544594077875a 0x21b40b343ad86b6) (w 0x13342a3852d08a2 0x1f0a38dc8ad02fe 0x155c2b1810d0906 0x284183819502ca))) (q (q (w 0x5fc456871b075a 0x218a38dc07706a6 0x1a94419872388a2 0xd4c166819310ee) (w 0x1f0a399c8ad02fe 0x16e42d6848302ca 0x1dce456817f0b06 0x21bc43b84831141)) (q (w 0x16623d3c773115a 0x15b40bf88ad1002 0x1ccc3b985ef0f4e 0x166603b83530e36) (w 0x1ae429480ab0a61 0x1a2e34585488d73 0x152438dc0fb0a25 0x4f41f1814e8e67))))))) (q (q (q (q (q (q (w 0x6b41c9857700de 0xd541ad800b113a 0xaa41608025075a 0x15a43a7835f0ace) (w 0x194a1c9c35f1146 0x92443043ad838a 0xe4c12485c28ca7 0x1dce2cc835300ee)) (q (w 0x2ac2ab80fb0a39 0x4f41f1802a8a3b 0xf9409381508057 0x83c00581ef0c1e) (w 0xb64286802b0c22 0x1c9c06c80b10182 0x15cc1b4806f0a3a 0x34415485ad035a))) (q (q (w 0x6400882b88057 0x1dcc124802a81b3 0xaa41c986530582 0xae2cc807706a6) (w 0x158c419816b0c31 0x226c2e781ad0156 0xb342cc802b0b72 0x1de05288aa8057)) (q (w 0x59c43b87230d49 0x13342be81ef82fe 0xac18b835f06a6 0x17ec2be4369915a) (w 0xc5c18c83690a92 0x6f21b4c02b06be 0x22a21c9c5b7035e 0x166611e851d814a)))) (q (q (q (w 0xbc4190857306da 0xda429d85d90056 0x1c9c0f786168e4f 0xda42d688ad06a6) (w 0x48c09c830083df 0x16b40f780d110ca 0x37209cc8ad06d2 0x153407e870b0e5e)) (q (w 0x15da0f7c8ad099a 0x68c404813307a2 0x9e413e88110162 0xc84178856b06e2) (w 0xac19181ef0056 0x70213ec17f115a 0x1c9e0bf81670f4a 0x1dce08786f30345))) (q (q (w 0xac191872703dd 0x5fc45681390ee6 0x166429447a7859a 0x9f41b687a70aa2) (w 0xc8c190836905e2 0x5aa13ec02b0272 0x5fc0cf4599915a 0x1f0e20784808f4f)) (q (w 0x4cc09e855b0e42 0x20042ed85590f4e 0xc8c0f7827d0b32 0x4e4456802b06a6) (w 0x16dc32a84cc83df 0xb343b9872684fb 0x1c7c332459982fe 0x2842b0854b0906))))) (q (q (q (q (w 0x9f445688750b32 0x41420787208b33 0x18a43ea81330162 0x176c15487a7027a) (w 0x34442c80fd115a 0x7bc2cc865504fa 0xac18483690272 0x166432a839306a6)) (q (w 0xd4c1b4813903de 0xeb2082c02b0612 0x41436741398906 0x8f428e837083df) (w 0x22d413ec02b05e2 0xc840f785bb0a62 0x168a1b4c1050056 0x153c1b480fd02de))) (q (q (w 0xac0f785c30646 0x9242e64369820a 0x4140f785c306d2 0xdb42b9410586a6) (w 0xda60e9866e83df 0x183a1c9c0c50cf1 0x83c30888150f5a 0x33c05e82d90416)) (q (w 0x16b42ec82a9057e 0xbc41b8823d062e 0xac18b85d90642 0xac18b81ef020a) (w 0xdc60c484fa83df 0x624430810506be 0x71433543ad820a 0x12042078419084e)))) (q (q (q (w 0x2c440544fb88a2 0x13ec2bb820f05b2 0x15f42b381ad01b2 0xd41c282a90e36) (w 0x14cc1ad8315019e 0x7bc1d6835f01a2 0xd4c0158309020a 0xac1af83190a92)) (q (w 0x11443e1842681b3 0xdb4194825504ba 0x14cc17883530ae6 0x7bc30b802b01a2) (w 0x41405583ad01b2 0x7be1b8810481b3 0x14fa194c0a70209 0xb64105820f102a))) (q (q (w 0x2c3d680bd0a7a 0x133417882a9057e 0x7bc194802b0642 0xd4c1948871020a) (w 0x404288400b81b2 0x220428a40bd81fa 0x2f41a9830902de 0x2ac01580d90016)) (q (w 0x49435f400b820a 0x4161b6857e81b3 0x151a0f7c3a31025 0x22b4082827d02d6) (w 0xc842f685b90b9e 0xc8c2b183170c32 0x382082c00b0056 0x3863e5806f0ada)))))) (q (q (q (q (q (w 0x382082c0a70209 0x151c07e80e1835a 0xc5c30c85b9020a 0x2c01583230ac6) (w 0xac18386348057 0x151c36988ad0016 0x29c2e7402b8016 0xae00585470056)) (q (w 0x2c082c2cd1065 0x17bc2b687d484fb 0x2c01585b9035a 0x186407e86da8643) (w 0xac19085cf04fa 0x16e401580e10016 0xc1c294400b8016 0xae2988545115a))) (q (q (w 0x77c01580770bc9 0xe2418b831905aa 0x129a015c00b0552 0x33c18a4077815a) (w 0xb543f5838d04e6 0xb5401f83890552 0x2c01586390552 0x38614384788057)) (q (w 0x1cdc36c828b0701 0x16dc44785cc84fb 0x15342fd85a28643 0x202c07d85168653) (w 0x153a1c0c0b1060e 0xc8419483810602 0xc5c31c80b10cfe 0x2c01583890632)))) (q (q (q (w 0xc841ca86388643 0xae005802b01a2 0x223a190c6ef0a75 0xca626686390162) (w 0xca21c0c0b10601 0xc8431c43298016 0x14c429186388643 0x1f52194c00b0652)) (q (w 0xe021cac5a30cfe 0x2c19486390cfe 0x18e405887d48703 0xca41c085a30cfe) (w 0x2c19043298016 0x124431943218056 0x34404380ad00ee 0xaa416a803f0bb2))) (q (q (w 0xca401583210c72 0x96c0be40778016 0xaa4160888d08c6 0x69a0bec45b0312) (w 0xf8c32c8321887e 0x18bc106853f027a 0x33c24884dd02fa 0x13340538087015a)) (q (w 0xfc10587eb0162 0x189c14b842682fb 0x206412886d9081e 0x120c329837b06ea) (w 0xd0c241864b07f6 0x33c35c854509ea 0x1fac03b8189014e 0xaa416a817d007e))))) (q (q (q (q (w 0xac194800b0c72 0x33e0c388088057 0x153428a80fd0d29 0x5f405e877682fb) (w 0x2c31c80ab0162 0xae19480770056 0x15fa03bc017113d 0x2c2a386390172)) (q (w 0x5fc40440bd8056 0x2f441885b882fb 0x2c01586390162 0x14241f186588017) (w 0x2f609e819e8057 0x58a14bc8870b95 0xfd40054329837e 0x25c05281cc8703))) (q (q (w 0x10d40448134875b 0x13643ad86b30756 0x13a42238025057e 0xae0f5802a826b) (w 0xe8c1d980230231 0x15da1d5c53d0a7e 0x172c1d6820f017a 0xdbc15482d903be)) (q (w 0x14ac0bf88ad0016 0x11e6005836f0702 0x133631483070ab5 0xc1c2ac44f582fa) (w 0xc1c2a444fb8c42 0xdbc295857d0142 0x11e623c88ad0016 0x172c09a84b30755)))) (q (q (q (w 0xdac1b382a90a66 0x4d6005844707ee 0x4d4052856b052d 0x5f4400800b06de) (w 0xe0445684790162 0x13342398650826b 0x22b416980a109f6 0x20040be81350a56)) (q (w 0xe0423c80b1115a 0xae209ac00b06de 0x17bc3ea80c1018a 0x4d4005836f035e) (w 0x18bc23041358702 0x75c22380bf094a 0xaa416a803f03be 0xe0205fc00b0c72))) (q (q (w 0x4d431c80b11056 0x2fc18880b4852f 0xb540ef844707ee 0x18e415480870582) (w 0xb543cc827b0016 0x13ea05ac00b0552 0x5f405084cd0b4e 0x18e405888010a56)) (q (w 0xa5c1c088ad03ae 0x2d609a80b50016 0x2c22382bf08c1 0xe8c4148894817f) (w 0x200427a84fb041a 0x2c425380a10552 0x75c0054297807e 0xafc45682968623))))))))) (q (q (q (q (q (q (q (q (w 0xaa416a8311004a 0x942da800b0c72 0x77c0ea8381010e 0x18e415482d5007e) (w 0x4d405a80bf0016 0xdc4043c00b0dae 0x5ba05ac00b06de 0xd7404380ab0d16)) (q (w 0x159c05a800b06de 0x128a05ac00b06de 0x26c056803f03ae 0x1fac31c82d5014e) (w 0x2d4043800b0552 0x4f4390853e8017 0x205431240878266 0x1d94105820f0c3a))) (q (q (w 0xf34312409b85b2 0xfbc1f68133027a 0x4241e68210815b 0x54a05ac4b909c6) (w 0x2c416c80b50112 0xaa421a80ad0346 0xfbc1f6823b07e2 0x1724456817f0b66)) (q (w 0x2c404d40b58016 0x2b425781a30232 0x2d4002800102a6 0x22b40bf85b30552) (w 0x68a000c00b0b92 0x16cc31c80b1015a 0x5ac309409b8016 0xd7c2bc40ad8aba)))) (q (q (q (w 0x29c0558541015a 0x26c00580010b66 0xaa41f8843502ee 0x150204dc00b07de) (w 0x2c04d8683014e 0x1a9c1eb40018002 0x9b4019400b87b2 0x99c206409b878a)) (q (w 0x542056c3c1077e 0x4740b140b5824a 0x2fe0c981990302 0x6a09ac4010cdd) (w 0xb520a9c3310682 0x9fc114416b8416 0x79a0b7c233046e 0xe41e741818e02))) (q (q (w 0x83c106885084db 0xaa63538658852f 0x127a188c3e50fcd 0xf8c3fe436b8956) (w 0x4e61a1813886df 0xf621c0c4210ca1 0x2c40b043ab842e 0xa2c39b416185ae)) (q (w 0x1dc21e2c45108f6 0x4ac1e043f18526 0x10641eb43f783fe 0x85e10b83da88e7) (w 0x1260b1804908e5 0x1b62239c1f90d5d 0x1b6209cc1390832 0x98c2de4479883a))))) (q (q (q (q (w 0x11e61e2847888f7 0x13ba23dc47b08cd 0x1d413744a58832 0x101c0fc834b0542) (w 0x23c18282ba83f3 0x61435881bf011f 0xc161be84ca837f 0xe4a253c17f10ad)) (q (w 0x6a40be4393835a 0x12ae080888082fb 0x128a257c2ab1071 0x77c41d44a38a66) (w 0x2fe0c880be8973 0x22820c8c1dd09b1 0xfac09a44cb8352 0x13661f58878899b))) (q (q (w 0x19ea14bc1df052d 0x99423343bb8776 0x10ee21d81a689c7 0x13be14f82990025) (w 0x152a109c5050425 0x153227ac52d0142 0x128a27dc52f0142 0xf4637b83d1007a)) (q (w 0x15d205fc6a5017d 0x87c0f344a383ae 0x2c419083d88a0b 0xd7435682d70416) (w 0x10fc0c280488a23 0x157609e819f0a3b 0x13a441182f305a9 0x2ec16b459989ca)))) (q (q (q (w 0xa4c274859905e6 0x169e0fd807e85e7 0x15ba2dac2b30cf9 0x9ec33745cb8002) (w 0xb5c16d85810556 0x9ee1ae81d51086 0x17961d283df0d31 0x1b7a268c15509a1)) (q (w 0x1b322fdc3a5024e 0x11d420783db0c86 0x14461ae85110856 0x18be19d83430aa5) (w 0x44c0ae82a907ad 0x120c09c42a9827a 0x18e624b83e88273 0x17ec18886e50a15))) (q (q (w 0x67a321c3e3074a 0x82c20783dd087e 0x175a329c2db0b02 0x19222ebc33b0fda) (w 0xd2433e82cb0ba6 0x19260eb85488ba7 0x175c32ac1d70ae5 0x5c00d81e48cd7)) (q (w 0x81e1038201049e 0x19ac33cc1d70add 0xbcc1f4466b8002 0x15ac1ae88430eea) (w 0xf1c0eb869f071a 0x18e2179c66b06ba 0x18e604a80a30176 0xb6a324c09f0c91)))))) (q (q (q (q (q (w 0x125c069866b8076 0xfa404a80a30c72 0x78416a46398eea 0x10f432c467b83be) (w 0xf8c2c6867d043e 0x19241f182a90d07 0xbcc238848708e2 0x12e4374868e8553)) (q (w 0xa9c1e380350286 0x1a2e2c1858c8c93 0x1a2c00b82710c91 0xb2c39481f70562) (w 0x121c31780950146 0x6c4000809f08e2 0x19e2154c2a905e6 0x1b5c15482f38002))) (q (q (w 0x10f438782d88553 0x7843564649854e 0x120c2eb41df83be 0x16e22ebc5630aae) (w 0x1a0e15485a10d06 0x174e1a487ed0ba5 0x19f2341c6830906 0x122c01d82d9054e)) (q (w 0x176404a80a301a6 0x27c15485d70d06 0x27c2eb86830dde 0x3fc1cf45d78552) (w 0xec16d851906a6 0x174405c88410916 0x17cc241862f0ade 0x42eb85ff0aa6)))) (q (q (q (w 0x254051809f0552 0x2104260863e873f 0x1a0e14984b88baf 0x25405185d70a91) (w 0x19f22a8c09f0aa2 0x1a0a2ebc3e30c92 0x11040d346498076 0x175c09e80b10cfa)) (q (w 0x192431f45d7827a 0x34c2b386498f7a 0x175c1f980950146 0xfce1cf8551078e) (w 0x87c0f386fb034d 0x110421e82b30cb2 0x154609e83e30cfa 0xfc22ebc6491081))) (q (q (w 0x34c1c688430076 0xd7c31f84af0fea 0x17e42b783f18172 0x422d83f30ba2) (w 0x21721cfc39f0146 0x19ac3a443f3868a 0x11f4263854f06a6 0x172442081d30272)) (q (w 0x120c05c84510b76 0x15a415485cf0b0e 0x2742eb42a9873e 0x168c2a8854f0126) (w 0x161c2df83c7059a 0x15a415485c30002 0xccc1f942a9873e 0xfce15582d6873f))))) (q (q (q (q (w 0x75c29545d786ce 0x19ae15485470c93 0x7ca2a8c2cd0aa1 0xec4263825b09b6) (w 0x63421881790766 0x14a4054814b022a 0x14f4287806d0aa2 0x14b41f18643027a)) (q (w 0x114400085370a82 0xaa433585310a5e 0x140c0eb82b884b7 0x6b406080ce8553) (w 0x10c632a8618819f 0x97e12f8283002d 0x14a619982b10585 0xccc2a8c2b10589))) (q (q (w 0xb5c15382c48c87 0x93c15884428cd7 0xb2a33ec1110226 0x114432585bd04ce) (w 0xccc1a2884e8d07 0x154619d8550868b 0xe6414186450589 0x6a438f464586f6)) (q (w 0x1a5612781e88d17 0xe3a34cc40f0db1 0xacc3da431d863a 0x36e3e882c501b6) (w 0x1ac153816b045d 0x1d8c1d7416b8cc2 0x16c4328820f0746 0x99c0b5852f04b6)))) (q (q (q (w 0x108c228864b0b7a 0x16e42d184250a2a 0xa4442180010b5e 0xd4c23e4425871a) (w 0x10962dc842508a2 0xc3c33781d30acd 0x16cc2a6869f8526 0xe3442183bb0b4a)) (q (w 0x109645384250712 0xc24357c7f50acd 0x13a2212c4250d63 0x20bc1f48423106e) (w 0x1dd40ef838d1086 0x11aa212c42506ba 0x1ab2358c4510d62 0x19bc2cc82ab007e))) (q (q (w 0x111437c827b07d2 0x210c184882f08d6 0x16cc2d28389071a 0x2741f8403f83aa) (w 0x8bc10c8076813b 0x1ac0b5852909e2 0xa440fd87f10fa2 0x5ae1c4838d0612)) (q (w 0x8662128515114e 0x73c17780ed1059 0x101c1e2847900ee 0x210c18482930c96) (w 0x116c12d8389071a 0x9ee2d985a50002 0xeec2a6809d0acd 0x16cc2d2845b04f6))))))) (q (q (q (q (q (q (w 0x16e410c88a70a5e 0x5ac28a409d884a 0x18e42d1416b86ba 0x866297835d0b4a) (w 0x7541c687411105 0x5ac10c83bb0a9a 0x16942d9809d06ba 0x1ac42dc409d884a)) (q (w 0xd7401f416b813a 0xfe2d6809d02d6 0x1d340b082d10b01 0x1a7c1c6409d8822) (w 0x16cc2d288430712 0xa5418e4161914e 0x36c058866a82d7 0xd2407d88a70b06))) (q (q (w 0x36e28a81610a9a 0xa4c41684af0acd 0x116c4218389071a 0x229c2d985a50002) (w 0x36e0b080db0a5e 0x20d20b0c8450655 0x83432842198282 0xa6c03b427b8826)) (q (w 0xc3c1c4431d8542 0xc3c39c432b86aa 0x2fa187c38d0712 0x167406f40bf835e) (w 0x2c4403435d8596 0xe24184806f0cd6 0xf9411b43bb81b6 0xb5a1e2c1fb00de)))) (q (q (q (w 0x159405f43f18162 0x5fc39140bf8ad2 0x2fe33f8569017e 0x15da212c43d08e5) (w 0x46c1b7814710f6 0x6342078023022a 0x19bc25681790902 0xd6c1a9816b10aa)) (q (w 0x51e1af857906aa 0x6b40a387330379 0x1144068853300de 0x2fc06d83bb06be) (w 0xeec1af835301b6 0x2fe16683bb1066 0x51e213825d02c1 0xdbe05180950399))) (q (q (w 0x24e01080930915 0xf420a3c147071d 0x74c04c80a9052e 0xcac2748423098e) (w 0x69a04cc2930a66 0x2a609983c90f42 0x8c61f281fb0461 0x5dc2118087034d)) (q (w 0x8c429e83a3086a 0xb5c16a80b10416 0x26441682ab05ea 0x116c149850f00da) (w 0x150429980db0002 0x2fc0c4825b0a7e 0xe241c682911086 0x2661f280b4810f))))) (q (q (q (q (w 0x1ee415383f10d25 0x14b406d83a70dca 0x1a9205ac0bf08a2 0xeee0bf81a90f4a) (w 0xeec06c80bd0169 0x36c2f781a90a5a 0x14f205ac0bf02fe 0x143c0368099013a)) (q (w 0x2c432940998352 0x26429f817d027a 0x14c40d480b50a8e 0x21e05f80db010e) (w 0x26621782cf0795 0x21e05f869d010d 0xab404ec0a30915 0x83c33d82d701a6))) (q (q (w 0x12bc41640b585b6 0x27c416417d813e 0xf32167c2d50556 0x20b417a84230152) (w 0x8c42ba83a3013e 0xa4c148851300da 0x422d82d10416 0x21c05c80b101b6)) (q (w 0xa4c421867b059e 0x21c1c68389016a 0x2e42bc845b0002 0x2ba054c087016a) (w 0x8401d8093055a 0x19ec06982d705b6 0x21c05480010a46 0x2a636b85ce8127)))) (q (q (q (w 0x116c149817d0aed 0xe34421867b0002 0x171c31280870712 0x24e05f825b0126) (w 0xd541ad809f02c1 0xd6c1c7814702d6 0x2541b240b586aa 0x1ce405a41478146)) (q (w 0x2d604c814706aa 0xd4c0a3c4510901 0x21c04980b5081e 0x34a05ac45b0002) (w 0xb4c107817b013a 0xfbc04c83cb0c3e 0x21c04980b507da 0x15ac2b48093020a))) (q (q (w 0xd7c2bb809306be 0x21e05f825b0126 0x59c0d4812d0775 0x8ca043c0db010e) (w 0x1bc3f881fb0a0a 0x24e2f2810d0bf6 0x8a400b84250cc1 0xf14294823304fe)) (q (w 0x7a204cc1fb00de 0x49412d409d8026 0x1a0a049c5e50126 0xfe405ac33b0906) (w 0x1fb405fc0870b5a 0x36e04385ad0676 0x10c4166864304f9 0xa6c3964105810e)))))) (q (q (q (q (q (w 0xd141638103054e 0x1f440fe80b10692 0x21c28681bd01be 0x1b941c9806f035a) (w 0xe9c082848708a2 0x41606d80870a76 0x2d42d083930b19 0x73a096c10501b6)) (q (w 0x199423c83bb0ba6 0x4b429685470906 0x4b6082833b01b6 0x1bc3e8856506b9) (w 0x59e19d81d7035a 0x1d34390820f1099 0x19220bec1d50822 0x41406d812d02ce))) (q (q (w 0x43c37981a6820b 0x254260412d8222 0x2e442080a305b6 0x1944107884882cf) (w 0xab43fd427d8e42 0x17640b38572859f 0x254051827c82cf 0x12041a9816684fb)) (q (w 0x11442ec827d081e 0x4ec28641678c32 0x5fc2f786e5033e 0x11440b385c30352) (w 0x9f20b3c0870c32 0x9f608284830d32 0x7b422788250591 0x13640c5876f02aa)))) (q (q (q (w 0xe8c25781d30bbe 0x9ec13e86310afe 0xe9c0b3833b08b6 0x20120aac10501b6) (w 0x62e2f6879f07f6 0x15a213ec4af06d1 0xb4619d86650776 0xb4413e84cb0b91)) (q (w 0x120c2de825104f6 0x4b40c5833b08a2 0x177a096c2cd01a2 0x15fc25781d30f46) (w 0x173c13d81a902fe 0x62c1d18155025a 0x41406d83a702ce 0x55607f8880825b))) (q (q (w 0x28c20782970ded 0x2e425786d9012a 0x188c241861d0aea 0x17120b3c0870c1e) (w 0x102c12881670d16 0x2014241866502da 0x183c2cb86230676 0x41406d8087025a)) (q (w 0x75c2bc817c820b 0x41608281d70aea 0x14ec04cc3e50131 0x36c0828087059a) (w 0x1544103807e825b 0x59e19d84830c8a 0x6b4034810101c5 0x4140b385470a4e))))) (q (q (q (q (w 0x262096c12d01b6 0x192406d8105059a 0xa9c1264099825a 0x25405182c90916) (w 0x7ec2b980b91082 0x27c2ab83490bb2 0xeec06c412d810e 0x21c09685c30b2a)) (q (w 0x41406d80990b4e 0x184405a862a8133 0x15da05ac099010e 0x26405a80db83ae) (w 0x36e06d862a816b 0x2d4043861102ce 0x21c2d640998132 0x5dc031855e816b))) (q (q (w 0x33c1c9819f0a1a 0x96c05a81ad027a 0x21e04385c30132 0x2640d4813d0f4d) (w 0x4fa043c087016a 0x19f205ac43d07c6 0x7dc2c6810f0756 0x1fc21c843d016a)) (q (w 0x26405f83e30e52 0x119401f407f810e 0x7ec1de85a70fda 0x2641ef8093074a) (w 0xa1c20e403f80fe 0x10ec176817307a6 0x1fe23e847f0872 0xf62043c37905c9)))) (q (q (q (w 0x16ca049c21b07c6 0x181c312861d0cb6 0xa4410d88968133 0x1e0c0f686250ea2) (w 0x26604c86070b66 0x7d427384bd0211 0x8ec1e583cd0082 0x26604c83ef07da)) (q (w 0x69a05fc2af05c9 0x10bc16a40cf8192 0x15ba082c27704ea 0x3c4073412d86be) (w 0x22e235808b036e 0xcbc22987c508f5 0x22c17340e78562 0xe7422982b506e6))) (q (q (w 0xe64152851b065e 0x1462045c001065e 0xcbc1cc82a501ce 0x44c221408b8116) (w 0x42e040e78222 0x427c40f18b7e 0x854172413f807e 0x1e540f4416786ee)) (q (w 0x8540b3879710a6 0x203a0bec3770532 0xf520c5c7870002 0x792103c4170442) (w 0x34a110c0cd0196 0x1d6c261423b8042 0x9461bc8248849b 0x11bc2368451090d)))))))) (q (q (q (q (q (q (q (w 0xb1c17e835084ef 0x1ac28b427d8596 0xb4e22086e285a3 0x8f20e8c1b703a1) (w 0xec1e742f5861a 0x128406980398072 0xdce22082e4865f 0xc2418b878109f1)) (q (w 0x132428084048757 0xf2614a873c8777 0xf3e22584490999 0xf46000803f0be5) (w 0xf4e087811307b1 0xfbe1bf837d10b9 0xfc62e0803f01e1 0xf76089810f07b9))) (q (q (w 0x39e22882af01cd 0xf72202c3790d41 0x1b9c23143dd8436 0x13cc212c3fd0f5a) (w 0x43400084f90b12 0x4400c813f0b3e 0x101c1e1443b802a 0x44408780ce889f)) (q (w 0x5400c80110a0e 0xa24147865e819f 0x14b421d80ce8513 0x44c08686ec819f) (w 0x4340ac83bf081a 0xa2c3b044658226 0x113426c43dd87ba 0xe8c1d7847503b2)))) (q (q (q (w 0x1fdc16184f303da 0xd4c15c83890612 0x104413882af0b16 0x4400c83dd0a12) (w 0xabc10a82e5002a 0x4fc28380e70b42 0x76600a80190022 0x114c3fb84870b79)) (q (w 0x39c0ec824f0666 0x4fc28383830fc6 0x39e00a80190022 0x29c27a880d0b0d) (w 0x33c068810d0222 0xf343ce83ca8223 0x39c088858e827f 0x132426e81f281cf))) (q (q (w 0x118c44483170636 0xff42cd86c3004a 0x1e4a088c0e70b3e 0x13542d041d9861a) (w 0x8fc2228447083a 0xf0c1fd840d08be 0x574089815903f6 0x11941ef859f0706)) (q (w 0x14d43334159821a 0x165c0ac858f062e 0x167c089810d0222 0xcf416540e781ce) (w 0x44615f8462821b 0x6443b81a909e1 0x33a089c0150022 0x44c00e858f014e))))) (q (q (q (q (w 0x56600a80190022 0x165404f87e90a95 0x56406782af01ce 0x44c00e843b0a0e) (w 0x4600c8011002a 0x440f481e7010d 0x79c06482e8802b 0x13e2067c01103d2)) (q (w 0x100422e40e7858e 0x5660bf87b88227 0xeac17283530711 0x7940f5815909fa) (w 0x5442781e903ce 0x441258241048a 0x79405380e6802b 0x5400e801103d2))) (q (q (w 0x5615480cf0a16 0xf641ea8173083d 0x13b4270813e819f 0x7a40f282c681cf) (w 0x43c3415d8022 0x904122824b002a 0x5760ae84f90022 0x22a0b9c42b05b1)) (q (w 0x314283408b8906 0x25424741eb8182 0x6d443585de8483 0xbe41d180030012) (w 0x25404484350c3e 0xdac02a40098746 0xe00280030232 0x6c002c01302b9)))) (q (q (q (w 0xe3a044c29f103a 0xc416541b58636 0xc601882c68497 0x93e31a86a90c45) (w 0x45412583090eb9 0xae62c885fe8553 0xb1e143828b05d5 0x200a17cc0cb0ea5)) (q (w 0xc417c433386a6 0xe8c1d94031855e 0x1bc40f6865d0c56 0xc431182af022a) (w 0x18d2018c5ff0572 0x18342ff803f07fa 0x178c32342b98062 0x125c26780bb03b6))) (q (q (w 0x28c12e84c7097e 0x173c0bd81790eba 0xae431185b9024a 0x18d408a85ed0c62) (w 0xc430685ff007e 0xfc31a842d08be 0x5ee018860d0bfe 0x173c2dc8125049d)) (q (w 0xfc08a817b031a 0x5ee018860d0bfe 0xb520e8c1d11035 0x131c33785e3041a) (w 0x1184315825d0626 0x10b421980bd08be 0x5de2f6863102ee 0x64c2b681d10a05)))))) (q (q (q (q (q (w 0x173c0bf811d0246 0x15fc0e98177031a 0x151c08a81ad0726 0xfc31a80ed02f6) (w 0x16e4018860d0bfe 0x149c03485b882ef 0x48c15485ce83a3 0xc4306803f0c6a)) (q (w 0x15b42c240318bfe 0x74429380fb0062 0x5ec2a381770ac6 0xcd416240318b72) (w 0xb14016870282ef 0xcf408687b701c6 0x18ec1c7402d81fa 0x30c174410d862e))) (q (q (w 0x8fc123835082f7 0x76e036851683a3 0x93e3c282150025 0xbec140826110b9) (w 0x80610087da8503 0xaa6151829d10b9 0x39a15cc17500f5 0x72073c74f0ed6)) (q (w 0x11c0f442fb8f2a 0xdae1f782e68627 0xda215cc28f0571 0xbbc3a7838d06c6) (w 0xa84152885d0b86 0x1c403e82910536 0x1b42e485bb0d72 0xae42df85a30a2e)))) (q (q (q (w 0x1e6a15cc569001a 0x1bf442e43ab8612 0xe3c2e143dd8532 0x217417e87b0885b) (w 0x10b414082610532 0x16fa140c3090522 0x217419683310d72 0x9841d585c30532)) (q (w 0xaa428b42818502 0x16fc1d585c3065a 0xa0614085c10002 0x682154c2a50a2d) (w 0x1ec406484410cfe 0xbf600085c106f2 0xc8c17e87110b9d 0x1184222847c85fb))) (q (q (w 0xe2438883530b9e 0x116c17e85c30912 0xbf607683230d72 0x179a1d5c0250321) (w 0x1ada216c40f0bd6 0x14c411a82eb00a6 0xb0221dc3f110d2 0x13fc21783850756)) (q (w 0x110a073c74f01ce 0x217415a8305033a 0xf7c1ec841708e6 0xfc410d85eb074a) (w 0x1cfc2b4419d88a2 0x1144362838c860b 0x173c20285c30846 0xe161f8840f085a))))) (q (q (q (q (w 0xabc3fb8745073d 0xa4c07343ab87e2 0xcdc2a786cb071e 0xb342e485bb05de) (w 0x16fc1c283a907e2 0x116c0ce85c70756 0xc1407342ef8612 0x153c365838f0526)) (q (w 0xc24177885d03f2 0xea416685c90b76 0xeac28b85bf070a 0xfc43a2819d0b8e) (w 0x1b1436540e788b6 0x16fc22881f90a9e 0xfbc24043058756 0x114428b83f1060a))) (q (q (w 0x1ae4168807c860b 0xeac2df81f904d6 0xa040ce88210a2e 0x8bc030831284d7) (w 0x7b413583ef049e 0x39c15382b70582 0x161c184828105de 0xeac28b85bf07e2)) (q (w 0x214c0ae40e7860a 0x145c1f88061008e 0x8dc1f285a2808f 0x11e1f883ef008e) (w 0x16fc16081ed0f36 0x82c1e5426b8756 0xb46153842f05ca 0x39400e87b10571)))) (q (q (q (w 0x161c10e824f056a 0x153c073830508a2 0xfbc168826b0632 0xfc41c2819d0b8e) (w 0x9da072c3ab0b7e 0x11c21d81c50772 0x1eac42e829b0836 0x9ac18c854f01ca)) (q (w 0xe142c383ef05a2 0x145c1c185bf07e2 0xc140ce85c70756 0x73c236404781ce) (w 0x8fc20381f9083a 0x145c18280e7008e 0x170a023c19d08a2 0xfc402380e584a2))) (q (q (w 0x5140d840478152 0x1dec1cf883e81cf 0xf6c0a582b9082e 0x33409e86590056) (w 0xf1c36b85cf0196 0x1b41f183f10436 0xfc406485170b46 0x51606483f08057)) (q (w 0xecc26b83ff03e5 0xc04b849f0ed2 0x8ec197848b00aa 0x2c42dd83a301a6) (w 0x14c401585c70b8a 0xdaa001c047028a 0xae1f882af0fc6 0xfc436b836b0b9d))))))) (q (q (q (q (q (q (w 0x3bc19441458006 0x1f404081c500e6 0xa6c144841b0d72 0x120422082b510ba) (w 0x11442c383ef028a 0x1b4001802b0b7e 0x173c1f885170b46 0x2d403d40738dae)) (q (w 0x1d403e882102ea 0x3be150823f00da 0x1f4240804b05bd 0x1b435c807501de) (w 0xda2025c2a1047e 0xe242b482930616 0x17242dd8353071a 0x19442e340758e9e))) (q (q (w 0x82c10d840f01df 0x12c03a82ed0902 0x168c12885c300e6 0x11c2e280d10a2e) (w 0xac2df845107e2 0x12e36b85cf0006 0xb74117826709c5 0x171c105865080e7)) (q (w 0x11c2e2865d05d2 0x11ea0a2c00307e2 0x1943da41758502 0x11dc0ba8072833b) (w 0x1ce228804707e2 0xbac105821b01dd 0xad442e819d00e6 0x103c1638145056e)))) (q (q (q (w 0xfc402385c50b0e 0x11e36b85cf0006 0x11c36b81470b9d 0x16fa023c04b0a62) (w 0x173c001802b00ea 0xfc407280470dae 0xdaa001c6d70b9e 0xae06482af0dc6)) (q (w 0xac023c1d70b9d 0xc2e6402b8ad2 0x1ce19c885c8097 0x19dc2e183090d75) (w 0x1ca438885cc80eb 0xb1403a8309055e 0x115423e4075855e 0x3be07f839a81cb))) (q (q (w 0x1944230840f0dc1 0x1d42e787f70b8a 0x171c00185cd1096 0xcb403940758ec2) (w 0x7f4110877e80e7 0xe8c1978846828b 0x5d60518240828f 0x13e2082c2730209)) (q (w 0x9ba0e7c0c50182 0xfc2db402f805e 0x2cc05b849083f3 0x2de0e984948167) (w 0x8762f4803f0ba1 0x1262110c21f0c11 0x66e0bf81930336 0x2b2120c141034d))))) (q (q (q (q (w 0x6fc18081c3031e 0xacc21c815b074a 0x2a056c08d056e 0x5fc05684430d6a) (w 0x56c0af8019074a 0x110c0dd81b90336 0x2e0bf83a5015a 0x4a41df816d032d)) (q (w 0xe940a08163015b 0x4a6005801902fe 0x5b623984530035 0x20cc3cc82db0c19) (w 0x2044305418f8862 0x8ac1cc818f0bfa 0x90c18182c50d46 0x5b4242845905fe))) (q (q (w 0x2c4065808d0886 0x2b40b184a50482 0xf5c1058287081e 0x64005812907b2) (w 0x107a005c17f074a 0xf5c02782250482 0xe940bf814307b2 0x13e400085068033)) (q (w 0xe941fb800b0032 0x4a60eb857c8033 0x50c0b6c3f703cd 0xe941eb83d5021e) (w 0x1a94194410f8016 0x1ee42288419011e 0x5fc1d284090032 0x8843bd4019821e)))) (q (q (q (w 0x90c20686a3077e 0xe9435a84430576 0x23e00c800b02fe 0x2b60bf83a50159) (w 0xe940a186a707b1 0x914067410f821e 0x2c1d2810f03ce 0x1032047c0ad011e)) (q (w 0x4ac1e083bf040a 0x2b400c83a5011e 0xf64027816c8033 0xe9400c81410482) (w 0x66008800b02fe 0x23e1e086df03c9 0x23e047812b02b9 0xf64027c04f034d))) (q (q (w 0x5fc1d2808f0286 0x6600c80110016 0x1032047c2270c11 0x8140cb83bf0386) (w 0x33e1d281e50ef6 0x33c1e0812b0029 0xf4c0a080ad02c6 0x23c005817f07b2)) (q (w 0x6410d83a50032 0x4c102844e8017 0x8141e140198256 0x75c2dc408f8256) (w 0x33e00085aa815b 0xf7c005410f8b52 0xcb419c80768017 0x118c12b866e8283)))))) (q (q (q (q (q (w 0x124c2e641438eb6 0xfc33c416d8b8a 0x10dc22b8048831f 0x66e19d83448093) (w 0x7aa0dcc3e10bf5 0xdd404541bb8192 0x5ee15b817a8117 0xf720dfc3eb0775)) (q (w 0x95441641c3853e 0x79e3ac824c83cb 0x1c5a0a1c7590285 0xbc4230415782ae) (w 0x120c1ce41eb8892 0xfc2fb420586f2 0xd0c33b42258002 0x89e11286050bee))) (q (q (w 0x3fc1a1820501b5 0x148411380010c0a 0x44e12c811281b7 0x8162db803f0b51) (w 0x82203cc10100f1 0x1f42113c22d04ca 0xcb43e2422b867a 0x19402d422d8562)) (q (w 0x9062f787e080b7 0x5940db815702c5 0xacc0c184990ce6 0x17bc1c984fc8307) (w 0x6bc120859f0306 0x1c220c1c0010bfa 0x38c3f0872b0882 0xcb416241b781ba)))) (q (q (q (w 0x6bc0fc424d8562 0xce40d7c6770c16 0xb40c187ba83f3 0xb2c305820303f2) (w 0xce416982010cee 0x1ebc3bd402d8b3e 0x110416587ef032a 0x6da0d7c1af058a)) (q (w 0x38432041b78356 0x55c0e381d70c6a 0x182c1bb859f072e 0x88c3e781bd0306) (w 0x182c37882af06ee 0x6ac2be85b70306 0xb444881af067a 0x16a016c617049a))) (q (q (w 0x185406f87d50e0a 0x98403e405b81a2 0x40c0ab827d00f6 0x5c412580f303a2) (w 0x129c0c981950ef6 0x1f840bf80c1018a 0x35c01683830482 0xb60db805b01aa)) (q (w 0x430580c90601 0x1ffa016c02d0bfa 0x5fc0d1405b818e 0x34430a802c818f) (w 0x8f439c81b4805b 0x356442835b06aa 0x16ec23083cf08c5 0xc24039827101af))))) (q (q (q (w 0x170c17e85bf01c3 0x17140b9870c81e7 0x131c3a487ed0076 0x15a40e980b91082) (w 0x172428b84ab0a62 0x131439a41578b76 0x60e31382d482e3 0x131c33784db0ed9)) (q (w 0x148c16d41a384a6 0x6be1b1866e8357 0x217a0dac2af0dc5 0x32c00a41b780d6) (w 0x53608f814c837b 0x70e0e186ff05f5 0x53400e81870179 0x161c1f184150aba))) (q (w 0x5ca05ec13d0152 0x18cc38684910076 0x17240a581210b8a 0x34c02983e30b76) (w 0x170400185cd0476 0x4f405880cb0ad2 0x21405e867f0a62 0x21609e8187034e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(1,16980017204),(2,981897982155833478),(4,31133566525266640389742611),(5,15504023733),(8,163),(9,119860593524869),(10,118207298977924),(11,119860593524871),(12,76473007717344430653874309),(13,119860593524883),(14,810728206269186100),(20,62871669666249897889898638),(21,968391029953863732),(22,138550613057660),(23,4787215711312213236697871265726632),(24,139649050722388),(28,56631425572871),(31,16980287575),(35,139650056749087),(36,77078282310919730769502370),(37,12080611380),(39,109413353701511),(45,968375085693083783),(57,8302030245798761365556),(58,67103500524395381352087604),(59,119860593524904),(60,123707407409297),(63,1153061707239317654),(65,936836693960564869),(66,8523206505105837940788),(67,1148541614467727558),(68,123709689569486),(69,140204712927451),(71,8707894651364148945029),(73,1040455773166313638),(76,876630),(77,76170886956403917052772485),(78,65894242622850079749456006),(84,17047126068),(86,17047027743),(87,25389877416327517323706372),(89,14647012049144898576388),(90,127007754363015),(91,26106216479),(94,1040432681073319988),(95,122060220833990),(99,101167217819798),(103,14362673237),(106,15053106172381041975362),(107,810716658578079796),(108,125906699329705),(109,1139537164662710374),(112,8302030245797016084532),(114,140754602934491),(115,1049440430083858584),(119,8302034753246813462673),(120,117661972725812),(121,8154271597238468116509),(130,56630687965263),(131,139103322169557),(132,19730325510),(133,15906668685),(134,68725986992205),(135,14363033768),(136,68726725189701),(137,68727664648261),(140,160532187619332),(141,160535408844804),(148,16912474236),(150,954816453692547156),(151,1026915284316102788),(152,1026919682631049348),(154,37782953730596274151374906),(156,9408979015306289889437),(159,12027772588649064611918),(160,1013431426489106600),(161,4612100399076565696578),(162,1040449725718372514),(163,262474421894895267332113973252),(164,12147957910),(169,1013431426018943123),(170,1013431976714281105),(171,4564091872697847756726849870659613),(172,1148557008368713909),(174,9798992004),(176,2515281262251981731506388558430236),(177,102266259734690),(178,101167217918125),(179,123709488251087),(181,6510190621),(182,9298185932827278213172),(183,8560325195776425787526),(184,262470492258846274375257702404),(185,67625804152854),(186,1769950940997296134),(187,120410819149981),(189,118210788794515),(190,1044958823038181538),(192,7342632901535245418628),(193,486440442641662031),(197,981902380739707084),(199,139096744452180),(200,32040223973969267557703684),(205,1139532216055480416),(206,950348592085876873),(209,2535568627544467388779107214376964),(213,6641251252733865263129),(215,262472608284913012793250627615),(218,14430150861),(219,86321931665553),(220,1040457422299537541),(221,84122774044758),(222,118207634522244),(223,558506283889164346),(224,851279847053607069),(225,574474001996502408340947648564),(226,1139514621251829917),(230,1842008532686258180),(231,954847243776589908),(236,68726725288027),(237,98967389020212),(239,69825498636355),(242,2515281262251981731508037960089628),(243,26576134236),(244,950348591616016516),(245,8389386331),(247,1324114922074324998),(249,1459212463857246212),(250,1468220762757849094),(258,92367298945108),(259,9408884439714182652111),(260,8560316187478465282246),(264,1468229558850871302),(265,4649079464414407147578),(267,1071984270166843558),(268,1148545463832068271),(270,68175560081475),(272,127558852821127),(273,999917328669024391),(274,139103656788055),(275,8560316192426536075462),(276,1035945575865442438),(277,123709353599109),(278,125909182669013),(280,8449568166842102784136),(285,1677901829),(286,15053020595190753755202),(290,932334193106534532),(292,140204712927454),(295,981902929958592674),(296,140204712927447),(301,1139537711398584407),(303,1076480171736342663),(310,463924642386616327),(315,1139540463131001020),(317,56631627538511),(320,121510062096436),(331,262474421489161483201370275844),(340,123709085351988),(359,51682885181459),(368,118211661586616),(377,14228119639),(378,1010196854899879905402200621122),(380,1144032512986611838),(382,810716658108104733),(384,12349513878),(387,139100570427549),(391,15053020599040118112285),(392,127008962322567),(394,123314344747336099095494722),(398,119860794556561),(400,15235072150),(405,53332421566493),(407,463926293533237255),(409,14967087201),(427,122408425186410819356295234),(430,66498779220531407024619652),(432,68725987065941),(434,1012666085185398941849200246788),(436,3911115110478942584863),(439,1842008535035224070),(440,83568588398622),(441,122060220711091),(448,490948991010873414),(453,122602056810576),(458,98966315384884),(467,15436906723),(470,1842018981268103174),(474,90716957876292),(482,1031441426616230041),(484,60479918317645),(488,139103254085719),(500,27113021546),(504,139102583685172),(505,51683154124822),(506,1376383),(507,1044961022799421573),(508,2080936),(513,68726255427661),(514,1148557009174143191),(517,130307430383788),(526,131407076245678),(530,14295212133),(581,297247471615131652),(582,6789217068525882196125),(583,1769950938648330244),(584,1787965337157812228),(585,68726255534148),(587,1823994134176776196),(589,486444291267928132),(593,15301861476),(597,1013431976714248337),(598,3252517),(599,50033617788953),(601,3350821),(603,3252519),(604,3763487110841554223108),(607,26374651962),(609,26575978554),(611,27112849466),(612,27448393786),(614,4612176960270029570106),(616,69276346564638),(617,1024107),(624,3252551),(626,3318087),(628,14942340130748496445506),(629,3318109),(630,14610298737421724516418),(631,123709689569413),(632,92368775725188),(635,1010196854899861886605644628034),(637,92369446961237),(648,8560329672983143260247),(654,77077581330112742876848290),(657,810695765172363287),(665,548888),(673,68727664918605),(701,810695765172363272),(710,1139534415078375558),(712,15369691349),(730,139102516387987),(741,14227791902),(747,69825095983126),(749,1148555906038276252),(750,16913301571),(759,12148088965),(787,7248404551),(791,1139534415614607388),(793,26575978527),(795,463924093772251215),(798,8523332619641111781512),(799,436896997308620825),(806,123709488226454),(807,14430150789),(810,15033426016),(811,1062975421309026473),(813,127008962699433),(816,139102516822221),(817,1031448024155627655),(820,14765695181),(822,11732624678518889275422),(823,3911115110478942584890),(824,572025879065796695),(826,968383332164452484),(827,14765711573),(831,12416393268),(832,127557107761288),(834,14295867549),(835,1071984270166769833),(836,8389435484),(838,1013396238090027144),(839,116010826121366),(840,936857587298803845),(842,65894242622850078675615876),(843,140203706269907),(845,14295793811),(849,9298203974172413624516),(850,1139514621721690274),(852,8389435428),(853,12349513892),(855,92365487046743),(860,98966516727893),(862,968375085693083795),(864,98967321485337),(865,68726725320772),(867,62871743462225144571822214),(868,572025879535558743),(869,53332622876701),(872,140203705458783),(874,14362337366),(875,12080635956),(878,9194119190),(880,140203706269819),(882,137454121820307),(885,1144030862040801305),(890,60480052420678),(893,117657945956485),(894,127008694296791),(895,14430027923),(899,14161477782),(901,101165808427141),(902,8389607525),(904,8523849820),(905,1035944471051493460),(906,1148541614467629206),(908,68726725189661),(910,131403989008559),(911,77380661434328480975593634),(912,60480052568102),(914,56631627399206),(916,139103322153170),(919,92369245626500),(920,810732055700734004),(924,15053020599039849799746),(925,1010197459510404199903207759938),(927,53332421550111),(929,130307430523052),(930,140202162667727),(931,139102919499986),(933,8523669571),(935,6510256205),(938,8523849829),(939,68726255525973),(941,8389361723),(942,68725651185700),(943,12617949348),(944,127008492937429),(947,56629546868774),(948,59380540940324),(949,56631426293839),(956,69827176439887),(958,1148556460223627486),(959,127008023158934),(963,981902380337037398),(964,140203706310878),(965,14430126215),(966,68725987065885),(967,138001058799780),(968,486444291670548557),(970,127557309087877),(971,14899929223),(980,53331683303455),(981,140202431144134),(982,8389435460),(984,122060220809369),(985,828750302635237509),(988,1148557008368713906),(990,53332153073695),(991,68726389776452),(992,120960574963781),(994,125908847075538),(995,68725987041367),(996,1126026915805282482),(998,68725986992195),(1000,14765695109),(1001,1148545463832297679),(1003,15369674962),(1004,1062977070777933988),(1006,122060220809351),(1007,19730325513),(1009,139102651064525),(1010,139102651064477),(1013,5704802357),(1014,15369732309),(1016,15369674899),(1017,1071984270166909094),(1018,53332488675359),(1020,122060489285782),(1031,981901280825409620),(1032,47834460635158),(1033,1324114921872998406),(1034,127008962560169),(1038,123709689569415),(1039,122060220711065),(1043,69825498677279),(1054,38387305910397901178683450),(1056,47830836387848),(1057,6510329933),(1059,3911007013088876609540),(1061,14430150749),(1062,58278008905734),(1065,14899929235),(1072,1008905282778824789),(1075,13221470309),(1076,1044949476048052369),(1081,8523849836),(1086,10773353456489376153604),(1087,3959857188),(1091,15089828501747556081668),(1092,8389492795),(1093,32040113293506474567811130),(1097,69827377815646),(1106,7231862353554427674757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2710597,get4 s2710597 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2710597 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4f41f183210441 0xb24140863c8197 0x334078816d03da 0x17405a83a10196) (w 0xf8c188821f0442 0x19c0a540b58006 0x21405a801d023e 0x1702042c3e3027a)) (q (w 0x86c1a980b585b6 0x106410c84810416 0x82c05a40cb8152 0x1204343835305c6) (w 0x14740d380b10092 0x161c042813d07c6 0xa4c0d140b58152 0xff42e18427075e))) (q (q (w 0x86c1d085c50386 0x103c37d80930cb6 0x32c0b181b3016a 0xc2e685bb0b92) (w 0x2c402480bd0cfe 0x4f41f1851d034e 0x340548587010a 0x20442df4093803e)) (q (w 0x196c0dc820b0b82 0x14740d380b1102a 0x161c042813d07c6 0x2343e440b58152) (w 0x12418880b5003a 0x4f41f1851d034e 0x1260548587010a 0x24c09881db0295)))) (q (q (q (w 0x2141f1813d0092 0x216029857a8093 0x1222046c23b015d 0xd842e1409388a2) (w 0x168a054c35306f2 0x6bc1b040498092 0x2d639f81d3021a 0x2d205ec0c9036d)) (q (w 0x20a05ac5bb0b92 0x153c28b80ff054a 0x214c3cb801d05fa 0x3c405480b50b86) (w 0x15a4023804b057a 0xc340828368808f 0x12e3fa87bd1086 0xfc42e685bb0b92))) (q (q (w 0x16fc01585c106be 0x1242e385310ad2 0x1e340464083808e 0xd7c05c820f059e) (w 0xa54337408d8c7e 0xe241c7829306b2 0x74c04685c11096 0x17342df85bb0b92)) (q (w 0xe3a001c5c70006 0x2a618f808d8286 0x11c02480030ad1 0x1342001c5c30106) (w 0x11840b9875b01ee 0xc2403981670b82 0xd4c12485cd0b92 0x16fc36b85cf0006))))) (q (q (q (q (w 0x1f042494083808e 0x2d63e285c50746 0xd4c12485cd0106 0x16fc36b85cf0006) (w 0x20e02485c7008e 0x9e405a830901ad 0x173402485c70106 0x173c00183530492)) (q (w 0x20e02385bf0dae 0x2d619e80f30a9d 0x1f44065c7310729 0xe0c05a80470b7e) (w 0xac1f885cd0006 0x1d2015c0470b7e 0xb94105816700e6 0x173c02385bf06f2))) (q (q (w 0x8ba039c0030dae 0x17040d5820b010a 0x1d629880730106 0x20e2e283a302d9) (w 0x20c0f682a900e9 0xc02385bf0fae 0x1242e3807307e2 0x1ce11d82968007)) (q (w 0x55a001c02b0005 0x674346854f01c2 0xb5416c83530162 0x170415982a70b0e) (w 0xc15783f10b9a 0x8ba015c0470b7e 0x1d63e881fd0502 0x21611781fb07cd)))) (q (q (q (w 0x82c0ce80750195 0xc15985870056 0x20a015c0470b7e 0x207411781ed03f6) (w 0x2c416c820b0562 0xa9c15785c107e2 0x16fc02485c70006 0xa040ab4075808e)) (q (w 0x7f4115822f0a9e 0xd4c1598075003a 0x2c416c820b05ae 0xabc2e083f10b9a) (w 0x11c2df8003054e 0xac29880b10dba 0x19c0d8870680eb 0x1140d8868e816b))) (q (q (w 0xacc05a801d00ba 0xac02385bf0006 0x21411a40b580ea 0x11042c381b10302) (w 0x207405a802b0092 0xc15882b3003a 0x20a042c0470b7e 0x82c117823103da)) (q (w 0x2074042852305b2 0xac415982a7003a 0x1242e385c10a62 0xac00182af07e2) (w 0x7605a80470b7e 0x5bc0d380e70341 0x2d400e800d03fa 0xc15780490882)))))) (q (q (q (q (q (w 0x1d401580470b7e 0x210c186866e803b 0x15a41af81d30fea 0x173400e85c30c6e) (w 0xa9c15785c107e2 0x172402385bf0006 0xe02485c70b76 0x18fc05c82cf00e5)) (q (w 0xcf4077401d86be 0xdd41bd87868057 0x1261848826808f 0x1f2012c02502e1) (w 0x514119407380e2 0x1f62ed800280eb 0x20e30580010bf9 0x1fe2042c37d01c9))) (q (q (w 0xce433440b586fa 0x1af402d815c8197 0x7425c405b8e16 0xe3442182730076) (w 0x34c1af87c70c7e 0x11411740d78476 0x3340de404580a2 0x14dc000853880a3)) (q (w 0x39e00085fe81c3 0x3c62c780010b25 0x3ce2aa80010aa5 0x582016c02d0a89) (w 0x89430240f79086 0x4361e88600820b 0xfa208fc0a70be1 0x624360413186ae)))) (q (q (q (w 0xcdc1a5880e8287 0x5361aa83f2828b 0x4d6231875b0269 0x8d20abc40108c5) (w 0x58611983db04be 0x62a0b6c0010ae1 0x4c00b801b002a 0x5da00ac33f0676)) (q (w 0x13bc3ca416f8562 0xa6440e809c82ef 0x4c34a409d853e 0x10c02681608027) (w 0x1600b80048087 0x1361a081530662 0x3ba002c01b0009 0x5c009401b8546))) (q (q (w 0xcdc1a580048027 0xff408886c2802f 0x8dc159809c81df 0x4460fd822d0f8a) (w 0x35a0a9c3490fa1 0x1da06bc2cf0172 0xabc1a383350e8a 0x6060c9800282c3)) (q (w 0x35a0c5c0010409 0x6d403b40d786be 0x64e3d582af0e8a 0xbaa0d1c27103e9) (w 0x6ae06487b105c2 0x11820bfc17f0005 0x17e20d7c449061a 0xa0d9c62d007e))))) (q (q (q (q (w 0x654001411d823a 0x6d61808002832b 0xa0cbc1970005 0x48c00141998332) (w 0x6a60d480028247 0xa092c1250005 0x6240d8412b8256 0x6de0e580028363)) (q (w 0xa0dcc1c90005 0x70400141bd860e 0x5960b280028383 0xa0e1c6a50005) (w 0x17bc00141c78e3e 0x72e3af80028393 0xa0e8c48d0005 0x52400141db8d56))) (q (q (w 0x7e60c488608293 0xa0fec1890d71 0xfdc00140d981b2 0x80e0c4825a8403) (w 0xa0acc1590005 0x64001408f811e 0xbe0c4802e8033 0xa005c00b0005)) (q (w 0x1e3c00140c7818e 0xe01680028313 0xb619a83470009 0x24e240809308fd) (w 0xdfc10384170f11 0x81e01f85ca840b 0x2220b6c16d0add 0x29c2d440898532)))) (q (q (q (w 0x10e420b8480841f 0x55a10fc21b05ca 0xabc3a241578636 0x24e20b80928443) (w 0xcb415781670009 0x5220b3c6770672 0x4043d942258192 0x8d63bc866e8463)) (q (w 0x9062d5812503b5 0x16ac2dc87110315 0x12043f683090493 0x7ec1178287050a) (w 0xabc3f8819d078a 0x8a2125c0110872 0x92c1148045009e 0x7ec11b822f07be))) (q (q (w 0x440ce82af0882 0x9841a840458fe2 0xc241c785ac809f 0x44022809d0522) (w 0x2763f687f10562 0x8cc131827f0025 0x10f40fd83e50cae 0x1fc4008819d0562)) (q (w 0x1163eb809d008a 0x4a04ec33b0219 0x72009c2b30562 0x1bd416a401d895e) (w 0x6761ad8413041a 0x1fb2106c4c9061d 0x50416242298692 0x112409a4233855e))))))) (q (q (q (q (q (q (w 0x16dc2d285b308c2 0x1ca41628309026b 0x8ce157823304e2 0x206080829d0101) (w 0x244074815b0051 0x1cbc123823f030e 0x15c02f82450566 0x40414e85830102)) (q (w 0x92437084608053 0xa34147839b0612 0x8cc2d5818b0052 0xfe2014c101053a) (w 0xa4015c02b06f6 0xa740154029853a 0x74c192866e8057 0x16942d984af026a))) (q (q (w 0xac2a68271007e 0x16ac0c580290a5e 0xa628a85670466 0x50406580130589) (w 0x74c44540298052 0xd7c3de8843035e 0x62c2d285b30ace 0x8d2015c0290b5a)) (q (w 0x1c4418d830d03aa 0x58433b4057888e 0x16ac2b381d70b72 0x9d43c6405f8056) (w 0x1184224838f0152 0x169402f854d063e 0x93a014c0290b5a 0x160c0c9805f8e8e)))) (q (q (q (w 0xabc01485b70cc2 0x159c056802b0b56 0xae04483988053 0x1452020c0411099) (w 0x1b2c2a68081817a 0xa42d480010b56 0x72c09580508123 0xa42d480a7036e)) (q (w 0x6c40e540a98a5e 0x61c3dc81a1076e 0xca056c2b70b72 0x1c403080a70256) (w 0xce01485a903fe 0xeb2038c0ad09e1 0xa42d485a5006a 0x3a605381b6815b))) (q (q (w 0x3a413b803300e1 0x16dc39c80a9015a 0xe341b085150616 0x16ac048852f0712) (w 0x16cc365854d0002 0xfd401485a90b4a 0x13ec2d440338706 0xde425540718052)) (q (w 0x1452048c51500e2 0xde41cd401b8036 0xa94048851501fe 0x16b41fa85b90a2a) (w 0xa42d480cf0066 0x2a60aa85148067 0x62056c31d0a29 0x24200cc407005e))))) (q (q (q (q (w 0x11f400c84890036 0x7fc21e8215049e 0x10e415a8583015a 0xcc1a983f50b72) (w 0x194069852e8033 0xbac11780b100a6 0xd4c0ff80ad0032 0x7a200cc2b50066)) (q (w 0x160c15b80190f2e 0x145200cc03306a6 0x29c029812b114a 0x14bc05080d30a9a) (w 0x7fc05880290b52 0x1f74173885309e2 0x1ec401983530032 0x6601983530032))) (q (q (w 0xb04069842f0071 0x2941d681910166 0x33a00dc23d09da 0x6601485a90032) (w 0x1fa017c12b032d 0x106c240403380a2 0x1c4423085b9088a 0x13c409581cb0382)) (q (w 0x14bc0a1858310a6 0xa42d480190612 0x9a4055808e8073 0x214c21e834f09e2) (w 0x3243d880b50f2e 0x64087854d0b52 0x1b2c1a984fb0052 0xe0c2d483f50b72)))) (q (q (q (w 0x13c2032c54d0052 0x5ec1b98223005e 0xd2c0db824f00ee 0xa42c1810f066e) (w 0xccc00c402f8032 0x145405e852e80ff 0xa42d48065014e 0x159c1ac801a8123)) (q (w 0x16cc017852f0e9e 0xe3c13a83a90b4a 0x16a400c83090712 0x2e00585b10052) (w 0x10dc134808f0065 0x1224072847d069a 0x6403f80910016 0xa41fa85b90706))) (q (q (w 0x1abc2d5400b80ca 0x2e00c83090016 0x6e01480010b51 0x6403880390099) (w 0x9442db83790f2e 0x6c2d583f50b72 0x1da017c00b0b5a 0x16b400c83410662)) (q (w 0xa410740338016 0xbc055867e8073 0x19601485a90a9a 0x640d5839100b5) (w 0x16ac00585ad005e 0x1a4202dc0650036 0x193406184f103fe 0xcc4019824f0532)))))) (q (q (q (q (q (w 0xbc331805b0682 0x2c2d6801b0b56 0x89a005c5830032 0x134127821f07ce) (w 0xa42c183410662 0xde405483790016 0x6415285148033 0x29c1d381588033)) (q (w 0xc7415a87ab0436 0xe3c18b85b70a2a 0x16a400c85ad0016 0xa44040852f0052) (w 0x87c1f38208805f 0x85411f800b0052 0x4fc21087688067 0xeb40e584e7022a))) (q (q (w 0xcbc2d2838f014e 0x16bc01485a90746 0xc52026c52f0016 0xe8c197804d075a) (w 0x2c2d785a50b66 0x14bc01485a9059a 0x24c2d8404d84e2 0x20400c85ad009a)) (q (w 0x14bc01485a901d2 0x57c363404d8102 0x34030824301d6 0x5a4097840b001e) (w 0x145408581cb01ea 0x13400b80e908da 0xe401485a908a2 0x204297802f0016)))) (q (q (q (w 0xafc1da81ca801b 0xe2400b846d07f6 0x3a4006835306fe 0xe43ab85b708a2) (w 0x2c2d780190b5a 0x20429780290b52 0xa42d480cf07f2 0x82c1c0849a801b)) (q (w 0xf9c11b886903da 0x16bc01485a90b62 0x3e03582910016 0xd4c007821b103d) (w 0xe3c28a84fb0d96 0x153401485a90632 0x3e00d85ab001a 0x2c2d786890b6d))) (q (q (w 0x16ac14180328017 0x541cc40178036 0x120c04580170112 0x16e41bc800b080a) (w 0x16ac00785ad07ea 0x22c015400b8036 0xfe400ac3790906 0x2c18483230b6e)) (q (w 0x342a680290b52 0x3c2d6801b0b56 0x11a43a1846a8017 0x150c0ea883c801b) (w 0x3e22384111126 0x183200bc0d90015 0x21a00cc5ff0002 0x29c29c401b8436))))) (q (q (q (q (w 0xae0a8800a8053 0x17ca017c1250015 0x1640054033825a 0xabc3f1805e8073) (w 0x146c0008518809b 0x16e0d4800a80b3 0x2c0e480510369 0x81c2b8405f80b6)) (q (w 0x15ba02fc57d00be 0xdfc0024061820e 0xd240a2406586fa 0x1c612e838e80d7) (w 0x6ca03bc0010439 0xde4023407f8002 0x2061bf821e808f 0x5c2047c3ed0425))) (q (q (w 0x774012409183ba 0x24e0088110804b 0x2a054c3a3065d 0xf8400540ad823a) (w 0x2f61f2800a816b 0x2a061c3e30015 0x1b4005406980d2 0x1be037800a80db)) (q (w 0x2a031c0630015 0x48c005405d80ba 0x3660d6800a819f 0x2a072c1370015) (w 0x48400540e9827a 0x3d6093800a81d7 0x2a033c0670015 0x53c00540ff8276)))) (q (q (q (w 0x2e0a5800a8203 0x232083c0e907b1 0x42e1c7827503d6 0x43e054849103cd) (w 0x1882088c09110f9 0x32406f411d8e42 0x26a090c0d900de 0x14da04dc0f503fe)) (q (w 0x412091c545007e 0x692092c2cd0406 0x8c08d40b18162 0x314060815c8047) (w 0x19c02e815c818b 0x3740348102824f 0x86c03a406981be 0x3940b140758186))) (q (q (w 0x40e0d08185034a 0xb5a017c02f03b5 0x632095c2d904f2 0x1142f9412d8ece) (w 0x2c2097c60f0002 0x9ec095861101d2 0x96421584490cde 0x1eb4231845f01b2)) (q (w 0xff444486130bb2 0xb340868617025e 0xe4031815c8163 0x18e05681988073) (w 0x16c07f80cd018d 0x16c0dc8062815b 0x2c6058860080c7 0x71c03180170019)))))))) (q (q (q (q (q (q (q (w 0x3602d801108a2 0xe22031c0d9005d 0x32438340c78216 0x3261bc87b101b2) (w 0x902006c4830019 0x16c017410b8cfe 0x17d2095c53d005f 0xa4c3d4412f8d52)) (q (w 0x1fac3a78369026b 0x2641b881378e7e 0x4ee0fc8121059a 0x326064813d8242) (w 0x5600a834303f9 0x57405e80670135 0x3bc3cb88530a7a 0x541bc80a70a8a))) (q (q (w 0x4b200ac13d0192 0x34c08d87df0076 0x28c24b80b3028e 0x131c25684b7012a) (w 0x15bc04dc1d30c66 0x3262fc85d10bee 0x14da077c2f701f1 0x5409080c98192)) (q (w 0x181c09b8570802b 0x3e600086010002 0x364071412d802a 0x2ac07980fd00de) (w 0x5409680010052 0x3d40e781028157 0x4406c802b01d6 0xae2fa80bd00de)))) (q (q (q (w 0x1c840a6803d1099 0x1fd421181e503a6 0x3b42b7819d0f7a 0x83201ec5d10bf2) (w 0x17e42b7803303a6 0xf42a985f30ba2 0xae2fb802b0be6 0x17e42b780330095)) (q (w 0x17dc01585f30ba2 0xae05580150be2 0x1ef43fa82550039 0x17e42fb803d8ade) (w 0x17cc01585370be2 0x146200ac0150156 0x5405580d900f2 0x204a00ac0ab0192))) (q (q (w 0xae1d180a903ea 0x67c0c080e50385 0x54025c17f00b6 0xbc31040ab8022) (w 0x13b425d84e10056 0x17c39f813509d2 0x185c00185e90e9e 0x404c80150156)) (q (w 0x1f3418b80c68007 0x124c15f8688818f 0x31c017860f0746 0x18a2001c0150006) (w 0xc308804b018e 0x43a001c011002a 0x100c05283ad09ee 0x4402540a58152))))) (q (q (q (q (w 0x326112812a818f 0x82c2078697010d 0x67c09987250e42 0x89429f817f00b6) (w 0x1e22043c3790192 0x2f4100817d083a 0x67c072801106f2 0xa064c17f00b6)) (q (w 0x472043c015010e 0x12d401581090826 0x2a40e6848f09ce 0x25c00f80c90c42) (w 0x17a4056885302ba 0x3ae1bc80010c52 0x2b442980c902b9 0x1c740e040f586f2))) (q (q (w 0x5fc0c481990902 0x12d431381ee8213 0x2a404b848f014a 0x4242ad855907fa) (w 0x214c0ae801f019e 0x177405080ad00b6 0x404c80eb01ea 0x31c043801106f2)) (q (w 0x3ca043c0150006 0x3f407140a58e32 0x20c1fe80a4818f 0x40858603001a) (w 0x296037867f018e 0x5c0cf80e50381 0x51a00bc05b02fe 0x1efc0f883fd1112)))) (q (q (q (w 0x181c00b8603012e 0x28407980010baa 0x14e4078800d0106 0x21c30280a50002) (w 0xe00a80010006 0x242043c05b0369 0xc6c3b480270ed6 0xff41d18493061a)) (q (w 0xbc2fe85f50d12 0x17e42c780150096 0x12e00185f30bee 0x7c0648119025d) (w 0x12a4056885302ba 0x2ac2fe856f016e 0x17e400a804b06f2 0xc6c046404b8006))) (q (q (w 0x242050c1af0cde 0x124c42187c7003e 0x21c2fe8033039e 0x17d41d1819d037a) (w 0x17e400a867f00c6 0xc2f985f70be2 0xf429b40338096 0x17c42fc85f30066)) (q (w 0xce00185f70096 0x21e037867f018d 0xb3a00bc58f002d 0x8ec05782ad0012) (w 0x9ec2b780a90172 0x21c29b80170bea 0x174400a80ed0066 0xc2fb804b0be2)))))) (q (q (q (q (q (w 0x5e00a80628013 0x44400f81cf0291 0x5ac19584e90962 0x5c2fa83a3033a) (w 0x17442fc80150be6 0x154c2fb804b0be2 0x24200bc0030012 0x9c13d8449064a)) (q (w 0x124c354870d08c6 0x17d41fe83a30bf2 0xce33f80de804f 0xcc0e7823100b1) (w 0x54037867f002e 0xf200bc0030096 0xbc01340338bf2 0xcc2f9800d0bfa))) (q (q (w 0x242a980170a6e 0x12c2f885f7002a 0x210c00e40038006 0x20434080048013) (w 0x86c061806f0f56 0x3e4001813b001b 0x1bc06c8100802b 0x7a200bc0e90186)) (q (w 0x1c540bb82b70086 0x6e37e821b0036 0xa400bc0170005 0x4400180c30036) (w 0x6a00ac0150002 0x3a40cf401b8186 0xc0bf805b003b 0x1ca00ac015004f)))) (q (q (q (w 0x1b41fd84270522 0x144066807b04ee 0x69c0e2806b0a32 0x27c21f840f0aa6) (w 0x814083821907b6 0x30c2fe801101d2 0xc00685370436 0x4d4050400d802a)) (q (w 0x17442fc856f03a6 0x542f9800d002a 0xf1c00b8124801b 0xc00a800d0be2) (w 0xa4c1ad838c8053 0x21fc1fe80228067 0x35425984c91112 0x17c401480830047))) (q (q (w 0x17cc2e885f9001a 0x4400d400d802a 0x632006c003001a 0x2c16c81150866) (w 0x14c24580c30076 0x2e4420823b012a 0xc074856f0ba2 0x5c29b800d0be2)) (q (w 0x2fa005c027002a 0x443f18065009a 0x57402e822e801b 0x1a6c016804f0cea) (w 0x44157864f0586 0x1224042800503ee 0x59c005800d0442 0x36c308400d8016))))) (q (q (q (q (w 0x5e008858c802b 0x4e200dc01103a1 0x441ae40278022 0xf600880748053) (w 0x15ba008c0110205 0x1f943754043814e 0x2d41eb404b8ac6 0xa2026c3a501d2)) (q (w 0x54c014404f8fa2 0x36403440298692 0x16620b821680a3 0xe2201cc0c10071) (w 0x414314405d81ee 0x158401f855480c7 0xf2c02083cc80cb 0x1a6072819e8083))) (q (q (w 0x572035c0010245 0x34302406d8b6a 0x3430540738c56 0x3a428840758c6a) (w 0xfb4364861280f7 0x15c4006857e8103 0x18040068618810b 0x181c0068630810f)) (q (w 0x175400685ec8143 0x2ae1e88616814b 0x5631480150ab5 0x109a057c0c30fe5) (w 0x17fa05ac3ff0f22 0x2fe30685630fca 0x18c30d85910e25 0x30402685748183)))) (q (q (q (w 0x113439c404d881e 0x4c439d84268183 0x31e0ea84c9037e 0x31c14a8071084d) (w 0x2bc2b8404d809a 0x103c2bb807181d2 0x11d4060838c815f 0x7541e484c90262)) (q (w 0x75c053804d015e 0x15bc3b08570809b 0x540eb8070815f 0x121a038c09f009a) (w 0xebc1fd8467002e 0x63408d80b503e6 0x66c33684450852 0x15bc1a9828b08ea))) (q (q (w 0x103c238857d015e 0x133c01a84ad03ae 0x12fc26184dd092e 0x1c40ea84c9098e) (w 0x5405380a3012a 0x180a00ac09f009a 0xe2200bc623001a 0xf24274835901de)) (q (w 0x34c01b87ed0c06 0x130c04784970166 0x2140e98135098e 0x15541a480270c02) (w 0x25405f800b001a 0x1d404f80a70146 0x5604c801500e6 0x1fac093803d0ba1))))))) (q (q (q (q (q (q (w 0x17842ea821b0dfe 0xb200ac015004f 0x30c1d287ed0fa6 0xd7c09a805c805b) (w 0x27c000857d095e 0x1201bc07f00ee 0x2ac065805902de 0x27c03280e9006e)) (q (w 0x20c06181290c6a 0x54166812500c6 0xf403382f8800b 0x1242a440158efe) (w 0x137c01540378cee 0xf603f80988057 0x1e2c01b815300d9 0x10a01bc2af013e))) (q (q (w 0x12a01bc03703ae 0xde0068037013e 0x5b2021c03f0da9 0x10e01b804303ae) (w 0x2a40ba84b50055 0x21409a82290c06 0xae04f8065007e 0xaa00cc00b0031)) (q (w 0x10c00c803f0baa 0x15ca015c005006e 0x29c01581d700c2 0x10e05e8092806f) (w 0x137c00981a303dd 0x5d43948685096a 0x57401a80430c06 0x18bc2da822b024e)))) (q (q (q (w 0x43404f85f10aaa 0xac01b80a7031e 0x59c2e84013800a 0x1dc3f585d90baa) (w 0x17fa009c02b0026 0xd6006861902ce 0x2241cc80cb008d 0x274306808b0906)) (q (w 0xd400c810d007e 0xac00980a70033 0x15f2015c1290027 0x15f41af862d0012) (w 0x14009802b00ea 0x1884054848a8013 0x8ec02980950086 0xcf42be80b91082))) (q (q (w 0x2430b809f0ac2 0x1d431a800b0bd2 0x1600280130056 0x134c02b81df004d) (w 0x342aa4009800a 0x2404240138ac6 0x3400a85fe804f 0x6bc09a8024802b)) (q (w 0x5c0ab83fd0d86 0x5408f860d005a 0x28400980a7004e 0x24002809f00e6) (w 0x5600585fe8013 0x134c06b856b0045 0x1f62004c0050012 0x15ac02b4023817a))))) (q (q (q (q (w 0x5a013c4d303ae 0x4541fd802307fa 0xae00a887f1112 0x294015809b09a1) (w 0x1405384d3004e 0x20402b40278012 0xbd2015c38303be 0x454011402d8636)) (q (w 0x10bc13680d28047 0xa5c1b78365110e 0x28c18d830d005a 0xb6269819d012a) (w 0xb40f081e30869 0x13440bc875b0896 0x9c01584d301ae 0x15ba004c0050012))) (q (q (w 0x133422f402782ce 0xec16d817306da 0x2dc24e8055000e 0x74c05c84af0042) (w 0x842003c4d31082 0xaac2eb82d50176 0xc9a010c23906ce 0x13942758021014e)) (q (w 0x21cc1f4809f0802 0x15d2010c4d30e22 0xcf43f682cb10ce 0x400a802b8a92) (w 0x842b9809f000e 0x1d2c0074021800e 0x27c015400f89a6 0x400780150ae6)))) (q (q (q (w 0x1400480070042 0x75c0138570800f 0x5a007c0a7000e 0xcf43f682cb10ce) (w 0x140078013002a 0x1604f80a7000e 0x240028655010d 0x75c2a34005800e)) (q (w 0x1e29c852b001a 0x1fc40934009800a 0x7ec1168089046e 0xb3407084250a7a) (w 0x2400280010246 0x2f4212853c801b 0x14006853a801f 0x3840008123001e))) (q (q (w 0x360028009059a 0xef435182690fd9 0x30c22d83a503f6 0x941a98182801f) (w 0x1114215831b0efa 0x151c22f84630f5a 0x116c1c1854100f6 0xff40ec82bd0186)) (q (w 0x14007853d0012 0x1ec2a3400f801a 0x14061800f0016 0x1b42007c009001a) (w 0x2d40898387081e 0x45c048831b052a 0xff43df83b103b2 0x4e00285410746)))))) (q (q (q (q (q (w 0x118c3ae83fb0045 0x4c29e87ed0612 0x340ce86710a8e 0x3c29f80010a6e) (w 0x2403580050012 0x109428f4005800a 0x3606e80048013 0x1bc06c80e90201)) (q (w 0x32007c0c3000a 0x3600280e30072 0x14cc0468309009d 0x6bc019800501a2) (w 0x4e00280d900de 0x36403c80450011 0x2600280130162 0x4e00280fb0a49))) (q (q (w 0x5ac33781d30af9 0x67400985610656 0x18c00280d10a66 0x1492009c03f001e) (w 0x3400980b100f2 0x14004803d01b2 0xe2c2404009807e 0x1f4420784230612)) (q (w 0x1440e981bb0082 0x11441c180290ae2 0xe8c212860b0032 0xaf4022806f002e) (w 0x183400780730c0e 0x1b54002800901b2 0xc07340098012 0xbca006c00f0012)))) (q (q (q (w 0x1832006c00d0012 0x3400480030daa 0x4840024003801e 0x61c0d040038006) (w 0x26001802e800b 0x5fa006c0030329 0xc0b2400f8006 0x5e00181b48027)) (q (w 0x6a00cc00300f9 0xc02f401b8006 0x8e00180ce8043 0x2b2012c00300b5) (w 0x8c00640038006 0x860eb80208047 0x9e3aa80090945 0x72002c00502b9))) (q (q (w 0x8200ec00f004a 0x6ec0084021804e 0x9400780230026 0x643724007800e) (w 0x3fc00d801182ba 0x151c009c19f01ca 0x8400780250046 0x6406280168033)) (q (w 0x5e012800f0046 0x1c00b80010029 0x8400483c7074e 0x940078068800f) (w 0x3c018800c802f 0x3601082bd004a 0x6c00880ff033d 0x8c009800c8023))))) (q (q (w 0x9400783c7074e 0xbe4002400d8012 0xe0108003004a 0x74c001801f108d) (w 0x18340548085012e 0x18c42f686230002 0x1c00680150016 0x42000c0090042)) (w 0x5c012800f0046 0x841d3862b0016 0x801d0012 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h60 h64 h79 h91 h100 h108 h122 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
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
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u31 := (R (R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u24 := (R (R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u23 := (R u31 (R u24 (R u21 Z1131 21) 24) 31)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u95 := (R u31 Z1553 31)
  have good : Claims4 f s2710597 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1755,(R u56 Z2767 56),Z4124⟩,⟨(R Z404 u88 88),(R u101 Z1986 101),(R (R Z3263 u95 95) u123 123),(R Z404 u88 88)⟩,⟨Z821,(R u101 Z2313 101),Z3817,Z821⟩,⟨(R u121 Z1268 121),(R Z2430 u79 79),(R Z3981 u20 20),(R u121 Z1268 121)⟩⟩,⟨⟨(R u10 (R u1 Z37 1) 10),Z1808,(R u56 Z2862 56),Z4146⟩,⟨(R u10 Z472 10),(R u100 Z2050 100),Z3417,(R u10 Z472 10)⟩,⟨Z922,Z2346,(R Z3911 u8 8),Z922⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),Z2488,Z4016,(R (R (R u91 Z1390 91) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z104 1),(R u101 Z1890 101),(R u121 Z2944 121),(R u1 Z104 1)⟩,⟨(R u91 Z541 91),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3519,(R u91 Z541 91)⟩,⟨(R u91 Z980 91),Z2370,Z3934,(R u91 Z980 91)⟩,⟨Z1532,(R Z2591 u122 122),Z4040,Z1532⟩⟩,⟨⟨(R u100 Z180 100),(R u101 Z1933 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u100 Z180 100)⟩,⟨(R Z616 u108 108),Z2211,Z3645,(R Z616 u108 108)⟩,⟨(R u85 Z1068 85),Z2390,Z3959,(R u85 Z1068 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2677,Z4089,(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1763,Z2797,Z4128⟩,⟨(R u10 (R u1 Z414 1) 10),(R u101 Z1997 101),(R (R (R Z3316 u96 96) u120 120) u124 124),(R u10 (R u1 Z414 1) 10)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2329,Z3866,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1288,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3990,Z1288⟩⟩,⟨⟨(R u65 Z62 65),Z1817,(R u57 Z2923 57),Z4152⟩,⟨(R u10 Z476 10),(R u57 Z2067 57),Z3488,(R u10 Z476 10)⟩,⟨Z927,Z2353,Z3918,Z927⟩,⟨(R u91 Z1422 91),Z2541,(R Z4023 u20 20),(R u91 Z1422 91)⟩⟩,⟨⟨(R u65 Z125 65),(R u101 Z1896 101),(R u57 Z3111 57),(R u65 Z125 65)⟩,⟨(R u91 Z548 91),(R (R Z2168 u74 74) u122 122),Z3525,(R u91 Z548 91)⟩,⟨(R Z1037 u88 88),Z2374,(R Z3940 u79 79),(R Z1037 u88 88)⟩,⟨Z1544,Z2610,Z4044,Z1544⟩⟩,⟨⟨Z184,(R u101 Z1939 101),(R Z3206 u122 122),Z184⟩,⟨(R (R Z668 u69 69) u79 79),(R (R Z2220 u108 108) u123 123),Z3661,(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1109 85),Z2395,(R Z3964 u79 79),(R u85 Z1109 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z2700,Z4099,(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1787 u36 36),(R u56 Z2811 56),Z4134⟩,⟨(R Z455 u74 74),Z2011,Z3321,(R Z455 u74 74)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2335,(R Z3896 u8 8),(R u85 (R u65 Z873 65) 85)⟩,⟨(R Z1336 u122 122),Z2465,Z3997,(R Z1336 u122 122)⟩⟩,⟨⟨(R u65 Z71 65),(R u100 Z1867 100),(R u57 Z2927 57),Z4160⟩,⟨Z512,(R u121 Z2096 121),Z3495,Z512⟩,⟨Z934,Z2359,Z3923,Z934⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z4027 u20 20),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z130 65),Z1905,(R u121 Z3132 121),(R u65 Z130 65)⟩,⟨Z565,Z2185,Z3610,Z565⟩,⟨(R Z1041 u88 88),Z2379,Z3947,(R Z1041 u88 88)⟩,⟨(R Z1550 u96 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4081,(R Z1550 u96 96)⟩⟩,⟨⟨Z284,Z1958,Z3211,Z284⟩,⟨Z700,(R u37 Z2278 37),Z3668,Z700⟩,⟨(R u85 Z1167 85),Z2406,(R Z3971 u79 79),(R u85 Z1167 85)⟩,⟨Z1732,(R u37 (R u21 Z2720 21) 37),Z4114,Z1732⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u100 Z1798 100),Z2850,Z4140⟩,⟨(R u10 Z465 10),(R u100 Z2042 100),Z3327,(R u10 Z465 10)⟩,⟨(R (R Z904 u20 20) u22 22),Z2342,(R Z3907 u8 8),(R (R Z904 u20 20) u22 22)⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z2482 u108 108),Z4004,(R (R Z1340 u74 74) u122 122)⟩⟩,⟨⟨(R u1 Z91 1),(R u37 Z1879 37),(R u121 Z2940 121),(R u1 Z91 1)⟩,⟨Z519,(R u121 Z2109 121),Z3503,Z519⟩,⟨Z969,Z2366,Z3930,Z969⟩,⟨(R u85 Z1482 85),Z2579,(R Z4033 u20 20),(R u85 Z1482 85)⟩⟩,⟨⟨Z175,(R u37 Z1910 37),Z3155,Z175⟩,⟨(R Z612 u74 74),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3635,(R Z612 u74 74)⟩,⟨(R u85 Z1061 85),Z2386,Z3953,(R u85 Z1061 85)⟩,⟨(R u31 Z1569 31),(R Z2644 u123 123),Z4085,(R u31 Z1569 31)⟩⟩,⟨⟨(R Z298 u69 69),(R u37 Z1969 37),(R Z3258 u123 123),(R Z298 u69 69)⟩,⟨(R (R Z746 u16 16) u143 143),(R u37 Z2290 37),Z3747,(R (R Z746 u16 16) u143 143)⟩,⟨(R u57 Z1242 57),Z2414,(R Z3975 u79 79),(R u57 Z1242 57)⟩,⟨(R u100 Z1750 100),(R u101 (R u85 Z2746 85) 101),Z4118,(R u100 Z1750 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1756,Z2770,Z4125⟩,⟨(R Z405 u88 88),(R u101 Z1987 101),Z3293,(R Z405 u88 88)⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z2316 101),Z3823,(R (R Z827 u79 79) u96 96)⟩,⟨(R u121 Z1271 121),Z2435,(R Z3982 u20 20),(R u121 Z1271 121)⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),Z1809,(R u56 (R u24 Z2869 24) 56),Z4147⟩,⟨(R u10 Z473 10),Z2052,Z3424,(R u10 Z473 10)⟩,⟨Z923,Z2348,(R Z3913 u8 8),Z923⟩,⟨(R (R u91 Z1391 91) u123 123),(R u57 Z2490 57),(R Z4017 u20 20),(R (R u91 Z1391 91) u123 123)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1891 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u65 Z116 65)⟩,⟨Z542,(R (R Z2164 u108 108) u122 122),Z3521,Z542⟩,⟨(R u91 Z982 91),Z2371,Z3935,(R u91 Z982 91)⟩,⟨Z1533,(R Z2592 u122 122),Z4041,Z1533⟩⟩,⟨⟨Z181,(R u101 Z1934 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z181⟩,⟨(R (R Z617 u74 74) u108 108),Z2214,Z3647,(R (R Z617 u74 74) u108 108)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2391,Z3960,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u100 Z2683 100),Z4090,(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1765,(R Z2802 u120 120),Z4131⟩,⟨(R u65 Z443 65),(R u101 Z1998 101),Z3317,(R u65 Z443 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2330,Z3868,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u10 Z1296 10),(R (R (R Z2459 u16 16) u64 64) u176 176),Z3991,(R u10 Z1296 10)⟩⟩,⟨⟨(R u65 Z64 65),(R u100 Z1845 100),(R u57 Z2924 57),Z4153⟩,⟨(R u10 Z478 10),(R u57 Z2076 57),Z3489,(R u10 Z478 10)⟩,⟨Z929,Z2354,(R Z3919 u79 79),Z929⟩,⟨(R u91 Z1423 91),Z2547,(R Z4024 u20 20),(R u91 Z1423 91)⟩⟩,⟨⟨(R u65 Z126 65),(R u101 Z1898 101),(R u57 Z3112 57),(R u65 Z126 65)⟩,⟨(R u91 Z554 91),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3559,(R u91 Z554 91)⟩,⟨(R Z1038 u88 88),Z2375,Z3942,(R Z1038 u88 88)⟩,⟨Z1545,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4045,Z1545⟩⟩,⟨⟨(R u100 Z185 100),(R u101 Z1940 101),(R Z3207 u122 122),(R u100 Z185 100)⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z2221 u108 108) u123 123),Z3663,(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1110 85),Z2399,(R Z3967 u79 79),(R u85 Z1110 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z4100,(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1788 u36 36),(R u56 Z2812 56),Z4135⟩,⟨(R u10 Z460 10),(R u56 Z2019 56),Z3322,(R u10 Z460 10)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2339,(R (R Z3897 u8 8) u79 79),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1337 u74 74) u122 122),Z2469,Z3998,(R (R Z1337 u74 74) u122 122)⟩⟩,⟨⟨(R Z87 u74 74),(R (R u100 Z1868 100) u108 108),(R u57 Z2928 57),Z4161⟩,⟨Z513,(R u121 Z2100 121),Z3496,Z513⟩,⟨Z936,Z2361,Z3926,Z936⟩,⟨Z1447,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z4028 u20 20),Z1447⟩⟩,⟨⟨Z141,(R u37 Z1906 37),(R u121 Z3137 121),Z141⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z2188,Z3613,(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1057 21),Z2382,Z3950,(R u21 Z1057 21)⟩,⟨(R u32 (R u31 Z1556 31) 32),Z2639,Z4082,(R u32 (R u31 Z1556 31) 32)⟩⟩,⟨⟨Z287,(R u37 Z1959 37),(R u31 Z3231 31),Z287⟩,⟨Z713,(R u37 Z2281 37),Z3670,Z713⟩,⟨(R u85 Z1168 85),Z2409,(R Z3972 u79 79),(R u85 Z1168 85)⟩,⟨(R Z1734 u36 36),(R u101 (R u85 Z2736 85) 101),Z4115,(R Z1734 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u100 Z1799 100),Z2852,Z4141⟩,⟨(R u10 Z469 10),(R u100 Z2044 100),Z3328,(R u10 Z469 10)⟩,⟨(R (R Z906 u20 20) u22 22),Z2343,(R Z3908 u8 8),(R (R Z906 u20 20) u22 22)⟩,⟨(R u91 Z1375 91),(R Z2483 u108 108),Z4007,(R u91 Z1375 91)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 Z1880 37),(R u121 Z2941 121),(R u1 Z92 1)⟩,⟨Z521,Z2112,Z3505,Z521⟩,⟨(R u91 Z970 91),Z2367,Z3931,(R u91 Z970 91)⟩,⟨(R u85 Z1490 85),Z2586,Z4036,(R u85 Z1490 85)⟩⟩,⟨⟨(R u100 Z176 100),(R u37 Z1911 37),Z3158,(R u100 Z176 100)⟩,⟨(R (R Z613 u74 74) u108 108),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3639,(R (R Z613 u74 74) u108 108)⟩,⟨(R u85 Z1062 85),Z2387,Z3954,(R u85 Z1062 85)⟩,⟨(R u31 (R (R Z1579 u23 23) u27 27) 31),(R Z2645 u123 123),Z4086,(R u31 (R (R Z1579 u23 23) u27 27) 31)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u37 Z1970 37),(R (R Z3259 u95 95) u123 123),(R (R Z352 u69 69) u79 79)⟩,⟨Z814,(R u101 Z2304 101),Z3752,Z814⟩,⟨(R u57 Z1245 57),Z2416,(R Z3976 u79 79),(R u57 Z1245 57)⟩,⟨(R u100 Z1752 100),Z2753,Z4119,(R u100 Z1752 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1757,(R Z2778 u22 22),Z4126⟩,⟨Z406,(R u101 Z1995 101),(R (R (R Z3312 u96 96) u120 120) u124 124),Z406⟩,⟨Z830,(R u101 Z2320 101),Z3825,Z830⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2437,Z3983,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),Z1810,(R u56 (R u24 Z2875 24) 56),Z4148⟩,⟨(R u10 Z474 10),(R u100 Z2055 100),Z3425,(R u10 Z474 10)⟩,⟨Z924,Z2349,(R Z3916 u8 8),Z924⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R u121 Z2516 121),(R Z4020 u20 20),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1894 101),Z3105,(R u65 Z117 65)⟩,⟨(R u91 Z546 91),(R (R (R Z2166 u74 74) u108 108) u122 122),Z3522,(R u91 Z546 91)⟩,⟨Z1024,Z2372,Z3938,Z1024⟩,⟨Z1536,(R Z2593 u122 122),Z4042,Z1536⟩⟩,⟨⟨(R u100 Z182 100),(R u101 Z1936 101),Z3198,(R u100 Z182 100)⟩,⟨Z651,(R (R Z2217 u108 108) u123 123),Z3649,Z651⟩,⟨(R u85 Z1107 85),Z2392,(R Z3962 u79 79),(R u85 Z1107 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u100 Z2689 100),Z4092,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1782,(R Z2803 u120 120),Z4132⟩,⟨(R u65 Z447 65),(R u101 Z1999 101),Z3318,(R u65 Z447 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2332,Z3870,(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3992,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z65 65),(R (R u100 Z1865 100) u108 108),(R u57 Z2925 57),Z4158⟩,⟨(R u10 Z479 10),(R u57 Z2080 57),Z3491,(R u10 Z479 10)⟩,⟨Z930,Z2356,Z3921,Z930⟩,⟨(R u91 Z1428 91),Z2560,(R Z4025 u20 20),(R u91 Z1428 91)⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1901 101),(R u57 Z3117 57),(R u65 Z128 65)⟩,⟨(R u91 Z558 91),Z2170,Z3560,(R u91 Z558 91)⟩,⟨Z1039,Z2376,(R Z3943 u20 20),Z1039⟩,⟨Z1546,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4048,Z1546⟩⟩,⟨⟨(R u100 Z186 100),(R u101 Z1941 101),(R Z3209 u122 122),(R u100 Z186 100)⟩,⟨Z671,(R Z2222 u123 123),Z3665,Z671⟩,⟨(R u85 Z1111 85),Z2400,(R Z3968 u79 79),(R u85 Z1111 85)⟩,⟨Z1712,(R u37 (R u21 Z2716 21) 37),Z4101,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u100 Z1796 100),(R Z2832 u23 23),Z4136⟩,⟨(R u10 Z462 10),(R u56 Z2025 56),Z3323,(R u10 Z462 10)⟩,⟨Z883,Z2340,(R (R Z3900 u8 8) u20 20),Z883⟩,⟨(R (R Z1338 u74 74) u122 122),Z2471,Z4000,(R (R Z1338 u74 74) u122 122)⟩⟩,⟨⟨Z88,(R (R u100 Z1869 100) u108 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4167⟩,⟨Z516,(R u121 Z2102 121),Z3500,Z516⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),Z2362,Z3927,(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨(R u31 (R u21 Z1462 21) 31),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4029 u20 20),(R u31 (R u21 Z1462 21) 31)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R u37 Z1907 37),(R u121 Z3143 121),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z596,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3632,Z596⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u23 23),Z2383,Z3951,(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u23 23)⟩,⟨(R u32 (R u31 Z1557 31) 32),(R Z2641 u123 123),Z4083,(R u32 (R u31 Z1557 31) 32)⟩⟩,⟨⟨Z288,(R u37 Z1960 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z288⟩,⟨(R Z722 u74 74),(R u37 Z2284 37),Z3696,(R Z722 u74 74)⟩,⟨(R u85 Z1171 85),Z2411,(R Z3973 u79 79),(R u85 Z1171 85)⟩,⟨(R Z1735 u36 36),(R u101 (R u85 Z2742 85) 101),Z4116,(R Z1735 u36 36)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u100 Z1800 100),(R Z2855 u120 120),Z4142⟩,⟨(R u10 Z470 10),Z2046,Z3351,(R u10 Z470 10)⟩,⟨Z920,Z2344,(R Z3909 u8 8),Z920⟩,⟨(R u91 Z1381 91),(R Z2484 u108 108),Z4008,(R u91 Z1381 91)⟩⟩,⟨⟨(R u1 Z102 1),(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),(R u1 Z102 1)⟩,⟨Z530,Z2117,Z3506,Z530⟩,⟨(R u91 Z971 91),Z2368,Z3932,(R u91 Z971 91)⟩,⟨(R u85 Z1493 85),(R Z2588 u122 122),Z4037,(R u85 Z1493 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u37 Z1913 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u100 Z177 100)⟩,⟨(R (R Z614 u74 74) u108 108),Z2207,Z3641,(R (R Z614 u74 74) u108 108)⟩,⟨(R u85 Z1065 85),Z2388,Z3955,(R u85 Z1065 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z2646 u123 123),Z4087,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R Z402 u88 88),(R u37 Z1972 37),(R (R Z3260 u95 95) u123 123),(R Z402 u88 88)⟩,⟨Z816,(R u101 Z2307 101),Z3756,Z816⟩,⟨(R Z1256 u27 27),Z2420,(R Z3979 u79 79),(R Z1256 u27 27)⟩,⟨(R u100 Z1753 100),(R u56 Z2764 56),Z4122,(R u100 Z1753 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1758,Z2796,Z4127⟩,⟨(R u10 (R u1 Z408 1) 10),(R u101 Z1996 101),(R (R (R Z3315 u96 96) u120 120) u124 124),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2325,Z3854,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3984,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u1 Z45 1),Z1811,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4149⟩,⟨(R u10 Z475 10),Z2064,Z3427,(R u10 Z475 10)⟩,⟨Z925,Z2351,(R Z3917 u8 8),Z925⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z2537,(R Z4021 u20 20),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1895 101),(R u57 Z3106 57),(R u65 Z118 65)⟩,⟨Z547,(R (R (R Z2167 u74 74) u108 108) u122 122),Z3524,Z547⟩,⟨(R Z1036 u88 88),Z2373,Z3939,(R Z1036 u88 88)⟩,⟨Z1543,Z2594,Z4043,Z1543⟩⟩,⟨⟨(R u100 Z183 100),(R u101 Z1937 101),(R Z3205 u122 122),(R u100 Z183 100)⟩,⟨(R (R Z665 u69 69) u79 79),(R (R Z2219 u108 108) u123 123),Z3651,(R (R Z665 u69 69) u79 79)⟩,⟨(R u85 Z1108 85),Z2394,(R (R Z3963 u20 20) u79 79),(R u85 Z1108 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z2695 u120 120) u124 124),Z4094,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1785,Z2806,Z4133⟩,⟨(R u65 Z450 65),(R u101 Z2000 101),Z3319,(R u65 Z450 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2333,(R Z3895 u8 8),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1325,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3996,Z1325⟩⟩,⟨⟨(R u65 Z67 65),(R (R u100 Z1866 100) u108 108),(R u57 Z2926 57),Z4159⟩,⟨(R u10 Z484 10),(R u121 Z2093 121),Z3493,(R u10 Z484 10)⟩,⟨Z932,Z2358,(R Z3922 u20 20),Z932⟩,⟨Z1434,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4026 u20 20),Z1434⟩⟩,⟨⟨(R u65 Z129 65),(R u101 (R Z1904 u69 69) 101),Z3129,(R u65 Z129 65)⟩,⟨(R Z560 u79 79),Z2181,Z3608,(R Z560 u79 79)⟩,⟨(R Z1040 u88 88),Z2377,Z3944,(R Z1040 u88 88)⟩,⟨(R Z1547 u96 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4049,(R Z1547 u96 96)⟩⟩,⟨⟨(R u100 Z187 100),Z1957,(R Z3210 u122 122),(R u100 Z187 100)⟩,⟨Z699,Z2276,Z3666,Z699⟩,⟨(R u85 Z1112 85),Z2401,(R Z3970 u79 79),(R u85 Z1112 85)⟩,⟨Z1729,(R u37 (R u21 Z2719 21) 37),Z4102,Z1729⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u100 Z1797 100),Z2849,Z4139⟩,⟨(R u10 Z463 10),(R (R Z2033 u8 8) u36 36),Z3325,(R u10 Z463 10)⟩,⟨Z903,Z2341,(R Z3901 u8 8),Z903⟩,⟨(R (R Z1339 u74 74) u122 122),Z2477,Z4002,(R (R Z1339 u74 74) u122 122)⟩⟩,⟨⟨(R u1 Z89 1),(R (R u100 Z1870 100) u108 108),(R u121 Z2939 121),(R u1 Z89 1)⟩,⟨Z517,(R u121 Z2106 121),Z3501,Z517⟩,⟨(R u91 Z967 91),Z2365,Z3929,(R u91 Z967 91)⟩,⟨(R u85 Z1481 85),Z2574,(R Z4032 u20 20),(R u85 Z1481 85)⟩⟩,⟨⟨Z172,(R u37 Z1908 37),(R u121 Z3144 121),Z172⟩,⟨Z597,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3633,Z597⟩,⟨(R u85 Z1060 85),Z2385,Z3952,(R u85 Z1060 85)⟩,⟨(R u32 (R u31 Z1563 31) 32),(R Z2642 u123 123),Z4084,(R u32 (R u31 Z1563 31) 32)⟩⟩,⟨⟨(R Z297 u69 69),(R u37 Z1961 37),Z3245,(R Z297 u69 69)⟩,⟨(R u31 Z743 31),(R u37 Z2285 37),Z3746,(R u31 Z743 31)⟩,⟨Z1235,Z2413,(R Z3974 u79 79),Z1235⟩,⟨(R u100 Z1749 100),(R u101 (R u85 Z2745 85) 101),Z4117,(R u100 Z1749 100)⟩⟩⟩,⟨⟨⟨Z35,(R u100 Z1801 100),(R Z2856 u120 120),Z4143⟩,⟨(R u10 Z471 10),(R u100 Z2048 100),Z3352,(R u10 Z471 10)⟩,⟨Z921,Z2345,(R Z3910 u8 8),Z921⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z2485,Z4014,(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z103 1),(R u101 Z1889 101),(R u121 Z2943 121),(R u1 Z103 1)⟩,⟨(R Z533 u27 27),(R u10 Z2135 10),Z3517,(R Z533 u27 27)⟩,⟨Z972,Z2369,Z3933,Z972⟩,⟨(R Z1496 u95 95),(R Z2589 u122 122),Z4039,(R Z1496 u95 95)⟩⟩,⟨⟨Z178,(R u101 Z1932 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z178⟩,⟨(R (R Z615 u74 74) u108 108),Z2209,Z3644,(R (R Z615 u74 74) u108 108)⟩,⟨(R u85 Z1066 85),Z2389,Z3956,(R u85 Z1066 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u100 Z2676 100),Z4088,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R Z403 u88 88),(R u101 Z1985 101),(R (R Z3262 u95 95) u123 123),(R Z403 u88 88)⟩,⟨Z818,(R u101 Z2310 101),Z3816,Z818⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2425,(R Z3980 u79 79),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u100 Z1754 100),(R u56 Z2765 56),Z4123,(R u100 Z1754 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
