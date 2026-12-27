import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2711032 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879702695) (lf 68725718605853) (lf 3211615)) (node (lf 11745239183) (lf 12819325083) (lf 136904835915945) (lf 15436283928)) (node (lf 1270064576834273307) (lf 141300197744817) (lf 140754200363224) (lf 12080144436)) (node (lf 99517413531813) (lf 1695823) (lf 3178789) (lf 1884267))) (node (node (lf 9463472261) (lf 106114751783081) (lf 1576329145188302926) (lf 3408241)) (node (lf 1269907) (lf 68723570810909) (lf 8389500973) (lf 15436316700)) (node (lf 14832607389) (lf 1613893) (lf 1153060609606910172) (lf 15436529718)) (node (lf 127005338443943) (lf 16040714383) (lf 3424565) (lf 127005338443943))) (node (node (lf 10134560903) (lf 12550856883) (lf 1153043565163249824) (lf 3441021)) (node (lf 47830433718279) (lf 139100905906333) (lf 7315726385) (lf 1335380)) (node (lf 1297071879269613584) (lf 127008023044231) (lf 3187075) (lf 1597524)) (node (lf 1044931881915941000) (lf 981902380672499858) (lf 3440961) (lf 1044931881915941000))) (node (node (lf 92918464454791) (lf 1396149973036613654) (lf 130307766132901) (lf 117657408552976)) (node (lf 12282159239) (lf 12953575607) (lf 2056419) (lf 12080971828)) (node (lf 12953329809) (lf 1695939) (lf 3375385) (lf 876628)) (node (lf 11879686309) (lf 9076770979996205891734) (lf 3375445) (lf 11879686309)))) (node (node (node (lf 1335429) (lf 11745419407) (lf 68725718491165) (lf 3195235)) (node (lf 13892968591) (lf 35738222026805) (lf 909419) (lf 10201579544)) (node (lf 14698127515) (lf 1153027620231151776) (lf 8389615675) (lf 125356405981236)) (node (lf 125906229469349) (lf 7449731143) (lf 3211559) (lf 1884286))) (node (node (lf 1155205) (lf 97318390276241) (lf 1827031) (lf 3539313)) (node (lf 12147990675) (lf 139101174472891) (lf 130307497500845) (lf 10470015004)) (node (lf 855771900466610318) (lf 5704818693) (lf 1153060608667254972) (lf 12214845494)) (node (lf 127005875364007) (lf 663569) (lf 3359031) (lf 127005875364007))) (node (node (lf 11208351879) (lf 1387141674136125476) (lf 1859683) (lf 3359103)) (node (lf 10268893331) (lf 35738356244535) (lf 1657384043480219696) (lf 15302156388)) (node (lf 10805780625) (lf 4765294601) (lf 3293443) (lf 1884227)) (node (lf 1433773) (lf 1531274456545771588) (lf 3342663) (lf 1433773))) (node (node (lf 92919001391241) (lf 105015642742935) (lf 1062975421309026468) (lf 85772107743256)) (node (lf 7896026202252887867526) (lf 864796144299327662) (lf 1728691) (lf 1597608)) (node (lf 417827) (lf 1053962173398220994) (lf 3490073) (lf 1032276)) (node (lf 12684992677) (lf 14564384921) (lf 3490133) (lf 12684992677)))) (node (node (node (lf 1597575) (lf 16040452239) (lf 139103053766813) (lf 3375461)) (node (lf 82209907429036952849072136) (lf 68723570860061) (lf 1958123) (lf 98966515908636)) (node (lf 51131384569869) (lf 565315) (lf 16980598971) (lf 138550545711156)) (node (lf 6641602578041397330052) (lf 100949364644900102929432590) (lf 3195179) (lf 1032299))) (node (node (lf 13221798021) (lf 3691421747) (lf 14967054545) (lf 3539315)) (node (lf 12147990661) (lf 106115557138605) (lf 8523735119) (lf 12080930868)) (node (lf 999903581619536014) (lf 125907840311429) (lf 1720444884026638398) (lf 117660629778496)) (node (lf 97318121824421) (lf 1728595) (lf 3506487) (lf 97318121824421))) (node (node (lf 13356032135) (lf 169328817643556) (lf 1876069) (lf 3506559)) (node (lf 12282175639) (lf 69823350956079) (lf 811091) (lf 1335403)) (node (lf 1319057) (lf 1477237857080344584) (lf 3449251) (lf 2031811)) (node (lf 1532067) (lf 1540282755446358086) (lf 3457353) (lf 1532067))) (node (node (lf 95118293082253) (lf 1107989974220161174) (lf 8781695141208057757862) (lf 98966247473176)) (node (lf 153933305790472) (lf 35738356162593) (lf 16712130743) (lf 1884328)) (node (lf 1466531) (lf 7315497029) (lf 3293467) (lf 16644751446)) (node (lf 3288719399) (lf 6376104027) (lf 3424599) (lf 3288719399)))) (node (node (node (lf 1089541) (lf 4362477615) (lf 1826911) (lf 3506533)) (node (lf 7674638256168252850312) (lf 35738221912093) (lf 8389501029) (lf 13087506460)) (node (lf 10805813403) (lf 1614019) (lf 1711436586065690684) (lf 13087719478)) (node (lf 1324083581831888902) (lf 14966972615) (lf 3326251) (lf 16912466044))) (node (node (lf 4764803079) (lf 3691405331) (lf 17248755921) (lf 3219847)) (node (lf 1237015) (lf 139101174472877) (lf 131407344681134) (lf 12886237248)) (node (lf 35736342732825) (lf 5839052807) (lf 17249050817) (lf 16644571200)) (node (lf 1044931881915957412) (lf 6107619411) (lf 3277119) (lf 1044931881915957412))) (node (node (lf 13745036271621) (lf 34638307680279) (lf 13134568226422340206660) (lf 98965710602256)) (node (lf 118209782161559) (lf 11732696719620923932718) (lf 2056439) (lf 16912449571)) (node (lf 106113677893777) (lf 12175328519692063703106) (lf 3244301) (lf 1597566)) (node (lf 3020201997) (lf 119311441649815) (lf 3260747) (lf 3020201997))) (node (node (lf 918828892453707908) (lf 1531963) (lf 1908841) (lf 13087473688)) (node (lf 14563877001) (lf 11806208975238779502624) (lf 1153058410315186392) (lf 16912810108)) (node (lf 55528894341157) (lf 15906513101) (lf 3178785) (lf 15301697636)) (node (lf 7449468967) (lf 9224371956933029675162) (lf 3178845) (lf 7449468967))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819243183) (lf 68725718556749) (lf 3277151)) (node (lf 13892722831) (lf 16845889723) (lf 136904835899561) (lf 10201423896)) (node (lf 1270064576834265106) (lf 141300197728433) (lf 2056315) (lf 13087703092)) (node (lf 95119098552453) (lf 5436465223) (lf 3227941) (lf 1925350))) (node (node (lf 1122437) (lf 97318524493969) (lf 14967070935) (lf 3441009)) (node (lf 1728659) (lf 95509714830349899919622172) (lf 68726792429645) (lf 10469859356)) (node (lf 8117414157133615939724) (lf 5704884293) (lf 1153060609606910140) (lf 12214689846)) (node (lf 100616656707719) (lf 1712209) (lf 3473717) (lf 100616656707719))) (node (node (lf 11208302727) (lf 12282388627) (lf 1153043565163184288) (lf 3473789)) (node (lf 47832447000599) (lf 7084401006900703232156) (lf 1657385143260479568) (lf 14362001443)) (node (lf 10805813393) (lf 1035945575865442498) (lf 3195139) (lf 14362001475)) (node (lf 385069) (lf 1531274456545771588) (lf 3506497) (lf 385069))) (node (node (lf 92919001325703) (lf 11437260579116744491030) (lf 1062977070778040516) (lf 15436218384)) (node (lf 14429642887) (lf 12953575599) (lf 2056403) (lf 12215189558)) (node (lf 1335331) (lf 1794255) (lf 3408153) (lf 1925204)) (node (lf 12685025453) (lf 9076798002144061472918) (lf 3391829) (lf 12685025453)))) (node (node (node (lf 1597573) (lf 16040452263) (lf 12839492372788972978204) (lf 3228003)) (node (lf 927837190414786694) (lf 35738222026781) (lf 876643) (lf 10469269532)) (node (lf 981886983818403986) (lf 9445602264933595480224) (lf 8523833435) (lf 15436513332)) (node (lf 125905424130181) (lf 5302181903) (lf 3227943) (lf 2031723))) (node (node (lf 11074117765) (lf 106114751766673) (lf 1827023) (lf 3359091)) (node (lf 10537345157) (lf 103916399665309) (lf 1067481769849749676) (lf 1376291)) (node (lf 999887088542466190) (lf 6778560517) (lf 1720444884832075870) (lf 12885450816)) (node (lf 127005338427527) (lf 14027448465) (lf 3408183) (lf 127005338427527))) (node (node (lf 13355835527) (lf 169328817643570) (lf 13060772240729089523746) (lf 3383707)) (node (lf 100615582834835) (lf 69823350956091) (lf 1007715) (lf 1884195)) (node (lf 12953329817) (lf 5436399625) (lf 3326211) (lf 1884355)) (node (lf 1532077) (lf 186923151433796) (lf 3375433) (lf 1532077))) (node (node (lf 42333143965709) (lf 135802505322663) (lf 1062977070777794724) (lf 10200834072)) (node (lf 1253401) (lf 1581121) (lf 1126035161941164210) (lf 1376340)) (node (lf 811043) (lf 1679437) (lf 3522841) (lf 125358687682646)) (node (lf 15906218149) (lf 136903762043033) (lf 3539285) (lf 15906218149)))) (node (node (node (lf 1335443) (lf 8781505959783715618958) (lf 16980353229) (lf 3391845)) (node (lf 6493974569610265067656) (lf 35738221977645) (lf 1925347) (lf 100066027552796)) (node (lf 10478164998020239958042) (lf 581699) (lf 1135045110511911098) (lf 12080627764)) (node (lf 8412490009117514285188) (lf 14027448519) (lf 3244331) (lf 1925246))) (node (node (lf 1105927) (lf 3959857203) (lf 17248805081) (lf 3252619)) (node (lf 85772108710020) (lf 106115557138589) (lf 8523735087) (lf 12214255651)) (node (lf 999903581216882830) (lf 112163408068740) (lf 14093884496544365527102) (lf 125357211287616)) (node (lf 97318121824393) (lf 5839167571) (lf 3522871) (lf 97318121824393))) (node (node (lf 7305658333200028598407) (lf 12685058213) (lf 59930162520101) (lf 3539327)) (node (lf 14429659287) (lf 69823216705591) (lf 811059) (lf 1925283)) (node (lf 1581217) (lf 1477237857751449608) (lf 3514795) (lf 16912449603)) (node (lf 1053944579064430754) (lf 1540282755446358038) (lf 3162443) (lf 1053944579064430754))) (node (node (lf 112710479126669) (lf 1107986125593821334) (lf 9076843046387410583718) (lf 100065759117336)) (node (lf 1261025489527685128) (lf 35738221944865) (lf 16577781975) (lf 1376363)) (node (lf 1859747) (lf 7315628109) (lf 3440925) (lf 138552827412566)) (node (lf 4228259887) (lf 6376087635) (lf 3490135) (lf 4228259887)))) (node (node (node (lf 2483101701) (lf 3288719377) (lf 69825364451415) (lf 3539301)) (node (lf 7674638256168252833928) (lf 68723839311917) (lf 7315693645) (lf 10469670940)) (node (lf 10537361549) (lf 1630403) (lf 1711436586065559612) (lf 12214501430)) (node (lf 1324087979878400006) (lf 16040714439) (lf 3522863) (lf 1324087979878400006))) (node (node (lf 2617434119) (lf 12282405043) (lf 17248755873) (lf 3375485)) (node (lf 30238247673875) (lf 103915996946589) (lf 7449976881) (lf 1597475)) (node (lf 35736342732817) (lf 47834057990151) (lf 17249018049) (lf 138551351017536)) (node (lf 8560081976655523119240) (lf 5839151123) (lf 3350935) (lf 8560081976655523119240))) (node (node (lf 1677795333) (lf 1396149973036711974) (lf 13134568226422340206628) (lf 100065222246416)) (node (lf 12282159251) (lf 106115691405495) (lf 2023651) (lf 16912769148)) (node (lf 10805813393) (lf 1695949) (lf 3457297) (lf 14362001492)) (node (lf 7315234853) (lf 9076798002144061571270) (lf 3293515) (lf 7315234853))) (node (node (lf 1171471) (lf 4228358203) (lf 860261) (lf 10201235480)) (node (lf 972865490711134344) (lf 1441187619047604256) (lf 140754200477928) (lf 1376382)) (node (lf 55528894275589) (lf 15906480325) (lf 3211553) (lf 16644866148)) (node (lf 7449600047) (lf 1810525) (lf 3277149) (lf 7449600047))))) (node (node (node (node (lf 1106053) (lf 16040468655) (lf 51132995575837) (lf 3318163)) (node (lf 11745222791) (lf 9224227824150620029082) (lf 136355080093924) (lf 16644243480)) (node (lf 10537361555) (lf 869299194305052832) (lf 8523849851) (lf 12080283700)) (node (lf 125905692598437) (lf 6376005711) (lf 3309861) (lf 2031846))) (node (node (lf 11074084997) (lf 106114751783057) (lf 1827035) (lf 3457393)) (node (lf 10537345171) (lf 106115557187765) (lf 139104127590605) (lf 16644276252)) (node (lf 12819062935) (lf 6778626117) (lf 1153060609606779068) (lf 16644489270)) (node (lf 127005875314855) (lf 663631) (lf 3506485) (lf 127005875314855))) (node (node (lf 13355786375) (lf 1482805) (lf 1153043564894748832) (lf 3506557)) (node (lf 47832446984211) (lf 9298023808194401632412) (lf 1657385143260479536) (lf 14362632278)) (node (lf 12953329821) (lf 963883583311200390) (lf 3227907) (lf 15301640259)) (node (lf 483375) (lf 186923151433810) (lf 3522881) (lf 483375))) (node (node (lf 92918464454789) (lf 105015642841255) (lf 1062977070778040484) (lf 16644177936)) (node (lf 14429905047) (lf 12819325111) (lf 2056371) (lf 12886278208)) (node (lf 303139) (lf 1925327) (lf 3424537) (lf 2031700)) (node (lf 11879686285) (lf 9076798001593970114710) (lf 3424597) (lf 11879686285)))) (node (node (node (lf 1204359) (lf 12819226767) (lf 16980353243) (lf 3309923)) (node (lf 1187857) (lf 68723839311931) (lf 1007723) (lf 10940022812)) (node (lf 1286173) (lf 1153027620231053472) (lf 8523833403) (lf 12080472116)) (node (lf 125906229502117) (lf 7449862223) (lf 3309863) (lf 2031851))) (node (node (lf 1351813) (lf 106114751733905) (lf 14967070935) (lf 3391859)) (node (lf 12147990681) (lf 139100906021045) (lf 1135037413930401964) (lf 1376419)) (node (lf 999903581619568790) (lf 55531042086981) (lf 1720444884832075838) (lf 13087801408)) (node (lf 127005875298439) (lf 14027432081) (lf 3424567) (lf 127005875298439))) (node (node (lf 11208417415) (lf 169328347856932) (lf 15504023779) (lf 3408255)) (node (lf 118207768879251) (lf 35738356211759) (lf 1007699) (lf 1884323)) (node (lf 1319065) (lf 7047012361) (lf 3350935) (lf 1597547)) (node (lf 1433763) (lf 1761367) (lf 3408201) (lf 1433763))) (node (node (lf 9887797121270329483268) (lf 855784546461073558) (lf 9076870068535266394310) (lf 10939990040)) (node (lf 18143619768329) (lf 35738356260913) (lf 16712130791) (lf 14362673238)) (node (lf 1351843) (lf 6241787981) (lf 3195163) (lf 15436791894)) (node (lf 15906349229) (lf 16711884953) (lf 3359063) (lf 15906349229)))) (node (node (node (lf 1597587) (lf 1450033) (lf 14832738461) (lf 3424613)) (node (lf 7674566190327676371080) (lf 35738221977629) (lf 2056427) (lf 105563585773596)) (node (lf 10478164998020038606860) (lf 680003) (lf 2072701) (lf 105565330604086)) (node (lf 8412526040113556504708) (lf 14966989007) (lf 3260715) (lf 16913465468))) (node (node (lf 1543577607) (lf 3557187603) (lf 17248788697) (lf 3449251)) (node (lf 98966248243332) (lf 139101174472885) (lf 7449731119) (lf 12215148598)) (node (lf 1318945) (lf 1630279) (lf 17249050873) (lf 15436611648)) (node (lf 128104984289445) (lf 6107603027) (lf 3277117) (lf 128104984289445))) (node (node (lf 1122313) (lf 103366241173668) (lf 55531981545509) (lf 10939924496)) (node (lf 100615582834823) (lf 69823216672815) (lf 679987) (lf 2031651)) (node (lf 106113677893785) (lf 1477237857751433224) (lf 3547567) (lf 16913031292)) (node (lf 1417261) (lf 1540278906820018198) (lf 3195211) (lf 1417261))) (node (node (lf 95118293049477) (lf 1107989974220062870) (lf 9076870068535266164902) (lf 105563317338136)) (node (lf 153933775577096) (lf 1441187619047702576) (lf 16577781943) (lf 1925288)) (node (lf 1351717) (lf 7315496973) (lf 3490077) (lf 14362329174)) (node (lf 7449485359) (lf 6376087579) (lf 3539287) (lf 7449485359)))) (node (node (node (lf 4630585349) (lf 4362477613) (lf 69825364418639) (lf 3285391)) (node (lf 10109185075051814371347) (lf 68723839311901) (lf 7315693613) (lf 117658213859356)) (node (lf 12684861581) (lf 1728707) (lf 14020088513050138345532) (lf 117659958689846)) (node (lf 100617059377319) (lf 13893165199) (lf 3375413) (lf 100617059377319))) (node (node (lf 4765048839) (lf 12550840499) (lf 1153043565163249872) (lf 3391869)) (node (lf 47830433718291) (lf 139100905971885) (lf 7449944113) (lf 1597603)) (node (lf 35736342700049) (lf 12027664488512300269574) (lf 141304157634752) (lf 12885934144)) (node (lf 1044928033423917192) (lf 14698602707) (lf 3375425) (lf 1044928033423917192))) (node (node (lf 1677860873) (lf 1396149973036711958) (lf 13134550210374361710628) (lf 13087408144)) (node (lf 14429642899) (lf 12953575611) (lf 2023635) (lf 1032227)) (node (lf 12953329821) (lf 1679555) (lf 3522833) (lf 15301640276)) (node (lf 7315365933) (lf 8191327264458147414166) (lf 3342667) (lf 7315365933))) (node (node (lf 9731956871) (lf 4228341787) (lf 136904835916005) (lf 117657945423896)) (node (lf 1269787) (lf 1441187618913386528) (lf 140754200477912) (lf 100067638165556)) (node (lf 10773132750418740527108) (lf 14832738445) (lf 3293473) (lf 138553766936676)) (node (lf 7449468943) (lf 68725718605909) (lf 3293533) (lf 7449468943))))) (node (node (node (node (lf 1204357) (lf 12819226791) (lf 68725718556701) (lf 3514795)) (node (lf 13892706439) (lf 1548349) (lf 893035) (lf 138548666662936)) (node (lf 12550643867) (lf 1153027620231151792) (lf 8389615707) (lf 117659824472116)) (node (lf 99517145063557) (lf 6375989319) (lf 3326245) (lf 16913318012))) (node (node (lf 13221568645) (lf 106114751766697) (lf 14967038159) (lf 3482023)) (node (lf 12147957907) (lf 106115557187741) (lf 139104127590573) (lf 138548935098396)) (node (lf 12819062927) (lf 6778691653) (lf 1139548160517701820) (lf 138550679928886)) (node (lf 127004935774343) (lf 663629) (lf 3522869) (lf 127004935774343))) (node (node (lf 10134610055) (lf 33538661834789) (lf 1153042465383121056) (lf 3539325)) (node (lf 47832446984199) (lf 1564735) (lf 1657385142991847472) (lf 15301640227)) (node (lf 1319069) (lf 1035941177349128326) (lf 3252619) (lf 15302418532)) (node (lf 10994736881380318609442) (lf 186922681647172) (lf 3547567) (lf 10994736881380318609442))) (node (node (lf 92919001325701) (lf 100617327796375) (lf 1044961022799544484) (lf 9664708624)) (node (lf 118209782145159) (lf 12819292335) (lf 1859763) (lf 1376323)) (node (lf 319523) (lf 1794243) (lf 3473689) (lf 16912449620)) (node (lf 15906250925) (lf 16711885015) (lf 3473749) (lf 15906250925)))) (node (node (node (lf 1335431) (lf 16040583343) (lf 14832853149) (lf 3342691)) (node (lf 82209907429036952849072140) (lf 68723570860085) (lf 1941739) (lf 11275567132)) (node (lf 51131384602653) (lf 1153027620096835744) (lf 16980599003) (lf 16644472884)) (node (lf 125906229436549) (lf 7449731087) (lf 3162411) (lf 16912449643))) (node (node (lf 1613957) (lf 1466419) (lf 14967087321) (lf 3506547)) (node (lf 12147957893) (lf 139100906021021) (lf 1957999) (lf 12080021539)) (node (lf 999903581619568782) (lf 55531042021381) (lf 1720444884831944766) (lf 12885590080)) (node (lf 6715398561535624495238) (lf 114912791199888) (lf 3473719) (lf 6715398561535624495238))) (node (node (lf 13355901063) (lf 1387141674136125476) (lf 8634112179769926238370) (lf 3441023)) (node (lf 10268893319) (lf 69823350956087) (lf 1007667) (lf 1925155)) (node (lf 12953329809) (lf 1477237857751449668) (lf 3416479) (lf 2031683)) (node (lf 1532079) (lf 52232641372183) (lf 3424585) (lf 1532079))) (node (node (lf 86321394720901) (lf 1107989974220161190) (lf 9076870068535266394278) (lf 11275534360)) (node (lf 153933775577110) (lf 35738356260897) (lf 16712130775) (lf 15302197348)) (node (lf 1368227) (lf 6241755205) (lf 3244315) (lf 14362173526)) (node (lf 8707709976289488437388) (lf 136354006220952) (lf 3408215) (lf 8707709976289488437388)))) (node (node (node (lf 873787397950718084) (lf 35737416622097) (lf 16980353181) (lf 3457381)) (node (lf 7674638256168252850316) (lf 68723839311925) (lf 1941613) (lf 10469531676)) (node (lf 10478164998020239958028) (lf 811075) (lf 1711436586065690716) (lf 12214362166)) (node (lf 1368103) (lf 16040730831) (lf 3309867) (lf 2031742))) (node (node (lf 2617319431) (lf 3959873587) (lf 14832836769) (lf 3187075)) (node (lf 98966516678788) (lf 106115557073053) (lf 131407143362735) (lf 12885426211)) (node (lf 18143888220177) (lf 5839118407) (lf 141304224751809) (lf 12885778496)) (node (lf 792726454291169416) (lf 5704933395) (lf 3211583) (lf 792726454291169416))) (node (node (lf 1677795335) (lf 1499191) (lf 57731139018789) (lf 11275468816)) (node (lf 118207768879239) (lf 11732417495893935570990) (lf 1666398938913718322) (lf 2031779)) (node (lf 10805813401) (lf 647245) (lf 3383707) (lf 1032259)) (node (lf 4094009381) (lf 1540282755446259734) (lf 3244363) (lf 4094009381))) (node (node (lf 112710479093893) (lf 9076653868811560468630) (lf 9076870067985174806694) (lf 10201096216)) (node (lf 14563877015) (lf 1441187619047702560) (lf 16577650871) (lf 2031784)) (node (lf 29140078338053) (lf 14832771277) (lf 3522845) (lf 15436906596)) (node (lf 4228243495) (lf 104576584825608357357961242) (lf 3359067) (lf 4228243495)))) (node (node (node (lf 4630814725) (lf 4362477585) (lf 1576312102422495310) (lf 3375473)) (node (lf 1237139) (lf 68723570810925) (lf 8389501005) (lf 125354795368476)) (node (lf 14832345229) (lf 1859779) (lf 1711436585126035516) (lf 125356540198966)) (node (lf 96218610196615) (lf 16040845519) (lf 3391797) (lf 96218610196615))) (node (node (lf 9597689991) (lf 12148170899) (lf 999920078052524192) (lf 3416479)) (node (lf 30238247673863) (lf 139100905971869) (lf 7449747505) (lf 688163)) (node (lf 1297054836503805968) (lf 127008023109831) (lf 3162371) (lf 688195)) (node (lf 1044931881915957384) (lf 14430134419) (lf 3408193) (lf 1044931881915957384))) (node (node (lf 84122371432583) (lf 1396146124410372118) (lf 13134568226422339960868) (lf 9664364560)) (node (lf 118209782145171) (lf 106115691372719) (lf 2023603) (lf 1335422)) (node (lf 12953329817) (lf 1794253) (lf 3522835) (lf 1884244)) (node (lf 7315234829) (lf 9076798002144061571222) (lf 3359055) (lf 7315234829))) (node (node (lf 113809185431687) (lf 12819341499) (lf 128108608659625) (lf 125354526933016)) (node (lf 1270046982634954770) (lf 141300197744829) (lf 136905708339416) (lf 105565196386356)) (node (lf 10773348923200854310916) (lf 8707854109071898083468) (lf 3326241) (lf 15301853284)) (node (lf 91277957943850287122137102) (lf 51133398294557) (lf 3342685) (lf 91277957943850287122137102))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b613684df04e9 0x14ba13ac23b04e1 0xecc1e9479b8a0a 0x1e7e266852e8f3b) (w 0x1884309c63f0c25 0x1e8e118824a8f43 0x172c3d2c64b0bd9 0x16a632585a88f4f)) (q (w 0x8c4077825d0ac2 0x1eae31f863c8f53 0x14fc2a0858102fd 0x6cc18247ad8006) (w 0x846108808a8367 0x1ebe26f84e708dd 0x15823d8c0c301dd 0x133c12e47b38f4a))) (q (q (w 0x154c32785b10a5e 0x1ed62f885f30aa2 0x9723dbc4d507a5 0xecc1e247b98462) (w 0x1ef632586488f77 0xf761ee84dd07c5 0x42a1f1c2950495 0x1cea3dfc2430482)) (q (w 0x3ea3e0c5350a76 0xb8c0e947c3829a 0x52c07d47c585ba 0x17b432585e08f8f) (w 0x1f260a987388bdb 0x155e2ab862b09ad 0x1752315c63f0b7d 0x17b41e347cb8c72)))) (q (q (q (w 0x1f3e31a85a08f9b 0x167a3e8c63f0bc5 0x141429547d38c56 0x1f5e31a85e48fab) (w 0x15ce08b83c90ae6 0x17a42a985a50499 0xf44266852a8fb3 0x1f76282852c8fb7)) (q (w 0x14143efc2cf0a5d 0x1f8e32585bc8fc3 0x74a2b6c6390ad9 0x8c412647e5844e) (w 0x1fa6325861e8fcf 0x176a2bac5530ae9 0x71c1ac85970c0a 0x1fb627784fc8fd7))) (q (q (w 0x13f23f7c1a304e5 0xe3c3ed47f189e2 0xad4292438f8716 0x71c2a685988fb7) (w 0x1fce0d1826c8b33 0x14923fac1a300a5 0x14440e947f7857e 0x1fee31f859e8ff3)) (q (w 0x1d4636b8751002d 0x1ff62f486070b49 0x1ffe11887d9078d 0x200630b86270bcd) (w 0x201622e8803878e 0x201e0d284f508e9 0x1922404c19d04d9 0x181c2f447e38fc6))))) (q (q (q (q (w 0x203617082709017 0x203e0b6816f0379 0xf72408c4970a51 0x13a413948138852) (w 0x13541e344e989ba 0x165e2cb81c6902b 0x14b43f4c7e90c91 0x1ad427b8272902f)) (q (w 0x190240cc16f02e2 0x18d432047cf8f9e 0x20763e7851a9037 0x18ea40fc6210991) (w 0xb3c12d48218b52 0x18ae315863c9047 0xdec256482585ee 0x20a62aa8646904f))) (q (q (w 0x17c2415c4d50495 0x20b632785f18c6a 0x173a417c4ed09fd 0x20a428c48318c6a) (w 0x18d42d648298b66 0x18cc2a245ad8c9e 0x12b2419c0030b26 0x20d6231846703d6)) (q (w 0x12b40f381eb0381 0xab415e81d2906f 0x20e631d8518855b 0x20ee2f1863f0b99) (w 0x20f6084841107f1 0x119241fc2cf05f5 0x8c412d4841894a 0x153c2f183c684b7)))) (q (q (q (w 0xabc16081d28bc7 0x4ac14082e8855f 0x15342a542e98262 0x119c0f388268a97) (w 0x15360c484650382 0x13aa413c4d108b1 0x181c2f948438482 0x74a422c5b10be7)) (q (w 0xb3c12d48478482 0x212e27684fa9093 0x1cca426c5050a35 0xc6c1a2484f864e) (w 0xc2e143830a868b 0xf42428c4990e3d 0x209428d48538766 0x92c3e982f6904b))) (q (q (w 0x18ae315851890ab 0x1462422c84504bd 0x15542b548578942 0xc3415b87c48ad7) (w 0xf2a42cc145061e 0xc9c1e1485b864e 0x217e3eb864090bb 0x125c19085170796)) (q (w 0xf12430c46508ce 0x19042f4851b099a 0x16842d285510aa6 0x151c2a280028aa7) (w 0x151e14387a28a8b 0x13542a885e50789 0x154c28d824b0c82 0x1686083812c8aa3)))))) (q (q (q (q (q (w 0x15422f2c3270e11 0xdc428b4863852e 0x6a4423827086e3 0x8ec12a486582de) (w 0x21a614184ea90cf 0x74a2d9c5550b65 0x41c091486b8342 0x15562aa85a690db)) (q (w 0x92a419c833038d 0x21be26785538aa6 0x71a431c863052e 0x217c1e245938b26) (w 0x1162439c51710e3 0x175c1ac48758996 0x21de15281d28baf 0xaee15d82ab03a5))) (q (q (w 0xd3a312c6270c49 0x158a43cc32708f6 0x174243dc59f0c7e 0x21f62b385d18c4e) (w 0x46609881190265 0xa12099c5c105f5 0x17432b487f820e 0x220e25384649103)) (q (w 0xa442c7d10ac5 0x167229fc5410a7e 0x1ecc1ea45418f4a 0x1ece1d980c30f62) (w 0x3ba443c84507a9 0x2e4444c3c5110a 0x223644283c49117 0x223e0b281690499)))) (q (q (q (w 0x1592448c1a50dc9 0x224e2e085658c6a 0x133c295489581de 0x226602d80f4912f) (w 0x209244dc4d507a9 0x25a412c505059e 0x133c28d489d80e2 0x153c2cf863d0496)) (q (w 0x167e44887148a9f 0x117a31ec3eb09fd 0x4c2448c6070c32 0xa842a9489f8732) (w 0x228624c85168aa7 0x228e250829f0a31 0x1f2e1ac87cb0c01 0x21da452c21f05f1))) (q (q (w 0xfb428048778562 0x22a61f684fe914f 0xf0a455c393087d 0x22b6193851f10be) (w 0x154a44ac89505f9 0x192c3084553880e 0x934269845a8c23 0x171c31a85a70c2a)) (q (w 0x146a2d3c6470c82 0xa8420387bb10be 0x22c640b84c4915f 0xc34184822510ed) (w 0x22d620387ba9167 0x1186291846104a9 0x9523f6c3e70fd9 0x79c29184e503c2))))) (q (q (q (q (w 0x22de1d4835283c3 0x192245cc4070789 0x113423946118c22 0x1fb2324c4ed08fa) (w 0x206c30a47ed8a76 0x219c13f82c49037 0xf6a162c02d0162 0xb443348bb884e)) (q (w 0xef421183da917b 0x23062828796917f 0x17b41e248c38a36 0xadc0e945ed8f3a) (w 0x213c1e348c5854e 0x101c438851a918f 0x952464c50510e3 0x232e0e5823d0326))) (q (q (w 0x9ca466c15d061d 0x12e2467c04f00a2 0x1e9c1a848d18736 0x234e226846e8f4f) (w 0x131a311c6350c45 0xb7c4624817902e 0x147246ac30d061e 0x128c1e488d790be)) (q (w 0x18d430a43c9865a 0x18d61a584c68c2b 0x1112400c80108b1 0x103c22048d98852) (w 0x126428c48db8846 0x126444885e891bb 0x185e31386168bd3 0x13fa448c02301f5)))) (q (q (q (w 0x173a46fc4ed08fa 0x80418645cf8c46 0x188e15888770f8a 0xc24187822b0f89) (w 0x894040821291c3 0xac443b86230f8a 0x2e4138421391c2 0xcd42394623858e)) (q (w 0x6a413748e3832e 0x239e16d81d291cb 0x23a63af83b30ed9 0x952475c02708cd) (w 0xea41aa48ed89ce 0x23c61bc844691df 0xc222a5c54b0005 0x9ca479c287058e))) (q (q (w 0x101c35448f5835a 0x23e6040813091ef 0x9ca47dc4070a35 0x23f611d8275040e) (w 0x23fe26c851103a6 0x1712480c4f504e9 0x82409845c58b8e 0x1322104c2e704da)) (q (w 0x14ec3f849038752 0x241e1d988c8920b 0xc32484c0a309d5 0x9ba485c1530f8a) (w 0x17a41e3490d809a 0xae415481d28bd3 0x17b61d985ec921f 0x9b2488c4af08ed))))))) (q (q (q (q (q (q (w 0xa74350491385c2 0xc9c3be49158f0e 0x8461d08210922f 0xd0a24ac4950a25) (w 0xc6c1a343438636 0x113e18f844e868f 0xcca1e0c31d0781 0x5bc0d743198632)) (q (w 0xcce24884b8835f 0x12b2255c48f0955 0x5b40c944ad891e 0x6460b681908327) (w 0x9d20cac16d0329 0x13c427d44b989e2 0x234624888d08a27 0x6620cdc1670335))) (q (q (w 0xc4c19e419982ce 0x5f60b2817c867b 0x5fa225c48b0895 0xaf40f0417f82ca) (w 0x219627a886483c3 0x232a247c48f106d 0x53c47041d183a2 0xf2620183c8906f)) (q (w 0x84a1c7c41d071d 0x5943d64213829e 0x15262a480028f5b 0x272001c5430005) (w 0x163c0e3409d8abe 0x157e2c881c68a87 0x7fa0e3c595038d 0x174c1ac41ff8b36)))) (q (q (q (w 0x16462ea83588b1f 0xd622cac5d906b1 0x17741ac459b8bb6 0xe462ef839086b3) (w 0x112a1fbc5f707ed 0x183c22545d38c16 0x1766304844a8bab 0x135a225c60d0895)) (q (w 0x18c426b45db8c5a 0x135e31784d68bbb 0xfda1c8c64b0721 0x18fc2ed43f78c96) (w 0x156e313855a8bb7 0x15da2b4c6070ad1 0x171c2ae45778b8e 0x2762e3809c8abb))) (q (q (w 0x150a0ffc5c703fd 0x18dc2c745438c6e 0xe31c80028b1f 0x16422afc6390abd) (w 0x18e42ec45918c72 0x160e31985828b8f 0x174a2c5c6330b15 0x18740e345d38c66)) (q (w 0x165630e8594838f 0x15f22b8c6050ae1 0x18142fe457d8c0a 0x152630285488bb3) (w 0x161a2cdc6050b35 0x16ec2bf45878b76 0xd861b080168aff 0x5a18ec31d002d))))) (q (q (q (q (w 0x1d3400b45bb8d76 0xc6e18d80168bbf 0x5a18fc31f002d 0xd9c00b435d86ba) (w 0x17de374801686cf 0x5a2fec747002d 0x1cb400b46058e82 0x18263aa80168c0f)) (q (w 0x5a305c759002d 0x1d2c00b460d8e32 0x187633c80168c1f 0x5a313c703002d) (w 0x1a6400b462d8cba 0x5600a8368802f 0xda2317c6bd06d1 0x441b4400b8016))) (q (q (w 0xda6369862e8023 0x16ea227c173089d 0x1b442ef45bb82c6 0xc7e0b9831e8bbf) (w 0x112a2eac16b0ba9 0x5ac2e3444b82d6 0x174e0b585d28b8f 0x17f22fbc6ad0bed)) (q (w 0x1b0430245fd8d92 0x181e35c86068c0b 0x182a304c6db0c11 0x1ad4306460b8dbe) (w 0x183e366860e8c1b 0x189a30ec66d0c39 0x195431646278d62 0x5e34680168c5b)))) (q (q (q (w 0x1532317c86504d9 0x32c303454d8906 0xa5c353463181aa 0x8cc4194633852a) (w 0x543a84637846a 0x18e63c6800b0022 0x32e06a80cb0ea1 0x18fe0d284f508e5)) (q (w 0x194c325c5b304b9 0x12ac0f685248cab 0x87c24c89028cbb 0x1a66193877e8cf3) (w 0x1e7232ec65d0a41 0x8ac47346bb8f6a 0x1af61878309044a 0x894368c2df0619))) (q (q (w 0x14b2369c6bd121e 0x13842818477095e 0x1ba601682548db7 0x74c0e8c1d1047a) (w 0xc3c18481e10406 0x1f4440a824a8e07 0x79c3fc47198ff6 0x1542396c5290a4a)) (q (w 0xad4381455190de 0xb40f581928e07 0x14a429284e504aa 0x8ac11281d28327) (w 0x1d1e05d85448e83 0x20f23a5c02f0165 0x1d36287842d077a 0x2ec3aac23904b9)))))) (q (q (q (q (q (w 0x8ec072880c8eb3 0xd523fcc72509ee 0x4430545cf8b9e 0x24a406c7930016) (w 0x1d1a40ac07d00e2 0x126422c4747817e 0xc4418b87450ea6 0x123428c878e9067)) (q (w 0x141446e483d890e 0x21be3b3875d10cb 0x9ec16c81c70b71 0xa44284851a85b3) (w 0x37407187508523 0x7cc0fa852c8b73 0x7d615a886683e7 0x232e24684890a55))) (q (q (w 0xbda470c4d308b1 0x21d428c48e7850e 0x240e05c83dc90eb 0x116248cc0e504ed) (w 0x14b248dc4870916 0x170417b491d8a1a 0x224c07a491f8aca 0x24863de852e9127)) (q (w 0x219a40dc81b08b1 0xbda491c175050e 0x54406462b8c56 0x83c43b47938f26) (w 0x53c41b82131166 0x5c40b682548427 0x1a3634682b3101b 0x20de2de85a904b9)))) (q (q (q (w 0x11cc236820b035d 0x4ce2b281329167 0xc72227c493089d 0x20404b4925877e) (w 0x239617388e4924f 0x11621cbc3970665 0xcf2494c3250946 0xcf61aa834f00ae)) (q (w 0x5f2495c19d04dd 0xa5c28c492d83b6 0x13bc1f584fc925f 0x4ac106808a9263) (w 0x14d427e408b825a 0xdf408f8078841b 0x25404c81e50052 0x126428288b0823f))) (q (q (w 0xfb4278820c83cb 0x22c627a88f486fb 0x173e1d485cf0cf1 0x11aa33cc49910e9) (w 0x244429848f5892e 0x24ce3d2879c9223 0xf841ef8399068d 0x3ea1f0c4ef077e)) (q (w 0x52602f8149019e 0x118a49ac33508d9 0x12e249bc47d089a 0x243611d84f1121a) (w 0x9bc04f804d0bed 0x11f427d493984e2 0x12c4295493b89da 0xcdc1c78390927b))))) (q (q (q (q (w 0xe3e3de87a50962 0xe460ac8741061d 0x44a3f4c7e90985 0x17447740fd81fa) (w 0x24ce4998560927f 0xf1a1a9c5cb06a5 0x250619385cb9002 0xf1a369c1610da5)) (q (w 0xfcc1e24827904e 0x30c1ea43f387e2 0x251622684ea9287 0xf1a4a3c53b0881) (w 0x250c2f787d10622 0xf1a4a4c313062a 0x92a188c311062a 0x109c455494b8ffa))) (q (q (w 0x25360e480789157 0x17d24a7c58302fd 0x155412549518c96 0x25562c4819892a7) (w 0xc224abc3ab0889 0x155430d495982a6 0x256e0a583088c37 0x25762ab859d0495)) (q (w 0xbda27cc4ed09f1 0x14ec280495f906e 0x1204373496187da 0x259623e84f892c7) (w 0x1b9a4b3c3fb087d 0x13c1ef49698906 0x13bc31e496b87b6 0x25b627784fe8c7b)))) (q (q (q (w 0x1e8622c87a10985 0x13f24b1c963105d 0x51c220496f89da 0x25ce03181be92e3) (w 0x1ee163807b0261 0xbda478c8f10a51 0x81c18649758272 0x113423349778372)) (q (w 0x1f6e29c87da92f3 0x215a4bdc94b078d 0xb3c12e48578536 0x30c4bfc23112fb) (w 0x87c1d484c69303 0x1d3c4b187489307 0x261624084fe92c7 0x1c5c1f389490e85))) (q (q (w 0x258c39f83ed0cee 0x2b434b47178e9e 0x1cfe44280f08d2f 0xf7a3a1c1a70379) (w 0x6940de4949877a 0x261e27884fe92c7 0x1d3c4b487170e9e 0x26261d1844292d3)) (q (w 0x25a63a783ed12d1 0xa5c14e86970e01 0x20cc30b864311ba 0x11e43ab872b0a0a) (w 0x1d1427e84ff0a76 0x1d4c1f684f112d2 0x1a5e3a7871706fa 0x97a3a2c1a504e5)))))))) (q (q (q (q (q (q (q (w 0x5430248338f6e 0x1d8e3b180110016 0xf741ef83411249 0x8f412a492589e6) (w 0x8843f249698312 0x11c427983448fcb 0xfc41ac498b88de 0x13d4421498d86e6)) (q (w 0xb4c16a87ea9087 0xc60188190931f 0x42a4c8c44d0c7d 0x9fc0e9410b8502) (w 0xa06292852103da 0x9b24c9c5b30bd5 0x840db499581a2 0x8c0db40218056))) (q (q (w 0x18dc125402b805a 0x42e085812a8c6f 0x164a4c8c47f1321 0x13b4365494f929e) (w 0x1b7428285dc932f 0x97c29a85b30db2 0x5ac0b481670186 0x27c2dd41678766)) (q (w 0x9bc0ce82ad117a 0x1b3c0b184b9121a 0x1b2a4ccc4f10476 0x3842dd499b8902) (w 0xab44cec8bd013e 0x267e0b186cf05ce 0x16ec22782831211 0x6040d181a503a6)))) (q (q (q (w 0x13c411d86cf02c6 0x13c44cf82730d56 0xb9c1568255117a 0x242611d81630d9e) (w 0x95448481890d55 0x1b3c0b182e7055a 0x266435549098476 0x2c42dd49099212)) (q (w 0x4e4345899981c2 0x27c4cc499f813e 0x247e48f80ee9333 0x1a2c14e899f0172) (w 0xb1c48486d91332 0x78c0db468b921a 0x26660f1802a921b 0x1b2a162c269058a))) (q (q (w 0xb14137899f834a 0x22f417584f10476 0x242404f868b0b76 0x120435542c58d56) (w 0x1a2e16f892a8b77 0x1adc355899d10ee 0x8ec3678163058a 0x267c139416389e2)) (q (w 0x1aac278823b02c6 0xb162dd86ca82c7 0x58c33584f11152 0x16ee193845c82c7) (w 0x16ea35bc0e70fdd 0x596363816b02ca 0x1b522ddc4f511c9 0x6a4469416382c6))))) (q (q (q (q (w 0x104c25585228d8f 0x1b3e4cb84fa8957 0x1fbe4cb899b09f5 0x1aaa422c84507a5) (w 0x14b23f7c6d50fde 0xc622d6c2cf0b5a 0x239601388d386f6 0x13bc1f382c509fd)) (q (w 0x1b7628286dc9213 0x22a433581670d7d 0xb1436786cb09da 0x242436181630d66) (w 0x59e36e855682c7 0x53406988911249 0xa961528968858b 0x1b52335c13701e9))) (q (q (w 0xe6c1a2416382c6 0x223c35746b388de 0x167444746cb82c6 0x5a40b381630d5e) (w 0x58e35f83b302d6 0x1b6436a85350fdd 0x105c292416382c6 0x5a61ca844682cf)) (q (w 0x21fa0b5c4f50d8d 0x25b436143958482 0x120c0b246af82c6 0x1aba0b2c6bf08f2) (w 0x5940b186c307ce 0x1b2c2d186170d56 0x104c47841638daa 0x19de34b867682cb)))) (q (q (q (w 0x174a225c3170895 0xc5c2ea45d3862e 0xc5e18b85c68bab 0x1ada2e3c4ed1289) (w 0x121c4c6469789ee 0xf8600683e08d57 0x1b4a357c22112ed 0x136436d46b78a72)) (q (w 0x173e23d85ce8d7f 0x11d21c7c41d071d 0xe3a238c47109b6 0x17542ab438f874a) (w 0xce406282590a96 0x1ef41e883d30f36 0x58c12b87170f4a 0x11d42f083c488eb))) (q (q (w 0x11d61d983270652 0x135c2cc84990ba9 0x96413d82d503ba 0x1e6c46585170a36) (w 0x1e943de864507a6 0x11d41e185e11016 0x93212cc1630766 0x1ff4128447582f6)) (q (w 0x143c20887f68d87 0x1b1e22784ea8823 0x1b2e2d487a51065 0x186e126861b08b9) (w 0x3ba367c3ef0881 0x2bc31846d39266 0x146c42f88b88c63 0xf4a36ac4cf09aa)))))) (q (q (q (q (q (w 0x1405b46d9817a 0x180421046db801a 0x126c22c46018b22 0x97a36ec4d1064a) (w 0xf0a11cc0c50472 0x1eac3e8840306e2 0x5a60b4844086e3 0x24f23f7c4170a4d)) (q (w 0x20dc17a47f7899a 0xf72419c2cf0462 0x14aa026c04d00a2 0x4aa41bc50b0836) (w 0x10743f5488f82a2 0xbd2465c1630836 0x92a478c6470b8a 0x58c29f49098466))) (q (q (w 0xe0b180028a7f 0x15122a5c1630a95 0x58c2a4454582c6 0x165e0b185968a93) (w 0x164a2ccc1630b31 0x58c2a1459382c6 0x157e0b1855e8a87 0x1faa0e3c163038d)) (q (w 0x58c16c47eb82c6 0x1d1e0b1874685b3 0x18da495c163131d 0x58c4a7463782c6) (w 0x24ce241898682c7 0x24f624084830eed 0x261c27f84ed0e41 0x1fac1928458928b)))) (q (q (q (w 0x2940558750864b 0x15242c68198929f 0x25de24089868b1b 0x11ba4c6c7af04e5) (w 0x263e22681a508fe 0x265e32985c505ed 0x14c24cdc5130e51 0xf9c106499d883a)) (q (w 0x268603180fa933f 0x32e05580cb0ea2 0x1b4a4d1c4ed0f11 0x152c1ac49a58186) (w 0x233646288cc934f 0xefc27b80df07bd 0x6fc01281b89353 0x22bc2678552804b))) (q (q (w 0x21ae0b7886a837f 0x26ae492834707b9 0x73e0e481cf0585 0x9b4138819d108d) (w 0xc8c4d3484789e2 0x1d1627a8744935b 0x26be27084e70509 0x26c611880c304b9)) (q (w 0x11924d9c4f5131d 0x14423649b588fe 0x26de249849108de 0x6624c4c989069d) (w 0x27c07d49b983f2 0x26f62b580f09377 0x92a250c4a10fd5 0xf42a24897912e))))) (q (q (q (q (w 0x1b2e06186ca937f 0xc6232803108c5 0xd124e0c5d30bb5 0x11b427f89c387ce) (w 0x1e342768481136e 0x1bd424983650922 0x124627483de86cb 0x7760eb81dd08b5)) (q (w 0xbd2014c0290245 0xd943c144938fa6 0x13a606983dc86cb 0xd1a37ac4df04a9) (w 0xecc2e5478380a2 0x5d4128478d864e 0x26de30b84588fa7 0x12744e2c49b0fd5))) (q (q (w 0x224e44982fc893b 0x1f843da87b70ca9 0x217232ac2cf0186 0x1ede28b87b590be) (w 0xd1a478c8f111b9 0xc9c1e349c78096 0x272e05d80ee9393 0x117622e892d08b1)) (q (w 0xf42496c3270e31 0x145a4e6c3830fee 0x152a4e7c50707e2 0x14624e8c0bd0182) (w 0xbd24e9c509051e 0x16224eac29b043a 0x66411b89d78abe 0xdb61b684c893b3)))) (q (q (q (w 0x276e1c28387069d 0x165a4eec9d70331 0xdc2165c2d10596 0x65c13049df8766) (w 0x278e013831893c3 0xe161c68385098d 0x279605880a90bf9 0x267247dc29d11f5)) (q (w 0xe243ea49e78596 0x102a4f4c41d07a2 0x27222fdc5950bf6 0xb405949eb8766) (w 0x142428c41f583ea 0x27b6167852c8a13 0xf1c1ea834901e1 0x71c2da43498766))) (q (q (w 0x5e412841c78546 0xa3428442a38526 0xca419b89a68a13 0xad429c830e8b6b) (w 0x23fe1b288fe93df 0x74a4f8c1ad08e5 0x9cc16d82df02de 0x130a4f9c36504e2)) (q (w 0xd621c1c3830712 0x14c429783890a16 0x27d625985308713 0x163a4fbc07d00a5) (w 0xdbc20585f9066e 0x17e62cd844a8b1f 0xff42eb49f9866e 0xce42da49fb8806))))))) (q (q (q (q (q (q (w 0x51c36745b58646 0x17ec1b9836c93fb 0x155a1b6c38507e2 0x5bc1374247848e) (w 0x3143aa437382e2 0x1d5625381908aaf 0x1f120e9c36503a5 0xd9431747c586ca)) (q (w 0x21661b288588c5f 0xaba2a6c3650a99 0xd9415d42af86ca 0x20d61b288348577) (w 0x231243bc36510ed 0xd9446a48c586ca 0x242e1b2890a91ab 0xab2487c365121d))) (q (q (w 0xd9400542ad86ca 0x1c0e1b287028017 0x1cb235ec3650d79 0xd943a0472d86ca) (w 0x461b280108e83 0x84a00ac3650029 0xd9435b421386ca 0xe461b283908d6f)) (q (w 0x1f92140c3650501 0xd9442347e586ca 0x23361b288cc908f 0x18221b2c36510d5) (w 0x2c313486b8192 0xb36166859693ff 0x1822500c92b0c01 0x444ff4a03802a)))) (q (q (q (w 0x1f9418249ff802a 0x542fb4a058f8a 0x14442554a078016 0x7843f2872d054a) (w 0x12ae15a89ef0442 0xc3c18482db0fc9 0x243c3f286d09413 0x4c2368ca090552)) (q (w 0x21e06780870216 0x175201cc03907a9 0x11fc4bc410b8b32 0x2c0088a029417) (w 0xa2414985969407 0x31c19c83d4941b 0x284624c845e941f 0x1802505c1891415))) (q (q (w 0x24a1f8c3f10806 0x3543f94a138102 0x285610e817e8fe7 0x74a1b6c2f306d9) (w 0x6244334a17820e 0xb9c17281d29433 0xf1c2da83d085cb 0x28760c088669437)) (q (w 0x14e0cf808500a5 0x14a250fc19904b5 0x2c430e41e983d2 0x4fa30ec6690152) (w 0x44503413f9306 0x7c14987ac8cd3 0xb6e16d81d2940f 0x1d12510c32f134d))))) (q (q (q (q (w 0x7dc0cc4a238476 0x152a11cc2390aae 0x11c0964a25941e 0x41c5024047825e) (w 0x28143e28046940b 0x12ae29c84aa808f 0x74a513c7d11391 0xb944044a29850a)) (q (w 0x1b42515c2bd055a 0x1f12516c53902a6 0x256c1878a2f844e 0xaa43f2890a92b7) (w 0xae64ad82a98572 0xb7c16d490b8a72 0xb7e40684aa85b7 0x4c24d6c3291359))) (q (q (w 0x26b41e34a31841e 0x28d6259852c9467 0x6da51bc2e51329 0x6f251cc2ad0406) (w 0x25e251dc1a708fe 0x23444c749798312 0x28b24c7c4f51322 0x28f639a87870d9a)) (q (w 0x922485c14d1215 0x16840e94a3f83b6 0x7cc17a45a185ca 0x290e25984c49483) (w 0xb5a522c5d50bb5 0x18322afc55f0b6e 0x75c0bf49a19342 0x96c4dc8530948f)))) (q (q (q (w 0x292620e89ac8a63 0x14ce12d89b90a65 0x23544dcc2211189 0x292e0aa8a099412) (w 0x22e420382a111ad 0x38406d875091af 0x293e0d2870a949b 0x1ace24086b308e5)) (q (w 0x38438783cd0e16 0x11ba528c70f09e2 0x1204529c47311a2 0x295e0d2860e94ab) (w 0x11ca52cc4810e15 0x120c27f4a5b919e 0x297e10788d094bb 0x298642e885f1141))) (q (q (w 0x298e0a2853b1411 0x17ea345c68b10ed 0xaec50e4a6586de 0x9b4533c2e705ca) (w 0x2c43a881a3149a 0x1bd2534c6d70152 0x28e2486c181121a 0x24341724a3984a6)) (q (w 0x18c3f981a304e6 0x34405780a70ea2 0x21c2486c6d70476 0x15ca438c505053a) (w 0x1ae202832d00d6 0x1ba415685bb0f09 0x1e5436b823b149a 0x28a22b9c3b310e2)))))) (q (q (q (q (q (w 0x28417288ff1012 0x1ba443380b30302 0x1b5c11d85731456 0x1a944388795121a) (w 0x173a2b9ca690766 0x1e5a2e7c32700ba 0x299c13745738ae6 0x13c411d82bb033a)) (q (w 0x5bc52a86cc921b 0x13c448681cd02e6 0xb9452b826e9453 0x60411d84f101c2) (w 0x28a4433880d1457 0x28a62b980a90162 0x12e4139816f14cd 0x15cc278823b1452))) (q (q (w 0x21c429a8a029453 0xd9c1ae836109fa 0x35405780f7002e 0x295e04f84f10766) (w 0x9a6134899905c9 0x1e1c1d988710d41 0x6740d282ad1333 0x2cc45e826904de)) (q (w 0x13c411d809f14ae 0x2ca52bca290ae6 0x295c009800901a2 0xdf45014a579452) (w 0xd9c1ae836110e2 0xecc05780a7002e 0x28c47f84ea86bb 0x28640598181089e)))) (q (q (q (w 0x266415688bd10ce 0x9cc0b781a306ba 0x8ec52b8a2311fa 0xd76514857309e2) (w 0xd9e04f80af0c15 0x27c1b382690165 0xd9c45e860a86cf 0x27c278823b04de)) (q (w 0xd9c0d2878886cf 0xd9e2b98a2906ba 0x27c00280d50165 0x15cc36f83668ae7) (w 0x1e221b3c35d1452 0xd761ae83671446 0xb6a1b3c0b11499 0x9b437a89998302))) (q (q (w 0x2a43a881a304e6 0x1ce415980b106ce 0x219a1b3c23b0dae 0x2c4054890d1456) (w 0x1a3634686b8921b 0x68c43389990c0d 0x12e447e82730576 0x2a4058868d121a)) (q (w 0x8ec086836709e2 0xa1c461436786ba 0x2864450877a8d1b 0x22e440586450d1a) (w 0x1e5c3ca8505080e 0x15cc3a880af03ea 0xecc39c86a5013e 0x21dc16d880883eb))))) (q (q (q (q (w 0x2843a842b18562 0x9b40e981a3050a 0x27cc16d84d91012 0xac437488670302) (w 0x8ec36b873903ea 0x9bc0d287348143 0x27c05988bd04d2 0x284278823b0c62)) (q (w 0x9a611d868a83eb 0x3dc27f84810c1d 0x15cc13488bd0166 0x28427881f5013e) (w 0xbfc07b84fc83eb 0x1ae41b9880d0166 0x13c40fa80130012 0x141439e41f58142))) (q (q (w 0x22e440586450a36 0xa1c156873b080e 0x21a40e942858766 0x181c0c0844f0146) (w 0xa1445e88671432 0x23f425c8a230d2a 0x13c413981a302de 0x27ca142c23b0142)) (q (w 0x5bc1428269143a 0x28427881f504e6 0x28611d835d06ce 0x6f20fac4e714a1) (w 0x2d40c1802314b2 0x7d413780d105ca 0x1c3c04f84f10d62 0x7d60508a4f0142)))) (q (q (q (w 0x18fa0b3c53502cd 0x9b424087af14be 0xa16278827309ce 0x7d4050870f0e16) (w 0x212a050c0a1149e 0x61444141f58902 0xbfe02e86648563 0xa7420387b51099)) (q (w 0xd9e2f185aa86bb 0x33c3a843738766 0x101c530444f8192 0x2012318c6a50ae7) (w 0x22b2345c25502ea 0x14f424c844107f6 0xbac28a83b3050e 0x15439f83c68d1b))) (q (q (w 0x1a3434546b9837a 0xdcc12e822f09a6 0xfbc06186550832 0xf3419380ad0d0a) (w 0x1c940a382cf0766 0xd74352468d8142 0x11da346c3b30d1a 0x69c37a81c9072e)) (q (w 0x5d42248047087e 0x116419a84190f0a 0x185c1ea879d08be 0xf1c2f085e70f4a) (w 0xecc1e683ef064e 0x5140548751015a 0xfec15980b10dae 0x1a14061849910e6))))))))) (q (q (q (q (q (q (q (q (w 0x1c9428283b3015a 0x18c434687390142 0x18e2318c3b30a0a 0x1ec2346c3ab075a) (w 0xecc1e38809910a 0x18c6318879690d3 0x1a1445c81391011 0xbe2404c6a50766)) (q (w 0x134c3454217842e 0x17ac2d9825d045e 0xafc1d98327078e 0x21de3ca8797059e) (w 0x24c01083ad00f1 0x20411181a10132 0xd92010c2ad057a 0x144435f82550302))) (q (q (w 0x12cc0cc407989ca 0x134c26582630a5a 0x1e4293849708b2 0x175c167858b0042) (w 0x276c19a87850c02 0x185c50783d50f3a 0x16cc3d287bd0ba2 0xf1c2f585e10bce)) (q (w 0x1a436b83b3064e 0x4e4332868506cb 0x1a9420283ff0276 0xfec3ca813510ee) (w 0x221621586388d7f 0x1074461c32d0bf5 0x1e5c4d288690836 0x23f608680ad0d0a)))) (q (q (q (w 0xbe41d985e30b7d 0x7f44c145e3859e 0xe3c312808f0fd6 0x17ac2f085e70aba) (w 0xa641458111078e 0xecc1d4821f0bc6 0x1992047c3ff080a 0x1014193808f06ca)) (q (w 0x5343cb86a507fe 0x26fc130411187f6 0x175c2d482cf0aae 0xe1c19785610c02) (w 0x1ecc4d2886901de 0x10141ff81110d0a 0x1e5435f88fd0d4a 0x88c24281c08223))) (q (q (w 0x86156802104a6 0x88c396843305d1 0xeb44a682e883fb 0x7f404c80930862) (w 0x2bc3a8807d0042 0x1b5c03487c3014e 0x1e5a010c14d015a 0x84332813b011e)) (q (w 0x1a1405686a5064e 0xfec08880b90186 0x1e5422887250e2e 0x2bc227408f85d6) (w 0x2712088c4510042 0xa64145841b0966 0xbe43ce89830992 0x17143d2838f0c4a))))) (q (q (q (q (w 0xea42f585e10bce 0x87c09d83b310ba 0x1e5c33281fd859e 0x1c5c05681110d4a) (w 0x1e5a088c2eb0e4a 0x7f43cb4253859e 0xeac041811e83fb 0x18e40fe866500d2)) (q (w 0x105c20684130d4a 0x53439287170222 0x2bc04387508223 0x1e4293411f814e) (w 0xa1c24b83350f0a 0xea417c84c9069e 0x1994167813b043e 0xbac39280210f2e))) (q (q (w 0x47a010c0ad0d4a 0x103420986390856 0x44405c80ad0042 0x17143de85d10c4a) (w 0x21742f585e10bce 0x11441d9814d064e 0x2222010c08f0f2a 0x1e634286a50272)) (q (w 0x8434280c310ee 0x8639283b3011e 0x23e3428287123d 0x1ce436b87c90955) (w 0x1e7451385ee8223 0x1e54010811083fb 0x98a010c0a10c62 0x27e40cc85db0b56)))) (q (q (q (w 0x17ba131ca0f07aa 0x14142c582631382 0x101c05686a484c7 0x195420c89fc86cb) (w 0x14541e687970a7a 0x1c94218c68505d6 0x15762f983488957 0x16ac2d887d10ad2)) (q (w 0x1a941b284aa8bc7 0x1e121b2c3fb080e 0x12ae3a880631476 0x21c218bc31712a9) (w 0x2bc25546318766 0x1dec0c484ab814e 0x202409084308d7f 0x127c30041218e4a))) (q (q (w 0x146c28f83850a0e 0x191416782f105de 0x179c405825d0c4a 0x17b41e288890bc6) (w 0x1a140908255045e 0x1c5c1d983650d7e 0x4863bd81890e4a 0xbc606184ab0d09)) (q (w 0x1dec0c487250242 0x26d2090c0210142 0xa1c24b878511da 0x1a9420388c910e6) (w 0xecc3cb8505015a 0x86c40b43658312 0x141413183a90966 0x98e03088148437)))))) (q (q (q (q (q (w 0xd4e1c7833706a5 0x100c1fe821b13f5 0x11fc3c2421b8766 0x1741a9821b10c2) (w 0x1f1413186650752 0x2a41178751058e 0x95405883050a0a 0x574159879711da)) (q (w 0x1dec15287e50312 0x8fc3a5421b8dae 0xa1c476825508d2 0x2304439851b092e) (w 0x101c45c880b0c8a 0x6241d9821b0d4a 0x1c5c1b286850ef6 0x843bd80a10e4a))) (q (q (w 0x1c9417881210e72 0x843bd81890142 0xb3c2f1825c8243 0x1e5c34287db0e72) (w 0x954056822f09ca 0x95210dc417057e 0x23e047825d045e 0x180c04782cf0841)) (q (w 0xe1c20283ff0b2a 0x1ecc03c85e3134a 0x1a1435283b30272 0xac10381d2811f) (w 0x8fc29180b3094e 0x1f9412a830709ca 0x1ce415a82a50a72 0x1c5c10d86bf011e)))) (q (q (q (w 0x1dec0c486d70e4a 0x227c1a1408f8f2a 0x67c04280531472 0x80c0984053855a) (w 0x67c04281b70167 0x1494253843303a6 0x47c31c419f8a4e 0x67c2068413085e)) (q (w 0x14c4b4825509ca 0x1d440318a3b0f86 0x29c36b814d015e 0x74a029c189015a) (w 0x2e4029411f9106 0x23c0618685079a 0x843bd81210f2a 0x47a010c0a10e4a))) (q (q (w 0x804156896911da 0x146a029c1bd0382 0x33c3e1408f8f6a 0x2bc00b811f80c6) (w 0xecc2828573014e 0x132c4db401787da 0x126442e8a610bce 0xc9c00b86a9080e)) (q (w 0x47c30440178766 0x2b400b80a7015e 0xc9c2f4401787da 0x820cfc3b30243) (w 0x18c3054017802e 0x19c03186088403 0x8fe08f85fc8437 0x119c152c8d308c9))))) (q (q (q (q (w 0x8fc24188a909b6 0x5c05380af07da 0x29c11f42f18042 0xbc40c4818707da) (w 0x83200bc0170042 0x47c307418787da 0x2bc1f6818709da 0x1d0c3bb411f814e)) (q (w 0x12bc237423f927a 0x47c00b42f18a5a 0x203c02940178042 0x238412e40538312) (w 0xf1c2f383730c2e 0x126416780c3023f 0x1e1c39a8681064e 0x14ec39083078766))) (q (q (w 0x1742e888ee86a7 0xf1c33183658bce 0x1b3434083270426 0xd4c39083070766) (w 0x1ddc00b80210142 0x68411181b8860f 0x29540d3860c86a7 0xaec47680b10152)) (q (w 0xd7432d869306a6 0x1c9c33987150b9e 0x1204425853b0d6a 0x10860cb81bc870b) (w 0x30c078826100aa 0x24d41a84431859e 0x5f4296801b095e 0x160c0eb84491256)))) (q (q (q (w 0x237422c840307fa 0x126450888a113f6 0x1f02234c3270a0a 0xe3c23486870862) (w 0x1ef42e886170c8a 0x179c40585b30ad6 0xc9c1e385eb0bc2 0x5c05087170766)) (q (w 0xe1401084811096 0xc1c00b80a10766 0x81423843858042 0x9540dc80450576) (w 0x27941178197047e 0x178c34f825d04c2 0x1ccc06182cf10e2 0x1c7c3be86c90cfe))) (q (q (w 0x1204425853b070a 0x8405083b3060e 0x23dc456423f802e 0xc1e36f82870576) (w 0x65c1e3899304bd 0xc1c12a86b9045e 0x12642e7866706a6 0x1e6434c873d0186)) (q (w 0x1204425853b0d12 0x1dfc1d987290f12 0x5c01080a1047e 0x179c30b8678847f) (w 0xc9c1e3880b0c8a 0x13b43c383078766 0x8411f86f5050e 0x8411f84ed0eee))))))) (q (q (q (q (q (q (w 0x2144401845e847f 0xd4e19383b30e4e 0x192a0f9c1f31485 0xf1c40285eb09a6) (w 0x212c3e08799059e 0x1a1c06187870902 0xecc1938353033e 0x5d400b80210142)) (q (w 0x16ac12e419f847e 0x16c259858c847f 0x1ef40788a0f0a5a 0x17ac2f0856b0f4a) (w 0x26f42fa43538186 0x26b44a18057070b 0x1d641a983c70b6a 0x178c20e841b04c2))) (q (q (w 0x14ec39982cf0caa 0xecc49e87771096 0x19fc3bf85050186 0x1c5c0cf871f0efa) (w 0x67e00b80210142 0x14d4218c1f50e41 0x12ae240894488d3 0xb7a283c13910d1)) (q (w 0xb7e39a82b502a6 0x97413084cf06a5 0x16cc06182cf0eb2 0x1e2416f83538bd6) (w 0xc9c1d98681078e 0x28438b853503ea 0x261216fc0170042 0xb7c234451f89da)))) (q (q (q (w 0xb7e0cf80210142 0xb7c29a81f50eed 0x11920cfc021033e 0x11344bc854d11ca) (w 0x234a16fc1890906 0xbe2338465005e 0x106c4d680330c1d 0xf1c05880a9083a)) (q (w 0x1a8432a85e30eb2 0x30c46482cf06a6 0x1c843c387890e6a 0x14ec34087170766) (w 0x136c47684fb050e 0xb7c0c48483005e 0x136e26d802e88d3 0x136c27d853508d1))) (q (q (w 0x2840cf84830312 0x98a00bc0170042 0x127c25040218452 0x5d40318742833f) (w 0x2ac05285e90c4e 0x1bfc389835d0d22 0xecc385848112c2 0x19c42f287090e1e)) (q (w 0xdcc1304263802e 0x10821aec0c3059e 0x105400a437382ea 0xb3c08f4421881e) (w 0x7d429d84990dfe 0x98c06187130e16 0x1c242f280a10dfa 0xecc00b870f0e22))))) (q (q (q (q (w 0xfb446f870a823f 0x5c387811f0ce2 0x13c0258a3084c7 0x192452a86b308de) (w 0x51c38584ed089a 0x141c1ae8691032e 0x195420c8483079a 0x1c3c38980a10dfa)) (q (w 0xccc236435d802e 0x13b435983450342 0x26b42f1823888d3 0x20d41ad84690066) (w 0x175c2c5870b089a 0x106c1ae83210646 0x1c5c1e68655083a 0x98c06184830e22))) (q (q (w 0x1c3c38980a10dfa 0x1c2a050c017023e 0x1bfc29d811f83ea 0x28600b870f0142) (w 0x47a11cc8010785 0x1c3c050811f8a6a 0x6c39f4017802e 0x7e429640a1878e)) (q (w 0x98e084863883f3 0x17410f813301e5 0x283c19c87a681e7 0xd7601b858c8267) (w 0x3ca1e1c3191069 0x105c4b840f3827a 0x127e1f6890488d3 0x13ea250c15d1411)))) (q (q (q (w 0x1536241818909b6 0x1f1211cc3270471 0xaa42918309094e 0xd9c12e452382a6) (w 0x1ffa1b3c231059e 0x15ce4fd854502f6 0xcdc3f0882d10a5 0x31c2b98595883a)) (q (w 0xecc1b34573818a 0xc9c1d9857286cf 0x17a61688a408ae7 0x944151817b0c6e) (w 0x16fc32685eb0aaa 0xf1a301c3c70e32 0x2374305c6410fae 0x172a313c3b3064e))) (q (q (w 0xc9c313864b8996 0xe0c1f846798766 0x1e9431283d50f3a 0xfc6125859d0b46) (w 0x1a4632087d713d5 0xf543ce83830c01 0x18ec32187a50c4a 0x133c1f846998766)) (q (w 0xa5c1d98699125e 0x5c43183fd0806 0xd6425a84c487e3 0x5e431b89d10432) (w 0x169c2aa862502f6 0x12d606086470c86 0x290a262c2eb0a79 0xcec1e845a78432)))))) (q (q (q (q (q (w 0x169c31b88cb0fd6 0x189a19dc24b0466 0x1ad600b8627852e 0x132c35cc4991281) (w 0x3c235ac3b30d6a 0x158c06086bf80ae 0xecc193892d0c06 0x1a2425a86988dbf)) (q (w 0xa8c1fe832f0676 0xc4443983c9078e 0x15543d287d70c4a 0x191c31d86410c86) (w 0x126414b83b311ba 0x25dc3c34311802e 0x163219dc3ed0e4e 0xbd401d81f1065e))) (q (q (w 0x208c12e8557078e 0x1fec2d4880b0b7e 0xb3c125859d0b4a 0x1d4c1d9833b0462) (w 0x245c1e3403b8f32 0x7c612585a51016 0x86a01dc03b002d 0x55c1f680fb014a)) (q (w 0x86c067886a8437 0xec10dc6330156 0x1d4c36f403b802e 0x7c219dc0170f32) (w 0x5c1d9833b099e 0x131435a803b0d0e 0x694257847083e3 0xcd417787870a5a)))) (q (q (q (w 0xcee1d983d501de 0xcea142c1a50509 0x12042b587a50f7a 0xf1c3c385eb0bc2) (w 0x178219dc3b3122e 0x91e1e38805048e 0x114c2a285a70b25 0x1554312824d08ea)) (q (w 0x3042f585e709a6 0xcec1e38247017a 0x1e643a983b3122e 0x131435a803b0d0e) (w 0x5c0f882890526 0x86425986348677 0x18943f580f107aa 0x126c2b587a5071e))) (q (q (w 0x172c2f585e10bce 0x1d4c1d98917078e 0x142c265803b0d0e 0x27441ac43c98f32) (w 0x5ec24d838f08e3 0xf1c30d85cb0bc2 0xf243a983b3122e 0xcec26784cb0a16)) (q (w 0x1e640f882930512 0x131435a803b0d0e 0xdb41e241f1802e 0x1fec3e886250f46) (w 0x1aec2d585af0272 0xb3c06189b10f52 0xec34381f10e4e 0x1e643a980170766))))) (q (q (q (q (w 0x17f201dc4c50d6a 0x34405287c300c6 0x21c434f83ed0156 0x78c09141f18766) (w 0x9bc172812500ea 0x17f4359802509ce 0x69414280db01c2 0x1ddc49e84f10d92)) (q (w 0x218c1fd8075879a 0x1dfc438869f028e 0x24ba092c3b3002e 0x14b417a833b8976) (w 0x15543de85bf0c8e 0xb3c125859d0ff6 0x49438f836d8462 0x1dfc2828017052e))) (q (q (w 0xf262f189b0824b 0x17f616784b58186 0x131401d81250ef9 0x24bc19088f48077) (w 0x49614b87ab0e32 0x17d42f785550fa6 0x17e42ed461b852e 0x16ac191841d0836)) (q (w 0xecc12e83670d76 0xd9e16785050462 0xf543ce83370c01 0x100c1fe859d0f4a) (w 0x17e61d985510496 0xf1c42683fd1359 0x16544a985eb0c8e 0xecc1b380c7018a)))) (q (q (q (w 0xd22300c231052e 0x16943d285691016 0x18d63d186338b3a 0x1134321c1a50d65) (w 0x8d44ae469989e2 0xd6430780190a96 0x27e406d80e11322 0xf5419a83370672)) (q (w 0x141414b84510c36 0xff420183b30172 0x1cb600b848310c6 0xc4e189861b07a9) (w 0x120c00b83b30e5a 0x1832396c5050172 0x183606780c90156 0x5d439fc44d005d))) (q (q (w 0x18cc12887210e87 0x22bc349860d0ce6 0xd9c05c82970906 0x5c282872d0e2e) (w 0x1e22306c0b908a2 0x9440ba8465089a 0x120c1f88633092e 0x1a621f8c017052e)) (q (w 0x1a22396c991009e 0x120c4c383ed07e2 0x17e21f8c7570172 0x1d5c1f887290462) (w 0x2e400b82970c1a 0xf1c42f892e87e3 0x119c2328321092e 0x18362b180f08bf3)))))))) (q (q (q (q (q (q (q (w 0x1d2e00f801b0e32 0x269a3a9c2850d01 0xce411a874b8e96 0xf541258251066e) (w 0x186c319840307fa 0x120c1d9875310c6 0xc4c2828017052e 0x141424180170766)) (q (w 0x3b44d683548627 0xbd417b841d097e 0x9c4163879b0a5a 0x16fc2e6864d09ce) (w 0x14141d981250bf2 0x2f414b855107fa 0xb9442341258182 0x120c092816d030a))) (q (q (w 0x4963a9801709e2 0xc4c09282850e91 0x4941428788824b 0x496241898707da) (w 0x55c05280ab1341 0x1c5c30088af0d26 0x114400b83ed0a0a 0x5d422685f882db)) (q (w 0xecc31982510e42 0x28ca189c505052e 0x16742d2838f1016 0x11342fc817504a2) (w 0xc4c05e80c10e42 0x1804339886307fa 0x5c14b84510766 0xdb2189c5050e2e)))) (q (q (q (w 0xc4a19bc505052e 0x3ea0b6c48302da 0x55c05580a50402 0x30c31a420187da) (w 0x1aa4100868906db 0x5b439482310aa6 0x5c14b83f1024a 0x1e1a092c4c50076)) (q (w 0x5b61e680e10d32 0x33c06480ab0c11 0x8042f186868403 0x16ac3fd83e30d4e) (w 0x1c9c11882cf04ba 0x1e6400b80b902da 0xfb446f878682db 0xfc614287868403))) (q (q (w 0x17f4393416d82da 0x1e64100868702da 0xec00b84c5024a 0x4960d287848077) (w 0x176c12484530a31 0x23a0b6c7fb0f56 0x233c18d408f8ae6 0x4cc01b88868403)) (q (w 0x18cc12541338672 0xce60cb825e8493 0x22bc30380a50d29 0x5343e1889100c6) (w 0x22bc05586a488a7 0x1e5c2278505002e 0x131615088c8897f 0x11e1138303008d))))) (q (q (q (q (w 0x5d423f81210ef5 0x69c02381b712e6 0x18c3e384330f0a 0x1a9405580a50ea2) (w 0x1e5c28284bf115e 0xecc36b873902be 0x131434a4047802e 0x33c06486070156)) (q (w 0x11c1d9853b0e7a 0x114a064c0170076 0x14ec1f6873d0a0a 0x5c01d80470192) (w 0xac12087e4808f 0x1e1427a81a504de 0x3261708a4d0dae 0x11fc12f83730fcd))) (q (q (w 0x8c43bd85e30c66 0x3a400280b4819f 0x29142b140e9813e 0xb5414f80f10b32) (w 0x91406480e88243 0x26c2064c017079a 0x32439c43738b66 0x1cd2064c0470076)) (q (w 0x12642e544bf8902 0x1acc399884f0892 0x13c439a859f0d32 0xecc1e6825701c2) (w 0xe3c49589b08aa3 0x178420183fd0b66 0x21cc2b9c29f0bd6 0x114424c8307118e)))) (q (q (q (w 0x167e282872b0766 0x9141e6855101d1 0x3a629d803b002e 0x154620183fd0fd5) (w 0x32602380e90191 0xc1c4398573078d 0x14141d98499064e 0x1542ed860c81d3)) (q (w 0x5d42cc81bb0baa 0xb4c16a8197053e 0x26c412f87a30fce 0x1dec2f1863308fe) (w 0x1d3c1d9878501d2 0xc1e00b82310a0a 0x262a2b9c1251225 0x6cc215803f0666))) (q (q (w 0x33c23f812d0252 0x1e143bd8a05135e 0x1f9411083030602 0x30c18380e9044e) (w 0x1a940ae85730e4a 0x1b5c3a78017115e 0x28201fc7970a0a 0x150c2c0817f003e)) (q (w 0x1ce401f8684803f 0x14ec1428734807f 0x6ce0ba802e8143 0x18cc39a87430fcd) (w 0x1cf42cf84bf0e66 0x30c00b803b0a76 0x14ec33a80a10e2a 0x11c064803b007e)))))) (q (q (q (q (q (w 0xfc3e08794807f 0x7dc16c403b8076 0x11e2be8596807f 0x1e12050c5050c4d) (w 0x1fcc17380c9931e 0x1dec05580a50ea2 0x141445786a50142 0x16aa050c0170f2a)) (q (w 0xecc1b3825d02da 0xb3c1188505052e 0xecc047860082db 0x1c940b68505052e) (w 0x5c3ca874f0142 0x23e39c86850f2e 0x4f402e821f1125 0x18e41d686650143))) (q (q (w 0x111c2208169084a 0x9da0b6c0eb07de 0xb660d2898f05ce 0x1a94181c14702d9) (w 0xf3443183fb080e 0x23c3ca82970076 0x1a92047c0170e72 0x141436b88af10b2)) (q (w 0x1a94153895a86cf 0x14141b388af0fca 0x1a143cb815f0dae 0x5c01d8795011e) (w 0x97402e812086cf 0x178c13c86650f46 0x3a43f2822d0c66 0x1b5c3a783b3060e)))) (q (q (q (w 0x30c00b82310a0a 0x131435284a10e4a 0x5c36b83b30f2e 0xd9c04787950076) (w 0x4860688724811f 0x9e607084f10c85 0xdb2183c1f50e69 0xb3c1e44367852e)) (q (w 0x12863fd83e28793 0x1dfa2a1c4830a25 0x7c635a867f03e2 0x14141f680d108a5) (w 0x5c0f8873d0cea 0x114e240850083e3 0xec047854303e1 0x15ce35c893c83e3))) (q (q (w 0xfb428086b51279 0x19ca2fcc08f0076 0x5c2fc8689066e 0xfb425f85008bf3) (w 0xec0f885f90cea 0xfb43f841f1811e 0x8c410d897a897f 0x120c48b84bf0e4e)) (q (w 0x1cec34383ed0a02 0xec00b83b303e2 0x192c18841f1811e 0x86e1d98499064e) (w 0x86c34f814700e9 0x3ac43181bf07f6 0xec0478543002e 0x23c01d830703e2))))) (q (q (q (q (w 0x120c189872880eb 0x3ac047836d0e3e 0x86e35a8017052e 0x86c38a859f0e79) (w 0xc1e00b807503e2 0x26c412f81f7003d 0x178c147829f0fce 0x30c183836d0c66)) (q (w 0x1d410d87150462 0x7e00b81f10766 0xecc4bd84cf0dbd 0x7c60fa878680eb) (w 0x21a42f582ef06e5 0xecc193836d078e 0xec00f81f08437 0x120c27d401f811e))) (q (q (w 0x97c14f803e860f 0xec0f8808e807f 0x256c4dc88588623 0xecc28288d70d42) (w 0x57c24c87890d9a 0xec00b81f50d02 0x1a82189c08f003e 0xdce0fa86cd14c6)) (q (w 0x1e2225fc1f50d41 0x235c1b9872101d2 0x15cc3a484990996 0xec00f83130766) (w 0x3a60478481002e 0xa9e15382dd0611 0x1abc012c0250329 0x233418681c9040e)))) (q (q (q (w 0x9140ae82a70fca 0x65426284be832b 0xfc3d141958766 0x16cc11880c31362) (w 0xf1c39485eb0aaa 0x1aca01fc0170766 0x5cc366820789da 0xfc0ca800f02de)) (q (w 0xf3419380e90a26 0x23c00f82eb0076 0xfe00b831308a2 0x24f40fa89610d01) (w 0xec047801f007e 0x298c262869e81d3 0x25620cac6c90766 0xdb412e8287058e))) (q (q (w 0xa9e11880c30bc6 0x1c820cac1950e3e 0x6542a181f5054e 0xfc047801f0076) (w 0x1e2200fc01701d2 0xec00f803f83ea 0x6da00fc311011e 0x32c0f381eb01f2)) (q (w 0x149a01dc2c10fde 0xac21a81e703c6 0x90c01d80b71122 0x53451b874509ca) (w 0x12140d286d701a2 0x7c2288017048a 0x1ebc468863e8077 0x28dc3a281c909ce))))))) (q (q (q (q (q (q (w 0x1b5c06881250f0a 0xbea01dc6850076 0x8642598579027e 0x155c507858d0a7e) (w 0x16cc3d286251092 0x17842f382950b8a 0xf1c4bd817b0bd6 0x8c419383b30ffe)) (q (w 0x1e5c39c808f859e 0x1d3c00f80170a72 0x32201dc03b0e4a 0x83c13640cb8412) (w 0x1e140d289b3131e 0x4fe34280d101d3 0x17443d6801b06a1 0xf1c4bd85e70526))) (q (q (w 0x155a0cac2310ffe 0xcc4d6859d0b52 0x5d43a887ff049a 0xecc055802f014a) (w 0x2892153c2310e9e 0x16a43d283590aae 0x25ec2ce83290646 0xa9c352829507c6)) (q (w 0x1d3c1d9841d0836 0x14c2153c2cf0462 0xc2d487bd0b12 0x1ffc12683290b3a) (w 0x6cc160c2cf0462 0xa9c35d80c7018a 0xecc3c2844d08fe 0x1ce4167877b0e9e)))) (q (q (q (w 0x1a1400b801f0a72 0xec3bd813f0e4a 0x12842d5403b8f2e 0xf1419185fa827f) (w 0xecc153c7d1078e 0x106c20e801f0a2a 0xf3c4d681948623 0x17bc12e8557141e)) (q (w 0x107420d83110b56 0xb3c00b82310766 0x934149817e832b 0x230c1e2417f8496) (w 0x1fec3e883e3078e 0xc4e1968a208623 0xf1c1e2858f07a9 0x1fec3e885f307c6))) (q (q (w 0xecc12e85ab0b62 0x25443ce43738462 0x121629c8738886b 0x132426384b30939) (w 0x21e41e780ef05e6 0x105c0a3843f0746 0x1a942b585d10c4a 0xa5414485eb0bce)) (q (w 0xfbc1938075078e 0x3ac3a783b3079a 0x5c01d84850832 0x7c3cb841b083a) (w 0x133c1238602893b 0x8d4189824789a6 0x164c24d85a68943 0x11d42a5854506b2))))) (q (q (q (q (w 0x17ac14982890aaa 0xc4e18983c712f6 0x158c2f7803901e1 0x26443c240398182) (w 0xf5425fc3350937 0x131415385ee898b 0x14541d981950e4a 0x106c20e84850e9e)) (q (w 0x12743bd801f0f2e 0x8d4202874a832b 0xa541f1807904a2 0x654075874f021a) (w 0xec24283b30c66 0x1e5c20d841d002e 0x15241654195803e 0x92c503824c854f))) (q (q (w 0xe9c02d84708a63 0x179c2e8834f06a2 0x2f41d989ad078e 0xb6627a82d888e3) (w 0x1d3c0ca83cf08e1 0x1e5c20d841d0076 0x94450a8894832b 0xd6414a81390b0e)) (q (w 0xf1c1e2836f14ca 0x30401c86330fa2 0x106c24e81950002 0x14541d98797083a) (w 0xec00f84850e9e 0x17644f34001802e 0x656532840b0962 0xc4a0fec3b303f9)))) (q (q (q (w 0xc4e25083110c42 0xb2c2df821d05f9 0x4e41f188550ff6 0x15242ff840b052a) (w 0xf1c1e2832f13a2 0x102e06080bd0766 0x27344ce82ed098d 0x1e943de86250496)) (q (w 0x17ac2f085e70aaa 0xc4c25883570816 0x14540fe80bd0182 0xbb61d98017003e) (w 0xe2c0cd821903fd 0xa8c1e885970596 0x15242aa85f10b12 0xcbc329864f0006))) (q (q (w 0x133c11982470a56 0xecc18984b105da 0x30c00b801f0a2a 0x66e0fe80c1017a) (w 0xa8c23a82a70a5d 0x17ac2f085550f7a 0x142c06080bd13d6 0x7fc193824683ff)) (q (w 0xecc0fe80c10336 0xa4c44b419b802e 0xdbc53281950962 0x4e43e88651078e) (w 0x1b4c31985ef0be6 0x6561d9879d0bda 0x17843d284bf07a1 0x5c1d98531078e)))))) (q (q (q (q (w 0x14e439c819b0ef6 0x1d3c000801f0f2e 0x30c39280c1017a 0x202c50d41ff8076) (w 0xecc2ce85a50f4a 0xb643c242938e9e 0x1c9414981ff045e 0x65405c80c3017a)) (q (w 0x66c3bd80170a2a 0x7c3cb85390e72 0x6563a7803b0002 0x12bc3c289b30e49) (w 0x7fe28588370fbe 0x30c19a849b0e49 0x1f442f8834907a2 0x194c326864f0ad6))) (q (q (w 0x66c3bd819503fe 0xecc29c87970e72 0x401d874f003e 0x8a4108812a8003) (w 0xac23b86db0f7e 0xcd420b840d016e 0x139c12183d50502 0x1e9451b899509ca)) (q (w 0x178427a81a50e8a 0xc9c10483c70f0a 0x1b5c12283b301a2 0x5c00f80010832) (w 0x134c127402b829a 0xac342403b900a 0xb3c188823e8057 0x8c41d9841d0836)))) (q (q (q (w 0x5c01587250f2e 0xae3a7801f0a2a 0x1b5c05bc90b0e71 0x8a451b41958d0a) (w 0x85417c813b0cca 0xa5401d8175036e 0xb1c22184170d4a 0xd4413683a300aa)) (q (w 0x15542e88125069e 0xf1c2f585e70b8a 0x106436b83b3064e 0x1a140ca83cf0172) (w 0x1a9420b89888077 0x25ec2f382950ba2 0x8c419381ff878e 0xf3c0a6803b0e4a))) (q (q (w 0x5c1d981950056 0x10643428001003e 0x244201dc1fd0057 0xb1c27a874509ce) (w 0x49419a826d0f0a 0x17843d287bd07a2 0x1e5c1d98327078e 0x132c29941258172)) (q (w 0x14a42c484970b96 0xa1c2d987bd0006 0x25ec2f585e102f6 0xb3c11883c70ffe) (w 0x5ee3a78417064e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,77682634256467102534393941),(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,6235476935654773530676),(15,9297920179767735935061),(16,6383334645811997974663),(18,574473093641755076055350427813),(20,8117414157133615939717),(21,5030456037479264321142633945276440),(23,127558718603428),(24,71335183677961894102401192),(28,1873545279245066247),(29,5030456037479264321138235764047894),(31,140754199847038),(35,1301598570319036460),(38,999917878961823879),(41,9335097462316812542088),(53,250089580634926464646756147217),(58,172881056715519686802547366283599816335385),(60,614065413200738163195948572694),(61,999887088273317903),(67,549711271537550547573542109319),(69,67102983767830900373586054),(71,21103604053774504464539227154106720280),(78,15975249690491451785235),(80,35738154639377),(89,8191151602079091572878),(91,9335169486924226437184),(100,1117018613951611049),(101,74961850424792501739323542),(103,337598492872013218135671239753800972705814),(116,1117018613951570070),(121,292768062317445137),(126,10478448742390829416477),(133,3911160158018880258092),(136,1139547057314668608),(140,999903581418209422),(143,1139547607003373620),(144,136349710737462),(146,614073574077250397793786961943),(153,257517825333508018466520743943),(159,1400655221797306397),(164,118757524643975),(177,32040223829836485148057604),(178,9445872495206029820064),(179,1139548161389854877),(180,1153042465383112864),(181,8781695141208258961583),(182,633900261632462058474936172569),(189,1569464773577789646807164082932204536095252693688615321606),(190,1315079681447600132),(191,93098061459261193252651012),(195,139104933036185),(200,810742502202318980),(201,77380587534779238151790760),(204,161631296610310),(205,230051983683180426884817331611690227736601),(207,309517956961044677848063229998),(215,819750800968704134),(217,127558718603301),(223,562997787881807901),(227,307041168638452088749129302044),(231,864795044384989340),(232,1026924081684324520),(233,102266259734690),(238,13134550210374361653293),(240,1153060604975915181),(242,38388006954236044078727216),(244,9445872506202152607909),(248,1153060059783438460),(249,115465993148859566548385839),(250,140754200354985),(252,14093884496541143916583),(255,23386847579159058122983402568100584607521498898482),(256,74356280534697629862477956),(259,75264155684703894810968198),(260,999899734335553686),(262,139104933036248),(265,1153027619626958993),(267,96716463925156081618386961),(269,30528587061579918269128729),(284,32644834507279763912695890),(291,1416241617112281726444493914480246449898938374),(292,26297272793355833229647894),(297,136343804436535),(300,314474553411778489919564587063),(301,1396149973036736550),(305,1117005970977038491),(308,74356059200793093166407842),(310,104465886920854),(314,1107989974220185750),(316,75264155684703895750516887),(322,1121523313090568342),(328,1711436584052023325),(337,1387164214929825837),(338,8560320698773935521924),(340,9445872482560572203170),(342,1139514621721690274),(343,1139514621251829917),(344,9335097462319832473769),(348,77380587377125211902312601),(349,851279847053607069),(352,172879062548995070627410056806978965094406),(354,8523395679932774629529),(357,14905541226988472623148),(358,122105418783589787358388268),(365,869299743725289634),(367,9298280536465791688873),(370,105015642783906),(372,67102467358087024095707278),(376,7748489605220487460358430080843838),(383,136349105725449),(385,633900261632462056825668730905),(387,1153058410315161769),(389,9445602264932790042685),(393,95044010285575015620983692145675052105379297913618438),(395,450414391649951750),(396,13691822212),(397,896305396087570564),(398,950348591616016516),(399,124804368744580),(402,3969679664935341329451999059053977205614166060),(409,16040706222),(411,572025876515315765),(412,1396207697397170198),(413,114852565098908380782043185),(414,812187197062818173496804802585),(417,126458200178887),(418,117661570228358),(419,126457663250566),(425,844313493397504912240652247065),(428,15053020595190753755202),(430,2435177404754204631044),(432,932334193106534532),(434,1535784652101591057),(435,37782141979267693317365785),(436,119860593524899),(438,3210116307782828728345),(440,15385147574503101579341),(441,168797668089361919600744704849454765088790),(446,139104932520089),(449,1657384043480211527),(450,188567922065416),(452,8276168942867201469388755357417534),(455,227057674674255),(456,77378373745327714468077713),(458,9224227824150620070045),(459,16040730798),(480,119861130453138),(481,9298203974172413624452),(484,314463067251302464755457007638),(494,999917878962077846),(496,9187514495383337353363),(497,1387144422915194909),(504,9298280510073485836412),(505,186923352809557),(507,124826092304153396034289690),(520,1153060607526084765),(528,121509860581523),(536,1153058406019702838),(538,28412966877252667945926678),(549,27112800355),(551,136349710737540),(553,1153058409308422313),(558,881501563393400308432514744324),(560,633901773896626827518304231602),(564,1153060607727698077),(568,144297005364055404002856251540566559612934),(570,1387164214124494853),(583,9298226493818341236872),(584,74357129233564150579642518),(585,1391648023146627120),(586,138555311210682),(591,136902151168153),(597,1121523315305160758),(598,138554371571884),(602,3210116308882340356121),(604,1121500773102297238),(610,846825948721449252445187883030),(619,1927607717301207090),(621,135805257162916),(628,999917878962077849),(636,1153058409375654104),(643,26297272829391227653955609),(644,1711436585125814331),(649,140754200363191),(655,136904701575337),(657,77380587633863378091712674),(671,1751936540138848260),(672,2810165),(673,1153058409173934249),(674,1787965337157812228),(675,169337474703413),(676,1823994134176776196),(677,1842008532686258180),(678,1153058409173917865),(679,1878069770264739893),(680,2535563671855448907461402672087084),(681,562996686222671901),(682,3547445),(685,3481873),(686,129669839200694831606341654),(687,32038895686787773938122796),(690,3449113),(692,3514649),(693,3547417),(694,3219739),(696,3318043),(698,3514653),(699,3547421),(702,3318049),(703,3350817),(705,3252517),(707,3350821),(709,3252519),(710,2435177404754204606468),(712,14499618272979467206722),(713,1783483730447679532),(714,38388006850642805812371511),(715,1819512527466643500),(716,1842030525603495980),(717,14942340130748496445506),(720,549700692219197857197966205078),(723,13577375654783513796655),(724,3383607),(726,11474446838077608960055),(729,3547447),(730,262470492369558261266127536146),(732,136353871487108),(733,127005875388591),(738,3547457),(739,9224493560170953719986),(743,4612140928723358785553),(744,3481929),(745,26643038307),(746,27381235811),(747,14610298737421724516418),(749,1878068121400131634),(750,1945622115810689074),(751,80273342496875),(753,1400667318572490774),(754,1026919676791791668),(756,115464222261428487545389103),(758,423388948346871830),(761,3514711),(763,92368775725188),(765,307041169708493860410606764060),(770,80273342496852),(773,209462670016580),(775,126453636186244),(776,3137893),(777,3416421),(778,3449189),(779,3481957),(782,815235104430587928),(785,1107986125592977431),(786,3481969),(789,37783433354935644885319712),(790,657604719426961424),(791,1040435979809554582),(792,4686035992510108016669),(793,1391660119317749782),(795,6247244621162532862840330510188548),(796,136354073264332),(798,136904768675993),(799,8560329705973257527465),(804,1121523316177813670),(810,38388006882169101775986713),(814,9445872513899271258316),(820,119860593524904),(821,1261023840260202504),(827,548888),(828,37782916828106975395618876),(837,3813541193581771697897370725007428),(838,136354073288849),(840,209463743799381),(843,968374537145360519),(853,15053034108739421585474),(855,77379812613877415105822880),(859,1139516820879065233),(861,38386863152510234679238678),(862,77378373745326065200660625),(863,153933305790471),(865,187470759501860),(867,9224480048822248685746),(869,15237433991081509568537),(871,77380403040316905036710040),(872,77380587377132908953485472),(873,3468379745756368805910),(874,4612100396326377119773),(876,12617996332616565071891),(878,1603338648727216205),(884,103366241173637),(890,135802303979684),(897,633901773084789917900367741088),(907,1491011),(908,1878047778421571637),(918,75264155698214694632628375),(927,127558852845732),(928,869296994543485073),(930,1040432131183288470),(931,14647012062339038109700),(934,139102919516317),(936,136349240836228),(938,76473302878739515617616004),(945,119860593524820),(961,126457663250599),(966,3984965149814424264789),(969,119860593524862),(973,1720444885033271358),(974,1540282755446382614),(975,1720444882952806462),(976,33249445004552116728627268),(977,169328817659957),(978,3383639),(980,2287643992258695602198),(981,3416445),(982,30225580658762184805892100),(983,1071984270166614182),(984,1261055728110796825),(985,3210116313280386695193),(987,37783433354955438108090450),(988,1396149973036736534),(989,186923151450197),(990,3383679),(992,141303955292224),(994,106115691282594),(995,972883632652992648),(996,16644317248),(997,12950091770787864870978),(998,188571949088836),(999,3121461),(1000,3416405),(1002,1720444885033402462),(1003,3449173),(1004,187470289715236),(1006,1720444885033402430),(1007,14093884496543291547703),(1008,14093884498192558989367),(1009,3137857),(1011,169328482099236),(1012,1724939137671037008),(1013,262470492037476332793191841836),(1014,16711868609),(1015,1139548160517439645),(1018,59848580340445931772117127),(1019,1720444882952806479),(1020,1117010918041362486),(1021,3416373),(1022,2793781),(1023,3136315825087154921508),(1027,8781695141206178586793),(1029,3514709),(1030,12617949347),(1032,1153060607593250925),(1033,118761685827734),(1036,118208439959606),(1037,14056905430107817787460),(1038,1391681012522254396),(1039,1873556825594003504),(1040,3121463),(1041,11437553318590417354790),(1042,38388006873149807557795872),(1043,107606942218118060183298116),(1044,1400688211777126460),(1045,169330361204789),(1047,136904768807128),(1048,3449161),(1049,38385793119740276307787798),(1050,9298203974172413624516),(1052,1855551774141546556),(1053,2793801),(1054,208924121587772),(1055,11806488200064608370720),(1056,9335097462319832735908),(1057,9224412492627606724791),(1058,28412966863738020437475350),(1061,140754200363239),(1063,1026926273861558336),(1065,1540282755446382662),(1066,2398355985748044693536),(1067,1711436586065338413),(1068,1153027619291414685),(1069,186923755470933),(1070,1531279404817883218),(1071,3121493),(1072,574473397570256365456716431445),(1073,563000536660975669),(1074,1711437685778587708),(1075,103366375415972),(1076,3210116312180875067417),(1078,8117414171977224265868),(1079,14020660528478205673532),(1081,4612235516961729716306),(1082,940942028867007175288410374204),(1084,1477236208819634246),(1085,2531609),(1086,2695449),(1087,9224227824150620029085),(1088,92368640614409),(1089,9335097462319832473764),(1090,136354408906956),(1091,26297162157928486757777430),(1092,3394583760613008416790),(1093,5571331088160750043161),(1094,154487558414418),(1095,999883789739106446),(1096,972865490711134341),(1100,153933775577093),(1101,1540278906014556182),(1102,62870636653085369849487502),(1104,1711436586065633372),(1105,1711436586065240109),(1106,11806208975238779371537),(1107,140754200363161),(1108,136905708339353),(1109,8117540288163107889312),(1111,4612235505416387600413),(1112,1040432131183132807),(1113,609136625549358428175966994566),(1114,1531292598621872157),(1115,1477237857079926792),(1116,1531292598487629853),(1117,9076770979996205965510),(1118,103366375415941),(1119,1108005919353659590),(1122,869298643609600157),(1124,4686035991410395021341),(1125,2576128491667288936085707345477676),(1126,9445602257236074447005),(1128,16040648878),(1130,77378373722804218773110941),(1131,37783433354946641343717405),(1132,1153040266292756640),(1133,9445719372819370082461),(1134,1711436586065633340),(1135,136904701681880),(1137,9076843046387409543207),(1139,1441255788969967648),(1140,15436791891),(1141,8560320698771720708229),(1142,124807187701924),(1143,1477237856945709064),(1144,37783433323410447493726256),(1145,1153027618216861757),(1148,8191210148874247389329),(1149,14020088513048594620445),(1151,76473819180408546650243222),(1152,1040435979809628310),(1153,999917878962077719),(1155,4686035992510107975709),(1156,169328817692725),(1159,1139516821281816738),(1162,1135033560404074557),(1164,9076766462650871070886),(1165,1603340298196131908),(1166,1720444884026376251),(1168,1860056473280430142),(1169,100617461145637),(1170,69823657410009289765077124),(1171,7674638264415596716172),(1172,13134644787616005505101),(1173,2576128490155799620174094440783916),(1174,1878056575655444533),(1175,14020088513050138124341),(1176,140754200223897),(1177,1121522215793647785),(1179,1121526065091354820),(1180,9076653868811560484996),(1181,140754200355045),(1182,136904835407972),(1183,1477237856945774609),(1184,3984965149814424248402),(1185,12617964804669589348377),(1187,9187478468785409106080),(1188,9076798003793396162710),(1189,187470759501874),(1191,136349979189382),(1195,9445732883617715323025),(1196,140750441922748),(1198,4501446951832616607794),(1199,19647332235249081641074710),(1201,8560329682331811217544),(1202,1153058409308528856),(1203,999917878492004445),(1205,9076798002144061571207),(1206,136904768684247),(1207,140754200355032),(1210,11806208975238779346969),(1211,1121523315305275561),(1213,3136315825087490465842),(1214,11437553318590417354774),(1215,11437553318590417379350),(1216,93696436884977388666396697),(1219,136904768684215),(1222,74357719601440899416244374),(1224,1040457421293019305),(1227,1724914395572043808),(1229,1153058409374793782),(1231,139104933036247),(1233,16712130686),(1234,3468379745757912367129),(1236,999917878961954963),(1237,549710667369995814319500083332),(1238,262470492295739758674184388614),(1240,11437373172956055117849),(1241,1071983720276615337),(1244,7121294490099581730973),(1245,972865490711109768),(1248,15386372553602752987186),(1249,1121515618052923526),(1251,126457663250575),(1252,186923755413586),(1253,1261038134381191187),(1255,1711436585126060123),(1256,15089828501747556081668),(1257,1711436585125765173),(1258,1441220604597878829),(1259,1328620168083259436),(1260,32038563591344653896835078),(1261,1477237858758156356),(1262,3910970977696532979718),(1263,15385147574503235821645),(1264,1396207697866973206),(1265,13691822217),(1268,115465033918169381509677135),(1269,186923755429973),(1270,14093884496544365289527),(1271,1139516820744962208),(1272,74357498236005667501957255),(1273,9076667379610442629270),(1274,1720444882952634415),(1275,7305658333200229924999),(1277,119688268305299409180672066),(1279,981897982156111924),(1280,2150170653798250262905154383044652),(1285,1040457421158785193),(1286,14905446628856040955950),(1287,1540278906819895303),(1288,13134644787616005259300),(1289,6494042131851214160008),(1291,783720904035377307),(1292,1031427681043259561),(1295,93702597984902519279960070),(1302,1139516820879122594),(1303,869299743322611874),(1306,1720444884831682607),(1310,1035928530951569472),(1311,11363685274753373192237),(1315,1315106070867517444),(1316,21103644603739338064692769609220243462),(1317,77378373722800370482389145),(1318,136351724003460),(1321,9076843046387410387110),(1325,609136625549358419929361334407),(1326,1121531562515169449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711032,get4 s2711032 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711032 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef42a5838910a5 0x1674196832f0f4a 0x1a9414a83e312f6 0xb3c06380c502f6) (w 0x1e5c09287250462 0x1d3c00f80170766 0x2dc01d802b0002 0xae34286d7003e)) (q (w 0xae201dc2c90599 0xb3c1b941258296 0x6563cb817b8836 0x7f63a785150242) (w 0x53439284190195 0x654015877b0d0a 0x1d3c28a801703fa 0x1dea065c01f0d0a))) (q (q (w 0x53420c82090192 0x1e5a064c0b90e4a 0x202c1f989ad083a 0x15242c2817f0b4a) (w 0x3140a681ff0652 0xf3c0648231018e 0x5c1d984190196 0xac34280010e9e)) (q (w 0x48434240c9803e 0x32c07487248197 0x8c412984348197 0x113423f81b281d3) (w 0x1d3c1d987850582 0x31406380170ef6 0x1dec06480cb01d2 0x2dc3cb80170056)))) (q (q (q (w 0xae34286d7003e 0x106405bc3ef08d1 0x3ac00080c9879a 0x1e5c0cd801f0056) (w 0x1662065c02b0e9e 0xa8c48482cb042e 0x158c2b487fb0b86 0x2742074c139052a)) (q (w 0x3a407780f500b2 0xecc03583590b36 0x106c20e8139052a 0x15dc07e888e80b3) (w 0x18e405c85eb0106 0x10342098079078a 0x19940a886cf07f6 0xecc1e6841900b2))) (q (q (w 0x4e414a80eb0e9e 0x7c3cb819b0d4a 0x32c00b80010e9e 0x3ac05b40598056) (w 0x14a4143830280d7 0x10ac2128639094a 0xac00083cd00d6 0x7c20b80590ef6)) (q (w 0x15843d284c480d7 0x4e43bd83b301de 0x1d3c23840798d4a 0x106c03c83cf0182) (w 0x1640358797083a 0x199203cc02b0e4a 0xf340b680a102a2 0x1eb205bc6a5052a))))) (q (q (q (q (w 0x94408b801b03b2 0x15ac2aa857701ea 0x2dc1fd83c50bd6 0x1e436980bd0182) (w 0x164000874f0766 0x1a9409c8017052a 0x32202cc02b00d6 0x15543d1406b81d6)) (q (w 0x1e7421a82ef0bea 0x1e60618231134a 0x4e41f1887b0f61 0x1ac03c40b78462) (w 0x7c02c80b70d4a 0x16600b802b0002 0x1ce436b8a2d003d 0xf34367406b80b2))) (q (q (w 0x3260a9841901d6 0x1e8c11682c70615 0x16cc2aa86651362 0xf1435285eb026e) (w 0x3241fd84171112 0x32606183b302a6 0x43c13d81d7038d 0x97c3d187e703ee)) (q (w 0x10d42fa85b30aaa 0x3244d2879d0bda 0x1ac39282310186 0xac000801f0a2a) (w 0x602c8739002e 0x2015c0c302f5 0x1c82035c01f0a6a 0x1a02065c1f506fa)))) (q (q (q (w 0x32e06580e983ea 0x43e19383b30f99 0xca4193854b0ba9 0x1e208bc97b12ba) (w 0xbcc264402b8056 0x125c1d180ef0243 0xc4c2948443017a 0x189401c8417028e)) (q (w 0x179c3e886a10ad6 0xf1c14382950bd6 0x1ddc3a4832700ea 0x14541d9854303ea) (w 0x5c0358001003e 0x403581f4826f 0x107420c81370e42 0x403580cb0836))) (q (q (w 0x1d240cd4137803e 0x42a181f50eee 0x4dc065843100d6 0x32e0358001003e) (w 0x24f4074c8a701d1 0x1c5c0358001011e 0xac065801704ae 0x1c5c00f8515002e)) (q (w 0x1ac01f80cb04ae 0xc84434401f8002 0x5d417784e108ce 0x120c3f389b10a4a) (w 0x1dfc31985e3050e 0x1aa420b821b06da 0x492015c0c3016e 0x1ac0fa87350d9a)))))) (q (q (q (q (q (w 0xfe03581f50d02 0x2164065ca2f0611 0x15542a34137828a 0xf4c1fd85f50a4a) (w 0xc3a0b6c3b30bda 0x54c15480cb8196 0x32e0a980ca82ff 0x1cd4366836d050e)) (q (w 0x1ac0fa8017007e 0x145451e8720807f 0xfe035803f03ea 0x19bc0cac4ed030d) (w 0x1f641e2419b8de2 0x71e3e2812c8367 0x11b40cb8335110d 0x13c439041d988de))) (q (q (w 0x66a0fec4fb1096 0xfc37d41ff807e 0x1c0c21b81928423 0x8f42304217856a) (w 0x20340f081d30a22 0xd14105864883c3 0x1154377421b8666 0x15543e887e7078e)) (q (w 0x17d42f785f309ae 0x8c40b6879d0a06 0x9ca11fc3b30186 0x5e44eb424f813e) (w 0x1f9c16982d50332 0x16cc2aa89b104be 0xc9c1e381330bd6 0x4ce11880c30766)))) (q (q (q (w 0xe5a0bcc3850f39 0x110c324846d0416 0x1eec1ea83fb066a 0x158c2b087d10f4a) (w 0x94e22683b301e2 0xdc16a831709ad 0x10d422885030be6 0x5b43ce8179108a)) (q (w 0x8c406183b3047e 0xb540eb8162806f 0x26c43f3805b05a6 0x178c319847d04a6) (w 0x54c1b681330dde 0x1b8c06180370832 0xd941e340378a6e 0x1bbc35b83270cae))) (q (q (w 0xdc27d847d0d5a 0xde37885370766 0x27bc18482e303c1 0x13f410b82b502a6) (w 0x14dc37086ad09f6 0xde0ff803f006e 0xdc276803f0de1 0xde01f86e50422)) (q (w 0x1de201fc47d0f01 0x13ec01f81339282 0x14dc24584870766 0x1e0201fc0370e6e) (w 0xde01b803f09da 0x1f443f38457078d 0x1e742fa85ef0aaa 0x250a01fc3b30186))))) (q (q (q (q (w 0x15ac3d280f1069a 0xc9c1e385eb0bc2 0x11e429a84fa82c7 0x21ec078416d806e) (w 0x1b3409286f083c3 0x5b429b84ed0d02 0x1c84061816283ff 0x13c427680370766)) (q (w 0x1bc201bc1ff02da 0x136436687770a46 0x5b401b853709da 0xde0b684ed0e6a) (w 0x119a0b1c08503a5 0x1bda0b6c4630eaa 0xdc36b8685024a 0x11ec3bd41ff8a72))) (q (q (w 0x816102816a8423 0xfc0bc8055019d 0x1e2c00080c30192 0x1c943e486d08003) (w 0x1f9c52387a2807f 0xdc000878480ab 0x1c3c37b803f03fe 0x44429c80370dae)) (q (w 0xdc39c80370dee 0xde27a898c8003 0x292201fc39503a5 0xecc1ea83d10182) (w 0x10742fd40c98b6a 0x446172862e819f 0xfa0ffc0d101f5 0xfe29384a705ca)))) (q (q (q (w 0x8fe11a80bd0491 0x1972124c7d113d5 0x86a129c52106f2 0x5ac13b84b701c2) (w 0x11f427681a905ce 0x5b618c816c8437 0x11bc23681ad0689 0x1c0b6427b8666)) (q (w 0x210c13d83630782 0x129c25281cf0586 0x5b622685210a4a 0x73e25381e91105) (w 0x2743ce83f50201 0x28342b88549017a 0x91c24b84750b4e 0x1e9431280390a52))) (q (q (w 0x1f4414382890aaa 0x1d42f585e10bce 0xecc23d8327078e 0x24ec37740398002) (w 0x1bcc08684170072 0xe637d866f0dce 0x4aa03ac32700e9 0x17ac041857701fa)) (q (w 0x104c21787bb0cd2 0x2760a883fb081a 0x1394288821b03a5 0x11f4276816d039e) (w 0x222c04e40bd889a 0x1bbc4b280bd07f6 0x284371865700ea 0x1a3c14a8139016e))))))) (q (q (q (q (q (q (w 0xecc1e6866f0072 0x1b9c35686f305d6 0x1bba01cc0010df6 0x25943718479011e) (w 0x3ac1f6837d09f2 0x437d86e70072 0x86450640398de2 0x1b8429a803880eb)) (q (w 0x1c62047c6f70073 0x124c125409d8642 0x267a05bc231059e 0x11ec36e40bd89de) (w 0x40627b849081fb 0xb120b6c4070da9 0x3404341cf8852 0x67e243819e810f))) (q (q (w 0x85a0f4c50504b1 0x50c01042178a72 0x73e1f481ce8043 0x5fa043c363010d) (w 0xabc01f417f8a72 0xafc20b8192807f 0x14b425d82fa8327 0x24e4265845f058e)) (q (w 0x17143de861702ea 0x4e443388bd0d16 0xab42f585e10bce 0x16ec19389c90d1e) (w 0x11e423e86ef0326 0xecc29a819b1096 0x8ec27886ad0002 0x19a20c9c6f10dc6)))) (q (q (q (w 0x14a422184a50756 0x86e15f84170822 0x158432485a913c1 0x4e43d987b1066a) (w 0x195c0a8821b0d1e 0x1aec07986ef0832 0xecc1a980c31392 0x429a82cf0dce)) (q (w 0x1bec378819b0326 0xac38940398072 0xac40e9402b8002 0xfe01f84e10a22) (w 0x16cc246848b0bb9 0x8c403c89b102f6 0x95c38b82cf0766 0x122c09940798186))) (q (q (w 0x11e4099c01f090e 0x1ca429a899b0a86 0x7a0c9c0010766 0x14d4015419b9236) (w 0x11ec00f402b8326 0x1a244d181868327 0x3d2015c0390056 0x7f20c3c13d00ba)) (q (w 0x120c099421b8a6a 0x47a099c3b308f2 0x4cc28a821b00f2 0x11ec0cd411f8002) (w 0xc9c4e485e70c2e 0x3a20cdc0010766 0x4cc015811f0a6a 0x1532015c0010072))))) (q (q (q (q (w 0x66c3bb40e98a6a 0xac074853503ea 0x139413b402b8072 0x1094442403989b2) (w 0x4b4044826281d3 0x1fbc25280e90262 0xfc0ce82e70072 0xa543528417028e)) (q (w 0x16201cc6d7050e 0x1504064403f88f6 0x45c4bd824b0a16 0xe413b823f045e) (w 0xd14172803301c2 0x26cc226839b0562 0xf3427a81a51322 0x11e436b874f0766))) (q (q (w 0x1e5c3c5800100b2 0x66c3c2802b0ef6 0xac342808f0e1e 0x145403c87968067) (w 0x1c9201cc0010056 0x1c3c34280390066 0xac408840338056 0x11ec3bd8785089a)) (q (w 0x11e401986d701a2 0x1e2c000808f00b2 0xfc04740338056 0xe601580010f16) (w 0xfe167817b0d75 0xb04191841b019d 0x1cfc0ba87ff0366 0x31411883b3021a)))) (q (q (q (w 0x1454000803f018e 0x14341c787ea80f3 0xc8c10e82190a16 0x25ec05b81170b3a) (w 0x1e4352829507c6 0xfc06280c70f0a 0x11e43a785150f2e 0xe43bd878b00b2)) (q (w 0xcc39282310002 0xac04783b30e1e 0x11ec00b86f68067 0x168201cc2450f16) (w 0x278a01fc2e511f2 0x113450580531082 0x1640c484790f0a 0x1e2c01c877b0dee))) (q (q (w 0x601580010066 0xba2015c13901dd 0x8642cc40338166 0xb3c3714039843a) (w 0x16600086ea80a7 0x1e60b8816f04e5 0xb2c17b807505f5 0x10ac041813080eb)) (q (w 0x23e24085128113 0x23a059c20303a5 0x88c493408f8a6a 0x1d92062c2af00e6) (w 0x1d92047c001011e 0x23c38d40c78002 0x7d202cc0590002 0x874165408f8a6e)))))) (q (q (q (q (q (w 0x33e20b869a8193 0x44618f831b0c7d 0x444172818312c5 0x165a08bc0e101b6) (w 0xbf208fc28b0532 0x2832064c2f70192 0x1d603a80c90386 0x110c1b583ab0ec5)) (q (w 0x1f7c51a84191196 0x75c0b385030a1e 0x92c12682870512 0x1d8411882570e2e) (w 0x194c16785350002 0x16cc067869b0ff6 0x197c4bf802b0b56 0x17409a87650e5e))) (q (q (w 0x406180f101de 0x25fc39740c980b2 0x406485610b52 0x1da202cc0590186) (w 0x14ba02cc0590002 0x31a064c5b30ca6 0x43828059011e 0x19ea02cc0010dd6)) (q (w 0xbc202cc0590002 0x31e26c84e10a06 0x33e20d83b907a5 0x252099c39f087d) (w 0x21ec3d1416780fa 0xce4239417181de 0xbdc10e803a82f7 0x5ea01dc11f05fa)))) (q (q (q (w 0x1b6208fc335079e 0x22642a4417b8776 0x14e02986fa8307 0x246a0cdc0bd0f15) (w 0x3941ee41b3864e 0x1e2c1f38781067e 0x261a0e1c7230ede 0x190430a81b308f2)) (q (w 0xf9c24684870a2e 0x185423d81b283af 0x86e0ae89468407 0xa1c45e82970e19) (w 0x20f41018640845f 0x1a8c10d8737045e 0xf9c0eb83fb080e 0x13408041d78f1e))) (q (q (w 0x26a40eb85df01ce 0x237c3c1404d87ce 0x3941f383dd0202 0x1e2c3b0804d0ef2) (w 0x66c0e187230ede 0x1363b784290ede 0x39e16380e504e1 0x14b20cdc82b0789)) (q (w 0x15543de86470676 0x8c412580b70b3a 0xdd403640b78a0a 0x11b402881ae80db) (w 0x137c43f405188de 0x1f3c28e41af89b2 0x70e15084070496 0x75e2b4880b0ab9))))) (q (q (q (q (w 0xeba101c94b1171 0x10f410dc35f06c6 0x8be206844102a2 0x1c94118813f12fd) (w 0x8fe3fe89c8827f 0x91e2f288270e11 0x1c1a12cc1510d9d 0x1bb2131c7050002)) (q (w 0x1dc213dc6eb0002 0x24c437b42818002 0x109c4ab42898a72 0x14e40e681248517) (w 0x108c11742938512 0x59436b890e845f 0x57c29c893107d2 0x5941b4812482cb))) (q (q (w 0xa2429c822f0526 0xe4c274412587d2 0x57c0928427088a 0x232a092c53907d2) (w 0xf6a0b2c29b051a 0x23c2117c31b063a 0x1c6a144c2cf0a0a 0x16f2149c71d0002)) (q (w 0x11f423342a39242 0x18bc1078036854f 0x1baa154c1c90352 0xac63af80d1050a) (w 0xad60ae88c50611 0x38408b80650c09 0x9bc16380f30cbe 0x9e429d84e70e5e)))) (q (q (q (w 0x1d7c24081a503ea 0xf3427886c10172 0xae637582b10cf6 0x1bac15c82850ebd) (w 0x1d7c06d82848573 0x123a15cc6eb0572 0x12042fb4027804e 0x2400986cd057f)) (q (w 0x81a160c63d001e 0x17dc0b9816f001e 0x19b436b82c10d9a 0xb0600780090026) (w 0xf12161c7cb083d 0xe4c1a342c5876e 0xb36169891c8593 0x250a16cc2d5033d))) (q (q (w 0x5bc52942e98a82 0x5be27681cd02e6 0x5ba0b9c3770881 0x3c0048013057e) (w 0x3c00480130c1e 0x87c09e82fc82df 0x3c0b78750839b 0x1162004c0130012)) (q (w 0x39401f400f9022 0xfa4069881282df 0x11b41058332857f 0x1fb43a8420b88e6) (w 0x13b4240820a85db 0x241b0831b063e 0xbbe3a885f70c1e 0x21e215814d010d)))))))) (q (q (q (q (q (q (q (w 0x8e2178c42312d5 0x145c11cc4cd0996 0xecc17487a285f3 0xeac1d6879285d3) (w 0x80e15082028607 0xc2e00083b30f32 0xee05d81830075 0x4da0c1c2251189)) (q (w 0x74a187c8591372 0x22ea188c9f30482 0x942189c4f3067e 0x134400743178542) (w 0x184c38c83c7050e 0x108c4a4400f8fa2 0xa9e22682a68637 0xc76118813910a9))) (q (q (w 0xc8e167823110a9 0x10a44d5432d853a 0x1b2c47183d6865f 0x1b8219cc0c30f4a) (w 0xeac4ff433b802e 0x147c3704349875a 0x1eda1a8c70b07da 0x5c38243538472)) (q (w 0xd7e258855086af 0xf6415488d1006d 0x38c06e822e8553 0xb3c37e40dd924a) (w 0x98c05e8710845f 0x10a422042638e22 0xd9622986e086c3 0x1c341f383570e0d)))) (q (q (q (w 0x119c1bd802686af 0x1c22013c18b08ca 0x134440d436988f6 0x126423d885d1142) (w 0x1af21b5c7090bca 0xd920c1c8d50306 0x1c3c385853b07ce 0x1c2423d833a86cb)) (q (w 0x14ec386893b0e0a 0xd94383870f0e16 0x39427b83e48677 0x16c02b854486cb) (w 0x3940a2812c86db 0x4be0a1812e86df 0x5ba03bc07706fd 0x37c139416f8286))) (q (q (w 0x25a1b9c4f70486 0x2314436409780fa 0xcca112c2250e82 0x12641234375841e) (w 0x91e30987d10e12 0x1f441938499104d 0x34c3e343778c26 0x9fc0f180b286fb)) (q (w 0x78e44080f08167 0x6a40b5820f04ed 0x27c480416b89ea 0x13d405184eb0506) (w 0xba04fc23b089a 0x11340d481d3031a 0x93a009c09f0026 0x4e27a80130476))))) (q (q (q (q (w 0x296a04fc18f005d 0x8ec22684f5035a 0x28c08885f68147 0x24226809f0026) (w 0x13d41a089f08027 0x1a3c2038516813f 0x11f437b40a38df2 0x4e009811188fe)) (q (w 0x63624a83630665 0xbba06ac0d51161 0x19f2127c0a90162 0x154a13bc67b0002) (w 0xecc101416d82da 0xa06140876484ff 0x592141c0590dd9 0x277c32882f5146a))) (q (q (w 0x17d42f785f30b8a 0x12f400b43338a0a 0x16cc3de897f13da 0xa2446e86470c76) (w 0x273c3f5437f8a0a 0xa2a1c2c7e10b4e 0xedc4e4438982c2 0x15c02d85810a7e)) (q (w 0x1e6c0fd87d48717 0x5341f681fe83f7 0xe4e36183c683ff 0x5a036c1df00d9) (w 0x54404441df848a 0xbc61de82f08113 0x3721cac4f71231 0xb841b740dd89e6)))) (q (q (q (w 0x5b6150816c86df 0x89201fc143007d 0x2c177422582b2 0xf1608481050777) (w 0x113450581890549 0x15c4e5854a854b 0x22821e7c0f500b6 0xa8412543d18a0a)) (q (w 0xf6e038812287af 0xf8e17187c5118a 0x4e4167899713d9 0xf4c1c38a0087cb) (w 0x16a43d289431362 0x5cc46c43878186 0x11419741738852 0xfa40a6889101f6))) (q (q (w 0x223a197c0d3057e 0x43af43d3820a 0x51c1b043f38eda 0xfcc1f38535082e) (w 0x23cc12543618f0a 0x3c21fac23104ba 0x102e02e893f10fa 0x1e1a206c47b00d5)) (q (w 0x107e1f684118a3e 0xfc439344238df2 0x1be421186870186 0xf2438843f18ee6) (w 0x113401382a50793 0x1ac3cc847b0efa 0xa140fa87270f82 0x1be43c787870902)))))) (q (q (q (q (q (w 0xfc43b384230d0e 0x7c437c43f18ee6 0xa941e4872683e3 0x1df4226802704f2) (w 0x1ac3c3847908f6 0x2e437c878f0ece 0x7c43cc87c107e2 0x107c34341f18ee6)) (q (w 0x10420f8c6f903e2 0x7c637c81f107ce 0xf2609e821f107d 0xfe21f8c3450415) (w 0x1e521fcc109081e 0x141e1441183e2 0x113410588b306b6 0x113401382a4883f))) (q (q (w 0x108e2e688ee804f 0x1eda215c8cb0fa9 0x257a217c4a30806 0x226a218c28d046e) (w 0x1e94130825d007a 0x30c3d885610b52 0xbec10c89dc807b 0x16a42e1826113aa)) (q (w 0x10c438685610ad2 0x10c6131833b0dfe 0x16a43d2889b04b9 0xf421880ee886b) (w 0x277201ec6fd0186 0x16a43de8261146a 0x192438444318a0a 0xcd4385847b034e)))) (q (q (q (w 0xecc19983d5086f 0x1c3432a8705002e 0x1b8437e80c30e02 0x115619d86ff04c6) (w 0xecc32a833307a9 0xd3407843338186 0x1c3438280170666 0x1b8437e80c30e02)) (q (w 0xcec37f82f304c6 0x283a01ec561007a 0x1e9421887050766 0xa3414d8713007a) (w 0x98c37e80c30e1a 0x98201ec33b0dfe 0x113410381970bc6 0xdfc38483cd0e16))) (q (q (w 0x1b8438680c3007a 0x1bf419d86ff04c6 0x130421a8838840f 0x14141038455086e) (w 0x5c01e86fd0186 0x1c4c131870d0dc2 0x1cb41b4403d8e0a 0x5c3858207850a)) (q (w 0x1c3401e87050dc2 0xf61e683510ce2 0x25dc117c22f0e25 0x1c2c01e833b0dfe) (w 0xd5c103822e85e7 0xcec37f870b05e6 0xf6370803d079a 0x120c06e818b005d))))) (q (q (q (q (w 0x10a4385844d07ce 0xf438386e10d62 0x8be2038824840f 0xdac179c85f07a1) (w 0x1732199c7090a0a 0x22fc19a8879048e 0x54421f83a30692 0xfec384847b0852)) (q (w 0x1c242e786590666 0x19c419d86ff040e 0x98c1f384ef06a2 0xf438387130e0a) (w 0x81e1bc846a807b 0x67a123c2790509 0x134422e42638966 0x3d44e4805b0716))) (q (q (w 0xd52142c13904f3 0x2fc35f433380b6 0xf601e870e8677 0x11621a4c39d138d) (w 0x154c3ae432b8656 0x23141128a1286a3 0xd560eb8650844b 0x24aa171c2e31189)) (q (w 0xfd21abc79f0fee 0x21ec33543698186 0x10941fc436b87ae 0x10c020826c86f3) (w 0xdfe4e987ea8083 0xba1c5c53b1275 0xe4a1fac44d0902 0xa5c190871b0766)))) (q (q (q (w 0x2d400689c28643 0x120427683ed0416 0x20d41ad88df089a 0x113424087270642) (w 0x5d41c587150e3a 0xfd40c4803d005a 0x63c018400d8526 0x20d4256831908ca)) (q (w 0x7240d5834506b6 0x1134028846f08da 0x237c1f3800c805b 0x20ec1e5400d8dc6) (w 0x2d6158867a80a3 0x91a0c7c4ad0061 0x69449989910552 0xfc20d5c47d089a))) (q (q (w 0x7ac0c8835b000a 0x13b449b82a7106a 0x237a0c8c47d089a 0xcc400542a787ce) (w 0xac6267892e8553 0x99449d843b0261 0x1254275826584ce 0x63c00381cb0782)) (q (w 0xd8c1ce83990632 0x4c4e1819106b6 0x11f423781ad08da 0x6b646f844d09da) (w 0x171a133c39b1385 0x1c0c683c104ca 0xe840c783c30396 0x6a41ad8363073e))))))) (q (q (q (q (q (q (w 0x113427684730416 0x63a003c01308fa 0x23440e4803106f6 0x11f42268191000e) (w 0xa9c46f81ad0026 0xfb41414007801a 0x4c15388df000e 0x1f3c4974007801a)) (q (w 0x340d580068063 0x18fc1ec8246800f 0x13b4137826d09ce 0x362408987034a) (w 0x1cdc398840d0e65 0x45c011831e831b 0x139c3a280e101b6 0x18fc240800d0012))) (q (q (w 0x1204006820f11a2 0x45c0118200831f 0x1204006800901b6 0x201c01b87af09da) (w 0x3624081a5031e 0xbe2011c2f310b5 0xd4a01bc85b10be 0x1a4a08bc49908f6)) (q (w 0x8b435788d7119a 0x196c0ba84cb02c2 0x185c49f8a1108b2 0x27ac1bb85e70b9a) (w 0x104400f84990e2a 0xc9c1d9801700d6 0x19cc38e829308f6 0x241f683e70e36)))) (q (q (q (w 0x1c38f87230902 0x111a006c4ab001a 0x34371401f875a 0x185c322887480d7) (w 0x73a0b0c5e71016 0x1a44432418f8012 0x63c37686fb0323 0x343378297001a)) (q (w 0x166205ac06b016a 0x35417741a98536 0x8ec33780af014e 0x1ac00680b5007a) (w 0x3424f86e4816b 0x34337806b016a 0x2d600680070dde 0x19e206ac3ed0cdd))) (q (q (w 0x12641f386ed08f6 0x1334018824a8357 0x2722018c29709aa 0x126423d832702c2) (w 0x6b6158824a82c3 0x126414b803102c1 0x72e37786eb0063 0x11ec1d48377103d)) (q (w 0x235435e82150cae 0xa1c372853b02ba 0x1bbc24c81cb0012 0x73e003800d00d6) (w 0x24b419388810845 0x14040c184790cae 0x1b940d5853b02ba 0x1bbc0e58009039e))))) (q (q (q (q (w 0x2d4003800d00d6 0x22c205ac00d0dd6 0xf411d824f01c2 0xda05ac06b016a) (w 0x147201bc499080e 0x185c322845f1246 0x8e442d85e71016 0x11ec3758327080e)) (q (w 0x1c377868f0932 0x1e05a800d00d6 0xf4347816d0dd5 0x1e00680b5000e) (w 0x1ae34d80010d39 0x7c400680bd04f5 0xae43ad4007800e 0x27604e864c801b))) (q (q (w 0x77c23d80270efd 0x1dd424080010f22 0x14ec0ae8368804f 0x16943d182970e7a) (w 0xc2c0eb86a90b62 0x10441f686890186 0x9c01e82310002 0x114a013c775000e)) (q (w 0x9c28f40b58a76 0xf9c05a40278df6 0xf9c28f86fa8307 0x6e2013c769004e) (w 0x4da0d5c1a10442 0x7dc1ae4137918a 0x120427688a88397 0xdfa0efc67b039f)))) (q (q (q (w 0x14ec27d41f79146 0x83e240820189da 0x1c01382cf016d 0x19fa10ac03d052e) (w 0xb7c341867d0326 0x120427682151152 0x6320c9c51503be 0x19d445383ed11be)) (q (w 0x83c0ef84810326 0x7c40e782768327 0xf9c28f41938326 0x1ef44f641938326) (w 0x1e8426184cb0c3e 0x77e23d8376839f 0x64c06a853b12dd 0x8560c9866e81ab))) (q (q (w 0x1c01382cf0dc9 0xc9211cc0d50326 0x94c21e41dd83ba 0xcfc271800b0826) (w 0x2e49283dd07be 0x185422c84d1022d 0x28c20382478c82 0x126419380ad0d1e)) (q (w 0x22a423c86ef0dd6 0x6540f8850509da 0x8541f688df0326 0x2de14b80b68147) (w 0x7c400380a3007a 0x9c10a8239032a 0x28e0c980d50dca 0x92c2aa864710c9)))))) (q (q (q (q (q (w 0xc9c37540d58462 0x65620388728327 0x37210ac0110775 0x103c10a40dd8162) (w 0x85211cc4150842 0x56c00f4015802a 0x236c1458014803f 0xf4210ac15b003e)) (q (w 0x14a2123c499048e 0x170c24b805311ce 0x13442b4853508b2 0xf1c13c81f107f6) (w 0x1f4430983770796 0x11e400382570e2e 0x1bbc0c980a30dca 0x92e28f86eb08fa))) (q (q (w 0x28c23c893f0b9a 0x147c23e86ef0326 0xe941c1834e84cb 0x45a137c6210b9a) (w 0xe9c1ac83fd076a 0x173424c826f067a 0x105c10a42778b92 0xf3c13b81f10a6a)) (q (w 0x99432b824b0ac6 0x11e400382570e2e 0x64c05186eb0de6 0xf3428f847d0dde) (w 0x14d4214800a842b 0x9dc05c81f10636 0x92c2b183cf0056 0x1c5c27682150d1e)))) (q (q (q (w 0x11e400382570012 0x28c37586e50de6 0x147c23e86ef0326 0xb0c3ef400b879a) (w 0x95c38b864d04de 0x91c1fe840306ee 0x10a406e42158a0a 0x2400581390d1e)) (q (w 0xf428f80a30dca 0x98450781988017 0xddc25985ab0bde 0x10fc2c583a3039e) (w 0x19542ca841913f6 0x95c38b802700a6 0x126406186f308f2 0x56c1d9811707f6))) (q (q (w 0x141c34785cf0cae 0x1c051847d0dde 0x1bb413d86f90a3e 0x1bac37781930016) (w 0x20bc28f847d0dca 0x2c29d84fc8017 0xdd4098400b89da 0x99c027839b0096)) (q (w 0x10cc16f841f005a 0x13b449d85350876 0x2c01e800704ae 0xb600583e708fa) (w 0x2a025c48109f5 0x9242b1405387ce 0x1264090816081bb 0x1ec4078834d0696))))) (q (q (q (q (w 0xecc4f585e70c4a 0x1c05180c301ba 0x30c08783d481bb 0x1c05180dd0766) (w 0x12040c684fa81bb 0x37606e86e509da 0x9c23d84990429 0x3743b78731064e)) (q (w 0x12c37640dd800e 0x3740f885350002 0x28d44ec404b89da 0x2754130825d141e) (w 0x16fc2d585ef0c9a 0x28d206ec2cf0a0a 0x176c11b859906aa 0x215c2cd83590896))) (q (q (w 0x106c06e87ab06e2 0x141416786550b2a 0x1de412b8717004e 0x104400380a30186) (w 0x1ccc3b583b30002 0x12e029802d0096 0x1eac2c3885702f9 0x24a422d80dd06b2)) (q (w 0x95c38b84d309aa 0xcac24c850508f6 0x184c269849908f6 0x76206ec4d501ba) (w 0x77425780fd0892 0x14242d389ed070a 0x1894329886f10ae 0x16bc2d986130f56)))) (q (q (q (w 0x106c06e825d0b56 0xb3c32a8499083a 0x9c0f8847b0a0a 0x1bac24084fb0a6a) (w 0x1d843ad875d0186 0xb4029804b0e5e 0x1c12b871709da 0xf9c398402d8146)) (q (w 0x24ec0fa86ee8097 0x102c32b40538a76 0x1a3c15981d10722 0x13b427d8479064e) (w 0x24ec00481f500a6 0x30c01e802d0a76 0x7d437580070146 0x1baa029c02d0a76))) (q (q (w 0x376016853b03ea 0x17ac2b5821303c5 0x14c06e83b31172 0x7c405180070186) (w 0x24ec00481f5042e 0x2c01e802d0a76 0x14ec3f681f50dda 0x11ec01b400b805a)) (q (w 0xde258819e805b 0x194428b82d90a59 0x141412b87170c8a 0x17843de880b059a) (w 0x37614a831c80a7 0x149412980c50cb9 0x19341e480c70cc2 0x105c0a3800f0b7e))))))))) (q (q (q (q (q (q (q (q (w 0x1b1423d80dd00d6 0x1dac3ad832704f6 0xb3c075824500b2 0x23c0258823032e) (w 0x8c429a827b0902 0x28c075824500b2 0x3a025c0070016 0xc9c1e583fb08f6)) (q (w 0x1643b585350eb6 0x28c075800b048a 0x9c02585ab0fa2 0x3c29a893a801f) (w 0x21ec23a400f87ce 0x3c2025c05b01ea 0x25ba035c5b10ad2 0x22340f1400f801e))) (q (q (w 0x14d4007408f87f6 0x14142d6897e801f 0x16a408f8338818b 0x8c417487a30b3a) (w 0x5cc1c48762818f 0x197c1f3831b0a76 0x287a06ec72f0eb6 0x45408181c504fa)) (q (w 0x15642b7858900da 0x70c19487470006 0x80c1e584cd076a 0x4d409c80dd080e) (w 0x3d405c80bb017e 0x1c5c276836b01e2 0x16742d482a104ae 0x169440585750ad2)))) (q (q (q (w 0x8c400781f107ae 0x1b605180070016 0x71413e858d04b5 0x1d1c089856f0206) (w 0x95c38b80bf01da 0x15d42ce85a90542 0x2fe11883d70b4a 0x2fc12f81cb0f71)) (q (w 0xf2c1da83b7003a 0x95c38b84070406 0x1694405859d0b52 0x1c005823107ae) (w 0xcb4013401d8146 0x1bac0c1872f0272 0x7c4036801d0eb6 0x28c003800b001e))) (q (q (w 0x1b605a86ea803b 0x68411080250355 0xec404740258392 0x240c189838902d2) (w 0x5cc3348427067e 0xf9c051815d11b6 0x23e0c1868f0a76 0x1b604783e700d9)) (q (w 0x24fc2bd8141079d 0x100c1fe859106b2 0x8c13785630b9a 0x11ec24c808f83be) (w 0x1cdc399872f109e 0x1c19b82570e2e 0x2c00781f10146 0x9a036c02700da))))) (q (q (q (q (w 0xa9c03640b5866e 0x9409b406d803a 0x1b1412286ed0902 0x2c29d801d0d3a) (w 0x7629d893b00da 0x1c00780b50ee5 0x1b400e87310016 0x14643e787a2803b)) (q (w 0x12cc3f48a3480db 0x14ec06540b585aa 0x2c14382970e6e 0x1234379806d017f) (w 0x24243800b000e 0x9429d81368197 0x96240800b048a 0x260406284bb1051))) (q (q (w 0x141406182971066 0x941a8869e818b 0x2c11880c50e66 0x2400e80a3000e) (w 0x42a012c6ef004e 0x135c14f828f05aa 0xecc0eb80c7096a 0x37628280c30462)) (q (w 0x1c27680270e5e 0x1134051801d0016 0x14ec18340ed88fa 0x13b406e86eb09da) (w 0x28c00e80070016 0x376013847d089a 0x3b4062c0c5004d 0x1c065802501ba)))) (q (q (q (w 0x96051801d0016 0x100c1fe829f070d 0x272408b80c70bc2 0x32e12b87170766) (w 0x32c062c0c50e5d 0x28c00384ed0402 0x376012800b003a 0x37405f80c70ec1)) (q (w 0x24005800709da 0x1baa05fc0a3003a 0x28c00384ed0196 0x1bcc012801d0016) (w 0x75c30c40bf817e 0x30c0c986eb08b2 0x126400380a3003a 0x2fc224802508f6))) (q (q (w 0x28c0628006818f 0x31c107801d0016 0x11ec05f84490f1a 0x2fe00e80250932) (w 0x10bc1fe83870bc1 0x1bac12383b31392 0x141406a829f0326 0x2c12b8717004e)) (q (w 0x11ec051801d000e 0x2fc24086f3004a 0x1462003c00f0822 0x1042005c29f147e) (w 0x22fa007c001116a 0x105400f401d89de 0x96159803c803f 0x152013c0070de1)))))) (q (q (q (q (q (w 0x21fa051c5490b0a 0x2fe159823d05ba 0xb22062c6e90079 0x1c444e8093008a) (w 0x2b401e40938692 0x31e25c803c815b 0x8ac44e812707c5 0x60401e40cb8f8a)) (q (w 0x37612a803c81ab 0xf2058c0b10079 0x2a401e40ed84ea 0x29e053803c8153) (w 0xf2057c0af0079 0x8f401e40fd8476 0x42e155803c8207 0xf2087c1890079))) (q (q (w 0x219c01e4113857a 0x47e15d803c822b 0xf2090c2ad0079 0x1fe401e412791da) (w 0x56e37a803c826f 0xf20b0c8ff0079 0x187401e416984d2 0x5f650c803c82e7)) (q (w 0xf202cc24500b1 0x93c01e4181854a 0x4e009803c8307 0x1d7a01ec0bf0079) (w 0x6263b280bf800e 0xb0a0c6c1f303ed 0x1ac12f4193871a 0x1b140bf86ec80d7)))) (q (q (q (w 0x67e14681a88333 0x1ee048807b05f5 0x2463fd87ab0359 0x1ce2000c0010821) (w 0x1f440cd41a1800e 0x1c3b6419b8ff6 0x1c920d5c7710353 0xb444fa41ad81ca)) (q (w 0x7417883468387 0x200ec4ef07ce 0xd8c00e41bf837e 0x9c37b401d800e) (w 0x9a0e2c221004f 0x72e36b817f82fe 0x1de20bfc6c102fd 0x1643c241b38366))) (q (q (w 0x73e00383f280b3 0x7e412d41d18502 0x76616a85a90f7a 0x7bc0c2c185004d) (w 0x5f60be802683bb 0x9a0d2c1a5004d 0x704013406980d2 0x78e05382ec8383)) (q (w 0x78a06ac0d5004d 0x9a0f1c1ab015e 0x7d607d81ef80c6 0x9a0fbc483004d) (w 0x43c01341a7834e 0x57c1f481f4821f 0x78e0d581e301ae 0x18e448806305dd))))) (q (q (q (q (w 0x7e606680d70ea1 0x9a0dbc1b7004d 0x1c3c4420194ba 0x5e3c580168407) (w 0x1bda0b4c169004d 0x1e1423c82110302 0x98c0294181815e 0x27a443981e90836)) (q (w 0x1e9420383b30522 0x202c32285e10f7a 0x3e0008505001e 0x78c0c08017004d) (w 0x3c3c440178312 0x3ac33b849f0e42 0x5c00386a10ebe 0x9fa007c1e3015a))) (q (q (w 0xc3c01340178462 0x1b3452580268303 0x78e0038721000e 0x78c0f4c0070d41) (w 0xa8448341e38a76 0x78e00781e3041f 0x5c0f1849f0e51 0x6043544017801e)) (q (w 0x1c366853b002e 0xc3c45786a0802f 0x141400780070d9a 0x5e013853b002e) (w 0x34c1be83e100c5 0x18e1f580070296 0xfac00380cd07c1 0x6ac0318026819b)))) (q (q (q (w 0x18a00bc01700c7 0x5e0c480170002 0x1ee2031c1bd004d 0x4ec33240c98192) (w 0x10c13984f10d4a 0x17e06880fd00be 0x199403e87f5004d 0x17c0ff86a50276)) (q (w 0x21c458832f0686 0x34407582c101fa 0x2bc05382ee80bf 0x9a02fc0ad00be) (w 0x59a043c0fd0d2e 0x4a4008811b075a 0xde413580430112 0x4603e84dd09b2))) (q (q (w 0x861728021004d 0x36c07080b105dd 0x2260d180268087 0x9cc05880a90c5a) (w 0x3f409e866509e2 0x2240b940db8086 0x36c34284f104e6 0x10c086805f01fa)) (q (w 0x2c404482ee81b7 0x3f427882730152 0x4413640e18086 0x1b5c0c1802101da) (w 0x4d402180db01c2 0x1a9409c86848023 0x10e06a81148043 0x4401080070d01))))))) (q (q (q (q (q (q (w 0x4e435040db80be 0x44010800701b6 0x6ec013401180be 0x36e457800080bf) (w 0xc42070c9070001 0x18c4000407980f2 0xde259803681db 0x17a2048c2970121)) (q (w 0x53c11241158a0a 0x4d618a83568253 0x9a0a5c227004d 0x8b4013414f8452) (w 0x5ce0d8802682cf 0x9a0c0c223004d 0x19c01341a3836a 0x196032802680cf))) (q (q (w 0x9a030c061004d 0x62c013419d833a 0x9e0dc80268317 0x6c627a81a508e5) (w 0x23120dac1a504d9 0x20641368305033a 0x6e612b80e505c2 0x6e078801b0499)) (q (w 0x1e020ddc2c50a91 0x4ba0dec78b000e 0x5c39a412f8102 0x18ba00bc0070d02) (w 0x6c416d8345009e 0x199417f88b6809f 0x6060c089268363 0x78e0448a4d04d9)))) (q (q (q (w 0x8ba0e3c429038d 0x7dc4c341ff853a 0x8560ce81d28427 0xb3c05bc0b70001) (w 0x41c0b182ee842f 0x4c60968131020a 0x9420b1c28f1211 0x5fc39741e183c2)) (q (w 0x8860c281b682ff 0x19e0f7806705dd 0x7060f381eb0381 0xd62021c1130085) (w 0x19404a40398072 0x1fc00a409580de 0x1fe04b809900e6 0x25e1d683ab0029))) (q (q (w 0xbba04cc0ab05dd 0x71415a411380ca 0x3ea0f3c15d061a 0x55418241eb80ce) (w 0x444087802e82ab 0x40c06e41ef889a 0x1c40a7809a81bb 0x38c4fb409b8286)) (q (w 0x40e1a081a700c2 0x44a111c127005d 0xec015406180c2 0x24e04983648077) (w 0x123424489ed0099 0x7140728078809b 0x90410a40798296 0x44e138826d03aa))))) (q (q (q (q (w 0x1c8210ac2030f2d 0x6ca112c725000e 0x13ea026c04d0c22 0x44c16541b383ee) (w 0xbba089c009058e 0x1c1b04227820a 0xf7404482c88453 0x4060728101087e)) (q (w 0x5ba115c1f712d9 0x50c1de842d0126 0xa8c17b40938012 0x10a400381008287) (w 0xcdc390410187ce 0x8b600381470202 0x734333801d0605 0x1ca43d187fb0b7e))) (q (q (w 0x51c3448101087e 0x8b41f382970852 0x7364dd82ee8203 0x19c07d80d70131) (w 0xf9c0808157019a 0x2661fd822903e2 0x1a8205ec0bd03e1 0x1c0c480bd080e)) (q (w 0x3363b280998132 0x170c1e481ad00f5 0x1ee2b385690ab6 0x8140c588eb00bd) (w 0x113404f8a5305de 0x17e0d284f70222 0x2542dc83d305dd 0x27e04c8784812b)))) (q (q (q (w 0x2560a384290129 0x41c030809b03a5 0x540398123020a 0x2540408083055e) (w 0x1d340a381030d1a 0xea403d40158012 0xbfc09e821f030e 0x10a40a380150cca)) (q (w 0x1a141fd809f002b 0x44401740738132 0x6142708093005f 0x5bc1de8379029e) (w 0xcdc33287250d1a 0x110c01880a10ef6 0x3341fd8429028e 0x14f43ca82970d0a))) (q (q (w 0x24175809900e6 0xcba039c0990f2e 0xfa415f807b9156 0xfec039800902ae) (w 0x90c0b58a5280e7 0x69402f8111089a 0x39427b877b0f0a 0x1a9414a83230e4a)) (q (w 0x18dc3fb823e80bf 0x86401a805b13b6 0xac07a859b043a 0x1734326807505fa) (w 0xc9c49685bf0ac6 0x101402f829508f6 0x1d3c3c5876507fe 0x1cc35286850042)))))) (q (q (q (q (q (w 0xae04c87970132 0xd605c80d9027d 0x241f4814d00f5 0x10a401a83e907ba) (w 0xac03986a507f6 0xae04c87970132 0x24aa01ac0070e69 0x17e0b887a9053e)) (q (w 0x175c118804b0e8e 0x1ce0a281b88097 0x1ee15b815907b5 0x1e5435284070ec9) (w 0x20601587390396 0x4bc2d185d10361 0xa1c46282e30f46 0x152014c0090052))) (q (q (w 0x164c2aa80838b06 0x130c147829f0c52 0x1aa049c50500da 0x65c02f814100ba) (w 0xd6423987470afe 0xff41c0833f13f6 0x17627982310806 0xa3c14f835f0125)) (q (w 0x11ac24b806d016a 0xcd401481090552 0x1134088805d0416 0x640c5878509e6) (w 0x14143a7878b07f6 0x57408681cb0f2a 0x11443b2802b0e72 0xd6c1e140298f2e)))) (q (q (q (w 0x1ec045406b889a 0xbbc082807b838e 0x1ae035820b0682 0x1e14279844d0222) (w 0x72c1fd80290b72 0x24015873902ba 0x4b400c82268053 0x17c08180b90e8e)) (q (w 0x32c2bf81410f0a 0xe9433289fb06b2 0xfec01483a30752 0x574086874f0f16) (w 0x1e5c3b2840307fa 0xac39c81cb0f2a 0x52c50b40298012 0x1cc072836f0412))) (q (q (w 0x1ce40ae80290e4a 0x81a014c0090056 0x17e10d83af0552 0x19408481290245) (w 0x57402f868d00de 0xc1202fc0090316 0x1f140e98287038a 0x1dc24b84a900da)) (q (w 0x41c08483c50552 0xf6403d8009000a 0x174105805f087e 0x1e54282874f0f16) (w 0x11e43cb8765021a 0x5743c2844d09e6 0xfec01587390396 0x2400c80050052))))) (q (q (q (q (w 0x3940a5862e800b 0x1aa00cc07305c2 0x6439280050b72 0xfec3c284f3089a) (w 0xac39c815d0396 0x1a14040802908f2 0x12c39240058012 0x15fc0b3814100e6)) (q (w 0x9bc49f83590cca 0x84419381df0b9a 0x4343a7878b0e72 0xff43bd84990eca) (w 0x72c3ca87650806 0x204002802b0e72 0x1621486850f2e 0xd7a00cc3290665))) (q (q (w 0x52c16d40298966 0x12025c00911aa 0xf9c115405d8fda 0xac02e803480bf) (w 0x7e40fa4005800a 0x101c35280ab129e 0x1e540af83e90eca 0xac39c8005024a)) (q (w 0xac00280eb002e 0x13dc03c8072800b 0x20743d1402b8e4a 0xa3c14f8592806b) (w 0x1e540b686a480bb 0x20a032c7650396 0x7641e5805d0652 0x158c2b087fb0fa2)))) (q (q (q (w 0x62035c505006a 0x2ec051832900a2 0x199417f83a901e2 0x663b2833b0e9e) (w 0x165c1e583290375 0x16742d281d91016 0x5042be858480a3 0x8c400d80ef00aa)) (q (w 0x5040ec80468037 0x16c1e580f50bc2 0x6c05d80a30652 0x218200dc33b00a2) (w 0x6423c8785089a 0x5d43bd801b011a 0x1ac19d80510fce 0xd4147829f0046))) (q (q (w 0x1ce40e587950a0a 0x1a14002878b0e9e 0x4343cb802b0eca 0x74a00cc73900ca) (w 0x243e2401b8012 0xd600488588057 0x2312023c009023d 0x2409040518012)) (q (w 0x196004816080ab 0xfa035c00905c9 0x24059403f8012 0x1be00482e280db) (w 0x13a039c0090261 0x240f3404f8012 0x26004816880ef 0x86431b87fd0375)))))))) (q (q (q (q (q (q (w 0x16fc03a82fd043a 0x15c02d87970336 0x1d940cd856301ea 0x843a7878b000a) (w 0x6435282950d0a 0x1a1400a878480eb 0x1e5c00c8075082e 0x1d64318764802b)) (q (w 0x6400280150f2a 0x540c78784802b 0x660158308802b 0x1e607d80a500cd) (w 0x1ce039814b02a9 0xd40a2814b0031 0xd61f380148033 0x83203dc47b0eed))) (q (q (w 0x20600a803509de 0x1e243bb80230ebd 0x57402580768107 0x1c10080828097) (w 0xd400281f109de 0x1da002c0150102 0x10aa00ac01900de 0x19442d2800b0052)) (q (w 0xb5416981d70c8a 0x1d3c3b284b50806 0x72c3ca85050f16 0x1dc406182310f2e) (w 0x19140c6400b800a 0x1ce40058684806b 0x72425b804e8017 0x13d40d28a5308de)))) (q (q (q (w 0x1e14027c44d0222 0x202c01a4081800a 0x27ac13786210c9a 0xc9c20183fd03be) (w 0x1dec10884990eca 0x141400587250102 0x1e2c3a781cb0f2a 0x1439c87710f2e)) (q (w 0x1dc402c87948017 0x7c0744035800a 0x284352866504b2 0xfec3b280db07de) (w 0xbac28a853d0a0a 0x143b88797052e 0x2e00580350d0a 0x1d9200fc04f0e49))) (q (q (w 0x146c32087d70f76 0x141400580050ee2 0x7a027c797006a 0x178401b838f00a6) (w 0x8c3dd88730ef6 0x13c14787650766 0x2c00287710e9e 0x1ce43cb80350a0a)) (q (w 0x5dc18b40378f0a 0x16dc2b6800301fe 0x30c06082d70abe 0x5ec3cd81fb04fa) (w 0x1e943de83f7019e 0x1d3c323863b0aaa 0xee420d85050f16 0x172001c0050ee2))))) (q (q (q (q (w 0x33c16a85ef1382 0x141411880c30192 0x1dec00f83b90836 0x1e2c00183d10a36) (w 0xd4282800b0d0a 0xdc3cb87850e72 0x1d2001c0050ee2 0xe00180350016)) (q (w 0x1aac0ed81150b31 0x2443de85c302c6 0x15842b487fb0a9e 0xa5c07881e10ac6) (w 0x6e0a5801a8017 0x1e54002820f0ee1 0x1d943cb87390396 0x46c0ee401f8d4a))) (q (q (w 0x4ac037802b0602 0xc0411040358232 0x21402880730056 0x4443c240378092) (w 0xd401581c10093 0x253c07b80370232 0x182c43240358156 0xde1d9877b064e)) (q (w 0xd2027c0050ee2 0x57c21980a500ce 0xd639c8003002a 0x57c03c80ab089d) (w 0x1542028c0030e72 0x9bc310864d03e6 0x8c0ef828f053e 0x84402783270932)))) (q (q (q (w 0x1e2c3a780350ef6 0x1e543cb85050eca 0x7c02887390396 0x1dc405b8764803f) (w 0x7c3cb82cf000a 0x20844be401f8e4a 0x6d43c2403590ca 0xc00f82e101a2)) (q (w 0xecc4648796809f 0x40278739052e 0x14600287710eca 0xdc0c2804900c5) (w 0x253c044826d00d6 0x143b88001052e 0x3e400f800301a2 0x55c00f80d100f2))) (q (q (w 0x14435287970006 0xe3b2804f0e72 0x7e17a87e30fb9 0xde3ca81cb0e71) (w 0xc00380050ed9 0x13e070873c8093 0x12400181bf017d 0x1d7c076878880a3)) (q (w 0x1440f4800280a7 0x40e7876680a3 0x1400180598352 0x1cc429d801480bb) (w 0x14ec03b4005800a 0x14ec00a805080cf 0xa037c72f0006 0x1c82002c051000a)))))) (q (q (q (q (q (w 0x19c02582c7096a 0x1c00b87350a76 0xc028806f000a 0x5e05f8002800b) (w 0x7a025c3670e41 0xfc08981d50052 0xe41b6800b0172 0x174c4ae8233046a)) (q (w 0xa5c20e89fb0b36 0x218c1fe84030766 0x18da005c5050062 0x15c02d88a30386) (w 0x5e432286510b4a 0x7e282829703ae 0x7b4297809d08d5 0x4140968123058e))) (q (q (w 0x614038809b00c2 0x2c00f80b9007e 0x1e2421984390a0a 0x95c278821303fa) (w 0x198c0a381f70096 0x1e0401880a10eee 0xfec14b80070e92 0x144001801710c6)) (q (w 0x2e024805d000a 0x1a0410b80d10e41 0xfb40ab80790f12 0x2c00b80070d02) (w 0xc02880050092 0xbdc31180ee8007 0x1cc2002c5bf0ac6 0x5fc3b3400b8332)))) (q (q (q (w 0x2e0058772802f 0xe5200dc1c50035 0x1b4020401f80d6 0x9e044802700c6) (w 0xc600181ef0f09 0xfe001810b01b9 0x43c0fb80030445 0xc05840418006)) (q (w 0x12e00180fc8093 0x11a028c003018d 0xc02a40478006 0x15e001812680ab) (w 0x2a202dc003026d 0xc062405d8006 0x19e00180a680c7 0x2ba035c00302b5))) (q (q (w 0xc032406d8006 0x1be00180ac80cb 0xf2009c0030025 0xc012403d8006) (w 0x1c60018182804b 0x3a039c003021d 0xc008400f8006 0x1d600180d48023)) (q (w 0x5f203bc0030509 0xc02140798006 0x20600180868087 0x7fa001c0030011) (w 0x1cd2004c6a50042 0x1f401940858342 0x17e02f87848067 0x1cc02f844d005d))))) (q (q (q (q (w 0x1cbc3f68764805f 0x1cd43f6878480bf 0x19941d5823880fb 0x51c20c84450882) (w 0x2432a853d01e6 0x3ac1f782eb059e 0x1d9414084110186 0x4740c040098ee2)) (q (w 0x3cc3508663008e 0x38404280c3059e 0x10e434081ab0312 0x804454853b0876) (w 0x10426d82870366 0x1cc018800703ee 0x21e3cb8041805e 0x21a044c13b1149))) (q (q (w 0x1fa020c0410406 0x12417780e30066 0x174030874d012e 0x892019c1510852) (w 0x39402840418082 0x1c417381e280a3 0x3b43528049008e 0x1dc4020818900f2)) (q (w 0x1a82023c797005e 0x9c03881ab00a6 0x4c017804703ee 0x4e020807900e6) (w 0x1cc4038804f0d29 0x13c40fb8003004e 0x4c01781890062 0x1040398079050e)))) (q (q (q (w 0x9e04080708027 0xbe27b804b01cd 0x940a2802b0609 0x52c03a81b68057) (w 0x4c00387768063 0x11e16380508083 0x1a12027c0130eed 0x19c0f5400f801e)) (q (w 0x1461f4814d01a6 0xdcc03281a50d8d 0x18c17783bf01be 0x12c27b80810086) (w 0x67402a40538026 0x12c0218053003e 0x10242008192803f 0xb3c41283e50286))) (q (q (w 0x3ac010829d0087 0x1a943a7878b0a0a 0x4e402140538e4a 0x1042021c29d0a0a) (w 0x1ce202ac3cd0502 0x1440d5400f801e 0x1a0202ec68500a3 0x14602e800700a2)) (w 0x4d416185d113b5 0xf1c20283ff0ace 0xa64028885b00ee 0x5d864e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8322211925),(1,135252883775671),(2,1030040468375652695859838320665),(3,2040039),(4,9150548900703545778201),(5,117656066375744),(6,136903560454228),(7,16643522584),(8,12281454625),(9,229),(10,17181450397),(11,8322187328),(12,140750441906333),(13,12953534641),(14,16711901399),(15,16980304055),(16,1116978479695929377),(17,572025878931538005),(18,12953559197),(19,14429905053),(20,2576175538225186111841110736715820),(21,106114684649629),(22,68726255427613),(23,14429904959),(24,106114483273864),(25,9335020880782249140369),(26,314474552636884616840235859990),(27,16644014144),(28,262470492037476332793661702193),(29,435607954788752551008007783663477574541318),(30,137451907014813),(31,12550701213),(32,2039908),(33,2576175536713290845951690092552217),(35,136903627563071),(36,1286277),(37,1499315),(38,68913457672970925689708609),(39,1884260),(40,704536),(41,614073271366297258852719534105),(42,16644014167),(43,15235252388),(44,16711860348),(45,136353871831094),(46,285878858438457493750861861948819002776200013232398365),(47,14429093952),(52,10268844169),(53,16577429668),(54,1253509),(55,1286297),(56,1286278),(58,1417381),(59,484618588364569441975596128628289418010649),(61,15436906601),(62,15436800064),(65,126459139039324),(66,1572928),(68,11806208975238779346961),(71,11602063189908546967598349053463435028887358373913),(75,14631444625),(94,16711868540),(129,127008022601863),(139,563005484933226578),(153,8818534577912403320992),(164,118757524643975),(178,21104029996757999467943174895263260718),(185,11879637157),(196,84),(200,4686036000206823792700),(202,4612235516961259929629),(207,15089999660526313381934),(209,15637815461),(210,15503646887),(211,15503515783),(212,16711860310),(213,1753174),(215,1112493574183149725),(222,107),(226,12953460911),(230,7969714099904673005700),(232,2072790),(239,229256563826773),(242,38388006954236044078727216),(264,16644866153),(266,126),(311,1873556825593995332),(324,38388006913682204204130352),(413,153935319080967),(428,15053020595190753755202),(442,16040706239),(459,16040730798),(484,11806488200064608182289),(488,1711437685778587740),(520,2064508),(535,4612235513112969232461),(644,1711436585125814331),(690,3449113),(723,13577375654783513796655),(777,3416421),(789,37783433354935644885319712),(810,38388006882169101775986713),(907,1491011),(981,3416445),(990,3383679),(1000,3416405),(1006,1720444885033402430),(1014,16711868609),(1048,3449161),(1055,11806488200064608370720),(1067,1711436586065338413),(1081,4612235516961729716306),(1140,15436791891),(1149,14020088513048594620445),(1162,1135033560404074557),(1183,1477237856945774609),(1196,140750441922748),(1203,999917878492004445),(1210,11806208975238779346969),(1318,136351724003460),(1321,9076843046387410387110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711032 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x17201dc33b0075 0x15843e886130f7a 0x20fc10c803b0ac6 0x1a94010876512ea) (w 0xbac1e486650066 0x1e2c3bd871701d6 0x14439282cf0822 0xcc35240218026)) (q (w 0xc9c49f80770cca 0x184c41885650eca 0x842df85c10fa2 0x1dec38b805105d6) (w 0x1dec23d80130822 0x14c02840218026 0x1e1408180708067 0xa201dc3c90cca))) (q (q (w 0x1f7442b83d10a12 0x16f42df87bd0f56 0xec014c4990a0a 0x1c9416780330eca) (w 0x1c5c010877b0f16 0x7c010c01300a2 0x9c352401f8822 0x44017862b053a)) (q (w 0x4c3bd84990a0a 0x13200fc021003e 0x25c4b340218026 0x198c0418429028e) (w 0xa402183c90d42 0x1c16781890042 0xf9c27f8479003a 0x14400f80bd09de)))) (q (q (q (w 0x1c02787210026 0x1200ec717003e 0x1a7c14e88fb0f56 0x4c008804b0eba) (w 0x145448a862a800b 0x1402384990a0a 0x14142778007004e 0x7c00e8011017a)) (q (w 0x6a43b8800580a2 0x2f401b8005800a 0x1cca005c0050016 0x46009877b0fda) (w 0x1439c800700f9 0xc9c016808e803b 0x1e2c392821100be 0x1c5c028801d0fda))) (q (q (w 0x2c00280110932 0xb434a401d8026 0x46008872f004e 0x95c00887ed00b5) (w 0x6ac005801d000a 0xf340e88410800b 0x1bc342400b800a 0x1a9420380228023)) (q (w 0x2c3bd87650022 0x1bc34040118026 0x73200ec011000e 0x534034806d0292) (w 0x224331868107da 0x1d7c35089150052 0x2c28a82cf037a 0x740278721000e))))) (q (q (q (q (w 0x4638b8011000e 0x141e680090e49 0xf3402c40098022 0x11ec0f2401d800a) (w 0xa340b280390966 0x106c20e81bd059e 0xe200fc0050caa 0x7c1448035046e)) (q (w 0x1954217841d0836 0x1040de875f11d2 0x1c00283cd0186 0x4438b87210a0a) (w 0x26004801d000e 0x60028001002d 0xfec1ba83970265 0x11443983ef08ee))) (q (q (w 0x69c02b806b0062 0x1c418281c900ea 0x126428283cd0056 0x143b283b30ef6) (w 0x46009802502a6 0x13840d1817314a5 0xc0401e81af007e 0x1e1400881c50036)) (q (w 0x65435280250032 0x3ac24c87650766 0x1400787390ef6 0x4c00480010a0a) (w 0xb400a86a0801f 0x21429d87770ebe 0x3c00980070002 0x15400240018012)))) (q (q (w 0x9cc0248a4c8013 0x1a943c284f5034a 0x1d941d98117080e 0x1dec000804b000a) (w 0x642004c0130012 0x18841ac85a7033e 0x10bc03d83fd04de 0x20c24c832703be)) (q (w 0x1c0de87490eee 0x341d9800b0a0a 0x1400483cd0002 0xb844ac40058026) (w 0x24278853b0006 0x85400280850002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h51 h56 h58 h59 h64 h74 h79 h92 h100 h106 h112 h120 h122 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2711032 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1156 85),Z2339,Z3752⟩,⟨(R u79 Z334 79),(R u85 Z1487 85),Z2682,(R Z3933 u51 51)⟩,⟨(R (R Z642 u5 5) u15 15),Z1641,(R (R Z3104 u92 92) u122 122),Z4036⟩,⟨Z920,Z1958,Z3488,(R Z4148 u51 51)⟩⟩,⟨⟨(R u65 Z62 65),Z1213,(R (R Z2406 u15 15) u48 48),Z3827⟩,⟨(R u74 (R u65 Z437 65) 74),Z1519,(R u56 Z2768 56),(R Z3954 u51 51)⟩,⟨(R u74 Z716 74),Z1712,(R Z3205 u122 122),(R Z4058 u51 51)⟩,⟨Z969,(R u101 Z2000 101),Z3566,Z969⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1274 121),(R u112 Z2484 112),Z3876⟩,⟨Z521,Z1546,(R u56 Z2872 56),(R Z3996 u106 106)⟩,⟨(R (R Z801 u15 15) u48 48),Z1811,Z3318,(R Z4082 u106 106)⟩,⟨(R Z1041 u92 92),(R Z2112 u106 106),Z3616,(R Z1041 u92 92)⟩⟩,⟨⟨Z173,(R (R Z1366 u28 28) u59 59),Z2580,Z3908⟩,⟨(R u79 Z555 79),(R u79 Z1585 79),(R u121 Z2939 121),(R Z4017 u20 20)⟩,⟨(R u112 Z823 112),(R u101 Z1894 101),Z3432,(R Z4118 u106 106)⟩,⟨(R u85 Z1103 85),Z2220,Z3707,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1167 85),Z2349,Z3767⟩,⟨(R u79 Z346 79),Z1501,(R u37 (R u21 Z2716 21) 37),(R Z3939 u127 127)⟩,⟨(R u79 Z648 79),(R Z1655 u92 92),(R u57 Z3112 57),Z4042⟩,⟨Z924,(R u37 Z1970 37),Z3500,(R (R Z4153 u51 51) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),Z1220,(R u112 (R u79 Z2415 79) 112),Z3832⟩,⟨(R u74 Z491 74),Z1530,Z2798,(R Z3960 u127 127)⟩,⟨(R u79 Z771 79),(R u36 Z1727 36),(R Z3210 u122 122),(R Z4064 u127 127)⟩,⟨Z980,(R u56 (R u36 Z2030 36) 56),Z3572,Z980⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1310 u28 28) u58 58),Z2488,Z3880⟩,⟨(R u79 Z539 79),Z1554,(R (R u56 Z2885 56) u64 64),Z4002⟩,⟨(R u79 Z808 79),(R u36 Z1822 36),Z3325,(R Z4089 u51 51)⟩,⟨(R u85 Z1060 85),(R (R Z2142 u10 10) u58 58),Z3651,(R u85 Z1060 85)⟩⟩,⟨⟨Z184,Z1384,(R Z2592 u122 122),Z3918⟩,⟨Z562,(R Z1601 u127 127),(R u121 Z2944 121),(R Z4021 u20 20)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R Z1904 u69 69) 101),Z3437,(R (R Z4123 u106 106) u127 127)⟩,⟨(R u85 Z1107 85),(R u112 Z2256 112),Z3713,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1171 85),Z2365,Z3775⟩,⟨Z378,Z1510,(R u101 (R u85 Z2742 85) 101),Z3944⟩,⟨Z691,(R u37 (R u1 Z1666 1) 37),(R u121 Z3138 121),Z4048⟩,⟨Z930,Z1983,Z3519,(R Z4160 u127 127)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1239 57),(R u112 Z2466 112),Z3841⟩,⟨(R u74 Z502 74),Z1537,(R u56 Z2814 56),Z3984⟩,⟨(R u79 Z775 79),Z1757,(R (R Z3236 u59 59) u64 64),Z4069⟩,⟨Z1016,Z2064,Z3578,Z1016⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1314 u10 10) u28 28) u58 58),Z2541,Z3885⟩,⟨(R u79 Z544 79),Z1562,(R u57 Z2926 57),Z4007⟩,⟨(R u112 (R u79 Z812 79) 112),(R (R u36 Z1842 36) u44 44),Z3333,(R Z4098 u60 60)⟩,⟨(R u85 Z1069 85),(R (R Z2191 u44 44) u59 59),Z3656,(R u85 Z1069 85)⟩⟩,⟨⟨Z287,(R Z1390 u92 92),Z2643,Z3923⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z1614,(R u121 Z3029 121),(R (R Z4027 u20 20) u51 51)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1911 37),Z3447,(R Z4130 u60 60)⟩,⟨(R u21 Z1130 21),(R u37 Z2278 37),Z3719,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z1191 56),Z2382,Z3782⟩,⟨Z404,Z1514,(R u56 Z2764 56),Z3948⟩,⟨(R u74 Z698 74),(R u101 (R u65 Z1692 65) 101),(R (R Z3180 u58 58) u64 64),Z4052⟩,⟨(R (R Z959 u20 20) u51 51),(R u101 Z1995 101),Z3525,(R Z4167 u127 127)⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1251 57),(R u112 Z2478 112),Z3868⟩,⟨Z512,Z1541,(R (R Z2856 u120 120) u127 127),Z3988⟩,⟨Z789,(R u36 Z1774 36),(R u112 Z3306 112),(R Z4076 u60 60)⟩,⟨(R Z1037 u92 92),(R u57 Z2076 57),Z3610,(R Z1037 u92 92)⟩⟩,⟨⟨Z152,Z1353,(R Z2562 u58 58),Z3901⟩,⟨Z548,(R Z1577 u15 15),(R u121 Z2935 121),Z4013⟩,⟨Z817,(R u37 (R Z1888 u5 5) 37),Z3375,(R Z4102 u127 127)⟩,⟨(R u21 Z1082 21),Z2205,Z3666,(R u21 Z1082 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1447,Z2647,Z3927⟩,⟨(R u74 Z606 74),(R Z1630 u64 64),(R Z3099 u122 122),(R Z4032 u20 20)⟩,⟨Z901,(R u101 Z1934 101),Z3469,Z4142⟩,⟨(R u21 Z1142 21),Z2325,Z3742,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1157 85),Z2346,Z3754⟩,⟨(R u79 Z335 79),(R u85 Z1488 85),Z2688,Z3934⟩,⟨(R (R Z644 u5 5) u15 15),Z1647,Z3105,Z4037⟩,⟨Z921,(R u37 Z1959 37),Z3491,(R Z4149 u51 51)⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),Z1214,(R u112 Z2409 112),Z3828⟩,⟨(R u74 (R u65 Z441 65) 74),Z1524,Z2770,Z3955⟩,⟨Z721,(R u36 Z1723 36),(R Z3206 u122 122),Z4059⟩,⟨Z970,Z2011,Z3568,Z970⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1277 121),(R u112 Z2485 112),Z3877⟩,⟨Z522,Z1547,(R (R u56 Z2880 56) u64 64),Z3997⟩,⟨(R u79 Z805 79),(R Z1812 u100 100),Z3319,Z4083⟩,⟨(R u21 Z1044 21),(R (R Z2138 u44 44) u58 58),Z3618,(R u21 Z1044 21)⟩⟩,⟨⟨Z175,(R Z1367 u59 59),(R Z2588 u122 122),(R Z3911 u51 51)⟩,⟨(R u79 Z556 79),(R u79 Z1587 79),(R u121 Z2940 121),(R Z4018 u20 20)⟩,⟨Z830,(R u101 Z1895 101),Z3433,(R Z4119 u106 106)⟩,⟨(R u85 Z1104 85),Z2221,Z3708,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1168 85),(R Z2353 u48 48),Z3769⟩,⟨(R Z349 u69 69),Z1503,(R u37 (R u21 Z2719 21) 37),Z3941⟩,⟨(R Z669 u69 69),Z1656,(R u57 Z3117 57),(R Z4043 u51 51)⟩,⟨Z925,(R u37 Z1971 37),Z3501,(R Z4156 u60 60)⟩⟩,⟨⟨(R u65 Z67 65),Z1222,(R u112 (R u79 Z2417 79) 112),Z3833⟩,⟨(R u74 Z496 74),Z1532,(R Z2802 u120 120),(R Z3981 u20 20)⟩,⟨(R u79 Z772 79),(R u36 Z1728 36),(R (R Z3232 u59 59) u64 64),Z4065⟩,⟨Z981,(R u112 Z2046 112),Z3574,Z981⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1311 u10 10) u28 28) u58 58),(R Z2511 u51 51),Z3881⟩,⟨Z541,Z1557,(R u57 Z2923 57),(R Z4003 u51 51)⟩,⟨(R u79 Z809 79),(R u36 Z1825 36),Z3327,(R Z4090 u51 51)⟩,⟨(R u85 Z1062 85),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3652,(R u85 Z1062 85)⟩⟩,⟨⟨Z262,Z1385,(R Z2593 u122 122),Z3920⟩,⟨Z565,Z1606,(R (R u121 Z2945 121) u122 122),(R (R Z4023 u20 20) u106 106)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1905,Z3439,Z4125⟩,⟨(R u85 Z1109 85),Z2259,Z3715,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1180,(R u112 Z2369 112),Z3776⟩,⟨Z400,Z1511,(R u101 (R u85 Z2745 85) 101),Z3945⟩,⟨(R Z694 u10 10),(R u37 (R u1 Z1672 1) 37),(R Z3155 u127 127),(R Z4049 u127 127)⟩,⟨Z932,(R u101 Z1985 101),Z3521,(R Z4161 u127 127)⟩⟩,⟨⟨Z88,(R u57 Z1242 57),(R u112 Z2467 112),Z3854⟩,⟨(R (R u74 Z507 74) u106 106),Z1538,(R u56 Z2815 56),Z3985⟩,⟨(R u79 Z776 79),(R (R Z1760 u100 100) u106 106),(R Z3237 u59 59),Z4071⟩,⟨Z1021,(R u57 Z2067 57),Z3579,Z1021⟩⟩,⟨⟨Z139,(R u74 Z1331 74),Z2548,Z3886⟩,⟨(R u79 Z545 79),Z1566,(R u57 Z2927 57),Z4008⟩,⟨(R u112 (R u79 Z813 79) 112),(R (R u36 Z1843 36) u44 44),Z3337,Z4099⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2193 u44 44) u59 59),Z3661,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z288,(R Z1391 u92 92),Z2644,Z3924⟩,⟨(R (R Z590 u28 28) u44 44),Z1620,(R u121 Z3039 121),(R Z4028 u20 20)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1913 37),Z3454,Z4131⟩,⟨(R u21 Z1131 21),(R u37 Z2287 37),Z3722,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 Z1192 56),Z2394,Z3783⟩,⟨Z405,Z1515,(R u56 Z2765 56),(R Z3950 u106 106)⟩,⟨(R u74 Z702 74),(R u101 (R u65 Z1698 65) 101),(R (R Z3181 u58 58) u64 64),(R Z4054 u106 106)⟩,⟨(R (R Z960 u20 20) u51 51),(R u101 Z1996 101),Z3543,(R (R Z960 u20 20) u51 51)⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1265 121),(R u112 Z2480 112),Z3873⟩,⟨Z515,Z1543,(R u56 Z2863 56),Z3990⟩,⟨Z791,Z1783,(R u112 Z3309 112),Z4077⟩,⟨Z1038,(R u57 Z2080 57),Z3613,Z1038⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1363 u28 28) u59 59),(R Z2563 u58 58),Z3902⟩,⟨(R u79 Z550 79),Z1580,(R u121 Z2936 121),Z4014⟩,⟨(R u112 Z818 112),(R u101 Z1889 101),Z3395,(R Z4114 u106 106)⟩,⟨(R u21 Z1083 21),Z2217,Z3668,(R u21 Z1083 21)⟩⟩,⟨⟨Z300,(R u21 Z1449 21),(R u56 (R u36 Z2659 36) 56),(R Z3929 u106 106)⟩,⟨(R Z616 u92 92),(R (R Z1631 u28 28) u64 64),(R (R Z3100 u92 92) u122 122),(R (R Z4033 u20 20) u127 127)⟩,⟨Z903,(R u101 Z1937 101),Z3470,(R Z4145 u60 60)⟩,⟨(R u21 Z1144 21),Z2329,Z3746,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1159 85),Z2347,Z3756⟩,⟨(R u79 Z343 79),Z1496,(R (R Z2694 u100 100) u120 120),(R Z3937 u60 60)⟩,⟨(R u79 Z645 79),(R Z1653 u92 92),(R u57 Z3106 57),(R Z4039 u106 106)⟩,⟨Z922,(R u37 Z1960 37),Z3495,(R (R Z4151 u51 51) u60 60)⟩⟩,⟨⟨(R u65 Z64 65),Z1216,(R u112 (R u79 Z2412 79) 112),Z3829⟩,⟨(R u74 Z486 74),Z1527,Z2796,(R Z3958 u60 60)⟩,⟨(R u79 Z762 79),(R u36 Z1724 36),(R Z3207 u122 122),(R Z4062 u60 60)⟩,⟨Z971,(R u56 (R u36 Z2017 36) 56),Z3569,Z971⟩⟩,⟨⟨(R u65 Z118 65),Z1288,(R u112 Z2486 112),Z3878⟩,⟨Z528,Z1550,(R (R u56 Z2881 56) u64 64),Z3998⟩,⟨(R u79 Z806 79),(R Z1813 u100 100),Z3321,Z4087⟩,⟨(R u21 Z1050 21),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3619,(R u21 Z1050 21)⟩⟩,⟨⟨Z179,Z1378,(R Z2589 u122 122),(R Z3915 u60 60)⟩,⟨(R u79 Z557 79),(R u79 Z1591 79),(R u121 Z2941 121),(R Z4019 u20 20)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1896 101),Z3434,(R (R Z4121 u60 60) u106 106)⟩,⟨(R u85 Z1105 85),Z2222,Z3710,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1169 85),(R u112 Z2358 112),Z3773⟩,⟨Z353,Z1504,(R u37 (R u21 Z2720 21) 37),Z3942⟩,⟨Z671,(R Z1657 u92 92),(R u57 Z3118 57),Z4044⟩,⟨Z927,(R u37 Z1972 37),Z3505,(R Z4157 u60 60)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1225,(R u79 Z2421 79),Z3835⟩,⟨(R u74 Z497 74),Z1533,(R Z2803 u120 120),(R Z3982 u20 20)⟩,⟨(R u79 Z773 79),Z1729,(R (R Z3233 u59 59) u64 64),Z4066⟩,⟨Z982,(R u112 Z2052 112),Z3575,Z982⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1312 u10 10) u28 28) u58 58),(R u121 Z2516 121),Z3882⟩,⟨Z542,Z1558,(R u57 Z2924 57),(R Z4004 u51 51)⟩,⟨(R u112 (R u79 Z810 79) 112),(R u36 Z1828 36),Z3328,Z4093⟩,⟨(R u85 Z1065 85),Z2170,Z3653,(R u85 Z1065 85)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1388 u92 92),Z2641,Z3921⟩,⟨Z570,Z1608,(R u121 Z3027 121),(R Z4024 u20 20)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1907 37),Z3443,(R Z4126 u51 51)⟩,⟨(R u85 Z1111 85),(R u112 Z2268 112),Z3716,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1182,(R u112 Z2370 112),Z3778⟩,⟨Z401,Z1512,(R u101 (R u85 Z2746 85) 101),Z3946⟩,⟨(R Z696 u10 10),(R u37 (R u1 Z1677 1) 37),Z3158,Z4050⟩,⟨Z934,(R u101 Z1986 101),Z3522,(R Z4165 u60 60)⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1245 57),(R u112 Z2473 112),Z3861⟩,⟨(R (R u74 Z509 74) u106 106),Z1539,(R u56 Z2816 56),Z3986⟩,⟨Z777,Z1765,(R u112 Z3302 112),(R Z4072 u51 51)⟩,⟨Z1028,(R u57 Z2070 57),Z3602,Z1028⟩⟩,⟨⟨Z141,(R (R Z1336 u92 92) u122 122),Z2551,Z3899⟩,⟨Z546,Z1571,(R u57 Z2928 57),(R Z4011 u60 60)⟩,⟨Z815,(R (R u36 Z1844 36) u44 44),Z3339,Z4100⟩,⟨Z1076,(R (R Z2194 u44 44) u59 59),Z3663,Z1076⟩⟩,⟨⟨Z290,(R Z1392 u92 92),Z2645,Z3925⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),(R (R Z1628 u28 28) u64 64),(R u121 Z3040 121),(R Z4029 u20 20)⟩,⟨Z883,(R u37 Z1915 37),Z3456,(R Z4132 u127 127)⟩,⟨(R u21 Z1133 21),(R u37 Z2291 37),Z3724,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z1197 56),Z2399,Z3823⟩,⟨(R Z429 u10 10),Z1516,(R u56 Z2766 56),Z3951⟩,⟨(R u74 Z714 74),(R u101 (R u65 Z1703 65) 101),(R Z3183 u58 58),Z4055⟩,⟨Z967,(R u101 Z1997 101),Z3563,Z967⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1268 121),(R u112 Z2482 112),Z3874⟩,⟨Z516,Z1544,(R u56 Z2866 56),Z3992⟩,⟨Z794,(R Z1791 u51 51),(R (R Z3312 u120 120) u127 127),(R Z4078 u127 127)⟩,⟨(R Z1039 u92 92),(R u121 Z2102 121),Z3614,(R Z1039 u92 92)⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1364 u28 28) u59 59),(R Z2565 u58 58),Z3905⟩,⟨(R u79 Z551 79),(R u79 Z1582 79),(R u121 Z2937 121),(R Z4015 u127 127)⟩,⟨(R u112 Z819 112),(R u101 Z1890 101),Z3399,(R Z4116 u106 106)⟩,⟨(R u21 Z1085 21),Z2218,Z3670,(R u21 Z1085 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u21 Z1461 21),Z2675,Z3930⟩,⟨Z618,(R (R Z1632 u28 28) u64 64),(R (R Z3101 u92 92) u122 122),Z4034⟩,⟨(R Z904 u20 20),(R u101 Z1940 101),Z3473,Z4146⟩,⟨(R u21 Z1145 21),Z2335,Z3747,(R u21 Z1145 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1166 85),Z2348,Z3763⟩,⟨(R u79 Z344 79),Z1500,(R u37 (R u21 Z2710 21) 37),Z3938⟩,⟨(R u79 Z647 79),(R Z1654 u92 92),(R u57 Z3111 57),Z4040⟩,⟨Z923,(R u37 Z1969 37),Z3496,(R Z4152 u51 51)⟩⟩,⟨⟨(R u65 Z65 65),Z1219,(R u112 Z2413 112),Z3830⟩,⟨(R u74 Z488 74),Z1529,Z2797,Z3959⟩,⟨(R u79 Z764 79),(R u36 Z1726 36),(R Z3209 u122 122),Z4063⟩,⟨Z972,(R u56 (R u36 Z2023 36) 56),Z3570,Z972⟩⟩,⟨⟨(R u65 Z125 65),Z1293,(R u112 Z2487 112),Z3879⟩,⟨Z532,Z1553,(R (R u56 Z2884 56) u64 64),Z4001⟩,⟨(R u112 (R u79 Z807 79) 112),(R Z1814 u100 100),Z3322,Z4088⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3620,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z181,Z1381,(R Z2591 u122 122),(R Z3917 u127 127)⟩,⟨Z558,(R u79 Z1596 79),(R u121 Z2943 121),(R Z4020 u20 20)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1898 101),Z3436,(R Z4122 u106 106)⟩,⟨(R u85 Z1106 85),(R u112 Z2255 112),Z3712,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1170 85),(R u112 Z2359 112),Z3774⟩,⟨Z377,Z1507,(R u101 (R u85 Z2736 85) 101),(R Z3943 u20 20)⟩,⟨Z687,(R Z1658 u92 92),(R u121 Z3137 121),(R Z4047 u60 60)⟩,⟨Z929,(R u37 Z1974 37),Z3517,Z4158⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1235,(R u112 Z2462 112),Z3840⟩,⟨(R u74 Z499 74),Z1536,Z2806,Z3983⟩,⟨(R u79 Z774 79),Z1732,(R (R Z3234 u59 59) u64 64),(R Z4068 u106 106)⟩,⟨Z983,(R (R Z2060 u100 100) u120 120),Z3577,Z983⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1313 u10 10) u58 58),Z2537,Z3883⟩,⟨(R u79 Z543 79),Z1560,(R u57 Z2925 57),Z4006⟩,⟨(R u79 Z811 79),(R (R u36 Z1839 36) u44 44),Z3331,(R Z4097 u60 60)⟩,⟨(R u85 Z1066 85),Z2188,Z3654,(R u85 Z1066 85)⟩⟩,⟨⟨Z284,(R Z1389 u92 92),Z2642,(R Z3922 u20 20)⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z1609,(R u121 Z3028 121),(R Z4026 u20 20)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1910 37),Z3445,Z4127⟩,⟨Z1128,(R (R Z2273 u100 100) u106 106),Z3718,Z1128⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1190,(R u112 Z2371 112),Z3780⟩,⟨Z403,Z1513,Z2753,Z3947⟩,⟨(R Z697 u10 10),(R u37 (R u1 Z1678 1) 37),(R (R Z3179 u58 58) u64 64),Z4051⟩,⟨Z936,(R u101 Z1987 101),Z3524,(R (R Z4166 u60 60) u127 127)⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1248 57),(R u112 Z2474 112),Z3866⟩,⟨(R (R u74 Z510 74) u106 106),Z1540,Z2851,Z3987⟩,⟨Z788,(R u36 Z1770 36),Z3303,Z4073⟩,⟨(R Z1036 u92 92),(R u57 Z2074 57),Z3608,(R Z1036 u92 92)⟩⟩,⟨⟨(R u36 Z150 36),Z1341,Z2557,(R Z3900 u20 20)⟩,⟨Z547,(R Z1574 u15 15),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4012 u60 60)⟩,⟨(R u112 Z816 112),(R u37 Z1873 37),Z3341,(R Z4101 u127 127)⟩,⟨(R u21 Z1081 21),(R (R Z2195 u44 44) u59 59),Z3665,(R u21 Z1081 21)⟩⟩,⟨⟨Z291,Z1393,Z2646,Z3926⟩,⟨(R u74 Z595 74),(R (R Z1629 u28 28) u64 64),(R u121 Z3041 121),(R (R Z4031 u20 20) u60 60)⟩,⟨Z900,(R u101 Z1933 101),Z3458,(R Z4141 u51 51)⟩,⟨(R u21 Z1140 21),Z2299,Z3733,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 Z1202 56),(R (R Z2404 u15 15) u48 48),Z3826⟩,⟨(R u74 (R u65 Z434 65) 74),Z1518,(R u56 Z2767 56),Z3953⟩,⟨(R u74 Z715 74),(R u101 (R u65 Z1704 65) 101),(R (R Z3184 u58 58) u64 64),Z4057⟩,⟨Z968,(R u101 Z1998 101),Z3564,Z968⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1271 121),(R u112 Z2483 112),Z3875⟩,⟨Z520,Z1545,(R u56 Z2869 56),(R Z3995 u106 106)⟩,⟨(R (R Z799 u15 15) u48 48),Z1808,Z3317,(R Z4081 u106 106)⟩,⟨(R Z1040 u92 92),(R u121 Z2106 121),Z3615,(R Z1040 u92 92)⟩⟩,⟨⟨Z172,(R (R Z1365 u28 28) u59 59),(R Z2567 u58 58),(R Z3907 u106 106)⟩,⟨Z554,Z1584,(R u121 Z2938 121),(R Z4016 u127 127)⟩,⟨(R u112 Z822 112),(R u101 Z1891 101),Z3410,(R (R Z4117 u51 51) u106 106)⟩,⟨(R u21 Z1086 21),Z2219,Z3680,(R u21 Z1086 21)⟩⟩,⟨⟨Z333,(R u85 Z1475 85),Z2677,Z3932⟩,⟨(R (R Z639 u5 5) u15 15),Z1636,(R (R Z3102 u92 92) u122 122),Z4035⟩,⟨(R Z906 u20 20),Z1957,Z3475,(R Z4147 u127 127)⟩,⟨Z1154,Z2336,Z3749,Z1154⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
