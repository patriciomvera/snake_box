import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2715324 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819226791) (lf 123709890978005) (lf 3375413)) (node (lf 792713258540826760) (lf 12685107355) (lf 15504023779) (lf 3178861)) (node (lf 118209782161559) (lf 125907840311429) (lf 17114718415) (lf 138548935098396)) (node (lf 125905692598437) (lf 14027448465) (lf 14093884496544365527102) (lf 15772319828))) (node (node (lf 13221568645) (lf 1466419) (lf 9298167940976811344076) (lf 3547567)) (node (lf 29138736029715) (lf 8389107741) (lf 129757741613220) (lf 3416479)) (node (lf 84122707067016) (lf 1035941177349128326) (lf 1007699) (lf 14362673238)) (node (lf 96218610196615) (lf 1744981) (lf 141304358969569) (lf 16644833376))) (node (node (lf 11208351879) (lf 11363464594523139899412) (lf 15101321435) (lf 3473749)) (node (lf 99516339626131) (lf 8523341879) (lf 197919140266084) (lf 123154966773776)) (node (lf 990878240020267148) (lf 1794243) (lf 2040024) (lf 138550545711156)) (node (lf 96768366002312) (lf 1540278906820018198) (lf 3416479) (lf 16913358972))) (node (node (lf 92919001325701) (lf 1396149973036711958) (lf 6510338129) (lf 3490145)) (node (lf 30238247673875) (lf 680003) (lf 16980484301) (lf 125354526933016)) (node (lf 204817) (lf 14027448519) (lf 208915598884972) (lf 14362894422)) (node (lf 15906250925) (lf 136903762043033) (lf 3326235) (lf 15906250925)))) (node (node (node (lf 1204359) (lf 16040583343) (lf 121510733455517) (lf 3522869)) (node (lf 936845489248239752) (lf 16845889723) (lf 57731139264549) (lf 3342703)) (node (lf 12282159239) (lf 1026932878448541828) (lf 9372022478413690945710) (lf 12214255651)) (node (lf 99517413499013) (lf 15101206673) (lf 141304358887615) (lf 123159664394326))) (node (node (lf 13221798021) (lf 3959873587) (lf 1826911) (lf 3457353)) (node (lf 29139004497941) (lf 139100906021045) (lf 61029808136231) (lf 3359103)) (node (lf 118757524668552) (lf 1477224662940811272) (lf 679987) (lf 1376363)) (node (lf 127004935774343) (lf 186922681532436) (lf 17249050849) (lf 15772450916))) (node (node (lf 13356032135) (lf 11363464594523139899412) (lf 140202833862863) (lf 3408215)) (node (lf 99516339658901) (lf 12819325111) (lf 1007723) (lf 138548129792016)) (node (lf 10403111055) (lf 7315497029) (lf 8389615707) (lf 116560447045686)) (node (lf 1433773) (lf 119311441649815) (lf 3383707) (lf 17047683198))) (node (node (lf 86321394720901) (lf 105015642841255) (lf 141302345490649) (lf 3375461)) (node (lf 47832447000599) (lf 1728707) (lf 139104127590573) (lf 16644243480)) (node (lf 1297089471120080912) (lf 16040714439) (lf 141304224522429) (lf 15436636262)) (node (lf 12684992653) (lf 136904298930329) (lf 3309861) (lf 12684992653)))) (node (node (node (lf 1089541) (lf 1369121227842879504) (lf 123709890928797) (lf 3506487)) (node (lf 10134659219) (lf 1548349) (lf 13134550210374361710628) (lf 3506547)) (node (lf 1253401) (lf 5839052807) (lf 17248919729) (lf 15033172003)) (node (lf 1026915284316102788) (lf 6107619411) (lf 1153061709118554302) (lf 15772336214))) (node (node (lf 4764803079) (lf 12148170899) (lf 69825498701911) (lf 3244363)) (node (lf 29139004465157) (lf 139100905971869) (lf 127008828350631) (lf 3506559)) (node (lf 14698127515) (lf 745549) (lf 2056371) (lf 100067638165556)) (node (lf 1035927981531652230) (lf 990910679573217428) (lf 3187075) (lf 15435915366))) (node (node (lf 1677795333) (lf 103366241173668) (lf 14967070935) (lf 3539287)) (node (lf 117110136316053) (lf 140200551833775) (lf 2056427) (lf 11275534360)) (node (lf 122056126677134) (lf 14832738501) (lf 17114833147) (lf 126456051843126)) (node (lf 128655344124076) (lf 972895731106496662) (lf 3211543) (lf 128655344124076))) (node (node (lf 918828891648401540) (lf 100617260679318) (lf 1013431976714764496) (lf 3506533)) (node (lf 10256777027746147745798) (lf 6778626117) (lf 1957999) (lf 100066027552796)) (node (lf 811043) (lf 1712209) (lf 1153060609606779068) (lf 16913031292)) (node (lf 3288719399) (lf 1117015867454570648) (lf 3326247) (lf 3288719399)))) (node (node (node (lf 4630683653) (lf 97318390276241) (lf 139103053717709) (lf 3350935)) (node (lf 12013756563) (lf 4094074925) (lf 129757741859012) (lf 3187075)) (node (lf 84122774184073) (lf 118211393151111) (lf 1153052362329948336) (lf 17046683683)) (node (lf 56628540137479) (lf 14295916691) (lf 141304359002361) (lf 125359358771296))) (node (node (lf 9597689991) (lf 1482805) (lf 12913153249393756520526) (lf 3342673)) (node (lf 83418980732527781374738436) (lf 1564735) (lf 127008761233574) (lf 98965710602256)) (node (lf 1286173) (lf 1794253) (lf 137454121795762) (lf 123157382692916)) (node (lf 792726454291169416) (lf 1761367) (lf 3260675) (lf 139653412798566))) (node (node (lf 92918464454791) (lf 103366241058964) (lf 17114587351) (lf 3293535)) (node (lf 117110136283269) (lf 516157) (lf 13429720636300764741676) (lf 13087473688)) (node (lf 999903581216882830) (lf 7449747535) (lf 17114816699) (lf 139650191573046)) (node (lf 7315234853) (lf 136903762043093) (lf 3408153) (lf 7315234853))) (node (node (lf 11745222791) (lf 4228358203) (lf 1153045214430691536) (lf 3424615)) (node (lf 10268893319) (lf 55531042086981) (lf 13503584176538449985582) (lf 123155772080156)) (node (lf 10773132750418740527108) (lf 6510223377) (lf 1720444884832075870) (lf 123159530176596)) (node (lf 7449468967) (lf 14832853147) (lf 3309867) (lf 7449468967))))) (node (node (node (node (lf 1106053) (lf 11745419407) (lf 139103322218715) (lf 3391797)) (node (lf 936828446616682632) (lf 16845873339) (lf 1053968771944571074) (lf 3342701)) (node (lf 12282159251) (lf 125908377182341) (lf 17114718383) (lf 139648446742556)) (node (lf 99517145063557) (lf 15101206733) (lf 141304358985967) (lf 16644735060))) (node (node (lf 13221601413) (lf 3691421747) (lf 9298167940976811344028) (lf 3375433)) (node (lf 46730922074131) (lf 68723570810925) (lf 1892455) (lf 3441021)) (node (lf 972861642219094152) (lf 4765294601) (lf 1007667) (lf 15033761888)) (node (lf 127005338443943) (lf 186922681647172) (lf 17249067233) (lf 138553498501216))) (node (node (lf 13355835527) (lf 1387141674136125476) (lf 123710025162959) (lf 3490133)) (node (lf 117108525670547) (lf 8523341871) (lf 893035) (lf 125353990062096)) (node (lf 990895282651873428) (lf 1053962173398220994) (lf 17181909208) (lf 139650057355316)) (node (lf 96768365985928) (lf 1540282755446259734) (lf 3449251) (lf 17046683755))) (node (node (lf 92919001391241) (lf 1396146124410372118) (lf 193520556818512) (lf 3514795)) (node (lf 47830433718291) (lf 811075) (lf 16980484269) (lf 126454038577176)) (node (lf 6509764625) (lf 14966989007) (lf 1711436586065690684) (lf 15033172035)) (node (lf 12684992677) (lf 136904298930389) (lf 3244321) (lf 12684992677)))) (node (node (node (lf 1597575) (lf 16040452239) (lf 139103053766813) (lf 3359031)) (node (lf 1543675923) (lf 12550824091) (lf 59930162274341) (lf 3482023)) (node (lf 14429642887) (lf 1630279) (lf 17248936173) (lf 1597475)) (node (lf 125906229502117) (lf 5839167571) (lf 140204578824415) (lf 125358687682646))) (node (node (lf 1105927) (lf 3691405331) (lf 53332690034775) (lf 3539273)) (node (lf 46731190542357) (lf 139100906021021) (lf 13208364209916567371846) (lf 3383707)) (node (lf 1270064574820999186) (lf 1477237857080344584) (lf 1666398938913718322) (lf 2031784)) (node (lf 127005875364007) (lf 119311307530437) (lf 17249018081) (lf 16644866148))) (node (node (lf 7305658333200028598407) (lf 1387141674136010772) (lf 15101321423) (lf 3424599)) (node (lf 117108525703317) (lf 140200551866551) (lf 1941739) (lf 139647641436176)) (node (lf 14966546583) (lf 14027432133) (lf 8389615675) (lf 117659958689846)) (node (lf 1532077) (lf 122609976533143) (lf 3211529) (lf 139654889193596))) (node (node (lf 95117487743109) (lf 105015642742935) (lf 123709890961617) (lf 3391845)) (node (lf 47832446984211) (lf 1859779) (lf 130307497500845) (lf 138548666662936)) (node (lf 303139) (lf 13893165199) (lf 139104127525053) (lf 2031683)) (node (lf 15906349229) (lf 1117015867454570708) (lf 3326245) (lf 15906349229)))) (node (node (node (lf 1409359877) (lf 97318524493969) (lf 139103322218701) (lf 3522871)) (node (lf 10403094675) (lf 4094124085) (lf 13134568224772871192612) (lf 3539315)) (node (lf 1677910037) (lf 56630687948871) (lf 140753462198480) (lf 1925155)) (node (lf 1026919682631049348) (lf 5839151123) (lf 1153061709118423230) (lf 16644751446))) (node (node (lf 2617434119) (lf 12550856883) (lf 69825498701903) (lf 3293515)) (node (lf 46732801187861) (lf 139100905906333) (lf 131407143297191) (lf 3539327)) (node (lf 120409073885339) (lf 12175328519692063703106) (lf 1859795) (lf 13087703092)) (node (lf 97318121824421) (lf 972894631594852500) (lf 3195139) (lf 15772467302))) (node (node (lf 1677860873) (lf 103366241173652) (lf 17114587355) (lf 3391835)) (node (lf 99516339626117) (lf 17114325175) (lf 1941613) (lf 98966247473176)) (node (lf 122058542629014) (lf 15906480325) (lf 16980599003) (lf 12214689846)) (node (lf 1417261) (lf 999917878962077846) (lf 3277079) (lf 1417261))) (node (node (lf 9731956871) (lf 104465886920854) (lf 1153045214564942040) (lf 3539301)) (node (lf 10268893331) (lf 6778691653) (lf 69826438291535) (lf 13087506460)) (node (lf 1351717) (lf 6510223439) (lf 1139548160517701820) (lf 17046683715)) (node (lf 4228259887) (lf 8255168603) (lf 3162411) (lf 4228259887)))) (node (node (node (lf 9463472261) (lf 11879686313) (lf 121510330736797) (lf 3375425)) (node (lf 14161240211) (lf 4094074909) (lf 129757741858980) (lf 3219847)) (node (lf 119307280507029) (lf 127008023044231) (lf 140753461969072) (lf 12215189558)) (node (lf 10846928735012479320070) (lf 14698602707) (lf 17249067261) (lf 126458870415456))) (node (node (lf 10134560903) (lf 33538661834773) (lf 12913288357932669026382) (lf 3375445)) (node (lf 86321931657363) (lf 4228341815) (lf 130857387475110) (lf 13087408144)) (node (lf 33537051025429) (lf 1695939) (lf 17181909208) (lf 125356405981236)) (node (lf 96768366002340) (lf 52232641372183) (lf 3293443) (lf 2031723))) (node (node (lf 92919001325703) (lf 1499191) (lf 17114587343) (lf 3318163)) (node (lf 7822122132367603810436) (lf 175926021685296) (lf 16980484325) (lf 116558433779736)) (node (lf 237593) (lf 6375989319) (lf 16846119099) (lf 14227767363)) (node (lf 7315365933) (lf 119311441764505) (lf 3490073) (lf 7315365933))) (node (node (lf 13892706439) (lf 94905178124558541550665754) (lf 1859683) (lf 3457383)) (node (lf 12282175639) (lf 55531042021381) (lf 17114718439) (lf 125354795368476)) (node (lf 10773348923200854310916) (lf 12396644407632502292496) (lf 1720444884832075838) (lf 125358553464916)) (node (lf 7449600047) (lf 14967070875) (lf 3326251) (lf 7449600047))))) (node (node (node (node (lf 1204357) (lf 16040452263) (lf 123709890977949) (lf 3424565)) (node (lf 936845489248256140) (lf 12819325107) (lf 1876069) (lf 3211631)) (node (lf 14429642899) (lf 1026937276964839618) (lf 16040714415) (lf 1376291)) (node (lf 125906229469349) (lf 123709085556881) (lf 141304358985919) (lf 138552693194836))) (node (node (lf 11074183301) (lf 3959857203) (lf 9298167940976811278492) (lf 3408201)) (node (lf 29139004465171) (lf 68723570810909) (lf 61029942616135) (lf 3506557)) (node (lf 118757524684948) (lf 7047094343) (lf 811091) (lf 15302197348)) (node (lf 100616656707719) (lf 186922681647124) (lf 17249050873) (lf 139653010145376))) (node (node (lf 11208417415) (lf 1387141674136125460) (lf 140202833862871) (lf 3539285)) (node (lf 117110136283283) (lf 69823216705591) (lf 909419) (lf 126453501706256)) (node (lf 990895282651873420) (lf 1679437) (lf 2056315) (lf 12214362166)) (node (lf 483373) (lf 119311441748167) (lf 3514795) (lf 17047576702))) (node (node (lf 684626317392527492) (lf 1396149973036613654) (lf 123710025212121) (lf 3228003)) (node (lf 30238247673863) (lf 1614019) (lf 15906480301) (lf 10201423896)) (node (lf 794649) (lf 16040730831) (lf 208915598884924) (lf 15033983072)) (node (lf 11611185293) (lf 123709622493337) (lf 3178789) (lf 11611185293)))) (node (node (node (lf 1597587) (lf 8781505959783715618958) (lf 123709890928845) (lf 3408183)) (node (lf 1812111379) (lf 16845856923) (lf 13134568226422340206660) (lf 3359091)) (node (lf 14429905047) (lf 5839118407) (lf 16040960177) (lf 14227767331)) (node (lf 125906229436549) (lf 6107603027) (lf 140204578824383) (lf 126458199326806))) (node (node (lf 1543577607) (lf 12282405043) (lf 69825498701915) (lf 3162443)) (node (lf 46730922074117) (lf 103915996946589) (lf 13208364209916567371814) (lf 3408255)) (node (lf 10537361555) (lf 1477237857751449608) (lf 2056419) (lf 16912810108)) (node (lf 127005875298439) (lf 119311307415701) (lf 1157564759124410592) (lf 138553766936676))) (node (node (lf 1122313) (lf 103915996995749) (lf 17114603743) (lf 3473751)) (node (lf 99516071190661) (lf 17114325179) (lf 1958123) (lf 85772107743256)) (node (lf 14966513807) (lf 14832771277) (lf 8523833435) (lf 123157516910646)) (node (lf 1925293) (lf 999917878962176198) (lf 3178773) (lf 1925293))) (node (node (lf 95118293082253) (lf 104465887019174) (lf 141302345474265) (lf 3424613)) (node (lf 47832446984199) (lf 1613893) (lf 139104127393965) (lf 139648178307096)) (node (lf 319523) (lf 14966972559) (lf 1153060609606910172) (lf 2031811)) (node (lf 15906218125) (lf 1008925627905638552) (lf 3211559) (lf 15906218125)))) (node (node (node (lf 2483101701) (lf 11879702697) (lf 123709890863261) (lf 3391803)) (node (lf 14161191059) (lf 8389107771) (lf 13134568226422339960868) (lf 3252619)) (node (lf 1677893641) (lf 56630687883271) (lf 140753462198448) (lf 2031651)) (node (lf 1368103) (lf 14430150867) (lf 1153061708313116862) (lf 138552827412566))) (node (node (lf 4764917767) (lf 12282388627) (lf 69825364451415) (lf 3342667)) (node (lf 46732801122309) (lf 1135011022429913260) (lf 130857387704518) (lf 83572547584016)) (node (lf 14698111123) (lf 1695949) (lf 1859763) (lf 116560312827956)) (node (lf 92919941079177) (lf 990909030104334484) (lf 3227907) (lf 16644882534))) (node (node (lf 9739988966106397196292) (lf 99517749035156) (lf 140202699579599) (lf 3490139)) (node (lf 117108525670533) (lf 17114325167) (lf 68726792429645) (lf 100065759117336)) (node (lf 122058542629006) (lf 13758931085) (lf 16980598971) (lf 16644489270)) (node (lf 3288703013) (lf 999917328870719638) (lf 3326231) (lf 3288703013))) (node (node (lf 11745239183) (lf 855784546461073558) (lf 1153045214564942032) (lf 3359079)) (node (lf 100615582834835) (lf 5704818693) (lf 69826438291503) (lf 116558702215196)) (node (lf 55528894341157) (lf 6510223437) (lf 1153060608667254972) (lf 17047249022)) (node (lf 7449485359) (lf 12765696389844703002650) (lf 3195179) (lf 7449485359)))) (node (node (node (lf 10000343173) (lf 11879686289) (lf 139103053717661) (lf 3408193)) (node (lf 7748434236364146507923) (lf 8389107765) (lf 125909249589412) (lf 3375485)) (node (lf 119307280507017) (lf 1035945575865442498) (lf 140753327751344) (lf 1597608)) (node (lf 10847144907794593103878) (lf 14430134419) (lf 141304359002337) (lf 15033262176))) (node (node (lf 11208302727) (lf 29140480991253) (lf 123710025195735) (lf 3391829)) (node (lf 99516071190675) (lf 8523341883) (lf 1071983720075411622) (lf 116557896908816)) (node (lf 121508719730829) (lf 1794255) (lf 2097401) (lf 126455917625396)) (node (lf 792726454291169416) (lf 1540282755446358086) (lf 3326211) (lf 2031851))) (node (node (lf 84122371432581) (lf 34638307680279) (lf 9371954918371161194702) (lf 3375457)) (node (lf 7822230218758660702340) (lf 565315) (lf 15906676941) (lf 117657945423896)) (node (lf 237585) (lf 7449731143) (lf 9372081034554964132026) (lf 14228676692)) (node (lf 11879686309) (lf 136904298930391) (lf 3162395) (lf 11879686309))) (node (node (lf 927837190414786694) (lf 12819341499) (lf 6913040483) (lf 3506535)) (node (lf 14429659287) (lf 125908377247941) (lf 16040911055) (lf 126454307012636)) (node (lf 99517413531813) (lf 15101206735) (lf 1720444884831944766) (lf 126458065109076)) (node (lf 11879702695) (lf 14698569883) (lf 3211569) (lf 11879702695))))) (node (node (node (node (lf 1597573) (lf 12819226767) (lf 139103053766869) (lf 3506485)) (node (lf 936845489248256136) (lf 12819325083) (lf 59930430972003) (lf 3285391)) (node (lf 118209782145171) (lf 954875284410613892) (lf 140203773452463) (lf 12080021539)) (node (lf 125905424130181) (lf 14027432081) (lf 141304358887647) (lf 139652204838996))) (node (node (lf 13221666949) (lf 3557187603) (lf 9298167940976408625308) (lf 3424585)) (node (lf 46732801122323) (lf 103916399665309) (lf 61029942616103) (lf 3539325)) (node (lf 118757524684936) (lf 1477237857751449668) (lf 811059) (lf 15436415078)) (node (lf 127005875314855) (lf 1531270608053633044) (lf 141304224751841) (lf 126459138850916))) (node (node (lf 13355901063) (lf 1387137825643986964) (lf 15101321431) (lf 3359063)) (node (lf 86321931657349) (lf 69823216672815) (lf 876643) (lf 16644177936)) (node (lf 990895282651824268) (lf 7315529805) (lf 8523849851) (lf 13087719478)) (node (lf 10994736881380318609442) (lf 122610110881991) (lf 3547567) (lf 16913465468))) (node (node (lf 756688309476966532) (lf 11437260579116744491030) (lf 123710025179345) (lf 3342691)) (node (lf 47830433718279) (lf 1630403) (lf 139104127590605) (lf 15771828248)) (node (lf 794641) (lf 14966972615) (lf 208915598770236) (lf 15302418532)) (node (lf 15906218149) (lf 136903762026649) (lf 3227941) (lf 15906218149)))) (node (node (node (lf 106662426886276) (lf 1450033) (lf 139103322218709) (lf 3424567)) (node (lf 1812127763) (lf 9224227824150620029082) (lf 13134568226422340206628) (lf 3391859)) (node (lf 118209782145159) (lf 6912925767) (lf 17248936113) (lf 14362001443)) (node (lf 810742502202318980) (lf 5704933395) (lf 1153061709118554334) (lf 14362173526))) (node (node (lf 2617319431) (lf 12550840499) (lf 53332690001999) (lf 3195211)) (node (lf 46732801155093) (lf 139100905971885) (lf 13208337187768711561254) (lf 3441023)) (node (lf 12550643867) (lf 1477237857751433224) (lf 2056403) (lf 17047027838)) (node (lf 819750800968704134) (lf 990910679573217476) (lf 3162371) (lf 139653278580836))) (node (node (lf 1677795335) (lf 103915996881045) (lf 140202699612375) (lf 3490135)) (node (lf 117108257235077) (lf 12819292335) (lf 1925347) (lf 10200834072)) (node (lf 104463940632718) (lf 15906513101) (lf 8523833403) (lf 125356540198966)) (node (lf 1532079) (lf 999917878962176150) (lf 3227925) (lf 1532079))) (node (node (lf 112710479126669) (lf 104465887019158) (lf 9445746397716005191888) (lf 3457381)) (node (lf 10256632912558071889926) (lf 5704884293) (lf 9298226494919463764140) (lf 98966515908636)) (node (lf 417827) (lf 16040714383) (lf 1153060609606910140) (lf 16912449603)) (node (lf 1433647) (lf 1117012018962530456) (lf 3309863) (lf 1433647)))) (node (node (node (lf 2483200005) (lf 11879702673) (lf 139103322218653) (lf 3440955)) (node (lf 14161207443) (lf 68723570860085) (lf 130307497435301) (lf 3449251)) (node (lf 1261021641035644936) (lf 127008023109831) (lf 130857723101360) (lf 16912449571)) (node (lf 56628540203047) (lf 14698586323) (lf 1148555359906676926) (lf 139652339056726))) (node (node (lf 4765048839) (lf 837769598330101906) (lf 69825364418639) (lf 3178833)) (node (lf 83417800140907063963435012) (lf 1135011022429847708) (lf 130857387704486) (lf 85771570872336)) (node (lf 981886983818403986) (lf 1679555) (lf 1728691) (lf 117659824472116)) (node (lf 97318121824393) (lf 990910679573102740) (lf 3252619) (lf 138553901154406))) (node (node (lf 84122371432583) (lf 846776247694688404) (lf 14967038159) (lf 3211615)) (node (lf 117110136348821) (lf 1144019321196298414) (lf 68726792429613) (lf 10201096216)) (node (lf 122058542596238) (lf 15906480269) (lf 17114816731) (lf 138550679928886)) (node (lf 7315267629) (lf 123709622509781) (lf 3375385) (lf 7315267629))) (node (node (lf 13892722831) (lf 1531963) (lf 1153045214564909264) (lf 3408231)) (node (lf 118207768879251) (lf 6778560517) (lf 13503516619794991923246) (lf 117658213859356)) (node (lf 55528894275589) (lf 5436448785) (lf 2089087) (lf 117661971955796)) (node (lf 4228243495) (lf 14967087323) (lf 3244331) (lf 4228243495)))) (node (node (node (lf 11074084997) (lf 11879653521) (lf 139103053652125) (lf 3522881)) (node (lf 1220629) (lf 8389107757) (lf 1062975421309026468) (lf 3391869)) (node (lf 119307280490633) (lf 963883583311200390) (lf 1007715) (lf 14228455508)) (node (lf 100617059377319) (lf 8043744303020015894674) (lf 17249067257) (lf 15772418144))) (node (node (lf 13355786375) (lf 33538661720085) (lf 140202833862875) (lf 3424597)) (node (lf 117108257235091) (lf 4228309039) (lf 7047274597) (lf 117657408552976)) (node (lf 846763051944411276) (lf 1925327) (lf 17181909208) (lf 16644472884)) (node (lf 92919873962120) (lf 1540282755446358038) (lf 3350935) (lf 16912449643))) (node (node (lf 92918464454789) (lf 1396149973036711974) (lf 1843297) (lf 3408225)) (node (lf 1237015) (lf 581699) (lf 15906676909) (lf 123155503644696)) (node (lf 794653) (lf 7449862223) (lf 2072701) (lf 14362001475)) (node (lf 12685025453) (lf 123709622509721) (lf 3195163) (lf 12685025453))) (node (node (lf 3288473609) (lf 12685107379) (lf 106993846205060452603936802) (lf 3342697)) (node (lf 100615582834823) (lf 117111747289221) (lf 16040911023) (lf 16644276252)) (node (lf 95119098552453) (lf 123709085573265) (lf 1720444884026638398) (lf 14227955796)) (node (lf 12819243183) (lf 9224371956933029675162) (lf 3309873) (lf 12819243183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef23e6c30f0779 0x9623e7c313085e 0x1f460698189055a 0x9623e9c22d04dd) (w 0x15f23eac0d30306 0xe2c1df47d78a8e 0x78c0f2813e8fb3 0x1f76290857c8fb7)) (q (w 0x912335c6a10cd5 0x191a3efc223015e 0x1f8e31187e18d56 0x1a7a305c6ab0c15) (w 0x17940bd47e58d42 0x1f9e00085af0b62 0x12da3f4c20b00f9 0x9c18447eb8a6a))) (q (q (w 0x15b41d783b109b6 0x9823f6c3970aa6 0x1abc308857d0a46 0x192c32785c30b8a) (w 0x1fc629483be8fdf 0xe923f9c5510ad9 0x3f41e747f58716 0x2f4066800e8fef)) (q (w 0x1fee35586a88ff3 0x3e400747fd8d3a 0x11f425547ff81e6 0x200e06883b09003) (w 0x201632386ab0c75 0x1a362e4868d0a55 0x15442b848078c76 0x1aa4355865c9013)))) (q (q (q (w 0x203640283a69017 0x1812407c2d503a1 0x1a2c32648118d2e 0x182c30048138cf6) (w 0x205e1698272902b 0x9ba40cc5250921 0x1a8431e481b85a6 0x180240fc65f103b)) (q (w 0x198c33048218b92 0x208e2a385788cc3 0x91a412c6970c7d 0x209e32185c50c0e) (w 0x1272414c447079d 0x151c2bd482b830a 0x20be2a8856e905b 0x151c418c2c10af9))) (q (q (w 0x20d60d4804a9067 0x177a41bc59d1011 0x174407745df8d36 0x17460be81d081df) (w 0x20e637780d10de9 0x15d2120c2230481 0x196c319483b89b6 0x20f60e383330bf2)) (q (w 0x94a41fc1a504e1 0x210e06288418462 0xea2422c17d04b1 0x17ea423c5c30c7e) (w 0xec22fdc1c70b7e 0x1f741de4849872a 0x21360d282729097 0x15c2427c1a50095))))) (q (q (q (q (w 0x11643fb48518562 0x32406587348fef 0x10741d848399072 0x2156116825290a7) (w 0x7422eac5bf0ba9 0x1a84301485783ba 0x1db63b6800e90b3 0x107c42dc4e10ae9)) (q (w 0x190c331860690bb 0x209e41383a690bf 0x1a2c32048618446 0x12441d388638cde) (w 0x219e096809c90cb 0xac41294869846a 0x21b60cf827290d7 0x190a165c2cb03a1))) (q (q (w 0x134c2ba486f8cc6 0x21ce22383d290e3 0x15f243ac6ab0ce9 0x14dc13848778a9a) (w 0x21ee209846e90f3 0x71a43ec529074d 0x113423b45f98bf2 0x22060d481c090ff)) (q (w 0x1472441c41710a1 0xefa442c4e30436 0x1d843ff48878fba 0x8b443547ff81fa) (w 0x3fc07a800e90d7 0x1a8a444c7750eb2 0x1a5c35148119022 0x22360d387209117)))) (q (q (q (w 0x1a72447c4ef0a2d 0xb042b2825f0c16 0xb0412f48918a8e 0x225614e88909127) (w 0x117244bc0c70251 0x53c1b383fb87f6 0x156c29c489982ae 0x1abc327884a9137)) (q (w 0x183c30885c30b8a 0x212e160843104be 0x1abc44ec6970c95 0x14a441883bd113f) (w 0x212e218884b0a46 0x163a313c6970c4d 0x1a5c30748a18aa2 0x15f412f860f8d5e))) (q (q (w 0x17dc34a85b49147 0x157429c48a58002 0x22a615781d0914f 0x22ae0d3884b0da9) (w 0x1572454c2a91151 0x8c429c809d051a 0x65445586d0915b 0xc2c2a083d90dba)) (q (w 0x170434f85649157 0x17462e88254915f 0x952458c2230485 0x167c37648b3845a) (w 0x22ae29e88ab116b 0x189245bc4310779 0x150245cc63d0d42 0x22f61dc88bb87da)))))) (q (q (q (q (q (w 0x230645588bf88be 0xffa461c05f0385 0x97a462c1310816 0xacc0e848c78446) (w 0x16fc2de48c98556 0xbcc41586e08b7b 0x14440e145bf85da 0x20ae0c2849b0a23)) (q (w 0x88c2cf88950dd9 0x1ad2466c6d31197 0xd0c1c388cf82ce 0x5f428b81d10ab6) (w 0x8c429c86e70366 0x14e4141825091a3 0x70c10d81d1045e 0x1a8c04f884691a7))) (q (q (w 0x134c2ad8561115a 0x74411888d10a72 0x234c0c1817d001e 0x151c2a083c50792) (w 0x167c46586ed0da6 0x1b9c024819505ce 0xf1636a86db0dd6 0x159414882591199)) (q (w 0xe8c1d48521013e 0x18942e0863d0d3e 0xf1402681b50652 0x1b6c37581950616) (w 0x16fc46643c58daa 0x1b6c3758195078a 0x11843eb43c58daa 0x158434e85c90d52)))) (q (q (q (w 0x145c160854709a6 0x1ad42cf821f0dda 0x1b541e2837106f2 0x12c425981a70346) (w 0x22ac37586dd062e 0xb240f181d0878b 0x8b43e9825504a6 0x16941e286d08b7f)) (q (w 0x1f8434e43c59182 0x22ae331864e908f 0x30442048ad8c22 0x23063ea800f1083) (w 0x1f5a465c23303a1 0x1a74357856505b2 0x191c32585c90b86 0xb662a3838b077a))) (q (q (w 0xe92466c2c1118d 0xf1429e48d18166 0x234e2a38564878b 0xef246ac2e7063d) (w 0x13941a148d78716 0xb9c28d851506c2 0x146c0f0851289cb 0x236628984ef03c3)) (q (w 0x74246dc367063d 0x22b413148dd8ab2 0x238617983a891bf 0x1bba471c2f30745) (w 0x209435148e58156 0xbb42b083a911cf 0x23a624d849d09a6 0x190c2b285210749))))) (q (q (q (q (w 0x181c2e185c50d46 0x16d400045c58c0a 0x18fc1d245b58b6e 0x1a8c29485b78b86) (w 0x170e2e28565048a 0xe2c1d28805116d 0x190e09781528c0b 0x14e404b809b02b1)) (q (w 0xe6c44d41598aba 0x23ae179873a9137 0x23b6057829d0b85 0x1d3a477c5fb0d11) (w 0xd242b048f185e6 0x6ac465826e91e7 0x23de04f83a891eb 0x14e247cc22d04a1))) (q (q (w 0x23d411988fb8512 0x184a47ec1ab03a2 0x8c400746138b8e 0x24060d181d091ff) (w 0x18221e2c1650789 0x22940e345c78b8e 0x229626985608c13 0x912481c18b11f1)) (q (w 0x241e29189058b8a 0x23b6476829d015e 0x71a484c59f0e85 0x239c1d245f78bee) (w 0x18c631883329217 0x243615682a703a1 0x964129818311fd 0x14c414185d091ff)))) (q (q (q (w 0x14842b245d189a2 0x170431e869f0746 0x167c2d287ca921f 0x244e09883fe9223) (w 0x14f248ac55708a6 0x19ac31249178b3e 0x246e01282529233 0x14f248ec1e304a5)) (q (w 0x1a2c314491f8b4a 0x239605788e48c53 0xa3a04cc099046d 0x13a424d4921825e) (w 0x249617683a69247 0xe8a493c5230af9 0x2494c5c10c7a 0x18022d7c5b10b5e))) (q (q (w 0x237c1e045b18fc2 0x24ae074822311bf 0xf0a16cc43105b1 0x134446e492d81be) (w 0x24be22f88ba91bb 0x191c1e049318742 0x17261d2863b0b92 0x1642499c1a70e5d)) (q (w 0xe2c45b49358aa2 0x13dc15e88ee926f 0x24e62bc857d03f6 0xb9c28d8361063d) (w 0x24f6181849c9277 0x223a49fc5290781 0x964118800f031a 0x2434460488f84a6))))))) (q (q (q (q (q (q (w 0x68c38f48c18346 0x250e1ec85409283 0x2124a2c12d0285 0x148c2b2494780da) (w 0x1704301869f048a 0x177634c85dc8b83 0x1cb2301c21d0109 0x157234fc1a7123e)) (q (w 0x23f413781cb0b0a 0x1616298852f09a2 0x145c2ae81cb09dd 0x14e247ec4d10b3e) (w 0x219a4a4c399046a 0xb342cb494b8186 0x253e1f38540929b 0x26c1cf4951878a))) (q (q (w 0x2556355862292a7 0xf144abc3e10a81 0x256e1cf853892b3 0x21a4aec957063d) (w 0x4c40a1495f80c6 0x212c4ab879492c3 0x24443ab830b032a 0x1a7e34f891f078a)) (q (w 0x14f2425c36702ad 0x2cc482469f8d3e 0x9a44ad4905854a 0xb9c0a88899025a) (w 0x258e1f0872092b7 0x25961e281a70a82 0x2642ae89530a71 0xb9c44c8151050e)))) (q (q (q (w 0xc7c19e836b1133 0xb9c1f0879112a7 0x8e42af845f0092 0x25944b3c5410742) (w 0xf1425884290862 0x236c4b349698d3e 0x259e02482e712ae 0x14ac27b817111dd)) (q (w 0xa5c11d835903f6 0x15e43eb84c303b6 0x1a442b0856508c6 0x198c34e865d0d5e) (w 0x192c32786ab0d2e 0xe2c49b86050c8e 0x25944b342978a8e 0xc2c2518969052e))) (q (q (w 0xa5e34f83c50962 0x256c1acc15f0de9 0xcf41b3836b0b0a 0x253c2a083e1063e) (w 0x117c258804905ce 0x161634f855f078a 0x15043c083e112a5 0x117c02482e7129e)) (q (w 0xb9c4ae464b8472 0x161432583670092 0x1a7c2af83c50962 0xe541e74297852e) (w 0x192e11b88a68b0b 0xa36146828b0a71 0xa340aa828511f5 0x3ec079839f0c96))))) (q (q (q (q (w 0xf8418f833d06d6 0x12417389510a82 0x1a7c2af83c50962 0x236a0aac2970472) (w 0xa1602482e70796 0x55419f80fd063d 0x1241738297050a 0x37c44c4155878a)) (q (w 0x157c185819511be 0x1e5c1c587c50472 0x117c3ac82230f0e 0xcf41b3836b1266) (w 0x253c2a083e1063e 0x12c402482e702aa 0x25320aac69f078a 0x4b40a842858ab2))) (q (q (w 0xf2e45683c0852f 0x167c0aa426784ce 0xc2c16c890882ab 0xf144a787350d3e) (w 0x5560aa89590e6e 0xd62325c1e3056d 0xc7c19f8941121a 0x253c4ac804905ce)) (q (w 0x223a32ec3c502aa 0x3c0d7818903fa 0x9641298231045a 0xe2c390418991fe) (w 0xbb434b863f0746 0x13bc2b3849d0d46 0x157c126851709a6 0x63447e424d8522)))) (q (q (q (w 0x157c007839f0a72 0x18fe3fc8255129e 0x93431f859f02b1 0x73c0fe82010346) (w 0xdac19e84b10392 0xd9c1b081890cba 0x256418f833f066a 0x157c0aa83c50ff2)) (q (w 0x1a7c17380490966 0x93610f895e82b3 0x1c0a1b3c15f0ded 0xd9c16c84b182be) (w 0x19740ac890d0b3e 0xcfc19a83610312 0x25640aa87f9063e 0x12cc02482e70616))) (q (q (w 0x14f434f855f078a 0x5661c5892a82ab 0x1e1a0c4c8150489 0xf741f1879702b2) (w 0x1cbc0d387590a82 0x5543d2830b032a 0xc7e1a9849a82b3 0x1bb41e2c3e90a81)) (q (w 0x5660aa87a502b2 0x1c0a31fc36108e1 0x1cbc460865d82b6 0x5643a183c50dda) (w 0x1e943e2804905ce 0x239c1d1415982aa 0xbcc3fcc5670d3f 0x2266269849a911f)))))) (q (q (q (q (q (w 0x56629e859f02b1 0x9ba355c6ab0cd1 0x239c2b248a781f6 0x22b615280b30fea) (w 0x1602460c31707d9 0x1fd246dc4ab0a3e 0xf8c29f48ef8156 0x23f603a808691f7)) (q (w 0x14f247fc6970d5d 0x120425c49098b56 0x22e645c832e9257 0x158c445c88b0cd9) (w 0x8b448d88f89267 0x250640283a49237 0x11342c9494d8fb2 0x242e485856492a3))) (q (q (w 0x9c24a9c6a10ced 0xcaa024c0470092 0x13d441e49199232 0x1f8c195495989e6) (w 0x256e24084b68fc7 0x17224aec03d024d 0x12ba2e4c38b061e 0x193c29386630cfa)) (q (w 0x19b2133c3c104ce 0x218c246464f8d2e 0x19f641086a88cdb 0x19e2354c4d30add) (w 0x1a2c33d482191fe 0x18f64a9863c8cf7 0x218e1c588eb074d 0x23ae1be844308ed)))) (q (q (q (w 0xe8a47fc41508f1 0x1a2c3374953900a 0x49c00e81248cdf 0x150e2d585428d17) (w 0x954129827d0c95 0x257e06482588c97 0x1252106c0750419 0x94c0b985310d52)) (q (w 0x6ac13646a984b2 0x16161eb858492cb 0x259e00e801f04b1 0x15ba4b4c12f0285) (w 0x1aac323496b89b6 0xc3c17983c10922 0x7fc42b464788fa 0x215e04f83a48d57))) (q (q (w 0x9424b6c52d0b21 0x14d412a496f8a6a 0x16f62de800092e3 0x55a4b9c1ad04e1) (w 0xb44165497580ea 0x25de0e782b68597 0x9b24bcc18d04a9 0x804138497b840a)) (q (w 0x7444bec22d0fa6 0x11f4256497f8aaa 0x247648e82549303 0x55a30fc6210c3d) (w 0x80e16782730406 0x222310c2cb0fa5 0x11f425749838712 0x25f42df4985861e))))) (q (q (q (q (w 0xf402080808b7f 0x262604a8538930f 0x19d633a89550655 0x9b24aac98505e6) (w 0x1a5c33c498b808a 0x1a5e24084b48cf3 0x12f24a6c38b1299 0x140c46e44bd89e2)) (q (w 0x206a4c6c5950b26 0x26324c7c22d01f6 0x203e27d8285101e 0x23740e882cd0b25) (w 0x264e17987ac9323 0x15723f4c36f0fd1 0x133428444d189a2 0xc76173831c8a13))) (q (q (w 0x120a190c2e70641 0xb94182448385d6 0xe7e174839e860b 0xc22183c2e5060d) (w 0x132c277430985ca 0x26614580988997 0x66a145c4c309b1 0x5b40ce419b82da)) (q (w 0x5e60b58178833b 0x13da26cc4c509f1 0x131c23f44ef898a 0x5ee0b5817a88ff) (w 0x23ea263c4bf1309 0x73427244f78b4e 0x13961a087ec839b 0x1f9a27cc4c512b1)))) (q (q (q (w 0x16ec000455d82d6 0x16ce2d980008b77 0x71a000c5b90001 0x17d40e345b98be6) (w 0x17ce30a827a838f 0xcca13dc61704f5 0x18bc19945f58c5a 0x185e31983328c2b)) (q (w 0xfd2199c6350665 0x19541fa462d8ca6 0x18be332847e87eb 0x14aa23fc66708fd) (w 0x1a4c29546338d1e 0x14ae348852a8c6b 0x18b22f9c6a10be5 0x1a84319462d8d42))) (q (q (w 0x176e33185da8c67 0x16e21fac66307e9 0x1a642fa45b98d32 0x16ce34d85b28beb) (w 0x18520e3c69b038d 0x1a542e746158d36 0x179e34a85e68b9f 0x2317c6950c5d)) (q (w 0x196c32c40018d0e 0x16ee32d85ba8ca7 0x17aa30bc65b0c2d 0x18642f045eb8c32) (w 0x17c630c85f08bc3 0x3a19dc33b001d 0xb9400742e985d2 0x1866385800e85cb)))))))) (q (q (q (q (q (q (q (w 0x3a173c2e7001d 0xcdc00742eb85d6 0xd061a0800e866f 0x3a32ac71d001d) (w 0x1d7400746598ece 0x198e3b8800e8cb7 0x3a332c775001d 0x1d1c00746678ec2)) (q (w 0x1a3e3b4800e8d0f 0x3a348c6d9001d 0x1ccc00746938eca 0x1a6635d800e8d2b) (w 0xd0a007c6f3001d 0x1c1a1400d801a 0x2e0058342800f 0x18ba1a1c17108fd))) (q (q (w 0x23d4139447f82e2 0x139619c84e48c5f 0x1822323c4bf0c8d 0x642113c227044a) (w 0x182612a891d003e 0x1c005800d0ed9 0x3d43b6469b8f7a 0x69c25c46a181fe)) (q (w 0x1b6630982608d77 0x192c13646f38d66 0x8bc26f82b68e17 0x25c412c82550936) (w 0xe0c289471d830a 0xadc129473389ba 0x1d1e2988559123a 0x6143aec23104a9)))) (q (q (q (w 0x1d96165826e8ec3 0x1eba3b3c30f0e79 0x60c12a476985e6 0x6941744771845a) (w 0xdf4237477590f2 0xb923f6c4490fcf 0x1fbc3ec48f58732 0x2616012825092b3)) (q (w 0x12424cac0ab0751 0x27c292825902e6 0x207433583a90746 0x207443e8244932f) (w 0x241c2e1487d90b2 0x241e2a885928b87 0x21da4ccc0e10b69 0x23c095442d885a))) (q (q (w 0x21de1178920811f 0x154c228839b1189 0xe74082809c88a3 0x2316060812d0462) (w 0x384490c22b04c1 0x6460ee819081c3 0x2020eec0d90761 0x26624cdc07300da)) (q (w 0x13242b0499981ca 0x267e2a58564933b 0x7ce0f981f50af5 0x8322fac5f50c6d) (w 0x166c450420d859e 0x268616989068c6f 0x267a4cec4c31339 0xd4257499f852a))))) (q (q (q (q (w 0xd6c1af84aa9347 0x268e01989a286b7 0x12324d2c4fb0a35 0x14c42b849a788fa) (w 0x13142bc49a984ae 0x153c2be44c98992 0x11f44d142bd857a 0x26ae01482e49347)) (q (w 0x19624d6c47d0d19 0x26be003800d0016 0x15ea4d8c0d90cc5 0x138c41749b38a9e) (w 0x1a2427749b5855e 0x13fc0d584b689df 0x26e62cd89b4936f 0x34003800b0ccd))) (q (q (w 0xa4446949bb8f22 0xaf615e883c937b 0x17e24dfc5530d35 0x19dc25749c1858e) (w 0x12d410281d09387 0x138c29685550972 0x1a6a4e2c5750ae2 0xd4418449c790ba)) (q (w 0x3144e4c3b10766 0x15542b74005800a 0x228410489909397 0x12ea4dac9b5120e) (w 0x138c2b749cd89fe 0x12da4e7c1d11152 0x167c27d858f0a5a 0x163c29684b493a3)))) (q (q (q (w 0x274427d815513a7 0xb544c649d18b3e 0x265c148890e931b 0x186c3058260932f) (w 0x12d410281ae93ab 0x133c24141af8972 0x26164c282528907 0x16424ebc39d05d1)) (q (w 0x85c46e81d1059a 0x140446c421d843a 0x138420c87f293b3 0x85c03a80848fe7) (w 0x140c16a859093b7 0x259616789648b23 0x277606b890d04a5 0x146a4efc0730101))) (q (q (w 0x167c29d421d843a 0xbc426a848c8a77 0x27861a9830885e3 0x278e15f819704bd) (w 0x16ec4cc819904c5 0x13624ccc5f90bee 0x6c04246858d0a 0x67c13649e5810e)) (q (w 0x27a622783cc93cf 0x147c2cb84f10959 0x12da256c5650a8a 0x5662bb84b502b2) (w 0x108a2bbc29d0ac5 0x94a211c4270672 0x81c03e44278192 0xcf4220815302a2)))))) (q (q (q (q (q (w 0x27b631986ac93d7 0x14fa4f7c5a70a7d 0xfa44f749f18b42 0x27ce26d856c93df) (w 0x20a24fac36111a9 0x27c2414c3df01fa 0x12f42bf49f187d2 0x27de29083be897b)) (q (w 0x1f5c2a388af0d59 0x17409448af854a 0x27ee2d2853e93f3 0xf46080887907a1) (w 0x15c4fec0f9024d 0x49401d812893ff 0x280e4b8849c9403 0x2342502c7e90b2d))) (q (q (w 0x14c45024a07903a 0xbcc4a987cc940b 0x137c0c5849a92a7 0x12d40aa84b69413) (w 0x282e240849a82ab 0x482506c30f05b1 0x1262507c0c700ba 0x7f40404a118902)) (q (w 0x8244bd4a1380ea 0x28560d6892a92f7 0x262e116898b0fa5 0x5524cac2f31329) (w 0x25ec46e4a178902 0x286616585950b26 0x12fc50dc2f310c9 0xf5c4244a1d88fa)))) (q (q (q (w 0x2086410857a9093 0x240a50fc66d074d 0x52c0a04903855a 0x288624085388297) (w 0xec2511c2230489 0x225a512c3af004e 0x8c44d5489780c2 0x26ae1da825904a6)) (q (w 0x289e21882c10fdd 0x234a514c59f0ee5 0x91234fc2a10d3e 0x140c2ca4a2b90be) (w 0x16541058156945b 0x200e1f288028417 0x16a4517c38908e9 0x28ce0c282589463))) (q (q (w 0x1fda51ac4fb0b1d 0x18fa3fbc39507b6 0x11242ca463f8886 0x2cc1224a378a02) (w 0x28ee24b83b49473 0x28f6280845b0b29 0x19422f3c5e702f5 0x1f8449b46d98db2)) (q (w 0xf841d1875f0c76 0x28fe16e82e105be 0x19ca520c5510b21 0xf641e746738b8e) (w 0x291603181209487 0xf3a2d0c5a10a79 0xf4a523c3cd008e 0x291a18cc10b0632))))) (q (q (q (q (w 0x150a524c39507b2 0x136c24d4a4b87ba 0x1694419876e949b 0x10c445b88ab0d62) (w 0xb7e51482e105be 0x18ca170c4311065 0x3e40904a298446 0x11be222846e949f)) (q (w 0x272a528c3990761 0x120424e49cb89b6 0x295651583a694a7 0xd3c1d7852f0ad9) (w 0xb041304a578696 0x296e0748a598446 0x1daa52ec39b148d 0xa741214a5f9212))) (q (q (w 0x5cc42c824294c3 0x1d7c16f853c94c7 0x150452f876307c2 0xeb412a42df8e8a) (w 0xe1c03780888e8b 0x1544158896a8ebf 0xb7c0b286d694cb 0x145216fca5f0ec6)) (q (w 0x290252fc51d06ca 0x166c4da4a418b36 0x299e0b984a0936b 0x146a534c5050a29) (w 0xc841e64a6b8a02 0xb7e16f876a94db 0x15b2537c37108e9 0x29c62a884db0b36)))) (q (q (q (w 0x1dca11ec23d0c65 0x1d6c2a08a3f122e 0x1d8a3adc76b129e 0x1d6e3b5875b078a) (w 0x9c23b9c40f075d 0x34412a4a3f834e 0xf401f83d094e7 0x61405e825487a3)) (q (w 0x29de0c288b294eb 0x27621d6c3ad0939 0x27662d1833506fa 0x2c003800d0cb5) (w 0xb3443b4a798f02 0xf3c18d89d690ef 0x1cc41a49d787a6 0x8bc12848358636))) (q (q (w 0x85428a4a7b830a 0x29f62ba88c909fe 0x29fe0d182150381 0x20f2540c4fb0975) (w 0x63a541c2c5058e 0x12640f18a858052 0x12bc0fc819a950f 0x120435d419b8956)) (q (w 0x29c05a85bc9513 0x2c00686909517 0x4da546c6e7000e 0xb2c49a4137850e) (w 0x2a3e13e81d0850f 0x2a462b8856d03d6 0x6e2549c0fb04e5 0x91254ac025003a))))))) (q (q (q (q (q (q (w 0xe6c4f44227844e 0x4de09b815093d3 0x6f254bc3eb0249 0x2a6602f817f0432) (w 0x159a2f3c5e70bed 0x2164151824303b2 0x10c44434a9b8fca 0x5bc5304a9d8582)) (q (w 0x22ac3ec416b82d6 0x5bc1c584310a56 0xe2c323452b82e2 0x131c40983c28c8f) (w 0x24430c4a9f861e 0x67c454891b04a6 0x1c4c3e9898b04da 0x42430c4aa1845a))) (q (q (w 0x246c11682530122 0x2a8e38982cf1152 0x120c4c4c2891311 0x6940d381d10c32) (w 0x1c14116871302fa 0x94c48d8aa304e2 0x1c4c16788a904a2 0x6143824619845a)) (q (w 0xb3c45482510c32 0x1c1230cc22d0e26 0x2a5230cc6191542 0x594388470583be) (w 0xc3c2574aa19212 0x2a844c786ce9547 0x2a841e286ce954b 0x18ec04f87f4954f)))) (q (q (q (w 0xe2c06f868d0b7e 0xf84386870f0a56 0x1c4c0b78541129e 0x151c55086cf02e2) (w 0x186438b8aa50e32 0x1242295caa70e22 0x43c41f461985e6 0x2a8600e81be8e27)) (q (w 0x14ac38a4aa58306 0x256e0d5895a8a57 0x952553c389010d 0x3a41314aa98a6e) (w 0x2ab627d89349557 0x1c5241ac0591069 0x183c2bd4aaf923e 0xd4c1834ab18582))) (q (q (w 0x1b3a55ac0211567 0x2ade2a083e102ca 0x2ade55b8a4b0e21 0x18ca55cc09f11d1) (w 0x5c60b8816f0716 0x5b60b7816d1555 0x5be2a384310af1 0x10c40b886ad1061)) (q (w 0x14f42cf87190a8e 0x2adc387852b0e12 0x2abc38b89090e22 0x5c44a7870c82e3) (w 0x2a7448b871882e3 0x184430988ab0d66 0x5c436780e902da 0x2adc38789090e22))))) (q (q (q (q (w 0x27320b6c52b0e12 0x5b438a41718346 0x14ae1b488d482db 0x16c09046cf896e) (w 0x5ac383470981fe 0x5fc0e1416b82da 0x13ec0ac470d80c2 0x181c43783a482b3)) (q (w 0x22f2388c38b0e1f 0x10742b848bd8742 0x2aae1b18478939b 0x5aa557c54d0c65) (w 0x151c2b286a70b8e 0x167c38b8719053a 0x14f40b687070b4a 0x5b607e812482d7))) (q (q (w 0xc1a0b5c16b0e29 0xe0c28e47078052 0xe2423b471589c2 0x1b5e3ad86d68e2f) (w 0xd0a23fc2e308fd 0xe5452142e385c6 0x1c662cd8aac8687 0x295a3adc5a30fd9)) (q (w 0x166c53247ed869a 0x20d608588349487 0x1d1a272c40709c9 0xcfc4ec47478aa2) (w 0x27661188a74867f 0x28ea002c3990009 0x15c42ba89a90a5e 0x28ee06b82b1083a)))) (q (q (q (w 0x14bc1da802913c1 0xac442889a90aea 0xe9a428c41d01ae 0x13e423f423d847a) (w 0x76c0fd82790bee 0x26742b087d70af2 0x1f94319862d0d62 0x2343ec86491156)) (q (w 0x96c16f822b01d6 0x17da046c16b0716 0x15e40ed81fb04f2 0x1ac44ce85610fae) (w 0xf0432488ab0fca 0x173c2d7831101da 0x5ac12d82df0b9a 0x76c13c89c08457))) (q (q (w 0x1ac44ce85610fae 0x5ac32488ab0fca 0x15840ed85f68b9f 0x1a34356869d0992) (w 0x97413c82c70c66 0x4ec1fa462d82d6 0x267411d8333016e 0x1ab435887e50c66)) (q (w 0xc3c171862d0afa 0x16f42e783bd061a 0x3b407485b50b76 0x5ac115825b05be) (w 0x16e4340828a8277 0x1f5c0ed8279058e 0x1f94358899d0ac2 0x4ec3ec86491156)))))) (q (q (q (q (q (w 0xbd4179838b011a 0x1a32046c16b05de 0x3ac12e85bd05c6 0xefc3eb8311061e) (w 0xb7c3f087fb077a 0xe9209dc16b04b6 0x1a7431d8565011a 0xe2c17982f50276)) (q (w 0x76c2fd84ee811b 0xc341878279058e 0x15e426485610aca 0x1fec35283bd0fae) (w 0xe8c31d886f0fc2 0x2360b5838b011a 0xe8a09dc177048d 0x76e1c582f31172))) (q (q (w 0x28ba115c59d1141 0x18f4263423b8b46 0xb8e1a9857484bb 0xc3c1c980e30781) (w 0x91c339849081c7 0x173e1f7847287eb 0x18b629185291215 0x11f4255c30f0955)) (q (w 0x1ea63d489ae8c7b 0x22e627182af0ae9 0x1c5e22283df0e2d 0x267602d81a5037d) (w 0x10ee30a86570875 0xf5232bc30f0781 0x23cc1d149a98736 0x2da479c7e5103a)))) (q (q (q (w 0x2de0b585af0b9a 0x4924d7c0cd13f1 0x2a7a07bc0f7017a 0x114c34d49c181be) (w 0x160c29c49f988b6 0x2996283859694af 0x48253ac1a10371 0x3cc3494a9f836a)) (q (w 0x88c44a4aad81f2 0x2aae5558472912b 0x3a407580ed016d 0xe0c20a8474956f) (w 0x88c4ea82da9577 0x7a454749d58582 0x5440a08143040e 0xcc078420782a6))) (q (q (w 0x12078c26104be 0x20f2002c0c50ec2 0x1d860b58435086e 0xdfe1c2837f000d) (w 0x24e21c2c59d1341 0x5ac27c493982d6 0x16be0b585ae89f3 0x16ca000c16b0001)) (q (w 0x5ac2de45b382d6 0x16d60b585b48b7b 0x17e22ddc16b0b75 0x5ac2fd45f982d6) (w 0x17de0b585f68bf7 0x71a2dcc16b0b71 0x5ac15e41c782d6 0x20f60b5883c857b))))) (q (q (q (q (w 0x2a0a4ccc16b1331 0x5ac1134a8382d6 0x2a2e0b58a8a844f 0x1e4a0b5c16b0bcd) (w 0x1b722f3c6e907b6 0x179e2f383d907ce 0x702547c0bb0ed9 0x1b6a55ec05b034a)) (q (w 0x1db255fc77707c2 0x672560c0bb018e 0x1baa561c5bb0bde 0x179c55f4ac5923e) (w 0x14262848516957f 0x1554138819f03a1 0x18c0934ac78a62 0x49a564c6e90d8e))) (q (q (w 0x225c350876d00b6 0x286e23e8a1a9597 0x34003800b0d25 0x16f41994acd8f3e) (w 0x107c2058a8c959f 0xdcc1868326951b 0xb8e1a882e295a3 0x6ea569c4d51079)) (q (w 0x51a56ac1c1003e 0x12ea56bc1ed03d6 0xc841e94ad99202 0x5c2ae43d393ae) (w 0x3ba2aec243048a 0x22c05b40ef8b66 0x10bc2158630816f 0x232e0cf88ca95b7)))) (q (q (q (w 0x1d9256ec27304de 0x28e2465c2731196 0xbbc5674a398536 0x88c0748260959f) (w 0x2b8601f88d495bf 0x672537ca6f064d 0x4041384ae383f2 0x151c218808c95cb)) (q (w 0x2ba640e88e295cf 0x24b613a830b1259 0x2a1624d8a850931 0x55a575c0c70241) (w 0x55a576c0470086 0x2572577c0450082 0x6455b4045808a 0x289c1e1495d8746))) (q (q (w 0x104423a4af18862 0x1fec3ee87cc95e7 0x5943734af58fc2 0x1e7e2d5879e8dcf) (w 0x187457bc7e511a5 0x2be614e82c105b6 0x201a57dc0fb04e1 0x201e15083a50c5a)) (q (w 0x2bf605d80f31489 0x169457fc53d0f79 0x1fc4379857e9603 0x10c407482c1144e) (w 0x2c162cf8afe9607 0x1f044a78a0d0f01 0x2c0426781550f66 0x1f144ab8791099a))))))))) (q (q (q (q (q (q (q (q (w 0x133657f879f160a 0x66e0cd85bb0bdd 0x2bfc3cf84cd0dcd 0x1fc425488a2899b) (w 0x2c0c2188a2715e2 0x12aa267c0e90582 0x227433c87cd0a4a 0x1b9e218816f0d5e)) (q (w 0x10923c0c0af10f9 0xece1d783b30196 0x20cc3f787f10de5 0x1bce16080e9084b) (w 0x15843c8c8e711c5 0x1ece40a82428f3f 0xe9a021c0430641 0x13cc2bc47c185e6))) (q (q (w 0xbcc43e47c58866 0x10d41de47ef815e 0x1a023f8c30f0722 0x17d41bd48158b72) (w 0x8d4081894a8beb 0xe4c2da48a38732 0x214e1f888528727 0x16124a5c1c70bd9)) (q (w 0x252c0ce4585821a 0x23ce1c588f29297 0x2a5a506c1951545 0x1845754aa38192) (w 0x2c0607685b495ff 0x49a2fbc2bb0bed 0x42e94b0387d6 0x84183400181e2)))) (q (q (q (w 0x6540b981b88ba7 0x20661798818960b 0x1ef2583c0b50b69 0x30432c44cd899a) (w 0x11341c247bd81a6 0x220e2d48882870b 0x1f02584c2f90745 0x168c2ca4b0b8716)) (q (w 0x2c3626b85628b2b 0x15ea587c54b0ac5 0xc8c08b457b8582 0xc8e1c583a70782) (w 0xcca588c18d0ca9 0x10d421b854711e6 0xa640ba824a9627 0x2c3614f8b0c962b))) (q (q (w 0x27ca58bc0c910d5 0xa545874b198aa2 0x25fe266897e961f 0xcca58dc1ad0971) (w 0x15fc2be835d0a9a 0x153627d869686bb 0x12da165c4cd0595 0x198a34bc48109f6)) (q (w 0x14b424c4b1d81fe 0x8ae283822a963f 0x742490c0eb1241 0x133431741d1899a) (w 0x16fe26685be8c5f 0x2432464c4cd1191 0x133446c490d899a 0x203e266880e91b3))))) (q (q (q (q (w 0x22a2355c4cd0d55 0x13344c848a9899a 0x188626686209323 0x1a3b2c4cd0ec9) (w 0x13340054007899a 0x36266800c8017 0x27124dac4cd1369 0x13344e749c5899a)) (q (w 0x277626689dc939f 0x286210ec4cd0439 0x13345484a19899a 0xa1e26682869523) (w 0xdfa53ec4cd14f9 0x1334103437f899a 0x2b762668adc840f 0x240256cc4cd15b1))) (q (q (w 0x13344654901899a 0x13362668ac69197 0x3ba563c2290d19 0x198a077c6d70116) (w 0x152c5634b2181e6 0x2c8e0038694958f 0x832592c10904e5 0x8360d5821709fe)) (q (w 0xf02593c00d0cc5 0x201432b4b298616 0x280e0c28a029657 0x2c8e006800b1645) (w 0x2cb60c084df0935 0x2cbe0c084df0941 0x164a465c2d31195 0x3ec169881b0a62)))) (q (q (q (w 0xfcc1ad843a9663 0x1840e1435b8a3e 0x28140ab43f3860e 0x3ec169881b148a) (w 0x16444c8443b8e12 0x28b616a8a2c940b 0x55a599c2d503a1 0x1ee07c807b026e)) (q (w 0x159a09bc8e30dc1 0x148c1214b35853a 0x1c0058b268a47 0x15740ea82da964f) (w 0x2bc39c41d58486 0x148c2b24b378dbe 0x2ce628188a88a47 0xafc2f786570339))) (q (q (w 0x17be13082630b76 0x2cee07683110781 0x1b4a105c2d50415 0x239647286cd0166) (w 0x2a5a532c2d514c9 0x2cf604f83b90742 0x294a59fc45f01f6 0x24344224b41830a)) (q (w 0x225a422c2d10596 0x1d40404b4387d6 0x167446488088103 0x164c1688a909013) (w 0x21325a2c59d0aa2 0x86c0e8484d81fe 0x4bc0e84b47842a 0x23240a3814300da)))))) (q (q (q (q (q (w 0x2d2e07d8a969693 0x7425a6c18511f1 0x24325a7c2cf0592 0x60c3ea81b903fe) (w 0x28fc136888900c2 0x2d463ac822d034e 0x220a581c05b1605 0xac42138b538a62)) (q (w 0x3be05a80ee884f 0x22a45a385030a31 0x15b42b7834d0552 0x23e2281c55109c2) (w 0x1e4025456f82fa 0x4b4103404b8342 0x304069869096ab 0x2c743ab4b578d9a))) (q (q (w 0xa640ba8242963b 0x2d6e05780ee96b3 0x2d7620b820b1011 0x2d725afc22b1011) (w 0x2d7a5aec59d089a 0x8b451f4b5f882e 0x23244b481d096c3 0x28fc29a86ba92d3)) (q (w 0x7de0fb819c96c7 0x28c0568b3b0b79 0x2d4e5a9825296cb 0x2c925b3c81d0f81) (w 0xa3c0e84b25834a 0x22a45a7886c851f 0x293a5b5c2af16d3 0x3cc5aa4a4f80b6)))) (q (q (q (w 0x2b3e17a8ace96ab 0x2db608181090d25 0x1dc442a891d16d2 0x2b42de4b6f845a) (w 0x40c34840a38146 0x22a45a78b2510da 0x1bac3b88855123a 0xb7456740ad845a)) (q (w 0x2a4e5a78a9285bb 0x2dc645481ff0371 0x4825b9c1a9037d 0x7641214b75813e) (w 0x2dde1be847483b3 0x190c0e84b798b52 0x2df65978b7b969e 0xef20f9c1f305b5))) (q (q (w 0x2c7a5bfc30f0fc6 0x1aaa58fc9f309b6 0x21344ce8abd0592 0x231c571857e9703) (w 0x231c57185809707 0x2b8e20b8b448b03 0x1cfc5a2c90d10a9 0x3ec101812507d2)) (q (w 0x234c3c887aa970b 0x1bfc39f82a114ee 0x3ec0924b8787d2 0x1c2e116870a9713) (w 0x2e165c28b871711 0x2e1e39c80fb0b7d 0x2d3c4f34b85970a 0x8b4129891d121a))))) (q (q (q (q (w 0x424081876c93cf 0x195c40984c69717 0x2e36484873e9027 0x12e25c7c09f13ce) (w 0x2ac37446cf8d9e 0x204c3474b918dfe 0x40c0ca81a70cb2 0x1c2c0c180df0212)) (q (w 0x239453b88b30b7e 0x10c45c2855f171e 0x2e3e1c5809f0852 0x1b7c4f380ab0df1) (w 0xe2c5c28b8f0e72 0x2e162188429013e 0x1cfc5c7c91f0e81 0x1e8a5cac9e71727))) (q (q (w 0x3a5b7c73916de 0x1f4c05681030156 0x2d3c0c18b25114e 0x27c116891d04aa) (w 0x23944f78740972f 0x2e545b78b970e7e 0x2dbe04f8431170a 0x279c39f85a10e85)) (q (w 0x9b40cf8b44970b 0x211611687c9108a 0x10ec45e4b459212 0x279c5c2873f0e86) (w 0x77c165443b8852 0x2e425cac26d0372 0x1bb25cbc7c9131e 0x16fc44487030156)))) (q (q (q (w 0x28625ccc09f04b6 0x24740c18b990b3e 0x27c1168b971166 0x167c5984a198852) (w 0x286439f874311ca 0x27c2148b6f0876 0x2dbe04f89e69433 0xbcc5bf804d0241)) (q (w 0xe2c07d8b610f6a 0x2dbc5c88a770f56 0x3a5cbc09f1432 0x94a5cdc98b0206) (w 0x198a5cec22d137a 0x2e7e07f80f513de 0x2e863d689930921 0x2e6a5d1c51f123e))) (q (q (w 0x15f405682b90156 0x29dc5ce8b9f1746 0x1f94459818302e6 0x19ac45586b116de) (w 0x16fc06f87d90c92 0x57c3d140ab813e 0x9b22bec701015b 0x15f4454819f059e)) (q (w 0x1f945b780ab11a6 0xa4406f87d90c92 0x8b45cb82530b7e 0x2e34055ca19013e) (w 0x59407d86d28afb 0x2d8c3b382d89433 0x286616c830b1432 0x1ae652281670d71))))))) (q (q (q (q (q (q (w 0x15f439c8a19171d 0x1e92055c0ab0e7e 0x2d14376857d82ca 0x25f413682d11112) (w 0x94c0c1890d033e 0x2866116825b1166 0x120c29c809705d1 0x262c13681a7168b)) (q (w 0x2e643a386210596 0x2864459891d0306 0x188604f822d14ee 0x1ae250cc09f1709) (w 0x286439c809f01f6 0x188439f8a19117a 0x27c439f46b98156 0x57c39c48e591ca))) (q (q (w 0x1d0c35c86ef11ca 0x15ba055c0ab0c42 0x15be1678b4f121a 0x1db40d28b8b04e6) (w 0x18864f380c101a6 0x2da235cc547100d 0x1ae43e38253123a 0x2e2c5b087b508fa)) (q (w 0x1dc453b87ab045a 0x2dc235cc6ff0716 0x20fc3b64807849e 0x8b407d80cd017a) (w 0x151c150890a91cb 0x67c5a38a949217 0x2e2c4c288a90552 0xe2c48587c7045a)))) (q (q (q (w 0x25fc436828e9433 0x36c0be8093169e 0x28645b5898511f2 0x1f1c472822d0742) (w 0x1ae41c586ff1216 0x9c2049c0ab0c42 0x34c3b681a51716 0x24c11688450182)) (q (w 0x206c3b88b8a851f 0x1a942564621845a 0x18ec437842910ea 0x22a43e383a5129a) (w 0x1ed44c2838b0522 0x9b40ca819f034e 0x37c04880db05a6 0x188440d822d0742))) (q (q (w 0x24c3e4828f131e 0x9b2049c22d0156 0x8b4486819f0ade 0x69c50d868e851f) (w 0x4245a7865904da 0x5f411681730716 0x34c14788f9169a 0xa3e05589e70182)) (q (w 0xa3e147856f0fa5 0x12ec2d388c111a9 0x24745a744ad8a82 0x17445a2456f845a) (w 0x9b42e8c19f034e 0x94c0c1856f1316 0x15be1168a771166 0x242c56685a7164d))))) (q (q (q (q (w 0xcdc19d853f02be 0x33408d800f0682 0x14fe048838b01fe 0x18861358705169d) (w 0x1bf406f88130df5 0x1284288853c8d73 0x14461c5890b0d72 0x57c35cc9090f45)) (q (w 0x22a428887058e02 0x9b40ca819f034e 0x60c00e80270c42 0x24429f80db1236) (w 0x8b405583a10ade 0x2c9a00ec28f0126 0x57c4858acd13de 0x3c1a083370676))) (q (q (w 0x14461c580cd017a 0x1b340b289090df1 0x14fe382838b1216 0x120c04a897f0a71) (w 0x23e45a680db02fa 0x144429f88a91236 0x25f413881a50b7e 0x2ac1d0801d16c2)) (q (w 0x761478093045a 0x1d1c17582e90a71 0x96c44480f501fe 0x286c3dc4511845a) (w 0x12b429e453f8f5e 0xb2c454897b0a7e 0xee41d0826d0e16 0x24741298a770716)))) (q (q (q (w 0x60c2888173045a 0x94c53b85d11166 0x12b64598183045a 0xec13e86ab0381) (w 0x94c256898b034a 0x1992256c22d1166 0x8b40668119172a 0x36a08cc24f0122)) (q (w 0x46604881190c42 0x23e4332817d0595 0x8b413681191236 0x172434741198122) (w 0x14fe2e487b88a23 0xee42a085a107d9 0x1444066853f0742 0x4640d3809101be))) (q (q (w 0xa3c00e80ab095a 0x36a08cc3a10126 0x464048800301fe 0x24c05583a1095a) (w 0x192a049c01d051e 0x1bb206dc2531152 0x2f408cc2d30cba 0x18ec2a289ac895b)) (q (w 0x127c29c87a90c5a 0xb943478663074a 0xbac1a083370676 0x9c40d2838b0eea) (w 0x127c0668118893f 0x22a40e881eb095a 0x2d84148824f04fa 0x8b43e9897d01b6)))))) (q (q (q (q (q (w 0x7444c486648233 0x2d340be84831196 0x36c08c891b11f2 0x1f4c4be8271034a) (w 0xa3c00e809316c2 0x253200ec22d0156 0x2ac5c687390862 0x2532049c0df003a)) (q (w 0x37c05580930876 0x36e48487388127 0x1cfc08cc76705b2 0xee408486cf051f) (w 0x5fc550443b8a6a 0x9b407d8b4f01ba 0x2e3c1d080910876 0x37600e873f0126))) (q (q (w 0x15042d0811b07d9 0xee41d080dd0e86 0x376049801d0e7e 0x15041dc890907d9) (w 0x1a54063873f0742 0x24c04880dd034a 0x2b840e04093803a 0x8241b481d10436)) (q (w 0x14d413987eb0d76 0x46406ec2710466 0xee400e873f0126 0x7439f891f0e82) (w 0x46440b87428233 0x218a08cc093003a 0xa3a12ec73b04ba 0x4645c9801d034e)))) (q (q (q (w 0x11ec474428f803a 0x10ee25783698a3e 0x1d041d2863b10ea 0x9740c0853d0b32) (w 0x1cf439f838b0ece 0x69c14787431196 0x2ac0498119032a 0x57c06d4093803a)) (q (w 0x36e48b87428157 0x1cfc04980ab0ddd 0x604491401d803a 0x68c40987b48127) (w 0x243410a81b9032a 0x1db40c187d500c2 0x2ae06f80f301f2 0x234a08cc0530d8d))) (q (q (w 0xa3e150825d8f22 0x2c4c4558b65074d 0xe2c3068611103a 0x3cc07c876c893f) (w 0x22ac3588832895b 0x11c2288c4310fb2 0x1d41c48085027a 0x2b540e0803b00ca)) (q (w 0x2192032c90d042a 0x9441298173013e 0x149c0ca8065010b 0x127c13082650442) (w 0x1ba41f786f30852 0xbcc14786ff0156 0x37c1c583b90742 0x1e843aa82df0582))))) (q (q (q (q (w 0x743aa80df0a22 0x4f627f84b680cb 0x11f418789190921 0x5cc0da813d0f6a) (w 0x14cc1298255121a 0x1db4118812d013a 0x293c090804d00c2 0x101434d45118192)) (q (w 0x11cc55d837d0a7f 0x2ca425d456f88ee 0x1ed433484ff0fc2 0x6ec0b986470922) (w 0x243410a82f30716 0x8842938195010a 0x1bcc24f826104ca 0xbcc28886e901d2))) (q (q (w 0x1d5416f82c10716 0x1bfa032c065003a 0xe2c0328085851e 0x127e2d1856e80cb) (w 0xe8422680ab07de 0x17263e483b90716 0x17460e888dd10ed 0x14422e4c0650b91)) (q (w 0x113424f451185e6 0x14441d083b907de 0x144603285c90f92 0x2ac2e4c1650dd1) (w 0x59c56440ab8716 0xfac05581650c43 0x2ae3d083b90742 0x702325c2150385)))) (q (q (q (w 0x2aa32ec2150342 0xd6c46b40ab8a22 0x151451a87b5061e 0x19dc35285650b46) (w 0x265c43784d50c92 0xe2c17988e3111e 0x14463e4844d08be 0x1a5637f815b0dd1)) (q (w 0xb7c37f82a10a21 0x1960558065003a 0x194288c15f0f41 0x271a032c0ab0dfe) (w 0x216a055c5530896 0x110403a869b1152 0x16a41c4824d0896 0x112c34d424d9462))) (q (q (w 0x16a405585ce8ddf 0x2ae3e382b11106 0x1ed43238b051025 0x173e10a838b14fe) (w 0x1ed427f893b15b1 0x2f412a81730c8e 0x18402d876d0462 0x22a415482150b9e)) (q (w 0x112c5bc45cf8772 0x154c270869b0e0b 0x22e42e785710aea 0x29d43b6470b8b52) (w 0x48405e80cd049e 0x4d609a89ea849f 0x1db409a87150d35 0x854127806100b6)))))))) (q (q (q (q (q (q (q (w 0x4d63e385a91152 0x15d42a984e10d35 0x16a438281350ae2 0x6cc12841358f8e) (w 0x146c25d85cf045e 0x1ed427e888515b2 0x1f841e086570616 0x1a6c1be88e30c76)) (q (w 0x16a438584030826 0x93409a41b38716 0x141428c41358f8e 0x936454856b042a) (w 0x2f4066807b0ed9 0xdf412686a9049f 0x100c209869b0896 0x1f1c21385a9026a))) (q (q (w 0x190433781b301be 0x1f1c1c582f311c6 0x56c37f44278f42 0x2ae20b80aa8b9f) (w 0xe843d084270d2a 0x12b2213c7c70772 0x1aa61588aa30faa 0x1aa4385c15f0dfd)) (q (w 0x1aa61d083b908be 0x1f6239dc05b0ed9 0x172239ec431144e 0x109e3e384270d52) (w 0xe2c354cb2b11c5 0x19603284268eeb 0x126c1a9821507e5 0x9644b88a03121a)))) (q (q (q (w 0x99a1f9c1850192 0x11342ca4267861e 0x1ed413382c10f92 0x65448082050402) (w 0xa9c15682150376 0xf43b64205921a 0x2d1c06081c30376 0x81453d82590faa)) (q (w 0x22ac1914205830a 0x184440e85db04cf 0xc3c3da43238c1a 0x1f845b983c1084f) (w 0x215c3b6863b00b6 0xfcc38e8595819a 0x157c0c2838b0742 0x1a521f9c7ab13b2))) (q (q (w 0x1d541c583f3040a 0x1db2102c7a10f56 0xfce527812100c2 0xd6c5678347064d) (w 0x147c2a484ab06be 0xa8418785650ace 0x2dcc3da830f077a 0x1f8443a86290d4a)) (q (w 0x1904437890b00b6 0x215c37f876d0c76 0xfcc04f80c9019a 0x3ac07686e913b2) (w 0xe2c10280df01d2 0x1eac0c2875505be 0xd6e5a184ac840b 0xee41d0870b1546))))) (q (q (q (q (w 0x7410285c908be 0x1644cd420580ca 0xb04191826086bf 0x32411087c90dd2) (w 0x9641288837013e 0x27ca191c4170562 0x25c452647a98b52 0xe2c2ca87ab030a)) (q (w 0x1eac4ec87c7030a 0x6143aa83230d2a 0x257a191c7c70f56 0x61438585958562) (w 0x1f2452186949027 0x204c3e387ab0e7a 0x1eac3aa83230f42 0x212c18e43238f8e))) (q (q (w 0x68403c804b100e 0x7fc0ab404b9152 0x7440d080790372 0x15cc2b884e908d2) (w 0x1194127869a900f 0x14c440384030826 0x49c0258a7b04a2 0x3343b6805b16e6)) (q (w 0x6142ca89d907e6 0x201e49181d08097 0xee406f804b0a21 0x1ba40c285950dfe) (w 0x8143e3832301d2 0x743aa80650f56 0x29ec4b788068097 0x6fc0e181fd1152)))) (q (q (q (w 0x8163c8856480cb 0x12a191c05b13f9 0x135c5694511878a 0x223c0f785490a96) (w 0x964148890d040a 0xe2c14745958192 0x2d4421889388f23 0x11f426b8751122e)) (q (w 0x5cc24884950a3e 0x1ab402582df0b2a 0x19bc4cb862515a2 0x741c588e30c82) (w 0x201e48b8758892b 0x1d3424a86f10f22 0x12c00e875711e2 0x192a24ac511090a))) (q (q (w 0xe2c102479180c2 0x32412c82911027 0xa4410248378a8e 0x293c3498841108b) (w 0x2b9c0c180c90716 0x125428888370a8e 0x212e48b87a4906f 0x243c2ca862515a1)) (q (w 0xa441c582f31096 0x7416f80c904b2 0x13fc0aa45958096 0x8bc0e889170f72) (w 0x11f4102829104a6 0x19bc248851f08f6 0xbcc42588e30c82 0x174242bc0c90716)))))) (q (q (q (q (q (w 0x5f442b45d1921a 0x12c41b859502e6 0xa3c37c45958a22 0x1a62147c38b15ce) (w 0xde40e1805b00c6 0x77c008801503b6 0x7bc2f581d102f2 0x1354248883d0666)) (q (w 0x147c2a4854b09ae 0x8bc1188205111e 0xb7c12c82550522 0x238c320866f003a) (w 0x265c3128ad10716 0x16c332483785e6 0x215e48b8b470386 0x8141488251045e))) (q (q (w 0x245c10f86ca90b7 0xde42a0811f0386 0x17ac0bc801503b6 0xbc4248833309ae) (w 0x216c28f8549091a 0xb7c41b80bd019a 0x1904337804b003a 0x1894568838b11c6)) (q (w 0x1c0a2f5c2f3132e 0x147c10289170542 0x19bc2f581730922 0xbcc42588e30c82) (w 0x1654147804b0716 0x198a147c4950a22 0x192c2cac06100b6 0x96412a890d0462)))) (q (q (q (w 0x2a7c25c45eb8192 0x1f6423d830b01be 0x19ac44e8491116e 0xe2c41886ad0d5e) (w 0x2ada41bc1730862 0x191c50d8b7f0026 0x2a7c25d485b8716 0x15fc18580df09e2)) (q (w 0x1f843fd88b70fb2 0x147c5d082c10cd2 0x12144c9838b106e 0x216c3db81730862) (w 0xb7c21885eb02e6 0x4e43d184851326 0x245c3e545eb8192 0x1c022f5c5eb106f))) (q (q (w 0x1e8c2f5885b82be 0x742888495051e 0x134c3fc428f8096 0xa4424e849b05da) (w 0x1d3c0c28a3312e2 0x196224ac0c90716 0x20ac29e451181e6 0x293c4b8869300c2)) (q (w 0x3243cc818513b2 0x1e4442b45eb95ce 0x95448682a70462 0x1eba32cc0c904b2) (w 0x19640c28791922e 0x7424a83c50bd6 0x10ea24ac28f0096 0x6fc3a88195061e))))) (q (q (q (q (w 0x18ec02d887516e6 0x27c06683a50d0e 0x1d3c0c289d90e3a 0x2b9c3c8443b8716) (w 0x1c741e285eb8f32 0x1bec48587ae8cb3 0x2acc24d46878716 0x2b9c48586f88ff3)) (q (w 0x28343dc48578716 0x199402d8b73037e 0x18ec43a8369122e 0xf142f58857074a) (w 0x196404f80bd019a 0xa3c24a843b0716 0x4921b4c01d0096 0x1a1a288ca4f0a22))) (q (q (w 0xfa44f88511013e 0xda40c281830bd6 0x12c00e84950876 0x243412c4369851e) (w 0x11ec415443b8192 0x18ec43a853d095e 0x2dcc3db830f074a 0x1c7404f80cd0cc6)) (q (w 0x6fc0ca81fd0876 0x6144ec85950386 0xe2c14783690f5a 0x16d456d428f8096) (w 0x12c48f828e86d3 0x125640f88e2851f 0x12a032c18500c9 0xee41d088bb1212)))) (q (q (q (w 0x126a025c28f0096 0x2d0429e882b156a 0x2aca147c1850902 0x9e24e849b004e) (w 0x153c11489ed1365 0x8bc0be81d0895f 0x2434288c25304b2 0xd7e10c835e8bd7)) (q (w 0x1ce232cc0e90e79 0x36a343c73f078a 0x1a1e369868715ce 0x207e20284150019) (w 0x1cc242bc04b1719 0x1cfc3a0801d0d0e 0x215c45d401d8096 0xee41d0801d0222))) (q (q (w 0xe8a00ec04b0e7e 0x247c00e466d8cda 0x2cea00ec04b0e7e 0x12e1c588e3100a) (w 0x21bc28f86a50ac1 0x135417c83a30cda 0x2cec18887e28d0f 0x1f8e2a889508e83)) (q (w 0x236a402c98d1321 0x1934455867b0d62 0xc4c21b84f3077a 0x9361be824c8627) (w 0x2934030805b05d5 0x1960c289d900ca 0x10a433dca350f69 0x105620a853e90af))))))) (q (q (q (q (q (q (w 0x14fe21f84490d35 0x28d2431c22f03a1 0x215c3ec48778852 0x238c31d87e10eea) (w 0x85428d48578716 0x19b6179866c9107 0x22260e889010279 0x191c324881d0479)) (q (w 0x11f4179838b0cae 0x2af456a876c847b 0x2a4c51f821b046a 0x183245cc1a701f6) (w 0x88c16082611252 0x3760d380dc9183 0x235a46dc17710c1 0x10dc1868833113e))) (q (q (w 0x1f242a38812913f 0x1eac00e829d0b46 0x23061c588c09027 0x89c0f9c2c303e5) (w 0x171c1258b1502ee 0x21f430e86ad0c8a 0x12b40934227874e 0x21bc3528b348497)) (q (w 0x204c3e3487d91a2 0x39c02781169027 0xbcc3f782270bb2 0x2c82073c5470716) (w 0x13c425d422781f2 0x204e2d5881291cb 0x2d3a474cb5507e5 0x1db4426899d0302)))) (q (q (q (w 0x3ec47480bb018e 0x2e22478c46d08d2 0x1bfc4788acb0176 0x72478c547115a) (w 0x1b1a48cc6e911da 0x23c448c491b82c2 0x23c63e38813003a 0x23c448cc5a30f91)) (q (w 0x18c432b847e91e3 0x10dc21a86331156 0x2564306861105de 0x88c1c582611182) (w 0x2d5223fc2c10a8e 0x4941f9846d08d2 0x11a404f85c288d3 0x11fc06f80e90dd2))) (q (q (w 0x241437f829d0ed6 0x7424289190446 0x267c15f816a88d3 0x1f9454d82610486) (w 0x194432486130b8e 0x7520b5c223053a 0x234a0eac61f0b8e 0x3b407581d50d4e)) (q (w 0x88c14e82c108fe 0x23c4234875488ff 0x1b3a234c8130f8e 0x2d3c56e4633834e) (w 0x11a62d584688d9f 0x204e07c80f30cc9 0x2a2c3128ad10665 0x814025890f0a92))))) (q (q (q (q (w 0x12e1c5868705e6 0x243c121848b1669 0x88c14e88590fca 0x1f6401b83689183) (w 0x183432482630782 0x170c05380b51182 0x37c07d87550446 0x1ba414e876b0716)) (q (w 0x131c3da403791da 0x205c1b4c195034e 0x1eac179890f0cee 0x23c602585c29183) (w 0x1a1c01b88c10eaa 0x16b43b5838b0f56 0x1e8400e87c7053a 0x1534213403788d2))) (q (q (w 0x5ae0b583c10616 0x3ec3aa85c3016a 0x1ba414e838b01be 0x170a213c48511da) (w 0xdc213854d967a 0x16b4476829d0dd2 0xde234801d0f8e 0x109e46988470fb1)) (q (w 0x83c3068a630385 0xb0403089d504c2 0x1d343d286930446 0x1d3c12e87588b5b) (w 0x170c02587ae908f 0xa741c5884715ce 0x109e2188426908f 0x3e407988470b59)))) (q (q (q (w 0x7414e859f01f6 0x11a406f81110dae 0x8f43cd45ad806e 0x1e643d280dd0a8e) (w 0x1dd43dc423d8772 0x8f421387af01ba 0x1e9211ec29d0772 0xa741c5879904ba)) (q (w 0x131a460c01d04bb 0x1ee441e84ab03f2 0x189433b80dd15a2 0x15242a5890f09ae) (w 0xbcc447851f0a8e 0xe2c34383b9040a 0x1a8c07785b68957 0xe2c16c88d3006a))) (q (q (w 0x1b5c2554035853a 0x230401a87af0222 0x7414e825b047a 0x211c00e40ef8222) (w 0x3bc12e81110dae 0x167c2d68469003a 0x39c3d240ef806e 0x742348763053a)) (q (w 0x2602073c0370b3e 0x39c36f423d9042 0x11a411c8b370f32 0x109a073c0ef003a) (w 0x22d401ac29d006a 0x97600e88ed04b6 0xa7412e88f10da9 0x1b8400e88ed0dae)))))) (q (q (q (q (q (w 0x7407780e711da 0xe2c4a940e7806e 0x3ec06e87b701df 0x1e8c1dc87cb0862) (w 0x167c07387ad08d2 0xdd415e425d806e 0x10b4568846303f2 0x197c4498b590afe)) (q (w 0x184c2e387fb0c52 0x191431d8641103a 0x1dbc1c582f311c6 0xb04218801d0446) (w 0x1eb423487a30f96 0x976073825d0eae 0xc443a0802f11bd 0x152642f8a388957))) (q (q (w 0x16de11185ad91a2 0x97601b859f04b9 0xe2c179880d0f99 0x9740b286ea8cbf) (w 0x39e23480e70f46 0xee41d080fb07d9 0x11a401b825d8a82 0xbb41018b7c8d0f)) (q (w 0x20941de83a30852 0x234c34e86a30fc2 0x22b418786f90716 0x3743cd8547053a) (w 0x1a4a101c3b90f4a 0x1d0640d8aff046a 0x1be429a889910f9 0x6044ce87411036)))) (q (q (q (w 0xfb400e838b1196 0xee41d086870406 0xdc0738541003a 0x6544e1420388d2) (w 0x126c0dd890f08f6 0x2cbc26f818105da 0x1ee418786cf0436 0xa7448b83b901ba)) (q (w 0x11a401b80e704ba 0x80c476825b006a 0x167c3d24203803a 0x1d3400e848508fe) (w 0xb7c073803708d2 0x285c0d8425d8406 0x70c0df864b0a1e 0x3cc3328061030e))) (q (q (w 0x7f40d8447b81f2 0x1d060e181bf0d0f 0xdc073859f08f5 0x97414e84270406) (w 0x109c45a801d01be 0x974476829d006e 0x1d62213c0df003a 0x7543594035806a)) (q (w 0xb04170803308f7 0x29c11188950e7a 0x1b2a406c29d0b86 0x27c4068a4502ce) (w 0xb7c14e80350b86 0xe7c510403591da 0x54c04c8131025a 0x2662c385830b12))))) (q (q (q (q (w 0x74242859f0069 0x1b5440688b4806b 0x9744768427006a 0xdc00e820305be) (w 0x2dfa01ac0e7090a 0x60417681c3009a 0x1b3c101c21b165e 0x167c3d187cb0862)) (q (w 0x97406e87b684bb 0x39c1c583b901f6 0x97601b803508d2 0x109e08181090cc5) (w 0xe842a0825d07d9 0x97623480370772 0x37c39e859f0f95 0x10b456783a28b07))) (q (q (w 0x1924455881d0d62 0x24dc18980eb01da 0xc3c1c582c115e2 0xbb449486ac885b) (w 0x10c41608a110afe 0x13c404c87cb0a16 0x8e41dc83a1142e 0x160c1c585b70e02)) (q (w 0x9743ab803701ce 0xd400e84690f46 0x1edc21689108133 0x9743ab876f0132) (w 0xdc01a84690f46 0xde11a876c806b 0x181204cc8150515 0x2d1c0e040e7861e)))) (q (q (q (w 0x1db442681a50592 0x97657f81210176 0x11ac3f48b2f11b1 0x2aec5aa8151060e) (w 0x1472216c12d0176 0x10b4232846715ae 0x21e413781b7169e 0x2ec0968125013a)) (q (w 0x16c031876d046a 0x1e8457f83a104ba 0x151c07d88ad0dfe 0x6de00e80350f8e) (w 0xa741c5820508fd 0x1dac0db87550a8e 0x2cc20dbc01d0f8e 0x1e8401a825d889a))) (q (q (w 0x119637481b70f92 0xcfc29688d50969 0x1dd43da8a3509f6 0x203a233c3b9090a) (w 0x61c3a081c30436 0x3e403084670f56 0xd406f844d095a 0x11940db87c90f42)) (q (w 0xb3432144678dd2 0x2914527842c88d3 0xbcc52a809f07e6 0x2bfc1838b2f0f56) (w 0x1e8455d838b0742 0x7e7 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509329287318229683920247373133037572),(2,972894629648474259),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(14,6235476935654773530676),(19,1031448573710205077),(26,77682781830419692210806869),(27,1116993324915409028),(33,126457663250575),(34,118758464233607),(36,109413689344135),(37,1393940871913751133015030923520538729920241685),(50,1139536611954204825),(61,67103426701358951602208903),(64,792729751416569992),(66,74959156772283885143367762),(70,38388007008273741109698615),(71,1270064574820999191),(73,1139536614974136489),(76,32947139744644019507281964),(81,15089819494548301324294),(85,5132063715993331680524080648487036),(86,138553498501149),(91,163423802254450953630540414980),(109,136901278285876),(110,1040449173949063318),(112,1396149973036507155),(113,1540287703248216083),(115,4685936918815998386196),(119,463926293265309781),(120,767606847874518221259964350482),(123,972895729159970963),(140,136349105725449),(154,614086269680284576124801040508),(155,12544812874406124208152),(157,11363649242107861958661),(158,127008761045158),(165,8228238735114278961292),(170,1121527164602957921),(172,140204444541154),(181,2843682610972326964518747752141487156028948484),(182,118761685459092),(183,14093884498193632993367),(184,127006881996969),(188,1315079681447600132),(189,1315106069726666756),(196,1400652473018236948),(200,1026918033095172228),(205,59485062437019034444379789088444694532),(206,1324114368627269638),(215,8523413684433464918150),(217,42041865961407397902295326062438686742),(219,41875712323276534987744287262761476181),(227,1769972931565568044),(230,9445804942310728138925),(232,12483674284),(234,8782530966338594059775779054698502),(236,11363685274753373192237),(237,3837377678728411873288),(238,8117540287063797440645),(240,140753461969069),(249,14094753694022032130095),(251,1324114369768120326),(257,567028830269870426521837690962),(258,4612235513112969232444),(259,8191345246967061201044),(261,1153061707238989974),(262,127005875363985),(270,1153061708313002129),(275,1134991228871409788),(277,9408979015306290380975),(285,1148541614937571473),(286,314473646274736963223181312038),(288,11363464595622852853780),(293,1117011465112453252),(294,633901772974235568542737408169),(295,614085362912249989045664555157),(302,1153061707440382105),(307,1062255322732092060519150829588),(317,126941712344346214680379418),(322,140203706269883),(323,9445881522748464226476),(325,1639370194458083372),(326,124258908332187),(327,9187519006129589231785),(331,999885439006564494),(350,63473212927221098099327446318045315116),(357,140200551833772),(364,4686035998007800537158),(366,32039855016569794759639046),(367,1491011),(368,14093884498192760496183),(369,1153060606586691772),(370,108311694327940),(371,109411205955716),(372,116008275722372),(373,124804368744580),(376,13134644787616005505101),(386,125358554316997),(387,116561924366468),(388,125358017388676),(393,38387232159450403762200638),(396,999917878962151559),(398,126458200178887),(399,1031448573240713380),(400,126457663250566),(401,118758598451335),(409,15053020595190753755202),(411,112709740839044),(413,113809252466820),(415,1148556458747240655),(416,120406322233476),(417,1121518367436087446),(428,116558702321748),(429,614085967227608355171709690007),(430,8276168942867201469388755357417534),(431,779215654804922503),(435,117658213949526),(436,108208011264821522823159895),(447,1013429776952729733),(450,140204712927415),(457,14647106653327127003140),(463,981902380739747986),(470,8449626718586067517589),(473,5111721883152247919017177722159257),(482,16711950489),(485,1400667318371532822),(488,7969961814377993674887),(489,67103352950438941372235908),(505,12857049295173027677117974693961858170324899658835560539529266),(506,257522057164172478927826354196),(509,9371954918370892693659),(522,1117016417478754461),(529,1135030266232471708),(530,38388006882169101574660118),(531,1135007721545826428),(541,815247201072816281),(552,139102919516317),(562,41875712357943691016241130782929362968),(563,41875712323275929750062217254467706904),(564,1148539963320803478),(567,77380661308244735987212496),(573,7768410486156010538578416490397702),(577,15436906723),(586,194070580994130),(591,9408956494009417269405),(597,257517825333508018466520743943),(598,136349710737540),(599,38387453497858540018556983),(600,139648446742625),(606,945856013818933400168695578686),(611,1612345298226176038),(612,210015244607582),(613,1135037413527748780),(614,9335183005420361162902),(615,38387896242242555199545369),(616,1144052860663316666),(620,1648386740299874350),(626,1153060607526371541),(631,1837529677708247086),(635,139104932864213),(636,314470321470415540720478142508),(641,9445881522746249617577),(644,76775497444674020832575662),(648,846776247426293908),(657,14020912673427993042980),(661,131406002446470),(669,17114800344),(671,1148554259522642124),(673,16711950552),(676,1535774205734699037),(678,5030592225090161301981539806445621),(686,6247229765882061438279230744051718),(695,9445849982156836372637),(699,1711436586065690677),(701,1720444884832075831),(702,139653010145305),(704,520002970203373534781682071319324047876102),(706,1013431976379195575),(712,140754603163823),(714,9297920205609078169724),(720,17114800353),(726,382851051860410397),(727,1751936540138848260),(728,2810165),(729,1769950938648330244),(730,1787965337157812228),(731,382851051994652701),(732,1751958533056086060),(733,1823994134176776196),(734,1842008532686258180),(735,100617461874836),(736,1878069768117198868),(737,562996686692458516),(738,1391681010038964244),(739,3547445),(740,16644243553),(743,16644276249),(744,1148517422460141725),(745,116561924366473),(746,3350807),(749,3514649),(750,3186971),(751,3219739),(752,3350811),(755,119311306506264),(757,815247201408360596),(759,465557787297453161141415005420305732648964),(760,3350823),(761,126035017979635242799349786),(762,262472305868950137102397882384),(763,14610298722576773791788),(764,1819512527466643500),(765,1842030525603495980),(769,936843839980814476),(772,8412530547011919970441),(773,3383607),(775,3137847),(777,3547447),(778,14499618272979467206722),(779,14942340130748496445506),(780,13134550210374361849892),(783,3547457),(784,9150557930998249299992),(787,3449161),(788,3481929),(790,562996686692442132),(791,1040435979809554582),(792,14610298737421724516418),(793,8523413693229625057414),(794,1945622115810689074),(795,140204713033950),(798,13208364209916567396439),(799,8302025743849005637831),(803,3800484190580992409622),(805,96218610172040),(807,3449189),(809,3318111),(810,92368775725188),(811,1540287703248683030),(812,4685909891720541560857),(813,954843394345042004),(814,96218609942663),(815,3800484194429417725972),(816,3514721),(817,1134987379439861884),(818,1143994578694602878),(819,963850593599782998),(821,3416421),(822,3984965149814424248402),(823,3481957),(825,2924853),(826,1616849445528829960),(828,3449191),(829,9445881521099868192870),(830,3137845),(834,1765480330611507246),(835,1035927981732978822),(837,118757524684933),(838,1860053722890649650),(839,1035908187637710950),(840,684627416702812184),(841,1008886589873487968),(842,16644276376),(843,140203236565158),(844,657604719426961424),(845,136354073264332),(847,4686035991410395086877),(848,1116993323170717828),(852,3800484190580992786454),(853,105015844151461),(860,138555176222816),(861,1040455772025577641),(871,100616858050710),(875,548888),(876,1544768760739938326),(883,38388006954236044213231703),(887,1117016417613070540),(889,4686035996358532849689),(898,139103322210511),(899,116561924366501),(900,824251650810216583),(901,16644276321),(902,792728653515661445),(903,169880251416596),(904,169880385658900),(905,968374537145360519),(906,1153060607928934576),(907,9445881507353757687953),(908,140204712976574),(910,9298190436981426847892),(921,1153052361860325581),(925,9150346253019401756804),(926,4685909891720541560854),(928,8486322021958314688646),(930,8006846303024618815652),(931,1148555905836744852),(941,1148541614803321039),(942,99516809379987),(943,923334691171475592),(944,2576128491667288936085707345477676),(946,1148518522240204950),(947,1035926876180766772),(948,1144039658134085701),(950,136349240836228),(952,824258248953725061),(953,9335065929974743187652),(954,463926292795531286),(960,15384967400829514850329),(968,136904499511396),(975,4612235516962333696082),(980,1139548160047980764),(985,1400652473018236964),(990,8412530535465772695652),(992,1531279404348096532),(994,14093884496543895789647),(998,1540287703718486098),(999,12618036870511105556559),(1000,99517413433477),(1001,104465887043734),(1002,846776247090651269),(1003,1720444885033271358),(1004,1540282755446382614),(1005,779213455781740692),(1006,1720444882952806462),(1007,11363577188362450542617),(1008,3383639),(1009,1153061709319774398),(1010,3416445),(1011,9445746397716005191887),(1012,131401304367238),(1013,130857387319462),(1014,9445872495206566863053),(1015,15385039467769401614361),(1016,1540300898462031959),(1017,1153061709319676109),(1018,186922815889428),(1019,140202162692249),(1020,8449626715836214706308),(1021,3383679),(1022,3137917),(1023,84122774044758),(1024,13208364209916567396422),(1025,8302025742199402438809),(1026,140754602934444),(1027,136901412503606),(1028,9408979012007419560093),(1029,3137889),(1031,1153061707843354796),(1032,3121461),(1033,1143998428126150782),(1035,140200014823574),(1036,13134550210373489418276),(1037,140200014921878),(1038,3416405),(1039,1013431426018943123),(1041,1720444885033402462),(1042,3449173),(1043,25692699239112873404039188),(1044,123709488251033),(1045,9482657902458339401864),(1046,1720444885033402430),(1047,1153061709319864508),(1048,1720444884831944759),(1049,1720444885033271351),(1050,1040449722765156487),(1051,138555176239228),(1052,689132662241525788),(1053,1153060608197492924),(1055,824256599686299783),(1056,103366241001619),(1057,117110606307475),(1058,6973432276892619808850),(1060,1013430876867567764),(1061,136904231075936),(1062,855784545856987271),(1063,59848580340445931772117127),(1064,9445872501803636400285),(1065,5132063715691100230139965900783764),(1066,103366375415956),(1067,633902378359604118451779182614),(1068,3416373),(1069,138548935098465),(1070,1153060606586618013),(1071,2793781),(1072,25692699239113973116993556),(1073,99517816225964),(1074,257522057164249056065618214932),(1075,7748434238013413949587),(1076,7748456756011550802067),(1077,1139511323186667668),(1078,855784546259771542),(1079,3514709),(1080,1153060607593250925),(1081,1013428677844189334),(1082,3383655),(1083,1153061709118496863),(1084,116010759012502),(1085,77380587521269540660576461),(1087,1153061707440652496),(1088,1040428282288341127),(1089,1153052360450629801),(1090,1153060606787821737),(1091,115465033918152339079282710),(1092,1040455771220181161),(1093,3121509),(1094,1040449173949046870),(1095,4612172462718186045500),(1096,4686035977664687652902),(1097,1396185707164614694),(1098,572025875844210726),(1099,972870438781919365),(1101,1017933926738911410),(1102,3449175),(1103,4686035992510108131383),(1104,1153061709319880926),(1105,117110270566547),(1106,208923115102330),(1107,104465887019161),(1108,139100905971886),(1109,3514711),(1110,4612235505416387600413),(1111,4686035996356855111709),(1112,1387141674270367780),(1113,100617461989524),(1115,12618144956902162448454),(1116,1117019713463197849),(1117,1121519466880598168),(1118,1121519462718824533),(1119,1121512865649139799),(1121,792726454156796037),(1122,118209647976595),(1123,1396149973036736550),(1124,139100905914525),(1126,1396185707164639270),(1127,83572548182040),(1128,1531270608053510173),(1129,208915733127228),(1130,117661570228358),(1131,1540282755446382662),(1133,250089580634885929502739955717),(1134,140204578291884),(1135,26297162157928486757777430),(1136,186923755413524),(1137,186923755413586),(1138,127006881923183),(1139,3121493),(1140,614085362985865815360321798292),(1141,1153045214162247887),(1142,68725181423641),(1143,1531271707766267929),(1145,15385147574503235821645),(1146,959382732328190084),(1147,186926976639044),(1148,103366375415972),(1149,140754200305877),(1150,936845491261546632),(1151,9445746394416664912029),(1152,1040433780048076967),(1153,1031424932129906845),(1154,562996686222671901),(1155,1153061709319749822),(1156,2040033),(1157,4686035991410394767380),(1158,103915996954781),(1159,1878069769795043388),(1160,141303955308668),(1161,9224371956933029675165),(1162,1148538865957093533),(1163,2089209),(1165,16644177945),(1166,99517749108884),(1167,2072825),(1168,1396163717401862163),(1170,1531332180906229780),(1171,1720444882952634419),(1173,127008962560166),(1174,846811137941312940441556729943),(1175,1121513969187749985),(1176,1121513965160767573),(1177,1607853794636169276),(1178,1153061709319880894),(1179,12618144956902162473030),(1180,945824577910286286126261583916),(1182,1031448573777313925),(1183,1540278906014556182),(1184,188571949088788),(1185,16711868629),(1186,990895282651824275),(1187,7674638263315883761806),(1188,1126024165952250003),(1189,32040297616812779986280454),(1190,423386199433068564),(1191,16711852185),(1192,1153061709118447806),(1194,257522661737848336671119294472),(1195,16711868569),(1196,38386863152510234679238678),(1197,1071983720276615343),(1198,56493954600969034386773374402056871957),(1200,990912327162503316),(1201,1121515615502409814),(1202,127005875388591),(1203,103366240837765),(1204,9335043388884110254228),(1205,1153060609606852796),(1206,1153061708313157822),(1207,124807187701924),(1208,124806717800596),(1209,1040432131183132807),(1210,999903582626168977),(1211,1135011021691650204),(1212,1031423832416747653),(1214,100617462079638),(1217,1013406682913538184),(1218,103366241173637),(1219,792725353370058887),(1221,104465887043719),(1223,140200014946457),(1226,1531279404347662361),(1227,126037194979186909125451844),(1228,3456759802610970293228846808983953707041439748),(1232,1153061709319749815),(1233,13208337187768912502791),(1234,1153061707843240112),(1235,13134568226422474448964),(1236,999919528229519510),(1237,66498779337639292866560134),(1239,972877035583185029),(1240,76170185763930494244798588),(1242,140204712902837),(1243,127008761110703),(1244,140204712566957),(1245,981902380337037398),(1246,208919893893245),(1247,1139548711078707404),(1248,5571380636553549897766),(1250,9445872503453373743292),(1252,8412688192243149996164),(1253,1153060608197230779),(1254,9445872513898264363165),(1255,9445872513896452366510),(1256,1148554809681100897),(1257,9445881514501657575622),(1258,4685743240939995267094),(1259,8523395679932774531204),(1260,1031423831812808851),(1261,114360954527884),(1262,959366238379032733),(1263,792713258406576263),(1264,130307430326404),(1265,1396172513025081391),(1266,936845489248256133),(1268,1148538315999994054),(1271,139104932864153),(1273,1153060609606852828),(1274,117661771554950),(1275,1540298698834763798),(1276,140204377366732),(1277,16980582616),(1279,118757524643975),(1280,118757524668551),(1282,1153061709118423212),(1283,1878047779361038365),(1284,125909249466541),(1285,129757876101284),(1287,707149264204210309),(1288,129757876101316),(1289,788221753742688392),(1290,1040457421293019271),(1291,1121527164602982497),(1294,3800484189481279455252),(1295,267426484283635822124312592404),(1296,1126026915805282482),(1297,1387141674270367764),(1298,990910679573217413),(1299,12655038445049581330454),(1300,15385134050509878386741),(1301,1535760461839351828),(1302,140754602934447),(1303,1153045214564941969),(1304,1139534415682830481),(1305,1031427680908943508),(1306,1153061709118496990),(1307,1153061707440578750),(1308,1387155418031472669),(1309,9445872502353392214173),(1310,140754602811582),(1311,1040432131183288470),(1312,17114833071),(1314,761192459732680849),(1315,999917878962176135),(1316,1121518367436087431),(1317,16711950551),(1318,139103590695076),(1319,92919001415815),(1320,990910679572709523),(1321,127008962543780),(1322,25692699239116721896177684),(1323,9482775003198496850098),(1324,1396185707164639254),(1325,11437553330685045284889),(1326,999919528296767623),(1327,140753327743152),(1328,1387177408264028196),(1330,1148555359436914863),(1331,129757741613093),(1332,1153051260871901359),(1333,1153061706299728048),(1334,69521425955105635693084806),(1335,812166045325699549840840114244),(1336,140204712960220),(1337,959366238378950809),(1339,1031424932129874068),(1340,981901280825409620),(1342,77380587570814084632092829),(1343,127005338443912),(1344,140203236311206),(1345,2576128490155799620174094440783916),(1346,8707894651362471149736),(1347,71335072983966311997833381),(1348,1040457421293019305),(1349,15089819494550180372486),(1350,9335047910074916995096),(1351,9150292209824074612868),(1352,9445872513898734149806),(1353,100616858026137),(1355,74961665921338909469622420),(1356,779215655408902277),(1357,1878069767647412269),(1358,115465033918153988346667030),(1361,614085967227608361768779456662),(1362,815244452427899013),(1363,1013406682913554568),(1364,116010624778388),(1365,1153045214430691535),(1366,1008890439305035872),(1367,15385156568508619440178),(1368,1400689311288770615),(1372,69219341839931097863897173),(1373,1153045214564819101),(1374,824255500174696583),(1375,1121515609998917656),(1376,1116979029519540358),(1377,30830043577577798159613956),(1378,136899399221272),(1379,15237573608719084118071),(1381,74961370633798502436774034),(1386,96768366002309),(1388,8781690619463803961513),(1389,119687567288493311217205314),(1390,855784546058444950),(1391,11437373172956055117849),(1392,117661570228361),(1393,9408979012007553851549),(1394,968374537145335961),(1395,4686035998007800537143),(1396,229254953082962),(1397,707149264204136581),(1398,122059146903687),(1399,122058542735495),(1401,9445746397715535364253),(1402,15237582618667923464254),(1403,229256698241084),(1404,572025875844210736),(1405,100617260679321),(1406,761194658957254801),(1407,761194658957279365),(1408,119989097627488584571437060),(1409,614085967227608355171441229959),(1411,119989023840511190087385094),(1412,1531279404348096589),(1413,1531279404482338836),(1414,1711436586065633325),(1415,208915598770235),(1416,8449424029661579591814),(1419,1139511323186667673),(1420,1153061709319807196),(1421,1040455772025577607),(1422,76167972019532010070442038),(1423,1153060608197492932),(1425,981897982156111924),(1426,104465886945415),(1430,125909249401001),(1433,140200551858348),(1434,208915598770229),(1436,1148557009240957109),(1437,1540278906819895303),(1439,74960153013542061668474901),(1440,1040457421158785193),(1443,12483698857),(1444,9335043388883103547537),(1445,74961665921338911482912916),(1446,1031427681043259561),(1447,12819292332),(1449,9335065914579432480916),(1450,8191345246966994075795),(1451,6678405983748827086872),(1452,1387164214124494893),(1453,3136189716049103593478),(1454,1148557008301170838),(1455,9408979015306290380957),(1456,1040432131384615062),(1459,1878056575655624724),(1461,9334903782244068171926),(1462,1008906931979452512),(1466,84122706968597),(1467,1153045214564942031),(1469,8191178623127905345686),(1471,31435871762645741942112264),(1472,100616656593031),(1473,63476925073653995207123740383540322310),(1475,8264965587876260347956),(1476,118759537975444),(1477,136351724003460),(1479,136901278269492),(1480,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715324,get4 s2715324 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715324 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c4216c37d0d35 0x11fe55d820708ea 0x11a40e883f3093d 0xd43d0844d0416) (w 0x88c0db87c9053a 0x11943aa85b70dfe 0x1ba41c5801d0f8e 0x5ac3d541b788ce)) (q (w 0x2b9c2e187c90096 0x3ec25687550022 0xa743b5838b01be 0xa742a64011803a) (w 0x1ba4008845f003a 0x234c3fe82e08023 0x1f1c00881b68097 0x4447687c68023))) (q (q (w 0xe0c23c4011803a 0x1104225869b082a 0x3ec3aa416b8ade 0xfce0848632836f) (w 0x4601a853d0021 0x11ca01ac2f314a9 0x4c40a04465889a 0x2bfc01b8a3e8283)) (q (w 0x119e18588e4806f 0x4424fc5a90f41 0x15be45c87b48a9b 0x160e39e80df0c41) (w 0x225c3248a070dfd 0xe2c06f84ad0fb2 0x2a5c02d8a8e8b0f 0x1bfc44b84ad024e)))) (q (q (q (w 0x18822c4c3eb0b6e 0x1ba42d487a101f6 0xe841dc85a907d6 0x188600a832a8c0b) (w 0x1e82319c5a90021 0x1d5431983eb0b06 0xe841dc80110c0a 0xbe017832c8b07)) (q (w 0x160c3e4859d0b11 0xee41d086050eaa 0x1ba4008801d0716 0x2ec5c0876c8b07) (w 0x162607d8a9715fe 0xba302c1670d8d 0xc4432688df0c52 0xa640bd402f9676))) (q (q (w 0xe920bdc245048e 0x18ce130860d103a 0x2a2c2de82fb11b5 0x86410981d08c87) (w 0x1b6636c87d88edf 0x24dc2bf84a91705 0x23342f687e10ff6 0x18ec0bb86130b66)) (q (w 0xe2c1d388610c8a 0x1cf407580ed0582 0xc2c54487b48ffb 0x19221e0c3c10cae) (w 0x20361c587d916ce 0x15362c181650a99 0x105c21480fb11d1 0x2d7c35487b48b07))))) (q (q (q (q (w 0x10a4008838b0f92 0x1832354c6ff0f42 0x1aa4160826115d2 0x1bfc2c187550446) (w 0x741c5809f0166 0x1aa63d086e90022 0x18ec3f086570add 0x20561c582f3074e)) (q (w 0x149e43285270491 0x205635488150dd1 0x88c1c582c10c65 0x98415c89068c67) (w 0xbcc1d386450c26 0xd2410c2230716 0x1f2201ac6ff0536 0x20543aa86331042))) (q (q (w 0x1534008801d0d52 0x104c34d46a98852 0xd9434d48158806 0x1bfc20b847e86cb) (w 0x37c214809f0166 0x1b1c10c8a929043 0x149c0b981b902ba 0x11d420b86ff0536)) (q (w 0xc9c1958371009a 0x171c43a862906d2 0xe9c322863b0c82 0xeec214838b05e6) (w 0x149e37487a11042 0x18a437f841714dd 0xe9c52a86410536 0x88c179883d8f42)))) (q (q (q (w 0xeec41085270eaa 0x741c587a10d52 0x149e214854d0022 0x10c43e4855110ad) (w 0x237a354c54d0022 0x136218ac199062a 0x28d43da880113c6 0x18ec30988750f92)) (q (w 0xccc17c83a30c8a 0x190c111876b0d12 0x1aa41dd80ed01d6 0x1f242a889a10eaa) (w 0x149c218842f0856 0x4400e838b0852 0x2dd226cc54d0ed6 0x29643aa852781f6))) (q (q (w 0x184c314832f009a 0x1f243ec86510c9a 0xbcc23a837109b2 0x2cc37f8011082e) (w 0x15343d086e9003a 0x16d40ba85f68c87 0x88c25586470db2 0x2d7c3aa81ef0f6a)) (q (w 0xbcc3218ae31012 0x29c26c876b0716 0x1bfc0088417016a 0x12ae3d0801d0166) (w 0x13401b8b7f0f69 0xe2c29380fb006f 0x2cc37f809f0e12 0x29643aa82f30a4f)))))) (q (q (q (q (q (w 0x1f243ec86510c26 0x1ba4255844d003a 0x136440687a109b2 0x1c2401b81208957) (w 0xccc5578648806f 0x11f4187831311ae 0xd142708a7d0f6a 0x1c1423f84410d36)) (q (w 0x88c16080ed1516 0xe2c3e480370eaa 0x27c26c854d0ed6 0x2cc37f8011082e) (w 0x1e8425580df05e6 0x2d7201bc01d0dd2 0x1bfc01b831381be 0x1e84008801d0166))) (q (q (w 0x14d425e40378956 0x9cc3da82b9147e 0xef41b4830b061e 0x18ec3f088750ff6) (w 0x1f241c582f3074e 0x147c2c0436981be 0x17b426989e3143e 0x16cc2dd85750bf2)) (q (w 0xa4414986130ff6 0x191431d817502ee 0x88c1d3886114aa 0x1dac20b82f30582) (w 0xd7446b44bd8f42 0xbec3f087fb0b7a 0x28e452a860105f2 0x3ac25e86ff0536)))) (q (q (q (w 0x1d5411182c101da 0x741c587c906d2 0x13642a6876b0022 0x1e8217cc0370956) (w 0xd7600882f9070a 0x1d5411183130069 0x741c582f906ba 0xdc25587a10022)) (q (w 0xee41d08b4a806b 0xfac565403788be 0x29643aa80370176 0x57c32886ff0c26) (w 0xee41d087c90fb2 0x203201bc45f003a 0x1c643da42f9967e 0x29c05a85bb062a))) (q (q (w 0x2534111876b0716 0xafc2e38b590bf2 0x1b6432882b90576 0xbe43aa82230fb2) (w 0x1ba4008801d006e 0x1db201bc03509b2 0x2a5c57f80bb1606 0x1bfc22f83b90742)) (q (w 0xbcc3fe42bb82be 0xaee06f82ba857f 0xbe628382d51269 0x28d4189c85d13f1) (w 0x197c52a87b50522 0xd762a8838b05e6 0x1ba401a82bb006d 0x1c144df87a8806b))))) (q (q (q (q (w 0x10dc21a8333068a 0x2c643e440378ed6 0xbc5458417006e 0x10a420b847506e2) (w 0xe2c2c187550446 0x27c05986ff0ed6 0x153437480350f56 0xbe3d0801d0022)) (q (w 0x28e201bc4171631 0xdc15dc6ff0e1e 0x6dc11187a10716 0x1eac0db86330f92) (w 0xe2c4a083c0806f 0x6de01a87ab0eaa 0x82c15d84171011 0x6dc11186330f92))) (q (q (w 0x741c5802f006e 0x4401a86e90a9a 0x26fa017c4290f42 0xde38287a90706) (w 0x55a0dbc7ab08ea 0x22142898b4f06de 0xaee34d84db06fa 0x1eac0db84030826)) (q (w 0x6de06f87550852 0x442a688210f41 0x5ea1a2c02f003a 0xbd42dd85e90e1e) (w 0x3b40758345107a 0xbc1dd81b70446 0x1dac00e838b0852 0x1e8400880350a9a)))) (q (q (q (w 0x1ea42968a4c805f 0xbb420b8b1e82f7 0x1d5405985270dfe 0x6de374894d0f42) (w 0x105c1d280b30dfd 0x1334324856d103a 0x1ed41878203077a 0x37c1c584db1172)) (q (w 0x1e843748755036e 0x14742aa8b46836f 0xde26d80370f52 0x80e20b85ad0dfd) (w 0xbc0db8223006e 0x1eac2a6801d0716 0xbe3d08011006a 0x15c446482d50b25))) (q (q (w 0xe841ad41b78aa2 0x1bfc37483b908be 0x1f244d087550b6e 0x10a42a680110862) (w 0xb561c5801d005e 0x23240e884e9105d 0x1bfc16a820b08d2 0x1f244d087550b6e)) (q (w 0x741c584290862 0xd43d5854d0022 0xee42c442d5805e 0xe840af86ff0eaa) (w 0xd16374802f08be 0x1514148847b1061 0xb0411189f31076 0x1eac2a6876b0022))))))) (q (q (q (q (q (q (w 0x3ac07682d5006a 0xd14017801d0e7a 0x23245a38a68805f 0x2d1c52f42ab8556) (w 0x1a6c26d82ab1396 0xbc155c41f0816 0xd43d5854d0022 0x741a285b70dfe)) (q (w 0x139c4fc402f8716 0xaac2a881b70ada 0x16dc37f802f0f92 0x4400e838b068a) (w 0xbe01a87ab0a9a 0xe8401ac3ef02d5 0xbc088854d0772 0x4f40e8416b8f42))) (q (q (w 0x2d3c13a85350466 0xbc0b585ce836f 0x2712017c02f02ca 0x420b5c1711192) (w 0xafa008c02f123e 0x23242b842bf8862 0xd16001830685ab 0x118a18ac0ed0629)) (q (w 0x245c397435b892a 0x6be29581ae86d3 0x7421b7c09104e1 0xfdc34d407980f2) (w 0x240428384b6870b 0x138428e43bd83a2 0x14b404984cc8783 0x55427f81d08127)))) (q (q (q (w 0xfde271852d0aaa 0x15d4205c4e303a1 0x15c42968555136e 0x125616681d088f7) (w 0x2352255c21711f9 0x1c1425d81b70212 0x144a25ec8c90356 0xe142c944cd8a0a)) (q (w 0x138414382cb0a02 0x1544417857109c6 0x56c37c43858b36 0x119e0ca846689b3) (w 0x12ea270c2cd1665 0xc2c44984f1032a 0x1fec45b89270afe 0x191431d86130fc2))) (q (q (w 0x12f2273c2c10862 0x12f646482b309fe 0x126424d82e30e0d 0x136c2d2896b0a5a) (w 0x13a6484872285c7 0x4fa289c91f0e55 0x2d3c317452783da 0x153607d81268a57)) (q (w 0x23222b6c003035d 0x15d22c0c57105f2 0x13b646481d109da 0x229a2c1c2231471) (w 0x16b65a781d10466 0x26e04d83fd073d 0x15a4256801b0295 0xbe453281250252))))) (q (q (q (q (w 0x15441dc83a107d6 0x113c4d4401b9192 0xff62d187168297 0x26d22dac5a90e29) (w 0x1b5c05b45bb88b2 0x140e2cd8502816f 0x23203dc00900f5 0xb14257408d8a8e)) (q (w 0x9362d4824c895f 0x24e2127c33d049d 0xac442044c98992 0x26ac00189e08bd3) (w 0x15cc29b83b5092e 0x96420e82530a62 0x214224bc2b101ae 0x12fc31e45319476))) (q (q (w 0x1ee19e807a8a6f 0x93a2fbc0bb16a9 0x12450a424f8192 0x241c1158a908c5f) (w 0xb3616689ce8457 0x15c42ba85550815 0xc1c250440b9192 0x139c4928a528aab)) (q (w 0x110437744e78716 0x18f60b287a08c67 0x193648f86438dd2 0x19342d480350d29) (w 0xd648f83b90742 0xe843d085890e15 0xd4289891f0772 0x15be25f856e8b13)))) (q (q (q (w 0x100c20986330575 0x1eac04987a90b52 0xd407d85890ade 0x247c3dd8513005e) (w 0x166c43b835c8127 0x1dac15f87c90aa2 0x1e842db86ff0446 0xe2c39f80930eaa)) (q (w 0x12fc3da42bb923e 0x1eec289802f0576 0x39c3da42bb923e 0x1c44123817309ce) (w 0xafe48f87ab0446 0xaae538859b0555 0xaec3d582bf0f92 0xe2c3d085b70dfe))) (q (q (w 0x24c3aa85130e7e 0x1c40a242bb923e 0x11fc5188131018e 0x37c319869b09c6) (w 0x1bfc52c885d0aea 0xa6c30985a90e0a 0x1f0452a86450522 0xaec101803505e6)) (q (w 0x1cfc04987550446 0x19ea01ac38b123e 0x15442ce844d097e 0x144c01780350f92) (w 0xd615d891f0f76 0xd43d585a9006d 0x1d5411182bb0406 0x144c39f838b0126)))))) (q (q (q (q (q (w 0x2c5c3854035923e 0x247c2e4891f006a 0x1c648f87550f42 0x56c37f855f0155) (w 0x2b545c540938dd2 0x22a45b5819f042a 0x1ed45b08b8b130a 0x247c3dd802f097e)) (q (w 0x1d543958035045a 0x93440a40ab923e 0x144c0c28b4d02f6 0x1d5401a80ab0f56) (w 0x2dea038c071123e 0x2562055cb4f12ea 0x1ba43e480e90582 0x1bfa063c91f00e2))) (q (q (w 0x1cf40af80df1546 0x5161d083b90f42 0x2104288865d0ed9 0xd2101c2b10faa) (w 0x1f2421880c7028a 0x1c6038891f0f42 0x31e3d580650e55 0xd41d083b90125)) (q (w 0x1442049c071123e 0x93427e824f1106 0x100c319869b06fa 0x37c3da81350826) (w 0xbc09ac1b3097e 0xd43dd855f0e56 0x247c04980710b52 0x247c0498035018e)))) (q (q (q (w 0x19409a87aa80e3 0x1eec017855f0b52 0xe1459c82868127 0x1c62063c9b90b36) (w 0x166c2a882f9059a 0x1ed425f87aa826b 0x3a4374813500ca 0x2812063c0c70eaa)) (q (w 0x26e42cd855113f2 0xd4038872b0a06 0x4c40a94035923e 0x57c0b286cc80e3) (w 0x5163198474826b 0x2e4432c886b0ea9 0x247c01a809f0dd2 0x10c42c38a968367))) (q (q (w 0xfac3d0809f0f92 0x2bc37483a10772 0x28d400d8312849b 0xaac3d584bf0f6a) (w 0x1ba412685510b36 0x27c05980af0dfe 0x1eec289802f006a 0x1f5439d401b923e)) (q (w 0x1c2c15882030bd2 0x144c01a809f0366 0x247c00d873f0f42 0x1941558b908367) (w 0x166c06388570f56 0x1cfc0d987c90aa2 0x144c01780350036 0x2b6200dc91f0f76))))) (q (q (q (q (w 0x138c4b481cf09fe 0x235425f87b514fa 0xdc3828a4f0f56 0xbc1dc85a9082e) (w 0x6c05986ff0f76 0x2bc374809f0a26 0x247c39f891f006a 0x27c1588b52805f)) (q (w 0xde017801b006a 0x2e4428980930035 0x247c0178035006e 0x12045438a0a8037) (w 0x2d1c0e683bc805f 0x9d415c857e806b 0x12e425d853509e2 0x22dc1df830b01be))) (q (q (w 0xde21887e10ff6 0x16a426d841714f9 0x24e084866480cb 0x2b62063c0c90bd5) (w 0x73c27f8a7f15c2 0x714149855c8367 0x80e25e847a838b 0x9363bc86f5082e)) (q (w 0x1be420e820d0815 0x80c37f420d8d82 0x93410688fb081e 0x219a101c16102b6) (w 0x16642c0420d8732 0x13fc28d424d8aa2 0x9601283b6849f 0x51a143c9cd0d99)))) (q (q (q (w 0x20a155c06901aa 0x526098814906fe 0x29e215dc07702ad 0x21a15fc4030826) (w 0xb3603b815706c6 0x6ec56a81e70325 0x79e0ff81d08327 0x5940ffc91f0f41)) (q (w 0x117c1dc82028627 0x1d22101c5a90036 0xc4c101875509ee 0x1fac49642038036) (w 0x15e415c84f10976 0x10c401b85210fba 0x1bd201bc7fb0fc2 0x1aea189c40f082e))) (q (q (w 0x93a175c2eb05ce 0x16a4205821f0712 0x5260348148849f 0x15442ce844d0455) (w 0x80c48f86e88457 0xd7606189448407 0x1b1c37f840f049d 0x1bd21b1c15b09ee)) (q (w 0x1af40ad8313049e 0x3a408b805306c6 0x2962127c2030036 0x93c1b1c5d70c16) (w 0x6f2127c20301d2 0xd7434981a9043e 0x91c14881730556 0x1be442c841d048a)))))))) (q (q (q (q (q (q (q (w 0x5940ad860d0d82 0x45c026822314b2 0x5943bc41bd81d2 0x6c08b8053037a) (w 0x3a4127836301d2 0x8ac3e440538406 0x13dc1158786837b 0x6c0ad8313037a)) (q (w 0x1e9420e824c837b 0x59437c87a10ef2 0x14c0de801b02b6 0x6f620e858080a7) (w 0x13dc115c1650e71 0x6c029873f0e6a 0x91e27b871e80a7 0x1cac12381650e45))) (q (q (w 0x20c2029c01b00a6 0x15142a886ed0862 0x93602986e8848f 0x93e00d84f70db5) (w 0xc2c09d85b1116d 0x6540fc84bb1586 0x2964466892101da 0x88c12d82df0946)) (q (w 0xa1a09dc4f10582 0x216412282910536 0x285c370813b0c1a 0x91c3ee857f09e2) (w 0x1b6c16084310446 0xfdc2ba413b8036 0x171c12282910ae2 0x4ee09d86b30446)))) (q (q (q (w 0x1074123c15f0d99 0x1b7c00d86db0276 0x14c369824d049e 0x4ee12685a50406) (w 0xbe4123841d05a9 0x16642a8801b0db6 0x93c36f813b0dda 0x1bc2029c053049a)) (q (w 0x4ee0d381a30816 0x6dc28d810913e9 0x102c159821509fe 0x10740d3847b02d6) (w 0x2c00682e482d7 0xda101c30305fa 0x8540c94037834e 0x102c09d84db0327))) (q (q (w 0x4ee378841d14fa 0xee409d816b0dfd 0x1e0c39580530152 0x5ae24f813b8036) (w 0x12dc464850b0ae5 0x214c2978533027a 0xee40d386ff083a 0x2a404f875508be)) (q (w 0x5ac395801b0f06 0x4ee39f80530276 0x10742a983971225 0x29f40d1819282d7) (w 0x1962d480650816 0x1caa0c9c0e91539 0x1acc0c987a100ca 0x296430886131156))))) (q (q (q (q (w 0x2a43c186ff083a 0x14c39f80e90036 0x183c44340658276 0x10c41608a59144e) (w 0x19648f80648277 0x1bfc2cd85510379 0x14c05480650f92 0x14e48f801b0f06)) (q (w 0x114c22d84191645 0x1c6451a85911522 0x1cd43a185510b36 0x1ba400d806500a6) (w 0x16bc2e680b880a7 0x2a600980658dae 0x20a029c91f00a5 0xb943b940b980e6))) (q (q (w 0x2c003800d05d2 0x11e455584e50706 0x64e2d483e5081e 0x55a0dec5fb09dd) (w 0x1d4166814f07f6 0x9bc0ca89c0848f 0x14b44b5424d84da 0xa1e21f8a34849f)) (q (w 0x2b7a155c45b1459 0x87c0e041898312 0x28f415584948567 0xa06140814e8557) (w 0x91a02bc0570241 0x5c0324217842e 0xb560758b00859b 0xbe626285370f61)))) (q (q (q (w 0x131c30a81f90d09 0x24a0fcc2f90a6e 0xd2c24c40938206 0xe5c48a4303869e) (w 0xc3c071819a869f 0x66e11281c481c7 0x38a032c08b00c9 0x1ba2045c7e110ea)) (q (w 0x289c4fb40e389ee 0x71621880e9099e 0x8960af81670d6d 0x5dc0e382930485) (w 0x2d640ce8ac30bda 0x231c490826101da 0xa4e11186130b8e 0x11ac1b1c3f90841))) (q (q (w 0x2240a3813f069a 0xdfe06c8978869b 0x23521a4c3490515 0x9c427e83c90092) (w 0x8f2024c4b70972 0x1f211ec2c7032e 0x54c0a7836d0072 0x21bc1334039823a)) (q (w 0x28ac468407d8bb6 0x100c239414f8166 0xb1e10482d684cf 0x2a1216bc2f3134d) (w 0x1c820f2c49b03ca 0x1e4a1b6c71f0036 0x10f413343858036 0xd3e204834e84cf)))))) (q (q (q (q (q (w 0xef614f82950ec1 0xfde0c689711279 0xf321fcc0d71091 0x196a1fdc2e705d2) (w 0x2b7411a821b0e1a 0x108607d884d04de 0x2d1c55e8ad50cb5 0x9a611a823304d2)) (q (w 0x59c37a8afd0d79 0x2bfc32d447382be 0x6940af84730dea 0x3ec210826904e2) (w 0x9a61e287790e3e 0x24243bc4421917e 0x86c5a744218842 0xd2c284447395aa))) (q (q (w 0x88c0c44479866a 0x11ee26585168313 0x25aa23fc4db1415 0x224ac5510b36) (w 0x127e11180a7016a 0xc8225ec0a7160d 0x10441db44cf86c2 0xfe620883f889c7)) (q (w 0x1232273c3951051 0x3f4439448d90e2 0xf9c1d944ef87be 0x138e1f284e28767) (w 0x12d203dc44b00f5 0x14b42ab8559006a 0xd62d18a3509f6 0x112e290851f0cd9)))) (q (q (q (w 0x140e05e80cd0ccd 0x142607a80ff0ccd 0x199a28fc0c90241 0x9222a9c05b00c2) (w 0x148a124c5c50c5a 0x53a291c8590fca 0x20641d1414f854a 0x1e1a2acc81d0cd6)) (q (w 0x24c138455d929e 0x144027808a8127 0x14602c8880809f 0x1e1c2a083e30af9) (w 0x1f24045c55d0dda 0x15be2858a108abb 0x1262012c0290049 0x16ac3d2457389ba))) (q (q (w 0x106c20480068aeb 0xa44292848c8837 0x20743358781074e 0x123606584e2874f) (w 0x138e1cc80c50761 0x23d21e9c44707a5 0x280409483b10042 0x26921d8c411091a)) (q (w 0xe1c1e045798b46 0x15fe0868a3e8783 0x275c085810507f5 0x1606473899487f7) (w 0xa322c3c96d02a9 0x2974190409b8136 0xe541e6428d93d2 0x115431b432187b2))))) (q (q (q (q (w 0xdcc23143cd8a02 0x41c13844338866 0xe4c3184107846a 0xe4e21884f30f9a) (w 0xb9a22ac0cb0245 0xc8452483430122 0x162620489128687 0x6da0a0c4090281)) (q (w 0x1fca0dbc1a71532 0x82445045918b36 0x166c2a885931522 0x8c1aa83068aa3) (w 0x9f40ef81e686ab 0x69c55288b283bf 0x128c0fc41e78306 0xcd41b0847a83f3))) (q (q (w 0x11ee10a81710366 0x250c0aa853513ba 0xe444d183928b33 0x12443e683c305ee) (w 0x19ac44e867905e2 0x11f421886ad0d5e 0x124625f86e7061e 0xe441c982f70c41)) (q (w 0x14dc1e182f10066 0x124425f84c70f9a 0x1ab43358431061e 0x1abc33c8627113a) (w 0x1b5c25182f908fa 0xaca17bc6af0cf2 0x14941fa42f980c6 0x256c10482748723)))) (q (q (q (w 0x9f412942098356 0x25c3e94393845a 0x1f4a04ac0950726 0xa0c14488550122) (w 0x8b424080950a72 0x95c06280268123 0x7440c5849b03d6 0x24411684810356)) (q (w 0x254116836e812b 0x126c0f58256812b 0x40c10440978316 0x24404a809703a2) (w 0x25e2048c22d0902 0x25a04ac18d004e 0x8b4240818b004e 0x826116862e812f))) (q (q (w 0x24410482eb0ca9 0x2561168481012a 0xe5c10185730015 0x11c13a82890a72) (w 0x74411684b311aa 0x25424089b71412 0x24f4172404789fa 0x2a2432a4209893a)) (q (w 0x12e40d68209031a 0x2542408091008e 0xb9c0c68208808f 0x120425b84b5035a) (w 0x11e02380950122 0x24410481851621 0xc6c58d40958902 0xc0427e8006835b))))))) (q (q (q (q (q (q (w 0x2c4424e420985ca 0x25c0e8889b0412 0x12e454484b50356 0x6b404a8091045a) (w 0x7420d5c481008e 0xc04003889b136e 0x25c173818d093a 0x6b404a8091045a)) (q (w 0x11c0d583170902 0x24607f8972808f 0x25636d801b0db9 0x25e48280b30c59) (w 0x53a0c6c2030931 0xe143c1414f8716 0x82611986aa8357 0x9d619a833908b9))) (q (q (w 0x1c7425b81a31219 0x12040c280271466 0x15e07c80568603 0x7de13081f704c5) (w 0xa7c16d81d70ac5 0x1f5c0fd882283af 0x98e1f4854c83f7 0xa7e200840d0d35)) (q (w 0xe2c07483cb04c9 0xafe20782be8637 0x16121b7c1010a11 0x105c5184385888e) (w 0xf2e06c83f68727 0x16221fbc3e508a9 0x107c2764401872e 0x25e1528096883f)))) (q (q (q (w 0x11e20dec4c50379 0xbcc2ac42a586a6 0x6ce0e481b286a7 0xe9a22ac6d7093d) (w 0x134c53343a7815e 0x1f941768b350a46 0x155c143445d853a 0x110423a42878b46)) (q (w 0x7f425b4475880a 0x1fe223cc52d11ba 0x12462408b41030a 0x126c010850d0385) (w 0x2d040c284910602 0x7244bb43018902 0x1e2c00d877a8923 0x12ce2228a46893f))) (q (q (w 0xf4a061c0c314a1 0xf7c3458127007e 0xe4a01fc0fd09de 0x2cb40e84393888e) (w 0x6f21e9c5350466 0x114c03841bd84f2 0x9e622f86b880e3 0xffe098840507fd)) (q (w 0x122213c05f084d 0x12fc3db4049834e 0x9e613c87c6896b 0x9e43d180c910b5) (w 0x167c27d85868973 0x155c2298592898b 0x2b613c80ac89db 0x1d5c57f80df0275))))) (q (q (q (q (w 0x2bf40d481a70cc6 0x59c36486eb0e5a 0x2b438082790f46 0x1b3c4668756815b) (w 0x61c0c08613044e 0x12fc3e687ad0ca2 0xe2c21880ad0f6e 0x1efc39680110dd6)) (q (w 0x2b60ca82790f46 0x20da113c4b50f59 0xbe410f81c3015a 0x1bac0b386c900c6) (w 0x9e43d187c70e5a 0x1f1c13c88bc815b 0xfb2056c0ad0222 0x59c36444b58222))) (q (q (w 0x1f2c32c86eb00c6 0x1e8c3e3872d122e 0x47c2df450984f2 0x1d5c2a083ed023a) (w 0x2e3c1d083b90a12 0x142613c87c7015a 0x143613c81650f45 0x16fc3b880f51639)) (q (w 0x143437584b904b6 0x1f1c056872d171e 0x196425c86ea8a1b 0x245c3e5850d0eae) (w 0x1e8c3e380ad171e 0x61411344b984f2 0x216a113c64b14fe 0x142425c82270bd6)))) (q (q (q (w 0x1cb40568b8f003a 0x1efc13c87a30f8e 0x2b613c87a2803b 0x34409480050b29) (w 0xf9c3e340058e5a 0x255c3e34005800a 0x143c2801d0f2a 0xe341c782dc800b)) (q (w 0x238a113c3a9074a 0x3c213cc2f10a4a 0xe3c1998a830baa 0x132a078c529071a) (w 0x1e7a0f6c1ed06ae 0x10c4379435789aa 0x1f8449f8260874b 0xbfc1db44b98c16))) (q (q (w 0xe541a189c885ff 0xefc00c80b68687 0x207444e87f50746 0x74c26486ad0d5e) (w 0x1d9c18780fb0a56 0x57c3988311061a 0x151c2188ae705b2 0x242439c8b8f0222)) (q (w 0x1cdc1f387350716 0x6606d854107c2 0x8aa05bc3f301b9 0x6600c86d31212) (w 0x158206dc06d0c05 0x6c20e9c463068e 0x2cb4444422b807a 0x1cfa186c4810ab6)))))) (q (q (q (q (q (w 0xdac02140198032 0xd1e2248b768087 0x28221b5c0c51361 0xb142f943b78902) (w 0x962162c54f0452 0x21ea1d6c96f075a 0x10244b043bf8b52 0x1026074813a87e7)) (q (w 0x6217fc40d05fd 0xbdc3eb440d8e8e 0x1e5400e878488c7 0x142605785c28993) (w 0xffa1b6c36d0991 0xec13943ff8882 0x14375450d807a 0x14de0b7874a8a57))) (q (q (w 0x1f6c24d81eb0a4d 0x14e6484874c8a4f 0x243c4ab86ad0a6d 0x64476829d0daa) (w 0x126424d82ed030a 0x1d5c0ac87590a16 0x14e40aa84f1123e 0x14de3a4853d0902)) (q (w 0x288400c822114c1 0xeac0b98185061a 0x126424d818d0b8e 0x5bc27e850b0d66) (w 0x13c448f87570eb2 0x1d2c240853902aa 0x245c2a0853707b2 0x1322110c71b0a7a)))) (q (q (q (w 0xc362a0894f07c2 0x1504024c3d30091 0xeae24089b70e5a 0x12624089b70091) (w 0x1b6a1e9c3e70da1 0xf4e1e9853784d2 0xd440b781470e05 0xa448783070d5a)) (q (w 0x126c01781e505da 0x13c429e850b0932 0xe84240815902aa 0xa742e1809f012e) (w 0x1b42014c0470032 0x258c024802f82ca 0x1240b283d30052 0x1baa014c5410756))) (q (q (w 0x247c0144047861a 0x1242a040298442 0x25e1ee87228093 0x1c8a0f2c01b0f11) (w 0x20442bb430d87c6 0x12401484e88757 0xf2405b40298442 0x9b413985350d76)) (q (w 0x1d2a024c541034e 0x253c1f087490022 0x6c37b42218ea6 0x6dc17543c98dea) (w 0x5843608835021a 0x69c08389570dbe 0x1242398b6c836f 0x1c8c0d381b701ba))))) (q (q (q (q (w 0x10843bb41b78e9a 0x56427d896c87a7 0x6de48481b68843 0x14e61c5843106b5) (w 0x88429c832505b1 0x1d244ab85410e96 0x6dc36a8807129e 0x59438d80290e9e)) (q (w 0x13fc2cc4221836e 0xc9606b85eb0392 0x886110891f0ead 0x1a743fd816f0e41) (w 0x28922a6c29d11a6 0xc5c25d441b8836 0x25944ee454f89fa 0x24bc0db4559845a))) (q (q (w 0x143c56a82e68ae7 0x6dc0aa86bb035a 0x6b611081070a7a 0x5bc0fd81bd0ac9) (w 0x21bc3fd86a50fae 0x1e7c47184d70c76 0x10c429c838b06e6 0x13c42a6416f8a8e)) (q (w 0x8b40aa80b70032 0x2de0db82210a6a 0x2bec4ab888d0441 0x2de4ab80b70442) (w 0x6da0dec3a10ae5 0x14d40d641fb805e 0xb9e0d381ad8afe 0x2dc0de81fb0442)))) (q (q (q (w 0x2dc4a1871e816f 0x11cc17540b78e42 0x37408181090092 0x69c0d68221034e) (w 0x253c13440498442 0x12602480b6835b 0x1243ca82e70e59 0x12629e85a50442)) (q (w 0x58c36484270565 0xee402381a701ba 0x14f42d282210092 0x14f42d2872d036e) (w 0x58e0b281b6816f 0x1c94368816f0359 0x8840db80290946 0x234a0d6c0b70092))) (q (q (w 0xa7411080370d3a 0x6b40db8049016e 0x15641f6403782c6 0x8842a081b708be) (w 0x3ec3de85be82c7 0x14dc0b7815f0df6 0x128c088894f0122 0x2dc0db80490052)) (q (w 0xdc00c8221045a 0xa40b181348053 0x1241dc80370032 0x3743974029836e) (w 0xa4110895701f6 0x157201bc53d0b3e 0x12629e859f0052 0x6411681e70125))))))))) (q (q (q (q (q (q (q (q (w 0x1cbc0d3804911da 0xa448880370dda 0xa6110853d0b3e 0x204c33280bd1489) (w 0x18c02881c30306 0xfb40b386cb043e 0x14f42ba83a108be 0x181c14e87de806f)) (q (w 0x1bb407480af00fa 0x12600d801d07d2 0xa74487845d0ed1 0x291406f81f680fb) (w 0x59c2d986cb0bda 0x1f430686491676 0x170c04f80a7016a 0x7412d82df053a))) (q (q (w 0xfb4111838b0036 0xdc00c80490f4a 0x1e5c1d080290946 0xd8c09f40378a82) (w 0xde01b872e8093 0x1bb203ec1a30279 0x24601b816512ae 0xdc0488a4b0f49)) (q (w 0x2460f584ca806f 0x24e11880c504ad 0x2de18b84570641 0x22a06ec50b0935) (w 0xae42624037806e 0x58e14e8a228117 0xeb20b7c917006d 0xc9436641ad830a)))) (q (q (q (w 0x1b7c242891f02be 0x6de36d854107c6 0x120450b818501b9 0x1b7c29e81b70dc2) (w 0x37636d854107c6 0x6de16d81f10525 0xcc075861f03aa 0xb8444a813b0d66)) (q (w 0x1bac48b80370582 0x37400c80530446 0x150436e83e30dbe 0x96c16f84a31286) (w 0x37636d86e50052 0x15ea0dec45907f5 0x6543fd84b709e2 0x151c46988910d3a))) (q (q (w 0xbe40b386bc83cf 0x16ac3bc8895032a 0xa7406e894f0052 0x7de0ca889483e3) (w 0x7c60b781f10a79 0x17ac0e484ff08f5 0x157c0af88390dea 0x1de42a08abf0772)) (q (w 0x7c400c86db078a 0x7c400c855f0602 0x68c29a813c83f7 0x1b3406b85eb04a6) (w 0x253c06e82910542 0x3760f8801903f6 0x3740f8c94f1589 0x88648f878483f7))))) (q (q (q (q (w 0xa4a06ec0dd03f6 0x18d430e86ad03e6 0x88c12d82df1452 0xb042a3829d0716) (w 0x121c1d588b083e7 0xa742a381f30912 0x1e6424081e683e7 0x88c14e801103e6)) (q (w 0xdc014879d0946 0x7bc0634011922e 0x81415083bd0df2 0xc043cc8357011a) (w 0xdc2a380110032 0x1b7c3c4838b122e 0x96c16f89090f3a 0x157c06e83a10052))) (q (q (w 0x2360f380368023 0x6c04a83c50f11 0x3741d080110d72 0xa4573816e8023) (w 0xda063c01101ba 0xa448b82f903ee 0x79e00c81670d7e 0x140c0c187ff1489)) (q (w 0xbe410f81a90386 0x59c35f41a980c6 0x31c0f381a903e7 0xcc22a40c78022) (w 0x31c48f84c88067 0x1fd2063c0dd0742 0xa7440e873d12ba 0xb7c170804b0d5a)))) (q (q (q (w 0x3720d4c38b04b6 0x4606380111262 0x25c448b82910119 0xa4249817304b2) (w 0xdc21980f0818f 0x31c26a84d7122e 0x23842948525013e 0x209432786610746)) (q (w 0x1a9c35186a50c26 0xee4014825b05be 0xa3c37082f30dca 0xf7436f80dd0742) (w 0x31e00889570a82 0x1f543488835119d 0x57c14886cd118a 0x1b7c063816f11a6))) (q (q (w 0x444ab854107ba 0x31e0088957158a 0x2962078ca4b0021 0x234c35386130066) (w 0x5be14e82c1112a 0x88c130803304bd 0x1a9c0f3c6130067 0x31c00c829d0b86)) (q (w 0xa406e80110772 0xbb4508813683ef 0x14840f386450746 0x7dc59a856509a6) (w 0x31c00c829d0b86 0xa406e80110772 0x1b7c0b780370116 0xee414e85c301e2)))))) (q (q (q (q (q (w 0x31c00c80dd0022 0x444ab8ac50052 0x1de2045c7230023 0x4436840c783ca) (w 0x2bb4577892a81bb 0x3741e2808a81e3 0x4de00887208117 0x15ba0f2c1e109c1)) (q (w 0x285c29e894f060e 0x218c52b41e78116 0xa240a941f78a0e 0x744117809b1442) (w 0xe7c0fb827509fe 0x440c7853d129e 0x22c50b848108be 0x162c078409b8672))) (q (q (w 0xe7c51084d10b1a 0x13ac0c58237031a 0xa412d809b0396 0x240458a170902) (w 0x2619c833501f2 0x79c004831f14a5 0x44014825b035e 0x285c24080dd0abe)) (q (w 0x120450b856d0116 0x22c008802904b6 0x26e12980188013 0x2600880090e49) (w 0xda078c45313a1 0xa415c82c1098a 0x6bc0aa418d8116 0x22c008802904b6)))) (q (q (q (w 0x8741c38a7882ab 0x59c35e80f108b6 0x13ec04589d10b3e 0xd6c1b881e481e3) (w 0x13ec21480f10716 0x22c2cf89d1098a 0x3741f381370012 0x3c4025803681e3)) (q (w 0xa7409b808b0052 0x1ca430f81b681e3 0xb7c17088950d66 0x14ea0c7c29d04b6) (w 0x128c0c7803701e2 0x2404580110052 0x552078c18d026e 0x48402b86090a6a))) (q (q (w 0x6400888390d7a 0x10c421280df0352 0x3c44a78917006e 0x4dc06e8029031a) (w 0x59c0af8009090a 0x255c36840098116 0xdb2004c0090022 0x44396408b87ce)) (q (w 0x22a06ec9fb0012 0x2400880dd07c2 0x2aa2004c0110da2 0x460ee80d9004a) (w 0x22012c45b0b1d 0x25c2a0408b89b2 0x1a4c0c188c2812f 0x1b04462821f00a2))))) (q (q (q (q (w 0x25c0ad81610df2 0x15041ee80190012 0x150425a800880a3 0xda028c90900a2) (w 0xa415c82c10842 0x15041868050812f 0x222413f874481bb 0xedc0d68b41030a)) (q (w 0x243404540f18902 0x150402883e30032 0x4de06b84d88117 0x2403e808b0a22) (w 0x642a0805107c6 0xd84048851680fb 0x85427f81b3066a 0x4dc129808b02e2))) (q (q (w 0x374078807d0a6a 0x241ec80190abe 0x1462a0805107c6 0x594028891f0d71) (w 0x59400440518012 0x22e1c8882680fb 0x2962048c8ed0eed 0x2206ec5471562)) (q (w 0x2dc20d40f182b6 0x6f405bc39507b2 0x20c433e8a22826f 0xd0c4e48429013e) (w 0xa41ec8395016e 0x2de2a38051053a 0xdc05b85090ef1 0x1ae4028829d0012)))) (q (q (q (w 0x65454040b7923e 0x25c51a88c7078e 0x14ec0ac859f0a5a 0x2401487ef0c1a) (w 0x1ae4028829d0f32 0xf6409b4097923e 0x1be405b80970ef2 0x12040ac40979496)) (q (w 0x88c14e808d012e 0x14448f86b90052 0x3c403e80970902 0x24240b2878880fb) (w 0xda03ec07d0012 0x14435c89170276 0x2403e80e9123e 0x7642b1408d8052))) (q (q (w 0x2bdc30640978546 0xa4028829d14b6 0x1f404680370012 0x3143ae4009922e) (w 0xde20880c28053 0x1461ce8105079d 0x6203ec0fb141d 0x80c1d7408d8b76)) (q (w 0xbec0bb83f4816f 0x3c64c280188187 0x992082c45b0575 0x27940334137832e) (w 0xfe400c4067810e 0x35e06b801882ab 0x20120acc383077d 0x255c017417188b2))))))) (q (q (q (q (q (q (w 0x5944a786d0805f 0x6362e085d882ef 0x1c9c18782d906d1 0x1c7c01787210012) (w 0x62017c72d02ee 0xa742e140c98192 0x63e3e9801882ef 0x6b619e844f0519)) (q (w 0xbfa0d7c2310031 0x23220d9c3e5019e 0x29e442e806f13b6 0xe242d4870508ea) (w 0x620dbc1390626 0x5f400c41bd855a 0x766128801882fb 0x620eec2550031))) (q (q (w 0x34400c41e58fa2 0x79e12b801881a3 0x620fbc2590031 0x34c00c41fb8faa) (w 0x306060801881a7 0x6205ec0bd0031 0x33400c40c5818a 0x36606c8018819b)) (q (w 0x620c1c1830031 0x8bc00c4203845a 0x8b61538018843b 0x62117c2a90031) (w 0x62c00c4185830a 0x8c611c82b48317 0x6211bc2b10031 0x23e400c4251855e)))) (q (q (q (w 0x9562df801884a7 0x6212bc82b0031 0x22cc00c4259921a 0x9d64b3801884bf) (w 0x6213fc98f0031 0x22a400c4289923a 0xa3e4be8018851b 0x62149c9790031)) (q (w 0x25c400c42a792de 0xab646280188553 0x62157c9b90031 0x262c00c42b193ba) (w 0xad648180188567 0x6215dc8030031 0x29dc00c42e794e6 0xbee4ec801885d7))) (q (q (w 0x6207bc0f70031 0x14c400c42ff935e 0xc365ab80188603 0x62189c5d10031) (w 0x2d3400c431f9082 0xc9621d80188643 0x6219cc4970031 0x8e4029433d8796)) (q (w 0x8e628f801880a7 0x621a1c4e30031 0x282400c43579086 0xd861bf801886b7) (w 0x62002c0050031 0x14ac00c43638ee2 0xdb6281801886d3 0x621b9c3ad0031))))) (q (q (q (q (w 0xdac00c40938126 0xdfe1db801886d7 0x621c3c9970031 0xa400c40118022) (w 0xa61b781208033 0xe463c180090ef9 0x12821cfc4411375 0xd2e26e851d0696)) (q (w 0xeae1c8801b0f19 0xeb610e822d03cd 0x2de1eb8395016d 0xec21d7c2a90939) (w 0x101411d43b187ca 0x168c4a8423b887e 0x7600d801c876f 0xefe0e8823304dd))) (q (q (w 0x252a033c38900cd 0x171c0cd81d50532 0x7561e287928337 0x95e17d855304ad) (w 0x6540b382f90d7d 0x95c0ea8789112a 0x46c020828084af 0x1d040df81df168e)) (q (w 0x154c0e181dd03b2 0x5da020c2fb030a 0x2afc020811b82de 0x44412b85350a82) (w 0x1063c9825b0012 0x19c4090886f11ed 0x5cc0c186190ffe 0x1afc031821f0386)))) (q (q (q (w 0x46c25f82f302ce 0x1e24088894f0eee 0x243c6847d03aa 0x14f4020878b0f26) (w 0x245c3c940418f26 0x95e1cc89c882df 0x106020816f0f2d 0x1e540b7c91f0f25)) (q (w 0x15043c940418082 0xa6648f87948503 0x1e540e181730491 0xa6c059891f043e) (w 0x8cc3b78abc8167 0x2ec33381a504e2 0x1bdc03e836f0052 0x44455f80630166))) (q (q (w 0x1e4c020874b0502 0xa60ea878903e6 0x3341b6836f107d 0xdbc12a407d8406) (w 0x1d2c014807d06c6 0x243a014c7210082 0x832020c29d08ba 0x62c250407d835e)) (q (w 0x2d3c13940b389be 0x15a4266828c8317 0x7ce2d18a3683ab 0x150a018c0310b79) (w 0xbc274420d87c6 0xffa017c5130e56 0xca124c5570736 0xac1134033815e)))))) (q (q (q (q (q (w 0xd541a880488503 0x6a400e40498846 0x79e47b81e68353 0x2cd4487848b0a45) (w 0x7da17cc7e5053a 0x56c37a42fb8306 0x6c0b086bd036e 0xb043f18796836f)) (q (w 0x247c0d543518572 0x14bc15d86e886db 0x247c1b6840f0ae2 0x247c18085ce86db) (w 0x16a448f81ab06da 0x38e07180948603 0xdb637f84f70791 0x8dc1b6815b01c5))) (q (q (w 0xc8c17440e38602 0xf9415d80110686 0x27bc0d54011881e 0x173a008c0e30022) (w 0x1a6c374838311fe 0x16a42728aab0326 0x14fc51640e3881e 0x28ba0c9c5a90b22)) (q (w 0x5841e186c70852 0x1f2452d86111156 0x1bfc2d4840b0326 0x1ed4074815b061e) (w 0x38c1f280530dd2 0x1e4a029c40f09ee 0x14e008805309ee 0x28bc1e08705073d)))) (q (q (q (w 0x58413b86bf168e 0x18344f180e11332 0x1e3c12d82df074e 0x22c0ba847d0186) (w 0x2bc25f822305e6 0xea42a486f68117 0x2bc1a8808b082e 0x2540db877705e6)) (q (w 0x242d383ab078a 0x88c029849f0356 0xba008c02f0022 0x72029c6c7148a) (w 0x1643b6408b95ce 0xba04ac02f00be 0x60401740c385d6 0x1204596802e81c7))) (q (q (w 0x64e190802e8303 0xba0d3c1a7005d 0xb5a01ac445006a 0x4c01841b7897e) (w 0x19fa009c32f064e 0x1240a340319516 0x18e031802e8093 0xca20a3c29d15ed)) (q (w 0xb740b4837700fe 0x10d41dd85e30c62 0x296459d883105aa 0x189432486ad05b6) (w 0x29c0a3861d0c1a 0x22b41c5829d016a 0x5dc44f8ae70a8e 0x51e0c1802e80ff))))) (q (q (q (q (w 0xba0b4c1c3005d 0x5f4017418385f6 0x16e02d802e8387 0x7720c2c185005d) (w 0xba11bc0bd035e 0x68c01741b98372 0x60e06681828347 0xba13bc0cb0761)) (q (w 0x5f412941bf837e 0x5e00b806482fb 0x80c136819f04b1 0x1a400f8a1280cb) (w 0x97c14486910626 0x63c136830d0206 0x4d416982030566 0x57c0b3827f0d6a))) (q (q (w 0x1b7c2d086e88567 0x206a13fc27f0566 0x1940fd42b38406 0x1be45b682d30e46) (w 0x67c0be831283f7 0xb4c101806504da 0x168437f4065805e 0x56c15981fb00ca)) (q (w 0x3a032c27f02ca 0x1b7a007c69302be 0x9c20bec13509b2 0x7ee07d8203007a) (w 0xba13fc38b1215 0x5743638073109e 0xc740fd82630dfe 0x80c03d8973007e)))) (q (q (q (w 0xf1434d407b81f6 0x2f419b833b0682 0x57402941fb819a 0x7ec5c483e90dfe) (w 0x63a029c0fb00f6 0x3ec12a407b969e 0x1be2029c0530192 0xc9411286c102ba)) (q (w 0x48402e801f051e 0x17607d8053019a 0x2e1a066c0c904a9 0x9fc00241fb80a6) (w 0x31e3bc80c70f12 0x31c131c713005d 0x27c06880bd001e 0x1e9406686f903f6))) (q (q (w 0x3ec02980650406 0x39c37b40cd80ba 0x27fc37e86ff07c2 0x894381800f12e6) (w 0x27c06480bd1072 0x3ec02980650406 0x33412a815f00ba 0x80c131400f81f6)) (q (w 0x176436802e80a7 0x1a413a8149027d 0x1ad40b286c080cb 0x5840b386de817b) (w 0x94c3558986819b 0x30412c806d0d26 0xa3c5a782c901a6 0x80c0c7825504e2)))))))) (q (q (q (q (q (q (q (w 0x261c0c8825281cf 0x96415a806d06be 0xa3c5a780d3061a 0x5940c7825504e2) (w 0x2f409c820301ce 0x9b2073c00f019a 0x2d3c12c801f1426 0xa2404d81dd00d2)) (q (w 0x80c1868691003f 0x34c00f409b8272 0x40c04d816516da 0x33405e80e70212) (w 0x19a00fc00f0406 0x1d4084819f03fa 0x19e10182cf04da 0x2e2a032c0d300c9))) (q (q (w 0x19c12c80651212 0xba032c01f001e 0x40c186869106c6 0x19e09c800f0212) (w 0x16ac47d864707a5 0xa4c12f86c302e6 0x1afc34c86c501a6 0x43408481030012)) (q (w 0x19403381610d8e 0x19600f820301be 0x1a64033c1a5005d 0x95413880d30182) (w 0x1d6032820302c2 0x95413880670619 0x4e4007820300ea 0x242400f407580ca)))) (q (q (q (w 0x18cc03780b88137 0x36c5a780ab0a1a 0x1db2037c38900e6 0x2d3c12c81e5063e) (w 0x26c037818f059e 0x7e00f806500ea 0xba032c06704e1 0x70c129406f964a)) (q (w 0x5f4484869480eb 0x10e2007c00f003e 0x168c237401f8662 0xd0448f869a8137) (w 0x2e619d83370cc6 0x2f206dc4570631 0xb6400e40bd819a 0x39e2d18346819b))) (q (q (w 0x7209fc10310d1 0x23cc00e4149915a 0x26626180988323 0x7520d2c4f50479) (w 0x86401741d58ad6 0x7f610d802e83f7 0xba0bfc17f005d 0x8540174219843e)) (q (w 0x84e109802e842b 0xba030c061005d 0x164017405f80be 0x67e0cf802e80b3) (w 0xba0d0c1a1005d 0x6d40174187830e 0x6ee0dd802e836b 0x1272017c1c1005d))))) (q (q (q (q (w 0x2d3c13741c1830a 0x87e29e876c8437 0x87c2d581650d25 0x8fc470421f8eda) (w 0xbcc40e8353121e 0x8f62a0876c844b 0xc3c06689170cc9 0x196c11e83e10cce)) (q (w 0xb941e286930766 0xba434780b90abe 0x1db40048341066e 0x12e150804a847b) (w 0x1a4405cc8ed0171 0x250c32d423f847a 0x1db211fc76d047e 0xf8c3b642638a86))) (q (q (w 0x594348426384c6 0x98e1318693047a 0x1a4413180b90cb5 0x3a43ba40b9847a) (w 0x8f410f869084c7 0x9d610c8982843f 0x38c0dc428980d2 0x17c044428f83fa)) (q (w 0x87a035c06b03f6 0x8540e8429380ce 0xbf425042b383fa 0x16c10f42b589ba) (w 0xb2605d821e8577 0x43e033810f04e5 0xb22169c063024d 0x404093812507a2)))) (q (q (q (w 0x3d410f42c98d16 0x3cc10f40ff81fe 0x8640b442d581f2 0xbc11982b285af) (w 0x8643af42d995ca 0x6544aa877885cb 0x3d411a8271129e 0x13402d80610d26)) (q (w 0x243cd84bf061e 0x32406386f885d3 0x1a1c0df40c7813e 0x2ab40c382eb82d2) (w 0x1dd43cc80fb01f2 0x243cd80df023a 0xbee2a083e70ef2 0x9cc1388209005d))) (q (q (w 0x9cc0cf81d08413 0x8ce3b282cb0466 0xa4a17ec1fd02d1 0xc0640d8817046a) (w 0x240d8805b05f9 0x7f40dd430d8392 0xc04186c30d0633 0x14cc09f431d85f6)) (q (w 0x52426f86f90936 0x47c174825f0f32 0xc64033869305fa 0xc743d28547061a) (w 0x15041f38779003a 0x7440d0821e823f 0x31c0ee821d035e 0x1fe03f801c818f)))))) (q (q (q (q (q (w 0x1fa09fc19f0b59 0x1d8c06381af8582 0x1de408883b90f3a 0x4fc3a6854107ce) (w 0x6fa063c84b023e 0x31c11b821f00b6 0xe427087a485d3 0x6ec107821515f2)) (q (w 0x16c0318693025a 0x742db86f9037e 0x15041f387790716 0xe617480c7023e) (w 0x31c01c818b0e99 0x287201cc2fb023e 0x1e64015877516b6 0x80c11a80e3043e))) (q (q (w 0x1d341398271169e 0x5cc1c580090f36 0x12fc33986188057 0x88c3cc824308fa) (w 0x5cc0e180e3053a 0x4bc03c821e818f 0x1e60a98157025a 0xae4270807f0f49)) (q (w 0x1f8446b842900f2 0x16dc12186f90c02 0x1e743b1829d0446 0x243cd830f0222) (w 0x238a03fc01d0716 0x12fc30c867110de 0x1fc0c2879908fa 0xe2c004879b018e)))) (q (q (q (w 0x15041f38779003a 0x1fe01c817305f6 0x31e5ba8a1d0f31 0xac0da813f01c6) (w 0xe40b9807f0e9a 0x1de41c580090f36 0xae17d854107ce 0x1e6c0b98187018d)) (q (w 0xf9c3bc838b0012 0xac03082fb0a82 0xbf409f81be8073 0xbac01c802b00c2) (w 0xac00180610072 0x61c0df402b8012 0xae01587a08073 0x1ea03fc1a7005d))) (q (q (w 0x1ee0a381c316da 0x1b4063c05913bd 0x228c055821f03f6 0x4be10481be823f) (w 0x4fe13681df0375 0x20b20a9c05f05ad 0x123a0abc2c309ea 0x135c49984d702ea)) (q (w 0x70c0b441758546 0xf60d0803d03a2 0x87a09ec1a30279 0x1e003800b001a) (w 0x1f9a005c4130806 0xacc28c400d8886 0x6d61278a4c8317 0x11da107c18503aa))))) (q (q (q (q (w 0x614250424f86fa 0x11142598a6c8547 0x15e40f084788587 0xf40dd41e189f6) (w 0xb5e1be8006807b 0x2e602d80610171 0x826104817f0525 0x1d2149c2350171)) (q (w 0xac3c4407584a2 0x9460e183248057 0x5c4270850b0b2d 0x70415180b30a5a) (w 0x27c02440b388b2 0xd5448783a90522 0x87a024c81d05da 0x85401e816900c2))) (q (q (w 0x8dc0648325075a 0x168c12e42a3830a 0x7cc276800684bb 0x1dc00341f38b46) (w 0x1c1be8a6a85d3 0xbee2d181850696 0x4ac2a582290be5 0x8442fe85df038e)) (q (w 0x71e12883128257 0x40411f80b915d5 0x94626f8554847f 0x1c60388105000d) (w 0x79a082c1c305f9 0x128424d82ed0a6a 0xc3610a816883cf 0x9ae13581df0371)))) (q (q (q (w 0x2e2015c02b0dbd 0x772079c12901e6 0x4f401381d1043a 0xc66240837f030a) (w 0x22218ec21d03b1 0x2992044c06d03f6 0xba09ec13d0a5a 0x732017c2150346)) (q (w 0xa1440789d30566 0x168c14384fb089a 0x243c1a48566839b 0x1ccc00341fb8fca) (w 0xa1627d85a3050e 0x6e2190c407000d 0x33c11e4323830a 0xb6408380b8819f))) (q (q (w 0x4040904107834e 0x1d7c1748086847b 0x21c1c08006810f 0x8fa043c2190ebe) (w 0x43e087826f046a 0x1fa11fc0b90241 0x138403c407f8432 0x21a03cc06900da)) (q (w 0x59c363806308a2 0x40415c810e85b3 0x59416c86e8821f 0x1414181800685b3) (w 0xba628e85150a5a 0x87a181cb4f077d 0x6e202bc057141e 0xe4c3634325830e))))))) (q (q (q (q (q (w 0x87a197c6e902c2 0x2aec003433180b2 0xfa073c0e70b46 0xfe1ef84ef0c7e) (w 0xb22172c06305c9 0x3400342c98202 0x362d4815904ce 0x6b20acc3df088e)) (q (w 0x1d6c1c18007050e 0x136c174409b8136 0x133c04141ad93e6 0x17418140838086) (w 0x206109808084cf 0x2de21e8443016d 0x32109c8ed0f05 0x361eb840f016e))) (q (q (w 0x296205bc32f0c85 0xe143aa81630226 0x234c35386130b8e 0xf5c208809b0f92) (w 0x84c14e86e90c86 0x1ba434a80b70f8e 0x205bc4e70137 0x58c11180a50162)) (q (w 0x1a9c0cc86130b8e 0xa6c16088d31122 0x23ac40a40018446 0x26c1ef85a902b2) (w 0x2c60ae86c6814b 0x1f1c00087c907fa 0x4443b583b9014a 0x1ed438587a10dfe)))) (q (q (q (w 0x1c2c3d040018136 0xb4c05886fe814b 0xf7c00087550202 0x292000c09b014a) (w 0x20540ac40b1816e 0x234c0ca87c70a9e 0x171c30586a71126 0x2c43c185830c02)) (q (w 0xd43aa87c90446 0xa6c04d8001020e 0x542000c0a50dfe 0xe7409683d50086) (w 0xa0456040a581fa 0x2e2058c7bb013e 0x2de09381250176 0x2ee3e2880b0865))) (q (q (w 0x2e2080c2d90001 0x2c4214823d014a 0x43c3fd88250fae 0x2ec3aa869d0d46) (w 0xa742a3811b11a6 0x4441dc81010f8e 0x1e0c3da87c90002 0x5b2058c09b07b6)) (q (w 0x406000809b0196 0x43e08d82d90f8d 0x4043c182c90eaa 0x404d81110772) (w 0x1a6a058c7c90162 0x166c2288a41083e 0x31c0414159879a 0xacc04380790296))))) (w 0x2e4302845908d2 0x407e8459014a 0x41c09b0162 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136353871527989),(2,138548733771828),(3,14631420108),(4,2040039),(5,139103322218702),(6,1139536614907371733),(7,1499188),(8,1139536065151549495),(9,1012734087889932557149410598930),(11,25388807397082652425232390),(12,117108995416116),(13,16979255381),(14,8322211925),(15,12913153249393488019533),(18,1153061709118554319),(19,1031448573710205077),(20,14362550358),(21,123159664394264),(23,15503581320),(24,13318932063474063417350),(25,93694924242954495960981525),(26,140203236532439),(27,1013428677709635731),(28,125905222566021),(30,837766298721116212),(31,123709823836313),(32,1878126947084181557),(33,15436669071),(34,118758464233607),(35,138555176222744),(36,1032518163355739087359190212693),(37,4686035998007800291357),(39,8376892688969767052951997208797193),(40,122060287959187),(41,118209782014004),(43,5792966772361092284561),(44,9731907719),(45,10268778631),(46,104465886994582),(47,9731907717),(48,10268778629),(49,10268844169),(50,100617260548231),(51,12282290311),(53,114360820310149),(55,12752183431),(56,9408758316379996864657),(58,139100503253044),(60,9408839363030877872269),(61,1008906932918681652),(62,7859020123015071555636),(63,127005875118216),(64,96216999362696),(65,1117019165854277685),(66,74959156772283885143367762),(67,119857304707208),(68,936843840786145416),(69,572010484829167671),(70,140204712845364),(71,1270064574820999191),(72,7896161295393939169305),(73,959370085729984564),(74,136349240926345),(75,114859316620756203868667949),(76,4021840609816753848364),(77,136353871495221),(81,15089819494548301324294),(84,25388475337673277540737030),(85,8191178622027387027601),(86,16912449632),(89,1148543813490868276),(91,972863841443692597),(92,84122438541365),(93,572024229798355023),(94,15033630864),(96,86321663205428),(97,125906363514932),(98,117107988783156),(100,86321931657268),(102,572010484829167686),(103,959350843269857414),(104,117108257234996),(105,86321663090740),(107,117108525670452),(108,117107988668468),(109,118761685901447),(110,4686036005152478371862),(112,1396149973036507155),(113,15369347237),(115,9408852909568586104989),(119,463926293265309781),(120,103366039478324),(121,972861642286202933),(123,972895727280873524),(127,100615582834820),(128,1117011469273833525),(130,11610947636),(131,1040449723704746037),(135,41210428976148736478597044922881581080),(140,136349105725449),(141,38388006846139204574289944),(143,67103242125832373004279940),(149,38091780363806244116718335602756987830740898168848),(151,100616455241864),(154,10470228065),(155,11437445230550092996630),(157,4685909891718528278550),(158,140203236507823),(159,851280946833703076),(160,986405426919800972),(162,9445849982156702089420),(163,11074052148),(164,549486988999696413),(165,1148538315932745878),(167,4612077878327770497053),(169,11007041669),(170,1013428127953821748),(171,1720444885033345071),(172,9408979024651467833501),(177,1387177408398270484),(180,11812503688),(181,1139532766214004893),(183,16980295766),(184,140754602877100),(186,37783433336941040000999469),(187,68725181423636),(188,1315079681447600132),(189,1139536614907412644),(190,15033663640),(191,11611185285),(192,15504023725),(193,103364361756724),(194,15369281588),(195,15369281669),(196,26296424243129542303227924),(197,1153052362329948346),(198,1265580218794811412),(199,104465886789684),(200,1878068120661958733),(201,125906699345972),(205,4828255632155139738695859514882156204327583750),(206,1324114368627269638),(207,12282355879),(208,11745419399),(209,15503581351),(210,38387896246749454301323311),(211,15503646887),(212,4685909891720541560860),(213,139104865665236),(214,77380587539282839792386223),(215,314468809722822688578870878232),(217,1013427027905290373),(218,1153060608197230756),(219,1603340847884836949),(220,96768164659336),(221,11812520100),(222,103915459944500),(223,11141415048),(224,125909249589300),(225,11611185204),(226,4685936918815998140441),(227,1148513573028438068),(230,17114652897),(232,12483674284),(233,114860939934234693262360653),(234,9335047911177784369204),(235,14020966716627682312237),(236,103366039732276),(237,3837377678728411873288),(238,97867541938228),(239,12819341489),(240,9445881521648483180752),(242,95118292983860),(243,102767402561873950525792308),(246,138554371768461),(248,136903492861976),(249,140202833707198),(251,103365100077108),(252,7261414630130764430353781572075586),(253,126043946487515686724141100),(254,1450157),(255,16980377696),(257,12282388532),(258,4612235513112969232444),(259,8191345246967061201044),(260,6752287544433007804552),(261,1153061707238989974),(262,16711950549),(263,77380587539283388877365300),(265,1117009264209469465),(266,1450159),(267,628941247698933842576762085512),(268,1450129),(269,100617260728470),(270,12550823988),(271,9798992004),(272,136903425753172),(274,15385147564608570695733),(275,12544263398417475207174),(277,1035927981531652233),(278,103916399468596),(279,139100906020916),(280,1135011022429847605),(281,140200014872726),(283,90170222338100),(284,707149264204136500),(285,1148541614735728785),(287,689133216293077045),(288,11363464595622852853780),(291,5152286701149666042906178862850184),(292,1148541614736203933),(293,1117011465112453252),(294,57430728741723228793978967),(295,1153045214564909263),(296,8449563661041774395524),(297,103366375276596),(298,100615381483572),(299,8412688192238989238404),(300,103915527053364),(302,140202833535129),(303,100616321007668),(305,3800484190580992565273),(307,104465886970006),(308,1121512867729973332),(309,7047507517102942773384),(314,123704790057096),(315,123709353599129),(316,107606942294679253848596557),(317,126941712344346214680379418),(319,4686035992510107721748),(322,1148544913942257870),(324,1013396237553041541),(325,1639370194458083372),(326,139100905914420),(327,125905692573832),(329,824257148368265269),(331,999885439006564494),(332,136903559970902),(335,1117016417478811854),(337,125904618725428),(338,9371981930071911170222),(339,124807187562548),(340,124805576818740),(341,140754602811564),(342,118208037281844),(343,140204712501300),(344,959364588843016244),(345,1523889),(346,125908377247908),(349,84122438541444),(350,63473212927221098099327446318045315116),(351,1139534415615606868),(353,77077507516135194125549774),(354,15385156547615750807578),(355,1144045709810942134),(357,140200551833772),(358,25388807397082652290990086),(362,10268893316),(363,123709689569484),(366,32039855016569794759639046),(367,1491011),(368,14093884498192760496183),(369,1139547610292060348),(370,112710479192209),(371,959364588171894836),(373,1035927980860309638),(376,13134644787616005505101),(379,948300458099523999769880616984),(380,1878069770868924469),(381,9408870925616228466740),(382,11611177096),(383,972861641883426868),(384,140200014692484),(385,100616992293014),(386,125358554316997),(387,116561924366468),(388,125358017388676),(390,11745394824),(393,1148513574035103796),(394,3800421137435417001991),(396,127008962674740),(397,26297272838396777641328665),(398,103366643712052),(399,103364630306868),(400,1139532216055480524),(401,1031421082832273460),(402,1031421082832273541),(408,80274080735364),(409,15053020595190753755202),(412,139102516387892),(414,125908376657972),(415,1148556458747240655),(418,116561924366471),(421,1153047412446986404),(422,41875083675052245073436103541651505288),(423,140202431127709),(427,117110606028852),(428,116558702321748),(429,125909249400884),(430,990909028627619987),(432,1031441424602669108),(434,1117024113858846924),(435,117658213949526),(436,138546787024920),(437,9298118361792853803060),(441,8449586183988720205876),(451,126035128849273411139567668),(456,14227914836),(466,4686035998007800291353),(470,842263300809064500),(471,1031432077814431796),(475,140204511600830),(478,2576175536713622981926657091674158),(482,16711950489),(505,986405429000249492),(507,8301994186211859808392),(512,1126021967331893405),(516,4685909891718528278553),(517,1153060607593136285),(518,1148555904158957620),(522,1117016417478754461),(530,38388006882169101574660118),(534,1117016417277452492),(549,554002134774620245),(552,139102919516317),(561,2576175535807150023190463012913176),(562,1153061707440685272),(563,127001042673703),(564,1148539963320803478),(575,139103724937380),(577,15436906723),(582,1013427027301343385),(584,138551150108828),(586,140204712960188),(597,114360954527880),(598,136349710737540),(599,4685968444562810036279),(600,139648446742625),(604,15237402456538739040278),(606,14647097636781151133702),(611,1612345298226176038),(612,138552828133500),(626,1153060607526371541),(631,123709488152729),(636,314470321470415540720478142508),(646,104465886683271),(659,8449626694393053528212),(680,140204712902876),(686,17046683732),(701,1720444884832075831),(702,139653010145305),(704,1715926989069852697),(712,140204712829133),(729,1769950938648330244),(730,139103322087600),(732,1751958533056086060),(734,1842008532686258180),(739,3547445),(743,16644276249),(745,116561924366473),(750,3186971),(752,3350811),(755,119311306506264),(759,465557787297453161141415005420305732648964),(760,3350823),(762,262472305868950137102397882384),(763,999920074092650643),(764,1819512527466643500),(770,16644178017),(773,3383607),(777,3547447),(779,14942340130748496445506),(780,13134550210374361849892),(788,3481929),(793,136354543165644),(795,140204713033950),(798,16644833305),(801,16644833432),(807,3449189),(809,3318111),(811,1540287703248683030),(816,3514721),(823,3481957),(826,1616849445528829960),(837,118757524684933),(838,1860053722890649650),(842,16644276376),(843,140203236565158),(845,136354073264332),(847,4686035991410395086877),(848,1116993323170717828),(860,138555176222816),(875,548888),(883,38388006954236044213231703),(889,4686035996358532849689),(901,16644276321),(943,923334691171475592),(944,2576128491667288936085707345477676),(950,136349240836228),(954,463926292795531286),(968,136904499511396),(985,1400652473018236964),(998,1540287703718486098),(999,12618036870511105556559),(1010,3416445),(1012,131401304367238),(1014,9445872495206566863053),(1016,1540300898462031959),(1019,140202162692249),(1021,3383679),(1027,136901412503606),(1038,3416405),(1039,1013431426018943123),(1042,3449173),(1046,1720444885033402430),(1049,1720444885033271351),(1051,138555176239228),(1058,6973432276892619808850),(1068,3416373),(1071,2793781),(1082,3383655),(1084,116010759012502),(1087,1153061707440652496),(1093,3121509),(1095,4612172462718186045500),(1097,1396185707164614694),(1102,3449175),(1105,117110270566547),(1106,208923115102330),(1111,4686035996356855111709),(1112,1387141674270367780),(1117,1121519466880598168),(1124,139100905914525),(1126,1396185707164639270),(1129,208915733127228),(1137,186923755413586),(1142,68725181423641),(1143,1531271707766267929),(1156,2040033),(1157,4686035991410394767380),(1159,1878069769795043388),(1163,2089209),(1165,16644177945),(1167,2072825),(1185,16711868629),(1187,7674638263315883761806),(1188,1126024165952250003),(1191,16711852185),(1195,16711868569),(1246,208919893893245),(1258,4685743240939995267094),(1285,129757876101284),(1294,3800484189481279455252),(1302,140754602934447),(1303,1153045214564941969),(1306,1153061709118496990),(1317,16711950551),(1318,139103590695076),(1325,11437553330685045284889),(1336,140204712960220),(1349,15089819494550180372486),(1350,9335047910074916995096),(1357,1878069767647412269),(1363,1013406682913554568),(1372,69219341839931097863897173),(1373,1153045214564819101),(1375,1121515609998917656),(1376,1116979029519540358),(1379,15237573608719084118071),(1389,119687567288493311217205314),(1401,9445746397715535364253),(1402,15237582618667923464254),(1403,229256698241084),(1412,1531279404348096589),(1413,1531279404482338836),(1414,1711436586065633325),(1415,208915598770235),(1434,208915598770229),(1437,1540278906819895303),(1444,9335043388883103547537),(1447,12819292332),(1462,1008906931979452512),(1466,84122706968597),(1469,8191178623127905345686),(1477,136351724003460),(1480,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715324 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1f1c091809f02ed 0x1443c181590172 0x3f422c87f708d2 0x1e82028c0010136) (w 0x36c56040838106 0xfc07e84150246 0x29604d800107be 0x29402182970171)) (q (w 0x407e844709de 0x1f22021c09b0106 0x408883b9021e 0x1e0c02181070eaa) (w 0xc2041c09b07b6 0xc9c19484c1005a 0x1214306862504ca 0xb617683050092))) (q (q (w 0x5dc17c860d0065 0xc2c0ca802c8063 0x78c1b886970942 0x2243d5814b03d6) (w 0xc40318087069a 0xb9403c80710572 0x5dc04f81670d8e 0x18dc15981d10f8e)) (q (w 0x13ec22c8469027a 0x43b583b90106 0x41c3aa87a10946 0x26c1ed87830086) (w 0xbe402087aa805b 0x40408787828063 0x408883b90f92 0x10c04d81070eaa)))) (q (q (q (w 0x3f43d0802d00a2 0xc5c20a402d8136 0x404d803f09de 0x1d22000c02d0086) (w 0xa942e9402d84d2 0x137c07181690942 0x5a2019c1c903fa 0x99a01fc1bb0456)) (q (w 0x1060198b4f021a 0x1de448f88ed0d71 0x10e525894302ca 0x2f428e83811519) (w 0x136c4648215035a 0x1bac22885a505c6 0x1b7c1dc811b026a 0x1b52024c6db1496))) (q (q (w 0x1bb44a180490082 0x4a020c0090086 0x9e415e833308c2 0x209432781570752) (w 0xe341c786250d5a 0x5d411280bb0d46 0xa742a388d3040a 0x1b6c179891f0dd6)) (q (w 0x11f437286d71286 0x4e00486e3097e 0x1b840098a4b0dbd 0x402080430dda) (w 0x44ab8001122e 0xcd41be81448003 0x14743f683648027 0x172020c4e50a2a))))) (q (q (q (q (w 0x2540434043859e 0x18cc0b5869a8093 0x102c00982150b6a 0x16a40d5840f0d2a) (w 0x4e00087c70c86 0x146208834f01cd 0xfcc2ad81e90461 0x2dea02ec4010282)) (q (w 0x1c604484ab1716 0x1f9405080970255 0x18340c481f510b2 0x296c16089d501ba) (w 0x151c14e822301d2 0x228c02e804880f3 0x1ba404f80af0f06 0xa740c6811680bb))) (q (q (w 0x207c1f784708107 0x1ac04a8077023e 0x1ae0558089128e 0x1d5402e808301be) (w 0x1e4c3dd843500f2 0x10a4009855f0002 0x190c1c486950272 0x1ba40b086c70432)) (q (w 0x21fc57983ee80bb 0x1c2041c3890b46 0x1e402687550512 0x20c3e4843500ba) (w 0x1eec0b086c70712 0x190c37480010f26 0x1a5409c84290026 0x1c6041891a80bb)))) (q (q (q (w 0x40c5c580950511 0x25445182128107 0x20c03586330ebe 0x58436383890432) (w 0x43c986f30eaa 0x1a5402e80130dd2 0x113403840138c86 0x1ba400080130f92)) (q (w 0x91a009c6950c86 0x91c5a4405d80c6 0x904054832880d7 0xc3c57a86010c46) (w 0x1ecc46640718582 0x66c31540838446 0x17c433f84c1064e 0x12ec1858083033a))) (q (q (w 0x6e40b980710f6a 0xed41768309090a 0x8040348371072e 0x2042558087058e) (w 0x18c03581cf03de 0x1b1c10c8b4905ca 0x96c218811102ce 0x37c00e82c10446)) (q (w 0x107409d80ed01d6 0x1bfc3e381ab0196 0x117c3b587bb02be 0x4c3e480010f26) (w 0x2e4043860480d7 0x1ac148835d07e6 0x1f1c0d580cb083a 0x4c000815f0dfe)))))) (q (q (q (q (q (w 0x90c076801680d7 0x6a42e3813b02c6 0xa7417088af0d66 0x44411182c100d6) (w 0x1e4c3e484310026 0xa4c09740178002 0x33a035c1a704e2 0x8fa038c073017e)) (q (w 0x1e0c06580fb1146 0x1e4c3e4830f019a 0x4c00b87550002 0x1b1a040c15f0dfe) (w 0x1a840b3806100fe 0x4c04087b500d6 0x85a00bc0170eaa 0xbf4119407f859e))) (q (q (w 0x8cc030817f01f6 0x21a040c0fb0602 0x37c2f7408380c6 0x183432481251676) (w 0x2d4018809f014e 0xfac1c5801d02ee 0x1dac041834f0f06 0x117c3c980170026)) (q (w 0x88c000815f0dfe 0xc60b386c70eaa 0xc400b80810025 0x49403084ac802f) (w 0x2a9c03881248063 0x1c61f2821900c6 0x53403b829f08e1 0x8640318aa700e2)))) (q (q (q (w 0xf940ae86c70712 0x1c600980170f42 0x18cc0a0842d08e1 0x10441f281b30046) (w 0x2e2011c0cb091a 0x8c25683f7006e 0x4c00b87a107ca 0x1282011c0710dfe)) (q (w 0x38c26f81b1068a 0x217c5854037851e 0x81a038c01d02c6 0x1de22680e70262) (w 0x18ec269844b0d19 0x11ac47185010316 0x1c404f8077082a 0xdc3d5847d097e))) (q (q (w 0x1ed41c5846903a2 0x113455d8a2d039a 0x4440d787c90b46 0x1e843dd876b0026) (w 0x88c0a786ff002e 0x8c3c1801d0eaa 0x1eaa038c0010f26 0x3e43ba81b10072)) (q (w 0x1ed403880df095a 0x168c2268a2d039a 0x4c08881af0f92 0x1eec00b87a10ed6) (w 0x1e0c3aa80010f26 0x1fa428d40398046 0x11a40a8846b0566 0x18c08e812d0bee))))) (q (q (q (q (w 0x1bfc01c80b900b6 0x168c2268223029e 0x4c08881af0f92 0x1d5400e87bb0ed6) (w 0x5c3d080230f06 0x105201cc0010f26 0x113401c8465049e 0x53c3e486ff0b46)) (q (w 0x8c3c1801d035e 0x4443c987bb0ed6 0x400b87a10026 0x1eaa01cc7550446) (w 0x6e40b980e3143a 0x19c1398b4f03fa 0x2dd437f81211582 0x741c585470292))) (q (q (w 0x1ac3da80230f06 0x43c980130072 0x1de12e87c880e3 0xe400b87a100e2) (w 0x4c01c80fb0026 0x12fc33a84c680e3 0x2d3c29387ab05e6 0x14cc43c826f032a)) (q (w 0x1bfc0968ac1013a 0x1e0c00e85470292 0x8d402d804d0046 0x3d403587b5061e) (w 0x4c01c80710172 0x942011c0010f26 0x8c03b406b8696 0x4c01c80170f42)))) (q (q (q (w 0x5e01486dc8027 0x32c1f380f3016d 0x10d40b080788047 0x40c10f40398de6) (w 0x1c618081090602 0xb7402a83750651 0x1f3c0b3842b15b6 0xe2c31286490f9a)) (q (w 0x7ea02ac5b30b96 0x1a0c02a82f91536 0x88c18a8a8b097a 0x29c476829d0716) (w 0x3ec3a84055816a 0x1b8c3d886d7035e 0x1e606f877480ef 0xcaa016c02d0db5))) (q (q (w 0x504043404f809e 0x1e22034c05f00d2 0x1ddc0098165041a 0xe8404840898002) (w 0x22400980010532 0x24629e80128113 0x5a403f82090605 0x17c198407f8432)) (q (w 0x102435c407f80fe 0xe43a640978eae 0x25c0b2815b0f3a 0x22404885ab0b4a) (w 0x16ac2cf857d0026 0x1a201cc0130122 0x228c03f8b6d01aa 0x4440be80bd1176))))))) (q (q (q (q (q (q (w 0x167c0b280010072 0xe600980910b56 0x24371894f0ef9 0x22c2034c0130072) (w 0x2261118245059a 0x4c2d28039008d 0x3b43008088808f 0xb0409d8af501d6)) (q (w 0x5c218815f053a 0x1bc2044c0010072 0x57c04486d50046 0x1bb2011c0390026) (w 0x11c0098023129e 0x8e01c80690122 0x25e14e8af70c91 0xf0c06f807f0179))) (q (q (w 0x25c218830f08be 0x1bb40af86cd1146 0x2440238023129e 0xe400b80690026) (w 0x22411040238002 0x1a40118787005a 0x4c48b80130072 0x11e12b821e8047)) (q (w 0x401c820d0055 0x1b6a034c0230026 0xac034807f878a 0x401c80130046) (w 0xc3c02a81768047 0x4c00487b90f86 0x5c045801d0dae 0x245c01180010072)))) (q (q (q (w 0x86402e40558026 0x1b1402ec303169e 0xcc3dc807702ce 0x5c01183a1122e) (w 0x1543a8845f0002 0x4c01c80090dc6 0x151c48b87b880d3 0x2403487a7040a)) (q (w 0x7414e80130716 0x401c80170046 0x14d407f821a80d3 0x134c2508499030e) (w 0x1f944878b3505da 0x24019801d053a 0xc3c06687590742 0x401c801700d2))) (q (q (w 0x1de00980550046 0x59c06f805d0d95 0xcc03b86490cae 0xe2c00487af0eb2) (w 0x5c034830f019a 0x117c01c80551176 0x4c00080230742 0x7e2019c013122e)) (q (w 0x10ac21784d50cee 0xbcc077888f121e 0x1a418780cd0066 0x741c586d7053a) (w 0x8c0008039002e 0x8c484802a8047 0x601c80130002 0xb5a009c19f04d9))))) (q (q (q (q (w 0x106419040238706 0xe622680508067 0xdf422481e11469 0x20a028c5a3050a) (w 0x12a42bd4055869e 0x6141548a4c80bb 0x1400080d10002 0x16419140058002)) (q (w 0x1a600082150342 0x150203bc9430f8d 0xee400286e90bce 0x343d0408382ca) (w 0x3603b89430106 0x31410a803d0ed9 0x30c1b0828d045e 0x7143aa82030326))) (q (q (w 0x1ed203bc001030a 0x40c2807708fe 0x40c2817a80ef 0x1dc3d0840f0107) (w 0x343c980050dd2 0x8bc15940778f8e 0x136c2cd84950082 0x1422f83f10002)) (q (w 0x1dc3e487c7001a 0x1e842078a708083 0x1f1c03b87c90082 0x4fc033836a8083) (w 0x61410181930186 0x71441b40778002 0x1d5c35c80090f6e 0x1bac006829900ee)))) (q (q (q (w 0x102002c041000a 0xada002c005123e 0x3600082a306b6 0x32020c00100f9) (w 0xb9c15481f7043a 0x344002855f030a 0x594006c6e90002 0x86419140778f42)) (q (w 0x1f6000804d0232 0x1dc0aa85cf0019 0x62044c0010f26 0x7cc3e440198002) (w 0x122048c2b90582 0x406b809307e6 0xe43e489bd0093 0x1b1c34e81110d2a))) (q (q (w 0x3a418784b902c2 0x2440068089000a 0x403b8185056a 0x12e434e85668127) (w 0x9640d184bb0616 0x28bc024850b0522 0x58434a86c70822 0x134c3e484250852)) (q (w 0x24c3da8a0b00a2 0x44400282b50122 0x3404480e9030a 0x1432002c00100ee) (w 0x19c0dd81bf03be 0x641b0876d001b 0x1d5410181850326 0x1504002c001000a)))))) (q (q (q (q (q (w 0x1de03482588093 0x2f2044c9170dd9 0x87c4a7817d00ee 0x1419e81850032) (w 0x6141b983e30002 0x1600080050092 0x6610f806105d5 0x16c0b482190c09)) (q (w 0x1ba411b83190032 0x1260008185000a 0xa9c02d830d0519 0x8dc23f8a4d0032) (w 0x79a03bc001030a 0x440e87e5114a 0x7dc1538ab88123 0x59402440938002))) (q (q (w 0x448f83688093 0xd6204dc049012f 0x27600080050546 0x12448b82a30961) (w 0xa404e808b0002 0x332050c04912ae 0x2843a88759061e 0x255c0148917013a)) (q (w 0x87a04ec0490012 0xfc2488069055a 0x59c35a821902a6 0x5c2a381850126) (w 0x2436d86d50116 0x42af80050092 0x274044809b013a 0x8b418e403f8092)))) (q (q (q (w 0x841d740498002 0xf40b4821f01a6 0x61415680490566 0x1404012403d8002) (w 0xfe0b2803e804b 0x1fa034c01d0531 0x143bc8783000a 0xdf4107407f807e)) (q (w 0x1b7c2d480830016 0x1de000803f00ee 0x762044c0010379 0x40ee40938002) (w 0x27600081e48137 0x7da050c001031d 0x406b40a58002 0x2a600080c4814f))) (q (q (w 0x5e2055c00101b1 0x410140af8002 0x2d6000821c8163 0x95205bc00104a5) (w 0x412c40b98002 0x2fe000825e8177 0xab2061c0010519 0x420640c58002)) (q (w 0x32e00082ae818f 0xac2046c0010119 0x407840cd8002 0x35600080f6819f) (w 0xc4a06bc00105fd 0x418f40d98002 0x376000833881b7 0xd5a071c0010471))))) (q (q (q (q (w 0x41b440e78002 0x30600080c081d7 0x322076c001070d 0x406840c98002) (w 0x34e00080d281a3 0x752078c0010759 0x40c240f38002 0x3de000814681eb)) (q (w 0x70a007c001001d 0x411b40fb8002 0x40600082a281ff 0x60a081c00105f5) (w 0x40e341078002 0x1d600080748213 0x1ea082c0010209 0x4059407b8002))) (q (q (w 0x43e00081c08167 0x14a08bc001041d 0x418c40538002 0x1de03b80ea8003) (w 0x46601589570f41 0x16c0df83df0089 0x11607a80ff0032 0x1bfc13f83b70f91)) (q (w 0x4641e28045002e 0x26c13e8283013e 0x5a415980b50126 0x40407f801900b6) (w 0x6607a84a3007e 0x6436f89090dd1 0x6603b807f007e 0xfc3cd80090f41)))) (q (q (q (w 0x1400040458032 0x24e52580018f6a 0x43c37f82ed0d3d 0x1f24240838b0202) (w 0x24c00b83c500a2 0x643da807f00ee 0x1ba2022c045078a 0x6402286e30012)) (q (w 0x44401e817c8033 0xc3c18d403d8032 0xacc16081bb032a 0x3d448b80490f4a) (w 0x243cd80050ef2 0x1e2401f815b0df2 0x6401f87a1007a 0xafc1be8116807b))) (q (q (w 0x143c285a90106 0x2c1be80f2808b 0x3d42d48083036a 0x2e01e8a4b0f8e) (w 0xa2c04785dd0d01 0x1f944de80908093 0x5841bd40518a8e 0xbd417785bd0c72)) (q (w 0x12a403e832b065a 0xb7c0ca8199094e 0x143c18019007e 0x264329801e80ef) (w 0x7e0eb85610bf2 0x1a8c4128113044d 0x224c0728229003e 0x20b4279807704ca)))))))) (q (q (q (q (q (q (q (w 0xfc242883302ae 0x38431287bb0a8e 0xee43c180510c1a 0x2c01e8a4b000a) (w 0x1ab4160801901ea 0x3d4005878300a2 0x7e01e8a4b000a 0x1e0c00f80510c39)) (q (w 0x292c07a800b000a 0x12413d400b807a 0x8a414a8b0f04c2 0xd2c0108036803f) (w 0x2cc51681fd00d6 0x111407a800502e2 0x128c00587c90b46 0x292c000803d1496))) (q (q (w 0x34c10f4001807a 0x5bc00d80448017 0x1d8200dc0050992 0x184c0c881d7003e) (w 0x22740cb861b0d3a 0xc6c25c86510c92 0x151c160830f0cae 0x10d40ad838b01d2)) (q (w 0x68c192401f8de6 0xc1c15981d10042 0x43c01384dd01e2 0x1ed424081811416) (w 0x1eec3c98695003e 0x121407a89090f06 0x6c08882df000a 0x600c803d0002)))) (q (q (q (w 0x40a002ca2d01b1 0x58436382190476 0x24243e4815b0dfe 0x601e80190002) (w 0x1d5200cc05f0511 0xfc000874d1212 0x6e05a81d08003 0x1bfa000c00f0001)) (q (w 0x21a00fcb911216 0x1cc02c81510262 0x33c10f40218216 0x2ac10f402781ce) (w 0x3dc04d40378152 0x9a01fc0ab007b 0x9cc0cf80670186 0x9e0588075169e))) (q (q (w 0x1b1c06280c900ad 0x3f40af81670dfe 0x5943d080458dd2 0x2745a740498f42) (w 0x434062826f043e 0x1e4a028c0530162 0x30400540498092 0x87c07b81528017)) (q (w 0x1ad4029c4290042 0x1ab436a81671066 0xbcc0768051018a 0x1b8437180eb097e) (w 0x15044ab8009157e 0x15e02481650002 0x15c01481650db9 0xa44ab81348053))))) (q (q (q (q (w 0x160446940578092 0x9c4033803680b3 0x15c1b3405f8172 0x14c41940298052) (w 0x2f406280ed0d5a 0xbcc4ab80510e9a 0x1e2425f89430ef2 0x124004879b0f32)) (q (w 0xa8402c40518002 0x1de436f80510df2 0x1e243cc894312ae 0xa435c80010092) (w 0xa6024891f0092 0x1c2a024c0010f55 0x3ac00e878301ba 0x12c37f40518052))) (q (q (w 0xa417b82e08097 0xa40e2804900a2 0x41400d80cc80a7 0x474020401b805e) (w 0x18402d8047043e 0x1812017c0d10036 0x1ed4025801b00c6 0x22c1c8401b8052)) (q (w 0x14437480290036 0x118a00dc16500a6 0x3c3aa40418572 0x25c00dc01b008f) (w 0x247c0e287b68097 0x6c00480290096 0x5940f8802c8097 0x6c1dc80690096)))) (q (q (q (w 0xbdc371404b8052 0x20cc2a083e70dc2 0x400480290862 0xa41d2804b0036) (w 0x178404740518096 0xf0c1998295058a 0x1fc458684f309f2 0x1dfc25f86e7061e)) (q (w 0x74c04583910ef6 0x1ac43f2889d0cc2 0x20cc0af86ad0d5e 0x96c16f85470862) (w 0x12c02880290002 0x2c4020824c80a3 0x10c437086e30daa 0x5944a780010012))) (q (q (w 0x144025801b0052 0x1d3c07787508083 0x24218800f0002 0x44445d402d805a) (w 0x10401483b9005a 0x1e8a00dc01b00a2 0x992016c01b03fe 0x182c3fd84b900ba)) (q (w 0xee400d802b01d2 0xef2020c2c10052 0x234c25f82f1034a 0x1e6423e879d0ec6) (w 0xa41dc802b0de6 0x1e6c02086690d3a 0xb42a3801b0012 0x2c402f402d8002)))))) (q (q (q (q (q (w 0x2c400d803f16da 0x6c3d0802d0e9a 0x243ba879a805b 0xee401580e90f42) (w 0x6c01687790f32 0x1be2015c0010052 0x27c006890b0016 0x1d3403d80bf016e)) (q (w 0x1de400e838b0056 0x3600d8029005a 0x494094806105a9 0x34400683e50037) (w 0xae484800c8053 0xaea016c0010f56 0x3f406a81270d16 0x12e006804187be))) (q (q (w 0x1462b0888b036d 0x1ba2029c0c90249 0x3400b804b1496 0x64010821e8097) (w 0x1c09981428033 0x13fc27e80bb03a2 0x1d7c0f6806d0a2e 0x410c838904ea)) (q (w 0x31422380188043 0x15e26a85608033 0x12c00680191235 0x292c02581110d2a) (w 0xac3c94019801a 0x34400d40198032 0xa4374401b87ca 0x38c06d82ba8053)))) (q (q (q (w 0xb44228107095a 0x1ba400e85470716 0x21400c80290f06 0xa43c1838b003a) (w 0xef200ec02d0032 0x1a7433488d305e2 0x694379830f0972 0x3a43b587bb08fa)) (q (w 0xb42a382c10032 0xd7404a80208053 0x234c0b082910d8e 0x29c20887c70d3a) (w 0x119c4164021801a 0x182c3fd84b904ca 0x12c01085ce8097 0x12a441640218f6a))) (q (q (w 0x182c3fd84b904ca 0x17fc0b0821080b3 0x2c241de861705b6 0x186c34e863b161a) (w 0x3a401681a500b2 0x10dc1c585470582 0x17600c86f3086a 0xc6a02fc4bf0059)) (q (w 0x4da034c4a7094a 0x12bc35987610c26 0x2c3402b80690af6 0x3a423e80590d3a) (w 0xe2c01685470582 0xca202cc0190de6 0x45405185f50622 0x9a034cb0b02c2))))) (q (q (q (q (w 0x1d54058803f1716 0x117c05681ab0022 0x4600083b9001a 0xb04010805f0051) (w 0x74008855f01d2 0x172010c0470032 0xbcc034402780b2 0x188c31d80570666)) (q (w 0x9c3da804b0d3a 0xb043798437086a 0xb4006845f01d2 0x442a3876b0f76) (w 0x7400c80210f06 0x28407b8b8a801b 0x9e037800b014a 0x2ec021803d1715))) (q (q (w 0x2c403780270016 0x2e2c032800a804f 0x3ec044809d014a 0x1d540588027169e) (w 0x1e0c1c5801f001a 0x7400881110042 0x4a2006c02b0032 0x179405740118062)) (q (w 0x114c2a840198b72 0x32c1558033000e 0x1e4a00ec5910b36 0x343e387c9011a) (w 0xee400e81aa803f 0x343e487c7003e 0x7e0228792803b 0x1e4c00f80410f41)))) (q (q (q (w 0x860b2801f8dd2 0xf5c1618001067d 0x742af84a3072a 0x1f243c980210f42) (w 0x134c0284027801a 0x1404012818b0a8a 0x1401180070396 0x111402482491576)) (q (w 0x1e0c3c9801d0b46 0x843d087c9004e 0x7c0888695001a 0x14c03c8782800b) (w 0xbaa003c6e904ee 0x154302402181ee 0xfac374800d0f92 0x141dc845f0022))) (q (q (w 0x17da008c6e90192 0x42410f820b08da 0x38c030805b089a 0x1c3c1877501be) (w 0x12400887a104ee 0x3437487c9000a 0x1e8400d86e8800f 0x1e00386ff02be)) (q (w 0x65c00a84d70031 0x131c1958619036e 0x21d456386290cde 0xbcc1d1863b0c82) (w 0xc3c00387830716 0x12400e847d097e 0x1e3aa87bb000a 0x59434a80390f41))))))) (q (q (q (q (w 0x1e0c00681110f92 0x1d5400380e90eea 0x2522003c049000a 0x4a008c21f018e) (w 0x42009c0b105a2 0x9ac05b4011806e 0x9b401d82cb01f6 0x334008806704e2)) (q (w 0x4600980b1007e 0x2e00580bb0149 0x1ba400680810f91 0x1c43e44015800e) (w 0x13a00cc00d000e 0x18a425f830f05e6 0x1bfc477863b0c82 0x6400180f70016))) (q (q (w 0x443c18005002a 0x1eac3e4847d0026 0x120c003825b0ed6 0xe000800d0946) (w 0xc3da80350c79 0x3400f87930f92 0x1ed401786e8800b 0x1e38580010006)) (q (w 0x1b1c03180d70495 0xee437483eb02ce 0x594002800708be 0xc0e687b4800b) (w 0x3400287a10f92 0x1607184b08007 0x1b2c1bc84bf03b5 0x343d7804d00c6)))) (q (q (w 0x1e1c00280078002 0x1ee41e287a5129e 0x1600680030012 0x1416a80f90041) (w 0x5c4a78787000e 0x1ee41e287a512ae 0x3437680030012 0x1572002c003122e)) (q (w 0x1e0018917001a 0x1e42005c1650009 0x1e5a000c00d0002 0x1ee43d28a4b04c6) (w 0x448b800d0012 0x1c005800d100e 0x78003000a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  intro h16 h20 h28 h32 h36 h44 h46 h58 h59 h64 h79 h81 h92 h100 h116 h120 h122 h123 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715324 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1166 85),Z2356,Z3563⟩,⟨(R Z400 u80 80),(R u85 Z1481 85),(R u121 Z2516 121),Z3810⟩,⟨Z548,Z1757,(R u120 Z2840 120),Z3959⟩,⟨Z922,(R u120 Z2047 120),(R Z3237 u59 59),Z4119⟩⟩,⟨⟨(R u65 Z65 65),Z1235,Z2376,Z3620⟩,⟨Z462,(R u32 Z1516 32),(R (R Z2593 u116 116) u122 122),Z3875⟩,⟨(R (R Z612 u80 80) u92 92),(R Z1814 u100 100),(R u57 Z2924 57),(R Z4024 u20 20)⟩,⟨Z968,Z2117,Z3296,(R Z4138 u60 60)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1309 u28 28),(R u79 Z2412 79),Z3712⟩,⟨Z491,(R u32 Z1560 32),(R (R (R Z2669 u20 20) u56 56) u60 60),Z3909⟩,⟨(R Z719 u80 80),(R u101 Z1898 101),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),Z4048⟩,⟨(R (R Z1040 u92 92) u116 116),(R (R Z2194 u44 44) u59 59),Z3331,Z4159⟩⟩,⟨⟨Z181,(R (R Z1364 u28 28) u59 59),(R u16 Z2444 16),Z3762⟩,⟨Z515,(R u37 (R u1 Z1677 1) 37),(R u120 Z2793 120),Z3932⟩,⟨(R u32 (R u16 Z794 16) 32),(R u101 Z1985 101),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4084⟩,⟨(R u85 Z1106 85),Z2259,Z3449,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1170 85),Z2362,Z3570⟩,⟨(R Z405 u80 80),(R u85 Z1488 85),Z2545,Z3825⟩,⟨(R u79 Z555 79),(R Z1761 u100 100),Z2858,Z3985⟩,⟨Z926,(R u120 Z2057 120),Z3246,Z4124⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1248 57),Z2382,Z3656⟩,⟨Z471,Z1533,Z2613,Z3880⟩,⟨(R (R Z617 u80 80) u92 92),(R (R u36 Z1840 36) u44 44),(R u57 Z2928 57),(R Z4028 u20 20)⟩,⟨Z972,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 Z3304 120),Z4143⟩⟩,⟨⟨(R u65 Z130 65),(R Z1313 u58 58),Z2416,Z3718⟩,⟨Z497,(R u79 Z1591 79),(R u37 (R u21 Z2720 21) 37),Z3916⟩,⟨(R u79 Z761 79),(R u37 Z1911 37),(R u57 Z3111 57),Z4054⟩,⟨(R u85 Z1060 85),Z2205,Z3341,(R Z4166 u60 60)⟩⟩,⟨⟨Z284,Z1378,Z2467,Z3775⟩,⟨Z522,(R u101 (R u65 Z1703 65) 101),Z2797,(R Z3937 u60 60)⟩,⟨(R u16 (R Z799 u15 15) 16),(R u101 Z1996 101),Z3200,Z4090⟩,⟨(R u85 Z1110 85),Z2268,Z3495,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1205 u20 20) u56 56),Z2368,Z3578⟩,⟨(R u65 Z434 65),Z1500,(R Z2565 u58 58),Z3840⟩,⟨Z565,(R u36 Z1774 36),(R u120 Z2900 120),Z3999⟩,⟨(R Z932 u81 81),(R u57 Z2076 57),(R Z3259 u123 123),Z4128⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1271 121),Z2388,Z3665⟩,⟨Z476,Z1545,Z2636,Z3885⟩,⟨(R u79 Z648 79),(R u37 Z1875 37),(R u121 Z2941 121),Z4034⟩,⟨(R Z988 u81 81),(R Z2166 u122 122),Z3318,Z4148⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1336 u92 92) u122 122),(R u79 Z2421 79),Z3724⟩,⟨Z501,Z1597,(R u101 (R u85 Z2746 85) 101),(R Z3922 u20 20)⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1936 101),(R u121 Z3132 121),Z4058⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2220 u123 123),Z3424,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1391 u92 92) u123 123),(R Z2483 u80 80),Z3782⟩,⟨(R Z534 u15 15),(R u36 Z1724 36),Z2806,Z3945⟩,⟨(R u21 (R u1 Z849 1) 21),Z2011,(R Z3207 u122 122),Z4100⟩,⟨(R u21 Z1130 21),(R Z2274 u100 100),Z3506,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1220,Z2372,Z3613⟩,⟨(R u65 Z449 65),(R u32 Z1511 32),(R (R Z2588 u116 116) u122 122),Z3866⟩,⟨Z593,Z1809,(R u120 Z2909 120),Z4015⟩,⟨Z956,(R u121 Z2100 121),Z3291,Z4133⟩⟩,⟨⟨(R u65 Z115 65),Z1288,(R Z2404 u15 15),Z3696⟩,⟨Z481,Z1553,(R (R Z2644 u116 116) u123 123),Z3901⟩,⟨Z671,(R u101 Z1891 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4041⟩,⟨(R Z1036 u92 92),Z2170,Z3323,Z4153⟩⟩,⟨⟨Z173,(R (R Z1340 u92 92) u122 122),(R u79 Z2427 79),Z3755⟩,⟨Z505,(R u32 (R u16 Z1609 16) 32),(R Z2776 u56 56),Z3927⟩,⟨(R u79 Z776 79),(R u37 Z1961 37),(R u121 Z3144 121),Z4064⟩,⟨(R u21 Z1083 21),Z2252,Z3433,(R u21 Z1083 21)⟩⟩,⟨⟨(R u79 Z343 79),(R u21 Z1449 21),(R Z2487 u80 80),Z3787⟩,⟨(R u79 Z543 79),Z1729,(R Z2830 u56 56),Z3952⟩,⟨(R Z904 u20 20),(R u36 Z2029 36),(R (R Z3232 u59 59) u64 64),Z4115⟩,⟨(R u21 Z1142 21),(R u101 Z2311 101),Z3524,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1167 85),Z2358,Z3564⟩,⟨(R Z401 u80 80),(R u85 Z1482 85),(R Z2537 u81 81),Z3817⟩,⟨(R u79 Z550 79),Z1758,(R u120 Z2841 120),Z3960⟩,⟨Z923,(R u120 Z2051 120),Z3239,(R Z4121 u60 60)⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1239 57),Z2378,Z3652⟩,⟨Z463,Z1518,Z2594,Z3876⟩,⟨(R Z613 u80 80),(R u36 Z1822 36),(R u57 Z2925 57),(R Z4025 u20 20)⟩,⟨Z969,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 Z3298 120),Z4139⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1310 u28 28) u58 58),Z2413,Z3713⟩,⟨Z492,(R u32 Z1562 32),(R u37 (R u21 Z2710 21) 37),Z3910⟩,⟨(R Z720 u80 80),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3104 u92 92) u116 116) u122 122),Z4049⟩,⟨(R (R Z1041 u92 92) u116 116),(R (R Z2195 u44 44) u59 59),Z3333,Z4160⟩⟩,⟨⟨Z184,(R (R Z1365 u28 28) u59 59),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3763⟩,⟨Z516,(R u37 (R u1 Z1678 1) 37),(R u120 Z2794 120),Z3933⟩,⟨(R u16 Z795 16),(R u101 Z1986 101),(R (R Z3180 u58 58) u64 64),Z4085⟩,⟨(R u85 Z1107 85),Z2261,Z3471,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1171 85),Z2365,Z3572⟩,⟨(R u1 Z408 1),(R u85 Z1490 85),Z2560,Z3830⟩,⟨(R u79 Z556 79),Z1765,(R u120 Z2887 120),Z3990⟩,⟨Z927,(R u57 Z2067 57),Z3251,Z4125⟩⟩,⟨⟨Z88,(R u57 Z1251 57),Z2383,Z3660⟩,⟨Z472,Z1536,(R Z2615 u59 59),Z3881⟩,⟨(R (R Z640 u5 5) u15 15),(R (R u36 Z1842 36) u44 44),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4031 u20 20) u60 60)⟩,⟨Z980,Z2145,(R u120 Z3307 120),(R Z4145 u60 60)⟩⟩,⟨⟨Z139,(R (R Z1314 u28 28) u58 58),(R u79 Z2417 79),Z3719⟩,⟨Z498,Z1592,(R u101 (R u85 Z2736 85) 101),Z3917⟩,⟨(R u79 Z763 79),(R u101 Z1932 101),(R u57 Z3112 57),Z4055⟩,⟨(R u85 Z1062 85),Z2214,Z3352,Z4167⟩⟩,⟨⟨Z285,Z1384,Z2472,Z3776⟩,⟨Z528,(R u101 (R u65 Z1704 65) 101),Z2798,Z3938⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1997 101),Z3204,(R Z4097 u60 60)⟩,⟨(R u85 Z1111 85),(R Z2270 u100 100),Z3496,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1214,Z2369,Z3579⟩,⟨(R u65 Z437 65),(R u32 Z1501 32),(R Z2566 u58 58),Z3841⟩,⟨(R u16 Z566 16),Z1782,(R u120 (R Z2906 u116 116) 120),Z4006⟩,⟨(R Z934 u81 81),(R u57 Z2080 57),(R Z3260 u123 123),(R Z4130 u60 60)⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1274 121),Z2390,Z3668⟩,⟨Z478,Z1546,Z2639,Z3886⟩,⟨Z654,(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),Z4037⟩,⟨Z1016,(R Z2167 u122 122),Z3319,Z4149⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1337 u92 92) u122 122),(R u79 Z2424 79),Z3735⟩,⟨Z502,(R u79 Z1598 79),Z2753,Z3923⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1937 101),(R u121 Z3137 121),Z4059⟩,⟨Z1076,(R Z2221 u123 123),Z3427,Z1076⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1392 u92 92) u123 123),(R Z2484 u80 80),Z3783⟩,⟨(R u79 Z539 79),(R u36 Z1726 36),Z2823,Z3948⟩,⟨Z883,(R u36 Z2016 36),(R Z3209 u122 122),Z4101⟩,⟨(R u21 Z1131 21),(R u37 Z2290 37),Z3517,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z1221 120),Z2373,Z3614⟩,⟨(R u65 Z450 65),(R u32 Z1512 32),(R (R Z2589 u116 116) u122 122),Z3868⟩,⟨Z595,Z1811,(R u120 (R Z2910 u116 116) 120),(R Z4018 u20 20)⟩,⟨(R Z957 u20 20),(R u121 Z2102 121),(R u120 Z3292 120),Z4134⟩⟩,⟨⟨(R u65 Z116 65),Z1294,(R Z2406 u15 15),Z3707⟩,⟨Z486,(R u32 Z1554 32),(R (R Z2645 u116 116) u123 123),Z3905⟩,⟨Z677,(R u101 Z1894 101),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4042⟩,⟨(R (R Z1037 u92 92) u116 116),Z2188,Z3325,(R Z4156 u60 60)⟩⟩,⟨⟨Z175,Z1341,(R u79 Z2428 79),Z3756⟩,⟨Z507,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u120 Z2790 120),Z3929⟩,⟨(R u32 (R u16 Z789 16) 32),(R u37 Z1969 37),(R u121 Z3150 121),Z4081⟩,⟨(R u21 Z1085 21),Z2253,Z3437,(R u21 Z1085 21)⟩⟩,⟨⟨(R u79 Z344 79),Z1470,Z2488,Z3789⟩,⟨(R u79 Z544 79),Z1732,(R u120 Z2837 120),Z3953⟩,⟨(R Z906 u20 20),(R Z2035 u56 56),(R (R Z3233 u59 59) u64 64),Z4116⟩,⟨(R u21 Z1144 21),(R u101 Z2317 101),Z3525,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1168 85),Z2359,Z3566⟩,⟨(R Z403 u80 80),(R u85 Z1484 85),Z2541,Z3820⟩,⟨(R u79 Z551 79),(R Z1759 u100 100),(R u120 Z2842 120),(R Z3981 u20 20)⟩,⟨Z924,Z2052,Z3241,Z4122⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1242 57),Z2379,Z3653⟩,⟨Z465,Z1519,Z2600,Z3878⟩,⟨(R (R Z614 u80 80) u92 92),(R u36 Z1824 36),(R u57 Z2926 57),(R Z4026 u20 20)⟩,⟨Z970,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 Z3301 120),Z4140⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1311 u28 28) u58 58),Z2414,Z3715⟩,⟨Z495,Z1566,(R u37 (R u21 Z2716 21) 37),Z3911⟩,⟨(R Z721 u80 80),Z1905,Z3105,Z4051⟩,⟨(R u21 Z1046 21),Z2198,Z3337,Z4161⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z1366 u28 28) u59 59),Z2462,Z3769⟩,⟨Z520,(R u101 (R u65 Z1692 65) 101),(R u120 Z2795 120),Z3934⟩,⟨(R u32 (R u16 Z796 16) 32),(R u101 Z1987 101),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4086⟩,⟨(R u85 Z1108 85),Z2262,Z3488,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1180,Z2366,Z3574⟩,⟨(R u1 Z411 1),(R u85 Z1493 85),(R Z2562 u58 58),Z3833⟩,⟨(R u79 Z557 79),(R u36 Z1770 36),(R u120 Z2889 120),Z3995⟩,⟨Z929,(R u57 Z2070 57),Z3252,Z4126⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1265 121),Z2385,Z3661⟩,⟨Z474,Z1543,(R Z2616 u59 59),Z3882⟩,⟨(R u79 Z645 79),(R (R u36 Z1843 36) u44 44),(R u121 Z2939 121),(R Z4032 u20 20)⟩,⟨Z982,Z2158,(R Z3313 u96 96),Z4146⟩⟩,⟨⟨Z141,Z1319,(R u79 Z2418 79),Z3721⟩,⟨Z499,(R u79 Z1595 79),(R u101 (R u85 Z2742 85) 101),Z3918⟩,⟨(R u79 Z768 79),(R u101 Z1933 101),(R u57 Z3117 57),Z4056⟩,⟨(R u85 Z1064 85),(R Z2217 u123 123),Z3412,(R u85 Z1064 85)⟩⟩,⟨⟨Z287,(R (R Z1389 u92 92) u123 123),Z2473,Z3778⟩,⟨Z532,Z1712,Z2799,Z3939⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1999 101),(R Z3205 u122 122),(R Z4098 u60 60)⟩,⟨(R u85 Z1112 85),(R Z2271 u100 100),Z3500,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1215 120),Z2370,Z3591⟩,⟨(R u65 Z441 65),(R u32 Z1504 32),(R Z2567 u58 58),Z3854⟩,⟨(R u16 Z576 16),Z1785,(R u120 (R Z2907 u116 116) 120),(R Z4011 u60 60)⟩,⟨Z936,(R u121 Z2093 121),(R Z3262 u123 123),Z4131⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1277 121),Z2394,Z3670⟩,⟨Z479,(R Z1548 u96 96),(R (R Z2641 u116 116) u123 123),Z3895⟩,⟨(R u79 Z657 79),(R u101 Z1889 101),(R u121 Z2943 121),Z4039⟩,⟨Z1018,(R Z2168 u122 122),Z3321,(R Z4151 u60 60)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z1338 u92 92) u122 122),Z2425,Z3739⟩,⟨Z503,(R u79 Z1599 79),Z2770,Z3924⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1938 101),(R u121 Z3138 121),(R Z4062 u60 60)⟩,⟨(R u21 Z1077 21),(R Z2222 u123 123),Z3430,(R u21 Z1077 21)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1393 u123 123),(R Z2485 u80 80),Z3784⟩,⟨Z541,(R u36 Z1727 36),Z2824,Z3950⟩,⟨Z901,(R u36 Z2022 36),(R Z3210 u122 122),Z4102⟩,⟨(R u21 Z1133 21),(R Z2299 u46 46),Z3519,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 Z1224 120),Z2374,Z3615⟩,⟨Z455,(R u32 Z1513 32),(R (R Z2591 u116 116) u122 122),Z3873⟩,⟨Z600,(R Z1812 u100 100),(R u120 (R Z2911 u116 116) 120),(R Z4021 u20 20)⟩,⟨(R Z959 u20 20),(R u121 Z2106 121),Z3293,Z4135⟩⟩,⟨⟨(R u65 Z117 65),Z1296,Z2409,Z3708⟩,⟨Z488,(R u32 Z1557 32),(R Z2646 u123 123),Z3907⟩,⟨Z717,(R u101 Z1895 101),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),Z4043⟩,⟨(R Z1038 u116 116),(R (R Z2191 u44 44) u59 59),Z3327,(R Z4157 u60 60)⟩⟩,⟨⟨Z178,Z1353,Z2429,Z3758⟩,⟨Z509,(R u37 (R u1 Z1666 1) 37),(R u120 Z2791 120),Z3930⟩,⟨(R u32 (R u16 Z791 16) 32),(R u37 Z1970 37),Z3155,Z4082⟩,⟨(R u85 Z1103 85),Z2255,Z3441,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u85 Z1475 85),(R u57 Z2490 57),Z3791⟩,⟨(R u79 Z545 79),Z1755,(R u120 Z2838 120),Z3954⟩,⟨Z920,(R u120 Z2045 120),(R (R Z3234 u59 59) u64 64),Z4117⟩,⟨(R u85 Z1156 85),(R u101 Z2320 101),Z3546,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u85 Z1169 85),Z2361,Z3569⟩,⟨(R Z404 u80 80),(R u85 Z1487 85),Z2542,Z3823⟩,⟨Z554,(R Z1760 u100 100),Z2850,Z3983⟩,⟨Z925,(R u120 Z2053 120),Z3245,Z4123⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1245 57),Z2381,Z3654⟩,⟨Z469,Z1532,Z2601,Z3879⟩,⟨(R (R Z616 u80 80) u92 92),(R (R u36 Z1839 36) u44 44),(R u57 Z2927 57),(R Z4027 u20 20)⟩,⟨Z971,(R (R Z2141 u44 44) u58 58),Z3302,Z4141⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1312 u28 28) u58 58),(R u79 Z2415 79),Z3716⟩,⟨Z496,Z1571,(R u37 (R u21 Z2719 21) 37),(R Z3915 u60 60)⟩,⟨(R Z723 u80 80),(R u37 Z1908 37),(R u57 Z3106 57),Z4052⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2201,Z3339,(R Z4165 u60 60)⟩⟩,⟨⟨(R Z191 u100 100),(R Z1367 u59 59),Z2466,Z3774⟩,⟨Z521,(R u101 (R u65 Z1698 65) 101),Z2796,Z3935⟩,⟨(R u32 (R u16 Z797 16) 32),(R u101 Z1995 101),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4088⟩,⟨(R u85 Z1109 85),Z2265,Z3491,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1182,Z2367,Z3575⟩,⟨(R u1 Z417 1),Z1496,(R Z2563 u58 58),Z3835⟩,⟨Z558,(R u36 Z1773 36),(R u120 Z2894 120),Z3997⟩,⟨(R Z930 u81 81),(R u57 Z2074 57),(R Z3258 u123 123),Z4127⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1268 121),Z2387,Z3663⟩,⟨Z475,Z1544,(R Z2618 u59 59),Z3883⟩,⟨(R u79 Z647 79),(R (R u36 Z1844 36) u44 44),(R u121 Z2940 121),(R Z4033 u20 20)⟩,⟨(R Z983 u81 81),(R Z2164 u122 122),Z3317,Z4147⟩⟩,⟨⟨(R u36 Z150 36),Z1331,Z2420,Z3722⟩,⟨Z500,(R u79 Z1596 79),(R u101 (R u85 Z2745 85) 101),Z3920⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1934 101),(R u57 Z3118 57),Z4057⟩,⟨(R u85 Z1066 85),(R Z2219 u123 123),Z3415,(R u85 Z1066 85)⟩⟩,⟨⟨Z288,(R (R Z1390 u92 92) u123 123),Z2482,Z3780⟩,⟨(R Z533 u15 15),(R u36 Z1723 36),Z2804,Z3944⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z2000 101),(R Z3206 u122 122),Z4099⟩,⟨Z1129,(R Z2273 u100 100),Z3505,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1218 120),Z2371,Z3593⟩,⟨(R u65 Z447 65),Z1507,Z2586,Z3861⟩,⟨(R (R Z589 u28 28) u44 44),Z1808,(R u120 (R Z2908 u116 116) 120),Z4013⟩,⟨Z954,(R u121 Z2096 121),(R Z3263 u123 123),Z4132⟩⟩,⟨⟨(R u1 Z104 1),(R Z1282 u81 81),Z2399,Z3689⟩,⟨Z480,(R Z1550 u96 96),(R (R Z2642 u116 116) u123 123),Z3896⟩,⟨(R Z669 u69 69),(R u101 Z1890 101),(R u121 Z2944 121),Z4040⟩,⟨Z1021,(R Z2169 u122 122),Z3322,Z4152⟩⟩,⟨⟨Z172,(R Z1339 u122 122),(R u79 Z2426 79),Z3752⟩,⟨Z504,(R Z1601 u96 96),Z2771,Z3926⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1941 101),(R u121 Z3143 121),Z4063⟩,⟨(R u21 Z1080 21),Z2250,Z3432,(R u21 Z1080 21)⟩⟩,⟨⟨(R u79 Z335 79),Z1447,(R Z2486 u80 80),Z3786⟩,⟨Z542,(R u36 Z1728 36),(R Z2829 u56 56),Z3951⟩,⟨Z903,(R u36 Z2024 36),Z3211,Z4114⟩,⟨(R u21 Z1140 21),(R u101 Z2304 101),Z3521,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1227 120),Z2375,Z3619⟩,⟨Z459,(R u32 Z1515 32),(R Z2592 u122 122),Z3874⟩,⟨Z606,(R Z1813 u100 100),(R u57 Z2923 57),(R Z4023 u20 20)⟩,⟨Z967,Z2112,(R u120 Z3295 120),Z4136⟩⟩,⟨⟨(R u65 Z118 65),Z1305,Z2411,Z3710⟩,⟨Z489,(R u32 Z1558 32),(R u36 Z2650 36),Z3908⟩,⟨(R Z718 u80 80),(R u101 Z1896 101),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4047 u60 60)⟩,⟨(R (R Z1039 u92 92) u116 116),(R (R Z2193 u44 44) u59 59),Z3328,Z4158⟩⟩,⟨⟨Z179,(R (R Z1363 u28 28) u59 59),Z2435,Z3759⟩,⟨Z512,(R u37 (R u1 Z1672 1) 37),(R u120 Z2792 120),Z3931⟩,⟨(R u32 (R u16 Z793 16) 32),(R u37 Z1972 37),Z3158,Z4083⟩,⟨(R u85 Z1104 85),Z2256,Z3443,(R u85 Z1104 85)⟩⟩,⟨⟨(R u16 Z370 16),(R u85 Z1478 85),Z2511,Z3800⟩,⟨Z546,Z1756,(R u120 Z2839 120),(R Z3958 u60 60)⟩,⟨Z921,Z2046,(R (R Z3236 u59 59) u64 64),Z4118⟩,⟨(R u85 Z1157 85),Z2325,Z3550,(R u85 Z1157 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
