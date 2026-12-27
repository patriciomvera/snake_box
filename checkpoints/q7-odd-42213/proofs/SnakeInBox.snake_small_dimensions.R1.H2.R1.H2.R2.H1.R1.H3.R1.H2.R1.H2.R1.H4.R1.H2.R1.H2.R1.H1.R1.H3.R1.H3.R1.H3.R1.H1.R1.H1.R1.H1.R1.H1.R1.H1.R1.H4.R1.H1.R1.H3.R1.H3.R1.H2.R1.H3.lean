import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (lf 57349) (lf 33538661720085) (lf 1826911) (lf 139648446742556)) (node (lf 360314359609671688) (lf 8523341879) (lf 62129454243941) (lf 125356540198966)) (node (lf 119859250954395) (lf 647235) (lf 811091) (lf 16107044971)) (node (lf 876603) (lf 8855446076609906966672) (lf 3309873) (lf 876603))) (node (node (lf 873787397950718084) (lf 12282290327) (lf 8523604047) (lf 14362632278)) (node (lf 46732801122323) (lf 141300197744801) (lf 7584194637) (lf 139650862661696)) (node (lf 123156108116112) (lf 6241787981) (lf 8255283261) (lf 123156108116112)) (node (lf 11879686309) (lf 14765695124) (lf 3244363) (lf 11879686309))) (node (node (lf 1105927) (lf 35738221977645) (lf 1153045214564941984) (lf 12215189558)) (node (lf 117110136283269) (lf 55531042086981) (lf 69826438291535) (lf 17046683715)) (node (lf 99517145063557) (lf 6375989319) (lf 141303419248833) (lf 99517145063557)) (node (lf 4058562945784431820814) (lf 6376087635) (lf 3285391) (lf 4058562945784431820814))) (node (node (lf 1140924421) (lf 864795044787617948) (lf 15839568068) (lf 13087703092)) (node (lf 100065692762246) (lf 14430101703) (lf 62129856946225) (lf 139652339056726)) (node (lf 100616656707719) (lf 62128917192781) (lf 3277077) (lf 100616656707719)) (node (lf 106114751783057) (lf 6510321741) (lf 139647641436176) (lf 106114751783057)))) (node (node (node (lf 548871) (lf 32988905898004) (lf 53332690001999) (lf 12080930868)) (node (lf 1543675923) (lf 140200686117051) (lf 1621357445551800420) (lf 131953610063926)) (node (lf 6936696433977169445004) (lf 1695949) (lf 2089191) (lf 139654083887216)) (node (lf 1532077) (lf 6107619411) (lf 3350935) (lf 1532077))) (node (node (lf 4630585349) (lf 4094124083) (lf 140202833862871) (lf 15302156388)) (node (lf 3556941829) (lf 1153027620231151776) (lf 110016382146554406048989228) (lf 14362894422)) (node (lf 417827) (lf 7315628109) (lf 8188035132) (lf 417827)) (node (lf 11611185293) (lf 1761367) (lf 3178833) (lf 11611185293))) (node (node (lf 2617434119) (lf 33538661785629) (lf 6913040483) (lf 14228455508)) (node (lf 188435) (lf 11953940565910645915652) (lf 110621361574202983892762670) (lf 125358553464916)) (node (lf 125906229436549) (lf 7449731087) (lf 3162371) (lf 125906229436549)) (node (lf 16040452263) (lf 14832853147) (lf 3219847) (lf 16040452263))) (node (node (lf 11342520453) (lf 69823350956091) (lf 129757741613220) (lf 125356405981236)) (node (lf 1476558856) (lf 14430036103) (lf 508967238012370992) (lf 15772418144)) (node (lf 8486322024707295297670) (lf 12396716465226540220432) (lf 3227941) (lf 8486322024707295297670)) (node (lf 106114751766673) (lf 6241820701) (lf 98966515908636) (lf 106114751766673)))) (node (node (node (lf 1204357) (lf 12148048020) (lf 6510338127) (lf 12886237248)) (node (lf 10134659219) (lf 1144019321196298414) (lf 876643) (lf 116561118134336)) (node (lf 6375858199) (lf 1695939) (lf 1892535) (lf 6375858199)) (node (lf 1053944579064430754) (lf 51132995625029) (lf 3293509) (lf 1053944579064430754))) (node (node (lf 10000343173) (lf 12685107355) (lf 53332622934096) (lf 1925155)) (node (lf 46732801122309) (lf 1597507) (lf 1080994218401956012) (lf 15302418532)) (node (lf 1351717) (lf 14832738501) (lf 69827176546398) (lf 1351717)) (node (lf 3288719399) (lf 47834259308566) (lf 3277149) (lf 3288719399))) (node (node (lf 11208302727) (lf 95507501207548606221221916) (lf 59930430971973) (lf 15436415078)) (node (lf 450583) (lf 15369674949) (lf 140203907735759) (lf 131955623329876)) (node (lf 1368103) (lf 14966972615) (lf 3252619) (lf 1368103)) (node (lf 62126769446959) (lf 53332555817045) (lf 100065222246416) (lf 62126769446959))) (node (node (lf 42333143932933) (lf 4362592303) (lf 57731273252903) (lf 131953475846196)) (node (lf 180232) (lf 13960265924) (lf 1153054011731837104) (lf 15301697636)) (node (lf 96768366002340) (lf 123709085573265) (lf 3227943) (lf 96768366002340)) (node (lf 3691421747) (lf 123709890977949) (lf 13087506460) (lf 3691421747)))) (node (node (node (lf 1335431) (lf 34088551858198) (lf 8523604059) (lf 1597603)) (node (lf 1220629) (lf 35738289143856) (lf 1941613) (lf 126456722931776)) (node (lf 123705863938193) (lf 1925339) (lf 1007675) (lf 123705863938193)) (node (lf 7315267629) (lf 46734747664404) (lf 3293511) (lf 7315267629))) (node (node (lf 13221601413) (lf 4362575931) (lf 123710025212065) (lf 16107462768)) (node (lf 117110136283283) (lf 811075) (lf 62129856897103) (lf 1925187)) (node (lf 10773348923200854310916) (lf 1695823) (lf 1153061708313116862) (lf 10773348923200854310916)) (node (lf 3154436111) (lf 1794139) (lf 3178861) (lf 3154436111))) (node (node (lf 13355901063) (lf 106115557138605) (lf 486445941139456036) (lf 17047027838)) (node (lf 5838921751) (lf 56630687948871) (lf 9372026984762365821102) (lf 126458199326806)) (node (lf 10847144907794593103878) (lf 8781650092566125265038) (lf 3350935) (lf 10847144907794593103878)) (node (lf 11216124835161333678124) (lf 6241869853) (lf 117657408552976) (lf 11216124835161333678124))) (node (node (lf 113811198713999) (lf 69823216705591) (lf 495453140528414790) (lf 13087719478)) (node (lf 10404369013426366930962) (lf 13960265864) (lf 1153054011597390000) (lf 15435915366)) (node (lf 96768365985928) (lf 16175079633) (lf 3244331) (lf 96768365985928)) (node (lf 3691405331) (lf 123709890863261) (lf 125354795368476) (lf 3691405331))))) (node (node (node (node (lf 155653) (lf 32988906012708) (lf 53332690034775) (lf 1376291)) (node (lf 7674566190327676371080) (lf 8523341871) (lf 7047274597) (lf 126456051843126)) (node (lf 119859250946194) (lf 745539) (lf 811059) (lf 16108052592)) (node (lf 10994736881380318609442) (lf 5839167571) (lf 3227955) (lf 10994736881380318609442))) (node (node (lf 1089541) (lf 104465886920854) (lf 123710025195735) (lf 15033172003)) (node (lf 1946329093) (lf 106115557105825) (lf 7584194605) (lf 14227767363)) (node (lf 1335331) (lf 7315529805) (lf 7315628093) (lf 1335331)) (node (lf 11879686285) (lf 14295793812) (lf 3260747) (lf 11879686285))) (node (node (lf 1543577607) (lf 4362575925) (lf 9445746397716005126304) (lf 12886278208)) (node (lf 810733704834072708) (lf 55531042021381) (lf 69826438291503) (lf 17047249022)) (node (lf 125906229469349) (lf 7449731143) (lf 141304291786976) (lf 125906229469349)) (node (lf 11879702695) (lf 8255168603) (lf 3342703) (lf 11879702695))) (node (node (lf 1188959098322862084) (lf 1564735) (lf 15839568036) (lf 116560312827956)) (node (lf 117657878806662) (lf 15503843527) (lf 62129722695761) (lf 125359358771296)) (node (lf 127005875314855) (lf 53331750395921) (lf 3293467) (lf 127005875314855)) (node (lf 132504104607919) (lf 53332555702301) (lf 10469269532) (lf 132504104607919)))) (node (node (node (lf 548883) (lf 103366241058964) (lf 69825498701911) (lf 12214255651)) (node (lf 3422724115) (lf 106115691372719) (lf 1925227) (lf 139650191573046)) (node (lf 8117414157133615939732) (lf 1679555) (lf 2089175) (lf 8117414157133615939732)) (node (lf 1925295) (lf 5839151123) (lf 3178821) (lf 1925295))) (node (node (lf 2483200005) (lf 8254890043) (lf 140202833862863) (lf 15435874339)) (node (lf 5704425477) (lf 9445602264933595480224) (lf 132507057823949) (lf 15033172035)) (node (lf 811043) (lf 3984911095072614285324) (lf 7248511036) (lf 811043)) (node (lf 15906218149) (lf 52232641372183) (lf 3293521) (lf 15906218149))) (node (node (lf 4764917767) (lf 4094074925) (lf 1876069) (lf 14362673238)) (node (lf 3691175955) (lf 14295867589) (lf 140203907735783) (lf 126458065109076)) (node (lf 6641602578041397330052) (lf 4058707078566841466894) (lf 3187075) (lf 6641602578041397330052)) (node (lf 16040583343) (lf 14967070875) (lf 10939924496) (lf 16040583343))) (node (node (lf 11342585993) (lf 35738356211759) (lf 1892455) (lf 126455917625396)) (node (lf 1476558856) (lf 15503777927) (lf 508966138500743216) (lf 131956428636256)) (node (lf 97318121824421) (lf 15101206735) (lf 3309861) (lf 97318121824421)) (node (lf 132504104607917) (lf 6241755165) (lf 100066027552796) (lf 132504104607917)))) (node (node (node (lf 1335429) (lf 103366241058964) (lf 8523620447) (lf 548899)) (node (lf 10403094675) (lf 1581121) (lf 1007723) (lf 117660629778496)) (node (lf 34086605471758) (lf 1794255) (lf 1761463) (lf 34086605471758)) (node (lf 1417261) (lf 51132995510293) (lf 3342661) (lf 1417261))) (node (node (lf 11074084997) (lf 12819325083) (lf 6510329948) (lf 1335403)) (node (lf 83418980840616371454885892) (lf 565315) (lf 1067481769849749676) (lf 15435874371)) (node (lf 55528894341157) (lf 15906480325) (lf 69827176546366) (lf 55528894341157)) (node (lf 4228259887) (lf 51682885550102) (lf 3318163) (lf 4228259887))) (node (node (lf 13355786375) (lf 106115557187765) (lf 57731139018789) (lf 1376363)) (node (lf 712727) (lf 14295801989) (lf 140203907735727) (lf 139652204838996)) (node (lf 56628540203047) (lf 16040714439) (lf 3260675) (lf 56628540203047)) (node (lf 35737416605713) (lf 6510321755) (lf 9664225296) (lf 35737416605713))) (node (node (lf 918828891648401540) (lf 69823350956079) (lf 61029808365607) (lf 139650057355316)) (node (lf 163848) (lf 114362498449544) (lf 1085498367919390896) (lf 15772450916)) (node (lf 792726454291169416) (lf 15101206733) (lf 3309863) (lf 792726454291169416)) (node (lf 3959857203) (lf 121510733455517) (lf 116558702215196) (lf 3959857203)))) (node (node (node (lf 1597575) (lf 30239925518358) (lf 69825364418639) (lf 14227767331)) (node (lf 1946329107) (lf 4362584112) (lf 7584194661) (lf 12885778496)) (node (lf 123708011454621) (lf 1053962173398220994) (lf 8523833435) (lf 123708011454621)) (node (lf 4094009381) (lf 50583239688212) (lf 3342663) (lf 4094009381))) (node (node (lf 11074183301) (lf 33539064504349) (lf 123709890896033) (lf 17046683683)) (node (lf 99516339626117) (lf 1614019) (lf 62129856897071) (lf 1597547)) (node (lf 99517413531813) (lf 5436465223) (lf 141304358904033) (lf 99517413531813)) (node (lf 7449468967) (lf 6376104027) (lf 3309933) (lf 7449468967))) (node (node (lf 13356032135) (lf 106115557138589) (lf 468429893160960036) (lf 100067638165556)) (node (lf 47832446984211) (lf 56630687883271) (lf 9372022478413690945710) (lf 14362173526)) (node (lf 100617059377319) (lf 1712209) (lf 3178761) (lf 100617059377319)) (node (lf 11216124826914795126800) (lf 53332555767885) (lf 125353990062096) (lf 11216124826914795126800))) (node (node (lf 26939175854089) (lf 8523341883) (lf 495453140528414758) (lf 116560447045686)) (node (lf 120407060603027) (lf 13960249480) (lf 1007715) (lf 15772467302)) (node (lf 483373) (lf 15101206673) (lf 3309867) (lf 483373)) (node (lf 92484965266054652776169490) (lf 121510330736797) (lf 126454307012636) (lf 92484965266054652776169490))))) (node (node (node (node (lf 286725) (lf 32988906012692) (lf 69825498701915) (lf 1376419)) (node (lf 7674638256168252850312) (lf 96114251527134608856891438) (lf 7584161895) (lf 12214689846)) (node (lf 1286173) (lf 876635) (lf 679987) (lf 17046683755)) (node (lf 1433773) (lf 6107603027) (lf 3178813) (lf 1433773))) (node (node (lf 1409359877) (lf 1531963) (lf 140202833862875) (lf 15033720928)) (node (lf 3557007381) (lf 869299194305052832) (lf 7315693645) (lf 14228676692)) (node (lf 303139) (lf 6241755205) (lf 8188166236) (lf 303139)) (node (lf 15906250925) (lf 120960574849172) (lf 3293515) (lf 15906250925))) (node (node (lf 2617319431) (lf 4362575917) (lf 1153045214564843680) (lf 1376323)) (node (lf 954848892909928580) (lf 11953868503918561476612) (lf 110620845065368920025317422) (lf 117661971955796)) (node (lf 125905424130181) (lf 5302181903) (lf 141304291786944) (lf 125905424130181)) (node (lf 12819243183) (lf 4501428942933745877018) (lf 3252619) (lf 12819243183))) (node (node (lf 9731907719) (lf 35738356244535) (lf 129757741613220) (lf 117659824472116)) (node (lf 117659959222418) (lf 13893165191) (lf 508967238281003088) (lf 126458870415456)) (node (lf 127004935774343) (lf 62127843418129) (lf 3178789) (lf 127004935774343)) (node (lf 106114751766697) (lf 6510321693) (lf 10940022812) (lf 106114751766697)))) (node (node (node (lf 9518817198302440767492) (lf 12617949348) (lf 6510338135) (lf 12215148598)) (node (lf 5570207763) (lf 140200686117047) (lf 893035) (lf 12885450816)) (node (lf 8117414155484147122316) (lf 1794253) (lf 2089143) (lf 8117414155484147122316)) (node (lf 1532067) (lf 102157552558725185994768402) (lf 3195205) (lf 1532067))) (node (node (lf 4630683653) (lf 4228341811) (lf 1144036915530088654) (lf 15436374118)) (node (lf 5704687637) (lf 1153027620231053472) (lf 132507057823917) (lf 15033983072)) (node (lf 1351843) (lf 14832771277) (lf 2089087) (lf 1351843)) (node (lf 15906349229) (lf 51682885648454) (lf 3277139) (lf 15906349229))) (node (node (lf 4765048839) (lf 4094074909) (lf 59930162520101) (lf 15033761888)) (node (lf 5838659603) (lf 15369609413) (lf 132507192058063) (lf 14227955796)) (node (lf 8412490009117514285188) (lf 14966989007) (lf 3195139) (lf 8412490009117514285188)) (node (lf 1450033) (lf 122060556427418) (lf 11275468816) (lf 1450033))) (node (node (lf 756683911430455428) (lf 4362592311) (lf 61029942616135) (lf 12080472116)) (node (lf 180244) (lf 8486466157489704943750) (lf 132507057660081) (lf 139653010145376)) (node (lf 97318121808009) (lf 16174948559) (lf 3326245) (lf 97318121808009)) (node (lf 106114751733905) (lf 105180088500219139439820828) (lf 105563585773596) (lf 106114751733905)))) (node (node (node (lf 1597573) (lf 1499191) (lf 69825364451415) (lf 1597475)) (node (lf 10403111059) (lf 35738289143856) (lf 1941739) (lf 123158187999296)) (node (lf 51681207435278) (lf 1925327) (lf 1040507) (lf 51681207435278)) (node (lf 3288703013) (lf 50583239802948) (lf 3211591) (lf 3288703013))) (node (node (lf 13221568645) (lf 1548349) (lf 6510329936) (lf 1925283)) (node (lf 99516339626131) (lf 581699) (lf 1957999) (lf 15436636262)) (node (lf 55528894275589) (lf 13758931085) (lf 69827176415294) (lf 55528894275589)) (node (lf 7449485359) (lf 14967038103) (lf 3211625) (lf 7449485359))) (node (node (lf 10134610055) (lf 106115557187741) (lf 59930162274341) (lf 1925288)) (node (lf 3691175943) (lf 8412670172895966150788) (lf 132507191861423) (lf 123159664394326)) (node (lf 56628540137479) (lf 16040845519) (lf 3293443) (lf 56628540137479)) (node (lf 62126769446957) (lf 53332555816989) (lf 13087408144) (lf 62126769446957))) (node (node (lf 918828892453707908) (lf 8523358271) (lf 56631493189671) (lf 105565330604086)) (node (lf 1269787) (lf 114362498449544) (lf 9445818464107209818288) (lf 131956697071716)) (node (lf 92919873962120) (lf 16174948557) (lf 3162411) (lf 92919873962120)) (node (lf 3557187603) (lf 123709890928845) (lf 117658213859356) (lf 3557187603)))) (node (node (node (lf 1335443) (lf 34088551759894) (lf 6376054863) (lf 14228414548)) (node (lf 3556941843) (lf 4362567728) (lf 62129722662989) (lf 15772155968)) (node (lf 123708011454609) (lf 1679437) (lf 8523833403) (lf 123708011454609)) (node (lf 7315234853) (lf 121510330671253) (lf 3162443) (lf 7315234853))) (node (node (lf 13221666949) (lf 4094124085) (lf 1153045214564942032) (lf 17046986878)) (node (lf 117108525670533) (lf 1630403) (lf 69826572574799) (lf 16107044931)) (node (lf 95119098552453) (lf 6376005711) (lf 141304358904001) (lf 95119098552453)) (node (lf 4228243471) (lf 6241869907) (lf 3342701) (lf 4228243471))) (node (node (lf 1122313) (lf 106115557073053) (lf 486444291670442020) (lf 105565196386356)) (node (lf 5838921751) (lf 12027664488512300269574) (lf 1974385) (lf 15772336214)) (node (lf 96218610196615) (lf 62128917192783) (lf 3227913) (lf 96218610196615)) (node (lf 106114751783081) (lf 6510321749) (lf 15771762704) (lf 106114751783081))) (node (node (lf 44531361898505) (lf 4228309039) (lf 468430992672604198) (lf 117659958689846)) (node (lf 102265051635858) (lf 745549) (lf 1007699) (lf 131956831289446)) (node (lf 483375) (lf 16174948497) (lf 3326251) (lf 483375)) (node (lf 1482805) (lf 1008927827197264028) (lf 10469859356) (lf 1482805))))) (node (node (node (node (lf 548869) (lf 29140413874196) (lf 6510338139) (lf 12080021539)) (node (lf 1204243) (lf 106115691405495) (lf 7584161893) (lf 15772074038)) (node (lf 51131384569877) (lf 12175328519692063703106) (lf 67076786634802) (lf 17047576702)) (node (lf 1417379) (lf 5704933395) (lf 3211583) (lf 1417379))) (node (node (lf 2483101701) (lf 4228358203) (lf 123710025162959) (lf 15301640227)) (node (lf 5704491029) (lf 1153027620231151792) (lf 7315693613) (lf 14362001475)) (node (lf 319523) (lf 7315497029) (lf 8188166204) (lf 319523)) (node (lf 12684992677) (lf 120960574849172) (lf 3342667) (lf 12684992677))) (node (node (lf 4764803079) (lf 4362575901) (lf 1153045214430625952) (lf 1597608)) (node (lf 1237015) (lf 11953940561512599404548) (lf 110621361578709332567638062) (lf 123159530176596)) (node (lf 125906229502117) (lf 7449862223) (lf 141304291655872) (lf 125906229502117)) (node (lf 12819226791) (lf 14967087323) (lf 3187075) (lf 12819226791))) (node (node (lf 11342520455) (lf 4362592315) (lf 15369535652) (lf 123157382692916)) (node (lf 117659959222406) (lf 15503909063) (lf 508967238281003056) (lf 15033262176)) (node (lf 8486285992611741450374) (lf 62128917192721) (lf 3195173) (lf 8486285992611741450374)) (node (lf 132503030833321) (lf 6241820749) (lf 11275567132) (lf 132503030833321)))) (node (node (node (lf 1106053) (lf 12617949332) (lf 69825498701903) (lf 12885426211)) (node (lf 5570224147) (lf 140200686117039) (lf 909419) (lf 13087801408)) (node (lf 8117414157133615890572) (lf 1925325) (lf 1892567) (lf 8117414157133615890572)) (node (lf 1925307) (lf 1744981) (lf 3227973) (lf 1925307))) (node (node (lf 4630814725) (lf 8254906427) (lf 1843297) (lf 876579)) (node (lf 46732801187861) (lf 1153027620096835744) (lf 130307497500845) (lf 15301640259)) (node (lf 1368227) (lf 15906513101) (lf 69826438225983) (lf 1368227)) (node (lf 1433647) (lf 51682885648406) (lf 3178845) (lf 1433647))) (node (node (lf 10134560903) (lf 4094009373) (lf 55531981545509) (lf 15302197348)) (node (lf 188423) (lf 13758931077) (lf 132507192058031) (lf 15772319828)) (node (lf 8412526040113556504708) (lf 16040730831) (lf 3227907) (lf 8412526040113556504708)) (node (lf 35737416622097) (lf 1810525) (lf 98965710602256) (lf 35737416622097))) (node (node (lf 42333143965709) (lf 69823350956087) (lf 61029942616103) (lf 15772057652)) (node (lf 1476558856) (lf 14027382921) (lf 1153054011731837136) (lf 126459138850916)) (node (lf 792726454291169416) (lf 132506252353743) (lf 3211559) (lf 792726454291169416)) (node (lf 132504104607913) (lf 123709890978005) (lf 10469531676) (lf 132504104607913)))) (node (node (node (lf 1204359) (lf 34088551858214) (lf 6376087639) (lf 1335363)) (node (lf 84672462880915) (lf 4362584124) (lf 1958123) (lf 125357211287616)) (node (lf 106113677893777) (lf 1794243) (lf 1007707) (lf 106113677893777)) (node (lf 4094042157) (lf 50583239802900) (lf 3227975) (lf 4094042157))) (node (node (lf 11074117765) (lf 35738222026805) (lf 6510313552) (lf 16107044899)) (node (lf 117108525670547) (lf 680003) (lf 69826572574823) (lf 876611)) (node (lf 10773132750418740527108) (lf 15906611405) (lf 69826371108926) (lf 10773132750418740527108)) (node (lf 4228243495) (lf 122060220711062) (lf 3228009) (lf 4228243495))) (node (node (lf 11208417415) (lf 103916399665309) (lf 486445941139456068) (lf 16107503728)) (node (lf 5838659591) (lf 1630279) (lf 140203773255855) (lf 125358687682646)) (node (lf 10846928735012479320070) (lf 14966972559) (lf 3326211) (lf 10846928735012479320070)) (node (lf 62126769446929) (lf 6241869909) (lf 116557896908816) (lf 62126769446929))) (node (node (lf 9961593105863934074886) (lf 4228341815) (lf 61029808136231) (lf 12214362166)) (node (lf 6107144219) (lf 13289160840) (lf 1153054011731607728) (lf 139653278580836)) (node (lf 96768366002312) (lf 132506252353741) (lf 3195179) (lf 96768366002312)) (node (lf 3959873587) (lf 123709890928797) (lf 123155772080156) (lf 3959873587)))) (node (node (node (lf 1597587) (lf 105015642742935) (lf 8523604055) (lf 14362001443)) (node (lf 5704425491) (lf 106115691323553) (lf 62129722662957) (lf 131954281152576)) (node (lf 105563922071696) (lf 5436448837) (lf 8255283293) (lf 105563922071696)) (node (lf 7315365933) (lf 14765695172) (lf 3195211) (lf 7315365933))) (node (node (lf 13221798021) (lf 4094124061) (lf 1013431976714698912) (lf 12080971828)) (node (lf 117110136348821) (lf 1613893) (lf 69826572574767) (lf 16107724912)) (node (lf 125905692598437) (lf 7449747535) (lf 141304358772929) (lf 125905692598437)) (node (lf 7449600047) (lf 8255152219) (lf 3211631) (lf 7449600047))) (node (node (lf 1140924423) (lf 103915996946589) (lf 486445941139210276) (lf 12080144436)) (node (lf 47832446984199) (lf 12027736546106338197510) (lf 62129856946257) (lf 131955757547606)) (node (lf 127005338443943) (lf 53331750412305) (lf 3211535) (lf 127005338443943)) (node (lf 132503030849705) (lf 53332555767837) (lf 131951059927056) (lf 132503030849705))) (node (node (lf 44533509398537) (lf 69823216672815) (lf 130857387475110) (lf 123157516910646)) (node (lf 119857237680274) (lf 876621) (lf 1007667) (lf 139653412798566)) (node (lf 876591) (lf 132506252353681) (lf 3211569) (lf 876591)) (node (lf 33538661834789) (lf 995415378645057692) (lf 131951865233436) (lf 33538661834789))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeb2385c26d052d 0x1a22386c2d90812 0x14d2387c683090a 0x1c4e14087118a2a) (w 0x42238ac383075d 0xe5238bc1a70352 0x64238cc52509fa 0x14d2144c289051e)) (q (w 0x14fc223471b89fa 0x1ce19a80728e3b 0x81219ac40d0765 0x1c860f8871f815a) (w 0x1c4a391c25b041d 0xf8421947258826 0x152c2b281388e4f 0x3b2394c00d0a92))) (q (q (w 0x13fc10c472b81b2 0x1cbe28283ae8e5b 0x374398c1f10431 0x1cd61c183968e67) (w 0xec239bc5150a51 0x107c1d7473981ba 0xeda39dc38301ba 0xe8a39ec42705c2)) (q (w 0xcd239fc0c105a6 0x112423c433581a6 0x1d0e2e4859e8e83 0xeb23a2c3790879) (w 0x121427447478706 0x1d2e28a85308e93 0xeb43a6c4fd0a61 0x1d46165839e8e9f)))) (q (q (q (w 0x14ca3a9c3830731 0x1bcc0c847558a2a 0x1d5e096813b0286 0x14d23acc2e9076d) (w 0x1d7628a875b84de 0x1b8a3afc4290eb1 0x7940c847618906 0x1d960f882068ec7)) (q (w 0x6e60de81b9042d 0xaba0dec2cb074d 0x98c14d476783de 0x15ec2d985a48ed3) (w 0x83a3b5c183060e 0xd243a7476d8172 0x7bc1534349868a 0x60c2ac857c8e9f))) (q (q (w 0x1dbe25b85368afb 0x88a3b8c1a10321 0x4bc0ba477382b6 0x108c3ac4775825a) (w 0x1dde28d85348eb3 0x60a3bcc5050731 0x5940bb457b8af6 0x1df61a984da8ef7)) (q (w 0x83a3bfc54109ed 0x1c6c1d74781817e 0x1e0e0f781768e37 0xbea3c2c49b0a55) (w 0x119a3c3c35b00ba 0x10341d6478985a2 0xc1c3a185be8f17 0xa6a3a1c4c50b7f))))) (q (q (q (q (w 0x17142a7478d84ea 0x1e4600685790f1f 0x118423381ab0961 0x343c785a08f27) (w 0x7c4101478f860e 0x1e5e2e285a08f2b 0xeb23ccc4fb08b1 0x9bc14d479b8816)) (q (w 0x155e2ac85568f3b 0x15661ca850108ad 0x83a3cfc2bf08c1 0x145429247a1816a) (w 0x1e9614382a88f47 0x1e9e340849b0d11 0x12cc27b81a509dd 0x3641d941a589de))) (q (q (w 0x1eae1b384348f53 0x14923d6c0a70bd1 0x323d7c4630932 0xe5a2a7c5510a9e) (w 0x12ca2a8c2070a0a 0xcbe27884f7065e 0x14a23d8c2350a51 0xc9c29247b38486)) (q (w 0x1ede05687648f6b 0x8323c8c7910305 0x13fc1024147828e 0x1ece3d98243015a) (w 0x14922bcc5790305 0x115a3dcc39709fa 0x168418347bb89f6 0x1ef612981908b43)))) (q (q (q (w 0x97e12f82570321 0xe543dfc4fd0a51 0x1f0e06880ec8f83 0x83a3e2c779040d) (w 0x2b410347c7834e 0x1eb605687ac8f93 0xe623adc4ff0eb5 0x34410e47cb857e)) (q (w 0x1f3e27f85348f9b 0x15262a585490019 0xe5a2a5c2810f99 0xf7c21947cd87be) (w 0x49409487c88fa3 0x1f56068821a8fa7 0x17aa3ebc09901d9 0x7c410d47d987be))) (q (q (w 0x1f7620686e08fb7 0x1f7e1d885050435 0x3ca3f0c49b0a49 0x13fc29447e38152) (w 0x19623f3c2050fcb 0x149a3f4c64b0816 0x1ef23f5c4a30496 0x104c21947bd84b2)) (q (w 0x119c19984628fdb 0x1fc615f83a68fdf 0xa723f9c2430539 0x9d429a47f5848e) (w 0xfa429447f7883e 0xec428084788ff3 0xaa40f087bc8ff7 0xfa439a41e1855a)))))) (q (q (q (q (q (w 0x7a414447fd814e 0x14c20f4c2a9055e 0xfa41cb47ff896e 0x4400780e29003) (w 0x95412e819081c7 0x201615f84689007 0x1632403c44908f5 0x14543fc458d8b92)) (q (w 0x202608d82ae8ff3 0x1daa405c1310415 0x11f2406c4c10986 0x107c389480f8a02) (w 0x204e0f182ac9023 0xab4157828b1005 0x64440187a4902b 0x1e9640a81eb03c6))) (q (q (w 0x110240bc373088d 0x149a40cc42307e2 0xf3c1d3481b8936 0xa2c0f58190903b) (w 0x207e15482af050e 0xbca407c80f0761 0xcc1054821857e 0x107c38848238062)) (q (w 0x209e04c820a904b 0x1c520e2c1c50ee1 0xde427b4771883e 0x155e2ab800c9053) (w 0xeda415c423076d 0x78c3de482d8852 0xab414587bc905f 0x5241084831855e)))) (q (q (q (w 0x1f1e3e382108293 0x20ce0a882630445 0x202a41ac4b709cd 0x112423e480b846a) (w 0x1fde28a87f6906f 0x8441d182d10299 0x20ee1bc82f89073 0x396073801701c9)) (q (w 0x20ea073c0af1001 0x91c2f5483d85d6 0xc1c3cb858e907f 0x126c2508797858e) (w 0x20c4417881e9083 0x9640f582ae903f 0x20c640085fe905f 0x136a01cc03900e5))) (q (q (w 0xaf41764073892e 0xb5615d82d485db 0x59a0b4c12f02d1 0x125c26c4167825e) (w 0x12c624a84b089b3 0x532259c4950965 0x4b40a5414d825a 0x53e096814e8297)) (q (w 0x71226dc4970ef9 0x123425441c5825a 0x55e09381568953 0x7ea0acc12702b1) (w 0xacc16441fb8252 0xe3615b838c8593 0xb72163c2b3058d 0xad416f42dd856a))))) (q (q (q (q (w 0x4de092813685bf 0xb12263c48f098d 0x123c26442c58566 0x131624784c48993) (w 0x1dea09cc1250271 0x106c1a4477b80ce 0x1df624688408693 0x1ca2406c48f1019)) (q (w 0x15540064729824a 0x15362a6800c8aab 0x60a006c5530019 0x15dc0c145538aea) (w 0x7ee2c181fa8307 0xc1a2bac59d060d 0x168c18345778b3e 0x16762d283068b07))) (q (q (w 0xe32183c5a7060d 0x171c2a9438d8b5a 0x15d62e385748aa7 0x15322b3c5c90acd) (w 0x17240c1454d8b92 0x15de2e485768307 0x15a22aec5c50ab9 0x17142b845698b8a)) (q (w 0x163e2e2858e8ae3 0x16da2cbc5c50b2d 0x17140fd459f8b8a 0x362e0800c83f7) (w 0x158a2c1c5c10b05 0x16cc2c845638b66 0x16662d985988b23 0x15522d1c5b30b55)))) (q (q (q (w 0x16cc2ce45558b66 0x15b62c4856c8b3b 0x82188c3110041 0x185401042bb8576) (w 0x169635d80208b13 0x82158c2b10041 0xc2c01042bd857a 0xc5e18b80208617)) (q (w 0x822d3c6470041 0x1a9401045ab8d62 0x16ce34780208b5b 0x822dbc6c30041) (w 0x1aa401045c18d7e 0x171e33c80208b8b 0x822e4c6b50041 0x198401046158d5a))) (q (q (w 0x17562ea80208c8f 0xc6a010c5f10041 0x186418d401f803e 0x5600a831a8be3) (w 0x17c200dc01b0635 0x48c2c4431b8c6a 0x169631985a48b13 0x169a158c6170561)) (q (w 0x18a42d545a78c0a 0x16b630e85ac8b57 0x16da2d9c6110b65 0x18e42e045b78c7a) (w 0x171631085c48b83 0x17222e3c60d0b8d 0x189430a45c98c5a 0x185630486468be3))))))) (q (q (q (q (q (q (w 0x822e5c5cb0ba9 0xacc3be40218bca 0x186628182068bab 0x11a6295849908d1) (w 0x18d61bc82d105f5 0x191e13680dd0431 0x1986212842b0035 0x84233cc1f10409)) (q (w 0x9d414b468f8286 0x664193876a8d4b 0x1aa622c845b091a 0x1ab620e84170b39) (w 0x1ac633884b70cd5 0x1ad613a826d0d15 0x84235dc1f10c8d 0x121c38446bf8282))) (q (q (w 0x121c34446c38dee 0x121c37e477d8d02 0x91c2f448418906 0xdbc21e48438486) (w 0x91c38548458856 0x212601d820c908f 0x1492425c58b0589 0x1e3a426c45909f6)) (q (w 0xe6a3c7c387070a 0x812427c3df014e 0x32c2a748518ef2 0x215613182a490a7) (w 0xc1a3bbc4050eed 0x16b242bc35d06c2 0x101c2194859816a 0x1e460fb879090b7)))) (q (q (q (w 0x2176246848f09cd 0x34442fc0a701d9 0x218e193839a90c3 0x32c432c1f90431) (w 0x21a604c839890cf 0x10ca435c347060d 0x216a436c3d1080a 0x324076486f87a2)) (q (w 0x862439c09f10e3 0x342b048758a0a 0x2e406082b0801b 0x21de05f83a08ac3) (w 0x11e243cc09b0aa9 0x13fc10b487b896e 0x5400d85b690fb 0xd8421b487f8e0e))) (q (q (w 0x220e13d85349103 0x189a1c8c3910a0d 0x2216092812b08b2 0x862429c0d510a5) (w 0x126c22b488781a2 0xacc15c86af1113 0x22361ee84369117 0x223e24684930a4d)) (q (w 0x942448c5151035 0xf7442642518b0a 0x15d412845858936 0x225624985249127) (w 0x14a244bc1f70a0d 0x226e11f88998a32 0x22760d981b50a65 0x227e15b82b30729))))) (q (q (q (q (w 0x22860d981b50a6d 0x6cc0d8887d1139 0xda42ba85a890fb 0xb142ab85928b53) (w 0x15e2451c2b3005a 0x11f2116c22d03f6 0x6c410e48a58a06 0x123444a48a78366)) (q (w 0x22a60cb852a912b 0x2ca455c2391131 0x12c23e400d801a 0x6d40d888068167) (w 0x22be2248458915b 0xe5c1cd82c10f1d 0xd1c23c48b1913e 0x12405948b38682))) (q (q (w 0x2ce06880f08093 0x14c245ac44908ad 0x14d245bc493091e 0x228a45cc2690a3a) (w 0xca422b48bb8726 0x22fe2248048917b 0x14c2460c37d05e9 0x230e2078435067e)) (q (w 0x231625381970a4d 0x141a463c269052d 0x149a226c51f089a 0xfc15d451f8f76) (w 0x8e413382969193 0x129c3cc88c49197 0x27c0478396918b 0x7c00d85aa919b)))) (q (q (q (w 0x66445448cf802a 0x234620987109153 0xe92469c4010e21 0x4b446448d5817e) (w 0x31c20083b69193 0x2366138829a91af 0x236e246849108ad 0xaf246ec51d0a65)) (q (w 0xc8c38c48df803e 0x16ec25448e1863e 0x170c26248e38b3a 0x239e1ad82f891cb) (w 0xa6a463c239118d 0x6c2e248e984e6 0x23ae36e801f002a 0x20e2476c2350e6d))) (q (q (w 0x20e639f80b90f8e 0x1daa477c2cb05e5 0xe141ca48b99172 0x1de2af807691e3) (w 0x1e022afc75b0431 0x1294292475b84b6 0x23d617382f891e7 0x21fa47bc33d0865)) (q (w 0x13aa43fc707003e 0xf7421948f98936 0x23f61b1843691f7 0x64247fc3e50865) (w 0x832480c1eb03c6 0x126c2ac4903825a 0x304010455987ba 0x96c1054905817e)))))) (q (q (q (q (q (w 0xb8417488de920f 0x7c00d85c091bf 0x2e415e49098e06 0x243616782fa9217) (w 0xa72487c5170a49 0xb9c1db4911848a 0x2e44824913818e 0x157e137855e920b)) (q (w 0x196032837d05f1 0xd617c803505e1 0xe8a48ac2d505e1 0x212410749178172) (w 0x246602782f29093 0x83a48dc4d10349 0x136248ec0bf04be 0x15b409b44d9869e))) (q (q (w 0x23660e788d8923f 0x10da490c0a71001 0x22b414d492386b6 0x249e44f86a2924b) (w 0x24a6068826d0431 0xb72459c8b30869 0x16442dd492b809a 0xb4496c4a9058e)) (q (w 0x1c62497c397033e 0x10da38cc4a50582 0x54c10b48f791ee 0x55410d493184d6) (w 0x15e42aa88531267 0xcec23c48538af6 0x22ce4598935867e 0x10d249bc1d30539)))) (q (q (q (w 0x67409b49398822 0xb0c055839a9277 0x24fe1218526927b 0x1d2a4a0c36b0889) (w 0xd441764943896e 0x251624d851e86a3 0x195a4a3c4ab09f1 0x13aa4a4c64f090e)) (q (w 0xa24154494b86ce 0x15b442b494d905e 0xb0c09b843710de 0x25462068714929f) (w 0xbd24a9c0dd0e29 0x162c163495586b6 0x1f1c0a649578a92 0x121432b414d8422))) (q (q (w 0x10c24adc65112b3 0x12f4298495d881a 0xd261a4834a92bf 0x1dc21a5c2d1073d) (w 0x70c0b3477181a6 0xde427c41678446 0x1124240845892c3 0xf4c201843292c7)) (q (w 0x914454829c92cb 0x219c0a9879092cf 0x1cf23c8c21d0432 0xfd400d836b1232) (w 0x246617483ef073a 0xe5a4b4c3790889 0x3e21e0c3bb0782 0x74c089857b0ac6))))) (q (q (q (q (w 0x174c346829b00f6 0x184c08c811b01e2 0xad439c40f98bde 0x121c4454563856e) (w 0x2b41cc496b8d5e 0x7124b6c2b3056e 0x71615782a90466 0x150408d87670c89)) (q (w 0x17bc12d83dd0d56 0x1af44938399014e 0x197c15982b7071e 0x1454360423392da) (w 0xe824b7c4410a7e 0x1f0a4b8c39f007a 0xf7444f4973815a 0x25de05280ec92eb))) (q (q (w 0xa6a4bcc3990d45 0x104c21a497b84da 0x25fe206843292fb 0xae415b896f0a0d) (w 0xf241e5844092df 0x43c01b82129303 0x3ec12d811b0562 0xe6404c80a70bde)) (q (w 0x260e1e482b3056e 0xe824c2c5630d4d 0x262635189878ac2 0x30a4c1c3c91306) (w 0xe841cf8093007a 0x3444bb498b8792 0x46c4c7c5ef131b 0xe9a4c8c1f112de)))) (q (q (q (w 0x197a05ec0bd05a6 0xf241e589831322 0x2f415849838cee 0x1a8c4c583c901f6) (w 0x1b0207dc1fd12da 0x264628a898b8a16 0x197c1e489751311 0x3ee4c186ab01f6)) (q (w 0xae4159848708ad 0xdfe1bf84429307 0x141a4c4c49b1305 0x1ec03b49938a2a) (w 0x3c408982450306 0xa6c14b88cb114e 0x2435b86130602 0x19dc03bc0d104da))) (q (q (w 0x3ec346807b81ea 0x1a3407a807681f7 0x3d60a1820a80ef 0x5c2089c5630ced) (w 0x8ac44b43018286 0x1b0244bc2b9056e 0x17ba4cac5150852 0xdac21f4997908e)) (q (w 0xad41d84999884e 0x10ac29c499b856e 0xac24cfc4d1133b 0xdbc4d0c01f002a) (w 0x1a8c1e7889e9347 0x269e16883a2934b 0x82a4d1c3771345 0x96c08041c5838a)))))))) (q (q (q (q (q (q (q (w 0x71635c81c50462 0x1af24d4c1430c89 0x26b62a089ab9312 0x83c08d82310201) (w 0x14a20e2c9ad038a 0xf942b186a71322 0x96c2f781c50d56 0x26a4357820f046a)) (q (w 0x5c207dc67701f6 0x19140a881c583de 0x120c44588370d7a 0x1aca118c6af056a) (w 0x842118c2310a1e 0x15844bc40fb81f6 0xacc15b80fb0132 0x222e126867881f7))) (q (q (w 0x141c2b189910d4d 0x19dc0f882b70572 0x245207dc0fb0cbe 0x98c10c4915806a) (w 0x15a409c497981a2 0x29412682049323 0x19dc07d80769353 0x3ee168846480ef)) (q (w 0x221a4d7c3710889 0x90c14b49b183e2 0x3c24dac26d1367 0x1ae44d149b780fa) (w 0x1d763ae86c09347 0x110a4dcc2811361 0xb4423049bb8236 0x1a9c392898a937b)))) (q (q (q (w 0x26fe33b81138226 0x141a1e5c3cb01fd 0xae415b89c183e2 0x27161e483a09387) (w 0x1c7422083730cc1 0x31c42f49c78a7e 0x26b43a286bc9393 0xf241a586af1312)) (q (w 0x272435180ff0796 0x1aac03d868d002e 0xf2e2f78077137e 0xf2c07f87591309) (w 0x1dc4df86ab002e 0x100438940ff8cee 0xba43af83b70d82 0x10fa1e5c5630d4e))) (q (q (w 0x26e4360475986e6 0xfdc43b89c70cbe 0xbca3afc11b0d72 0x266400d8373059a) (w 0x8cc4b58395079e 0x8ce15982b70d72 0x1a8a4b4c42912d1 0x8ce08d875f0466)) (q (w 0xa043afc4b70ea9 0x1b0435e86b312d7 0x26044e385410a1e 0x1ae407282330792) (w 0xf2c02780590236 0x1aac03d868d01fe 0x1de03b8677137e 0x1ee1e783f7124d))))) (q (q (q (q (w 0x42a072c25b01e9 0x1c2a07fc11b04b6 0x17ba085c10b046a 0x264053865f01fe) (w 0x249c1cc896d079e 0x3fe35182b3056e 0xa5a119c0990ea5 0xe4136810d046a)) (q (w 0x17bc08d81190d1a 0x3440768099014e 0x1a8a086c67700ee 0x12b4233810d0f12) (w 0x436322814308c6 0x150429d875d0d19 0xf2e21f84470802 0xf2a3aec01b1345))) (q (q (w 0xb441d3498586f2 0x19dc08689849313 0x9b444b80f8821b 0x174c068870b11b2) (w 0x1a3405385ef0232 0x1adc15b80ff0732 0x1dc18182b30016 0x64207cc38f0cee)) (q (w 0x79c0ef8553044a 0x6ec09b84f30aca 0x11f424c819d096a 0x191422d845708f2) (w 0x1a9c47a86b30906 0x1ae430b82b50ac6 0xacc00386b70c26 0x1e1bc81fd0572)))) (q (q (q (w 0x19c4c380f90d45 0x1abc00383790796 0x1e3228677021a 0x1a32086c07b132d) (w 0x4c4353810d0462 0xae4159845b0ac6 0x143c35342258896 0x1acc33b85630463)) (q (w 0x19dc00382250906 0x3c402e8634844b 0x1abc06880f90d46 0x2682112c677044a) (w 0x13dc19b83550036 0xc0e1e386b909f2 0x77c0b881c70559 0x19140a187670f7a))) (q (q (w 0x89435c86170a82 0x83411a829c8d6f 0x111244bc143039a 0x1ae43ae43038606) (w 0xfbc493475d86de 0xcb43ae48f5879e 0x89444b8302924f 0x1adc34688f5124e)) (q (w 0x91c2f74303800e 0x1b0428a852900f6 0x191203dc3cf0a76 0x1adc346807b0606) (w 0x72c197407b800e 0x1d9c41782ad0f7a 0x191435c861703de 0x1ec086868d0a82)))))) (q (q (q (q (q (w 0x1e0038677044a 0x29c346810b0bdd 0xadc07c839901fe 0xe3c33b80770566) (w 0xadc434838f134a 0x24641cf407b8566 0x3e439c86a681f3 0xadc35c82b50ac2)) (q (w 0x1ec35182d1134e 0x26ac357407b8cee 0xf2a003c00700f6 0x197a03dc37707f2) (w 0x3e600386a312da 0x270c1d689950d4d 0xadc15a896f0802 0x1a3207fc3f703e2))) (q (q (w 0x19dc07c80ff136a 0x25ea07fc0070cbe 0x174c346810b83ae 0x19dc07f81190236) (w 0x46c494868c81ff 0x108c1d686a6821b 0xadc15a83cd0802 0xfdc1e5875d00ee)) (q (w 0x197c0f8810d00f6 0x3fc35e8677000e 0x10941e6407781f2 0xd341a7853880f7) (w 0x197c03b898e81f3 0x264a003c677000e 0x86203bc2b9056e 0x80a07fc1f104de)))) (q (q (q (w 0xdb427b410d8486 0x8964c586a68397 0x19dc00381130d55 0x3cc3c38436800f) (w 0xe7c04c83cf0227 0xbc2181c2d1134e 0xd36170836d05a2 0xe521a7c13108c9)) (q (w 0xde417d43cb87ba 0xadc15a878a8ac3 0x131e0dd84c68ba7 0xae615c82b510f5) (w 0xb522f7c0d30761 0x19de17880350666 0x14ec184836f1235 0x1a36397821a86df))) (q (q (w 0x1d8a35bc1430419 0x77c0bb475d83ba 0xe0c1d8476382be 0xd4c02982ec8f0f) (w 0xb523c5c2f105f6 0xc1a434c03d073a 0x1daa43dc3290776 0x55a13cc27904fe)) (q (w 0x225e23c847d0376 0x25a3e0c3dd0f81 0xdcc00d48f58172 0x1cbc10c491986d6) (w 0x54484491b81b2 0x92c29449098e06 0x24a606983ae924f 0xfd43a8496f8706))))) (q (q (q (q (w 0x26164c885788ea3 0x92c101819d0a55 0x494094810c930f 0x9d438d498b8c0e) (w 0x12dc23d471b883e 0x1afe06086be931f 0x22124c8c247052d 0x17407949938936)) (q (w 0x5040188174932b 0x268606380ec932f 0x120c0f7898f0c6d 0x50c38d86270c1e) (w 0x1624027817502ee 0x31c0488221132e 0x143431d812b024e 0x144c30f85110c56))) (q (q (w 0x188c20584348e37 0x7bc279835b06f2 0x126425a84b70c6e 0x4ac093888508f6) (w 0x50c4c7c6270906 0x144c30f850d0c76 0x1dca4cbc5110c56 0x8343de89a38516)) (q (w 0x1c6c3188123132e 0x48c3fb860e8247 0x1434289863b0c3e 0x1fdc286863a8247) (w 0x265e289861e8e37 0x263c31d471b8e36 0x1444286861f0c56 0x1a3c38d860f0a26)))) (q (q (q (w 0xeba091c6030246 0x49c10d461f8e9a 0x7c2c4471b8252 0x1c6a2c4c0150036) (w 0x50c231474d81a2 0x1c6e06c871a931f 0x14c21c6c5830719 0x1cd24d2c5150816)) (q (w 0x121c4c949ab87ba 0x94c35b49938c4e 0x48c3a6860a935b 0x1ef414488128247) (w 0xb123a6c94d105e 0x1422d8459094a 0x262a002c12b024a 0xfcc2c448138246))) (q (q (w 0xe9c2c4c63107f6 0xafc2c585750672 0x221422d84a5000a 0x18bc30989a70c4e) (w 0x26409585070712 0x4a410380a50bc6 0x186c0918607024a 0x120c288862a800b)) (q (w 0x4ae1d382d10c4e 0x14f425a89a50c75 0x180c0f784f909e6 0x188c1b685250932) (w 0x4ac1e783f70b12 0x264409860f000a 0x4a410380a50bc6 0x186c0918607024a))))))) (q (q (q (q (q (q (w 0x126c4de8626800b 0x4ae1e785250932 0x18dc09589891325 0x186c1038099000a) (w 0x48c30381250252 0x182c06c821a800b 0x160948127000a 0x182a092c4d10395)) (q (w 0x145431d871b0a1a 0x4f40bc4005800a 0x181c3e980048257 0xf6c44040058246) (w 0x4f61ad84348247 0x13ba0e5c7d50c15 0x144cb45898932 0x1609481270396))) (q (q (w 0x2112093c33110d1 0x120c41b41298a76 0x178e24188068397 0x21ea301c483117d) (w 0x120c4574607891a 0x183e00e88388c17 0xdba309c3e70e31 0xc84479436f862a)) (q (w 0x188e29e874c8c37 0x2312313c4871111 0x754488462b832a 0x18c61f388e08c5f) (w 0xf461e883db060d 0x18de00280a310f1 0x255a31dc135040d 0x14ec1bf4719800a)))) (q (q (q (w 0x168e2d185ba86ff 0x8640a9822710a5 0x3ba2ddc0050436 0x1bcc467471b81b2) (w 0x1f4e02281568e9b 0x3cc07880891145 0x3341d74089800a 0xfdc08d8446900f)) (q (w 0x115a409c54106f2 0x304485482f893a 0xc1c1eb8394906f 0x20e600285570e32) (w 0x211606d81f90435 0x21a61f387b50729 0x258a3eec4130fb9 0x1e6440d48798936))) (q (q (w 0x23fc2fa47998936 0x5400f85ca90f7 0x110a442c5dd0036 0x13a21bbc37707f2) (w 0x257a221c1b10376 0x14c1db488989fa 0x105429848af809e 0x107c30f451b8a36)) (q (w 0x105c1d748bf81a6 0x1cb429948c581a6 0x23862cd82de919f 0x3b402380ab0aae) (w 0x1ce4002887301e2 0x1daa479c0d30706 0x242e00284150836 0x3c238fc1f30e3d))))) (q (q (q (q (w 0x14406491181a6 0x1aa600286a8901b 0x15322a4c0050a91 0x143c7454d800a) (w 0x155e00285568f1f 0x15522a7c0050a9d 0x142bd4555800a 0x15f6002857c8af7)) (q (w 0x154a2bcc0050af1 0x140c14553800a 0x22c600288b08307 0x1daa45cc0051171) (w 0x14116476b800a 0x22ee00288ba845b 0x228a006c0050019 0x1442948a3800a))) (q (q (w 0x1e46002879090a7 0x261213cc00504f1 0x15cc0ac4005800a 0x120c341494d8aaa) (w 0x9d446849578d02 0x26162aa857a92bf 0x13ca4c5c2750e21 0x156a4c9c1ab0342)) (q (w 0x55a4cbc0630a92 0x17c20abc5790ae2 0x1ba400f80150036 0x26fe2ab8306936b) (w 0x11ea404c8031011 0x5c24e1c21b0a06 0xfb24e3c1770066 0x1ca24e4c5750b5e)))) (q (q (q (w 0x1ca610182050056 0x12f4298833d09c9 0x2736100845e9397 0x273e20484030b41) (w 0x1f9a4e8c1b50989 0xbca057c3e9015e 0x274e16983a70062 0x1952494c41f1251)) (q (w 0xe5a4eac70303de 0x12544de49d787ba 0x11fa4ecc6f3137b 0xe0c39c49db85ae) (w 0x16842cb82de93bb 0x1444284829093bf 0x27524f0c18f0316 0xd9c21b49e3890a))) (q (q (w 0x27563af89d493cb 0x4c43ab84a308b1 0x17403081750f22 0x7bc442870301e2) (w 0x19540a8815503da 0x221c10e866f0a06 0xa3434380d11362 0x1ae4245818f0316)) (q (w 0xc3c18a831904c6 0x1c1a3c8c9e10df6 0x1bec131879113aa 0x278437d89e313c2) (w 0x275620c880c8f23 0x1daa4f0c5330e22 0x11dc27349e78946 0x26d24f4c68d0766)))))) (q (q (q (q (q (w 0x22140e6853f1296 0xc3c18c831503da 0x7bc381849b13c6 0x3644f449eb8caa) (w 0x143420086dd0d0e 0x126c4f585390a16 0x19540f78703039a 0x278e24b879113c6)) (q (w 0x27a638a89bd0d9d 0x100436e868701ba 0x1bcc29c850b0a1a 0x2644c449eb892e) (w 0x1b7434380d901da 0xf74367850b0a1a 0x26d41b38437079e 0x7b444289eb0a7e))) (q (q (w 0x1c0c1878319062a 0x1bcc3c8865503de 0x444076430f93c6 0x1b3c33780ad062b) (w 0x126c37989bd131e 0x12143ff8533106a 0x1c0c28a84b7092a 0x19540f7830f0e0e)) (q (w 0x155c470430f839a 0x142440887068633 0x143c36e85110d0e 0xeba187c30f0df6) (w 0x24c15e479181b6 0x3642af403d807a 0xcf44df455f8816 0x1bcc3ab8462906b)))) (q (q (q (w 0x62e24a818f0316 0x63e06c88750e71 0xa6a3abc1cd0f39 0xc3c34e8875839a) (w 0x2216187869d04ea 0x1c1c286826d0d0d 0xa6c187869d110a 0xc3e187869d039a)) (q (w 0x4da442c06b05f5 0x67c22c48e18056 0x120c4ec498f8336 0x278e1ee87b293b3) (w 0x203e16d80df101d 0x27ae09b85690af1 0x27b628b83d70a49 0x170a4f7c4011315))) (q (q (w 0x4c410145c38afa 0x27ce25d876a93e3 0x14da4fac5150a4d 0x12743b549f784ea) (w 0xafc40e449f893e 0x125424b84f0903b 0x27ee29e89f9861e 0x27f6054809d10a5)) (q (w 0x1ea24fcc9f90e05 0xd6c4be47a98816 0x125424b830f09e6 0x150437489fb0e0e) (w 0x115a4fdc7030d3a 0x80a4ffc45b1276 0x13042984a0183e6 0x27ec4fc4a03881e))))) (q (q (q (q (w 0x27ee12186a493f3 0x16e2502c56b026d 0x36444b45b98aa6 0x281e22486030756) (w 0x116c22b809d1275 0x9402f82c50aae 0x1b7450380f101da 0x15ac2b9858f0a16)) (q (w 0x22cc2ce83070b42 0x27644de86f30892 0xf4c1ee83e10d9e 0x1ae42458437086a) (w 0x163c28486fa8b1f 0xdf437485470bba 0x125c279835b06f2 0x1c0c149830f092a))) (q (q (w 0x125424b84f113f2 0x2142278c703061e 0xdec21f458f815a 0x145c1dd85248bbb) (w 0x10d41e988568e07 0x35c2ab493b8866 0x8f429349d9819a 0x65c3b549f98a32)) (q (w 0x250c2868706940f 0x282627885110df6 0x125c3ff847f0df5 0x282e27e815109e2) (w 0x139c0cb802f0b75 0x126c40d862708b2 0x12144f484770de6 0x282c38385090df6)))) (q (q (q (w 0xb5c27e85010716 0x1a341d983af0e5e 0x122c504868701b2 0x1a1a2ddc4f10d72) (w 0x142c3838a090e26 0x1bea2ddc5bb0dba 0x27a624286fb8a1e 0x1392504c2bf0ea5)) (q (w 0x1c1a505c3210652 0x1143ef4a0d883e 0x283e06c87df808e 0x3b2508c40d0b75) (w 0x4c43cc4a1381a6 0x1a3c10882350de6 0x28562788655041e 0x284a50bc263052d))) (q (q (w 0x19bc50a8a198132 0x14345064a158dba 0x149419084e4941b 0x1fac13c4a1b8942) (w 0x106c20a852f1436 0x16ec35c848b0a2a 0x16ea13cc73309e2 0x5ba245c6dd141a)) (q (w 0x14fc34e824313e2 0x1c1c0a8805d0a72 0x9e410d80f104c6 0x1a1c0f880d90e66) (w 0x125c36e8a150916 0x16ec2008655061e 0x1d7c37d42798dd2 0x13c428986870502))))))))) (q (q (q (q (q (q (q (q (w 0x142c13c430f84f2 0x16ea13cc30f0e0e 0x9e2187c2790826 0x142c36e42799422) (w 0x9e6187870704f2 0x9a613982690af5 0x1b3c056879f0ea5 0x19bc4f489bd0dba)) (q (w 0x9e424386f30316 0x62e2788655092a 0x1daa13cc38310d1 0x54410e430f894e) (w 0x1ffc27d847a8917 0xcfc3b54495896e 0x13c61f088fc892f 0x203a2ddc0dd12a1))) (q (q (w 0x6fc23d465582aa 0xb6c1d8466f836e 0x13aa343c9d90aae 0xe5234ec6310942) (w 0x141a35cc2c1117a 0xd0c3a543bf877e 0x14a2367c41b075a 0xc1a36ec3d70a2e)) (q (w 0x34c1d882d9118a 0xe0c22486870d72 0x149a35cc6530c8a 0x11c48846e9894e) (w 0xec41a083190de7 0xe0c35c80d30e2a 0x284c322809f0156 0x180428685ea8d73)))) (q (q (q (w 0x1c1e4ec83d08df7 0x1bea3cfc2630ea9 0x1932407c20b04b6 0x146429348bd881a) (w 0x2546137853291fb 0x1e5a4dec0290e31 0xec407783410052 0xe6419287150782)) (q (w 0x19140698383072e 0x87235cc6b90ca6 0x17417b49e988ee 0xec416b82bf1222) (w 0x155a4f8c38301a6 0x194c32283070de6 0xf9c1dd83b10682 0x27c05589f1072a))) (q (q (w 0xe0c06987150d72 0x27c618f84368d73 0x822506c4ff10d1 0x143437f4a118a46) (w 0x1ba250ec511142b 0xde417846e9848a 0x28861b98908943f 0x1dba47ec23911f9)) (q (w 0xf4224ac4951066 0x124428348338aae 0x236c3784a238926 0xcec1a184e4944b) (w 0x220e28e8882944f 0x147628e82270a69 0x28a61f383d70b41 0x15e2500c23d1401))))) (q (q (q (q (w 0x1c62515c26704e2 0x28b61cb8399064a 0x2192517c4ff0a49 0x62c144486581b6) (w 0x6460c581908513 0x97a197c18b065d 0x62c3c9425f8316 0x1ef60c587bc8f27)) (q (w 0x692401c18b1005 0x62c40a41a58316 0x207e0c5881e902b 0x520f0c18b03c1) (w 0x62c0f440158316 0x6e0c5801a83d3 0x198200fc18b003d 0x62c48e46618316))) (q (q (w 0x24060c58900923b 0x1e92311c18b0c45 0x62c46f47a58316 0x1d760c5875c91bf) (w 0x202248cc18b1231 0x143433f418b8316 0x28c639185f69013 0xa9240fc541103d)) (q (w 0x5430a4a33839a 0x28de135857a946b 0x14aa51cc50d0b8d 0x28ee426880b9016) (w 0x942404c8090dd9 0x7c2e342518aa6 0xdac43f4a3d802a 0x6c2e44a3f86e6)))) (q (q (q (w 0xc1a520c015003e 0x227c04f82c10d0e 0xe0c49e8397072a 0x291626987bc9487) (w 0x1baa523c131120d 0x13da524c53f0a7a 0x14343444a4b896a 0x96c08d8766949b)) (q (w 0x1bec05383968ecf 0x292452686fb8ece 0x17aa526c3831012 0x264053884d148e) (w 0x137428687a70e6a 0x291e35c844b149a 0x23ce2b18a4311e5 0x291c521c50d0ce9))) (q (q (w 0x105c20e840d11e6 0x1c242a086fa948f 0x4c440746fb8706 0x1cd404c80a7109a) (w 0x1a8447986fb0936 0x107420b8a470dda 0xe5a37dc6b9081a 0x291e32e880f815a)) (q (w 0x196a407c80f0ce5 0x1cd4526c0ad0a1a 0x203c20e841711e6 0x28ea37dc3830df6) (w 0x291415348f38936 0x291612c82889477 0xaa2527c2ad055e 0x7740f287bd0512)))))) (q (q (q (q (q (w 0x96c2ff4a4f949e 0x26437a80f5014e 0x1b8c07285f694a3 0x942072c099014e) (w 0x139445481b50a32 0xc7c34e82790a56 0xb405387970baa 0x7f41c18395113e)) (q (w 0x29c34785f88d3b 0x14fc34e8a510ece 0x39404c841d082e 0x96c30040e58d72) (w 0x26437b80a701ea 0x103435c86fb01ca 0x1a760ad87bc81cb 0x279a072c0e50e69))) (q (q (w 0x14ac0d78519064e 0x146611a88030a52 0x22a600f801b1469 0x11041bb83f1024a) (w 0x46c29f840103de 0x8d436e851886ef 0xabc0f282888a33 0x19c428c8a518552)) (q (w 0xe5439c834106ee 0x199c304853f0236 0x1eb452680ad0cbe 0x39440786b9081a) (w 0x842072c7350706 0x8d42344377825a 0x3d60a180f508d3 0x7400980191471)))) (q (q (q (w 0xafc234820a8a33 0x190c0a18099072a 0x39434b8383148e 0x169a072c7350df6) (w 0xab2234c015003e 0x1d7237dc2890eba 0x203e15782a9050e 0x14aa523c0ad0cb5)) (q (w 0x294e32d8a4d8486 0x29562ab80470761 0x80a07ac0f50d01 0x29544884a5789fe) (w 0xc1c1c1809f01a6 0xb420e800714ab 0x105c39a8383072a 0x9e427f864694b3))) (q (q (w 0xafc04c80f50c8f 0x3d61c183950582 0x296407a86470c81 0x294a07ac73501ca) (w 0xe5452c83270c8e 0x3d61c180e501ea 0xb444f841d14a9 0x191e39a8383072a)) (q (w 0x191c160850d0ded 0x1cd404c86b90d1e 0x1ae607a8383072a 0x1ae2529c2470bcd) (w 0x2b433346b9882e 0x156c46c806294b3 0x153c2a489110af2 0x27c288866b05b6))))) (q (q (q (q (w 0x293429582450bde 0x227c07a8647064e 0xe0c1ca802d1156 0x105c35c80e50e6a) (w 0x3d652b852881cb 0x4e42b58591058d 0x191e224845a8bdf 0x14e235cc0ad0ce1)) (q (w 0x2ac52a4735896a 0x227e07283bb1426 0x293a52ac41d000e 0x295252dc53f0236) (w 0x117a52ac0e507ce 0x50c2334a5d8936 0x293e29f8a4e94bf 0x1bea52ac50d14a9))) (q (q (w 0x14fc528825504ba 0x97602f80f084ab 0x1bee055809f0aae 0x25da44fc41d113d) (w 0x46c12a4a5181a6 0xf9c360889e84ab 0x26aa072ca5501ca 0x1744aa489f815a)) (q (w 0x1b8a4aac0f3086a 0x25ba52ac6670d1e 0x22b414c40e581ca 0xf1628b83c48533) (w 0xe52530c02f1459 0x6c2344a639452 0x28f600d8a3c88d3 0x1802143c2870321)))) (q (q (q (w 0x6dc0ac4a658ffa 0x39620f80e494cf 0x1c9c4ec833b060d 0x102c055843510da) (w 0x14442e449d9856a 0x396072896e94d3 0x5e23b3c5410ecd 0x25be0a189ad0eba)) (q (w 0xa1a535c1610f05 0x2ac2ab42878516 0x12fc2994a6d813e 0x29c60ce820294df) (w 0x274629989d10529 0xa523d2c5410f49 0x12fc2734a73913a 0x8140cd813894eb))) (q (q (w 0x2176519885c94ef 0x123c249841f0a61 0x29e604c868e9467 0x236e46d83990de2) (w 0x123429283931425 0xe0c329849311b6 0x217246dc0e50cda 0x1e94299870104c6)) (q (w 0x1b9c286811b0e0a 0x8d412183dd0d36 0x39c29385250bfa 0x123c2498633091a) (w 0x124c28381f10d0a 0x3941c188db0922 0x20540ee880281cb 0x29c300480f901e))))))) (q (q (q (q (q (q (w 0x1c544ec83ac90bb 0x67c12848db8706 0x29ee143877293b3 0x14e253ec2ed05e9) (w 0x28ee29e81ef1476 0xa9253fc40b0e29 0x1eec3f04a81822e 0x2a0e15f82fa8f77)) (q (w 0xc6253ac89d14e9 0xf744bf4a85809a 0x29fe06c8a7e950f 0x12ee25d815308f5) (w 0x7a4f3c4a113cd 0x139a544c3f107f2 0xe62545c4eb067e 0x2532546c0ef0052))) (q (q (w 0x46c4074a8f808a 0x134c0ef88289523 0x12ac16684649527 0x2a5e1f485f6952b) (w 0x11fa139c27314e5 0xb641d94a73896a 0xbc4284a998836 0x86c1a08a849537)) (q (w 0x2a161c183b10e2a 0x13a20e1c1c302d1 0xf5c3b544e9839a 0x113c1cc4a9d87ce) (w 0x215611a8854889f 0x25822dcc5b90951 0x4bc0b846778cee 0xb644df4a9f825a)))) (q (q (q (w 0x5544c24aa185b6 0x29ce16b8a729547 0xe641cb82c30e0d 0x75c4a547078706) (w 0x28de1328a369297 0x8223b7c2750edd 0x1252530c85114c2 0x13da24ac3af018e)) (q (w 0x1d740bb44cd899a 0x121c37147758eea 0x2643e54aa58dd6 0x25b40fa8a2c8f97) (w 0x1d1e15a8746945b 0x1942553c1ef153d 0x27043364aa98906 0x1bd424286ee9383))) (q (q (w 0x13361b684cc9557 0x9a2556c15114e5 0x12e44f94aaf8b3a 0x22ee19288ba93e7) (w 0x23123c7c2b70f1d 0xacc38c48c58712 0xc6615a83188e33 0x1e924dec2b51379)) (q (w 0x14ec54947a58236 0x1e5e15987969527 0x279a4efc2b513bd 0x123424f49e7891a) (w 0x2a8615a8aa0893f 0x20e24f9c48f13e5 0x158c54248398f1e 0x26f602389bc950b))))) (q (q (q (q (w 0x23ca057c24d015d 0x135427b48f3890e 0x170c2644ab186da 0x2ace05385e68993) (w 0x3c455ac05d05e9 0x198400f8a34956f 0x28d62158661884a 0x193a01cc039021d)) (q (w 0x120c37f4aa99552 0x120c3354ab98dee 0x1d843724abb8cd2 0x11b623683ac8ec3) (w 0x3c42048a0f0631 0x2ac4a980d90e72 0x1c6255ec383013e 0x11c55e831f0906))) (q (q (w 0x36439c80f1086e 0xe5401680e5013e 0x1c1a55fc383072e 0x22dc21a89bd0676) (w 0x3341ed80f30f36 0xe0c3a980ed0866 0x18b21edc40b0e8e 0x18f2383c6290906)) (q (w 0x210455547478a12 0x17e424385fe8f37 0x18e424386289083 0x19c4242866a9557) (w 0x2b0e21289089583 0x27c055868707a1 0x1bac37e870d157e 0x1b921e8c3830e02)))) (q (q (q (w 0x3941e88485157a 0x205608b881487a3 0xe9a267c4cf09ed 0xd0418c4abd8076) (w 0x6740ca84ea958b 0x271c0d5814e958f 0x9242bd49c782e2 0x7cc102423b8476)) (q (w 0x12d44ed818e8493 0x36424580d9119e 0x276e1c5894c8917 0x15bc1c58a230305) (w 0x66c1138159129a 0x19e40db8027141e 0x1d94399821b0e36 0x36410a800703e2))) (q (q (w 0x1a34556861e9593 0x9fc4ed461f8f52 0x1c48d868d075e 0xa723d4c0d9042a) (w 0x276e1208209032a 0x187e20580d90c3d 0x86c556c04d0765 0x2ab43d440df81be)) (q (w 0xeba3d4c0d90d1a 0x2b2e20a8aad8712 0x17323c8c38b0f21 0x15f44724acd83ae) (w 0x2b3e24c880491cb 0x5da568c4830de1 0x2b4e0ad812100d6 0xa4256ac13b0419)))))) (q (q (q (q (q (w 0x2672148c1850312 0x1cd226bc4d7051e 0x3640c787fb04c6 0x267604880c28e6b) (w 0xeca56bc3730879 0x1cd606c87350802 0x10da56cc2bf13fd 0x13f424a4adb87c6)) (q (w 0x240c30444958ffe 0xd861b08ada95bb 0x2b6e25c82d90e81 0x131256fc8b70e09) (w 0x277a262c531037e 0x12e1d683af0096 0xeae16b83ab156d 0x14c62e581ed02dd))) (q (q (w 0x10d421983d510ad 0x14de141853687ab 0x277e054809d0aad 0x170255bc5990ae5) (w 0x117a570c06700d2 0x1a5a571c0270052 0x1a5a572c6990906 0xbc2573c69f090e)) (q (w 0x52574c2fb00a6 0x201a575c36d06ea 0x4642ee48078716 0xae615c86bc8bbb) (w 0x122a561c42b1585 0x14343824aed84de 0x24fc34d4aef8d0a 0x2bce289868495e3)))) (q (q (q (w 0x1b6a0a4c0c10291 0x2bc43364af395e6 0x26ee2a089ba95e3 0x3b257ac3150a65) (w 0x126449f4af7815a 0x3f60c680fc95f3 0xc1c06480cf0aad 0x14140fa8a6095f7)) (q (w 0x3f600e80fc94c3 0x250257ec28314dd 0x237c50f4aff884e 0x7c00a89090576) (w 0xa0410e4b018036 0x26be21389ae9607 0xeb63a58a730759 0x29ce078802501d9))) (q (q (w 0x2c164b388ab0af1 0x3b407980431161 0xa43c74b07927a 0x3cc1cd83970086) (w 0x11c23e478f81da 0x180e30180f1008a 0x2612453c8a70535 0x29cc07881f7008a)) (q (w 0x219c4538219043a 0x16b446a80209613 0x23561e783dd07ca 0x1392585c0e50d25) (w 0x2be42324b0d93e6 0x824102813109fe 0x1ef41074af98486 0x2c462878620961f))))) (q (q (q (q (w 0x64009801d0b4d 0xe9c1e7852a9627 0x1e2258ac2bf08aa 0xfe43ac4b17825a) (w 0x2c661c383968eb3 0xdac18d40a18142 0x110422283ef07ea 0x205e1fa88169637)) (q (w 0x2c6c21584250636 0x8d43df4b1b8a7e 0x1efc1cb4b1d872e 0x2b7404c8b1c963f) (w 0x2c86304812d0422 0x2c8e29f84290889 0x118c258812d0fdd 0x84a258c12d030e))) (q (q (w 0x11e23f7c609120a 0xdda495c47b1256 0x117a592c6090132 0x4c2d6884d103a) (w 0x147a40ec019003a 0x16b440e8201162a 0x121c24d8b25015a 0x26400c801d0026)) (q (w 0x20761e9890e8403 0x137410084b10c51 0x4b4402839a8403 0x18741ee87b90932) (w 0x20161008629162e 0x1714487c5130b8d 0x252c4cb80cd0196 0x3b4079804315c6)))) (q (q (q (w 0x2014243849b0c2e 0x6400e80130402 0x4bc09685309297 0x2c4c00c801d0026) (w 0x14c602e894b0c22 0x21aa438c20110e1 0x279421a84e507a6 0x155c298836709e2)) (q (w 0x3b431986170086 0x2014243849b10e2 0x14c610080f30402 0x126c2988ae301e5) (w 0x8061008805090e 0x2b7410880bf04c1 0x18240c6812d030e 0x90c12387ee831b))) (q (q (w 0x9860968019046a 0x2c82258c4b11555 0x8430e83e903fa 0x14c6009801d0032) (w 0x206c1e7834b0c51 0x142c31e85150a52 0x842298c531046a 0x14c4310812d1432)) (q (w 0x1e8a298c1fd15ba 0xafc4a247ef8932 0xfa43df8800900b 0x4c3858a388f7f) (w 0x18f2435c019003a 0xa72435c86b0d4a 0x96c56e487183ae 0x14c40fe886b0c22)))))))) (q (q (q (q (q (q (q (w 0x14c411a89028a63 0x21ae1fb88768a63 0x64121870b0b8d 0x16cc2868013003a) (w 0x7400985310c2a 0x1fdc31e49038032 0x7400985b31206 0x137425849038032)) (q (w 0x118e24c84628963 0x4b440d85270c52 0x286a314c63d0a2a 0x2a43d4890b0a5e) (w 0x171c3998ac904fe 0x145431986170a22 0x18a411e824b0c7a 0x6429886150962))) (q (q (w 0x14be3168013003a 0x22743a4835b087d 0x250c50d84011216 0x46c1fb852f096e) (w 0x92c126823d0bca 0x12c407285ad0c52 0x18cc30b863d0a2a 0x14c430a82010c4a)) (q (w 0x240c00c801d0026 0x12c408d8b1a8963 0x80610086251206 0x14be1fa83ef0635) (w 0x18541008a510041 0x6400e80130a62 0x185e0568ac88403 0x187407284850a32)))) (q (q (q (w 0x14c430a84b10402 0x80600e80130032 0x804258c50b0b89 0x18a600c801d0026) (w 0x185431489b90c79 0x6400e80130a62 0x18a61f7834a8a63 0x8042e28531121d)) (q (w 0x806009801d0032 0xe9a298c2350d6d 0xa042e346338fae 0x2ac2aa47498a26) (w 0x165c49547a9813e 0x1e4c3a649038b42 0x252e26e84871217 0x1d243af850f0b91))) (q (q (w 0x28e628585b68e93 0x284c47547498e92 0xc5c18583110e92 0xaec1d380990402) (w 0x1ac1c04aab8402 0xaec26e82f105ee 0x8041858311057a 0xfdc06143818b4e)) (q (w 0x7f415d83a30702 0x171a1c0c2011556 0x3942428a690c2e 0xc4418b874911d6) (w 0xe042d682010616 0xf9448283a48703 0x8d41064a69879e 0x126c426852b0262))))) (q (q (q (q (w 0x16b41cf83cf1216 0xaec26e894b01ca 0xc4418b874911d6 0xe0430a82010616) (w 0x93405287e68703 0x93c53a876a8c2b 0x1d261f583d9047e 0x149a485c4fd0761)) (q (w 0x252e2be89e7049e 0x1e8c4e587491035 0x15323a4c49b0a2a 0x19bc14c454d813a) (w 0x1ccc00642998892 0x2aae10a800710ca 0x8bc354819513d5 0x2c14c829d052e))) (q (q (w 0x27aa354c4490006 0x2492115c22b0006 0x1162492c4490cde 0x263c492822b0a42) (w 0x141c51183c30d52 0x1124076809d0116 0x242400a83808117 0xdcc48c801f0457)) (q (w 0x14861f084368787 0x43201fc03f1579 0x2744a646a983e2 0x1bdc3618798957b) (w 0x13c0704add8e12 0x1cf417980910a26 0xfbc46f887f147e 0x3b251fc63d0ea2)))) (q (q (q (w 0x1a2a46bc95511ae 0x255604c87650a26 0x2e42db82e911ad 0x28fc37689550ce6) (w 0x2641a582d10262 0x235e36989a70076 0xedc17480970b6d 0x191a4aac3c70792)) (q (w 0x143c51fc6ff1572 0x235c15f86f70262 0x28fe51f86f695c7 0xe9a589c50f1571) (w 0x3cc063809912aa 0xdb41ba887f01e2 0x136c4c9495585e2 0x245c0a744db830a))) (q (q (w 0x255417382ef09b6 0x17401980670b6e 0x53c0d0817685df 0x53e0a885b7122e) (w 0x164407a823b0c01 0xb1433983cf07e6 0x53c0118141007e 0x11f43a083270376)) (q (w 0x21fc224845b08b2 0xb9c17483750dfe 0xbdc17d82d705c2 0x1bdc098870505de) (w 0x235c32c8ae31626 0x21e4384403f8da6 0xfc28786ff029f 0xfe46b86f70262)))))) (q (q (q (q (q (w 0x6860cf81990539 0x8ee3b681610b6d 0x53c078805d0f05 0x1bdc28886ff0442) (w 0x196406381310286 0x24404a810885df 0x2941268208812b 0xfdc01c83a48213)) (q (w 0xa940f681ef0a86 0xcd201cc287101e 0x1bb42f084f11542 0x1bfc01c811b022e) (w 0x1c1431e814b0a22 0x231409881090c02 0xcec2d043a58ce6 0x13c419a854f086a))) (q (q (w 0x1bb42f0805f0fba 0x1c1408d811701e2 0x11f637088c50d82 0x25408783c90205) (w 0x6240d4847d0e2e 0x42430080c7074a 0x27404c81310dc2 0x38c33989a10152)) (q (w 0x3d43038526812b 0x2a41d886870682 0x13fc28281f50e5e 0x144437f82030412) (w 0xbbc3398095046a 0x1b8409886c1018e 0x45204ac6d3007e 0x17840698435136e)))) (q (q (q (w 0xa9c40a87dd04c6 0x1e9437681ef0dc2 0x2a8437f41038c7a 0x201c393816314e6) (w 0x88c06988c5066a 0x1b8438282a10fba 0xcec03e85a88543 0x3c421a8727022a)) (q (w 0x34c462840d066a 0x40c15082a504c6 0x13740f787a50dda 0x1b8436087050c7a) (w 0x1f743d585e08207 0x10bc2a1880f022e 0xe208bc7090c7a 0x1bda01cc10f0352))) (q (q (w 0x2874143813f029e 0x2dc2db81610446 0xfdc08d80390076 0x18f408181170dda) (w 0x4c433981090c02 0x69c53d88028073 0x424300863d0072 0xe632c81310ce6)) (q (w 0x1dcc11187bd0475 0x196409d8141050e 0x1b4c31e80950072 0x1f5c1074039807e) (w 0x1a2c01f86e101b2 0xc9c451403b8072 0x1bfc51f860b012b 0x26c02e8a0f0ec6))))) (q (q (q (q (w 0x36409880ed01e2 0x2b7401f86e10dee 0x1ef412d8601046a 0x1a2c0a1803b0c7a) (w 0x3c201dc1310072 0x214c4a68103941e 0x274054824b047a 0x86c3b28795036e)) (q (w 0xec33981f10e66 0x36409886c10e0a 0xe4345803f0dc2 0x93c251852a8073) (w 0xe601c86588077 0x91c087c7810c01 0x1c2c33986a1046a 0x1b4c01c86a10d52))) (q (q (w 0x20dc1d141178262 0xde42b082f100ce 0x91c300414f8c7a 0x7340ef829d123a) (w 0x1f7421a41a78c7a 0x151c0d384f906b6 0x19cc350814f0dda 0x140c22d814f857e)) (q (w 0x69c2888ab8834f 0x76a0d3c44b0262 0x15542bf80d704ba 0xa5c0d9857b0306) (w 0x82405481a9853a 0x69c12181f503e6 0x4c436087050cb2 0x129c38486a10dc2)))) (q (q (q (w 0xe401f86d30936 0x69e24c81170d16 0x155406b86ad0e5d 0xa7414b81b30af6) (w 0x3d405483290342 0x90c0fa81f30412 0x1bdc32c81430ce6 0x4c43608705034e)) (q (w 0xe4350803f0dc2 0x91c087867281eb 0x149c49f810f846a 0x1a8436984ff01ea) (w 0x43408740f58072 0xe4350813101ea 0xe4350829d0da6 0x2fc11a820e821f))) (q (q (w 0x4c407a810d0ce6 0x69e36980390d42 0x144456e814f147d 0x43433986590286) (w 0x1a84369813101ea 0x45c345803f0072 0x1d8a0a7c1a70932 0x2b7448886ff00ba)) (q (w 0x1bdc48e82350c16 0x53c32c8143041e 0x434339863d017e 0x1a84369813101ea) (w 0x53e01f86e10072 0x2ae426e862b0351 0x50c28886f715ba 0x196409886c10e0a))))))) (q (q (q (q (q (q (w 0x232c5098a730136 0x53c300824701a6 0x3d40868673021e 0xe435081170d16) (w 0xe601f86e10262 0x82457c84530ded 0x2b40728753057e 0xb9c50f403f8486)) (q (w 0x43e1f983a081eb 0x10da08bc0b90741 0x520a7c3dd0c62 0x2b020d3c8df05c2) (w 0xfbc454423b8a1e 0x48c45989028543 0xbbe00780c28247 0x2b0440884950cb5))) (q (q (w 0xe9620f866b0ce2 0x116e41484b50e95 0x18fc20f83a503de 0x11f42a083a488fb) (w 0x279c1f68524874b 0x16c4141827b1296 0x1ca23ec3070b06 0x2a7224ac4ef03c6)) (q (w 0x120445a44db84f6 0xaaa2a1c49b09df 0x10ac45445479006 0x13e22c1c3c707ea) (w 0x7bc31f4495892a 0x1d54088874a8b63 0x17861ba89468223 0xd34150c7510541)))) (q (q (q (w 0xd362878abb0696 0xc0e181850f1575 0xc0c333834d0475 0xc0e1bc8ac08477) (w 0x199c1a6c3cf1245 0xfc43fe85e88c0f 0xcb4332836b1152 0xc0c28786070cc6)) (q (w 0xdac454462b8c0e 0x18ae315832d07de 0x181a343c2d10f25 0x257433346078c56) (w 0xd6c454836b0c57 0x143c332832d079e 0x1aa41f7862a8d53 0xf3c1ad850f0cca))) (q (q (w 0x39428786648c57 0x18ae303862b0cc6 0x1d52354c8430e15 0x1c5e35886ad8502) (w 0x27cc23c89bd01e5 0xe1c29287e10942 0xe5c1cd84fd0a02 0x17a43d6889b0076)) (q (w 0xee41f783f10cc6 0xd34333836b1152 0xcb41e7865f0ce2 0xcb6315866b0c0e) (w 0xcb41bc84370ccd 0x24ca196c3cf06b6 0x104c4fb40498092 0x181e0168796869b))))) (q (q (q (q (w 0x2542315c8210729 0x1340ab47638e5a 0x1e06136865a8ee7 0x14d2091c86d0245) (w 0xcb422044c5898a 0x1c9432d47a5888a 0x1c4c32d47ab8a26 0x117e0cd845e8faf)) (q (w 0x1fb23d5c7ab0ccd 0x19bc29947dd879e 0x1124252880d0ed6 0x19b432f89a70cd2) (w 0x13d211dc23b0a2a 0x12d435885410b62 0x126411d84190e96 0x8fc127865d0f46))) (q (q (w 0xce42f487371086 0xfbc454850f0cd6 0x1eac1e7832d07ee 0x13d60de823b8742) (w 0x13d41fa87dd0ccd 0x144c32d423b8476 0xbbe00b82ee89eb 0xf61cf803d0799)) (q (w 0x26407680d109e9 0x142c339423b8476 0x2c222d8c23b09eb 0x46421f466f832e) (w 0x22b430189848d63 0x2a42a647ab8892 0xc402785ac8a9b 0x9c3b248158122)))) (q (q (q (w 0x17d241bc7e30152 0x235e3328843814a 0x131428e81bf0b85 0x145420a851b0e22) (w 0xb1601482c4898b 0x32606480cf0a9d 0x9c613882670aa5 0x147634882470be5)) (q (w 0x18e22e0c3810b81 0x1ef40a345c38402 0x2ec2e04147850e 0xfd423448df816a) (w 0xdd417d490387de 0x1daa491c2cb123b 0xa5c29581b30646 0x24ce4b388ab053a))) (q (q (w 0x299a4aac22713b1 0x19c216fc2df156e 0xb7a4c2c6690c4e 0x86410d83b10682) (w 0x26ba1d8c5030a02 0xca42df4993823a 0x145439b852713a2 0xd1c28a85290776)) (q (w 0x18124d7c7550e22 0x18e4097812d038a 0xa5a100c2890402 0x285c308463984c2) (w 0x119a4dbc61104c2 0xe0c38382130f96 0x1824258812d01ca 0x4c00e82350486)))))) (q (q (q (q (q (w 0x285c29687470032 0x12c64db861d0c22 0x131e0e584c70e81 0x2aaa1bfc11906fd) (w 0x1cac10e8a73009a 0x8723e5c0d9031e 0x26de06c818f08e2 0x91414a81990a4d)) (q (w 0x1c440df874a852b 0x135e29f84d693a3 0x2b524eccaa70b85 0xfd456b49f784b2) (w 0x51e1458146942f 0xb7a4aac48d12a9 0x123c472404d809a 0x239618d8b0085bf))) (q (q (w 0x1d22453c26b114d 0x158c1e84749890e 0x28fe44a8b0487a3 0x24ca301c4830c05) (w 0x120c3d54933912a 0x4944a388a88f57 0x14fc560830303de 0x136441087528607)) (q (w 0xe3c04c80c504aa 0x83c2e080670b86 0x1dd423f81dd04a6 0x1e6c17581650ef6) (w 0x3942e0806712de 0x46c15240c58b86 0x8743fe82631082 0x82c0b580d901ca)))) (q (q (q (w 0x170c0a8815f0f7a 0x3943cd85110efa 0x296c490884082d7 0x1cec361420b8b86) (w 0x1e6c288877d0416 0x82e07283830d1e 0x95607287fd1081 0x268c0af871b0e1d)) (q (w 0x1d740c8805d02e2 0x50c4d6896f13ee 0x26404880b504aa 0x170c07280c50416) (w 0x95446f816a816b 0x504034817512de 0x2d62e180b5001e 0x1e1a062c5110ef9))) (q (q (w 0xe5c19280ef137a 0x34c0b5c7530706 0x12444e086848417 0xd043cb42558926) (w 0x1e1c0b587150006 0x112c248c0d3054b 0xc94072872b0efa 0x2d412a83d70732)) (q (w 0x3c212ac383072e 0x1b0e18c84d9808e 0x3644a987390682 0x12141c180ab013e) (w 0x95452380e50d72 0x2b45604255816a 0x288c3cb46b98a22 0xc0fa83410782))))) (q (q (q (q (w 0x34c3c3816b0e2a 0xe0c1cc8397064a 0x14440728ac10896 0x39405a82550d72) (w 0x2d6288879a8007 0xe07282550006 0x5ae055809f0d85 0x1e1c4a9872b0682)) (q (w 0x3944ac864101b2 0xc4ad85110006 0x282457c400381ca 0x196235cc0ad04ab) (w 0x190457686c38a12 0x394321895b0a22 0x1a6c248471b8006 0xe5c12a832507ae))) (q (q (w 0x2b422583830ea6 0x35c15244918006 0x1d4c192845314c2 0x1b744478209040a) (w 0x2b9c12180ad0f66 0xc072896d0922 0x1e6c06c80c48007 0x35e07280ed018b)) (q (w 0x2ac04f86f30631 0x1e1c38a834101ae 0x3943cd846b018a 0xf9c3798838818b) (w 0x1d4c1ca80ab013e 0x1c541a082b50706 0x5ac39540d78f0e 0x35c15f8a5f0cb6)))) (q (q (q (w 0x11ac38a83410896 0xc38d87870a22 0xc9415240d7818a 0x1d4c1cb83c102d7) (w 0x1c5406b8ac114f2 0xc38d838301ca 0x35e06980c50896 0x119c10982bf0465)) (q (w 0x19b44478143046a 0x1c6c00180c501ae 0xafc53c87528007 0x106c2bb40c594be) (w 0x19cc30b868a81af 0x2b4225820a8467 0x9e420a80d68417 0x19b432d851512a6))) (q (q (w 0x86c2e340d7800e 0x82c04380cd03ea 0x5940b1823301ae 0x137424485b502a2) (w 0x514062846b0896 0x33607280030a12 0x1544514841b0759 0x35c05687b70d0a)) (q (w 0x14440fac383000e 0x1374244859f0b6a 0x82e23580e50896 0x33410585110465) (w 0x11ac00181310a12 0x71435040cd818a 0x14340b18673007e 0x82c28482328417)))))))))) (q (q (q (q (q (w 0xc06680c508d6 0x15040f7818a819b 0x1ae405786750bd6 0x31406b815f025e) (w 0x137424485b5019a 0x11ac072844b0006 0x33406b80ad1592 0x137424485b5018a)) (q (w 0x11ac072844b0006 0x9e401782c682bf 0x57c0fa85150ea6 0x16342cf80d7015a) (w 0xc26e84890b6a 0x31423580e50896 0x181a062c511019a 0x3361ca8397112a))) (q (q (w 0x12a06bc48d15e1 0x57e20f804b95be 0x145413c852d08d6 0x13120fac3830d9e) (w 0xc1436e89ed033e 0x13741c186cf03ea 0x23c20fac46b0006 0xf5c36e89ed125e)) (q (w 0x1b0a105c38305fa 0x1802062c1f5018a 0x2c22073c67301ce 0x1c2c35a81f5848a) (w 0x1b0400185410d42 0x8ce34580d90e0a 0x254a152c6b5136d 0xde41f889bb0802)))) (q (q (q (w 0x217440042fd8006 0xa9435082fd0c02 0x1bfc345838301ca 0x29b2152c0c50ee2) (w 0x1a64183872b05b6 0x283410d42fd8d36 0x39434c847105fa 0x3643c383410706)) (q (w 0x9b44db42fd92a6 0x9b40fa430581ca 0x31418286f90e16 0x26ea1d6c0d9000e) (w 0x28ec3d643c187e2 0x26dc39585e704c6 0xbf41e085fb0bca 0xde407287fd075a))) (q (q (w 0x1c1dc80c50006 0x298a1d6c2a5084a 0xbd443982bf0a9e 0x1744078805d00c2) (w 0x1ff42f583f106fe 0xc00383790706 0x10943c382d70d0a 0xa943c382d905b6)) (q (w 0x34c1d680c50d06 0xdfe3fb8642854b 0x145413c86cf02bd 0xee406283830dfe) (w 0xeb6236874a82bf 0x57c1c180e5083e 0xe5c0b5839882bf 0xfc339868f0132))))) (q (w 0x1c5420089bb0d42 0x1ff430083f101a6 0x112c00183790706 0x57c38286590772) (w 0x2bf 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,131956495540309),(2,32040223829836485148057604),(3,1491011),(6,207993875794555023565875363844),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(26,13960265861),(28,139649050722388),(29,62128581353501),(30,549711876443420927077513339014),(31,9371513490831961497653),(36,3837386691972967055367),(37,628904371033766610350828535884),(38,459410047710519335),(50,132504439890055),(57,1144045712428351662),(59,8523374642),(61,1148541614803345562),(68,378344154771554310),(69,2109625644956748708408589589594131),(74,4021768548371941965830),(80,50583239565331),(87,5704687645),(89,450568),(90,131956697653353),(94,120960574529669),(98,1040457423104172117),(100,218257487486980),(102,30226540096645993136242764),(107,105565196861547),(111,423386197420032007),(113,14362534021),(114,6980034645),(115,9371756723147742290002),(122,1085494518890553540),(124,1153061706366836926),(125,129757741752484),(126,10940022939),(127,571992890495377430),(129,47832446976007),(132,3557064733),(133,62126769496081),(134,35737685082148),(135,120410818715796),(136,8523726871),(137,107758649835540),(139,120960574726291),(145,172882219972604732501983094768179245391938),(146,1153061708514320560),(147,125359158239381),(148,1148550411231920335),(149,792728653515522181),(155,1315079681447600132),(156,1315106069726666756),(158,14026547294),(163,8449478085502700003490),(164,125908377051269),(165,810742502202318980),(166,1026920232118288516),(167,6510256205),(171,32038674285319895036256262),(172,1324114368627269638),(175,9371977437468875743317),(179,69520245214845237038596230),(180,1035927981531652230),(193,1769972931565568044),(197,77379554359460933263442077),(198,117110874595380),(199,47833453936695),(200,102266259734690),(208,7315398701),(210,9445818464106672947404),(211,981902929958592674),(212,18611342091828325807745023915065491460),(220,30239925592079),(222,120960574922900),(225,1035927981732978822),(226,1085473624411127972),(229,56631627399206),(240,77378373754332164943773841),(244,77380661164111952100982929),(250,32038969482773467524161558),(253,14646976032994075500562),(256,140200686117036),(261,504458139954503765),(274,8456421443),(277,8855419053362740609158),(278,262462330902642123870004674578),(280,15502852163),(281,77682855869639349100011605),(285,968391029953650740),(292,32989308690452),(296,262462633392378466706752110620),(298,8449000645660162564116),(302,1476534279),(303,851279847053607069),(304,117108927635517),(308,14905541226988472623148),(312,1751958533525987372),(313,572024227247915055),(316,67076048461901),(323,869299743725289634),(324,1148524020670759074),(328,139650796011693),(330,67074571878445),(332,3837386693622905667631),(336,8302030245798761365556),(338,8449622216083870769237),(344,80273342496835),(348,1080933736537448515),(349,887298196832829572),(350,896305396087570564),(354,1459212463857246217),(355,1459221259950268420),(356,1459221260487139332),(362,1026937276964839556),(366,1468220762757849094),(367,33854018585804027250196524),(374,1035945575865442438),(375,98966516703367),(382,569510449831422221822957453367),(384,1031423832282701990),(385,42373807886897581446713556541943652404),(386,463918596079755319),(387,15053020595190753755202),(389,923326993851793540),(391,2211045120615058287353740191547438),(392,932334193106534532),(394,6375858196),(395,986377388634980484),(396,3763487110841554223108),(397,119860593524899),(406,121510062096436),(407,9445818464106672685228),(410,6510272582),(420,38387453479846891496267846),(421,15369732309),(422,69826371133505),(423,129757741613093),(424,1035950524204638342),(432,62128917159965),(439,1148550411433287887),(443,12148039828),(447,105564391596119),(448,80273342496881),(454,2150158273189152981948456065581074),(456,4501446957881608413234),(466,69521536531968039496376372),(469,936856481008640071),(470,4685945929314257789010),(472,30831261283389435493400582),(479,441403896880578610),(481,1080987620258488526),(482,423388948615282714),(485,53332018872388),(488,72544035688005807867617301),(490,123314603042287727302688797),(493,572010484829167636),(545,508963937866604583),(550,4021845122763840700453),(551,3726688205987186515988),(557,9445818456956357042270),(559,3984965149812410785837),(561,15369273453),(564,119860593524904),(574,172883715414947216924963805186948201988159),(581,1040401338749927479),(586,633902075796053849198806286529),(587,2251609936497483573855380341899308),(591,279807395833728110513388732462),(596,13429734148748914294828),(600,140200619008163),(601,130307430383788),(605,4169432591651031146543),(611,906210194052755325548975734854),(612,311994441502579288907440308268),(614,1153054011261837488),(615,9445818460257039810735),(619,1148541613930717359),(620,4764909575),(621,2576128491062752248309297510203436),(628,797199263834374224),(631,508966138433806404),(632,6510190609),(634,118209580613684),(652,17114095670),(653,69826371084375),(654,954868684588482621),(655,486445941139210300),(656,6510215245),(663,1013431426489106595),(664,125906229469245),(667,69826371108911),(673,62129320009796),(675,633883637795466583818462560413),(676,1751936540138848260),(677,8523276326),(678,1769950940997263366),(679,1787965337157812228),(680,414377898519330836),(681,1751958533056086060),(682,1823994134176776196),(683,1842008532686258180),(684,4169432590551452655684),(686,3252489),(687,572010484829003831),(688,132506252247176),(689,5839020087),(691,3219749),(692,3252517),(694,3350821),(696,3252519),(698,14352044320389790793794),(699,14499618272979467206722),(700,1783483730447679532),(701,1819512527466643500),(702,1842030525603495980),(705,77077323039690006419898420),(706,4169432590551452655652),(708,1153054011731607661),(711,46733808074805),(712,3318085),(715,3252551),(716,3318087),(718,14942340130748496445506),(719,3252585),(720,14610298737421724516418),(721,2990417),(722,80273342496875),(723,92368775725188),(724,277330608654923736974124138512),(725,1026900988382969956),(726,954843394345042004),(728,118211795648564),(729,864771401797632064),(731,1143994578694602878),(732,277331515939669825596911108140),(733,53332153114679),(735,13540387581146570522690),(736,131951194325124),(737,1966243),(738,963850593599782998),(739,819735405523927094),(740,1035908187637710950),(741,657604719426961424),(745,6510272579),(746,4169455102501000355844),(750,1013431976714281105),(752,1153054011127603376),(753,60480052568102),(759,3689691126249694732292),(760,1008886589873487968),(769,56631627628551),(773,59380540940324),(775,117110136438931),(777,6778691661),(778,6174449693),(780,54429382639636),(781,67076987953229),(783,1040401339421220919),(785,9408924951217087725728),(787,62129185767492),(788,125909182669013),(789,7674737322162358231122),(791,7583834157),(792,5704917069),(793,120960574849046),(794,1085493419378909320),(795,1823994134915096582),(796,117108927635518),(797,454892702778163205),(803,468430992873914404),(810,468430991934283783),(816,77077323039681759478710324),(823,262463238002880245957931704342),(827,633898146307475206246034358448),(828,32989040254996),(835,131956765008076),(838,423386197419933718),(839,125906229469332),(846,58337644489923968843964578),(850,8523358268),(852,98966516015159),(854,8523726903),(856,8302034753246813462673),(858,139650191073343),(859,125906699329705),(861,47833118335029),(863,117110136447109),(865,15503523966),(871,69824827506767),(884,67076987822125),(893,15089819494548099997713),(897,7248535643),(899,126459139350633),(901,4362567735),(902,463924093772251215),(903,1080990366620786742),(904,8523595838),(905,8523595831),(906,51682885672982),(907,8855473082259449765940),(908,3689691126247949647876),(910,9408852908468268966048),(911,46733271195701),(912,46733271162933),(913,106115020071060),(914,8523620407),(915,6510329933),(916,247607957346947703477347958790),(917,5838921748),(918,67624126308374),(919,51682885394454),(920,34088551882774),(921,47832917008437),(922,77380660763244850986926135),(923,8523579452),(924,47834259308599),(926,123709488226454),(927,14295670917),(928,495453140528439366),(929,2271904730338006202848682145497134),(930,1153054010859307228),(931,15503483006),(932,4685981959761013784605),(933,8523726942),(934,1026940575633997924),(935,9445818439365111021737),(936,15101239501),(937,47834460618772),(938,8523726910),(939,97315302416439),(940,1013431975707672733),(941,117110941851805),(942,869296994543542434),(943,69826572509246),(944,1035953273654026336),(945,4685968426419525967894),(946,30240126828564),(947,8892344059559182409885),(948,12818325552),(949,262470492037476332793191841836),(950,117110606307475),(951,572019281996005441),(953,32039153918684608174850087),(955,69825498669118),(956,46733808001044),(958,1080989267109158966),(959,8892402623948336406704),(960,819754092590522420),(961,1085473624411127944),(962,62129185718332),(963,47834460635158),(964,15369674916),(965,1076486769141743812),(966,8523358256),(967,3911124121526622322708),(968,51682885427219),(969,131956764934340),(970,32989040255012),(971,32040223973969267557703684),(972,508963939275997220),(973,131956832239721),(974,69823350890544),(975,12818833518),(976,103366241001619),(977,8523710556),(978,9445746397713320378420),(979,1080989267109191734),(980,1824004582758588422),(981,2150190464162982029997873553358852),(983,125905088233564),(984,12684574812),(985,50583239663669),(986,67076383940677),(987,46732935602212),(988,59379802611732),(989,4169450606599498072132),(990,869298644079460514),(991,46733270949908),(992,53332018757692),(993,450580),(994,382843355278901268),(995,12148121748),(996,46732801359908),(997,391859351230799900),(998,436895898602283028),(999,69825297104947),(1000,53332622876701),(1001,1324087980348203017),(1002,3691397158),(1003,819754096751525940),(1004,6715317457704702353462),(1005,30240126844950),(1006,14832099425),(1007,391843405627465735),(1008,67077793423452),(1009,3556835333),(1010,6174507059),(1011,50581561843732),(1012,1144031964371361887),(1013,67077793030189),(1014,8523620444),(1015,15905841244),(1016,120960574455877),(1017,4362510384),(1018,4362469405),(1019,8523538497),(1020,69824693108765),(1021,4058752127208035762198),(1022,5839167517),(1023,572024230469492830),(1024,46734747344916),(1025,869298643609600157),(1026,887271255979106364),(1027,6308945939),(1028,123153758814262),(1029,815232903663026213),(1030,314470321470415540720478142508),(1031,77378373722800370482413725),(1032,8523538487),(1033,1085491219550183581),(1034,954846144130785364),(1035,1153045213960839328),(1036,9445746396066401747101),(1037,67077793423420),(1038,7248552027),(1039,72846082535909922618753184),(1041,103366240837765),(1042,8523538494),(1043,103366241058837),(1044,1153054011731746992),(1045,1013430327111630998),(1046,1148541614467629206),(1047,4169432590551519699012),(1048,8855139778500810653716),(1049,2150175606465360032561454028734468),(1050,2150170653798360943369593620054020),(1051,3691421701),(1052,2150183031687485842189613885603844),(1053,132506252263560),(1054,1085494518889906311),(1055,819740898450972726),(1057,963856087936049173),(1058,47832447107091),(1059,4362526749),(1060,12617949317),(1061,1747442840008957956),(1062,486445941139406884),(1063,53332018757661),(1064,382843355748802580),(1065,17614360195764928077450771906454241284),(1066,869291495843684413),(1067,123314603042287727034376258),(1068,64079746868077093224218708),(1069,6510313563),(1070,1144000075715485717),(1071,5704491030),(1072,5704704029),(1073,490942942623146004),(1074,47832917008403),(1075,4161200147),(1076,67075914219597),(1077,123709353795741),(1078,69825498669141),(1079,6510305365),(1080,62126769537041),(1081,696339),(1082,11878801470),(1083,120960574726301),(1084,62129320009764),(1085,963856088674582614),(1086,69822679752751),(1087,1144034165945630846),(1088,62128917282893),(1089,8523595835),(1090,114362364010641),(1091,4161200178),(1092,572019281391935567),(1093,30240126771220),(1094,6510256208),(1096,69826572492860),(1097,144294678971646624732480153884450944811036),(1098,876636),(1099,88859885128367218314625030),(1100,6174507067),(1101,6174498845),(1102,69827176046639),(1103,53332153114677),(1104,69825296998447),(1105,3099395315889445421062),(1106,468430990793400358),(1107,35737819275286),(1109,6174548027),(1110,468430992873758767),(1111,122060220211335),(1112,262473817100029646078455365636),(1113,468430992672825423),(1114,486445941273698372),(1115,8523702366),(1116,21103644601263457654040081686669410348),(1117,418872699906048006),(1118,123156577378391),(1119,8523726935),(1120,1085476375001964680),(1121,69827176439887),(1122,745559),(1123,8523358267),(1124,108312969494662),(1125,532539),(1126,50583239319571),(1127,572017629976780822),(1128,8523620414),(1129,14966317118),(1130,59244043540070734152605789),(1131,963869286773473301),(1132,4362461201),(1133,38387305919408949462474773),(1134,69826370846779),(1135,1080963426908545158),(1136,1315079681447600149),(1137,2271899778577775274351287710793772),(1138,8302016736099391078512),(1139,13288669265),(1140,69823350833199),(1141,981902380337037398),(1142,12684615772),(1143,959381083598143624),(1144,50583642480708),(1145,815232903998644316),(1146,959366236768223379),(1147,6510313551),(1148,508963939276161072),(1149,6510329941),(1150,7248289851),(1151,6510329885),(1152,1085473625552068770),(1153,1013431426489106600),(1154,959366236432547868),(1155,869294244891959444),(1156,1080983771162443888),(1157,67625804152854),(1158,114362967720069),(1159,968354193227153462),(1160,712712),(1161,127008492937239),(1162,1026937277233332422),(1163,117111143178387),(1164,123709689569415),(1165,51682885484599),(1166,132504910069896),(1167,1842000837849948164),(1168,5704925213),(1169,132505447014536),(1170,468430992873889839),(1171,67076383744045),(1172,8523538514),(1173,98531513050719486512644174),(1174,33853944789819434383802372),(1176,463906499438460975),(1177,27808614629904193937743932),(1178,468430992672694351),(1179,35738154803217),(1180,6510215247),(1181,15053052129185513586754),(1182,55531511914501),(1183,67077457584181),(1184,1153045214564835488),(1185,69826572509278),(1186,508963939276062780),(1187,9445818459157528420528),(1188,131956697530473),(1189,67959256018281958239479837648251895837),(1190,30830043577577798159613956),(1191,153825244167971893765631483008374060449829),(1192,572024230267854903),(1193,51682885673015),(1194,32945590051500394952376348),(1195,1035953270835454006),(1197,131956831748201),(1198,53332488675408),(1199,8523620417),(1200,1153054011597529264),(1201,508966138433806372),(1202,6510305367),(1203,6174548013),(1204,9445881516150522306720),(1205,69826572509239),(1206,5704802357),(1207,8449478080004202184840),(1208,14765695109),(1209,5704704053),(1210,6510256195),(1211,3557007382),(1212,12818243634),(1213,4362526768),(1214,8523620432),(1215,6510313559),(1216,1153045214363123867),(1217,62129655554115),(1218,8855464075058248974388),(1219,50581092057133),(1220,125908847075476),(1221,8523595841),(1222,3691421725),(1223,468429893160902701),(1224,4362584093),(1225,9445746393866841890961),(1226,1122324),(1227,2435051291319650533380),(1228,1013430876867518624),(1229,5839020054),(1230,810733704968315012),(1231,9445881516150522241214),(1232,1237012),(1233,869295345141883030),(1234,69826371133527),(1235,15369674900),(1236,3557179421),(1237,53332153114644),(1238,1031430430090764457),(1239,314470623812604946517932359740),(1240,4161200181),(1241,4362584117),(1242,1008926177124515936),(1244,8523276341),(1247,262470492037476332790507159556),(1249,4058752127205888016406),(1250,120410818699412),(1251,8744783610621226983590),(1252,2150173130585465956269840052797468),(1253,4686022496006420889679),(1254,32644834507263269157642261),(1255,119687567288493311217205314),(1256,8523595823),(1257,990909029970133125),(1258,314470321470438058718614994988),(1259,53332018872340),(1260,12953395363),(1261,35737685041172),(1262,47834460635191),(1263,1842008535035191302),(1264,314473646016356425058098823212),(1265,53332018733109),(1266,62128917282833),(1267,34156176199688194714189870),(1268,4095641094161963606038),(1269,32038674276312695781498884),(1270,7248502869),(1271,14966317121),(1272,53332488593477),(1273,279808000370424893023302664236),(1274,8523710524),(1276,7248240693),(1277,8523358261),(1278,17614360195764928077464284904494039061),(1279,88255422209552704338296836),(1280,3959857188),(1281,572024229798355023),(1282,1819482839713095684),(1283,2150158270771006118243477641109550),(1285,508967238012477517),(1286,46734747738163),(1287,47832446869511),(1288,490943490231140372),(1289,712724),(1290,126456119148646),(1291,1153045214564884685),(1292,1220695),(1293,549501284328996941),(1294,12281954406),(1295,132506252263620),(1296,8855450585157538005104),(1298,125351507066948),(1299,508966138500735047),(1300,14610298739071461736514),(1301,1783483730917580844),(1302,247613700556247612757293187076),(1303,7248511027),(1304,8265010639265696841756),(1305,8523702359),(1306,9408852910117267865652),(1307,14905446628856175190060),(1308,968354193227153534),(1310,981897982156128310),(1311,217709476847662),(1312,1035947774888738918),(1313,140200617967670),(1314,9408708777335999340706),(1315,819754093932625941),(1316,1157565304919687264),(1317,1153054009718079599),(1318,59379802447925),(1319,77077322904560024413290656),(1320,5838905373),(1321,92369446248509),(1322,8264902534729476866100),(1323,67623992074276),(1324,1008905279020638229),(1326,508963939276062756),(1330,1144000075715502165),(1332,7859195780442029301853),(1333,8892199938872742838407),(1334,1842018981268070406),(1335,572024230469156911),(1336,490925348289396781),(1337,180229),(1338,4686022496006420889647),(1339,88255274419400942188396548),(1342,69521130771166710578872454),(1343,572010484829167671),(1344,7121298999746992775313),(1345,13959757893),(1346,252566065286988412263367589892),(1347,6510272597),(1348,1013431426018943123),(1349,508966138500735024),(1350,382851049779789829),(1351,30830043577577798159638532),(1352,77379554359464781218594973),(1353,1148550411231551657),(1354,132506520756388),(1355,1008892084881170517),(1356,572013783364001814),(1357,3136216737647807332357),(1358,262471398990104467996261335084),(1359,11812544675),(1360,262474421489161483201370275844),(1361,17614360195764928077432756408097587204),(1362,1080989269927731296),(1364,126459139391593),(1366,51683154124822),(1367,2576128490155799620174094575067180),(1368,1153054009650970799),(1369,92369446412309),(1370,114362498449417),(1372,1144040764491153513),(1374,252559717245803276298761584644),(1375,436899747228983351),(1377,9408920465212465315952),(1378,3763563672035219521540),(1379,508963937866588197),(1380,459414994439020564),(1381,69825095983126),(1382,756683909819277361),(1383,125905088127045),(1384,125351507075175),(1385,67706598199479964506792092),(1388,88258853317462864477716484),(1389,4169432591651232735311),(1392,1080956829100482672),(1394,1035953271506542656),(1395,1080989267780247616),(1396,13960249479),(1397,132505782591621),(1399,8456593462),(1401,7181353014),(1402,572024230268100628),(1403,5704687638),(1404,1031432071169875988),(1405,32039854985043497655132164),(1406,69827176570927),(1407,1153045214095073440),(1409,69822679662614),(1411,3911164657772029132820),(1413,963875880353570880),(1414,18777536198221792417160497933645725740),(1415,869294245563089044),(1416,15503482966),(1418,7858979563675088027685),(1419,15369674915),(1420,50583239294995),(1422,103910023536660),(1423,50583239622676),(1425,9408852905719489896608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57a0b5c0290e31 0x19d20afc2a50a1a 0x2774523865b04aa 0x7bc0b682f505ae) (w 0x5b654a8143059a 0x8ce001853b0465 0x2b435087670ce5 0x1bfc300872b060a)) (q (w 0x1ff400180c50d16 0x26b4056830284ab 0xc140c8872b0b66 0x28f400f80150036) (w 0x2a4c0928a410636 0x17840af80c504aa 0xde407284f9095a 0x19d2092c2330006))) (q (q (w 0x28fa152c00705fa 0x12242cf88a71452 0x1ce418283410df2 0xe0c07280d912a6) (w 0x10ac3b4853885eb 0xa9417a8a3d09a2 0x1c0af80c504aa 0xc26e844b0416)) (q (w 0x4940e681ef02da 0x496119800306f2 0x27c10d8a0d1541 0x1e1c39584710156) (w 0x3641c180e50416 0x5b632086510ca6 0x112c00184dd024a 0x91449b4125818a)))) (q (q (q (w 0x7bc20f845a8467 0xa9217ac54104ab 0x3140b682f50fee 0xc26e844b0416) (w 0x14c433940c5824a 0x7bc350803f053a 0x4960018829039a 0x19cc35b825f14c9)) (q (w 0x39a0b6c63d007e 0x5b435089ad1522 0x39e31e83830322 0x77c26a85e110fd) (w 0x12b40f3896084bf 0x39c12f8124854b 0x57c0018659054a 0x39e062850d018a))) (q (q (w 0x19cc0ef815b0601 0x1964350803f02da 0xc073853b0a82 0xeb4025403f818a) (w 0x82c13c86cf083e 0x39401f852d0a2a 0x112c00184dd0706 0x3bc15f8ab4807f)) (q (w 0x12e3c382d70ea6 0x29b418c8ad1060d 0xf5c1f380f1008e 0x27c1d582bf072a) (w 0xad41a0804b0156 0xde41c187870e2a 0xe072803f0006 0x27b4105845111e1))))) (q (q (q (q (w 0xa01fc0e507ae 0xfb43d1400381a6 0xc1c28a89e71296 0x14a2025c5750b5e) (w 0x29b2062c5170776 0x39e07980f101aa 0x1172092c19508b1 0xc349415f8936)) (q (w 0x14543f0416d8d22 0x8a411382188417 0x97e05b83a08453 0x1d2a152c4711509) (w 0x3217ac33f067a 0x1f7c53980ed0f22 0xf741f2840d01e2 0x67c250889285fb))) (q (q (w 0xc0629485250452 0xc0e17883311229 0x141a182c3f70179 0x7dc0468867045e) (w 0x27fc2b285530a92 0x191c45a802b033a 0x1d640d3408d8892 0x26b43ae8170845f)) (q (w 0x1a4095433f8286 0x1e1c238804c8257 0x39406d884510ca 0x36e0a28178809b) (w 0x153c2ab89cf07a9 0xb9417c4145801a 0xeae24188b48683 0x14821d6c281110d)))) (q (q (q (w 0x1024201830710ae 0x16c433143bb9276 0x129c4c789f48783 0xfb629d874487ab) (w 0x212a0ebc1d70fe9 0x207442b44538aea 0x1a4486445b8936 0xc1c25489ec88bb)) (q (w 0x102c47d446d8b7a 0x12460d089f48913 0x14543d189550a51 0x131602f854e895b) (w 0x10da26aca730019 0x2a1c333452187ca 0x14c628986650006 0x198c11d87f70cc9))) (q (q (w 0x23fc26a45538a62 0x34c50982db100e 0x199226ac335081a 0x19ac32f84d50782) (w 0x135649984368783 0xf022c6c3e5048e 0x19ca1e0c5310a22 0xeca298c5530a1a)) (q (w 0x2644ca455381a6 0x16be5398aa08b3f 0xf8421883230a49 0x34c40385ae8863) (w 0xf4c2dac40d066a 0x198a2dec97f07c2 0x36a2f2c5b111f6 0xe9433940db80d2)))))) (q (q (q (q (q (w 0x1444289850d0cca 0xf0433385310cba 0x149427e80cc874b 0x199a298c9ed0783) (w 0x197c06c82fd12fe 0x181e33383a50cb6 0x181c33285e50ccd 0x1414173862a8bcb)) (q (w 0x1144e1821b0cd6 0x138c41c80d501e2 0xd6c32f849b09be 0x18fc4f285cf00d6) (w 0xcf43c7809f0156 0x19b41ee85e5111a 0x198c1d2865b029e 0x181c33286670b62))) (q (q (w 0x116c4c7891e813f 0x14c427d84870b0a 0x2ac04f85250a56 0x53c446833d0f1e) (w 0xf742f2865f0cda 0x181c33285b10cc6 0x1bec2d4409f8cce 0x1e3c20380d1060e)) (q (w 0x27c0a7888d067a 0x19b42d8866307ba 0x199c1d2865b0cbe 0x27e2f286070cca) (w 0x1004214891b0cc9 0x116e04f83a50cb6 0x7d226fc3a50f01 0x5a20fac70b01a2)))) (q (q (q (w 0x5c40bc816980a2 0x198209fc1e7027e 0xde43c587450596 0x199400186630542) (w 0x27c29d84d10a16 0x137c43a882889c7 0x1974271809f0a76 0x1e8c47e8a9c89bf)) (q (w 0x126414a84c30982 0x196a271c5150eaa 0x14c632e83a50eae 0x14c41bc84e309e5) (w 0x197c336823b0cc6 0x196c137866b013e 0x197426f8673074a 0x1d544f4818e89c7))) (q (q (w 0xe9432d866501b2 0x138c25a8754831f 0x137c339826f031e 0xe9432e865b0cd6) (w 0xf9c1eb8742831f 0x8720bec17d1156 0x5f416f81bb1226 0xa544f78711068e)) (q (w 0x199411d86630eaa 0x19b413785150916 0x197426e865b0cbe 0x5f60c7846b074a) (w 0x63c0be85090ce5 0x63e2a0874482fb 0xfb43a881290cc1 0x7ac414423b813e))))) (q (q (q (q (w 0x134421585390512 0x182411d82a103d7 0x19cc04f817d0a82 0xc28586648477) (w 0x8ec04f86630ce6 0x8ec1d287d68477 0x5f42a087450802 0x16243d14295813e)) (q (w 0x15041408755096a 0xe9432d809f02fa 0xa5419683cf0476 0x8ee25a879e82fb) (w 0xeba14aca35013d 0x126c1d585010762 0x262415f8669130a 0x1cac5078099074e))) (q (q (w 0x27c001866301e2 0x19c433280d9065a 0xcb61d2865b02fa 0x1c721d8c3f70d61) (w 0x14fc08e87a50b06 0x221431f448b813e 0x198c19682950596 0x137e04f86650006)) (q (w 0x197426f83b10d51 0x198c1d2865b0916 0xcb404f86650006 0xe94085865a8917) (w 0x122c2e7817d0ce2 0x283c550894c8217 0xecc462879104fa 0x116c0788a730d1a)))) (q (q (q (w 0x100414a80dd063a 0x199432f866d087a 0x14fc1d2865b065a 0x42e04f810b0cba) (w 0x9f4250872d0a49 0x15542ab857b060e 0x29cc462809b141e 0xec06c80ed01e2)) (q (w 0xfdc19c85e91136 0x19b408583cf0542 0x198c1d2865b0cbe 0x19c404f86650006) (w 0x27e27a867302fa 0x27c1d288110cb5 0x196c38b850f0cca 0x27e04f817d074a))) (q (q (w 0xbe2085c0a70bfd 0x65c24b417d9232 0x1ddc4418727086a 0xa6c352834d1142) (w 0x188c04f429584ea 0xc763de809e8543 0x1ed2196c9ad013d 0x235c33c434d864a)) (q (w 0x18843de8803013e 0x10ac47543a5846a 0x29c58f445b884a 0x214a24bc3e90917) (w 0xb422944df8196 0xf941ee85f289c7 0x1dac0e888e289eb 0x160e13e8a8e8a63))))))) (q (q (q (q (q (q (w 0x162608b89710b65 0x16c656189411211 0x28822e7c3f907e2 0x2bfc22084470846) (w 0xf7449e88b08bcb 0x181e40887088bd3 0x1c22197c4b5065d 0x21f40e046099372)) (q (w 0x9fc0dc84c302a6 0x46c2e785e48373 0x11041b98ac28383 0x17fc08d83f7088e) (w 0x173e00186d1131a 0x16d230bc6eb1492 0xebc27e83890862 0x1b7c30b840d01b2))) (q (q (w 0x1c0437e86090a16 0x253420680de8c2f 0x2b2404e80a901bf 0x7c406c821b036e) (w 0x188e23586bd0e66 0x185c311850f0dbd 0x17fc06389768c47 0x70617381c1105a)) (q (w 0xb9e08d83f70881 0x18ae16583f50c65 0x29240e085cf0dbd 0x182430b86230dd6) (w 0xbc22a892c8383 0x173e3b287b90736 0x1cc410d81b71545 0x205c2d8460983e2)))) (q (q (q (w 0x6f22d8c6eb1492 0x1cfc36841bd87ea 0x8d43b646178006 0x16c438485150a52) (w 0x170408b83cf07de 0x27c00186d10c2e 0x275230bc1c1085e 0xa0429985351136)) (q (w 0x14541d584a7094a 0x16c428787090dfa 0xf3c1f782bf0dea 0x45c48b89a70bfe) (w 0x10bc35e886b0172 0x42c4d080968c47 0xffa1e4c3f10792 0x188c36883c90e46))) (q (q (w 0x29b443483068793 0x55421080ed0a0a 0xa042a587130432 0x1c2437e851501a2) (w 0x242429f83b90a1e 0x1c041e489990bca 0xf2631186d10d7a 0x10043ac810b1061)) (q (w 0x145410c85350a0a 0x34429f87090502 0x179643085fe87ff 0xdcc1ff844707f2) (w 0xf2446f85e487ff 0xf2631186d107fe 0x143c37e81b910a5 0x8fc1cb8505070e))))) (q (q (q (q (w 0x1c043dc8497033e 0x42c2e080230d7a 0x2422011c5ff07d2 0x21220dcc81915fe) (w 0x142c384802304b6 0xf242e0873f0da2 0x70404f86170dbe 0x29b454685568047)) (q (w 0x108420c8869060e 0x219c10c87130a0a 0x14fc38482810a2a 0x21ac36883ff0372) (w 0x6e606886bd0e02 0xafc58181530119 0x269c1d186f50f36 0x34435e87010132))) (q (q (w 0x1c4195423f8dfa 0xfac1a684a50c36 0xf542bd880d0aaa 0x17420c896f0dea) (w 0x11bc23981f70cae 0x3a4389853302a6 0x170c2a588670432 0xa0406886bd0e02)) (q (w 0x1bf411f80718a2a 0x1c242878041013e 0x17fc2f286d10a16 0x6e6020809f0372) (w 0x16c44c083ef00f5 0x1b44303842f1492 0x8c0dc86df0006 0x170c58740238382)))) (q (q (q (w 0xb9617282f08373 0x6e405c839d0b82 0x10ec1f7890909ae 0x1b7a0dcc7510e7e) (w 0xe8404c850b1426 0x55458141b98372 0x34428786fd047e 0x3a211fc8110dbe)) (q (w 0x1c437e40e980be 0x3a408d85ff0a1e 0x6e438488110dbe 0x8fc08e85df01a2) (w 0x1c604f81b90e12 0x1c4368810b01d9 0x704011811b01a2 0x36417e897e8047))) (q (q (w 0x1bac36f81c10d7a 0x35441a40718046 0xe1c1c28029063e 0x1f44076843701e6) (w 0xf7c05387cd109e 0x42e47b8b0681d3 0x1bac28587250e11 0xcfa011c0710046)) (q (w 0x2b4a038c6b70d3a 0x6e612d87bd0546 0x26a412683e50fc9 0x8c2898688847f) (w 0x11c2da83188547 0xbf621a87270676 0x3c453983b3100e 0x103418cc0d312ca)))))) (q (q (q (q (q (w 0x1c0415186df0677 0xbf419a42a38dd6 0x29cc078840d12ca 0x53c208878e85fb) (w 0xe1e05683dd11f6 0x25bc36880b501c9 0xf262e18ae10d7e 0x98c14688250e11)) (q (w 0xffe4bb85fe87bf 0x23d404b809f016e 0xfdc1ff809e88df 0x11bc04983a1161e) (w 0x88c0b085c101a6 0xc36885c31346 0xf7e28986df07be 0x2b621ffc3f704bd))) (q (q (w 0x29cc31b89170ad6 0x2944509809f0c06 0x1e6c22483ff0bfe 0x14444d386fd0dea) (w 0xc36886bd0122 0xf7c06385130dbe 0xfbc0be446f8cae 0x286400186d10742)) (q (w 0x11bc2e08ae100b2 0x195c1ef85130dbe 0xc1452885fe82fb 0xc1e486d1013e) (w 0x5f400885130dbe 0x8c15186890cae 0x117409584b28023 0x15040f7896101b6)))) (q (q (q (w 0x109c1ac402386f2 0xc324417d85c2 0x29f2182c64b0547 0xc2400780690a22) (w 0x144c1bc8305059e 0x10b428482ec859f 0xb3c50b83f513a6 0xde42a08309061a)) (q (w 0x1582167c513001e 0x541f783a70062 0xb8c50f435985a6 0x13dc14f816685c7) (w 0xd441a9844501c6 0x8c00783790a82 0x3e169835905c6 0xd2011c823013d))) (q (q (w 0x111a007c379001e 0x1542071c445078e 0xc3694167815a 0x954151429f8dc2) (w 0x36c25942558a82 0x15040f789610256 0x144c167800f060a 0xafc1a7400f8022)) (q (w 0xc31040db8932 0xc2f9412b8c3a 0xfa43f742cf8bea 0x9540f786c512c2) (w 0xa7c2a082cf060a 0x954548864a84ab 0x2a44151812b0a82 0x1434095854104aa))))) (q (q (q (q (w 0xaec15e82f084ab 0xc6c00d801f05c7 0x13c111434f86f2 0xa1c31a835180a2) (w 0xddc3e3814d0622 0x294404f414d8c1e 0x204c2f38a19029a 0xa9c10f8096829b)) (q (w 0x6b418889c70202 0x12cc0338b0f0312 0x1d1416882f9024e 0x13341aa878b06a6) (w 0x276441489611562 0xde42a0814d03de 0x25e12a834f1026 0x6ac03981630389))) (q (q (w 0x20a44b084b3030a 0x12ca080c54103de 0x14440398495030a 0x14341bc8541034a) (w 0x95404b86290626 0x18a4080864a812f 0x1e8a080c3130a1a 0xd5424c8745079e)) (q (w 0x192c0f7882912c2 0x267a093c6e10a82 0x4044758127051a 0x442a08255012e) (w 0x1b2a04bc513001e 0x1444080c6d90006 0x53604881bd024f 0x13c41e88ef0201)))) (q (q (q (w 0xde40a6830b00b2 0x285c286842c80b3 0xc3418485410203 0x13c3c18304829b) (w 0x251c33b405780ae 0x15c176830503de 0xde42a0805908d6 0x534095814d0612)) (q (w 0x20a4286807280af 0x15040f785111346 0x40402b83050612 0x25c184830d0a26) (w 0x3e0088541001e 0xfac1ec83d50ed5 0x1fb202bca9904f6 0x27e43b5405987ba))) (q (q (w 0x25e3ad809e80e7 0x27d4080c19d0411 0x168c254412b8496 0x19220a6c32306d2) (w 0xa0c3b541638d6e 0x1c441ea818584f6 0x1b2c22484831532 0x34c0b186c90a22)) (q (w 0x58e20986a30d9a 0x58c3ad85130d89 0xe820b1c75b04b6 0x6261e783e5120a) (w 0x179c0d2c06714d5 0xf4c0b185f30312 0x1fb41f083dd07ca 0x1cda0b1c09f0022)))))))) (q (q (q (q (q (q (q (w 0x19320c4c71110aa 0x24410741ab8d7e 0x13c3c1864c843f 0x212410f85f104ab) (w 0x15c388421f8442 0x6e43b084490312 0x244326807114aa 0x1aac20f82550be2)) (q (w 0x240437280c70dce 0x18943de81af04a6 0x6ac04f825b0bee 0x96c2fb87f90d8e) (w 0x88436a821f046a 0x15e04f85130a22 0x18943de89a30c99 0x17c40d2864c8313))) (q (q (w 0x1c43b041a58eda 0x69436380e50c9a 0x189428985110daa 0x15c0c488490312) (w 0x27c007801102c6 0x58e28686ec80af 0xf94289897f0dc1 0x58c12d850d0c02)) (q (w 0xe454386e08313 0x1b820d2c20d0a26 0x58a0d5c0e50a26 0x14340078189034a) (w 0xc4202bc09f00ae 0x78c15341638062 0x191c19382c48313 0xf5440641a58c16)))) (q (q (q (w 0xf841e9874b1106 0x193c3f684130892 0x2aa432c86450ca2 0x1c7a0dcc00f0c9a) (w 0x274394421f846e 0x13fc49f4221840a 0x2f412f838084a7 0x97e122857c84ab)) (q (w 0xb7a143c2530409 0x2ec42c42c58686 0x6b425940bb8be6 0xc1605c8212835b) (w 0x1eea186c4031559 0x2fc48343138936 0x12842984323813e 0x75429588ab0936))) (q (q (w 0x1ce3f58072864f 0x7860f48a4503c1 0x126c28f8b150f31 0xd0e098879483d3) (w 0xf7424d880b0b09 0xd4e5298642869f 0x91e34982470be9 0x21404181a300e9)) (q (w 0x21600d822a80eb 0x68e1fc8a8907e2 0x1b7a042c01f0109 0xaea0afc6d702be) (w 0xe7c4b883cd0126 0x8ae56283ae8127 0x149a126c24d0a4d 0x27ca1aac24b14e2))))) (q (q (q (q (w 0xc8627384eb0642 0x936126849b0d2d 0x17b20ffc1ff0721 0xd02126c69f049a) (w 0x13ba1a0c0851232 0x1a2434186810f4e 0xda61c183ca86b3 0x27a1bbc42308d1)) (q (w 0x78404f425b84b6 0xe46285865883c3 0x10442d484c50b41 0x23ec446886f10e6) (w 0x344078814f14e6 0xf26534809e878f 0x103406e879105f9 0x114406640dd8ca6))) (q (q (w 0x3361c182790a4a 0x33427f82a50435 0x26ac0268787005a 0x1361ee80e506d2) (w 0x3361c880dd0c95 0x37620686530631 0x37413cc5130c95 0x143432040dd8c82)) (q (w 0xbf655980ec854b 0x3721e5c849013d 0x14fc22240cd819a 0x334326811b0cb2) (w 0x10ac0d1871c81bb 0x46c26e865901ba 0x11a206ec0cd0c9a 0x109421581a386e6)))) (q (q (q (w 0xf7e066864d0cb2 0x193432c853f05cd 0x37606e83df019a 0xc173c50b0c95) (w 0x196406e864907bf 0x193206ec0cd0c9a 0x104632c80cd1646 0x196421589030e39)) (q (w 0x33432680030c92 0x192c32c853f088a 0x1046066864d0822 0x1114223842b1205) (w 0x3341ef864c885b 0x1f0c15243df8cb2 0x18dc2bd42a58cb2 0x7dc221804508a3))) (q (q (w 0x221c3e180f1043a 0xa340c9864101a2 0x194c32282630512 0x10940d141938c0a) (w 0x64c07c89030882 0x179c066864d0a7e 0x1924208835b01ba 0x11a207cc65907be)) (q (w 0x25241b9836b0c52 0xf7c32480f90327 0x33432684dd0822 0x37455982a481f3) (w 0xa26284895a8347 0x7a40d2824f026d 0x164c2b589a70c9e 0x26c02f85570aaa)))))) (q (q (q (q (q (w 0x284c4888a730132 0x173432280d314a2 0x1b0c32882e70c92 0x3742f384dd0512) (w 0x33432680f9023a 0x192a06ec6590346 0x10b4324800312d2 0x2acc3e140f986f2)) (q (w 0x3e408d800f0c82 0x196429f80dd0cae 0x27a07cc0cd0c9a 0x14fc0f541a3904e) (w 0x1094315846883d7 0x19240f589030e8a 0x3c32080d101f2 0x193429f80dd0cae))) (q (q (w 0x3363028659019a 0x190406688110c95 0x125206ec4dd001e 0x11a419b833101ea) (w 0xde429680e3088e 0x3d606680dd0a82 0x33414088d3142d 0x190406882fd0c92)) (q (w 0x46c2a084dd001e 0xddc3a240f981ea 0xbf4324890301f2 0x190407a811b01a2) (w 0x3742a084dd001e 0xbe4457806c81eb 0x264c21382e1006a 0x15041bc80dd01ea)))) (q (q (q (w 0x1b63928640806b 0x37632587e90631 0x1c94320850f0371 0xd432684dd0a5a) (w 0x19241e7834b019a 0xd43f6864c81eb 0x192a07ac0f5019a 0x104c32980f50632)) (q (w 0x16406680350c9a 0xd606680350c9a 0x33207ac4550735 0x144c06e406d80da) (w 0x1b4066852d0ca6 0x189c1a5864e80db 0x14043d1834d079e 0x220c1d789e70096))) (q (q (w 0x34c46284bf097a 0x194c32288bf083e 0x14541c780350cae 0x9e406ec0cd00da) (w 0x3343af865081f3 0xa0428781b98cae 0x3e43208035019a 0x3e406e864a81f3)) (q (w 0x169c08b814a81bb 0x1e4c01984af07ea 0xb443c482fb08c2 0x256a019c9490326) (w 0x1f2207cc0350a1e 0x2b42818501089e 0x7ae20982948297 0x195a127c49104d1))))) (q (q (q (q (w 0x9bc3b1426983aa 0xa96435809e852b 0x27a173c26d03e9 0xd4c12180bf817e) (w 0x129c09242fd8c86 0xdce12187e6824b 0x295a1bbc3d30865 0x68414e893f032a)) (q (w 0x4ec04f41a18482 0x836106809e8277 0x27a108c211013d 0x96404f420f841e) (w 0x84e109809e84b3 0x27a061c1fd0185 0x30404f40b98172 0x5060a0809e8183))) (q (q (w 0x27a12bc257013d 0x1a3c04f41438286 0x1046307809e87bf 0x27a216c905013d) (w 0x1cfc04f444390ee 0x1176479809e889f 0x27a230c1fd14b1 0x293c04f446f8d6e)) (q (w 0x124640f809e88e7 0x27a24ac767013d 0x1e8404f44979462 0x5260a4809e8953) (w 0x27a257c8d5013d 0x7f44ce44c5961e 0x45e08b809e899b 0x27a26bc917013d)))) (q (q (q (w 0x51c04f44ef8eda 0x35e0fe80d6828f 0xbba2a8c8df013d 0xcfc04f41fd83fa) (w 0x1c6038809e85df 0x27a19fc589013d 0x2ec04f4305860a 0x27e1a7809e8177)) (q (w 0xb0e16187790c75 0xa601480270f89 0x29c1a7c7c30cf9 0xfa40538b1c8b13) (w 0x168e08d82cf0d8a 0x11bc36b849b001d 0xfa405387b90c96 0xb3c36280af0b12))) (q (q (w 0x1b5a2c4c5a30236 0x1b7c31080710416 0x112425b892a80e3 0x27b453a80728b47) (w 0x1ce28a849b1396 0x61621084190309 0x1ce243861300e5 0x169e36289730cf9)) (q (w 0x3bc1ef839302bd 0x56402080450aa2 0x1dac2b785270336 0x10642bb89e70602) (w 0xb3c24a86df0ebe 0x14140fb892110d2 0x8740dd83470a06 0xa4c29987110432))))))) (q (q (q (q (q (q (w 0x1b1433e86a70db6 0x169c239829f0a2a 0x19f414086210b12 0x16242d38473053e) (w 0x192c33e80d10c42 0x2c454d82088083 0x5662868040808b 0x1b1405880290fc5)) (q (w 0x66e407864a82bf 0x162431086df0a82 0x1b1405782cf0082 0xc060648a28843b) (w 0xe6c1cb83850ba9 0xc0605683010f46 0xe1610e84bd0221 0x1b1435386db0601))) (q (q (w 0xa7c1c2821d02be 0x1b1405680ed02b2 0x10c250816a82b3 0x23343d1839b01e6) (w 0xfa4053885f0e92 0x1374038864a814f 0x57e237864a80e3 0x165c2d185110db1)) (q (w 0x2d424d89cb1452 0x96c038815f0dae 0x1a9c36d80a7059e 0x143414f851509ba) (w 0x1c6362804102b2 0x1244057819b059d 0x10403886df0a82 0x10631086c50b12)))) (q (q (q (w 0x20a43c181c90989 0x3b44bb805d0132 0x7bc2a0862101e2 0x1b7c08d85f501a2) (w 0x1b5a038c00f0cfa 0x10640fb8329061e 0x221c29482ef0842 0x14544dc89f50e26)) (q (w 0x6bc14781c70dc2 0xabc1318235074a 0x188436d8071055a 0x3c33e85410d4e) (w 0x1c632586df03de 0x137424386870dad 0x89c44e8a06814f 0x27d44e584e70e06))) (q (q (w 0x145450d874b0eaa 0x5661b583c2816b 0x13243b582c10a85 0xb04189415f837e) (w 0x126c4f68a9d0ed6 0x66e12b821282d7 0x21e20d7c23904bd 0x137404241c78266)) (q (w 0x108424f421d91ca 0x7dc3e78a6f08ae 0x1bf410c84ff0a06 0x20ec14086ef0f36) (w 0x22bc17483b7018e 0xe8437f82bf0126 0x1a0c316850b073e 0xd2c1dc850f0846))))) (q (q (q (q (w 0xbe2049c513000e 0xe8404885c9115e 0x109c28782e113a6 0x87210cc73d06d6) (w 0x24e3a882190126 0xedc00e803d003d 0x25c426680c30e7a 0x211c19f403d8ea2)) (q (w 0xba40324219885a 0x19410c85c680cb 0x1d1421f8541023e 0x113c200851306f2) (w 0x16542d14219822e 0xeac246849d0aee 0x95e2108419043b 0x442a1896b0ded))) (q (q (w 0x1bd425b829484bf 0x17fa14ac6f70d2e 0xa0410e869f1322 0x1c2210ec4210832) (w 0xa5410e82ad8a86 0x31c00383a904be 0x10042e082e9076e 0x1a2210ec46b0f36)) (q (w 0x874345868104ae 0xafc10c850b0f36 0xea4227839f022e 0x11ac28980070696) (w 0x7f401e42198126 0xf320fec4010432 0x1cf407e831b0846 0x6a07ec0e10576)))) (q (q (q (w 0x866174873d1056 0x10fc2a08065023d 0x47a032c3790e8a 0x151421e844106f6) (w 0x150c38986f6823f 0xafc008846b06b2 0x8641da8065023e 0x142c4b8839f01fa)) (q (w 0x1d4404985130696 0x108c01e406583fa 0x45c048873d003e 0x5e0328751002e) (w 0xf634085430d11 0x26e4032c2ad0ded 0x142c1cf82bf007a 0x144c0498017054a))) (q (q (w 0x864027883b0696 0x2a7a049c75105d2 0x16cc3c68605039a 0x170415d85b71026) (w 0x2f4285839f0126 0x5e1d08017016e 0xeac11e848d0c11 0x81c09981350cf2)) (q (w 0x26e4300409383e2 0x17e2049c093014a 0x17aa049c093131a 0x24e00380930c2a) (w 0x258205ec51513c1 0x1a8207ec54103de 0x6b407e87370e16 0xafc049820f046a)))))) (q (q (q (q (q (w 0x21c28580c70746 0x2444d383cf07ee 0x144c1f7801f0e7a 0x24c208801707ea) (w 0x142c06383a3057e 0xf3c1fb80870a26 0x7c39e8091134e 0x47e00b83f507de)) (q (w 0xafc18281310c8d 0x255c28a87b1035b 0x24c08f868b0d02 0x144c04383f7079e) (w 0x269c063850f0a16 0x1cf404883a3057e 0x5c1fa83ef003e 0x26c4476820e8127))) (q (q (w 0x24c37f86830502 0x143c2858513079e 0xfbc00f873d0122 0x1bf2049c01707ea) (w 0x47e37f86ef0416 0xc4c07f81c10499 0x14a411a82bf035a 0x25ac37a40ff8a2a)) (q (w 0x1e6c15f806501fe 0x24c08f82bf007a 0x31c04889a70746 0x7c285873d0a1e) (w 0xfd41f783cf0a26 0x58a048c01707ee 0x269c049c2f3115e 0xe7404940ff85a2)))) (q (q (q (w 0x58e008869e8127 0x142c01e86ad00c9 0xe8c15f85c301fe 0x1540be84b5023e) (w 0x24c1d182d30b82 0x109c287851301fe 0x5640d3850b0e7a 0xfbc1e785c3010a)) (q (w 0xf6048801707ea 0x244070804f05f1 0xb8439e803d06f2 0x54171404f8a26) (w 0xde4027801b0a5e 0xfbc1fa8091007a 0x20443624017802e 0x226c01789ea807b))) (q (q (w 0x13e24d884d0626 0x168202ac6cd05cd 0x196054854f0e4e 0x19d2042c5230735) (w 0x218c2e740918a22 0x230c3b540938f72 0x3fe0a1846481c3 0xe3c1ee80410da9)) (q (w 0x5f629e8188823f 0x1d20c4caeb05f5 0x80203ac30906e2 0xc740e282a70276) (w 0x2520d6c1ef0a7a 0x11643b28647013a 0x7c422484830f92 0x24d41a28080812b))))) (q (q (q (q (w 0x16042cd81d91256 0x171404385550aae 0x1a403580670bb2 0x4cc09a817300ba) (w 0x5540d680950262 0x178c3a0815102a6 0x1a9c31084830892 0x12d434981ef0cfa)) (q (w 0x1b7c26586d909a6 0x23ac1f989888103 0x3b436285e10132 0x46c06886d5078e) (w 0xe9415589a90bea 0x14f435386db12f2 0x21e33e81f10dbe 0x21c196813f0321))) (q (q (w 0x132c26980810dae 0x1a4c0f7862109a2 0x96c43d40818dbe 0x80429c874f0802) (w 0x2641a740878a7a 0x21c09d82590426 0x21e36f80710daa 0x14e4200813d09ed)) (q (w 0x1b5404381f112f2 0x14f40f7808100e2 0x192c33e86df0d26 0x13fc29340818a1a) (w 0x10dc3264087840a 0xf3c1688112812b 0x42209ac9a70132 0x4d42fb87890262)))) (q (q (q (w 0x4d604c80f28213 0x42431a859f134d 0xc601889a68213 0x4261688109073d) (w 0x4f600d836d05c9 0x26405b81130be1 0x4f41fb83cf134e 0x4241a583fb07e6)) (q (w 0xc40c440b785a2 0x4241a583f3016e 0x2fc4d3403185a2 0xde41fe40b78062) (w 0xaf418582f1073e 0xb4401884d7162e 0xdd457440b7816e 0x52416880b7027a))) (q (q (w 0xd6c04a40b78062 0xc5c57483cf0c52 0xe7c26b8b170292 0x25605b82d10062) (w 0x25407f84ed02ed 0xc5c574805300b6 0x2dc26b8b170292 0xbda018c2d10062)) (q (w 0x269c04c8031132a 0x2e4108403185a2 0x16e0a3822280a7 0xa5a04ac8c50b69) (w 0x145c19340b7849e 0x190c1a987f50a52 0x3fe2f386450ca6 0x192a084c0dd0c85))))))))) (q (q (q (q (q (q (q (q (w 0x422089c0171432 0x10ac084c6590fee 0x5c32583710762 0x1d401b8210827b) (w 0x6a201bc3710106 0x190c1a980ff12ce 0x179c44d86450ca6 0x10fc1e784c500eb)) (q (w 0x181401b835700f2 0x9a201bc3710672 0x19640d9876b0252 0x264446583cf07d6) (w 0x190c03a87f70fea 0x26c02e8037023a 0x231452889110146 0xce432286531426))) (q (q (w 0x192c089813d0bce 0x14ec4cf4037802e 0xfac1ec8aae80eb 0x98c03a86590e6e) (w 0x1fd414b865703a6 0x194c321835303ae 0x3742f383390c8a 0x193a03cc0370b9a)) (q (w 0x4c415f8a5d05a2 0x8d417e8213074e 0x2b3432188710fe6 0xdfc32c81290cae) (w 0x1e41fb80dd0c86 0x5c32580370b9a 0x19640948288806f 0xdc00b864b06fe)))) (q (q (q (w 0x42203cc0dd07ee 0x20e00b864b0252 0xdc041834b1291 0x64c1688ae88107) (w 0x1962019c0331292 0xc41a9836f0e6e 0x20c1e7807901ba 0xe82019c0370066)) (q (w 0x192c0198a191206 0x102418c4033802e 0xde019864d0ca6 0x29cc07880470aad) (w 0xf4c18380d30766 0x194c40384330e4e 0xdc019864d0c8a 0xde019864d081a))) (q (q (w 0x38203cc1eb0cb1 0xf841e98199118e 0x1cdc49f8273053a 0xdda041c5150486) (w 0x104c44140e1880a 0x194c0f5839081ff 0x193401b864b0c8a 0xce06e86430066)) (q (w 0xde322865303d5 0x190c4a180350cad 0x23ec32440dd9316 0x2acc3df41098066) (w 0xcc32485e706a6 0x37606e83908227 0x37409ec0030c95 0xcc32481090c9a))))) (q (q (q (q (w 0xc084864c81bb 0x143c01986490c96 0x59a06ec0dd0ca2 0xe6a084c0ad1422) (w 0x8cc54e413f959e 0x190c463842111b2 0x17343228653006a 0xf7432684010bba)) (q (w 0xcc32483e90bce 0x52621080dc828f 0x128c0a48afd09b5 0x195c25b80b50ebe) (w 0x3743228653028e 0x143c32880330c92 0x108418341478a2a 0xa0c2be81498832))) (q (q (w 0x12dc50d875f044e 0x14a40cf86450ca6 0x1e320c4c7a30a2a 0xde425a84f3039a) (w 0x104c13a864d0eaa 0x62432b80350c86 0x3740a387a30932 0x24aa0a3c50f0ca2)) (q (w 0x14cc0c184fb0b2a 0x7d4320418991ba 0x190c32286530a26 0x51c07c864304ea) (w 0xc45e41478722 0x19240a3864b01ba 0x13fc4c340dd8066 0xc7c0558796828f)))) (q (q (q (w 0x1e3a0c9c395072e 0xf020d6c39b063e 0x22ac203897b0a62 0x194c19e814f12ce) (w 0x3741e7844b0c8a 0xf3c21980330c92 0xf3c21b864101ba 0x143432c41c181ba)) (q (w 0x190a01bc1c1006e 0xa8a01bc03700da 0x1b601b864d0066 0x19242f38a530915) (w 0xfc423441c18066 0xdc32680dd07f2 0x75e036827883a7 0x195c25b8af50ffd))) (q (q (w 0xe5c27e8035019a 0x1b4325850f0ca2 0xcc32480dd079e 0x7640e0864283b3) (w 0x192406e83cf1566 0x194c17341c18066 0x9fc25641d98c8a 0x190c01a80cd0372)) (q (w 0x19040e0810503b2 0x143c06e83cf03ae 0x192457b806d0c96 0x74c39e80c70066) (w 0x1b432580370c9a 0x29344a740378382 0xf742ac85850c5e 0x522036c9490936)))))) (q (q (q (q (q (w 0x184c14b8535035e 0x14543c68755036a 0x191432980c784ea 0xcc32480370c9e) (w 0x142c32c80350c86 0xfc40d3830281bb 0xdc019860507f2 0x2a2c0af84e68293)) (q (w 0x232c14d823313da 0x1734566849b1292 0x191432981490bba 0xdc32780330c92) (w 0x33432180dd0cae 0x23e20a4c4290a5a 0x2b3428786510902 0x193c0a4835b06f6))) (q (q (w 0x190c06e8657006e 0x19320a4c52d019a 0x334321814900da 0x193c32286530a5a) (w 0x195c0198649006e 0x191403c806d81ba 0x12dc09140798ca6 0x143c32841238892)) (q (w 0x190c07c81230293 0x195c036865900f2 0xdc32783a901ba 0x194c32280330c92) (w 0x193c1e7820a80f3 0x12dc0a44123806e 0x194c07c849b016a 0x195c01b864f0c8a)))) (q (q (q (w 0x3e6036865901ba 0x27bc2ee8acd0f19 0x3e432180790c9a 0x1b432c80dd0cae) (w 0x196406e86570246 0x2c4161406d80da 0x2c60cf845e80f3 0x37605587a91409)) (q (w 0xcc324806d0279 0x1c54204804c81f3 0x2a1c326404d81b2 0x1924036864b01f2) (w 0xd4089806d8066 0x193c5298784806b 0xd432b806d006e 0x179c019864907d2))) (q (q (w 0x1d24066403380da 0xd432b80330c86 0xdc327806d0bce 0xa9a019c6530c8a) (w 0x77401940358522 0x1b613b8732806f 0xd22066c3df0065 0x3e617a84c10836)) (q (w 0x1ee2089c46f0065 0xf7433d412387ba 0x5263ec867a827b 0x19fc33d80030cf9) (w 0x6bc44e88e882bf 0x3842ce8307016e 0x26fa05bc51509e2 0x504019419f82aa))))) (q (q (q (q (w 0x5e60bc80328283 0xca09dc13b0065 0x50c019416582ca 0x15040f182ae8287) (w 0x5be0b78032834f 0x1b1a0d7c13b0401 0x121407241b5881a 0x5d60ba80328373)) (q (w 0x265a0e0c7830065 0x3b407980cb01aa 0x74e1a382de8197 0xeaa0b0c1610065) (w 0x57a0ebc4a5069a 0xc6a02ac00700aa 0x16da0ecc423084e 0x169421480c7818e))) (q (q (w 0x14ec06341dd8562 0x3f430881dd0e8a 0xcc42d582b10b4a 0x5c2d682d50666) (w 0x31e01982bb0b82 0xf3c0eec4630f45 0x8cc05e41e3887a 0x231c2e58275017b)) (q (w 0xfa41f380210bba 0x150430881dd079e 0x76428585b703c6 0x17242d680c7059a) (w 0x1704588801706f2 0xea415d88c90562 0xc425980fc818f 0xaec0c385c10066)))) (q (q (q (w 0x1fdc2e240fd8596 0xaec07e8611018e 0x14bc2588074830f 0x1d607e82bb0b82) (w 0xfb409484250635 0xb2c15d85c100ea 0x1d40c385b680eb 0x1d400185ac80eb)) (q (w 0x17a203ac0c70b8a 0x1124459860301ba 0xf741cd40c7833a 0x191c45a80c7015a) (w 0x169458885c90e0e 0x16ac15d82bf0562 0x31e2d680750be2 0x1d42f882bf06d1))) (q (q (w 0x1c1a063c0c70b5a 0x2c4415d40dd9622 0x15dc062837681fb 0x98414e81db0afe) (w 0x23240e24187924a 0x71615d85c1025e 0x61c05b850b0c79 0x12940e286111166)) (q (w 0x191c45a819d0066 0x37407e85c90892 0xafc15885a50702 0x16ac03a85f10576) (w 0x22e205bc0c70b8a 0x145420588c301c2 0x3f60e2803281c3 0x5ca0c3c0d90a31))))))) (q (q (q (q (q (q (w 0x18f40c380f100ba 0x6640d984a501c2 0x18e414e851f039a 0x169407e861104c2) (w 0x4bc46482bf0562 0x17c406385ab0576 0x31e01980b700ea 0x1832070c7470e0d)) (q (w 0x384383861f0a22 0x17c415d80b7018e 0x8d40d140b780ea 0x31e1ee87c10736) (w 0xf7406380ad0735 0x17c446482bf0b5a 0xaec05b8b1700ea 0x2de1bc815880eb))) (q (q (w 0x116a05dc42d0175 0x120456d40c78852 0x35e24980d681c3 0x16e207ec28f02f9) (w 0x1d42574159891a 0x5f6247874282e7 0x114a0c3c48d11c5 0xacc27141998566)) (q (w 0x78e1218286838b 0x131a0fac40b11b5 0xb6407c41fd8906 0x82e00183d081f3) (w 0x180a014c0ab0051 0x79401940ab8892 0x79e0f3803283cb 0xca0f6c1ed0065)))) (q (q (q (w 0x77c01941ef83de 0x1ae035803283bf 0xca033c0670065 0x574019415b82b6) (w 0x1a6034803282bb 0xca0b8c1710065 0x19bc352403382ee 0x5de13780d10f1a)) (q (w 0x86614d866f052d 0xbc210ec3d310b5 0x50c2334223816e 0x16b44da8387044f) (w 0x1d42d280310446 0xc5c18582bd0b82 0x4d41d142338622 0x4d603a888d0b5a))) (q (q (w 0x4d2126c06b1181 0xbdc178805d06b6 0xaf403a8223136a 0x4d618883170616) (w 0xe8a086c2530219 0x1024201858d0176 0xf241c782b10866 0x16ca111c5f100ea)) (q (w 0x7641e78af9031e 0x12643dc83dd0be2 0x4b423284ab015a 0x63e2e080750466) (w 0x3761d480dd0269 0x42422a80850b1d 0x7fc4fa4085815a 0x142c2db85150f46))))) (q (q (q (q (w 0x52c042845908ae 0x2160c785ab01ba 0x4d4096812f02e1 0x200a06ec5c103de) (w 0x3742d9410982b6 0x3740418a3881bb 0x17c2041c5a50562 0x2142d68083002e)) (q (w 0x21640985c08107 0x2940418a130b89 0xdca042c0850042 0x841d380a5079e) (w 0x2142d980750186 0xfdc50c83a68043 0x20c2e280750042 0x17142d2833a8043))) (q (q (w 0x8601085f10106 0x1714001889f0be1 0x8601085ad0106 0x1702041c0b3121d) (w 0x20c02e80750ac2 0xcf406284d48107 0x1fb451c4085886e 0x8404185f102e6)) (q (w 0x21604284328187 0x3160108075044d 0x122406ec5090b6d 0x3142d584830b92) (w 0x171407280030be2 0x20442e240c58186 0x14442e3412d8186 0x172406ec0dd025a)))) (q (q (q (w 0x6644ff412d8906 0x238401380f2825f 0x69404441358042 0x4bc00081350c8e) (w 0x16742ba856b0b16 0x31401085a50562 0x14540eb844907aa 0x4b406e85c901f2)) (q (w 0x8b2000c0c30b8a 0xebc388880701b2 0x146c20a85070986 0x14541ea80010712) (w 0x172422480210b4a 0x30c2e2812d01ba 0x30c46285c48003 0x1ce40eb85ae8113))) (q (q (w 0x169427f850503f2 0x36406e85c90112 0x232097c0c30b8a 0x17c439584f1038a) (w 0xb641268a1f0b96 0x1d42d282b105ae 0x2242e080c50042 0x4bc10d81530caa)) (q (w 0x4b406e85c901b2 0x7f2097c0c30b8a 0xecc1a381d70b7e 0x36409787fb1216) (w 0x2241c085a50562 0x4b406e85c90002 0x88a000c0c30b8a 0x16cc0c682bd143e)))))) (q (q (q (q (q (w 0xe0400085c700ae 0x171401080750b82 0x16ac06285ad0186 0x603a8021044e) (w 0x2a40778027040d 0x2262828a2c80eb 0x30e1cc8325058d 0x3763d48b190aa9)) (q (w 0x3be0f381df0321 0x36439c84750fb5 0xc01e412d8a02 0x8140158138825f) (w 0x60c11e81f31402 0x2a944a2402b8ace 0x11fa09ac6e30dd6 0x24720b9c2eb02ca))) (q (q (w 0x70c0ba418d859a 0x79c0bc418f82f2 0xbc01687648323 0x70e11e8248834b) (w 0x11620ecc8a50405 0x1baa0efc4a70266 0x1b943b084850062 0x92c1a1816e83cf)) (q (w 0x9dc04e805d10a6 0x5440db87c301e2 0x1cc43ed807503de 0x3440f886e70d56) (w 0x1f0a0fcc5090dca 0x80409d81a38346 0x7e60fc81ef054e 0x151a08ec11d03c1)))) (q (q (q (w 0x5400041e18236 0x8200ac01f0036 0x6e00e80130032 0x2da00fc35102dd) (w 0x86222844107de 0x8421584250029 0xcdc00a4021902e 0x2de57f80e3088e)) (q (w 0x19f2071cb0b0d21 0xb9a0fec67b01ca 0x80e10a81ff800e 0x28ba103c9db09bd) (w 0x73c0d88217029a 0x11b42be826b0536 0x53c4b38437067a 0x225445589750866))) (q (q (w 0xef41df414d87ba 0x13d428e8084829f 0x13ec02440858d46 0x48c06d839a8363) (w 0x20a0b3c16701b7 0x20e00e80130032 0xaa205dc0bb0425 0x96c15781e50402)) (q (w 0x2c320e7c53f0236 0x7961e983e10a46 0x24e0f889870125 0x15ea10bc35d1271) (w 0xa42aa899711b2 0x21cc07989db019e 0x5ba10fc21f15ee 0x69438c422382a2))))) (q (q (q (q (w 0xf7404942278092 0x11542f7422d89ba 0x82442883e7033a 0x90c3d981e3008a) (w 0x33c0314045815a 0x3cc10480ed004e 0x1f4c02381d8833b 0x3243d580f10272)) (q (w 0x67404e80a90aaa 0x15ec2ae85690ae2 0x6760d982671456 0x9c16e8619112d) (w 0x676438819c804f 0x78a0ecc25d0a9d 0x432104c1c302b2 0x28ac0ac85690272))) (q (q (w 0x82405481a11196 0xac2bf81db09e2 0x68414e82970366 0x18c44ae402b8486) (w 0x26ac386802d0f2e 0xe0c34d803f06d2 0x1a54242848307ba 0x1a640b680e30d26)) (q (w 0x1a42016c50b008a 0x1aec33d4045810a 0xb434886c50a1a 0xb7444b402d8a16) (w 0x642042c4490156 0x1b9c101410d8276 0x646160882e82b3 0x126c104c0990245)))) (q (q (q (w 0x1b6c1014233813e 0x38c28681fd01ca 0xfc411740e38a16 0x1ac2ee811905f2) (w 0x562041c08306f6 0x640624119829a 0x5e2062c01d0026 0xa7407981cd00ba)) (q (w 0x33411a8099029b 0x1b620acc1430226 0x1caa117c6e50b76 0x8bc24286df0416) (w 0x142c071850d0e1e 0x8be24186d68417 0x1b62026c03f0099 0x1d844ab804d045e))) (q (q (w 0x23ec19e8192809b 0xf744468383007e 0x464342867f0cfa 0x143426e804d0896) (w 0xfe105850b01c6 0xfc3498a870d29 0xb9c0af403f8a16 0x5b436d86a70a1a)) (q (w 0x142c01f842f0006 0x136286867a807f 0x341c5808b0f21 0x2ac06c872b14e6) (w 0xa7411a821281c7 0x21140a8816f039a 0x3c404c800d00ba 0x3640a1872b14e6)))))))) (q (q (q (q (q (q (w 0x1a8c02684850caa 0x201a08cc1050da2 0x29cc006838b0116 0x38405580d31426) (w 0xb408281190d92 0x142c36286a30d22 0xfc36586d1090a 0x145c1f581988117)) (q (w 0x206c295802f01c2 0x121436686270f32 0x466364849b0892 0x22c2f9851d02b2) (w 0x1b2c348802d0da2 0x22e01f850b0d8a 0x3407782231089 0x283c01281050336))) (q (q (w 0x3c4022809900ba 0x1a8c30e814301da 0xf8c4f8400d81b2 0xc3445981c501c6) (w 0x120c2248a0f011a 0x1b2445380ed01e2 0x1a8c3668691001a 0x154348400d81b2)) (q (w 0x1434362867b001a 0xfc365850b0116 0x4f40b3400d805a 0x36c3db402d815a) (w 0xfe01683dd015a 0xfc33f84610f85 0x85c4378afa807f 0x52c03c819115ee)))) (q (q (q (w 0x1c342867f0d02 0x4401f879b12e6 0x6e436a403f801a 0x142c02040458dca) (w 0x3401f80558006 0x22e0f68a80807f 0x1ac04581090065 0x143401f408d83da)) (q (w 0x36e1ee89e4807f 0x42c03c88b31065 0x3b443980cf0892 0x38e001804080f3) (w 0x3be0f6806b02f1 0x27c27e809913ad 0xf743d386810a4a 0x4ec100808a820b))) (q (q (w 0x26404f82130bb6 0xf744f281050f86 0x8cc2fc408b84b6 0x13d4082889501d2) (w 0x3401f80110116 0x96c0d1408b800e 0x39406d85d8820b 0x121454386d881b7)) (q (w 0xfc0a180ef01b6 0x34008850b008a 0xfe006850b01c6 0x44071808b0089) (w 0x34285803f0f36 0x85c0cf403f8a1a 0x20dc06540458faa 0x70c12581e506ce))))) (q (q (q (q (w 0x112045c4850cf2 0x22c054809d03e2 0x1a8c36683d307c2 0xfc365800d0022) (w 0xfc3e1867a808b 0x14a40d882208117 0x1822065c1f1130e 0x274065823d01a2)) (q (w 0x1144c3808b0152 0x1b1c22586a30d9a 0x1b2c242867b03e2 0x1160068011007e) (w 0x85c2d080c903b1 0x322045c0a9013a 0x22c07680f300c2 0xf4c1f082170b42))) (q (q (w 0xd9c35186cd086e 0x170c146808d0bae 0x1b1c0068011007e 0x8fc2f9408b807e) (w 0xfc36380450116 0x70c1258004808b 0x2722002c6790eca 0x214a045c14f1416)) (q (w 0x22c0658987047a 0xb6423b8005013a 0x4b410d8075036e 0x1b1406c87330e6a) (w 0x1b340f889a90a16 0x4436584850d46 0x11429f842f0896 0xfc026803f001a)))) (q (q (q (w 0x1161f08880800b 0x142c36283150f21 0x12ec429809d10ce 0x71c1d581a513f2) (w 0x121435186cd03e2 0x1b2424d86cb0892 0x34008803f000a 0x1b22002c03f009a)) (q (w 0x44098814310f2 0x34002803f0d96 0x279407785d6809b 0x1b1c026810509ea) (w 0x34008803f000a 0x6d43938094809b 0xc72046c6c70d9a 0x63c109817502ba))) (q (q (w 0x41c22e40958286 0x17404a86c90232 0x36439580f10132 0x73c2f9850b0d8a) (w 0x1b2c2e1867b009a 0xfc00680050022 0x1e434040058a1a 0x2b4003802d12ae)) (q (w 0x4633f86850d06 0xb60bc816902e1 0x8b201fc1ef01fa 0x8d429e81f9015a) (w 0x3400280110e42 0x4600680550a1a 0x1b2c285808d0d89 0x7842f9404d8022)))))) (q (q (q (q (q (w 0x134c399898d04c6 0xde428584f70d8a 0x14f40f7867b009a 0x4400d800d000a) (w 0x6bc01f40118a1a 0x15c29e81ef054e 0xdf4090401b89ba 0xc7426984f71052)) (q (w 0xfe12d853d0542 0x6a026c0c50c39 0x1400881ef007e 0x16284804d001a) (w 0xa6a006c0ad0245 0x16740738a3700fe 0x854003835f060e 0x80c33f401186c6))) (q (q (w 0x3c404e85828037 0x26c406887d514e6 0x37a026c1f10f86 0x2a404e87db036e) (w 0x48a02ac0d90e66 0xc8203cc3dd027e 0x3d4091407f87ae 0x8f444c408d87ba)) (q (w 0x24c410380ec812b 0x20dc33c823703e2 0x4c00c8000818b 0x11dc0454013803a) (w 0x6e373801a8033 0x760e6805d02dd 0x32e0bd818713f1 0x3c404e80cf00c9)))) (q (q (q (w 0xf74369406581e6 0x123c4a88af2819f 0x14dc3b540db8926 0x4c18e40df901a) (w 0x3d6009818a81cf 0xfa02dc01300b5 0x4c0f0403f8026 0x4e009811c81fb)) (q (w 0x662082c3f50029 0xf840e24109805e 0x150426780fc8217 0x46629f802081fb) (w 0x3de20b80f70789 0x1a603480670001 0x4761788ae905d9 0x11ea090c96d0d45))) (q (q (w 0x1b82091c4790ee6 0x142c34540818102 0x142c36c413b8cfa 0x108c00a413f8dfe) (w 0xbd40df817c8297 0x10c43a5871107a6 0x145420987ed12fa 0x5661c6844c829f)) (q (w 0x57612584a713e9 0x150427b823b01f9 0x123c4d286e681fb 0x1a84285869282cf) (w 0x1b5428586ec82d3 0x5ee0f889fc82eb 0x2541e981590195 0x32e0f98a0113f2))))) (q (q (q (w 0x56626182830ea9 0x61e36d850b0e09 0x21e1258101010d 0x406076804301e5) (w 0x62e37b850b0dad 0x63e36f850b0e11 0x19ea0c8c2310d65 0x22cc04241938a22)) (q (w 0x8dc0bd419b8892 0x24c410a80070482 0x9940bd419f83e2 0xa7414b8795032a) (w 0x85400380c5033e 0x1f22062c1f11262 0x226056808914ee 0x164406e808f0185))) (q (q (w 0x2242b2856b0a92 0x79c3634089815a 0xa40218088811f 0x10e05680ed01e6) (w 0x142c37680170da5 0x11410e876a8113 0x85c57e8af30fd6 0x6444dc814f01fe)) (w 0x59c19d40c38a2a 0x30e21780c301bb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9798992004),(1,15100207189),(2,2089172),(3,1491011),(6,59380138156085),(7,123708011634800),(8,2150175605558665681360733757341713),(9,9445881507352281227316),(10,14631420108),(11,15101255893),(12,84566322337542999411179609069861907013036668510068764),(13,123157516910657),(14,91270471360521),(15,7010587003509603074183),(16,1153061707440627872),(17,103363288014900),(19,3635421656706043842045700279838135323577073669),(20,46732801024005),(21,4132548109053532315701),(22,1035927981665927332),(24,16175112405),(25,11812520072),(26,77380624270623806024188077),(27,12953460911),(28,139649050722388),(29,62128581353501),(30,963886877013344311),(31,9408924951217624711220),(32,1013427578131193942),(33,54981286182965),(34,7584096333),(36,3837386691972967055367),(37,172882219891450331054649270457350421430318),(38,56079522652213),(39,2292174759936765225167321989218333),(41,117108995416116),(42,252569087675373967477903343637),(43,106115153920052),(44,8523620437),(45,8449478081103512387636),(50,262472608248019525745343111176),(51,1122439),(52,1196169),(53,1187977),(54,47832715681845),(56,1013427576855461974),(57,38387564214362226198855733),(58,29140413759493),(59,8523374642),(60,1031414481131577364),(61,1148541614803345562),(63,18777536198221792527863474875944796204),(64,963839597006733376),(65,1013431976378736785),(66,807225765499196308102884999222),(67,3557138452),(68,118205956489300),(69,1260141845572805977834872408009464410429341724),(70,454916894382923796),(71,1035951066644742228),(72,127006478434358),(73,4132485050409593249812),(74,6174498869),(75,117110941655092),(79,44734424758331830916784180),(80,50583239565331),(83,7896165842426088202326),(85,6913040391),(87,5704687645),(88,468429891147636781),(89,450568),(90,38387564232380474408632386),(91,9445800442560465469600),(92,117107988783156),(93,6936714435726596800540),(94,314467902622544039043173662737),(95,117108525670452),(96,117107988668468),(97,69825834262581),(98,477438189712629813),(99,1148541615004549206),(100,218257487486980),(101,152464114619131264398197162395717780021266),(102,15369142324),(103,1144030862041161821),(107,12885778485),(109,69826169716801),(110,123153825931351),(111,21103644623547587729727411729937678380),(112,508963389520404559),(113,1013427578131193941),(114,6980034645),(115,106115557081140),(116,3911146639523953696797),(119,12953354385),(122,9445746381770133455005),(123,414381199336292381),(124,69825901289551),(125,129757741752484),(126,596756922703607725342692974719),(127,8523620411),(128,163847),(129,47832446976007),(130,1013431426824708302),(132,32039855012066195602448421),(133,262472608211126040897264328725),(134,132502762094644),(135,120410818715796),(136,8523726871),(137,15369470004),(139,120960574447668),(140,1148541614333370528),(142,1035945575999717572),(143,963876429371195477),(144,14227628085),(145,2231327531125884027896671909560364),(146,468429893160804397),(147,1013427578131112038),(148,1148550411231920335),(149,69822545502228),(150,463925193283657781),(151,8301998720046311596087),(154,8855464099247370567740),(155,1315079681447600132),(156,1315106069726666756),(157,100064014549046),(158,954863183070994486),(159,126452293746774),(160,11074052148),(161,15369281588),(162,1260136399559208911929797833244708105307078660),(163,67626139557933),(164,7822239228153448603702),(165,1013432526134952140),(166,90164316045332),(171,32038674285319895036256262),(172,8523669551),(173,12282355879),(174,69825766793261),(175,963886880704430134),(176,12282290311),(177,16107044928),(178,15503515783),(180,105561572687936),(181,18777495633401980466433389290110435372),(182,1013427578131185728),(183,96768164659336),(184,11812520100),(185,15973802119),(186,123153758814294),(187,572015431222042679),(188,11812503688),(189,2150190453584585946956089197428757),(190,277332120254960645426268094510),(193,1769972931565568044),(194,38387305910391853193617452),(195,8456593494),(196,21103725760616665366321801553984733228),(197,125352782102614),(198,132506520756360),(199,131949851967574),(200,6845808707),(201,127007820775478),(204,32039855012066195602448388),(205,807225765499196308103623262262),(206,1260136400722607882226091577840274811526717484),(208,4362510381),(211,8892344059559652221088),(212,18611342091828325807745023915065491460),(213,1144014919122616405),(214,3911124121526823665684),(220,62129319895125),(222,123709353992340),(224,132504104517768),(225,3959857172),(229,56631627399206),(233,33854018585813373099032620),(235,67077122334797),(238,125905088274524),(239,468429893160837165),(241,59377990410260),(244,7858979570274506940476),(245,572015433302425665),(247,16174817457),(250,4685950429614880497685),(253,14646976032994075500562),(254,963886880704495670),(255,100062672199735),(256,140200686117036),(257,7114072119),(260,81920864821333),(262,12617809972),(263,12617678900),(264,11007066164),(265,103365100077108),(267,7584096335),(268,3911007016940120498198),(270,794715),(271,3911092585882997661716),(274,8456421443),(275,17282053281010711813675649563399438354),(276,33539064520726),(277,252566065176379990021716885508),(291,963875883843239997),(296,262462633392378466706752110620),(298,990909026547056753),(300,106115557072948),(301,106115556941876),(312,1751958533525987372),(332,3837386693622905667631),(335,1144038014773264510),(338,123709353599028),(348,1080933736537448515),(354,33854018585800178959499308),(356,1459221260487139332),(367,33854018585804027250196524),(371,58278545989687),(387,15053020595190753755202),(393,508963939276259396),(401,959372834509135924),(407,9445818458605624852591),(410,6510272582),(413,7114334295),(416,8855450585157201887367),(422,8187912261),(426,67073766473773),(432,62128917159965),(439,1148550411433287887),(451,58280626528309),(469,59380540940356),(470,8523276338),(477,15053052129185513529410),(483,4132548107403459575863),(485,12617556020),(490,572014334059495469),(493,572010484829167636),(502,1148550411231936732),(511,123709353599123),(545,120960574529588),(552,262463237744553761984366157830),(558,666594874036551732),(574,172883715414947216924963805186948201988159),(580,69825498636373),(587,8265010621120264962076),(596,103364630306868),(605,4169432591651031146543),(620,4764909575),(628,797199263834374224),(631,117110606028852),(634,116558702321757),(656,6510215197),(673,62129320009796),(677,8523276326),(678,1769950940997263366),(681,6308945990),(682,1823994134176776196),(683,1842008532686258180),(687,572010484829003831),(688,132506252247176),(689,5839020087),(692,3252517),(694,3350821),(696,3252519),(699,14499618272979467206722),(700,1783483730447679532),(701,1819512527466643500),(716,3318087),(718,14942340130748496445506),(720,14610298737421724516418),(724,277330608654923736974124138512),(734,58281029279831),(745,6510272579),(772,17614360195764928077464281604348329988),(777,6778691661),(787,62129185767492),(828,32989040254996),(854,8523726903),(858,139650191073343),(871,69824827506767),(884,67076987822125),(903,1080990366620786742),(904,8523595838),(905,8523595831),(914,8523620407),(917,5838921748),(919,51682885394454),(921,47832917008437),(922,77380660763244850986926135),(923,8523579452),(924,47834259308599),(932,4685981959761013784605),(933,8523726942),(934,1026940575633997924),(938,8523726910),(943,69826572509246),(944,1035953273654026336),(949,262470492037476332793191841836),(951,572019281996005441),(958,1080989267109158966),(959,8892402623948336406704),(964,15369674916),(966,8523358256),(970,32989040255012),(974,69823350890544),(977,8523710556),(979,1080989267109191734),(980,1824004582758588422),(983,125905088233564),(987,46732935602212),(988,59379802611732),(993,450580),(994,382843355278901268),(997,391859351230799900),(1001,1324087980348203017),(1002,3691397158),(1005,30240126844950),(1006,14832099425),(1013,67077793030189),(1014,8523620444),(1016,120960574455877),(1017,4362510384),(1018,4362469405),(1019,8523538497),(1023,572024230469492830),(1024,46734747344916),(1026,887271255979106364),(1027,6308945939),(1028,123153758814262),(1032,8523538487),(1033,1085491219550183581),(1034,954846144130785364),(1038,7248552027),(1042,8523538494),(1051,3691421701),(1052,2150183031687485842189613885603844),(1055,819740898450972726),(1057,963856087936049173),(1059,4362526749),(1062,486445941139406884),(1067,123314603042287727034376258),(1070,1144000075715485717),(1071,5704491030),(1072,5704704029),(1075,4161200147),(1076,67075914219597),(1078,69825498669141),(1080,62126769537041),(1086,69822679752751),(1089,8523595835),(1091,4161200178),(1092,572019281391935567),(1093,30240126771220),(1096,69826572492860),(1098,876636),(1102,69827176046639),(1103,53332153114677),(1105,3099395315889445421062),(1107,35737819275286),(1110,468430992873758767),(1113,468430992672825423),(1115,8523702366),(1117,418872699906048006),(1119,8523726935),(1122,745559),(1123,8523358267),(1125,532539),(1127,572017629976780822),(1128,8523620414),(1139,13288669265),(1157,67625804152854),(1160,712712),(1169,132505447014536),(1171,67076383744045),(1172,8523538514),(1178,468430992672694351),(1183,67077457584181),(1185,69826572509278),(1190,30830043577577798159613956),(1199,8523620417),(1201,508966138433806372),(1205,69826572509239),(1208,14765695109),(1209,5704704053),(1214,8523620432),(1215,6510313559),(1217,62129655554115),(1219,50581092057133),(1220,125908847075476),(1227,2435051291319650533380),(1229,5839020054),(1235,15369674900),(1237,53332153114644),(1239,314470623812604946517932359740),(1241,4362584117),(1244,8523276341),(1250,120410818699412),(1253,4686022496006420889679),(1254,32644834507263269157642261),(1256,8523595823),(1259,53332018872340),(1263,1842008535035191302),(1265,53332018733109),(1267,34156176199688194714189870),(1270,7248502869),(1273,279808000370424893023302664236),(1274,8523710524),(1276,7248240693),(1277,8523358261),(1280,3959857188),(1281,572024229798355023),(1287,47832446869511),(1289,712724),(1290,126456119148646),(1293,549501284328996941),(1294,12281954406),(1298,125351507066948),(1299,508966138500735047),(1305,8523702359),(1313,140200617967670),(1317,1153054009718079599),(1320,5838905373),(1326,508963939276062756),(1334,1842018981268070406),(1337,180229),(1338,4686022496006420889647),(1343,572010484829167671),(1345,13959757893),(1355,1008892084881170517),(1372,1144040764491153513),(1374,252559717245803276298761584644),(1375,436899747228983351),(1379,508963937866588197),(1380,459414994439020564),(1381,69825095983126),(1394,1035953271506542656),(1395,1080989267780247616),(1399,8456593462),(1401,7181353014),(1403,5704687638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x53e300850b0be9 0x1b82026c1910099 0x144409d41678a1a 0x30c09f804d032b) (w 0x2b242b18054809b 0x14369405583e2 0x154577833a833f 0xcea026c0c3009a)) (q (w 0x155a02ac29301ae 0x2b1c27d88570092 0x85400381f106aa 0xc40b14049890a) (w 0x1e5409980490316 0x54c0bd809d0496 0x9dc10e883701da 0x7c406887d5110e))) (q (q (w 0x1c940c38215000e 0x128424282268093 0x24c050839b0a02 0x275c00687b7011a) (w 0x1436980cf015a 0x360f887250092 0x16a4095805f13bd 0x250c06f8065060e)) (q (w 0x25f407f821d07c2 0x72a024c7ed0826 0xad400486af02ae 0x7bc279405f81be) (w 0x5744fa86970932 0x12d4018805f0496 0x250c3a5835b02c6 0x25f407f821d07c2)))) (q (q (q (w 0x2bcc3f681590826 0x13428a8a03001a 0x17c090804880bf 0x3457985151406) (w 0x9c0644049809a 0x9e07680f30202 0x62c0138099134d 0x16842b98595010a)) (q (w 0x85c022859d0aee 0x67c10e8225090a 0x202013caf3070e 0x12409d80270a26) (w 0x32a006c04d001a 0x120c224849b1166 0x4c424c80fb0316 0x28044fc809d07c2))) (q (q (w 0x67c11281c3012a 0x116242819c804f 0x11401584830335 0x15ec0c185990ade) (w 0x6cc4af8225004e 0x35c14e81a1018a 0xa4c12189e31366 0x372006c04d001a)) (q (w 0x26245124027885e 0x201c1e780991146 0x25fc17f872b08e2 0x55419d8335081a) (w 0x9c0cf80d90fb6 0x1cbc03a402b913e 0x1260a38926808b 0x1f42c382850229))))) (q (q (q (q (w 0x201c21a89970a9a 0x3c453980ed05b6 0x174c206818102fe 0xac19d80d3066a) (w 0x154026800d004e 0x1c4349400d801a 0x144433e40278daa 0x1a44007815e8057)) (q (w 0x1b94288867e809b 0xae01586d880ab 0xac00b81930d95 0xac03980428057) (w 0x64400689b900aa 0x17e0f7877e8057 0x19634c850f0d25 0x1c633e80170cf5))) (q (q (w 0x1c405780fd0bd5 0x19400781ef0d06 0x58c4dc805506f2 0x1ffa015c00d0056) (w 0x286c3f582b9030a 0x137425b84850ebe 0x144c36a40558a2a 0x1f64dc867f00e7)) (q (w 0x3c34980170d21 0x46c05b407180e2 0x7bc2a085eb09f2 0x4e2042c379001e) (w 0xafc16b87c50396 0xa43e9856105f2 0x3cc056837900ba 0x70c2bc85690ae2)))) (q (q (q (w 0x1c4056808702b2 0x1540b1807d1372 0x222a014c00d0056 0x46408d85f51086) (w 0x5d4044819f0dc2 0xae00680d115ee 0x59a02ac169032a 0x48a03ec00d0112)) (q (w 0x27b403f89f3115a 0x112424d86130f72 0x21c0e18043090a 0xac09d807d015a) (w 0x25cc09d402b844a 0xac040800f0112 0x5a40ba8055027e 0x61a014c00d0052))) (q (q (w 0xa42478af30d5a 0x15ec26c85548053 0x22dc2a9804506aa 0xadc1c5827b0506) (w 0x24a4412841f0a0a 0x462015c0d30a2a 0x10e34585eb0236 0x2732022c19f143a)) (q (w 0x2641d381e9057e 0x24434c40558936 0x1164048003008a 0xfdc4c480550ded) (w 0x143403ec0990c02 0x1fe0cf804301da 0x26402a89890d2d 0x17b41fb80ed00ab)))))) (q (q (q (q (q (w 0x34c2428a5100fe 0x11440481b9033e 0x40a022c02b14a2 0x2af4564407f81a6) (w 0x124304408d8ac6 0x11dc16c85fd0116 0x14fc08c87350236 0x12140f880750ac6)) (q (w 0x152024c1b9025a 0x1f402485ed07ee 0x6e40cf8485013a 0x242c51380188093) (w 0x18243f584a3130e 0x1cac04e80490dce 0x234242812d0372 0x1f5403a827d00fe))) (q (q (w 0x7c42b1873300da 0xac52880d3008a 0x10e00780428033 0x1340218a430d41) (w 0x10e1d488090006 0x17e40bd848303bd 0x77c0bd40458bfa 0x204c34d869715ca)) (q (w 0x158c2358031008a 0x116056819f025a 0x5ec01881df0dc5 0x67c02286e7011e) (w 0x1cac235812d015a 0x1d413e807f011a 0x158c399806d0faa 0x640b1804303e2)))) (q (q (q (w 0xa40698a510056 0x279c49f4019801a 0x11c1d9890b083a 0x9c42ad80630012) (w 0x1fcc0d0829703a2 0x284c06988c5004a 0xa4c06b89111196 0x6a2004c24310e2)) (q (w 0x232c06981a11336 0x2a414980d70486 0x284c00c8009013a 0x964fd80188013) (w 0xe9c05388050315 0x67c1fb81bd1312 0x34012814f0112 0x26400480190486))) (q (q (w 0xfb2014c0a5015a 0xfdc37081bd018e 0x53c044819f031e 0x64006802913f6) (w 0x29405680990012 0xa44fd81748053 0xa60048019001a 0xfb41b783ef0209)) (q (w 0xb2c063402b8062 0xdbc0158509023a 0xc600b83790062 0x652021c5030245) (w 0x10a022c2430cf2 0x99c0f1820509c2 0xa7414b808703a2 0x1b7c022813f090a))))) (q (q (q (q (w 0x5c37086790062 0x1b4a018c1870486 0x5d40188005043e 0xa40128187044a) (w 0x2600680190012 0x1b3a006c0410d25 0x52a00cc41b1112 0x1ac041818d084e)) (q (w 0xa60dd817c804b 0x1e22018c1870405 0x3da020c0090286 0xc8a021c38907b2) (w 0x283c0a240458012 0x28c07888950136 0x1c1f283610e56 0x11e00480d9042a))) (q (q (w 0x211c024c26d0f95 0x1f0c04c8210809b 0xe3c02440558012 0x4e29f80128093) (w 0x1e8a029c00900a5 0x4a031c4a107d6 0x7407940138012 0x232c228401d8fea)) (q (w 0x10c23e406b9426 0x18e0318515104a 0x1b6002855f0da5 0x1b455f8a7f019d) (w 0x7d41ed406d800a 0x1b433d86850d16 0x1c94369406d800a 0x76a03ac041000a)))) (q (q (q (w 0x29b43d488570b02 0x10dc20781ad0022 0x65c06a83dd0866 0x21b410c829710fa) (w 0x4613780db0f3a 0x1400887050405 0x7aa008c04100ea 0x1b4008813b0d0a)) (q (w 0x2ea008c041000e 0x2427a83e504b6 0x5c40bc805103ba 0x14369814303de) (w 0x10434880090082 0x84c04c807880a3 0x180412d80090286 0x104002870501d2))) (q (q (w 0x1b639286a10012 0x104002800700a2 0x8c00040518022 0x8e004825b0952) (w 0x1a2c020813d0fd9 0x1460208051000a 0x14008806d00e9 0x832036c0070082)) (q (w 0x1d6004814304b6 0xd9c03a8149086d 0x1a240a180ef0ba2 0x1b4008867500a2) (w 0x8a008c0090082 0x50c0f7817900ce 0x2410640238012 0x1b6004821080a3))))))) (q (q (q (q (q (q (w 0x96203cc009041d 0x24109407d8012 0x20e00480be80ff 0x302043c0090171) (w 0x2409b40898012 0x23600480e68117 0xf2a047c00903f5 0x2422140918012)) (q (w 0x256004845c8127 0x94204ec009092d 0x2415240a18012 0x29600481168147) (w 0x15a053c00909dd 0x2404b40578012 0x27e004809e812f 0x13a054c00904b5))) (q (q (w 0x2402d404f8012 0x2b6004814280b7 0x44a057c0090281 0x2406640b78012) (w 0xfe004803e8173 0x74a004c0090219 0x1c443aa8239048a 0x1b9c0ff40bb935e)) (q (w 0xfa43d740bf8022 0x2b401185f70183 0x2fc34a80410d8e 0x1437686eb0a2a) (w 0x5da05fc0410022 0x9bc0038755091e 0x2f61f380bc8187 0x30c1d4818705cd)))) (q (q (q (w 0x30c14f40c5800e 0x31405f8041000a 0xb40e48170818b 0x20e2016c1ef00be) (w 0x221c282886914e6 0x145434d844b01a2 0x5a4020869110ce 0x5542a540c78752)) (q (w 0x5a43aa84c1018e 0x5a434c82810752 0x1c2878379005a 0x152a016c0ad0752) (w 0x14d43aa83470052 0x31401640298a2a 0x4bc006402d817e 0xb40208005053e))) (q (q (w 0x58a016c0bf018a 0x1b7a016c02d018a 0x232c05e40bf8006 0x9434185d104ea) (w 0xfa42f580070a1e 0x19fc34480ad03ba 0xb4020867b0022 0x2f628a80c0804b)) (q (w 0x2b401180c18bd6 0x19ec34480250cea 0x1040af8041005a 0x1a2a011c011005a) (w 0x1040168023000a 0x1d454b81dc8047 0x10436380c30d2a 0x8a012c0ad0022))))) (q (q (q (q (w 0x2f42fd402d92d6 0xb434c86cb00ea 0x143c05680410186 0xf6020803c805b) (w 0xc36d81770019 0x940038041007a 0x13f43d74025805a 0x21740a783e91002)) (q (w 0x1401886a100ea 0x67c05680250082 0x1b82016c0250082 0xc3764031800a) (w 0x67c008802d000a 0xa7a012c041004a 0x7440c4402d800a 0x1e3413a842103aa))) (q (q (w 0x30201ec4b70ede 0x104012867b00ea 0xf433a4075815a 0x143c341870f00ea) (w 0x4ec342802309ba 0x1040af80250752 0x532008c0250022 0x26405b8235015a)) (q (w 0x56c0b840238172 0x1a44012c1ef011a 0x2dc05680410da2 0x4201ec0230022) (w 0x122435040758a26 0x1a4c01e8041000a 0x2dc012869500ea 0x58c0118011015a)))) (q (q (q (w 0x940b640bd8046 0x4405b80ad0082 0x2fc05e80750046 0x9601e8075017a) (w 0x56c0b7881500b5 0x104348808d006e 0x4405c80b7015a 0x47c39b403d8046)) (q (w 0x1b9202dc6930dc2 0x16e02d81b91356 0x16a056c0410009 0x26405b82350a22) (w 0x8c01280110172 0x46056803d00ea 0x10400880e302d9 0x4601e80750046))) (q (q (w 0x2e005808f00ed 0x8e29686b511a1 0x8e01187250ce9 0x6e011801b0d29) (w 0x8e05380910001 0x9604380890001 0xf604480af00d9 0x7aa020c5130035)) (q (w 0x85457980410d4e 0x10600d80730036 0x6c02085130d25 0x17ac3ee80928037) (w 0x1fb2020c5130e4a 0x19ea020c04107ca 0x10602087250a26 0x2cc375805d0381)))))) (q (q (q (q (q (w 0x54404b85f70e92 0x1b8c37386ab0a96 0x1b1c289867f0022 0xca020c01b0082) (w 0x5cc0b284b509d2 0x16602c80408067 0xa2019c0670065 0x1dac1ea84870906)) (q (w 0x221c0fb85030c26 0x6ec38984190842 0x152c14080d1119e 0x1b9c35586e30053) (w 0x10602c80410022 0x19fa02dc74900ad 0x10602c80410a26 0x16602087250da9))) (q (q (w 0x1b6c36b86a700b5 0x16e04b85f50022 0x16c362811f0fd9 0x6c36a80590cfa) (w 0x106408801b8082 0x1a5202cc0dd0035 0x16e00d80590fee 0x16402080570cfd)) (q (w 0x27402d407380b6 0x1aac3a485f70106 0x16437180730dce 0x14443b0405b8022) (w 0x6c02d86c701ca 0x4402c80410cfe 0x10624380e48037 0x4437886af05cd)))) (q (q (q (w 0x7bc52588ce80b3 0x1a5c2a080d10502 0x6c37a837900b2 0x144c34040598022) (w 0x1fdc02c80110dae 0x164007868080b7 0x4400d805b0d2e 0x16e0eb876a80b3)) (q (w 0x22741a384190176 0x9d43c687550e22 0x16428a86e9118e 0x17e1bc805e80e7) (w 0x17a01ac07d0069 0x1d61408755096a 0x1c3aa848f00e5 0x15e203bc26f042a))) (q (q (w 0x232c039889d0016 0x16428a86e90f1a 0x1ce03b8af30017 0x1c356848f0051) (w 0x16c16f4029842a 0x6ec28181f707aa 0xeb424784210832 0x1c35687130a96)) (q (w 0x16e28a8059042a 0x120c00d807500c9 0x16e039805900b6 0x16c03980710035) (w 0x1cc289867480cb 0x12d4088407180b6 0x6c042805f10be 0x17e032807100b6))))) (q (q (q (q (w 0x46c05481a701e9 0x9a032c1ef0a82 0x1b6c00540278526 0x9c02f869300b6) (w 0x9e00d842f00be 0x58c38080770015 0x19d2013c0270017 0x16e01387f71022)) (q (w 0x22fa02fc7f7004d 0x150401a8027065e 0x14b402d81ef0036 0x220c06f40358022) (w 0x16e013841f118a 0x16a038c2b71251 0x11240eb80f907aa 0x16451980710a2a))) (q (q (w 0x2744162405b804e 0x107c45f85531106 0x14041ea4071804e 0x9c02d892900e2) (w 0x144434c402780b2 0xd40138483001e 0x2c02f80590036 0x3e04180788017)) (q (w 0x914051816b0cf5 0x272c2f584bf0472 0x1e9c3a480b513ea 0x6c57986810efa) (w 0x1454003800b09ba 0x9e28980c30022 0x91c0b5800f0d89 0x12fc11a8239048a)))) (q (q (q (w 0x121c05a89f51396 0x145436d86a70526 0x9c36b800b0936 0x1ab4340400f8022) (w 0x9e008800b096e 0x8d401ac13100a1 0x9c24d889112c6 0x143c37740278016)) (q (w 0x1b2a02cc011004e 0x1a0c00d80170052 0x144c01380590a1e 0x9e0b98022802f) (w 0x8d425a84b70db2 0x3424389f5016a 0x3c36d86a70036 0x2c00b86d70936))) (q (q (w 0x3e3fb800d8022 0x4400688110d01 0x2841a680b0802f 0xc21787490096) (w 0x145453a89cb0036 0x2c243800d0936 0x12e519800c8053 0x36456582290051)) (q (w 0x2c24d89f5001e 0x9c3414029801a 0x12d425b802903fa 0x27d411a804b016a) (w 0x2c00b849b090e 0x5e003800d0752 0x25c2fc801900c5 0x1abc37886970d92)))))))) (q (q (q (q (q (q (w 0x6c001800b085e 0x3e008800f001a 0x1e404185110bf5 0x1d2405a84b7024e) (w 0x260c4fa82350096 0x2c007849b090e 0x5c006801b0752 0x4437882e68017)) (q (w 0x3600880070d02 0x2c0c381ff0275 0x120c072804c801f 0x5c34285bc802f) (w 0x43c09480148033 0x20c3458689037a 0x189a00dc00b07ee 0x20c1fb801b0fe2))) (q (q (w 0x5c00c867f0892 0x2ac092806a8033 0x17ac41f87f50532 0x67c00b86850032) (w 0x1124003848301ca 0x36005800f001a 0x9430081610039 0xe403680990106)) (q (w 0x34286800b071e 0x1455c81aa802f 0x342358017033e 0xb9a006c0110016) (w 0x2c003868b0e0a 0x1a41a08254802f 0xffc1fb810f037a 0x12400240198106)))) (q (q (q (w 0x141411587388037 0x26c507894d0436 0x3b407888a714e6 0x6e00380d90036) (w 0x3400d85090d05 0x2852007c017001e 0x3c00685110016 0x2c01c8054801b)) (q (w 0xf1a007c00b0d16 0x1a2c00586c10e0a 0x82404f40178016 0x3c00b84870936) (w 0x5e008800b0dee 0x150c070810912c5 0x2184300401b8936 0x2c00686a100ca))) (q (q (w 0x4fc01a8962803b 0x1bdc384849b0a1e 0x4400686a10152 0xfa43dc40258016) (w 0x94005860110ba 0xb400e87090936 0x1bb4007838f0006 0x2c37b868b002e)) (q (w 0xa2c00f40038022 0x40468161006e 0xe401e805100a6 0xc00686a1033e) (w 0x144c018400f8016 0xe3c00186f70082 0x15c008800b001e 0x2c001800d0d42))))) (q (q (q (q (w 0x3e34d833a8007 0x241004017801a 0xfc01182a700ce 0x5c004c1ef0a7a) (w 0x67c001850b0102 0x5e005800d02c6 0x142c006800f0d25 0x42c52e400f8006)) (q (w 0x4c404a87c3042e 0x20740c380450106 0x2c0c584870936 0xd74084401d8022) (w 0xf942908313109a 0x207400e814f06c2 0x4ec0c384870936 0x3c00b819f0316))) (q (q (w 0xcea00ec0110016 0xcea00fc0110de2 0x22a011c0470bfa 0xec426856d005e) (w 0x17ac1f283bb0626 0x126c04b80230d0a 0x3c00e801f090e 0x2c00b8007033e)) (q (w 0x2940348922801f 0x10ac2128439002a 0x1a5429d802b0042 0x3c0b18009001a) (w 0x2c0cf800d0006 0x5626e80188013 0x1fa00bc03b009d 0x7a44b182350262)))) (q (q (q (w 0x41c0f440198936 0x1cac00ec099012a 0x1a5c57380150bda 0x3434a86930cea) (w 0x2426e800f033e 0x2c00880030a16 0x22ec0838134801b 0x283c04c809b012a)) (q (w 0x36426e80f101da 0x2c00881750dc6 0x3404b867f0bee 0x2c0cf800f0012) (w 0x24d425c84e4801f 0x5c1ec83eb0332 0xeac4b184bb005e 0x56243849b0892))) (q (q (w 0x1a417588e70065 0x64b880a50002 0x53c00a85090db1 0x142c0c5813b030e) (w 0xcaa00ac0110016 0x12841f5806f06ca 0xfbc4e2807a803f 0x7c18383390e9a)) (q (w 0x6f42ab85930592 0x283c04c809b0086 0x36407880ed00c2 0x1bc434085f90bb6) (w 0xe7a003c011000e 0x17ea008c2bf079e 0x3b404c80190a12 0x3b200cc0d9090e)))))) (q (q (w 0x36400c8487003a 0x660098015000e 0xd9400b88ad09d5 0x126c2a1801b0022) (w 0x2a0c18940118086 0x1a0c00083cf0876 0x74075805d0022 0x17ac2e8811901a6)) (q (w 0x1c24380190d0a 0x25c0078013002a 0xc004819f001a 0x6001850d0016) (w 0xc000838f0009 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h16 h20 h28 h36 h44 h58 h59 h60 h62 h64 h76 h79 h92 h100 h108 h116 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1305,Z2382,Z3960⟩,⟨(R (R Z378 u16 16) u136 136),(R u15 Z1572 15),Z2648,Z4057⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 Z1878 37),(R u57 Z2926 57),Z4154⟩,⟨(R u21 Z1057 21),Z2061,Z3550,(R u21 Z1057 21)⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u123 Z1387 123),(R u15 Z2402 15),Z3998⟩,⟨Z469,Z1642,(R u62 Z2767 62),Z4078⟩,⟨(R (R Z825 u76 76) u79 79),(R u37 Z1907 37),(R u62 Z3167 62),(R (R Z825 u76 76) u79 79)⟩,⟨(R u85 Z1103 85),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3665,(R u85 Z1103 85)⟩⟩,⟨⟨Z88,Z1511,(R Z2484 u108 108),(R Z4018 u20 20)⟩,⟨Z505,Z1729,Z2823,Z4101⟩,⟨Z923,(R u37 Z1969 37),Z3310,Z923⟩,⟨(R Z1154 u151 151),(R u37 Z2287 37),Z3823,(R Z1154 u151 151)⟩⟩,⟨⟨(R u12 Z152 12),(R Z1550 u126 126),(R (R (R Z2588 u113 113) u116 116) u122 122),Z4037⟩,⟨(R (R Z559 u76 76) u79 79),(R u100 Z1796 100),Z2863,Z4132⟩,⟨Z970,Z2025,Z3417,Z970⟩,⟨Z1216,(R u62 Z2343 62),Z3917,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2387,Z3984⟩,⟨(R u1 Z408 1),Z1583,(R (R Z2670 u20 20) u36 36),Z4061⟩,⟨Z718,(R u101 Z1889 101),(R u123 (R u121 Z3036 121) 123),Z4164⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),Z3613,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1452 21),Z2414,Z4002⟩,⟨(R u12 Z473 12),(R Z1655 u92 92),Z2776,Z4084⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1913 37),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1108 85),Z2170,Z3689,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1517,(R u57 Z2490 57),(R Z4023 u20 20)⟩,⟨(R u15 (R u12 Z513 12) 15),(R Z1736 u36 36),Z2832,Z4116⟩,⟨Z929,(R u37 Z1974 37),Z3317,Z929⟩,⟨(R u85 Z1168 85),(R u101 Z2311 101),Z3868,(R u85 Z1168 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1557,(R (R Z2592 u113 113) u122 122),Z4042⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),(R u100 Z1800 100),(R (R Z2884 u64 64) u184 184),Z4136⟩,⟨Z988,(R Z2034 u36 36),Z3491,Z988⟩,⟨Z1222,(R u62 Z2348 62),Z3944,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z1338 u89 89) u92 92) u122 122),(R u15 Z2391 15),Z3988⟩,⟨(R u65 Z434 65),(R Z1605 u79 79),(R u37 (R u21 Z2719 21) 37),Z4068⟩,⟨(R u15 Z743 15),(R u101 Z1894 101),(R u123 (R u121 Z3040 121) 123),(R u15 Z743 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2122,Z3639,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1481 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4006⟩,⟨Z479,Z1659,(R Z2803 u126 126),Z4088⟩,⟨Z883,(R u101 Z1936 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z883⟩,⟨(R u21 Z1130 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3746,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1521,Z2553,(R Z4027 u20 20)⟩,⟨(R u15 (R u12 Z518 12) 15),(R u100 Z1752 100),Z2840,Z4120⟩,⟨Z936,(R u101 Z1995 101),Z3322,Z936⟩,⟨Z1191,Z2330,Z3902,Z1191⟩⟩,⟨⟨Z265,(R u15 Z1561 15),Z2604,Z4046⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2907 u116 116),Z4142⟩,⟨(R (R Z1037 u92 92) u116 116),Z2046,Z3501,(R (R Z1037 u92 92) u116 116)⟩,⟨(R u57 Z1239 57),Z2359,Z3948,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u15 Z2398 15),Z3992⟩,⟨Z459,(R (R (R Z1630 u16 16) u64 64) u160 160),Z2753,Z4072⟩,⟨Z818,(R u101 Z1901 101),(R u62 (R u57 Z3112 57) 62),Z818⟩,⟨(R u21 Z1080 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3649,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u62 Z1504 62),Z2465,Z4010⟩,⟨Z495,(R u37 (R u1 Z1678 1) 37),Z2812,Z4092⟩,⟨(R Z906 u20 20),Z1958,(R Z3261 u125 125),(R Z906 u20 20)⟩,⟨(R u21 Z1141 21),Z2276,Z3810,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1537,(R (R Z2563 u58 58) u178 178),(R Z4033 u20 20)⟩,⟨(R u12 Z522 12),Z1782,Z2856,Z4126⟩,⟨(R Z959 u20 20),Z2009,Z3328,(R Z959 u20 20)⟩,⟨(R Z1204 u20 20),(R u62 Z2339 62),Z3908,(R Z1204 u20 20)⟩⟩,⟨⟨Z336,Z1566,(R (R Z2615 u59 59) u179 179),Z4052⟩,⟨(R Z643 u5 5),(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z2911 u116 116),Z4148⟩,⟨(R (R Z1041 u92 92) u116 116),(R u100 Z2054 100),Z3521,(R (R Z1041 u92 92) u116 116)⟩,⟨(R u57 Z1251 57),Z2370,Z3953,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2383,(R Z3981 u20 20)⟩,⟨Z401,(R u15 Z1573 15),(R u60 Z2649 60),Z4058⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1882 37),(R u57 Z2927 57),Z4155⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2067 57),Z3557,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z35,(R (R Z1388 u89 89) u92 92),Z2409,Z3999⟩,⟨(R u12 Z470 12),Z1646,(R u62 Z2768 62),Z4081⟩,⟨Z830,(R u37 Z1908 37),(R u62 Z3178 62),Z830⟩,⟨(R u85 Z1105 85),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3666,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u62 Z1513 62),Z2485,(R Z4019 u20 20)⟩,⟨(R Z506 u76 76),Z1732,Z2824,Z4102⟩,⟨Z924,(R u37 Z1970 37),(R (R Z3311 u124 124) u126 126),Z924⟩,⟨(R u85 Z1156 85),(R u37 Z2290 37),Z3825,(R u85 Z1156 85)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1553,(R (R (R Z2589 u113 113) u116 116) u122 122),Z4039⟩,⟨(R (R Z560 u76 76) u79 79),(R u100 Z1797 100),Z2871,Z4133⟩,⟨Z971,Z2026,Z3447,Z971⟩,⟨Z1217,Z2344,Z3941,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R Z1335 u89 89) u92 92),Z2388,Z3985⟩,⟨(R u1 Z414 1),Z1584,Z2700,Z4064⟩,⟨Z720,(R u101 Z1890 101),(R u123 (R u121 Z3037 121) 123),Z720⟩,⟨(R u85 Z1068 85),(R u57 Z2080 57),Z3632,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1456 21),Z2416,Z4003⟩,⟨(R u12 Z474 12),Z1656,Z2791,Z4085⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1931 u166 166),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1109 85),Z2188,Z3694,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u62 Z1518 62),Z2541,(R Z4024 u20 20)⟩,⟨(R u12 Z515 12),(R u100 Z1749 100),Z2837,Z4117⟩,⟨Z930,(R Z1983 u167 167),Z3318,Z930⟩,⟨(R u85 Z1170 85),(R u101 Z2317 101),Z3899,(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1558,Z2594,Z4043⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R u100 Z1801 100),(R (R Z2885 u64 64) u184 184),Z4137⟩,⟨Z1016,(R u100 Z2042 100),Z3495,Z1016⟩,⟨Z1223,(R u62 Z2349 62),Z3945,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1339 u89 89) u122 122),(R u15 Z2392 15),Z3989⟩,⟨(R u65 Z437 65),Z1606,(R u37 (R u21 Z2720 21) 37),Z4069⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R u101 Z1895 101),(R u123 (R u121 Z3041 121) 123),(R (R (R u15 Z745 15) u16 16) u143 143)⟩,⟨Z1076,Z2135,Z3641,Z1076⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1487 85),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z4007⟩,⟨Z484,(R u37 (R u1 Z1666 1) 37),(R Z2804 u126 126),Z4089⟩,⟨Z901,(R u101 Z1937 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z901⟩,⟨(R u21 Z1131 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3756,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1527,Z2557,(R Z4028 u20 20)⟩,⟨(R u15 (R u12 Z519 12) 15),(R u100 Z1753 100),Z2841,Z4123⟩,⟨Z954,(R u101 Z1996 101),Z3323,Z954⟩,⟨Z1196,(R u62 Z2332 62),Z3904,Z1196⟩⟩,⟨⟨(R Z296 u69 69),Z1562,Z2607,Z4049⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R (R u100 Z1866 100) u108 108),(R Z2908 u116 116),Z4143⟩,⟨(R Z1038 u116 116),(R u100 Z2048 100),Z3505,(R Z1038 u116 116)⟩,⟨(R u57 Z1242 57),Z2362,Z3950,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2399,Z3995⟩,⟨(R u12 Z460 12),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u62 Z2764 62),Z4073⟩,⟨Z819,(R u101 (R Z1904 u69 69) 101),(R u57 Z3117 57),Z819⟩,⟨(R u21 Z1081 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3651,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1506,Z2476,Z4015⟩,⟨Z502,(R u101 (R u65 Z1692 65) 101),Z2813,Z4093⟩,⟨Z920,(R u37 Z1959 37),Z3298,Z920⟩,⟨(R u21 Z1142 21),(R u37 Z2278 37),Z3816,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1538,(R (R Z2565 u58 58) u178 178),Z4034⟩,⟨Z528,Z1785,Z2858,Z4127⟩,⟨Z967,Z2011,Z3351,Z967⟩,⟨(R Z1205 u20 20),Z2340,Z3910,(R Z1205 u20 20)⟩⟩,⟨⟨Z359,(R u15 Z1569 15),(R (R Z2616 u59 59) u179 179),Z4054⟩,⟨Z651,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u57 Z2923 57),Z4149⟩,⟨(R u21 Z1046 21),(R u100 Z2055 100),Z3524,(R u21 Z1046 21)⟩,⟨Z1256,Z2373,Z3954,Z1256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2385,(R Z3982 u20 20)⟩,⟨Z404,Z1575,(R u60 Z2652 60),Z4059⟩,⟨Z671,(R u37 Z1885 37),(R u57 Z2928 57),Z4160⟩,⟨(R u85 Z1060 85),(R u57 Z2070 57),Z3598,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z37 1),Z1447,Z2411,Z4000⟩,⟨(R u12 Z471 12),(R Z1653 u92 92),(R u62 Z2770 62),Z4082⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1910 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1106 85),(R (R Z2168 u105 105) u122 122),Z3668,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u62 Z1515 62),(R Z2486 u108 108),(R Z4020 u20 20)⟩,⟨(R Z507 u76 76),(R Z1734 u36 36),Z2829,Z4114⟩,⟨Z925,(R u37 Z1971 37),(R (R Z3312 u124 124) u126 126),Z925⟩,⟨(R u85 Z1157 85),(R Z2299 u173 173),Z3854,(R u85 Z1157 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1554,(R (R Z2590 u113 113) u116 116),Z4040⟩,⟨(R (R Z561 u76 76) u79 79),(R u100 Z1798 100),(R (R Z2880 u64 64) u184 184),Z4134⟩,⟨Z972,Z2027,Z3488,Z972⟩,⟨Z1219,(R u62 Z2345 62),Z3942,Z1219⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1336 u89 89) u92 92) u122 122),(R u15 Z2389 15),Z3986⟩,⟨(R u1 Z415 1),Z1586,(R u37 (R u21 Z2710 21) 37),Z4065⟩,⟨Z722,(R u101 Z1891 101),(R u123 (R u121 Z3038 121) 123),Z722⟩,⟨(R u85 Z1069 85),Z2086,Z3633,(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1458 21),(R Z2434 u79 79),Z4004⟩,⟨(R u12 Z475 12),(R Z1657 u92 92),Z2792,Z4086⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1933 101),Z3211,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1111 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3703,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u62 Z1519 62),Z2548,(R Z4025 u20 20)⟩,⟨(R u12 Z516 12),(R u100 Z1750 100),Z2838,Z4118⟩,⟨Z932,(R u101 Z1986 101),Z3319,Z932⟩,⟨Z1182,(R (R Z2325 u105 105) u125 125),(R Z3900 u20 20),Z1182⟩⟩,⟨⟨(R Z188 u76 76),(R u15 Z1559 15),Z2600,Z4044⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1817,Z2901,Z4140⟩,⟨Z1027,(R u100 Z2043 100),Z3496,Z1027⟩,⟨Z1225,Z2351,Z3946,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1341,Z2394,Z3990⟩,⟨(R u65 Z443 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u101 (R u85 Z2736 85) 101),Z4070⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),(R u101 Z1896 101),(R u62 (R u57 Z3106 57) 62),(R (R (R u15 Z749 15) u16 16) u143 143)⟩,⟨(R u21 Z1077 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3644,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1500,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z4008⟩,⟨Z491,(R u37 (R u1 Z1672 1) 37),Z2806,Z4090⟩,⟨Z903,(R u101 Z1938 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z903⟩,⟨(R u21 Z1133 21),(R u123 Z2215 123),Z3794,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1529,Z2560,(R Z4029 u20 20)⟩,⟨(R u12 Z520 12),Z1763,Z2842,Z4124⟩,⟨Z956,(R u101 Z1998 101),Z3325,Z956⟩,⟨Z1197,Z2333,Z3905,Z1197⟩⟩,⟨⟨(R Z298 u69 69),(R u15 Z1563 15),Z2610,Z4050⟩,⟨Z618,(R (R u100 Z1867 100) u116 116),Z2909,Z4144⟩,⟨(R (R Z1039 u92 92) u116 116),(R u100 Z2049 100),Z3517,(R (R Z1039 u92 92) u116 116)⟩,⟨(R u57 Z1245 57),Z2366,Z3951,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u15 Z2400 15),Z3996⟩,⟨(R u12 Z462 12),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2765,Z4074⟩,⟨Z823,Z1905,(R u57 Z3118 57),Z823⟩,⟨(R u21 Z1083 21),Z2161,Z3661,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u62 Z1507 62),(R Z2482 u108 108),Z4016⟩,⟨Z503,(R u101 (R u65 Z1698 65) 101),Z2814,Z4095⟩,⟨Z921,(R u37 Z1960 37),Z3299,Z921⟩,⟨(R u21 Z1143 21),(R u37 Z2281 37),Z3817,(R u21 Z1143 21)⟩⟩,⟨⟨Z141,Z1540,(R (R Z2566 u58 58) u178 178),Z4035⟩,⟨(R u15 Z531 15),(R Z1787 u36 36),Z2859,Z4128⟩,⟨Z968,Z2019,Z3353,Z968⟩,⟨Z1213,(R u62 Z2341 62),Z3913,Z1213⟩⟩,⟨⟨Z360,(R u15 Z1570 15),(R (R Z2618 u59 59) u179 179),Z4055⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1875 37),(R u57 Z2924 57),Z4150⟩,⟨(R u21 Z1050 21),(R u100 Z2056 100),Z3525,(R u21 Z1050 21)⟩,⟨Z1288,(R Z2379 u126 126),Z3955,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u15 Z2386 15),Z3983⟩,⟨Z406,Z1580,(R u60 Z2658 60),Z4060⟩,⟨Z690,(R u37 (R Z1888 u5 5) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4161⟩,⟨(R u85 Z1061 85),(R u57 Z2074 57),Z3608,(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1449 21),Z2413,Z4001⟩,⟨(R u12 Z472 12),(R Z1654 u92 92),(R u62 Z2771 62),Z4083⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1911 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1107 85),(R (R Z2169 u108 108) u122 122),Z3670,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u62 Z1516 62),(R Z2487 u108 108),(R Z4021 u20 20)⟩,⟨Z512,(R Z1735 u36 36),Z2830,Z4115⟩,⟨Z927,(R u37 Z1972 37),(R (R Z3313 u124 124) u126 126),Z927⟩,⟨(R u85 Z1166 85),(R u101 Z2304 101),Z3866,(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u15 Z1556 15),(R (R (R Z2591 u113 113) u116 116) u122 122),Z4041⟩,⟨(R (R Z563 u76 76) u79 79),(R u100 Z1799 100),(R (R Z2881 u64 64) u184 184),Z4135⟩,⟨Z985,Z2031,Z3489,Z985⟩,⟨Z1221,(R u62 Z2346 62),(R Z3943 u20 20),Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2390,Z3987⟩,⟨(R u1 Z421 1),Z1588,(R u37 (R u21 Z2716 21) 37),Z4066⟩,⟨Z723,(R u101 Z1892 101),(R u123 (R u121 Z3039 121) 123),Z723⟩,⟨(R u85 Z1073 85),Z2117,Z3635,(R u85 Z1073 85)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1462 21),Z2435,Z4005⟩,⟨Z478,(R Z1658 u92 92),Z2798,Z4087⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),Z3231,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1129,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3742,Z1129⟩⟩,⟨⟨(R u65 Z116 65),(R u62 Z1520 62),Z2551,(R Z4026 u20 20)⟩,⟨(R u15 (R u12 Z517 12) 15),(R u100 Z1751 100),Z2839,Z4119⟩,⟨Z934,(R u101 Z1987 101),Z3321,Z934⟩,⟨Z1190,Z2329,Z3901,Z1190⟩⟩,⟨⟨Z262,Z1560,Z2601,Z4045⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u100 Z1851 100),(R Z2906 u116 116),Z4141⟩,⟨(R Z1036 u92 92),Z2045,Z3500,(R Z1036 u92 92)⟩,⟨Z1226,Z2356,Z3947,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u15 Z2395 15),Z3991⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u101 (R u85 Z2742 85) 101),Z4071⟩,⟨Z817,(R u101 Z1898 101),(R u62 (R u57 Z3111 57) 62),Z817⟩,⟨(R u21 Z1078 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3645,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1501,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z4009⟩,⟨Z492,(R u37 (R u1 Z1677 1) 37),Z2811,Z4091⟩,⟨(R Z904 u20 20),(R u101 Z1939 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z904 u20 20)⟩,⟨(R u21 Z1140 21),(R (R Z2218 u105 105) u108 108),Z3795,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1532,(R (R Z2562 u58 58) u178 178),(R Z4030 u20 20)⟩,⟨(R u12 Z521 12),Z1765,Z2852,Z4125⟩,⟨(R Z957 u20 20),(R u101 Z1999 101),Z3327,(R Z957 u20 20)⟩,⟨Z1202,(R u62 Z2335 62),Z3907,Z1202⟩⟩,⟨⟨(R Z323 u5 5),(R u15 Z1565 15),Z2613,Z4051⟩,⟨(R u15 Z622 15),(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z2910 u116 116),Z4147⟩,⟨(R (R Z1040 u92 92) u116 116),Z2051,Z3519,(R (R Z1040 u92 92) u116 116)⟩,⟨(R u57 Z1248 57),Z2368,Z3952,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1384,(R u15 Z2401 15),Z3997⟩,⟨(R u12 Z463 12),Z1640,Z2766,Z4075⟩,⟨(R (R Z824 u76 76) u79 79),(R u37 Z1906 37),(R u62 Z3166 62),(R (R Z824 u76 76) u79 79)⟩,⟨(R u21 Z1085 21),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3663,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u62 Z1510 62),(R Z2483 u108 108),(R Z4017 u20 20)⟩,⟨Z504,Z1712,Z2815,Z4096⟩,⟨Z922,(R u37 Z1961 37),Z3300,Z922⟩,⟨(R u21 Z1144 21),(R u37 Z2284 37),Z3820,(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z146 12),Z1543,(R (R Z2567 u58 58) u178 178),Z4036⟩,⟨Z532,(R Z1788 u36 36),Z2862,Z4129⟩,⟨Z969,Z2020,Z3384,Z969⟩,⟨Z1215,Z2342,Z3914,Z1215⟩⟩,⟨⟨Z372,Z1571,(R (R Z2643 u113 113) u116 116),Z4056⟩,⟨(R (R Z666 u69 69) u79 79),(R u37 Z1876 37),(R u57 Z2925 57),Z4153⟩,⟨(R u21 Z1052 21),Z2057,Z3546,(R u21 Z1052 21)⟩,⟨Z1293,(R Z2380 u126 126),Z3957,Z1293⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
