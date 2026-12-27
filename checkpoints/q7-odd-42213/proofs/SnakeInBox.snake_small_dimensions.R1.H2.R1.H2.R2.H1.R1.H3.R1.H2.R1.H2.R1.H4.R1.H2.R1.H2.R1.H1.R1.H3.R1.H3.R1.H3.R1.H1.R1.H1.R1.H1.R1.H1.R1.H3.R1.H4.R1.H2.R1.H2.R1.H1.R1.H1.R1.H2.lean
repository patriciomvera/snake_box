import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16644571200) (lf 57349) (lf 57349)) (lf 132503030833297) (lf 118211661586583) (lf 2089087)) (node (lf 13892968591) (lf 35738221977645) (lf 123709890896033) (lf 3424567)) (node (lf 8117414157133615939732) (lf 1859779) (lf 893035) (lf 3539303)) (node (lf 385069) (lf 5302181903) (lf 13577312605488242360368) (lf 139648446742556))) (node (node (node (lf 2483101701) (lf 2031683) (lf 2483101701) (lf 2483101701)) (lf 837768498751226002) (lf 16846135515) (lf 3252619)) (node (lf 12013756563) (lf 139101174472885) (lf 13134568226422340206628) (lf 3293509)) (node (lf 12953329809) (lf 56630687883271) (lf 110016382146554406048989228) (lf 3473779)) (node (lf 11879686309) (lf 7583965261) (lf 2056439) (lf 15435874339))) (node (node (node (lf 11208302727) (lf 126458870415456) (lf 11208302727) (lf 11208302727)) (lf 4228276263) (lf 123709890977949) (lf 3490073)) (node (lf 712727) (lf 8523358271) (lf 13208337187768711561254) (lf 3277139)) (node (lf 1351717) (lf 12175328519692063703106) (lf 69826572574823) (lf 3473791)) (node (lf 7449468967) (lf 1080978823360118928) (lf 16577781975) (lf 14362673238))) (node (node (node (lf 86321394720901) (lf 139653412798566) (lf 86321394720901) (lf 86321394720901)) (lf 8254873627) (lf 69825498701915) (lf 3309867)) (node (lf 12550627475) (lf 175926223028284) (lf 7047274597) (lf 3473761)) (node (lf 10847144907794593103878) (lf 14027432133) (lf 140203773452495) (lf 139647641436176)) (node (lf 35737416605713) (lf 14564237461) (lf 16846119099) (lf 126455917625396)))) (node (node (node (node (lf 1106053) (lf 14362894422) (lf 1106053) (lf 1106053)) (lf 132504104607889) (lf 9076770979996205891734) (lf 1720444884831944766)) (node (lf 6493974569610265067656) (lf 68723839311917) (lf 123709823844512) (lf 3277117)) (node (lf 10805797007) (lf 6778560517) (lf 1941739) (lf 3244399)) (node (lf 1532077) (lf 14027448519) (lf 1085498367919587504) (lf 12080930868))) (node (node (node (lf 9463472261) (lf 17046683715) (lf 9463472261) (lf 9463472261)) (lf 1387141674136125476) (lf 68725987057755) (lf 3350935)) (node (lf 10537312403) (lf 103915996946589) (lf 128108474179749) (lf 3408201)) (node (lf 123705863938193) (lf 127007486173319) (lf 132507057823917) (lf 3219847)) (node (lf 11611185293) (lf 6510223377) (lf 2056419) (lf 16107044899))) (node (node (node (lf 13355835527) (lf 16644833376) (lf 13355835527) (lf 13355835527)) (lf 170427658059798) (lf 15101305037) (lf 3440925)) (node (lf 14429642887) (lf 11732696719620923932718) (lf 131407277777095) (lf 3473751)) (node (lf 99517413531813) (lf 1695939) (lf 69826572574767) (lf 10939924496)) (node (lf 11879702695) (lf 12470404365078690807826) (lf 136905708339416) (lf 1376363))) (node (node (node (lf 112711552868493) (lf 2031851) (lf 112711552868493) (lf 112711552868493)) (lf 12819325107) (lf 69825364451415) (lf 3178801)) (node (lf 1279072875734867994) (lf 12953575601) (lf 136904835916005) (lf 3228003)) (node (lf 127005338427527) (lf 14832738501) (lf 9372026984762366017742) (lf 98966515908636)) (node (lf 11216124826914795126800) (lf 118761350267028) (lf 68726792364093) (lf 16644472884)))) (node (node (node (node (lf 1204359) (lf 15302418532) (lf 1204359) (lf 1204359)) (lf 434227) (lf 16711885015) (lf 140204511772862)) (node (lf 7674638256168252850312) (lf 68723570810909) (lf 1859683) (lf 3408193)) (node (lf 87971266216078) (lf 15369543813) (lf 1941613) (lf 3408241)) (node (lf 1053944579064430754) (lf 13893165199) (lf 1085497268139327664) (lf 1335363))) (node (node (node (lf 13221666949) (lf 126458199326806) (lf 13221666949) (lf 13221666949)) (lf 169328817643556) (lf 53332555702301) (lf 3514795)) (node (lf 12147990677) (lf 7084401006900703232156) (lf 1044961022799544484) (lf 3539273)) (node (lf 303139) (lf 1035945575395639430) (lf 139104127590605) (lf 3441021)) (node (lf 15906218125) (lf 123709085573265) (lf 1859763) (lf 16912449571))) (node (node (node (lf 7305658333200028598407) (lf 15772450916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16711590057) (lf 123709890863261) (lf 3326245)) (node (lf 18790662152) (lf 140200686117039) (lf 9076870068535266394310) (lf 3277149)) (node (lf 125905424130181) (lf 1053962173398220994) (lf 110621361578709332567638062) (lf 9664225296)) (node (lf 12819226791) (lf 14698602707) (lf 8389615675) (lf 16912810108))) (node (node (node (lf 9731956871) (lf 17047576702) (lf 9731956871) (lf 9731956871)) (lf 16845856923) (lf 12913288357382577635406) (lf 3375413)) (node (lf 86322065875085) (lf 1597507) (lf 136904835915945) (lf 3457381)) (node (lf 11342766245) (lf 15906480269) (lf 9372022478413690945710) (lf 117658213859356)) (node (lf 106114751783057) (lf 52232641470535) (lf 1711436585126035516) (lf 13087801408)))) (node (node (node (node (lf 1597587) (lf 1925187) (lf 1597587) (lf 1597587)) (lf 417811) (lf 6376104027) (lf 3162371)) (node (lf 10403094675) (lf 139101174472891) (lf 8634112179769926238370) (lf 3522881)) (node (lf 104463940632718) (lf 6912860231) (lf 68727060930637) (lf 3506545)) (node (lf 3288702989) (lf 6510223439) (lf 811091) (lf 15033172003))) (node (node (node (lf 2617319431) (lf 16644751446) (lf 2617319431) (lf 2617319431)) (lf 12685058213) (lf 12839366271999406604316) (lf 3375385)) (node (lf 188435) (lf 1564735) (lf 61029808365607) (lf 3260747)) (node (lf 1351843) (lf 12101532530699875680264) (lf 8855504637150434525356) (lf 3359103)) (node (lf 4228259887) (lf 132505178579089) (lf 16712130791) (lf 12080971828))) (node (node (node (lf 73733) (lf 15772467302) (lf 73733) (lf 73733)) (lf 16644473000) (lf 16980353181) (lf 3162411)) (node (lf 10537361555) (lf 1581121) (lf 9076870068535266164902) (lf 3318163)) (node (lf 8412490009117514285188) (lf 5436448781) (lf 132507192058031) (lf 126453501706256)) (node (lf 8781505959783715618958) (lf 14564352149) (lf 16980599003) (lf 13087703092))) (node (node (node (lf 113811198713999) (lf 16913465468) (lf 113811198713999) (lf 113811198713999)) (lf 35738222026781) (lf 193520556818524) (lf 3506485)) (node (lf 103914654638229) (lf 811075) (lf 136905372803241) (lf 3408231)) (node (lf 15637749925) (lf 6376005711) (lf 62129722499121) (lf 10469859356)) (node (lf 97318390276241) (lf 1540282755446259734) (lf 139105000063164) (lf 126456722931776))))) (node (node (node (node (node (lf 155655) (lf 138551351017536) (lf 155655) (lf 155655)) (lf 106114751733905) (lf 1108004270019068102) (lf 69826438225983)) (node (lf 1187857) (lf 35738221977629) (lf 123709622460577) (lf 3473719)) (node (lf 8117414157133615939724) (lf 1613893) (lf 909419) (lf 3178861)) (node (lf 10994736881380318609442) (lf 7449862223) (lf 13577312604388730732592) (lf 1376291))) (node (node (node (lf 4630585349) (lf 2031811) (lf 4630585349) (lf 4630585349)) (lf 1482805) (lf 14698569883) (lf 3260675)) (node (lf 14161240211) (lf 106115557073053) (lf 13134550210374361710628) (lf 3342661)) (node (lf 15100813457) (lf 98531217821735768159698950) (lf 110016824868412175078228012) (lf 3252619)) (node (lf 12685025453) (lf 62128917192781) (lf 2023651) (lf 15436374118))) (node (node (node (lf 13355786375) (lf 15033262176) (lf 13355786375) (lf 13355786375)) (lf 4228177943) (lf 16980353243) (lf 3522841)) (node (lf 5838659603) (lf 69823350956079) (lf 13208364209916567142438) (lf 3359063)) (node (lf 55528894341157) (lf 1695949) (lf 62129856897103) (lf 3506559)) (node (lf 4228243471) (lf 1728595) (lf 16712130793) (lf 15033761888))) (node (node (node (lf 95117487743109) (lf 16107044971) (lf 95117487743109) (lf 95117487743109)) (lf 12819341499) (lf 53332690001999) (lf 3326251)) (node (lf 14698373275) (lf 175926223028272) (lf 7584161895) (lf 3490145)) (node (lf 96218610196615) (lf 14832771277) (lf 140203773452463) (lf 10469269532)) (node (lf 62126769446957) (lf 14832672917) (lf 9372081034554964132026) (lf 12080472116)))) (node (node (node (node (lf 1204357) (lf 15033172035) (lf 1204357) (lf 1204357)) (lf 8855301943827497287824) (lf 1108004270018969750) (lf 1720444884026638398)) (node (lf 7674566190327676371080) (lf 68723839311901) (lf 123709823778976) (lf 3277119)) (node (lf 12819112091) (lf 11953940561512599404548) (lf 1958123) (lf 3285391)) (node (lf 1925293) (lf 16040730831) (lf 8892402629997261095088) (lf 12885426211))) (node (node (node (lf 13221568645) (lf 17047249022) (lf 13221568645) (lf 13221568645)) (lf 169328817643570) (lf 53332555816989) (lf 3416479)) (node (lf 12147925139) (lf 139100905971885) (lf 130307497435301) (lf 3424585)) (node (lf 123708011454621) (lf 127008023044231) (lf 139104396091597) (lf 3375485)) (node (lf 15906218149) (lf 7583965201) (lf 2056403) (lf 16107462768))) (node (node (node (lf 11208417415) (lf 138553498501216) (lf 11208417415) (lf 11208417415)) (lf 170428463366166) (lf 16980386013) (lf 3490077)) (node (lf 117657878806662) (lf 12953575611) (lf 128108608413863) (lf 3490135)) (node (lf 95119098552453) (lf 1794255) (lf 69826438291535) (lf 11275468816)) (node (lf 12819243183) (lf 1761491) (lf 2056315) (lf 1925288))) (node (node (node (lf 112711552966797) (lf 16912449643) (lf 112711552966797) (lf 112711552966797)) (lf 12819325083) (lf 69825364418639) (lf 3211569)) (node (lf 10478164998020038606860) (lf 12953559217) (lf 128108608659625) (lf 3375461)) (node (lf 783718705347707014) (lf 15906480325) (lf 9372026984762366017710) (lf 105563585773596)) (node (lf 106114751783081) (lf 120960373522580) (lf 1711436586065690716) (lf 138550545711156)))) (node (node (node (node (lf 1335431) (lf 15435874371) (lf 1335431) (lf 1335431)) (lf 3959857203) (lf 136904298930391) (lf 140204511707326)) (node (lf 7674638256168252833928) (lf 68723570745373) (lf 6913040483) (lf 3440961)) (node (lf 104464343318678) (lf 1026932878448541828) (lf 68727060930661) (lf 3441009)) (node (lf 1417261) (lf 16040714383) (lf 1007715) (lf 1597603))) (node (node (node (lf 13221798021) (lf 14362173526) (lf 13221798021) (lf 13221798021)) (lf 12685058227) (lf 68725987057693) (lf 3547567)) (node (lf 12147925125) (lf 9298023808194401697964) (lf 1062975421309026468) (lf 3162443)) (node (lf 319523) (lf 5436399685) (lf 139104127590573) (lf 3473789)) (node (lf 8707709976289488437388) (lf 132505178595473) (lf 1728691) (lf 16912769148))) (node (node (node (lf 1122313) (lf 16644866148) (lf 1122313) (lf 1122313)) (lf 16711688361) (lf 139103322218653) (lf 3211559)) (node (lf 2293768) (lf 17114341567) (lf 9076870068535266394278) (lf 3211615)) (node (lf 125906229502117) (lf 1679437) (lf 110621361574202983892762670) (lf 13087408144)) (node (lf 16040452263) (lf 14430134419) (lf 8523833435) (lf 17047027838))) (node (node (node (lf 113809185431687) (lf 16644964464) (lf 113809185431687) (lf 113809185431687)) (lf 9224227824150620029082) (lf 1843297) (lf 3391797)) (node (lf 103914386186381) (lf 565315) (lf 136905372803301) (lf 3506533)) (node (lf 11879653543) (lf 8707854109071898083468) (lf 1974385) (lf 123155772080156)) (node (lf 132504104607919) (lf 1540282755446358086) (lf 139105067180253) (lf 117660629778496)))) (node (node (node (node (lf 873787397950718084) (lf 1597547) (lf 873787397950718084) (lf 873787397950718084)) (lf 12550840499) (lf 6241869907) (lf 3187075)) (node (lf 12013707411) (lf 103916399665309) (lf 1876069) (lf 3547567)) (node (lf 10805813393) (lf 6912925767) (lf 68727060930605) (lf 3539313)) (node (lf 7315267629) (lf 7583965263) (lf 811059) (lf 15033720928))) (node (node (node (lf 4764803079) (lf 138552827412566) (lf 4764803079) (lf 4764803079)) (lf 12685058197) (lf 12839492372788972978204) (lf 3408153)) (node (lf 5838659603) (lf 4362592315) (lf 61029808136231) (lf 3293515)) (node (lf 1368227) (lf 1477237857080344584) (lf 9298240007368015970476) (lf 3383707)) (node (lf 7449485359) (lf 132506252353681) (lf 16712130775) (lf 12886278208))) (node (node (node (lf 139273) (lf 131956831289446) (lf 139273) (lf 139273)) (lf 1531963) (lf 139103053652125) (lf 3195179)) (node (lf 12550643867) (lf 35738356260913) (lf 9076870067985174806694) (lf 3375457)) (node (lf 1368103) (lf 6241755205) (lf 140203907735759) (lf 131951059927056)) (node (lf 1450033) (lf 14161584277) (lf 16980598971) (lf 117659824472116))) (node (node (node (lf 11745222791) (lf 17047683198) (lf 11745222791) (lf 11745222791)) (lf 68723839311931) (lf 193520556818512) (lf 3522869)) (node (lf 121508719763613) (lf 1614019) (lf 1117024664621465828) (lf 3424615)) (node (lf 15637815465) (lf 7449747535) (lf 13577312605488510992464) (lf 131951865233436)) (node (lf 132503030833321) (lf 12617996332616565440534) (lf 139104999932092) (lf 12885778496))))) (node (node (node (node (node (lf 548871) (lf 139650862661696) (lf 548871) (lf 548871)) (lf 132504104607913) (lf 972895731106496662) (lf 1720444884832075870)) (node (lf 44533509398537) (lf 68723839311925) (lf 123709823844560) (lf 3506487)) (node (lf 8117414155484147122316) (lf 6778626117) (lf 876643) (lf 3309933)) (node (lf 1433773) (lf 7449731087) (lf 132507057856689) (lf 1376419))) (node (node (node (lf 4630814725) (lf 16912449603) (lf 4630814725) (lf 4630814725)) (lf 33538661834789) (lf 1126020867820241050) (lf 3293443)) (node (lf 7748434236364146507923) (lf 139101174472877) (lf 13134568226422339960868) (lf 3293511)) (node (lf 15101075617) (lf 127008023109831) (lf 139104396091621) (lf 3449251)) (node (lf 15906250925) (lf 53331750395921) (lf 2023635) (lf 1335403))) (node (node (node (lf 10134610055) (lf 15772418144) (lf 10134610055) (lf 10134610055)) (lf 170428463464486) (lf 14832853149) (lf 3277083)) (node (lf 5838659591) (lf 8523341883) (lf 13208364209366475784230) (lf 3408215)) (node (lf 55528894275589) (lf 1679555) (lf 62129856897071) (lf 3539327)) (node (lf 7449600047) (lf 6107619411) (lf 16712130777) (lf 15302197348))) (node (node (node (lf 95118293082253) (lf 16108052592) (lf 95118293082253) (lf 95118293082253)) (lf 12685107379) (lf 69825498701911) (lf 3457327)) (node (lf 981886983818403986) (lf 175926223011888) (lf 7584161893) (lf 3514795)) (node (lf 127005338443943) (lf 15906513101) (lf 131407143362735) (lf 10940022812)) (node (lf 62126769446929) (lf 120960776290500) (lf 2072701) (lf 15772057652)))) (node (node (node (node (lf 1335429) (lf 15033983072) (lf 1335429) (lf 1335429)) (lf 8855301943827363070096) (lf 1108003719927611542) (lf 140204511772910)) (node (lf 7674638247921714299016) (lf 33538661785629) (lf 123709555343520) (lf 3350935)) (node (lf 12819112087) (lf 15369609413) (lf 1925347) (lf 3342703)) (node (lf 1433763) (lf 14027448463) (lf 1085498367919390896) (lf 12886237248))) (node (node (node (lf 13221601413) (lf 123159664394326) (lf 13221601413) (lf 13221601413)) (lf 169328347856932) (lf 68725718605853) (lf 3449251)) (node (lf 99516339626117) (lf 139100905971869) (lf 1062977070778040516) (lf 3457353)) (node (lf 123708011454609) (lf 963883583311200390) (lf 139104396091565) (lf 3391869)) (node (lf 12684992653) (lf 62128917192721) (lf 2056371) (lf 2031651))) (node (node (node (lf 13355901063) (lf 139653010145376) (lf 13355901063) (lf 13355901063)) (lf 12953493673) (lf 15101304989) (lf 3522845)) (node (lf 2293782) (lf 140200686117051) (lf 127008828350631) (lf 3539287)) (node (lf 125905692598437) (lf 1925327) (lf 69826438291503) (lf 98965710602256)) (node (lf 11879702671) (lf 1794259) (lf 8523849851) (lf 16107503728))) (node (node (node (lf 918828892453707908) (lf 16913358972) (lf 918828892453707908) (lf 918828892453707908)) (lf 16845889723) (lf 12913153249393756520526) (lf 3244337)) (node (lf 1279072875734867980) (lf 12953559201) (lf 136905372803303) (lf 3391845)) (node (lf 1035920284480454790) (lf 13758931085) (lf 8855513644349823500462) (lf 10469531676)) (node (lf 97318524493969) (lf 120960776175764) (lf 1711436586065690684) (lf 139650057355316)))) (node (node (node (node (lf 1597575) (lf 15436636262) (lf 1597575) (lf 1597575)) (lf 3557187603) (lf 16711950553) (lf 140204243271870)) (node (lf 1204243) (lf 95509714816837451367415836) (lf 106993846205060452603936802) (lf 3473729)) (node (lf 104464343318670) (lf 1630279) (lf 62129722662989) (lf 3457393)) (node (lf 3288703013) (lf 1071971074416623758) (lf 1007699) (lf 14362001443))) (node (node (node (lf 7231862348606289805445) (lf 15772336214) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12148170917) (lf 68725718491165) (lf 3383707)) (node (lf 810733704834072708) (lf 9298023808194401632412) (lf 1062977070777794724) (lf 3195211)) (node (lf 417827) (lf 1477237857751449668) (lf 130307497500845) (lf 3506557)) (node (lf 1433647) (lf 132506252353741) (lf 1126035161941164210) (lf 17046683683))) (node (node (node (lf 1140924423) (lf 139653278580836) (lf 1140924423) (lf 1140924423)) (lf 12886376616) (lf 16980353229) (lf 3227943)) (node (lf 1269787) (lf 17114325179) (lf 8781695141208057757862) (lf 3244383)) (node (lf 125906229436549) (lf 6241787981) (lf 140203907735783) (lf 117657408552976)) (node (lf 16040583343) (lf 14698569875) (lf 8523833403) (lf 105565196386356))) (node (node (node (lf 11745239183) (lf 138554572243056) (lf 11745239183) (lf 11745239183)) (lf 1548349) (lf 53332690051153) (lf 3424565)) (node (lf 121506572230797) (lf 581699) (lf 132506789388457) (lf 3539301)) (node (lf 11342766217) (lf 1695823) (lf 62129856946225) (lf 125354795368476)) (node (lf 132503030849681) (lf 1540282755446358038) (lf 139105067180221) (lf 123158187999296)))) (node (node (node (node (lf 1089541) (lf 16107044931) (lf 1089541) (lf 1089541)) (lf 12148170899) (lf 6376087635) (lf 3195139)) (node (lf 10403111059) (lf 139100906021045) (lf 59930162274341) (lf 3178821)) (node (lf 12953329821) (lf 5839052807) (lf 68726792429645) (lf 3359091)) (node (lf 7315234853) (lf 62128917192783) (lf 679987) (lf 15301640227))) (node (node (node (lf 4765048839) (lf 139652339056726) (lf 4765048839) (lf 4765048839)) (lf 12148056213) (lf 15101305051) (lf 3424537)) (node (lf 188423) (lf 69823350956091) (lf 13208364209916567371846) (lf 3342667)) (node (lf 1466531) (lf 1477237857751449608) (lf 9298226494919463764140) (lf 3408255)) (node (lf 4228243495) (lf 1080987069898670284) (lf 17114783975) (lf 1376323))) (node (node (node (lf 92918464454791) (lf 16644882534) (lf 92918464454791) (lf 92918464454791)) (lf 4228358203) (lf 9298167940976811278492) (lf 3244331)) (node (lf 14698127515) (lf 1441187619047702576) (lf 1908841) (lf 3408225)) (node (lf 6912598055) (lf 7315497029) (lf 140203907735727) (lf 16644177936)) (node (lf 35737416622097) (lf 14832836805) (lf 17114816731) (lf 123157382692916))) (node (node (node (lf 13892706439) (lf 139654889193596) (lf 13892706439) (lf 13892706439)) (lf 33539064504349) (lf 193520556802128) (lf 3359031)) (node (lf 6936696433977169445004) (lf 1630403) (lf 1080992019110461608) (lf 3457383)) (node (lf 15637749897) (lf 6375989319) (lf 13577312605488510992432) (lf 16644276252)) (node (lf 106114751766673) (lf 119311441748167) (lf 1139548160517701820) (lf 15772155968))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132503030800529) (lf 1108004270019068054) (lf 1720444884832075838)) (node (lf 10035389090457605750792) (lf 35738221912093) (lf 1013430876934635680) (lf 3522871)) (node (lf 8117414157133615890572) (lf 5167947781) (lf 1007723) (lf 3211631)) (node (lf 1417379) (lf 100949364644900102929432590) (lf 1085498367919587536) (lf 12080021539))) (node (node (node (lf 9592613182895642705925) (lf 16913031292) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 1387141674136125476) (lf 1810525) (lf 3326211)) (node (lf 99516339626131) (lf 139101174472861) (lf 130307766132933) (lf 3375433)) (node (lf 106113677893777) (lf 118211393151111) (lf 132507057823949) (lf 3187075)) (node (lf 12684992677) (lf 7584096337) (lf 2023603) (lf 1925283))) (node (node (node (lf 11208351879) (lf 131956428636256) (lf 11208351879) (lf 11208351879)) (lf 170428463464470) (lf 139103053766813) (lf 3391773)) (node (lf 14429642899) (lf 8523341871) (lf 128108608643271) (lf 3424599)) (node (lf 10773132750418740527108) (lf 1794253) (lf 69826572574799) (lf 85771570872336)) (node (lf 91277957943850287122137102) (lf 5839151123) (lf 16712016089) (lf 15436415078))) (node (node (node (lf 112710479126669) (lf 2031723) (lf 112710479126669) (lf 112710479126669)) (lf 12685107355) (lf 69825498701903) (lf 3506479)) (node (lf 1286173) (lf 12953575613) (lf 132506789404901) (lf 3539297)) (node (lf 127004935774343) (lf 14027432077) (lf 140203773255855) (lf 11275567132)) (node (lf 11215908654132681342992) (lf 120960776290452) (lf 68727731888189) (lf 131953475846196)))) (node (node (node (node (lf 1597573) (lf 15301640259) (lf 1597573) (lf 1597573)) (lf 1466419) (lf 15101272279) (lf 1148555360443678910)) (node (lf 7674638256168252850316) (lf 68723570810925) (lf 1013430876934635680) (lf 3375425)) (node (lf 855771900466610318) (lf 13758931077) (lf 2056427) (lf 3375473)) (node (lf 1532079) (lf 16040714439) (lf 1085498367650955440) (lf 548899))) (node (node (node (lf 11074183301) (lf 125358687682646) (lf 11074183301) (lf 11074183301)) (lf 1387141674136125476) (lf 68725987057741) (lf 3457285)) (node (lf 10537312389) (lf 139100905906333) (lf 1062977070778040484) (lf 3490121)) (node (lf 1008911880453062800) (lf 1035941177349128326) (lf 132507057627309) (lf 3416479)) (node (lf 15906349229) (lf 132506252353743) (lf 1859795) (lf 2031779))) (node (node (node (lf 13356032135) (lf 126459138850916) (lf 13356032135) (lf 13356032135)) (lf 16711688373) (lf 139103322218701) (lf 3178789)) (node (lf 18790662152) (lf 12953575599) (lf 131407143297191) (lf 3178845)) (node (lf 125906229469349) (lf 1794243) (lf 110620845065368920025317422) (lf 105562780467216)) (node (lf 16040468655) (lf 1728659) (lf 8389615707) (lf 2031784))) (node (node (node (lf 1171471) (lf 17046683755) (lf 1171471) (lf 1171471)) (lf 12550824091) (lf 12913288357932669026382) (lf 3326257)) (node (lf 121506840682651) (lf 869299194305052832) (lf 132506789404841) (lf 3424613)) (node (lf 1035923583015338118) (lf 15906611405) (lf 9372026984762365821102) (lf 13087506460)) (node (lf 132503030849705) (lf 1761367) (lf 1711436586065559612) (lf 12885450816)))) (node (node (node (node (lf 1335443) (lf 876611) (lf 1335443) (lf 1335443)) (lf 483379) (lf 136354476007638) (lf 1148555360443678910)) (node (lf 10134659219) (lf 106115557187741) (lf 15504023779) (lf 3506497)) (node (lf 104464343285902) (lf 5839118407) (lf 62129722662957) (lf 3482023)) (node (lf 4094042157) (lf 1712209) (lf 1007667) (lf 14362632278))) (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 12148170901) (lf 12839492374438441861196) (lf 3522833)) (node (lf 1237015) (lf 9298010295745849426076) (lf 1892455) (lf 3244363)) (node (lf 811043) (lf 1477224662940811272) (lf 139104127393965) (lf 3539325)) (node (lf 3288719399) (lf 123709085556881) (lf 17114800375) (lf 17046986878))) (node (node (node (lf 73735) (lf 15435915366) (lf 73735) (lf 73735)) (lf 16644571316) (lf 14832738461) (lf 3309863)) (node (lf 1270064576834265106) (lf 17114325167) (lf 9076843046387410583718) (lf 3293535)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 132507192058063) (lf 123154966773776)) (node (lf 16040452239) (lf 14564352197) (lf 17114833147) (lf 12080144436))) (node (node (node (lf 13892722831) (lf 139654083887216) (lf 13892722831) (lf 13892722831)) (lf 35738222026805) (lf 1585320401457348688) (lf 3473717)) (node (lf 121508719730843) (lf 680003) (lf 136904835899561) (lf 3359079)) (node (lf 11879653541) (lf 5436465223) (lf 62129856716849) (lf 126454307012636)) (node (lf 106114751766697) (lf 1540278906820018198) (lf 139105000063196) (lf 125357211287616)))) (node (node (node (node (lf 872488965) (lf 16107724912) (lf 872488965) (lf 872488965)) (lf 12550824083) (lf 8255135771) (lf 3227907)) (node (lf 12013723795) (lf 139100906021021) (lf 13134568226422340206660) (lf 3227973)) (node (lf 15100813469) (lf 56630687948871) (lf 68726792429613) (lf 3391859)) (node (lf 7315234829) (lf 6510223437) (lf 1666398938913718322) (lf 15302156388))) (node (node (node (lf 10134560903) (lf 125359358771296) (lf 10134560903) (lf 10134560903)) (lf 846776247694688404) (lf 139103322218715) (lf 3473689)) (node (lf 5838659591) (lf 4362592303) (lf 13208364209916567371814) (lf 3359055)) (node (lf 1859747) (lf 1477237857751433224) (lf 1957999) (lf 3441023)) (node (lf 3154436111) (lf 1008921229322190992) (lf 17114783959) (lf 1597608))) (node (node (node (lf 92918464454789) (lf 138553901154406) (lf 92918464454789) (lf 92918464454789)) (lf 4094124083) (lf 53332690034775) (lf 3260715)) (node (lf 120409073885339) (lf 1441187619047702576) (lf 62129454243941) (lf 3440993)) (node (lf 6912532487) (lf 7315628109) (lf 132507191861423) (lf 138548129792016)) (node (lf 62126769446959) (lf 14832836757) (lf 17114816699) (lf 125356405981236))) (node (node (lf 113811198697607) (lf 68723570860085) (lf 123709890961617) (lf 3408183)) (node (lf 8117288054694580748428) (lf 1728707) (lf 1925227) (lf 3506535)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 13577312605488510795824) (lf 138548935098396)) (node (lf 132504104607917) (lf 119311441649815) (lf 139104060407996) (lf 131954281152576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfca43fc31b07e5 0x1b7a440c31f08c6 0x1822441c63d0e4a 0xb440c848858b9a) (w 0x165430442d1859a 0x45c0268394910f 0x1bb2444c1cb039e 0x222e38886ed8e5e)) (q (w 0x18e431a86c307f1 0x8aa447c0d1111b 0x16fc20148918422 0x225639d86c29127) (w 0x18e444bc73b0cf9 0x84406682471133 0x2276397872c9137 0x22862f5889f8dba))) (q (q (w 0x181a451c0c10199 0x16ac30648a58a82 0xc418948a78b4a 0x17dc1f283e70a4a) (w 0x18e2454c3cd0bb2 0x22b61fa88ab912a 0x1824457c597048d 0x18c439f86851163)) (q (w 0x22ce36386cb0c5a 0xf9a45ac59d07e9 0x91a45bc5f70b56 0x175c2fb48b98422) (w 0x22f62df84069177 0x1cac45fc73b0e71 0x230e45983f49183 0x101620285a50815)))) (q (q (q (w 0x17ac205c89d0e21 0xa0c11548c58af6 0x16842fb48c78b3a 0xb2c16781909193) (w 0x233624984bc9197 0x17ea323c72f0c8d 0x49440048cf8bae 0x1c9432448d19092)) (q (w 0x1c742cf46498cea 0x1cbc348471d8c6a 0x235639486b491a7 0x1b6a46bc2a1119d) (w 0x236e39c88d98e76 0x49424448dd88f6 0x19d6392867491bf 0x22f2470c6db08f5))) (q (q (w 0x22f63ed87ed0796 0x238e37e87170d91 0x1b0a472c8970ce1 0x1b9437148d991b2) (w 0x19ca474c69711cf 0xb7616e88eb91a6 0x35e20f826101ad 0x1812130c5cd0c09)) (q (w 0x23b61f9841f8b2a 0x17e2477c5cd0c0d 0xb0430448f18bae 0x1a3a47ac5cd11e7) (w 0x1a3c17148f78e76 0x23ee39c863511f3 0x64247ec8970d1d 0x6fc12248ff83ee))))) (q (q (q (q (w 0x84411641bf8386 0x89e10882268387 0x24062db85bb1079 0x17fa481c73b0e1d) (w 0x16b42fc49058a4a 0x242647e82e2920f 0x1aea325c6310c95 0x60c1a086610db2)) (q (w 0xe041c288ec9217 0x60c31486628703 0x198e1e583e6870b 0x45a476c88707e5) (w 0x166c251490d85a6 0x244615685fa921f 0x182a489c5db0321 0x11641f349158a82))) (q (q (w 0x24663978672922f 0x208e3d788230035 0x6a48dc6e50cf1 0x23dc39c491d81b2) (w 0x1bde39d86f691ef 0x109248fc5d30c11 0x113c24249218bb2 0x198633081829247)) (q (w 0x1ce2492c44b119d 0x49448647399206 0x23ee47d88a49207 0x3b2486c88707e9) (w 0x23f417049278866 0x18d433e824891fb 0x19d633a87309253 0xa442f7892b8456)))) (q (q (q (w 0x1c94398492d8866 0x24c633a85ee925f 0x20ba499c4330bdd 0xb041224935895e) (w 0x24e634782e0926f 0x24ee16088fd0489 0xb84469c8d30e59 0x24fe2f085b4927b)) (q (w 0x1c1a4a0c59d0455 0x250e2a7834111aa 0x18c439f86cb11d9 0x91434086850c5a) (w 0x1b1a316c2c108ca 0x23b639f86c78e4a 0x1674479894587e6 0x18b6232862d0b2e))) (q (q (w 0x1b7c4a3c7250d55 0x18324a5c33d1293 0x1c94340494d8bae 0x9144a7c73f0d03) (w 0x1c8c30f49518c12 0x14ea4a9c0070cba 0x255625684b10356 0x255e14e82ab0321)) (q (w 0x11f44acc89f0bdd 0x2576188895492b7 0xfca4afc5930941 0x111c212496188ca) (w 0xb04171444781ba 0x25962cd824492c7 0x6424b3c2110489 0x18224b4c29f055e)))))) (q (q (q (q (q (w 0x18a4313496b91b6 0x1d0c47384768c4f 0x1b2e37286ca8c53 0x1b6c23c496d8d0a) (w 0x25be1f986c30c6a 0x17ba4b8c2c112cd 0xe9c23d49738b9a 0x25de44f847c92eb)) (q (w 0x1cac2f749798bd6 0x23a647482e092f7 0x1f024bec2fd0659 0x9d4177497f84a6) (w 0x24f649e85ee9303 0x8ac4c1c8eb05c1 0x261e1088285130b 0x1b744c4c3a708f9))) (q (q (w 0x2636396898b8c56 0x16241c4852f06a1 0x11e2297c2fd0b1e 0x6942c3495992b2) (w 0x10442e4498f8b1e 0x144428989349323 0x1a44315872d0bda 0x5c43ed828505c2)) (q (w 0xb4c0b587f304a2 0x18542e582b903a2 0x13c09d89910c1a 0x18d433e8966926b) (w 0x264e14282e10d1e 0x1da44cac0650119 0xb8402d828b0e9a 0x18d431c868f01a2)))) (q (q (q (w 0x264c060824b0cfa 0x16c4ca874e932f 0x1dac31a863901a2 0x844125892d0cfa) (w 0x5d44cb87d50182 0x6440b5825102e6 0x177c15c81d105a6 0xe2430686150b96)) (q (w 0xbf4196834d0722 0xfbc027815b0276 0x46c0484935926a 0x133c2668934932f) (w 0x14f249ac5b90996 0x1f9a4c7c587131e 0x5cc29787ff1326 0x143c2ee819104a2))) (q (q (w 0x13c09d816b02b6 0x74416982d50c1a 0x5cc0b549938572 0x264c30a41c98392) (w 0x24d426784cb0b72 0x264e2ef8190926b 0x24ea4ccc8d30bd9 0x1f6c3f98211050a)) (q (w 0x4ec0b5825104a6 0x5943e0499b82b6 0x266e027883d1336 0xfe44cec96d0491) (w 0x11944cfc0c10422 0x1ee43e983151343 0x26960ad824f1347 0x56c18a862d0f75))))) (q (q (q (q (w 0x26964cd89a5134f 0x1f4a4d4c6e50d5d 0x15d42f649a5934a 0x18b44cf87d49357) (w 0x265c3c0462d88ca 0x18e4066499f8ec2 0x26be33e8635135b 0x30410889b18492)) (q (w 0x944129862d0fda 0x56c18a899b134a 0x190e31986429337 0x26444cd49a581a6) (w 0x24d649a84cb0b72 0x258a4cdc3ad08f5 0x94c3fb49b383b6 0x188430f8006936b))) (q (q (w 0x188613a88908c3f 0x16242c783650a79 0xe9c2898978936f 0x26e606d811292f3) (w 0x3324ddc3d1127d 0x18cc34349bd816e 0x11f44a483368d0f 0x27060b28190937f)) (q (w 0x19ea4e1c0db0205 0x254c0c146338c66 0x1fdc12987c48cf7 0x271612987b892a7) (w 0x26fa4e3c94908f9 0xe9c19a49bf8752 0x197632e81829393 0x1eea4e5c593093d)))) (q (q (q (w 0x1adc1a049cd84a2 0xaa414d81908d6f 0x234e46985f0939f 0x1b8438ac7170e29) (w 0x274e23e858313a3 0x11f44eac9490669 0x276606e842493af 0x14c06949db8bba)) (q (w 0x277e12887ec93bb 0xd440c88535095d 0x5ac2ee85df02e2 0xbf430a81d10c1a) (w 0x18ea4f0c04f0276 0x1aa24f1c6730e5e 0x46c04949e58dda 0xb04484893693cf))) (q (q (w 0x1ab638b86ac9213 0x28411049e98c7e 0x27ae4f480d28143 0xb8a479c59711e5) (w 0x36c13949ed8d26 0x27c602d874a93df 0x34c4f9c88308f9 0x27de29984ae93eb)) (q (w 0x186630d8619000d 0xfda30dc0d90225 0x3044fcc8a31156 0x27f64ce83f693f7) (w 0x264a4ffc0c10422 0x4d411649938a1e 0x25fc3f94a018262 0x18f6392863c9407))))))) (q (q (q (q (q (q (w 0x281e0668a058d26 0x3640654a0985c6 0x28362eb860e9417 0x1f020e4c13b0391) (w 0x26444be4a0f864a 0x16e40278a0f1423 0x269c3e94a0f8996 0x7440b28a0d141e)) (q (w 0x25d24d3c5b9099e 0x1640694a0f8db6 0x4ec4d3816a9427 0x4ec0b549a7809e) (w 0x163c1c4832c942b 0x16c4cf4a1785fa 0x18e433880d1118e 0x844124867d0c6a))) (q (q (w 0x20143f680c113fe 0xe441c4894d0c5a 0xfbc18a82fd065a 0x269c128817302ea) (w 0x16e4267804f02b6 0x1d544cb8770865b 0x242449d81e50506 0xe24108894d107a)) (q (w 0x1fcc4be87db0722 0x133c027815b0822 0x5cc12885c9065a 0x18b626585b902ea) (w 0x18b44c88a17106d 0x16e4267804f02e6 0x1f02316c32d0996 0xcb431686358822)))) (q (q (q (w 0xcb626585b90b92 0x172420889a30f81 0x93c0b581d1141a 0x4ec2dc832d04a6) (w 0x133c265804f02b6 0x18b608d8106865b 0x15dc23d493b80ca 0xfdc2ce82488aef)) (q (w 0x94449a87d0932f 0xc44258499f865a 0x269e2ce83f69347 0x19f633e86c3132d) (w 0x1b0e1728a0501a1 0x285e2e682c11279 0x18c631886e31311 0x20ea371c11d020d))) (q (q (w 0x13c4be49a19342 0x286e06c81009433 0x17ba50ec065011d 0x1cb450fc22b0b2e) (w 0x8aa315c62b0ce6 0x1cb606686411236 0x41c08080611239 0x19ca48dc3e107ba)) (q (w 0x844148822b1316 0xfe446c847a8ce7 0x24764f480d091b3 0x1f4a4c5c31107d9) (w 0x185a4f4c7c108ca 0x26543af4a2185aa 0x231c068877f00b6 0x19c416981751006))))) (q (q (q (q (w 0x1cec0c8816b0c72 0x185433e85df03a2 0x21f406089ff0c1a 0x4ec0ad89a10392) (w 0xc9449a87eb1076 0x16e41a683890722 0xcb4267804f062a 0x13c2658a11133e)) (q (w 0x19e450f41758b72 0xe9c46c432d8e6a 0x2241b383bc926b 0x37408049958122) (w 0x260e4c18228933f 0x101a4d0c5130bd5 0x9bc2da4a118796 0xa3c2f6427184e2))) (q (q (w 0x23543694a1f8a36 0x288e23888d58682 0x1852512c2670565 0x13c09d816b03a2) (w 0x144c257883e82d7 0x1cec39585ed0a22 0x1fd406082850cfa 0xc5420a882d0fba)) (q (w 0x105442341d18b92 0x74420a884a8cfb 0x264c2e4852f0cfa 0x143c2e585dd0bae) (w 0x8aa0e8c13b02b6 0x744306467d91ca 0x594128804f0392 0x5d40b5817104a6)))) (q (q (q (w 0x16e426584cd099e 0xa1449585ec83a3 0x212c41f85130422 0x104c42387dd0fea) (w 0x264c4f085c90a5e 0x183428785cb0bba 0x744192894d0276 0x5ac128816504a6)) (q (w 0x132c02785b90392 0x5ae0ba84cf099a 0x10540e4c5b90b91 0x5d40b5884d03a3) (w 0xdac257416b8996 0x121a266c4b10997 0x281c17244cf8712 0x289e1e583e893c3))) (q (q (w 0x1f0a514c28b05c9 0x166c2504a2b84a2 0x163c1b28588945b 0xfdc2cc84bc945f) (w 0x28ce1d5833c9463 0x242040c0810229 0x15043024a3580ea 0x28e6392873e946f)) (q (w 0x16e4274849709ad 0x28f603281069477 0x1bba51fc5630321 0xf44201492f925e) (w 0xa5c15181909483 0x291648e833c9487 0xcea523c38f0add 0x16642604a4993ca)))))) (q (q (q (q (q (w 0x293639287129497 0x293e25f86fb0afa 0x1bba528c5930979 0x28e437d46ef8e4a) (w 0x1bf638b86fc9473 0x17b2529c3af0919 0x14fc3064a558a26 0x1bc638b86f094af)) (q (w 0xfda355ca4d0d55 0x103c5084a4b9496 0x293606d81009423 0x135a52cc5250bf1) (w 0x1abc19e4a5b8086 0x102c2c146af8dca 0x16a43074a5d8bd6 0x29861d5833e94bf))) (q (q (w 0x134a313c627000d 0x173452e4a638b7a 0x299e03a811694cb 0x183a534c18f0569) (w 0x16842fc4a6b8a7e 0x1604355833c94db 0x12fa537c3ab0a82 0x1a6c34c4a718926)) (q (w 0x29ce1d585828d33 0x130253ac3bb0125 0x17f253bc31b0926 0x183a53cc5110b96) (w 0x1c9437d4a7b9326 0x1c9622583e68df7 0x29f615282990321 0xade0c2818f056d)))) (q (q (q (w 0x12ba53fc49709a1 0x15744c94a81834a 0x1842541c6150c22 0x172c1238a858572) (w 0x16a42594a878b2e 0x64416a86109513 0x168430a4a8b9326 0x4ec0b646138c26)) (q (w 0x88609e822082db 0x15c22f1c50f0bc5 0x142c2b445718a16 0x15b6285856c8ad3) (w 0xcba2b5c50b0ad5 0xc0424c432f85fa 0xc4e17d83128933 0xcc20b7c13b02dd))) (q (q (w 0x142c2b7433185fa 0x14e628485388adf 0x14f229dc5090a75 0x4e40ac453d8a12) (w 0x55e09c815682b3 0x28230ac5bb1321 0x142c52340a184de 0x148e280852284df)) (q (w 0x582290c5010a41 0xbdc1e441618266 0xc2e179830a8793 0x51a191c2f50645) (w 0x140c2a841478262 0x154e28185528aa3 0x12522a7c5030a9d 0x138453b44958a0a))))) (q (q (q (q (w 0x62e0c5852e9323 0xe02297c34f1151 0x734444438188d6 0x222617d891a839b) (w 0x1a454c4e314dd 0x187400346258c4a 0x1e31180068c3b 0x60a013c62f004d)) (q (w 0x196c0c146238cb2 0x60e32f81828c5f 0x71a32cc665038d 0x1acc1a041c78cce) (w 0x197e35a83408cb7 0xd02332c6b90681 0x1af41a046678d76 0xe1e35f83868683))) (q (q (w 0x12521e4c6c10791 0x1c7c2cf44958dd2 0x167e390859e8d67 0x1aca1c3c73b070d) (w 0x1c5c01346b38e5e 0x196638b8658804f 0x1932320c6e50c81 0x1a6c31b464d8d36)) (q (w 0x188e39386228c6f 0x187232dc7270cb5 0x1ca4317461d8e52 0x197e394865e8c5f) (w 0x1a7a32ac7230ca9 0x1c8c24a469b8e46 0x1e3858006892b 0x19920c1c70b0305)))) (q (q (q (w 0x1b6435046658e16 0x1a8636c86a48d3f 0x1892352c6d90dad 0x1b6433346258db2) (w 0x194634686508ccf 0x6a337c68d0cdd 0xbfc00d43498692 0xbee17d801a85ff)) (q (w 0x6a346c81b0035 0xbf400d42f185e2 0xc06180801a85fb 0x6a1a2c3450035) (w 0x1efc00d434f869e 0x1ae6408801a8d6b 0x6a35dc7f10035 0x20ac00d46bd904e))) (q (q (w 0x1b0640f801a8d7f 0x6a36bc8090035 0x203400d46d9902a 0x1ba63ec801a8dcb) (w 0x6a385c7530035 0x641a8401b8ede 0x1c5e3c983508033 0xd42007c00f06a1)) (q (w 0x1e9c38b4015802a 0x126609f849886a3 0x1a32050c13d0141 0x1e44178468d8f4a) (w 0xc0609f830085e3 0x1ad224ac1370929 0x1e7c35c46b58f0a 0x1aee3c686ba8d73)))))))) (q (q (q (q (q (q (q (w 0x1afa35ec7b30d79 0x1eac36046bf8f6e 0x1b5e3cb86d68d83 0x1b9236cc7a30db1) (w 0x1e2437446e58f36 0x1c2e3a4870a8dd3 0x14ba00dc7650035 0x46c444452f868e)) (q (w 0xa0c142877e8e2f 0x854109867a8e3f 0x5400c88228cf7 0x91a390c869001e) (w 0x17ea391c7450d0e 0x1ca629c8727835e 0xf9c1f6836b0b56 0x29ca397c44b116e))) (q (q (w 0x1f8239dc1e50a26 0xc7430f47498636 0x1d4e1fa83f9078e 0x1dbe142828b0ed1) (w 0x1212394c7290bed 0xdac3944793875e 0xe9c19f47a787ca 0x1f664e3833e8f7f)) (q (w 0x17fc2fd81a51225 0x20262eb86108fe3 0x7f60fe81f10321 0x247a406c0b90c3d) (w 0xe8c1a0481188c2 0x14542bd4815873a 0x207e10d89ee9037 0x209e28085030af9)))) (q (q (q (w 0x111e2ec83d1088d 0x292415c6430e35 0x36410e83d3018e 0x7f43ae40a5814e) (w 0x148a444c7af10d2 0x91a291c6670e0a 0x246e05c89138432 0x202248fc46108f1)) (q (w 0x167412349c78b7e 0x291e2ed85fa93df 0xa5614a81830d11 0x271a344c071022d) (w 0x10ac48f4a6f85a6 0x29ce1b6806c923f 0x29de3a7811b0ed5 0x2a3605580b305e1))) (q (q (w 0x1164547c0b107cd 0x2a4e1b785fa9523 0xf9a54ac6ab067d 0x150425e4a978166) (w 0x1aea54dc4931533 0x2a7600780150032 0x151c2bd8a790c09 0x2a7e2cb824494f3)) (q (w 0xbba550c5110af5 0x3243444aa385a6 0x2a9603280888d13 0x4c409b84a10f39) (w 0x203605e880c954f 0x1b6c34388bf1161 0x144c24f48b18dce 0xbcc17c880f104a))))) (q (q (q (q (w 0x141c2f6886a9553 0x173452a4aab8a02 0xb240c1868a955b 0xb4189418384ba) (w 0x2c408383eb06da 0x1a2e28385ea8593 0x17ba2bcc57908f9 0x3244114aaf8ba2)) (q (w 0x6ec3034ab1818e 0x4745514ab38372 0x6dc54f8ab29547 0x188c3344a9f8372) (w 0x141628284a0956b 0x92a337c66f0681 0x1a2a55bc1b9036e 0x65c2f8468b8a02))) (q (q (w 0x2aba55dc51f1573 0xe0c25e4abd84f6 0x15542c74abf86fa 0x2b0e249849e9583) (w 0x17ea562c3990d6d 0xfaa563c23f0b5a 0x9d41704ac98796 0x14042824acb8572)) (q (w 0x147c0cb85ec8a0b 0x2b3e15e82e0959b 0xbea568c9cb0bd9 0xea419f4ad38066) (w 0x147c4af8acc95ab 0x2ae60cd8ab8959b 0xfaa56bc6410199 0x2b4a56cc3cb0162)))) (q (q (q (w 0x1ff454e4ad38272 0x2b6e18a8404953b 0x181a56ec4670c11 0x14b44784adf8baa) (w 0xecc0474ae18556 0xc941ca4ae380ee 0x2b9603b83b30aae 0x47454181ff05dd)) (q (w 0x1c142904ae785a6 0x1c342a74ae98cce 0x1c3613d8ace8a9f 0x6400780150dad) (w 0x252419f4acf906a 0xa2c3be494988f6 0x2bb61e5840c95d7 0x1b9a4a5c94b08f9))) (q (q (w 0x2bbe23d89a5934a 0x2bc631e869305c1 0x91a579ca0501a5 0x23ce44b88bf11e6) (w 0x2bd631f86ad067d 0x29ea57bc0d10752 0x29ee0ff81f305a2 0xcea57cc2d30c25)) (q (w 0x22fc3044afb8612 0x82409082ee95fb 0xfa41b4831295ff 0x2c0558b0187ce) (w 0x117408d808a9607 0x2c161a580770766 0x17e2583c5db0bf1 0x2c260c889570a5a)))))) (q (q (q (q (q (w 0xc4a585c5cd12b1 0xfa41b48b0d801e 0x16a42694b0f87ce 0x2c4627685550c1a) (w 0x5d430685a909a1 0x2c462768b110aaa 0x914589c6870e01 0x2c5e16b8a82962b)) (q (w 0x24f258cc2a9139e 0xb8258dc4330516 0x11843334b1d9332 0x22641254b1f88ce) (w 0x118435b4b2181a2 0x10642384b2388ce 0xf2c20883e688e3 0xe961d2847c964b))) (q (q (w 0x642593c43308f1 0x21c20ffc1ff03e6 0x2ca6285850f0c1a 0x6a595c3150819) (w 0x91a596c0b10166 0x2cc63478b2f912e 0x17aa599c0ab05f9 0x234c1724b358b9e)) (q (w 0x2cb2469c2890a36 0xb044794b2d8156 0x13440e98a1491e7 0x18f44f64b3789ae) (w 0x2ce6286849893db 0x23e616088f311f1 0x253459dc1d50ad9 0x2a4c4784b3d938e)))) (q (q (q (w 0x23ee2e688fa9527 0xbfa59fc4210bc5 0x236c3024b4187a6 0x28840c848db88f2) (w 0x288610081f51326 0x41a4c7c55b131d 0x10a45114b4380ce 0x14ac22a88ba968b)) (q (w 0x2d2603a808e968f 0x2d2e2ae82d70c1d 0x163a5a6c0710111 0x16dc2e44a219442) (w 0x2b5602d8ad4969f 0x127a5a8c05701a1 0xc4a5a9c3050a3a 0xbcc19a4b5586d6))) (q (q (w 0x15c1914b5785ea 0x2afc23d4323866a 0xc8e191833e96b3 0x91255acab503d1) (w 0x9225adc2bf02ba 0x18944068b5d82be 0x12f25afc6610cba 0x2d665ac837b06ee)) (q (w 0x23a2a8c7070aa1 0xb92383c0910052 0x6740a341e183c2 0x5ae0b584d296c3) (w 0x2d8e2db860109a2 0xcba5b2c2850bd9 0x2da62648b67871e 0x10f404b800f05f9))))) (q (q (q (q (w 0x1341f283e90892 0x2db61d3847696d7 0x1b25b7c3a908f5 0xa604780910052) (w 0x23162a085cd1189 0x17da5b8c44b07d9 0x129c3944b738a4a 0xeac54a873a96eb)) (q (w 0x2dde2898ad0952b 0x29ee2de855514f5 0x22a25bccb690c19 0x10452d48a98636) (w 0x296e29385908083 0x2dee36d889507e9 0xfd25bbc28516ed 0x2dec23c4b7d8b2a))) (q (q (w 0x43e03a810e96f7 0x274a5bfc3ad0b05 0x101a1d6c1e5075a 0x12f21e9c5bb07a6) (w 0x11f24e9c5430632 0x5625c0c58113a2 0x17c25c1c0330952 0x16545bd4b85925e)) (q (w 0x295c25e4b8792b2 0x25dc2f84b898636 0x2e2e1e683ea92ef 0x2e362948153095d) (w 0x5d6268817509a5 0x12b25c7c497095d 0x1ad25c8c4e9092e 0xfe25c9c0b30156)))) (q (q (q (w 0x11644674b958636 0x11e25ccc2a7172f 0x125c0ba496b92d6 0x189a5cdc5b909d2) (w 0xd043a980bb017e 0xe041c34b9d8d6e 0x22fc44a8547062e 0xe1e47184bc8703)) (q (w 0x238c2604b9f87f2 0x1ce639c857a91c7 0x22a25d0c5b71011 0x103c33148a980b6) (w 0x298602d8a608cc7 0x28c644a86f71461 0x28c45d1c6a70679 0x2e9e22585fe974b))) (q (q (w 0x28ca5d4ca390c0d 0x137c2504bab80b6 0xf145bd4bad8926 0x2ec6214845f175f) (w 0x14644c4889f0be1 0x2ae41724bb3885e 0x9125dac2891573 0xfda5dbc133026a)) (q (w 0x125c2da4bb98182 0x2b5e56b86789777 0x1db45dec2830e59 0x101c05b821101ba) (w 0x108e20885bb0846 0xc61f2803107cd 0x1fbc5dfc2530f79 0x1ef2211c4231783))))))) (q (q (q (q (q (q (w 0x2f163eb8bc384a2 0x190c06644238846 0x2f2632188a2978f 0x27ee17a82f713f5) (w 0xb044594bcb900e 0x13e43de4bcd88ca 0xcd41d3881d179f 0x1ab417982f509ba)) (q (w 0x108e2118bca97a3 0x1cac16f89ab0c0d 0x1acc38e86910e7a 0xbe417b8211050a) (w 0x2ee25e9c2c10b9a 0x2f125eac2f705ea 0x1a1c1238bd78422 0x2f660608bb90d9a))) (q (q (w 0x45a5edc55d0c25 0x1db25eec61303ae 0xeec2454bdf8506 0x108e211882097c3) (w 0x2f8e2de85550c19 0x844142871d12f5 0x184a4bdc2f905ee 0x3c1784be58ab6)) (q (w 0x2fa61d78be78032 0x17fa204c5c10811 0xa9c2fd4beb854e 0x2fa61da8be897db) (w 0x17f2255c4ab07d5 0xa942fc4bef88b2 0xbc25f8c5330bae 0x18425f9c099015e)))) (q (q (q (w 0x11642fd896905ae 0x175c2db88190f22 0x6240c78a8a97eb 0x16dc40c879101ca) (w 0x11944594bf597ea 0xbdc17a80c112c2 0x18e41088b2e97ef 0xfa454680cd0fae)) (q (w 0x2dc19284990622 0x3c13884070806 0xc422c845501ca 0x201c2dd84110796) (w 0xb04178881917ee 0x122224ccbf51052 0x99c0728a8d823e 0x112c01885ab0bf6))) (q (q (w 0x202a597c2f1082a 0x2d2a24ccb2f0932 0x108c24c4b2f8bae 0x26fa24cc7ef1042) (w 0x26fe17982f500b6 0x12664108bbf0931 0x1bd25fac3b10919 0x22ac0664bf78c66)) (q (w 0x16ec20884069157 0x2fee04e80a317f3 0x20a45fec5b70c21 0x3a25ffc2b90582) (w 0x2f62324c22b0c92 0x201c5ff82f705ea 0x2f665df87ef17f6 0xbd406088ab07f5))))) (q (q (q (q (w 0x1c925fdc46505ee 0x2fec4058bff882a 0x101a5fdc5d71052 0x2fec40384110b42) (w 0x2f6404c809d0146 0x192204cc8210932 0xfa2051c2110522 0x2f1224cc3e706d2)) (q (w 0x209421980d50146 0x20a2051c76d1016 0x25cc26e8649969e 0x18cc37887370946) (w 0xbe417982290cee 0x81c0494bd9850a 0x11f44c48397103a 0x2ad25fdc9bf0ea2))) (q (q (w 0x17c455e82bf0a26 0x1a6444e82e105ca 0x50c5fd86e70dba 0x844142825517b2) (w 0xb6440b878f0446 0x3bc07a8bc5137e 0x109c188880f0056 0x2fcc1f4882507ce)) (q (w 0xbc441080990146 0x76c0bf40ef9016 0x8a4172815b0282 0x26fe108828513fe) (w 0x2f443de8bc30fae 0x14c31986990d92 0x2ee4366864301a2 0x201c06082f505ee)))) (q (q (q (w 0x26441280ef0796 0x20845e0880b1042 0x18cc34c89be81df 0x1b3432180d100a6) (w 0x30417a82f71772 0x1fbc3de8bc30fae 0x2ee43648bd1177e 0xbd40778411100e)) (q (w 0x264405882505ee 0x208405180d91042 0x2cc417040a38132 0x2f524dfc28501df) (w 0x20645f44ab5912a 0x207421384851783 0x2f462e68bd312f6 0x12f437f89a916ad))) (q (q (w 0x16e427685c897b3 0x1b145eb86b297d3 0xbd420988071772 0x20942e682f905ee) (w 0x2fce27481c897af 0x2efc3f78bd11789 0x209421180a317ae 0xfea211c8210132)) (q (w 0xfee17b82f50182 0x19225dfc44907d9 0x295a324c8210846 0x1bdc38e84bd0b96) (w 0x2f4617c82f705ea 0x1bac55484f70f79 0x84426e85b717a2 0x13e440e88130fae)))))) (q (q (q (q (q (w 0x105432487bd09e2 0x28c21188290132 0x2664108bc31042 0x101a051c1230919) (w 0x1044211c403009a 0x264324c5bb0796 0x2f5e1b585388133 0x2fee17982f51391)) (q (w 0x300606483270809 0x20a2601c2851121 0x16ec2e44bd197a2 0x301e064840c980b) (w 0x30262dd84130b91 0x15ea605c525095d 0x55a445c49f1116 0x1bc45544c0d8a6a))) (q (q (w 0x18bc0c98a8a981f 0x94c32987ef0576 0x1e442b187bd02c2 0x1440b878f1032) (w 0x91c0de85b9096e 0xbdc5dc86cd0d0e 0x2d8a002c0c105ea 0x8e4257478f8b52)) (q (w 0x169425385c88473 0x34240bc8b716e2 0x2cec3084b7180b6 0x30462db8b3b8c1a) (w 0x45a04cc0991795 0x1032037c2b900de 0xa441154bcb864e 0x26604c88209827)))) (q (q (q (w 0x108a0e6c1cd0121 0xb8260ac5a10b56 0x545e04c178516 0x30661e783e69783) (w 0x2c1a5f3c01517cd 0x20645e04b078a4a 0x20645f34bc1875e 0x306e0e5858c97cf)) (q (w 0x12c260ec1b10a75 0x17742124c1f892e 0x308e1c586129843 0x17da4bdc5cd12f5) (w 0xd941f28c258b56 0x47c2434c2786c2 0x2a6c5e84c2988a2 0x204c407821117a3))) (q (q (w 0x94427884f70fae 0x1bdc41082f50f7a 0x2a644094c2b89ba 0x30ac2db85b91052) (w 0x208417c82f509ba 0xb041234a998dee 0x30b60608c2b8422 0x94412987d70fde)) (q (w 0x16ec41488070f7a 0x2a642e48c2f8b6e 0x2f5254cc821112e 0x201c61786850d96) (w 0x2f5641085c90b76 0x2aa4115845317bd 0x94c27b87ef090a 0x208454c86eb0ce2))))) (q (q (q (q (w 0x1ef41088bd509ba 0x20a254cc821178a 0x112c5a7882512f6 0x1ef412987ef084e) (w 0x2f0c5e787d71042 0x208454c881d090a 0x2a660d7853a92f7 0x17221e8c3d10845)) (q (w 0x1ca25e1c82109f2 0x20a45e98825087e 0x2f1640e834b1822 0x172c2ec8c0f0b3d) (w 0x137427884f7178a 0x1f5c3f782110b92 0xbe417b825104a6 0x1ef44108bc3103a))) (q (q (w 0x1a9c37b8bd08b3f 0x1f5c108805b0672 0x137417982f504a2 0x13c440984f7101e) (w 0x20743a883398b92 0x167c5f38bc10762 0x1ef44bd83971042 0xbd42718bd88b3f)) (q (w 0x20a43f7c54105f2 0x2f0e2dc88130b6e 0x20842cf897b072e 0x2f0421e8424978b) (w 0x25ec04c8bc5103a 0x2662cf85a50b42 0xce22cfc9470d25 0x20843de881d1786)))) (q (q (q (w 0xedc3a883b5072e 0x208420a897b0132 0x2645fd880a8133 0x253219cc6ad09ba) (w 0x2a6c25e88290a7e 0x1a9c37686f71552 0xbd42dd8b570d52 0x202c1d384dd05f2)) (q (w 0x204c27b880f0132 0x2e223a8c7bd09e2 0x1bb437b8aa90bae 0x20a435486a70b6e) (w 0x1d44403896116ae 0x1ef427884f71026 0x137419c86c9074e 0x202c17c82f705ea))) (q (q (w 0x119441443398132 0x27fc060800511b2 0x2e6c12887d70422 0x1394271880f1026) (w 0xe9c55a86a716ae 0x26440582f705ea 0x185440340058f7a 0x1619c80050133)) (q (w 0x8a217ac7150afd 0x246411442f7850a 0x1d4646e860a8673 0x24a405c5131709) (w 0x262407c3b900ce 0x20743de84f913f6 0x157c2c44005800a 0x20a619784028133))))))))) (q (q (q (q (q (q (q (q (w 0x2dca002c0051041 0x112c1f249618bae 0x27ee22588ba92f7 0xb82070c0e104e5) (w 0xebc4c74273850a 0x22d4124498f8686 0x207e16a881e93ff 0x7d40c88993139e)) (q (w 0xcac5a04aa98402 0x2ad62e08405080e 0x2d06228806701fd 0x134247fc1eb11fd) (w 0x17044be4b578b7a 0xd025c2c4d309aa 0x242a5c4c35f0832 0x17225e0c2c5058e))) (q (q (w 0xcc0ab4bc3882a 0x12bc25681a7178b 0x24142fb85a9179f 0x138c4e94bd18a4a) (w 0x39613580e493a7 0x225c06088b5048d 0x98c0c8426b912a 0x2f4e2fd85f7035e)) (q (w 0x290233dc67b0455 0xa444994a418b7e 0xe4c2b649338b9a 0x1194486439383ae) (w 0x9443c14bd58582 0x4c409a82f697b3 0x10cc145895885ef 0x2bc657880cc97bf)))) (q (q (q (w 0xfd25f3c3a71295 0x304124441f883e 0x26764ce83f497f7 0x271a607c15313ed) (w 0x28324e3cbb70572 0x30be2aa8bb78b7a 0x1ed406089c70f29 0x4d409989370492)) (q (w 0x30c629f8612938f 0xb04619c94f0c0d 0x4d40998bfa986b 0x1734232860497f7) (w 0x16ac59584c4986f 0x4cc30986110a7e 0x1eb2262c5bf026e 0xea423e4bd997b2))) (q (q (w 0x30ee05b840c9873 0x2e1626a83891709 0x134c61ec38f12f9 0x2a9c28987a8987f) (w 0x137427b84f90f3a 0x2f6417b8786954f 0x31061b284ac85ef 0x2fea621c55516c5)) (q (w 0x1e1c09881c311ca 0x6c429c48e597b2 0x11643b14bfb86e2 0x1d8e13a82830bf6) (w 0xfaa622c0c1135d 0x1d8c3c34c478b56 0x157453e476397b2 0x310e2768c429893))))) (q (q (q (q (w 0x1e844b382b90989 0x3343da80b71622 0x225c37b864112e2 0x1e6450086710cf2) (w 0x1e1c09984f91812 0x23943ca85bb17b2 0x13e430a44c58f06 0x1314129878a9403)) (q (w 0x18543ca44c58f06 0x137430a4c4b91ca 0x2a9a626c8e50f2a 0xce217bc2f717ee) (w 0x271c2eb867f0ec6 0x94c3c582f70f62 0x1e0c6258131026a 0x1e6209acbd90f0e))) (q (q (w 0xf944bd84271312 0x2a9c25187b10606 0x1be437f86ed11ce 0x4d43da8541097e) (w 0x13dc278879d0f42 0x4cc3c18c4d1896 0x13143d481370262 0x23943ca84110796)) (q (w 0xe2c2b841318f5a 0x1c92099c5890b22 0x16d209ac3cb081e 0x9c405080dd0bc6) (w 0xbde17c8494826f 0x2fe217cc3711839 0x16f458843398796 0x5d62dc8174892b)))) (q (q (q (w 0x2eea262c363184d 0x4a45a047638b72 0x1e1e2808b888f07 0x2a6a297c4430a5d) (w 0x139439d478b89be 0x1e562eb8a928e77 0x148a1a6c34d131d 0x16fc59e45238a02)) (q (w 0x1e760ca8acc8f33 0x234a3d0c3431609 0x139454a47a983c6 0xe0623583808f5b) (w 0x8323d8c5bd0c21 0x1362105c20b030a 0x2c0a106c4d50b46 0x13cc5e844d5879e))) (q (q (w 0xe061cd838089b3 0x17fc56385ab0955 0x2c415684590bf6 0xfac0198b548957) (w 0x244456385ff0b56 0x1ed622c80b1055a 0x17fa469c1450459 0x22544ff48e586d6)) (q (w 0x2ec1fb4911912e 0x9124c7c31b078e 0x12fa122c25d04be 0x6ec0dc896592ca) (w 0xcc2548312938f 0x144c4bb44a98932 0xc6c25e49ff874e 0x17fa54ac4931527)))))) (q (q (q (q (q (w 0xfd254dc52d0556 0x1b4c2374aa78176 0xc6c1fb4acd8cbe 0xc1428a849e9607) (w 0x2c4c1244b058b32 0x2cc5994b119322 0x30c10c82489667 0x257e4af8a548433)) (q (w 0x16f426d850b147d 0xed4228848a947f 0x106c20e8476967b 0x6dc0e085809683) (w 0x2f46207897a9713 0x15ec2c0819b0a45 0x2f6646e8a368a47 0xb7a040c2d70101))) (q (q (w 0x2cc616082111662 0x2fde025804f0809 0x2fe601f80430809 0x12841ae85171215) (w 0x181260ec1310946 0x242a613c5d308d2 0x312e098846908d6 0x11e2626c5af07d5)) (q (w 0x1862627c47b06aa 0x4c400346198262 0x1876098861c800f 0x187a313c1310c4d) (w 0x4c4312461f8262 0x198609886608c4b 0x19721c2c1310709 0x4c4311465d8262)))) (q (q (q (w 0x18be098862e8c47 0x242a3a9c1310ea5 0x4c414a490b8262 0x60e0988182852b) (w 0x2d7a406c1311019 0x4c45ce4b5f8262 0x2f060988bc0973b 0x242a098c1310cf5)) (q (w 0x195c0b0467b8732 0x19943684c518c4a 0x1b462b8858a8ccb 0xb82629c3a710e5) (w 0x253262ac7450d32 0xe9c2c04c578b6e 0x16dc2dc886098b3 0x3c00a86e498b7))) (q (q (w 0xbba62ec8450032 0x30cc4b34c5f824e 0x30ce0ae854d058e 0x2832472c36911c9) (w 0x6bc0834a0d9892 0x4ec4e04c498362 0x2926524849e9383 0x10e632d86cf0871)) (q (w 0x196e55a832f0809 0x17040b3832b09ad 0x118c22f86b68d9f 0x318e05983ea98c3) (w 0x319610880c1048d 0x134a633c27f1215 0x13c2684c6989ce 0xcac6034c6b89a6))))) (q (q (q (q (w 0x31b62e688a4980f 0x31be284850f0bf1 0x16ec32483cb1051 0x31ce28d890a98e3) (w 0x183a63ac59b1525 0x21a263bc8710b6e 0xcd263cc7cb04a6 0x16f43074c7b8636)) (q (w 0x31fe06083f898fb 0x12b2640c141095d 0x1aca5e2c4af178a 0xbdc3594c83878e) (w 0x321e06a8112990b 0x23e2644c17b0f95 0xfe247cc4650182 0x134a645c465179a))) (q (q (w 0x27bc5dc417382e6 0x16e4278817293df 0x1f2c286850b10d2 0x2f461e58bd082e7) (w 0x323622583cb0061 0x226a647c2bf1215 0x142c4a64c918182 0x143c3064c938b6e)) (q (w 0x325643485b70a16 0x325e13b82810709 0x225445f888710fd 0x24644698b5e910f) (w 0xa0405c815d112e 0x2424347869104ee 0x13fc17189851136 0x5cc42c81db1032)))) (q (q (q (w 0x21441088c790ffa 0x5dc12884af0fca 0x1ff4160850d0a12 0x31e44348c9510e2) (w 0xc840628a4a82e7 0x5ce0b987ca82ef 0x5ca27fc8951605 0x151448541739912)) (q (w 0x206612987ca8a1b 0x5cc2c4898910c9 0x20d20b9c5090a16 0x5cc42288a31812) (w 0x1a4c34b863d11ce 0x109c637827505c2 0xb0428785090bee 0x324c43888190ffa))) (q (q (w 0x23f4632417390da 0xae41608c768a13 0x8444c2850b0a1e 0x1ff412887e5050a) (w 0x1f2c0b9850b9032 0x164c37b8a9282e7 0x138c23d8bd90db6 0x143e2328541074e)) (q (w 0x2f3445a87230c15 0x20d623280c10582 0x1d14422c6331805 0x2542428c2c118da) (w 0x2f3464588b50976 0x304160883508ca 0x2a4a42cc5cd0977 0x1b1c37d887f0b32))))))) (q (q (q (q (q (q (w 0x21962328c370e7e 0x21c61d3846508ed 0x29542be82db1149 0x1bf444e870f0e82) (w 0x150428986f90dee 0x279419a42db8b9a 0x173c48548fd893e 0x2796199857a92a3)) (q (w 0x292e28b85151215 0xb9263bca310c71 0x22d43914af395e6 0x30447a87239166) (w 0x251451b48f58582 0x166437d8a92928b 0x150451b89450e7e 0x170c59449458636))) (q (q (w 0x8444c2417382e6 0x1f9463cc2c11653 0x20643fe817304a2 0x5ce3e58c6f04ea) (w 0x5ce0b9850b10d9 0x1f2a285c049065d 0x164406417382e6 0x1f9613a822a8f97)) (q (w 0x127a3fec46518fd 0x1812251c4a316c2 0x1c0a302c4670a96 0x187433547038c46) (w 0x20660f4805900ae 0x17aa436c2bd15bd 0x20525b0c5cf0832 0x31be23c847b0852)))) (q (q (q (w 0x31fe05d80bf0c4d 0x32262e8827f0bd9 0xb7a51bc5cd146d 0x15ea649c28903c6) (w 0x32662c08c958336 0x30401d8039132d 0xee21389888073 0xcd24cbc62f0ca5)) (q (w 0x326e181837906fa 0x19824cbc99702c1 0x229215ec2c3057a 0x32762a08a5194a2) (w 0x41a4c5c0af1315 0x164c25f4c9f805a 0xe9621783a49943 0x5da651c0c50c3d))) (q (q (w 0x71425f417782be 0x5cc4344ca5837a 0xe0c1bc858082e7 0x329e2e885ec90d3) (w 0x160a654c2c10c0d 0xc743134cab83ca 0xa8c5414cad8682 0x50c1184ae795ce)) (q (w 0x25843f34caf8502 0x32c63f587ed0fbe 0xdde1bb837f0af5 0x2d5a028c07100a1) (w 0xdfe2738555092e 0x20541a0835d0b05 0x125c2aa8c6886bb 0x6e44b34c698b7a))))) (q (q (q (q (w 0x32d62d484ac9967 0x32de2de85631299 0xb42489c0c31225 0x5cc0c842d182e6) (w 0x232e0b988ca8323 0x26da4aec17312b9 0x5cc4b449b782e6 0x273e0b989ce92d3)) (q (w 0x290a4aac17312a9 0x5cc53e4a4382e6 0x255e0b9895694fb 0x3a545c1731515) (w 0x5cc3f8400f82e6 0x7f60b981fc8fe3 0x6200ac1730029 0x5cc584401982e6))) (q (q (w 0x2c3e0b98b0e9613 0x2c3258cc1731631 0x5cc0ff4b0d82e6 0x2dae0b98b6a83ff) (w 0x29ea510c1731441 0x5cc5e94a7b82e6 0x23fe0b988fe97a7 0x2702554c1731551)) (q (w 0x5cc50649c182e6 0x283600786e882e7 0x2b3265cc2bf0cc1 0x6435e4cbb9782) (w 0x32fe15688ce997b 0x3c00c80150db1 0x330e2d4860c9983 0x29dc090811d0e8d)))) (q (q (q (w 0x6400a8a0c8e8f 0x53429484ae941b 0x15419e4a7789ea 0x53429484b480ab) (w 0x6435a4cc589ea 0x2d2c5454cc7801e 0x332616b8bda9697 0xb5c0c84ccb92ae)) (q (w 0x333e0308034999b 0x8a2668c2850be1 0x13ac60f4cd38b2e 0x3c00a8cbc983f) (w 0x9dc1408660997b 0x335e145876699ab 0x316062831d07ed 0xb543098393022d))) (q (q (w 0x336654581910b7a 0x122a5eec2d717b9 0x2f7466c4cdb823e 0x332e66588ce97bb) (w 0x307a66cc27b1215 0x1d40444c1f829e 0x7bc0fd819099bb 0x338606d819099bf)) (q (w 0x25a4083810100ca 0x33961c7860c99c7 0x3c00c80150035 0x69e0d385fe99cf) (w 0x8a2674c2d7139d 0x331a675c2810286 0x29340c84cc7802a 0x6f40b04a4d92d2)))))) (q (q (q (q (q (w 0x86610c891319db 0x181a489c3550669 0x6741144cef8a92 0x33ce1d7848a99e3) (w 0x1daa67ac5490af9 0x149465a4cf7823e 0xbba65acb7309ea 0x30fc26b4cf983fe)) (q (w 0x134a67dc4f1187f 0x27442c04cfd84de 0x34060a689f699ff 0x1d72205c40b14a9) (w 0x15642694d0380b6 0xec41db87209a0b 0x6444c9881e9a0f 0x3426518870e903f))) (q (q (w 0x122a471c8e31771 0x175c39485f706ca 0xe0418b8ba29a17 0x149427a84ae9747) (w 0x343e29981909a1b 0x2d8a4e5c9cb1341 0x207a688c4f10ac6 0x304581481f939e)) (q (w 0x345634c871a9a27 0x345e3ca853911e1 0x33d268cc8951771 0x6542be4cf59566) (w 0x34765898a709a37 0x118c1ce831f11b1 0x15140ae84be9a3f 0x31ce28c8c72897f)))) (q (q (q (w 0xb8a690c51f1895 0xb4c5fe4d239a2a 0x349e0e086069a4b 0x342694cb8918a1) (w 0x27b602d81e513da 0x185a695c1df05c5 0x276c3908d2d8ace 0x342697c5a70b66)) (q (w 0x7545e94af595ea 0x175c5d08d31929a 0x1ab419e4d338b6e 0x2c5e58b8a8a9a6b) (w 0x34de2b085bd1299 0x290c151855d136d 0x6444e08d049a73 0x91a69dc5a90bb6))) (q (q (w 0x1b2434386fd18ea 0x14fc63acb030d9a 0x16dc5d0894d0572 0x34fe11182569a7b) (w 0x14fc1064d4185b2 0x351618d878a9a87 0x2e7e235831f173d 0x185a2bac57516c9)) (q (w 0x5fa6a3c1170726 0x29c2540c14d1502 0xaec6474a719752 0x150418d8ba49753) (w 0x35260de8182974b 0x14826a5cc650492 0x164c1c347038e06 0xe1e4a2831b10fe))))) (q (q (q (q (w 0x123a6a6c2d51371 0x6b407f4d4f876a 0x354e4f188909aa3 0x35226aac0dd01fd) (w 0x19546304d49851e 0x33ee2dc8cfa9aaf 0xb8a6a1c3151a85 0x1dc0484d5983ca)) (q (w 0x3576355857a9ab7 0x113e21f844f0e41 0x2dfa6afc38b0e41 0xaec65c4b7f83ca) (w 0x35860f587f09973 0xcf24c0c2b91301 0x15041c34d638752 0x35964b485fa870f))) (q (q (w 0x359e2bd89d108f5 0x343609c8d0d0f55 0x16dc30882b91135 0xb426b5c5d71ad3) (w 0x30f459b4bf197e2 0x35b646582ee987b 0x35ae3e980c11ad5 0x1fe26b7c52d05a1)) (q (w 0x278c0674d7189c6 0x35be6b788f09ae7 0x1ec0c84c2f985e 0x214c27288729aeb) (w 0x2ede2b18bb69aef 0x135a6bcc56309a5 0xb445db4cfd99fa 0x33e25dbca7d054a)))) (q (q (q (w 0x35841774cf99196 0x35ee4f182309ac3 0x1642583cb0703fd 0x27046bc4d7d840e) (w 0x16424e0c5bd0322 0x14b40c84d798a56 0x360616a81909aff 0x360e29681a30b11)) (q (w 0x16842d18bcf14b1 0x55a5e7c4f30a4a 0x56c6a14d858012 0x333616a8ccc9b0f) (w 0x2e3a6c4c2d904a9 0x176c6874b8f89ce 0x14c422d85f69a1f 0x362e2d48bc488b7))) (q (q (w 0xb8c6c6c2b91741 0x36461b287289b1f 0x25a42fd8d0f0bfd 0xac613182b09a1f) (w 0x27da6c8cd910bed 0x33520d3c533034e 0x114c6874d9383be 0x14362a1850c9b2b)) (q (w 0x8aa6cbc561114d 0xb7610882c105ba 0x3232539c02d14e5 0x13945824c8d881e) (w 0x2f860918be0960b 0xb6a686c13f1a19 0x104463842db89be 0x31ce2808c7298e3)))))))) (q (q (q (q (q (q (q (w 0x1432525c5011495 0x5744e3450d8a06 0x2b9e1698ae6938f 0x8624a2c4e31289) (w 0x138c1c342198006 0x2e8e1cd8ba2870f 0xd72697c5ad1a5d 0x141460e42f385e6)) (q (w 0x12ae25587b486bb 0x34ba282c4e11529 0xa9c69c47b585ae 0xbce41382f2952b) (w 0x209e4048cb717a5 0x35fa60ec38909a1 0x34be2fd85ff0bb6 0x13c40e44d3992d2))) (q (q (w 0x366602d80d29aff 0x1f4a6bec3bb1af9 0x159c3904d9b969e 0x130658984c09b3b) (w 0x27f26cfc9290c71 0x238e06088e30b36 0x2d8a696c2d71a59 0x2d8e24b84e90ac2)) (q (w 0x1a0a6d0c3b10915 0x77c1c24da38e2a 0x62c4e04da583c6 0x291c0c8418b99be) (w 0x155453149c192ae 0x291e09d813f0f6e 0x5400c800f0601 0x369e2d485fa94c7)))) (q (q (q (w 0x3326d4c69f1971 0x2b5c11648ad915a 0xf1c05d88ac95af 0x223644680cc915b) (w 0x32bc11881450261 0x32be1d884868263 0x36ae2218455198d 0x245a67fccff08f5)) (q (w 0x33248bc0a9079e 0x11645f54dad9106 0x36be5db88ce97d7 0x268c6d8c02f07d9) (w 0x1c9c45d4db38622 0x1d453e47278bae 0x364c1714db5822e 0x36de15e8d9385c2))) (q (q (w 0x36e603080af020d 0x1c826ddc077022d 0x6426dec44308aa 0x34d431f41cb8396) (w 0x34d66cc805b0756 0x16e46dfc4f11785 0x110c22a8ce69b83 0x78c15e4ce788b2)) (q (w 0x125c0a889a29b87 0x9e414386609b8b 0xb846e182e4850f 0x9f414686609b87) (w 0x234c184890e9b8f 0x2c1435b490f828a 0x37261fa8753078a 0x209a6e5c3610625))))) (q (q (q (q (w 0x3352413c5d70b7a 0x6066db8dc30302 0x31426dbc1dd05c5 0x361c20f4dc3878e) (w 0x373e3fe89111b9b 0x200250dc0a91435 0x18e444b8c2b1b82 0x370a6e8c0c11146)) (q (w 0x9ac48883f5058e 0x370e0608005112a 0x11943fe8d43083d 0x56c40087f509e2) (w 0x225445f82491856 0x37444518639112e 0x21ea6a1c2110182 0x112c6e087af104e))) (q (q (w 0x37065d0884c904f 0x11f418e835b066d 0x242c32a839f02c2 0x374622f84630cba) (w 0xa04118819505c9 0xe46e887529ba7 0x197432a81610002 0x21ba01cc0c1000a)) (q (w 0x12dc6e980391742 0xae410880c10492 0x370463282bf0576 0x1b9c12b8c650572) (w 0x225c44a86ad0d2e 0x18fc32086431232 0x209c451863b0c72 0x2a1463248279a86)))) (q (q (q (w 0x175c0668639112e 0x200440285b91b83 0x209e0608d43104e 0x30444a88bf1b9d) (w 0x1d143044d4388ca 0x1f946b04dcf8d0e 0x225c63282b911a2 0x228c31d86391232)) (q (w 0x1ebc23982d90422 0x4526b0c2530896 0x33861c581d919c2 0xf442988d31b85) (w 0x350c48887fd09d6 0x18ec31c8919112a 0x12dc42484651146 0x35866b082110182))) (q (q (w 0x358443d85bd1b81 0x209e060882704a6 0x2bc410b81970071 0x1ab444a82470496) (w 0x2adc32186e70c7e 0x3040668639112e 0x358615c88088073 0x1a5c3f68d8f0072)) (q (w 0x33431c86411a86 0x94c5e187d50fba 0x1fa43f185b909e2 0xe606084b7104e) (w 0xe43e7482784aa 0x237e22588de9b1f 0x37066c78827082a 0xf43e2890f1b85)))))) (q (q (q (q (q (w 0x24443fe84dd09d2 0x246437688951a86 0x1194451863b0c72 0x2622487c0c1096e) (w 0x1f346e8c0cd1106 0x36bc5db8427185e 0x1e143e1890f0fa6 0x363c41380390182)) (q (w 0xe601c87b91b82 0xfe2413c3531215 0x11646b2490f807a 0x5400c82fa976f) (w 0x30be188830d06a2 0x2c3400c82ff07d5 0x35961a88015001e 0xcfc19e83051959))) (q (q (w 0x15c18e888e995b 0xf344ec4d8f817e 0x2f524ecc4590bb2 0xf43fe4bd58182) (w 0x30444a89111b86 0x243c6e14dc188ca 0x243e44a80c11222 0x370e20a8bf30e5d)) (q (w 0x30ac5e6894f1219 0x370a486c4650582 0x2eda6e1c41517d2 0x1f4a6eac5d7196e) (w 0x158462b4dd784a6 0x376e67d87849bb3 0x377622184551419 0xfd202ac3ab00a9)))) (q (q (q (w 0x2a9a6efc469078a 0x46c6714aa7878e 0x11ec48f8ac499c7 0x7943a54ac5989e) (w 0xd841c580149bc3 0x153e1c2854e9bc7 0x17fc2ed852d19f1 0xc4c4bd4cf98bf6)) (q (w 0x379e1e683e49bcb 0x319425f828d0305 0x246444b86f70456 0x844066863b0c72) (w 0x37a624984df0182 0x1cb26f5cd530199 0x33e26f6c2110182 0x5ca6f7c459023a))) (q (q (w 0x16d20b9c2a505a2 0x4fc1a88df1879a 0x5cc6b74df3827a 0x156c62b41738b6e) (w 0xbfc05a83ea9adf 0xd4400c800f002a 0x8826fac531185e 0x26e2da83eb0136)) (q (w 0x37de2eb82d717a5 0x17dc0188b5507c9 0x6f45af8dc09bf3 0x225c488826b11a6) (w 0x33431d86391232 0xa3413e80c1115a 0x1f243b387c51bda 0x8441f787d313d2))))) (q (q (q (q (w 0x1e1467c428d800a 0xa3422c811d054e 0x16241c5800e851b 0xa9417581570b22) (w 0x12b425a85a914b2 0x110c22a85c907ba 0x136429284f3179e 0x35ec069428d851a)) (q (w 0x22b622c8bec85d7 0x16842d285c51bf1 0x2ef61088bbc979f 0x2dcc65a85d9185d) (w 0x30bc2ec8b7297db 0x2e6c5c8855707ba 0x130265acbe90a4a 0x13064fe82490b32))) (q (q (w 0x33e618d80c11119 0x16dc2eb87851695 0x310c3d14b4b95c2 0x16742604d7b827e) (w 0x2d2c3e948e391c6 0x273612789cc9697 0x370622582ed0911 0x34ba6fcc5ab07c9)) (q (w 0xa9c6f74d2f94fa 0x37ee1698be49bdf 0x37f6221845518b9 0x340466f80990321) (w 0x13d429285a90bb6 0x22dc2958d648133 0xcc41ca4d018a5e 0x112c0188de48663)))) (q (q (q (w 0x238e06088e29bcb 0x28c46ffc2b91861 0x380e04b80b49c03 0x8e233ec67d18c9) (w 0x2dcc48284d90b52 0x379211cc4f30a4a 0x17ec29584d98b56 0x37062258dc1174e)) (q (w 0x3644702c2ed091d 0x38144724e078bf6 0x16ac6f283e5098a 0x37062258dc11c0e) (w 0x16ac4bd4de58f76 0x2e9c2fd8b551c0b 0x382611d80b31c0f 0x340622587931a01))) (q (q (w 0x1362705c44b1c11 0x36462258d91098a 0x2dcc706c5a11785 0x2ffa707c44b09e6) (w 0x205e20a844b102e 0x2e9c2fd84a71c09 0x30944bd4bff8896 0x30962258c2f1bea)) (q (w 0x546fac35105fd 0x245c4c585ab08b6 0x112c6178c2512f6 0x17ec5ff8e0c88b7) (w 0x1f1a48bc4150896 0x1ffa5ffc7cd09c6 0x16745814c259ae2 0x225418a89ee9ae3))))))) (q (q (q (q (q (q (w 0x56c31c820d112e 0x2c860608b2101a2 0x45a702ca9b1381 0x1f41ca4e0d8092) (w 0x2f946648d8080fb 0x3606218847c872b 0x6b40144e11873e 0xa845e24029811e)) (q (w 0x2dcc48285a9054a 0x7d40c841ad8a4a 0x25142ca838683eb 0xe1e6fc85fa8543) (w 0xb9417081e31971 0x25161d18d80920b 0x10ea5e2c459197d 0x371c115443b8cca))) (q (q (w 0xa1c15f8d2a997f 0x37e63338d81920a 0x328a6e4c3171b91 0x141442b40c38186) (w 0x7042a84ca38a06 0x328c28289910cbe 0x197e14389048aa3 0xcf419a80230615)) (q (w 0x8c34d8c608047 0x328e19a835b1323 0x384e3338cd51209 0x263a70ac9451bf1) (w 0xfc425e4e17912a 0x9424f43f18b32 0xd941b084ac897b 0x26b270dc3bd1c33)))) (q (q (q (w 0xa1a70ec0c11a86 0x48c3a54e1f8c4a 0x4943dd4e2180b6 0x276e1e689da9c47) (w 0x197431280c316b9 0x2bea5aec2bb1972 0x360c1584afb80b2 0x90c26142b18ab6)) (q (w 0xfe2261c6f71462 0x360e44a8a310c06 0x187418380590675 0xe0c2378acd0da6) (w 0x28c41fc83c50a06 0x3040bb8bb9000a 0x22544c7831b0dee 0x134450c84d282ef))) (q (q (w 0x1b4e6e483f88c3b 0x17f250cca130c49 0xa843ff4acd86d6 0x1f4a6e4c4650ff2) (w 0x1f1c4f487cd0542 0x2ff2712c3ef0f86 0x1d9c6f487cd02e6 0x1f3c30085d71732)) (q (w 0x2e663dd87850f92 0x1eec5cc828d1c49 0x1f0c3e787c70f8a 0x19a2146cd890f72) (w 0x17225ccc1e90c46 0x36246f24de9979e 0xa3614687cf082a 0x2d2c6c4c0c11915))))) (q (q (q (q (w 0x1f3c4e6831b0f86 0x2c4c12349cd851a 0xae4589c59d07e2 0x315c5d08d3d0a7e) (w 0x38941d380c111b2 0x1f3c18d87c30f9a 0x37e24e6c9cd17fe 0x27343e34de58d2e)) (q (w 0x12ec5e68b7c939b 0x1cba25dc4650182 0x1f3c20a8e0b1a02 0x3872146c9cd051a) (w 0x1f3c3e1828d09da 0xa343e780391696 0x2d2e6ec8daa939b 0x2d2c3938cb71381))) (q (q (w 0x1f3c01c87850fa6 0x22fc5ea49c1851a 0xe9c23d86db112a 0x27344e084650f9a) (w 0xb043e949c18f86 0xe412787ba939b 0x270614687cf1382 0x10546e18e0b0071)) (q (w 0x1cba146c9c1051a 0xa343e749c19c16 0x175416286089697 0x2df6094848a8c13) (w 0x100a680c413169d 0x29fa6e1c3cb081e 0x15d43034a7f8aae 0x19c431988bf0e6e)))) (q (q (q (w 0x1734108822b05ba 0x15d621e848685bb 0x14326ecc43313fd 0x1bf45d685050286) (w 0xfdc36286c90dda 0x17b465385950b9e 0x1bac5a9831b0a26 0x5745384e0b8e56)) (q (w 0x14bc1e04a71858e 0x48c24283470696 0x15fa21fc43f0912 0x304522457f9a2a) (w 0x4f409f85b49c3b 0xa9615285fe9c4b 0x131c59c4e278a5a 0x1632263c4030b6a))) (q (q (w 0x16fc4a64e29871e 0xe2400a832e9c57 0x119c2a3860a9c5b 0x276e22289da9c5f) (w 0x37b263dc4e318f5 0xc945ab4e318522 0xc844714e338ac2 0x9ec625432182be)) (q (w 0x18f40664e358512 0x344042847a9c6f 0x30413586390db6 0xd046d683a49c73) (w 0x7741c28e3908c6 0xb84171828904f6 0x30450380c11762 0x2ed455e865c874b)))))) (q (q (q (q (q (w 0x38ee20c8a229c73 0x16e424b84e909a1 0x176c14c80e09c7b 0xdfc0278c6881c3) (w 0x34ee2778d3a9c7f 0xf9a133c2670569 0x10a41a042b59666 0x198e05886629c83)) (q (w 0x390e17e82ff0805 0x206a722c2530d69 0x2bf434743a38746 0x2bf627484b09037) (w 0x391e2e885cf18e5 0x382a49ac31b1269 0x28c2705c4e10926 0x10742a84a5794ae))) (q (q (w 0x225437b8b531606 0x18ec31c83790dda 0x12dc44780d1148a 0x107618d84e10926) (w 0x1b42633c28f18cd 0x19f2368c34306c2 0x231c581467d8422 0x18ec31c8919112a)) (q (w 0x4fc26b4e49819a 0x13c43dc4e4b8276 0x393e27886b49c9b 0x2542728c4f70d69) (w 0x14945c74951994e 0x329e1e58e24971f 0x4fc09d8013187d 0x244e1ad8912987f)))) (q (q (q (w 0x329a729c35f0871 0x23542364ca78bae 0x23562ee8df288db 0x37ce1f684270be1) (w 0x395609f8139095d 0x1276181849d1be5 0x2962653c5bf194d 0x14942594df38bae)) (q (w 0x1bfa72bc13f0272 0xe2419746af8d5e 0x4fc09c84cc9cb3 0x1ecc2178a22899b) (w 0x9d437b8d170a0a 0x2e04172870f0832 0x1e440c38c5919fe 0x1ae41d385730f4a))) (q (q (w 0x1804009800d002e 0x32e4352847099ff 0x1ecc2178cd89cb7 0x396c17082751a2e) (w 0x14144c4847b0832 0x1c3c38c86f711ce 0x15cc3d28791030e 0x3400b86b9074e)) (q (w 0x23c266cc6010026 0x144c3d98ba11596 0x78c0ef8cd90af6 0x1b6435c83a719fe) (w 0x2b2e009800d002e 0xe8c4c48e3b08f5 0x1bdc38a88e70a0a 0x2b2c34786950d2e))))) (q (q (q (q (w 0xd0c1ba86010a72 0x1ae436c856d0ad6 0x5c0c384f709e2 0x1e440c68013001a) (w 0xe9c3c285730f4a 0x38ba1d1c53f09ba 0x2d7a29cc9d31472 0x2b7c0f185971426)) (q (w 0x1d04171891b114a 0x1e4434a86830c7e 0x1eba2b5c2c10f4a 0x292c3cf84af09ee) (w 0x4fc09c881115be 0x284e28885410f22 0x384c51cc2510f11 0x11ec3d7835f0832))) (q (q (w 0x1d0c34c88e71312 0x1c542bd8a130e8a 0xb043d287910ad6 0x138c1d385410f0a) (w 0x284e6918c588ad7 0x119c29c859317b1 0x150450981df0ad6 0x14e627183a70582)) (q (w 0x133625784cd0a75 0x4e40c384f718ae 0x34411456b827e 0x34a565c013002e) (w 0x336606687cb8f96 0x30fc36c84e31a79 0x38941e183a30182 0x1edc2db85d718ae)))) (q (q (q (w 0x3400b83ef08ca 0x329c3db43a38026 0x5c3d783a30dae 0x1b6429c8013001a) (w 0x14e60098017001a 0x3400b8e4f09a5 0x33fe09f813b0026 0x4c00680171c9d)) (q (w 0x2d3c1fe8e249a2f 0x392c13783fd8bae 0x16ec29c8cff1a2e 0x5c2b983a30dae) (w 0x1ebc0c68013001a 0x392c1fe87b68747 0x14fc68b860b187e 0x1b5a1fec5b919fe))) (q (q (w 0x38941e1887f194e 0x24543db85b70bae 0x225445f83fd0db2 0x5c1d1847b0db6) (w 0x1ebc1d38013001a 0xff612886b48747 0x14e6009800d002e 0x225c632460b8f12)) (q (w 0xe8c3d982730d1e 0x24564de833890ff 0x1a4c31e887f0dae 0xe8c3d987af04e6) (w 0xe8e0098017001a 0x341d183fd0f11 0xe8e3d78013002e 0x3400b8e4f0c29)))))))))) (q (q (q (q (q (q (w 0x21fe56587a30026 0x1e8c43f8cfb0d69 0x4ec009800d002e 0x187a3d1cacb027e) (w 0x318402c868f1c2e 0x236468f8a451c26 0xafc06083211762 0xc6c1d387a50f22)) (q (w 0x138c30582851766 0x143c3db8ba10f66 0x1e8c1d182b91596 0x45407883e88643) (w 0x15ac08d83130116 0x14c02d87850e16 0x39641c78391148a 0x100c05b8343062a))) (q (q (w 0x24b4203876518e2 0xf2c71285cb0422 0x1ecc27183a70822 0x16ec16087b71742) (w 0x5c00683210dae 0xe8c15c8acb0026 0x28e43d184b70ae6 0x5c00686b51596)) (q (w 0xc5c1fc408b8026 0xc86129878481e3 0x22e3d7808b0f1a 0x4fc09c81870999) (w 0x18bc33581e6830f 0x61e72881868747 0x8fa266c0b507d1 0x23522b5c789165a)))) (q (q (q (w 0x2b7a305c34b068e 0x10a459a466b858a 0x1bb451688d28ecb 0x12323d1c1451232) (w 0x1e962018e59024a 0x134c26b8b4f04dd 0x63409f813b0ae6 0x22c3cd84130b72)) (q (w 0x4c00680171c9e 0x4c09d813f1bb6 0x1734205857c827f 0x9be28984df0a82) (w 0x1aec09f88510db1 0x4c00680170642 0x30452b8e0a8817 0x38941e587970636))) (q (q (w 0x1b6426f82850f22 0x102c3db85b7027e 0x4c00683210d76 0x24ac52a413f802e) (w 0xa14108813f0b96 0x3400b83210d76 0x1ecc29c86e90026 0x4fe009800d002e)) (q (w 0x9d4142828b0ad5 0x4e609c8013027a 0x15cc09f81870f3d 0x4f6009800d002e) (w 0x270440b823b122d 0x3e4244413f882a 0x205c48b80b5030f 0x112c20a800d002e))))) (q (q (q (q (w 0x22c3cd813d027e 0x3e470343218ae6 0x1cbc6c880b5091e 0x4fc190840b8896) (w 0x4f400680170ae6 0x22e045879b082a 0xb9209ec43d0911 0x1134331413f83ca)) (q (w 0x14e6092848a8643 0x34009808b1045 0x16fc3d2408b802e 0x198e207840a8ad7) (w 0x1e462dd84130805 0x1e7e48282891971 0x224a3d2c211137d 0x1c8417f82fd0822))) (q (q (w 0x22c1a2834f0692 0x2356199849e90ff 0x2dc44d82510dd1 0x22c17f82fd081a) (w 0x21fc35f82c10b76 0x242a43fc8230d6a 0x74c2b7492b93a6 0xfa20e9c4d709a2)) (q (w 0x391454e49bd8822 0xd3c1a4872110fe 0xf9243fc08b068a 0x19407e49bf881e) (w 0x270622683e481fb 0x10bc21484631215 0xa3c0a18cd2945b 0x2cb41f54a39943e)))) (q (q (q (w 0x2552565c4270866 0x8942f64adf89ee 0x1bb444e86b3175a 0x144c2e68d450df2) (w 0x27945bb42258926 0x1a0c376889d0e2a 0x30412489fd0cfe 0x56c26882110a7e)) (q (w 0x2b3c17e8cfb09e2 0x1ba41a7834910fe 0x1ae428984e507fa 0xbec1a285e515be) (w 0x1aec2b983010116 0x13fc70549e584a6 0x16dc4f286d90182 0xd2443f8acf05e2))) (q (q (w 0x179456f86b9069e 0xc0404582fb068a 0x94c35d82850ae6 0x279227fc3fd0dd2) (w 0x1afc11286d90b72 0x179456f86b909fe 0x2b3c17d83010ae6 0xd3c1a2834910fe)) (q (w 0x8961fe86e90116 0x30b415c8ba10d7d 0x2ee4366868718ca 0xc6c37482530d76) (w 0x89435e80390db2 0xd2443f8acf07fa 0x896045834f068a 0x13fe62e841512f5)))))) (q (q (q (q (w 0x133620a89c10999 0x318430f80571489 0x23f41848305078e 0x144c27289350b32) (w 0x1a3406083a70636 0x317443f8acf05e2 0xc0456f86b9099a 0xff411286bd0ae6)) (q (w 0xd141a482fb05fe 0x15ea346c08b069e 0x3041d382491b46 0x134429f84cd18ba) (w 0x16e467d84f102b6 0x1394289868d0db2 0x15cc35e8adf0d72 0xbfc17e82fb0602))) (q (q (w 0xd141a4887f159e 0x16741fe808b069e 0x30449a4225844a 0x1afc2eb8c10899b) (w 0xe436c85730a1e 0x21fc56783fd044a 0x22c1a783450692 0xbec1a7822509fe)) (q (w 0x22c17f83450692 0x150454942258d6a 0x1a3667a890a89ff 0x208a374c44d07d5) (w 0x62c5ab4225844a 0x13bc2d485dd0bbe 0xfda0c5cbe30aaa 0x17746f8487f8b2a)))) (q (q (q (w 0x2796620895492f7 0xda62d483691599 0x11ec0dc82bb1459 0x27f617282e108fa) (w 0x28b610c8d57154d 0x1cbe20a88170e5d 0x16ac1b58b750b91 0xf9c1f688b70b4a)) (q (w 0xc6c68c86ea902f 0x2e450c865e916f 0x277e4ef887a8cbf 0x11f2566c5cb1635) (w 0x2cb61cf8adf885e 0xfa253fc32514fd 0x277c3e944a98952 0x2cd659f85b493bf))) (q (q (w 0x222019c0331b61 0x49c59fc093071a 0x3046b9822696eb 0x2dde43f85ea844f) (w 0x2b5a5d6c63b0199 0x30461088ad78182 0x84430a8ad71079 0x236256bc14102f2)) (w 0x61fc4630732 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,99143871166988698312605766),(19,15680038727219794739205),(20,515044718533180521813973803150),(24,120960776290437),(25,120960775921797),(28,139103724535895),(29,193528878473313),(32,9076843046387410083975),(40,7305658333200229924999),(42,12101573076290661130247),(55,87970997067791),(62,1071971074416623751),(64,1148531716178313370),(69,1335409),(76,76473819441643715665666210),(77,619044376919515665840421159092),(80,12081062043),(81,123709555343505),(82,118209647976595),(97,1787976885251268612),(98,188022327492615),(107,155039394127890),(112,9334921800491271078035),(114,981889732597473426),(119,292768064666484758),(120,1540282755446333462),(126,56825896815999337094086801),(135,7010550965915685666961),(152,6247244631740855199448113017634822),(153,76775681939149551442460846),(154,139103322169492),(155,628949711360424914528448520347),(156,89618586804285),(158,123709756735648),(159,1441214007528095761),(163,1315079681447600132),(171,810742502202318980),(172,1026915284316102788),(176,1324114368627269638),(181,616568497283720817802066059390),(182,126455112851590),(183,126455515504774),(185,77078356174462718240612514),(186,9187550532977523703905),(187,124833692506833550320599127),(192,122113314269304002955452469),(193,38085074315869460290191404),(195,8302025743847260397717),(197,1148550411634155682),(200,102266259734690),(211,9335097462319832858797),(214,76473450466229845700911272),(223,170427658133519),(225,20669964324),(227,129359121261711106125381646),(228,136904768807128),(229,860289795288826018),(230,515045624710964332880672653447),(232,136904768807137),(233,628947897750361596845895565510),(240,1441187618913361937),(250,8892168410377017901201),(254,869296994543485073),(255,1085473625552068770),(261,1080969475564830864),(262,1071984270166769830),(268,1396277519539953683),(272,102266662445202),(274,80273342496881),(275,391846156487131144),(284,9335174030110769250472),(290,170428396429350),(304,1720444885033402462),(307,9298023808193461977243),(309,227055460081726),(311,38388006967746293205008432),(312,1108009767241474203),(313,1441220604597878837),(323,14905446628856040898589),(326,1139547610224590935),(330,307041168527758110209454997532),(336,572019281996005463),(338,1139540462862344365),(344,42374274412031141592333892354777186460),(346,66498890018109782437937286),(347,1135011022027219100),(350,14905541226988472623148),(356,68916889231285583149793437),(360,1148524020670759074),(365,108505778346419773397311553),(366,38388006967725399866834997),(373,32988905897992),(376,80273342496835),(377,8276134276314787336632057165553712),(378,15680241429891399680048),(379,218259904036963),(380,138554573168781),(381,887298196832829572),(382,896305396087570564),(383,950348591616016516),(384,124804368744580),(389,1459221259950268420),(393,125358017388676),(400,123709488013469),(401,812187197062890234389511913540),(406,1927609366165815349),(407,126457663250566),(408,71939572733229025648033926),(412,16711868566),(416,15053020595190753755202),(418,923326993851793540),(420,932334193106534532),(422,77078319244940828349309135),(423,986377388634980484),(424,119860593524899),(430,484580867950477526198262923972349360717860),(436,1139535514053419196),(443,13577312604388730724423),(447,1148550411634647238),(448,1860056472676393039),(450,1842030525603495980),(451,1139531666500911292),(457,131957436235919),(458,1148550410023567522),(465,32038895664264827462058000),(466,309517049934625056153391317009),(470,34156139369260889183625233),(484,1801489334743490578),(488,1108005919353659527),(489,1121515068900688019),(504,108202919607636519708975187),(509,188022797295683),(510,1121495822816559236),(514,118761685827734),(516,8523368657784919343254),(517,626470203840308023136489717892),(526,2555893128923655251886275052093448),(527,115465033918161135642271766),(529,1108004270019068039),(540,262472305979671133941301526556),(541,307041169708493860410606764060),(543,139103322202328),(547,139102919516317),(551,1139547060267884750),(557,76473007712840831697797300),(566,262472306053458114634320543810),(568,12913288357382778961998),(586,1148554810352263265),(588,118761350340756),(590,940899717311947450200185339941),(593,881501563393400308432514744324),(596,1049457474527338644),(597,16980025501),(605,572013784035156033),(606,107598382910851810972704773),(607,13208377720715449483311),(608,31435871731111196553953302),(609,124825649627337670324174911),(610,139102718140621),(611,619044377177806114969183994034),(613,8560320698774472663204),(614,508963389252026455),(615,8302025743848468701344),(618,125358822563987),(620,9335183030162929942732),(639,108203546837467972772839511),(642,1612349146651205719),(644,391848905870377013),(645,126457663250575),(646,279808000370424893023302664236),(647,572019281996030039),(656,13429734148748914294828),(657,500916249433740747871160036878566971506754),(663,139104395944152),(668,123709823779009),(669,1135039063399170220),(670,1135037413527748780),(679,277332120402588641210264829996),(680,487322567291523635773375323645597236953154),(681,13503584176538181550126),(692,1144046262788341966),(693,631418941572179510276503642246),(694,1080995317645164718),(695,1144046262788145326),(696,1144045712428351662),(698,1013430327178821792),(699,12987016795678822875185),(700,12987016794579311231025),(703,11843318662559812943920),(719,2695489),(753,1144052860663316666),(770,14093884496543895789647),(772,210015244501051),(773,140204243116195),(777,17114710206),(778,16712007895),(780,1751936540138848260),(781,855771900667936915),(782,74357719601440902302318798),(783,1787965337157812228),(784,20671078453),(785,1751958533056086060),(786,1823994134176776196),(787,1842008532686258180),(788,1724931989905834064),(789,1878069770264739893),(790,8117414155483744444556),(791,1769972931565568044),(792,235852828254300),(793,3547445),(794,136903761657942),(795,3547409),(798,3449113),(800,3514649),(801,3547417),(803,3416349),(804,16711868551),(805,3514653),(806,3547421),(808,3350821),(810,3252519),(812,128452426897000134244352014),(813,65289927286972264288927876),(814,1783483730447679532),(815,53174799185892145231849694438059335686),(816,1819512527466643500),(817,626470203840308022586733904004),(818,12876304794493026664514),(819,14942340130748496445506),(821,210015244632123),(823,11252991316006586122306),(825,4612194978517769166877),(826,3121461),(829,2150175605558518084890695901233196),(830,47832917049397),(832,3449143),(835,3547447),(836,968378384227901575),(837,208915598762076),(838,285879952189649323800356369704677015495351146732011564),(844,3547457),(845,3252549),(847,3318085),(848,3318087),(850,3318111),(853,3023177),(854,3481929),(855,1616849446199934984),(857,1878068121400131634),(858,92368775725188),(859,14610298737421724516418),(860,1026900988382969956),(861,864771401797632064),(862,1134987379439861884),(863,1143994578694602878),(864,1080944183911415920),(865,292766964349321224),(867,3449175),(869,3514711),(871,8560329705974398263431),(872,5152328797761643523429053203087534),(873,59157582676319694354885823030234365956),(875,963850593599782998),(876,1035908187637710950),(881,8117436690524915531916),(882,1008886589873487968),(884,1013425378033901716),(886,3416421),(887,3449189),(888,3481957),(891,3383655),(893,3449191),(894,3481959),(897,277331515939669825596911108140),(899,7674638256168252850309),(901,657604719426961424),(902,1441221708136063035),(906,3481969),(907,65591494578024475215929478),(910,1860053722890649650),(911,1134992872366907445),(912,136354073264332),(913,14130777969297078075414),(914,1139534415280095380),(915,140204712886445),(916,9335178533160573698252),(918,32988906012694),(919,1139547611030364308),(924,14130714927699797540944),(925,13577366650332836798481),(931,88514981232656),(932,1035926876180766772),(936,4685968444013859700798),(937,119998505593084561080893444),(945,9224493560170953719986),(946,1711436585126076507),(951,810733703222796349),(961,8301958157414907936913),(963,15053034108739421585474),(965,13208440776058035019846),(967,9408970018003512787175),(968,1121520016703504582),(969,1085491220020134095),(970,140204712763580),(972,9408979020254428192974),(974,114861087508177387602190381),(975,122113314260296803700711487),(976,623994625845600194305648066696),(977,15385071003414905135109),(978,562985691710398486),(979,626473226597632967273738862802),(980,563012082002829357),(982,37783101282018770190213128),(984,140204511649982),(986,77078171576397250046582941),(991,12101573076292473487368),(997,218271849136151),(1004,3837359667078345818120),(1010,169337474687026),(1015,572019281995890755),(1016,9335043396581027332258),(1022,1540300898059345990),(1028,140204713099454),(1029,13171538280711226884156),(1030,218257487486980),(1031,72845344589573134576918664),(1032,1720444883154198590),(1034,123314603042287727034376258),(1035,9335174029560409424020),(1036,277318517883936931955645480969),(1037,1445725307562344510),(1039,9408654724793481052317),(1041,136349240836228),(1043,507587455961990950708201242668),(1044,74357424381469331744735366),(1045,3023129),(1050,572017632325853249),(1058,238052656554037),(1064,4686036006804967137333),(1068,4686036001307006525505),(1074,38388006954236044213231703),(1076,13577312602189103489072),(1078,1720444884026400827),(1080,12987079847173117673559),(1087,1540298698364862486),(1088,12618036870511105556559),(1089,2892057),(1090,1720444885033271358),(1091,15237582618667923464254),(1092,1116998822943662096),(1093,279807698323500494243930701892),(1094,51682885550102),(1095,423386198426435592),(1096,20670021685),(1097,1148536666665402566),(1098,3383639),(1099,3383607),(1100,2547993),(1101,4161183766),(1102,3416445),(1103,3121505),(1104,1589839396126687324),(1105,2293847),(1106,14093884496544566927422),(1107,17114710227),(1108,4685981958110806671377),(1109,2809878),(1110,139104999710877),(1111,170432557203478),(1112,1589840493758890006),(1113,1544804497485185046),(1114,1540282755446104086),(1115,196269738483794),(1116,170428463489046),(1117,140204713017564),(1118,7969804170247281492020),(1119,3383679),(1120,3137917),(1121,4685896380921458180118),(1122,314474553079800153585719410768),(1123,1387154319325175837),(1124,139104798736604),(1125,106115691282594),(1126,13208364209916567396422),(1127,140204712886460),(1128,136350247157824),(1129,1387164214124494853),(1130,107598382910851810973065287),(1131,1148557007965921461),(1132,3579091736498750930966),(1133,4686022494356415168604),(1134,210562987049040),(1135,139103322177729),(1136,226505905651792),(1137,468430991934406694),(1138,139101979844796),(1139,3514721),(1140,194068164886588),(1141,2629941),(1142,3137879),(1143,1720444885033402430),(1144,140204713017532),(1145,1860056471401144342),(1146,572025878461734977),(1147,3137857),(1148,572010484829003824),(1149,38388006967746290789105712),(1150,32644834507279763107266628),(1151,869296994543542434),(1152,136905774579798),(1153,1148541612990840974),(1154,14906410425567597305916),(1155,139104060145843),(1156,571992890159792166),(1157,262470492037476332793191841836),(1158,4685909891719199367190),(1159,15237582618118167650308),(1160,1860038328989302806),(1161,1477237858623922246),(1162,18792521943),(1163,1139547610292166844),(1164,3416373),(1165,20804255763),(1166,22078996488),(1167,1585336894333083677),(1168,1139531666702352538),(1169,1139534415280079053),(1170,140204712927420),(1171,10478313637150787346444),(1172,227052506890262),(1173,487303126926414804873430394193598350737452),(1174,4612235510911798231069),(1175,3121509),(1176,1391681012522254396),(1177,14020097521897922011165),(1178,4169428084752600719382),(1179,1396185707835703334),(1180,226503757905980),(1181,8117414164280441471121),(1182,4612235508163824566332),(1183,9076816018191502762162),(1184,169330361204789),(1185,2271904730338006202848682145497134),(1186,1585329197751574557),(1187,3449161),(1188,3837359668177857445896),(1189,3837359667078345834504),(1190,140204713099502),(1191,3137847),(1192,517249969402264412111896883739526091358252),(1193,136904499298368),(1194,76171182117838041390874820),(1195,1139514621721690274),(1196,4612235510914550038588),(1197,4612235510914415722556),(1198,76171182117838041390874757),(1199,7708197100478707265419444872511524),(1200,1148557009375502556),(1201,175930383802416),(1202,108210298332288151586324518),(1203,170428463489062),(1204,1139514621251829917),(1205,4686022487209388245054),(1206,2810167),(1207,3579091739247999860806),(1208,1396185707835727910),(1209,1711437685778513980),(1210,193521630584926),(1211,4612172460519632535612),(1212,4612235519711112863836),(1213,1148553160078090418),(1214,117661570228358),(1215,136903560536150),(1216,869291495843684413),(1217,2398355985748044693540),(1218,292768064666509362),(1219,68723839320117),(1220,193521630584924),(1221,1031445275443699845),(1222,209464549187676),(1223,188023401275411),(1224,446468079780833630306850659425438015209538),(1225,1148555905367113890),(1226,594278926303732231058777817224),(1227,32040297616812779986280454),(1228,1445724208050831420),(1229,1585329197751713809),(1230,3468379744108309430294),(1231,8117553784115428565140),(1232,14020088513050473963612),(1233,1044961022799282309),(1234,2891784),(1235,1540278906014556182),(1236,3514697),(1237,114852565098909483380736049),(1238,3375126),(1239,2547734),(1240,3355754518),(1241,175933739753537),(1242,1121521662883037248),(1243,76171219038349435975631020),(1244,855786744276295830),(1245,9076816018191838306482),(1246,1121514518809706644),(1247,1013430876867543236),(1248,1013428677508628637),(1249,8117414171977224265868),(1250,136902151143476),(1251,13209264929842041069615),(1252,12101573076292473503812),(1253,7708197100478707265419444872773700),(1254,139649251549247),(1255,851279847053607069),(1256,3023201),(1257,1612350795918622799),(1258,1589827848435712068),(1259,3837359667078345834564),(1260,16980336797),(1261,17114554525),(1262,2293897),(1263,17046683700),(1264,35738154827798),(1265,2531609),(1266,76171182117838041390915780),(1267,7674638254518985392264),(1268,1144031964371361887),(1269,2695176),(1270,508942496181698577),(1271,12618969110135272095766),(1272,11275468809),(1273,154487894016080),(1274,53332488617992),(1275,9335097462319832473764),(1276,47834259308566),(1277,140204713017569),(1278,479170744280076426255796122605867265130540),(1279,4612194980717128286268),(1280,136905372655785),(1281,136903559659584),(1282,2629913),(1283,2629654),(1284,35738289045526),(1285,963856642323177606),(1286,981897982156111924),(1287,226506979418206),(1288,135255031472278),(1289,34156213156237182209867824),(1290,95668787273862),(1291,572025878327337020),(1292,1824111785142272006),(1293,990895282853224595),(1294,62870636653085369849487502),(1295,14020088513050473570349),(1296,631423777865852867689424634001),(1297,311992929939422362203222278210),(1298,9298023808193998979227),(1299,118761685811348),(1300,1441220604597764125),(1301,136904231526496),(1302,6937351639313526013236104986640403),(1303,1085498367650930864),(1304,124825649627337670324174870),(1305,12101573076290661130248),(1306,7674638264415596716168),(1307,14093884498193834369118),(1308,114859316620751259287593005),(1309,1121523316177813670),(1310,66497856833787026402869393),(1311,631419243840446821342454792354),(1312,1148538315999994054),(1313,869298643609600157),(1314,468418346409443336),(1315,1085495069048594558),(1316,32644834507279762436161544),(1317,279807395833728110513388732462),(1318,626464157218722869561577939092),(1319,279807698323500495343442067494),(1320,7748766872050630666602952947974206),(1321,1085491219751624864),(1322,14020088513050473963580),(1323,8377266591295115421459993787416598),(1324,1139548160853319868),(1325,8892375604549595537584),(1326,309521886228293921513503588400),(1327,1148553160883462334),(1328,1477242807164370961),(1329,124809201172684),(1330,314474553079800153584981114928),(1331,855780147206471825),(1332,9298023808193663434908),(1333,1148555360443285615),(1334,139104798736572),(1335,140204712845505),(1336,38387896273771601955954735),(1337,108313439338637),(1338,72846082459336082153635976),(1339,1085493419445690537),(1340,520012606274994458467547663706357156675663),(1341,9408924972108614082722),(1342,1139516821281816738),(1343,74357830281905344760963279),(1344,70126147164342885991891080),(1345,9408947495604107706530),(1346,140204511772735),(1347,1396256088727183382),(1348,1130533264211607716),(1349,1148553156588044450),(1350,123709823844509),(1351,990910679371653277),(1352,1139529467074879645),(1353,13208364209916567371863),(1354,5172611206156221633643797888123037),(1355,990910679371653253),(1356,1135039063399170237),(1357,1139543211641315501),(1358,981897982156210240),(1359,1720545490481061935),(1360,13577871053491706593360),(1361,1148524020469465245),(1362,53199119357155448965939336),(1363,188022797295635),(1364,77077913146324988097437841),(1365,208924121587772),(1366,14020097521898996146236),(1367,1711436584052031547),(1368,136353871487108),(1369,1720444884831576111),(1370,8523368657781697724548),(1371,170427591024662),(1372,114859759342597481028878381),(1373,14020088501504192159789),(1374,1711436584052072507),(1375,13208337187768711766095),(1376,9408924972660920287408),(1377,13134568226422474448964),(1378,980554901272097694702830632989),(1379,9335043396581295685780),(1380,120960709066900),(1381,63475837468670134038831197),(1382,9260828528286292754461),(1383,981902380337037398),(1384,940942028867007175288410374204),(1385,108312969494662),(1386,1477237858892283921),(1387,9372067478671474016309),(1388,990910128676315293),(1389,118761685434439),(1390,14093884496543492988990),(1391,1585335794821365837),(1392,1148557009375109293),(1393,8892262985418631422092),(1394,1085494518219399313),(1395,9408947495604308951197),(1396,2271899778577775274351287710793772),(1397,1116978477883990077),(1398,135254360244374),(1399,53332622835720),(1400,35738289143830),(1401,35738154827784),(1402,468418346275225608),(1403,3837359653880313552904),(1404,17114710209),(1405,1477237859160735749),(1406,9187519006130528878756),(1407,1085473625820594321),(1408,1026939476390346884),(1409,1540287703248683030),(1410,1603343596529541197),(1411,76473450452699253461885090),(1412,76473782548131927001776290),(1413,4686035998008270356540),(1414,1026940575633998021),(1415,8412697201091672653972),(1416,3800484190578643615766),(1417,272378244514550809819443871766),(1418,197366498344998),(1419,1148553161084338338),(1420,77078097883988301180059805),(1421,4612235510912603635741),(1422,4612235516959917588540),(1423,122408425186410819356295234),(1424,8781695141198728511496),(1425,119688342092277903713206338),(1426,136903963369620),(1427,1585335794821480477),(1428,35738289143861),(1429,1108003719927218247),(1430,193522435891277),(1431,1148557009711145135),(1432,4685765761686911189014),(1433,896315842521899142),(1434,628949711360424920577775976626),(1435,74357498236005667501834374),(1436,15436906723),(1437,9408965512754752176334),(1438,1085491219013042333),(1439,7637744768020833730696),(1440,1585320401255948368),(1441,66498484090639526938181777),(1442,20937876497285489741964483696322510914),(1443,140204713058509),(1444,7674638264415596716172),(1445,139103523110999),(1446,6493974569610130817159),(1447,140204444549336),(1448,18790662151),(1449,13134644787616005505101),(1450,130307430326404),(1451,9408911461862038323398),(1452,108211847831768195333365839),(1453,1396172513696170031),(1454,3456759802611396243640586916811338986385719300),(1455,51509735027119074660946957828498800644),(1456,1711436585126060123),(1457,1148554809681158351),(1458,14020088513050138124341),(1459,131407076188294),(1460,131407277514886),(1461,557138307421240675575851663511),(1462,1585329197751713884),(1463,193520556818449),(1464,18790662161),(1465,1139548160853319900),(1466,62569032400989367489888392),(1467,940937797626638517488289628182),(1468,9408965512754282160262),(1469,3579091739247999860758),(1470,1013430876397346961),(1471,111225344855152483302383633),(1472,34156213156237184021954608),(1473,1049447026616762533),(1474,71939646596776409890603142),(1475,37782510954696409709248534),(1476,13577312602188096593959),(1477,120960977502356),(1478,8892375604550803300525),(1479,1139543212379906212),(1480,1121526065091354820),(1481,99517077823622),(1482,1540287703718486038),(1483,140204712624285),(1484,33853833920188962826453008),(1485,1121527164602982497),(1486,6936846556150277352341345514569732),(1487,314470019275912684101796749334),(1488,140204713124030),(1489,4685981958660562739208),(1490,314470925970277389025893597192),(1491,139104060448956),(1492,262470492037476332793661743148),(1493,1477242807164387345),(1494,3407894),(1495,3579091739248268337174),(1496,563003285842878486),(1497,563012082338471996),(1498,14020966716625669070893),(1499,1139548156356477085),(1500,188022327492678),(1501,9224480049372071608498),(1502,35737684910102),(1503,1013428677173084308),(1504,314468809833471633322033012780),(1505,136905708339425),(1506,140204712566941),(1507,3547158),(1508,3547223),(1509,9076766473647597731975),(1510,12655038445049581412374),(1511,1139547611500151004),(1512,139103322169540),(1513,9335178522162974015650),(1514,14094852773212156780609),(1515,1080994217999245484),(1516,38387896287281850679541840),(1517,140203907334319),(1518,9408920436071313178774),(1519,4612235510914549817373),(1520,132506252443793),(1521,140204511731943),(1522,140203907473598),(1523,4169432588352093732872),(1524,136905372786904),(1525,139104060186781),(1526,9335137994716076425385),(1527,1139548160517439645),(1528,9408979014204631015586),(1529,136904701681880),(1530,1013428677307007121),(1531,118761685573767),(1532,118761685328007),(1533,131957302001805),(1534,140204511797438),(1535,131956831748201),(1536,118761685901447),(1537,169333179818037),(1538,136904768684247),(1539,1108012516356276359),(1540,136904768757975),(1541,9335137996365948010660),(1542,71637304344289428509073540),(1543,9335097462319832539309),(1544,5838905380),(1545,1387177408264028189),(1546,138003206561927),(1547,1441220604597878813),(1548,120960775782547),(1549,8892402629995650343087),(1550,74357719601440902302277839),(1551,1040457421158785193),(1552,1148538865957093530),(1553,140201759989950),(1554,1080990367291875392),(1555,1720444884026613847),(1556,1013428677374484637),(1557,1396185707835727894),(1558,1396185709312221237),(1559,125908712800453),(1560,17114316911),(1561,572024229797994543),(1562,1400689311288770625),(1563,14093884498193632993367),(1564,193520556802065),(1565,1108003719927611415),(1566,609138741206458775317888958598),(1567,436896997912920086),(1569,1148554810352263394),(1570,2547799),(1571,138003474841748),(1572,8744747577974843482260),(1573,2576128491667288936085707345477676),(1574,124809335308436),(1575,193520556818509),(1576,30830043577577798159613956),(1577,136355548766289),(1578,210560839303228),(1579,140204713124078),(1580,13577312605488242499632),(1581,136905774579814),(1583,7121298999746992775313),(1584,119687567288493311217205314),(1585,990907379897245829),(1586,170430141284405),(1587,2535563670948496279326199803977774),(1588,1148550411634647206),(1589,9076870068535266394247),(1590,14093884498193834369086),(1591,1010265462141191375150966882370),(1592,136904634458318),(1593,309519165997544756919495245870),(1594,33249297426088229769560086),(1595,84931097580054907558871062),(1596,69823350931509),(1597,12101573075742046683204),(1598,1148555359906750654),(1599,1842020080779714564),(1600,1062977070778040357),(1601,15385134050510213890067),(1602,126045163959114853190877234),(1603,104464343285787),(1604,1711436585125765173),(1605,4685909891719535009814),(1606,139103322169477),(1607,2150158270771006118245676999983148),(1608,5838979125),(1609,11806479219254303899693),(1610,111225344864159681416142893),(1611,15089914069593136472110),(1612,13577312605488242360365),(1613,1477288986652958799),(1614,945894393560867997995703517246),(1615,66498188942734347585355909),(1616,13208422760010325221414),(1617,446468079780833630306850686450884338565186),(1618,13208337187768711503919),(1620,1720444884832075841),(1621,111225344855152482161532945),(1622,3657466509564609364549745593785629328673931268),(1623,8302025743848468381841),(1624,66497561474192870334038068),(1625,1396145024831709222),(1626,9335174030110903541857),(1627,140204712976559),(1628,1819512527936544812),(1629,2150173131189928839054456693186604),(1630,1135026966690889852),(1631,122112871452837652644347933),(1632,1035947774888738918),(1633,140204243271907),(1634,1085493417432424617),(1635,119860593524904),(1636,17114734767),(1637,9408979020803512639650),(1638,140200551743650),(1639,59243416400319521383055493),(1640,14020088505352482988085),(1642,14905446628856040955950),(1643,756690507694350397),(1644,26644512834),(1645,123709823778973),(1646,6494042131851214160008),(1647,1085469776657326242),(1648,34730280319139297086324912641604296846),(1649,76472675441733133644497041),(1650,1148555360443424967),(1651,139103053660188),(1652,9408699769036695945373),(1653,11363649248705133297709),(1654,1324114369768120326),(1655,14093884496544566591535),(1656,11363685274753373192237),(1657,1085491220020060320),(1658,945897415875457571913424764975),(1659,1013415480079679516),(1660,6912983127),(1661,75264155684703894810968198),(1662,628947897750361596845895303334),(1664,1148554809748234455),(1665,16644177929),(1666,74357830281905344559308966),(1667,1117016417277452433),(1668,111527465611576749402406934),(1669,77078356133923176916418720),(1670,1139536611148849264),(1671,9335083946569658286237),(1672,9408961000907847622825),(1673,188023401275474),(1674,3023169),(1676,227054990278726),(1677,111225344864161882049978405),(1678,11474370266987869544486),(1679,4169428084752130891798),(1680,172884213794315999365151217887529065201710),(1682,140204511797441),(1683,14093884496541143916583),(1684,61146779975913701523868611845883478020),(1685,1441214007528112175),(1686,1148555360443424943),(1687,9335137989766461898914),(1688,77078356178969068458991778),(1689,1148557009912299682),(1690,62129386864657),(1691,140204712976591),(1692,9335137989765186732189),(1693,626473529050466815860102471842),(1695,16644571189),(1696,16643530805),(1697,15238055566999756218455),(1699,631424986976148929154229993622),(1700,311998672742776795077575876647),(1701,51510140682745135012031167555195731990),(1702,1148520720055378070),(1703,8892344074404938490016),(1704,66497893727275173822021780),(1705,18858082357),(1706,8117553768722064375948),(1708,1441214007528112145),(1709,7674777876553801015432),(1710,12138466567739165966416),(1711,1117024113858846924),(1712,140204713099327),(1713,12101532540045724098568),(1714,8412706209390170570900),(1715,34156213174255431157792848),(1716,1148555360643489814),(1717,9335173989971681534005),(1718,7121289985950399873184),(1719,1148557009912471759),(1720,1540287703248429078),(1721,20736819208),(1722,837764099563708551),(1723,136355549839465),(1724,9335137996364538552496),(1725,1148554810351706214),(1726,8892393620598513016977),(1727,136904701575337),(1728,14906410425567597305885),(1729,1022576859681883557469633372182),(1730,810742502202318983),(1731,1044962114592628775),(1732,572010484829044801),(1733,75868803088981791333515432),(1734,140204713123903),(1735,6308945927),(1736,9335133490567028867281),(1737,122113314206249757130080309),(1738,9335083949318437355677),(1739,140203236417743),(1740,2293777),(1741,1121523865060966526),(1742,9408956501705730130095),(1743,154484739457046),(1744,1013430876330262673),(1746,15089945617330784911409),(1747,139103456428220),(1748,1463728157374275628),(1749,139103053660328),(1750,2891798),(1751,9408979015305954599074),(1753,8560320698775479451781),(1754,626455997559812842367019565201),(1755,1441187619047596049),(1756,8117414157133615865989),(1757,932349587208978577),(1758,139104865722574),(1759,1121531562649460905),(1760,1139536065151566017),(1761,135255031472326),(1762,1044962122512277637),(1763,14905446626656480772125),(1764,72544035543912610829885504),(1765,125358352932996),(1766,63477573957288180182837350397078986774),(1767,1400689311288639550),(1768,62128917282838),(1769,1441321209911746605),(1770,1148557008703864989),(1771,139654688415870),(1772,4612194980717128024093),(1774,1139532215585505332),(1775,1540300897656692758),(1776,756683909819277361),(1777,1076480171736342663),(1778,8681151116851648422435048407965725),(1779,120960977666244),(1780,9335174025162899816664),(1781,4026966038),(1782,5838962741),(1783,1139543209829220509),(1785,1148557009375502524),(1786,65894242622850078675615876),(1787,1148557007965905058),(1788,6490650879657268016648745269075997),(1789,140203907473601),(1790,1139533865859792992),(1791,17113669695),(1792,1022615545308111225603223969814),(1793,810733704968315012),(1794,9335137989765656592546),(1796,76472970819353783790117013),(1798,896320790190014599),(1799,1139547611097506017),(1800,193520556679197),(1802,58492522465415955934092620724578033693),(1804,1044961022799651021),(1805,72544109497576526230200526),(1806,468422195371622408),(1807,2150098845719558013830938960642052),(1808,123706333732873),(1809,123706333732928),(1811,1139543211641413805),(1812,8892393607403165769904),(1813,140204713033943),(1814,1035947775090065607),(1815,14093884491595690663998),(1816,68725315641373),(1817,9408884439714182652111),(1818,21104029996757999467943174895263260718),(1819,3448854),(1820,980563370873363782899528638510),(1822,1121527164602982598),(1823,1148550411634647175),(1824,1010196854899879905402200621122),(1825,74356907868102526896226436),(1827,37783470270965980770877486),(1828,3800421128089433776150),(1830,1121524415823511604),(1833,269902968640626434001976442908),(1834,129757943210147),(1835,1139543212245418147),(1836,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57c620cd9f01a1 0xf2c4de4c5d80ae 0x277c56b87d2937b 0x112471649df90f6) (w 0x2b5e244848d087a 0x329e22b8445001d 0x334e2e083250805 0x353a67fc31307c9)) (q (w 0x146c2f84d178892 0x289408342938526 0xf4c2054a2581fe 0x95c12a861509f2) (w 0x2bf212bcdc1191a 0x11141f343d3892e 0xf3c05583e68817 0x65c0ca823095fb))) (q (q (w 0x316c0b58e3c9a47 0xdc425a416b892e 0x1172036c06d14e6 0x2c2a69ec3430696) (w 0xc345df4b0b88ca 0x351627b87b8977f 0x353e1db83b11419 0x2c746abc59701dd)) (q (w 0xb6e16d878a9b3f 0x330c26d4da38fc2 0x1d2452b89ac9987 0x1fac2eb85b70182) (w 0x1f826d8c4b709be 0x36c63f58db10072 0xe9c4c48ca31269 0x1b6c27b8bc30fba)))) (q (q (q (w 0x138c52b87b90d4e 0x16dc3f187d70e92 0xe406087e10fbe 0x328e3f585d71b62) (w 0x8826d8cd450c29 0x16d41348407018e 0x16dc12a84f11672 0x10443f586150bae)) (q (w 0x13f2134cdb10796 0x110c5068893064a 0xb4417387270f2a 0x1e24134825302e6) (w 0xf2c20887eb0c2a 0x5ce3f58ba11b62 0x37da134cba10fd5 0x18c437f44fd8f12))) (q (q (w 0x14fc2ad85050fce 0x13f42138ddd18ae 0x10543ee80390fc2 0x1f7c3f581730fb6) (w 0x13e4146426984d2 0x9a45a78ca30fce 0x9a60b987db0fd6 0x126c3008ca31961)) (q (w 0xa360b987db04d2 0x1f9c27982b114b1 0x37744048bf11946 0x16dc3c4828d08b2) (w 0x5cc3ed87eb0bae 0x7540c8417384d2 0xa36086848c84d3 0x15f2158c8e70de5))))) (q (q (q (q (w 0x12ec3ea44fd9a2a 0x1ee401c87e104a6 0x18c60b987ed0fd6 0x3742379c4f91809) (w 0xbf40188a59884e 0xce420180b7018e 0x10442dd87890846 0x1f9c31887db0796)) (q (w 0x18c43ed84110de6 0x1bce16087ec8c63 0x301635886431b31 0x35e2651cae30ae1) (w 0x27cc6cc4cb18772 0x13c430a49f38752 0x3240638e429af3 0x2405a4db1956a))) (q (q (w 0x2a8638c8aa09b83 0x259634386fb12c9 0x2832318c6310f71 0x380a6edc3af076a) (w 0x95c39786630152 0x121212bc413191a 0x2f0c27c86639b22 0x10542258ddd979e)) (q (w 0x1fac24d87b91be3 0x22a26fbc6310fba 0xbb43a687d503ca 0x10fc24284891a9e) (w 0x112c70789170fce 0x5cc3f687db082a 0x1f7c31887dd0fd6 0x35142e441739bee)))) (q (q (q (w 0x5cc2dd84131a8b 0x18c43ee8df70fbe 0x104c72681c882e7 0x5cc3f080390fb6) (w 0x5ce3f586310fba 0x11045fa84511419 0x28a2228c1290912 0x18c63b4876f1332)) (q (w 0x2b0c3b483031381 0xf2c34c86ed1452 0x1cec0f2871b0e22 0x22f24ccc1730a26) (w 0x1fb444b8a87016e 0x18c4514826f0d1e 0x1dbc3b4851307de 0x2d4c4a88a548c63))) (q (q (w 0x1bdc376889d13a6 0x124c289868f0d22 0x18442ee8d4e8ed3 0xae416087ed0146) (w 0x78c0ef876905c2 0x1d34228876f0c62 0x1ee427887e11332 0x5cc2dd87e30fae)) (q (w 0x351430a87df0faa 0x13e460440a38b76 0x28c3f3825508a3 0x30545b487908147) (w 0x13cc5a746318b56 0x1e4627c87b88ed3 0x16442c781af04d1 0x2354466426984c6)))))) (q (q (q (q (q (w 0x1cac39886f70dde 0x137c56146ef8926 0x27143f448bd8a26 0x16dc52f8174919b) (w 0x1d144b2873e91ab 0x1c8c44249518c0e 0x259606e81148e47 0x266623280c10e45)) (q (w 0x7ce0f98a7d160d 0x16d24e0c097080d 0xf9c2108ab5013e 0x125c2e083cb1382) (w 0x27162e08a7e9383 0xcba53fcdad08f9 0x187a543ca4107a2 0x25f255ac05900ae))) (q (q (w 0x224a561c37f1c7e 0x144c52e4b07914e 0x1f845f987df09ca 0x1f9c3a681e51152) (w 0x109c1cb8ddb1a9e 0x23343ea85cd08fe 0x297621e87e902e6 0x1724051c4dd0145)) (q (w 0x1fa452e87db0b76 0x1f7252ec47f119a 0x3044f64bf5887a 0x308c3f3874d0572) (w 0x2fd45068ddb1a9e 0x1fb446687d506c6 0x2c1a5fac7dd14ba 0x2d3a604c38b0712)))) (q (q (q (w 0xf44520860d16d2 0x1f6c6048a0d0842 0x29743f685b717ea 0x1fa41b187dd08fe) (w 0x1dbc474847c87a3 0x184415c8427088a 0xf441cb84210b6e 0x23343ea87e902e6)) (q (w 0x162429f8ca88843 0x1fb42e684f9040e 0x17ac28887b902e6 0x1b7436d889d117e) (w 0xe5c23e83bd077e 0xd2c2398363084e 0x5cc21087ed0b9a 0x1fa446687d507a2))) (q (q (w 0x11fe23288f48843 0x16ec20883cb0805 0x29765e486e69483 0x1f6c1cb842708fa) (w 0x108450683891482 0xf463f4836307a2 0x242a210c11b0229 0xe2452048819102)) (q (w 0x1bdc45f8a50941b 0x2fc44044a518a82 0x1d40144bf58b7e 0x32a2014c1f10242) (w 0x82462f48af915e 0x35162ad8e2a98bf 0x1b3a4e2c4e71389 0x12226a7c49709d6))))) (q (q (q (q (w 0x10221e8c48d07a2 0x16fc21144098656 0x13c46d187de9bb7 0x5cc3f387b909ee) (w 0xc5446687d50c2a 0x1e4630a87911482 0xbf269ecd3d18e1 0x29043248339012e)) (q (w 0x102606484089b47 0x11b26fbc427142d 0x446e04e078832 0x1e463c887e89b83) (w 0x2b126aac4451aa9 0x1c40474ac59646 0x7f452189c2811f 0x16c52241f183e2))) (q (q (w 0x270e2ee8b3a83fb 0x1842705c3111591 0x2c92698c5d71a62 0xf2c20880311b46) (w 0x1e2421387e91b47 0x2f2e0648bca9c1f 0x3402709cab50d6d 0x25e43f340a38146)) (q (w 0x95427b84f90fbe 0x5cc5b4860d0b96 0x1fb42df85c892f3 0x1f744bc84110f22) (w 0x104452086490146 0x1fb42df87e9119a 0x2b423c8ce0f0f22 0x15ba4bcc6ed113a)))) (q (q (q (w 0xd7c33341d583aa 0x17b42f7846b057a 0x1cdc61382610c0e 0x17343388633117e) (w 0x98c0d181ca857b 0x72e25b85508347 0xbea131c3d5127d 0x1b021eac4b11346)) (q (w 0xf540aa8551844a 0xf5604587aa82ab 0x1b0627584e90f9d 0x52056c0ad0069) (w 0x12b23d5c56112f6 0x30341e944ad985e 0x13a424b8c2f095a 0xdc41b68b90927f))) (q (q (w 0x10f42248cc692f7 0x6e41ab890a981b 0x2af417282e10be2 0x14dc1524abd976a) (w 0x5ae274816a854b 0x284229bc3bb16f9 0x10a433d4b7d8b7e 0x19ee627847908f6)) (q (w 0x9225dacb2d1215 0x17b2613c24719da 0xb7e14482df0336 0x33b644281c504c1) (w 0x383e21e84490e41 0x343270bc0db0229 0x35ec1ea408b8116 0x291e52383d49a1b))))))) (q (q (q (q (q (q (w 0x37f26bdce5707a9 0x13ac6e24dfd8896 0x5ae25b816a89d7 0x262070c2cb01c1) (w 0x168469d408b8116 0x34ee2e08db08133 0x9a227fc4e309fd 0x140c2a741a38346)) (q (w 0x153e1ea8bdc84d3 0x1b425cfc54b173d 0xc5c61f46d186d6 0x7c609381f097bb) (w 0x2e923a9c3fb0ea5 0x13843774ba589c6 0x30fe1c68ce08ddf 0x38e262ec0bd18b9))) (q (q (w 0xfec3694ce18d16 0x1a2e3458abc87f7 0x1b4e17c8c491449 0x782512c5dd17c5) (w 0x3c2a841e18512 0x312606e80d9157b 0x17ba534c18514d1 0x34a6d8c5cf0832)) (q (w 0x6542504dc5956a 0x38ae2e689a09c4b 0x97612f825d048d 0x97e22684151519) (w 0x32a2716c0650205 0x306262ac2c118aa 0xdf465d4c198152 0x22545dc8c6507ea)))) (q (q (q (w 0x123265dc0c1112e 0x30241464e399812 0x10f45b48cbd0c26 0x290419c86490892) (w 0x340420987b31b46 0x16c48e8a60851b 0x30261298802923b 0x2c4e1608b1318e9)) (q (w 0x1bf43438741115d 0x3ba3a0c2c10e02 0x368c05b844d0e3e 0x1fac10887b30672) (w 0xa3443e82c104a2 0xa363e882531006 0x190414688a31075 0x9443f58c2d0d0a))) (q (q (w 0x94c401828d1076 0x97c3bf471f8fa2 0x2f0c278885f1c92 0x200c38f887d0b6e) (w 0x30412887eb04a6 0xa363e8828d1076 0x5ca38fc44d1519 0x110421247b3849e)) (q (w 0x13a459b442581ba 0x2cda220c5af0b4a 0x2d6c5ae47eb92fa 0x2a362aa88d4915f) (w 0x2b625aec5dd0c21 0xaec1704c7588b2 0xd0440a8ade9a03 0x2056637846308be))))) (q (q (q (q (w 0x6c60d883710a79 0x28a256fc46519d9 0x85c0774c6f83ca 0x77c504421784f6) (w 0x3045034ced8182 0xe146d68814940f 0x33b406082171926 0x1f5c0b988cd0faa)) (q (w 0x269a71dca070fc6 0x22541258247007a 0x3044518639112e 0x58425b8748934f) (w 0x77c1fb865d0caa 0x91c64982e30b3a 0x225c44a86970496 0x85c3f186390c82))) (q (q (w 0x38f60b988cd0faa 0x27be44b889513dd 0x3044d38e3d0199 0x38f618783ec934f) (w 0x23343ea8b4f0de5 0x2952722c4f70de7 0x97c3b78bc70e6e 0x16dc0608a850b96)) (q (w 0x1f543a482db0fda 0x39143ef8173119a 0x2a163f089a7082a 0x2a1427886f3134d) (w 0x2912379c7b9082a 0x1dbc57849a78756 0x30416083d1023e 0x5cc20a8b4f0fda)))) (q (q (q (w 0x1f9c27c88cd0faa 0x8040fa46f38de6 0x1bce37987b883eb 0x1bcc3ed84510f71) (w 0x1f7c13787ec950b 0x13c427b80a30fc2 0x1dbc3a681e50b92 0x5cc1e8811f0246)) (q (w 0x104c2dd88cd0faa 0x2a143f386f30fb6 0x30471b40a38f72 0x2624217866684df) (w 0xf4634986df0f3e 0x3045ee8bb104de 0x5cc3eb87e31c76 0x28c3ee88cd0faa))) (q (q (w 0x1f9c137c7910fb6 0x2d3c23f87ec8de7 0x1f7446687d502e6 0x13e43c887db0146) (w 0x1a6438646f38de6 0x1bce37987b88e9b 0x2b0a3c8c28b1bb1 0x104437947b996c6)) (q (w 0x11fc24a87ec950b 0x28c3ee81730fb6 0x10443f388cd0faa 0x5ca137c6f304de) (w 0x1f7446687d508fe 0x10443ed4e458146 0x39163798e451c97 0x275e1cc831913ad)))))) (q (q (q (q (q (w 0x1b84726c9890395 0x393e35386ad0dee 0x2ad425183c7116d 0x1adc727833b15f6) (w 0x275c24987d70fc6 0x128e05187dd09c2 0x22de1cf851d11f9 0x23f622f83c512dd)) (q (w 0x22dc1a086510945 0x124c3eb87e313ae 0x1f740b988fd09c2 0x3045ee44a38146) (w 0x1bf436d8e4c8ca3 0x107237ec6c9112a 0x263c55a894b074e 0xd0435b8c7f0dfa))) (q (q (w 0x128c18283090ca2 0x5cc3eb87e311fa 0x128e27080a30fba 0x2ad46c784751489) (w 0x263a37ecc7f0c4e 0x138463f86fd1156 0x1f8c21783410d6e 0x1f7425184290fae)) (q (w 0x72a37ec1730146 0x292435385130dee 0x1bf402c8afb0612 0x10a427084930fae) (w 0x1f740b984a3085e 0x1f6c3a486510146 0x1f7c05187dd150a 0x128e722826f0fc2)))) (q (q (q (w 0x1bec29f83f11771 0xae41e886130d8e 0x1334231845f1c76 0x1f740b987d70fc6) (w 0x138c46687d50146 0x30bc6628a82899b 0x19463c48be516ba 0x156c3b789db185d)) (q (w 0x3314347858905c2 0x33344f78cdf0a52 0x95432882b905aa 0x23343ea81730f12) (w 0x30426687e709e6 0xb5442c87ec85ab 0x28c3ee81730e92 0x9bc3f088cd0faa))) (q (q (w 0x9be3798e4b0946 0x1fb43f088590fb5 0x9bc2db85b90b76 0x1f7446687d502e6) (w 0x16ac30b40a38146 0x9be219847c82e7 0x11ea16ac5350959 0x1a2c23e44a38732)) (q (w 0x17aa266c4330516 0xd5e217847706ae 0x28b223bc2bf0c45 0x30c31383c71606) (w 0x194605e8b508187 0x1c1a379c34b1385 0x66c1d146fd83b6 0x1fa23a4c57b0b02))))) (q (q (q (q (w 0xe4428540a38146 0x93612680a28723 0x142e24b84e71719 0x33723b7c5bd16b9) (w 0x3ba3c4ca4303e2 0x1f565e68465116a 0x267a0e6c3b10399 0x333408a47d7888a)) (q (w 0x3cc0878a428fb7 0x23a44c4410f8236 0x1f7e1678a428fbb 0x15423f0c4491c79) (w 0x4ca3f1c0af0152 0xba446582cf0a52 0x5ae2aa816a8267 0x1f9e60989e301a5))) (q (q (w 0x25aa3f4c6150f81 0x1fb62328b7b0b2a 0x57432cca9f0cb1 0x216616381bf0a9a) (w 0x4ac455c44d0911 0x22de10a8c82916b 0x14ea466cc891215 0x125c1e984af061a)) (q (w 0x45a474c15709d2 0x15fc172499f809a 0x98e13180188aff 0x2574188836f1721) (w 0xdbe27484971b66 0x2a724aec38b0779 0xb564c985dd05aa 0x212a4e1c59716c9)))) (q (q (q (w 0x286c112484b851a 0xa144ff49d79b72 0x1e8c35487be93ff 0x1e8e27280590612) (w 0x2572524cb1f0301 0xc94583495d86ce 0x114c2ff4a858ac2 0x2c1e39c8c3695f7)) (q (w 0x8aa5bdc2890709 0x36b423c49c39386 0xb946448da4979b 0x239c3488737102a) (w 0xa1433c89190c66 0x320e192840c986f 0x2ab2662c7910ecd 0x27a43e9847b113e))) (q (q (w 0x22744af4cdf874e 0x31f24afc5130dda 0x31f662185550b52 0x8326d9cca70061) (w 0x341271dc557064a 0x39166d38e3d82ca 0x14f2725c2510145 0x2ac11f41af835e)) (q (w 0x32e4695453d843a 0x3356312890519aa 0xf84695cd7f0fa5 0xa140ed89e09aff) (w 0x24644484e4d8182 0x27f2727c2850cfe 0x1a5c373890b073e 0x89c3208643032a)))))))) (q (q (q (q (q (q (q (w 0x5fc02980d10d86 0x3934727824902b6 0x2ec407782bf0576 0xe4108887d050a) (w 0x3045ee82510146 0x21bc00287d309e2 0x2c9441e880513be 0x1f4a0cac84d1afe)) (q (w 0x375c0ca85b91b7e 0x1b0e1928a40832b 0x144c376889d1395 0x35fe27887d29397) (w 0x199c4068cb901dd 0x147c28e85cf0d6e 0x8440028cd10bde 0xf74695451f850a))) (q (q (w 0x10441f24195832a 0x93c0514d2b8796 0x147c23a89fc9b7f 0x227434b86e70cf6) (w 0x190432181450286 0x14c06882270c76 0xafc15d815b02fe 0xa147268c650492)) (q (w 0xe4108887d1c9e 0x143e982510146 0x6541e9885510de 0x21340608bdd13be) (w 0x375c40285b91786 0x89e2768615107a 0x10bc6328ceb1751 0x393c5ee8bb1186e)))) (q (q (q (w 0x84443e851313fe 0x28c01c884d0182 0x1f4c27882511786 0x215443780050b72) (w 0x20144ef819507a6 0x65611388771bae 0x65441e8d7f0c29 0x1ab45168cac832b)) (q (w 0x18fc1828897112a 0x2ec40688af50c72 0x89e060800517ba 0x14fc28fc78f0c2d) (w 0x1c44632857b0572 0x40a3c7c5b90cfe 0xf6406d85b504ca 0x115c0d586d30322))) (q (q (w 0x12b41e98c1f12f6 0x344416a8c2f153a 0x16e424b816b16c6 0x276c27884b71a1a) (w 0x3c45ce416b832a 0x33444c8c2681e3 0x84400286670cae 0x6ae02b80c117ba)) (q (w 0x10bc18289cb0f1d 0x13943d182270356 0xe9c27884b70a26 0x5aa1ecc0c11762) (w 0x11f4219876b0e8e 0x200c1ec87f714ba 0xe9c3fd82230072 0x392c0ca84950ffe))))) (q (q (q (q (w 0x184468882d482d7 0x1fdc15c849716c6 0x28c40183d918ca 0x34342dc82511a62) (w 0x1ffc3fd84f1096e 0x1b9c23e8427092a 0xea431c8643112e 0x654060816b16e2)) (q (w 0x9246a4822a82d7 0x304342867918ca 0x13c45a742d58422 0x147a0b5c19502d6) (w 0x4121ecc5b90ac2 0x115c03581070216 0x42e03b8aa4820b 0x1dfc1a989db1979))) (q (q (w 0x118c22f88c70cce 0x309c01e888d1772 0x32e431783d90ca6 0x13c400284b710d6) (w 0x18ec48c82230072 0xae41088249112a 0x225c63282bb057e 0x300c06080cd0c72)) (q (w 0x190448c86971ba6 0x65406080cd0c76 0xafc676416b82d6 0xf660028815070a) (w 0x190444e86971571 0x2dc228fc2890c76 0x85a369c1e1140a 0xa2c3ee42178576)))) (q (q (q (w 0x5ac725478f8866 0x287c466416b84a6 0xb7616082dc9133 0x1d8e2ed821f0ec5) (w 0x1cbc5f98e0904a9 0x231e20a8be90896 0x123a466c5610c25 0x330a247c44b1b22)) (q (w 0x24fa4fec5610712 0x102a3d5c7ab068e 0x12744af440b879a 0x127644e851312f2) (w 0xf4a075c0d501d5 0x5a451f44cb8996 0x24fe5a587c082d3 0x15da502c4590ee1))) (q (q (w 0xb5c08a45779162 0x273c07e4a2d80ea 0x29c06c8a2d103e 0x3f60078df4814f) (w 0x1b9436b8d89148d 0xbf618a82fd0d76 0x1f423f6c2c10fd9 0x24143e64a2d99ae)) (q (w 0x12744014a3f8f92 0x322c36287f70ffe 0x6543e080c10ffa 0x13742768b79102e) (w 0x93c1c787c302ea 0x8fc4be831104ea 0x16cc2d783cb07da 0x2a5c05980330b56)))))) (q (q (q (q (q (w 0x9442dc831507fa 0x1584306417595fa 0x1f143e687d119be 0x13b400788170f86) (w 0x8fc59b830f04ea 0xf341e5844107da 0xcc2d585b30b5e 0x9442dc8a970166)) (q (w 0x13b459b43fd82ea 0x5d41fe83010aa2 0x5d657e82510b72 0x27344f480c11185) (w 0xf2c3e187bb0f82 0x65412782510786 0x12c023811887fb 0x9c4136856f09b6))) (q (q (w 0xd1c47285e3031e 0x8ec18985b50686 0xff458083e5046e 0x13a427681750012) (w 0x33143e640478b72 0x8de3dd87d10f8a 0xc4c3ca826d8f86 0x2c041f2823b0162)) (q (w 0x13b40ba800904a2 0x9c6023824f09d2 0x273c154829b02d1 0x41430841698026) (w 0xc4c0b4823f1706 0x41600480b107da 0x4140b4c93f046d 0x16ac2d983cb1456)))) (q (q (q (w 0x16e4127804704e2 0x13a4276817504a2 0x17dc127826c808f 0xf94058831306d6) (w 0x11c2d485af1602 0x2412884ed09d2 0x323c1d2404782ea 0x1d2c10b8bdd1762)) (q (w 0x143e487bb0fa2 0x64c04681058182 0x56611f81590342 0x8de1f6823d07a5) (w 0x8da023c0470391 0x33a43074237985e 0x13240b483fd02b2 0x93c5a581c909da))) (q (q (w 0xd841b687c30f82 0x4c12885b907b6 0xcac02180490012 0x541a985b30b56) (w 0x11c19483cd046e 0x5a43e1404982ea 0xcac12884ed049e 0x11c19483cd046e)) (q (w 0x1241f680b102ea 0x93c0b440498392 0x9443e181c909da 0x2c40ba80470656) (w 0x11e5f9804907ce 0xfb418983611851 0x240238bf30162 0x227452a87cc8093))))) (q (q (q (q (w 0xa2c17086910f8a 0x1d9c0acc2c10b9a 0x212c0ac819482d3 0x1d9c5f48473118e) (w 0x93c5f980490f76 0x126051804704a2 0x32a41af8c731285 0x22745558b1d1b62)) (q (w 0x1a3c34888bf11e6 0x141708a17042e 0x273c0da82c10b9a 0x3040b4837504ea) (w 0x2fa41ea8251096e 0x9443e084731096 0x8fc07e87bb032a 0x16cc1e683cb0fc2))) (q (q (w 0x154454b80b30066 0x2fcc5f48afd0092 0x11c128824f118e 0xc467f40338146) (w 0x1265f983431b2e 0xd9410581b31515 0x8ec2b183b706ce 0xfb44538015047a)) (q (w 0x12146e583e51bce 0x2fcc1ea82510b72 0x2bf42a88049049e 0x2c320acc04717d2) (w 0x2cc1e683ed0fc2 0xcc0248159152e 0xce0518bf3008e 0x27343e685131639)))) (q (q (q (w 0x1eea023c7bb0f8a 0x17340238049945a 0x212c2b08047832a 0x212a0accbf308e6) (w 0x5a65f98473008e 0x27f41c6804b0221 0x233403e80e50902 0x5642dc832902d2)) (q (w 0x9d449e87ba80fb 0xae42d685cb047e 0x365c466860d0952 0x724239884b0b72) (w 0x1544059825102b2 0x11c5f48bf309aa 0x11cc4258be904a2 0x944213807d17e6))) (q (q (w 0x112c226843d17d2 0x2af2023cbf309aa 0x1354023807d802a 0x112421e8be917e6) (w 0x1b0c03e4047849e 0x2d2c22184550f82 0x93c02384d504da 0xcc5f48bf304a2)) (q (w 0x3ec04040e58146 0x16b4254823f01ee 0x7242dc8d2d0b56 0x2fa45f984d500fa) (w 0x20622284570162 0x229c2d684a9047d 0x2044e780f78c1a 0x15840e483d50b72))))))) (q (q (q (q (q (q (w 0x2fa45f984d500fa 0x20622284570162 0x38aa07dc0c10fd9 0x1fdc4388159913e) (w 0x1f0c07d87ff1006 0x2040ca86c30f82 0x2fa45f984d500fa 0x39422c844508ae)) (q (w 0xcc2138047049e 0x1f2019c0a304a2 0x13f44b140478032 0xe6c1bb833480fb) (w 0xf02040c7110d52 0x2462480ff00c2 0x1f3427287c481cb 0x5d62a3875082d3))) (q (q (w 0x132a105cb230d6e 0x65211bc4e9092e 0x8f615c82c118fa 0xcc05184151455) (w 0x1194308819484a3 0x16e42d583c307ea 0x3182136c0c104a2 0x11ec40a842f0186)) (q (w 0x225444b800508fa 0x9c606089ac8187 0x1f243e88dad0185 0xe9c060805900ae) (w 0x30bc0b4833e8187 0x109c1f5876f0606 0x190c35686e71312 0xe9c06180d10c7e)))) (q (q (q (w 0x28c25580b10182 0x65446a85610f9a 0x9c444a826d1a86 0x30e12880330b8e) (w 0x30c5468d430329 0x94401985c704e2 0xf641e88c928187 0x190434b863d000a)) (q (w 0x5a63e486430dce 0x85c5d88bdd019a 0x392c061426d8182 0xca631a80328187) (w 0x2f40b040c38186 0xcd625580a282c3 0x1f42061ce4b0185 0x1f043dd87cd04da))) (q (q (w 0xcc05184110956 0x9b66df8e4b04a2 0x9b6136849504a1 0x98c07ec01501f9) (w 0xca6725832884c7 0xca44cc84ab0fa1 0xae4725826d032a 0x30e12880a30186)) (q (w 0x9ac2aa84650329 0x9ae27682511642 0x1eec0028e150f99 0x1b9c32086970f92) (w 0x8f4135426d8c86 0x86455a80d104da 0x94400284b7112e 0x1d9c6df87bb0182))))) (q (q (q (q (w 0x1adc13886550186 0x2eba10cc7c9000a 0x384211ec45f0856 0x2f7411e821914ba) (w 0x94406180c10ece 0x392c01984110f82 0x6442b181948067 0x30e29f825b0cd6)) (q (w 0x88c01c8c2b1405 0xe44bf42198066 0x2ca2128c0330446 0x9d4175426b8506) (w 0x31446d38059028a 0x95469c81b51c7a 0x142dc84b709da 0x34a2136c0330446))) (q (q (w 0x260c34a81450e2a 0x704509414585c2 0xa0413b8997036e 0x20dc1d384e5028a) (w 0x9ac3b8845904da 0x9443f982c1126e 0x12dc10c80b9017a 0x20cc3cb8211000a)) (q (w 0xcc1118039105e 0x6de20a882c828b 0xcc1118039028a 0x88c01c81b6828b) (w 0x391412a41b78066 0x88c2dc84ed1a72 0xd6c19141c18066 0x262471786a10876)))) (q (q (q (w 0x20dc1d384e50302 0x1dc413a84590382 0xb0413582e11022 0x179400284b70fe6) (w 0x88c01c88330f2e 0x1d140db897f0066 0x1a1c35688e70d1e 0x5143418685112e)) (q (w 0xcc1118039105e 0x2b3c6b78836828b 0x109c22184551312 0x2a344828836836f) (w 0x1f0427881b717a6 0x190447386911432 0x8ac65b86791232 0x2ef414180b9017a))) (q (q (w 0x1e5c10880050ee2 0x5140ca85d71066 0x9443f98415105a 0x375401982230072) (w 0xcc11180390f2e 0x28520a2c145032a 0x159451d81711b0a 0x2b3c29981b7871e)) (q (w 0x110c22a8b9107a6 0x10544168b9b07ba 0x51401982230072 0xcc11181b68383) (w 0x2427587ea836f 0x34c42b74219892e 0x17645dd42518b72 0x14c4567426d879a)))))) (q (q (q (q (q (w 0x63c110826d095a 0x5c467d801104a2 0x69c0db821902ae 0x88c01c87970b72) (w 0x2e6c27484970066 0x51420a882d196a 0x70401982230072 0xbec0b387c082af)) (q (w 0x159451d81910ec6 0x20b45cd8797071e 0xcc1118039082a 0x125c27489f71346) (w 0x5140ab83d307ae 0x9b4050892082e3 0xf4c1eb8171159e 0x5140e08157046e))) (q (q (w 0xcc11180390b72 0x51611182548143 0x234a050c4110141 0x2ad40abc0d313c6) (w 0x5c605c80bd0c3e 0x9520abc05902ad 0xcc11181c909e2 0x115402341a78142)) (q (w 0xf546d141b78886 0x2845f486c3036e 0x7060db8dae8143 0xe412980a10f81) (w 0x9aa050c0330446 0x2840d341c98582 0x69e21987708143 0x8662e68c351855)))) (q (q (q (w 0x1c32280d71259 0x3a405c80bd003e 0x192c06980cd124e 0xa4421986790c82) (w 0xcc10880051826 0x11246178b0c81af 0x28446d18b6b087a 0x2fa41ea85b91b86)) (q (w 0x1f02128c3cb19a6 0x2f02136cb4f09e2 0x2fcc41743238a8e 0x1cdc1288837155a) (w 0xa441088c130c66 0x652194cbe90066 0x9b6128832904da 0x2b4418184271a55))) (q (q (w 0xa4428984e50be2 0x18cc39b86770de2 0x844050884b1826 0xdbc69d43298066) (w 0x2fa44238329107e 0x9b4416879b0142 0x20b2136c0a11096 0x9b613684150822)) (q (w 0x9b405080d71075 0x2ef405b83388653 0xcc3e882531006 0x9b419480a101ae) (w 0x10443618db281af 0x102435e426d8796 0x10440508b010152 0x10445f9826d0796))))) (q (q (q (q (w 0x1aea194c0a10efe 0xf2c58080a90812 0x2a7219fc41104da 0x1aec4e08c1908ae) (w 0xcfc66982551a9e 0x1e3420883cb04da 0xcfe01982230ed6 0x309a1b7c4e90c29)) (q (w 0x34ea1bbc64316a2 0x34343bd838d84da 0xf4e2088be9096e 0x27fc1edc4271b45) (w 0xfd625b8d0d0066 0x3434208838d0ee9 0x6541e983f5096e 0xdbc4c283290582))) (q (q (w 0xca4108833f050a 0x1d9a194c03301ae 0x2c0420485510152 0x1d9a19fc3cb0822) (w 0x94c5f4833f04da 0x242a136c36f0822 0x9b4194433f9682 0x94c3e1426d81ae)) (q (w 0x94620982508653 0x261a1b7c2c10f49 0x35e43e1438d8582 0xfd62d48be287a7) (w 0x9441e943fd9886 0x9b64bf825184da 0xf4e2e682c11639 0x1f042788b4f032a)))) (q (q (q (w 0x20dc01982850a26 0x28441d841517d2 0x1026128826d0fe6 0x13a45a782dd0329) (w 0x2fa441b8409105e 0x9b43f98285082a 0xcc05082511076 0x32a447b827284db)) (q (w 0x24a16ec5cd0582 0x1d54320811b13ba 0x8a40ed81e50cf2 0x25ec28881410afe) (w 0x276c56784ad046e 0xa1406b87710422 0x125c2748b631c36 0x6543dc8837074e))) (q (q (w 0x20ec5cd853f05ba 0x9b441680330142 0x9443e040d784a2 0x8de12987f28453) (w 0x35e114825101ae 0x94413684951059 0xb761c68a028453 0x20ec0198229032a)) (q (w 0xca114c2510142 0x28441d819505ba 0x19d444842dd84a2 0x33ba220c5ed0813) (w 0x120616385490e72 0x291431c803d1251 0xf605e805701a2 0x11ec139838307a1))))))))) (q (q (q (q (q (q (q (q (w 0x1a3c3f987650af6 0x94c44e871511ce 0x1a0c34288970d02 0x1412487c10cfe) (w 0xe9c41980330422 0x8a441b851309ca 0x28441d826d105a 0xf4612880d7105e)) (q (w 0x15ec2c181bb0cc1 0x227438a8a391912 0x144c33f86831232 0x1e7c51c8182892b) (w 0x1a64319889d1122 0xe0c23d86e70dba 0x1c241d381c50aa6 0x144c3d18005101a))) (q (q (w 0x1a643cf8a028307 0x259c0c1857b0e36 0xf4405c8625092a 0x1e8c4198005096e) (w 0x20ec16e86010a26 0x20bc272803d0142 0x8a441b83a701ae 0x844128826d105a)) (q (w 0x211411b41838066 0x20ec019871b0f82 0x265a0e2c0a104a2 0x844272803d1a46) (w 0xb7613f8890846f 0x1e744cb4237846e 0x18cc37887371912 0xf428982370cee)))) (q (q (q (w 0x160c5c4821109ca 0x20cc25b8183038a 0x20ec28984e5074e 0x20dc06b882f0142) (w 0x9b441680330452 0x6ac11340d784a2 0x3045d8821102ae 0x1f24583816a8307)) (q (w 0x1b720d5c0d70a06 0x10bc18289891396 0x6ac0c141c589ca 0x144c06b8033096e) (w 0x60e0e283a709ca 0xcc14282530ff5 0xcc28387c90882 0x16542e78cba8357))) (q (q (w 0x25e451c8a55060a 0x18ec31c8919113a 0x3342728513000a 0x6f44cb41c58182) (w 0x33431c88970492 0xe10880031136 0x21fc582839b1131 0x314418e80c5007a)) (q (w 0x9241fd81bd16c2 0x227444b889518ca 0x1431d86390dda 0x55c27285130182) (w 0x9fc00180cd0422 0x60c0d581c5051e 0xcc06b80c1096e 0x13a40e8403d8a26))))) (q (q (q (q (w 0x33f41c787aa818b 0x62411081851476 0x88c050800911d2 0x13a461e80110066) (w 0x16e424b80d707de 0x350c23288e08023 0x60e06b84f102d6 0x2e6c008815b1361)) (q (w 0x8441d381830f8a 0xf42b980c10066 0x3143e1401181ae 0xa3c31740c58f8a) (w 0x246445f88910186 0x194c066863b0c72 0xdc0208c271502 0x56c0de8cfb09a6))) (q (q (w 0x16e425b8c650492 0x3041f780330422 0x26bc24b84f101ae 0x35c2b983d50182) (w 0x30e01e8011018a 0xca0c1c5010355 0x6ae06b80c11bd6 0x30c0d582851369)) (q (w 0xcc00880c50306 0x35cc6094011807a 0x30e1488440807b 0x1f440b5890d1811) (w 0x35c0608033018b 0x4605080111096 0x28401980c51095 0x1f32050c0d70182)))) (q (q (q (w 0x31600884ed09e2 0x60e3ff82530f99 0x15c3a9896d184d 0x17b20d5c0c100b2) (w 0x33a0dec28f19e2 0x119406084b70356 0x18bc329865d0c72 0x350c3958671037a)) (q (w 0xb1416382110b9a 0x11fc3fd81ab9332 0x94c3e481aa838b 0x35c01980c5038a) (w 0x13b45e141ab8142 0x442dc88631086 0x2d941af8972838b 0x11ac0dd889d1286))) (q (q (w 0x23d410c867f08d2 0x1fd41428b31185a 0xca42e680c1000a 0x4401984b703a2) (w 0x2840ca81ab038a 0x1f32050c0c501ae 0x35c050860102d6 0xb4c12a41958022)) (q (w 0x88c0b58195151a 0x35c05086010066 0xff40504033818a 0x2845e188468143) (w 0x442dc80c50066 0xce6728b3a8023 0x16dc30886310c25 0x113460c40a18826)))))) (q (q (q (q (q (w 0x35e68e8970818b 0x1c1a0b5c2bb08ed 0x30e40ec874b021a 0x17ec2fc84270b0a) (w 0x131c10d82331612 0x16ec2e484f30f0a 0x6ae0fa8706832b 0x7163a589f11ac5)) (q (w 0x4342f981d91c09 0x7140fa81ab0b1a 0xe445b481950bb6 0x4418a87851cb2) (w 0xffc2e484dd0802 0x1ad437386b10b76 0x3272026c04d018e 0x31c20cac7450e02))) (q (q (w 0x2bda0d5c0111bf6 0x1f420e8c74b13e2 0x190415c8ba105aa 0x93c05188a31136) (w 0x30430082d90f92 0xa446f541f58f82 0x6ae0d581f48433 0x256a0fac5d50cb9)) (q (w 0x1d9c1d482278866 0x7fc10482970e96 0x1f4c13a85cd0f0a 0x84449642098356) (w 0x1f4c2e6824f0146 0x8a63b387c30356 0x9d418a8aff0389 0x2464356822b1482)))) (q (q (q (w 0x33415c863b0c7e 0x84420380b71136 0x16ec1e584110f66 0x1f443e18b4b0f82) (w 0x443e384e10936 0x16241c58daa8467 0x8e429281f30b22 0x1f4411987c509e6)) (q (w 0x1f9457f41f38f0a 0x2dc4051874b0422 0x4cc3218633049e 0xc6c3fe80c10d9a) (w 0x1e143e284f30fd2 0x6ac3e980110f8e 0x14fc43241338f86 0x443e389b70fd2))) (q (q (w 0x1d40e242338bca 0x56c36481d90d5a 0x30458887fd0a7e 0x716270831b10ca) (w 0x31c21380310d69 0xea4203895b0192 0x5b211bc3cb0e96 0x1d408a416d8096)) (q (w 0x1f041e58137046e 0x8cc2e385c3038a 0x82417382a31486 0x17342f2878504ea) (w 0x126c59c87c709c2 0x47410880110266 0x1f4c3e1824f0146 0x4de0f982290356))))) (q (q (q (q (w 0x31c6d182211669 0x26643e085bb0796 0x17943c282b90596 0x6f419f41c58fa6) (w 0x246444e86b30dce 0x18ec32183050632 0x2dc457a825b148a 0x1d2c4f881ff0752)) (q (w 0x2dc0e28c5f05de 0x124c3c287c90f7a 0x4cc24d8b3909c2 0x443e38c330422) (w 0x93c051811d0b9a 0x8a40d587d30f86 0x26e2099c13703e6 0x4743c281ff05d2))) (q (q (w 0x266419c87c0838b 0x4cc0e282ef0572 0x6ac3e9811d026e 0x4ce0f982290f86) (w 0x4f468b8a53198d 0x105416c8e23026f 0x27c43f341338266 0x112c1d887670fa2)) (q (w 0x122424688b5181a 0x93c0518211082a 0x2b5c520413d824a 0x1bca0d5c4130022) (w 0x28da0e2c0110b6e 0x143c31a41f38c52 0x4f43e180110f8e 0x2ff20ffc1330f9a)))) (q (q (q (w 0x1e142eb8b4b17e2 0x10443e081ff0fa6 0x144c28c80228413 0x160c2a281e68453) (w 0x19b434e82290af6 0xa4c4c78ab50c32 0x227444a89470e2a 0x1b8402d805900ae)) (q (w 0x2f9c36e86db0dbe 0xc6c1d3843308fa 0xfe461883f083cf 0x1bec16980c11772) (w 0xc6c0ff87d30d8e 0x4cc5ff84110f82 0x2be2119c0110f8e 0x7fc3e9857b0a7e))) (q (q (w 0x4f43e18bff074e 0x1c4c00881330f9a 0x2be43e942378466 0xa8c6c5425183fe) (w 0x2a8c692824f0b8e 0x94429f8c5903b6 0x8dc28885130f8a 0x79c3b382330e26)) (q (w 0x2ffc3e082090fa2 0x1f1c16c87bd0822 0x1f0c09987cd0022 0x79e0ff87d3027a) (w 0x17aa0ffc3a712b5 0xc544494209931a 0x262436f89470452 0x1f341e58209074e))))))) (q (q (q (q (q (q (w 0x8262db85c909ba 0x2ec440a8c731141 0x8243e080c11a3e 0x1f243de83850d46) (w 0x82600887c70f9a 0x1b9c0dc868712cd 0x5741d389891702 0x13743e682090a8a)) (q (w 0x443e385b70b92 0x3492104c27f051e 0x1f0c10482338b96 0x93c0518133027a) (w 0x8cc0ff420983ce 0x1f3409e87c30412 0x1f2c6f541ff8266 0x19044738b590d6e))) (q (q (w 0x224433886790dee 0x1f1c26e87c90f7a 0x12fc44c42098022 0x1b9c380873716b2) (w 0x5746598a4e8467 0x118c6d187c0846f 0x8dc485839d1ace 0x9fc28682330d0e)) (q (w 0x1ef410485e9051e 0x443e387850f92 0x10bc214842709ba 0x368c68987c08413) (w 0x15ec3878233912a 0x17a4147827f0a1a 0x443e387850f7a 0xe9c2178429084e)))) (q (q (q (w 0x22441198670846f 0x1f1c3c28599046e 0x8ce21384dd0022 0x242c0c982d117f9) (w 0x1bdc47384bf16b2 0x179c44886710cf2 0x8cc10485cb0ba2 0x1ef40ff8429085e)) (q (w 0x4f43e187850f92 0x172426e81330f9a 0x28c00887c70b6e 0x368a0ffc1e7049e) (w 0x10cc46d89e91a7a 0x1f0c2f287850ece 0x173400887c70a82 0x1bf44f842098fa6))) (q (q (w 0xe9c4a582251702 0xe445ff811d018e 0x16ec1e58423062a 0x27a450683391482) (w 0x115c22288db198e 0x1f1c2a087c3084e 0x8243e985cd0022 0x1f3409e81e703fe)) (q (w 0x143c3e042098266 0x4cc3e680110f8e 0x1f4c119c13d0f86 0x7fc10487851b46) (w 0x6dc6178d2a83ff 0x368c2138a7e8413 0x1e141e58407016e 0x79c2dd87cd074e))))) (q (q (q (q (w 0x4ce099813d0f86 0x4f646782751bd9 0x1f046b581330465 0x1f4412780a30266) (w 0xe3c4a6413383fe 0x186a0f3c5bf1126 0x7fe08e82d3018e 0x332119cacb0145)) (q (w 0x164067423798fe 0x145c68d84a0849f 0x2240218e5884a3 0x96e1c88065143a) (w 0x382c1878d551ac9 0x46c65380611592 0xa4e6d8868a84db 0x28a14bc3210145))) (q (q (w 0x12414282cb8162 0x1072174c7bb0bca 0x1f443de80c11c42 0x248a190c0110f8e) (w 0x306c3074329876a 0x44638433f8aba 0x281c3e0439d8686 0x1b9c2318b2687a3)) (q (w 0x8f4321851f1216 0x6e406082bb1146 0x10cc1e882e105ca 0x1ef417480b10ece) (w 0x1f0409987bb0f92 0x2aa44f343d18146 0x12ec3e9888f00a6 0x443e387850182)))) (q (q (q (w 0x1d9c09987bb0146 0x2dbc3e6874b00ce 0x1d9c1cb831b074e 0x443e38b2708f6) (w 0x1f040608dad0f82 0x1ac316810487e3 0x332458c881f0326 0xe743e083530f0a)) (q (w 0x228a1fdc5b70266 0x115c1fd87cd02d2 0xfc45d8846313d2 0x30409987bb042e) (w 0x28c3e8835307a2 0x2a0a0b4c39d0f82 0x28fc15c8cb90326 0x199c0b4804905c2))) (q (q (w 0xfc44f484630b6e 0x1f243de80c11762 0x1f0409987bb0f0a 0x5a63e88353073a) (w 0x3445ee898f1c25 0x225431e80c11762 0x1ef40b4868f0d26 0x1f041a987d10f92)) (q (w 0x5a600887c7073a 0x187a1f8cdc50d6d 0x2fc05d8c61003e 0x3340698b27124e) (w 0xcb431d86dd0c96 0x220200fc4330c56 0xb942ce82130372 0x8ac6e9842904e6)))))) (q (q (q (q (q (w 0x246431588950d2e 0xa1431d86390c82 0x1f243de88a30177 0x1eec1a980110f8e) (w 0x1f043e881690266 0xd6407640bf873a 0xcb436e864b08fa 0x2e4c12a41698c56)) (q (w 0x7a0dcc1330c92 0xf4200fc43302d2 0x7c076847d06b2 0x1f043e487bd0866) (w 0x18ec323813305d2 0x18aa00fc6430dce 0x3b631d80bb085e 0x28c058801f0ecd))) (q (q (w 0x1f1c3e487bd01da 0xba43e087bb0022 0x6e43e088a30266 0xd2c543401f8fa2) (w 0x26241d389d48163 0x3b600887cd17fe 0x1e843e284e103a1 0x3b4188802b005a)) (q (w 0x2dc06383150d6a 0xce43248a4118e2 0xc0c23980110f8e 0x7c5928427137a) (w 0x5a658587d281db 0x34a0dcc21d0145 0x10a44ac421d8176 0x16411b42558b9e)))) (q (q (q (w 0x443e380bb043a 0x10a41a081330f76 0xdd43e4842f0f7a 0x10cc3b389db198e) (w 0x273444389388177 0x1eec05d87d313d2 0x1f0400887c70266 0x1f4c4f488f48177)) (q (w 0x8763e081330f76 0xe5c08d8aa91ab5 0x23643e6805313e2 0xc6c3c28935111e) (w 0x1940b68c3e846f 0x76c6dd80890122 0x1a6417082e50572 0x14c55a898f0d9a))) (q (q (w 0x443e387850f7a 0x9ce03b81330f76 0x2ffc2ad83b31441 0x1e141398a4509ba) (w 0x16dc00887c70636 0x1d2c369810484e7 0x1f0409987bb0fa2 0x46c139410581da)) (q (w 0x331c11b8475020a 0x2f7435b821d13b6 0x1ef405d80a30182 0x2fc00887c70f92) (w 0x10bc21480ed0f82 0x2ee3e884330ece 0x6d440f893b0209 0x30410e8bdd1216))))) (q (q (q (q (w 0xa14144827b0146 0x1f243de80bb04ea 0x1f0409987bb0f0a 0x10a4213801f01da) (w 0x1f442198767085e 0x12ec4ed87d28177 0x443e381330f76 0x37b2082ccc70f82)) (q (w 0x4cc3dd821d850a 0x8de3e880ed0f82 0x1ea410b8dad07b1 0x30409987bb0f92) (w 0x3b43e087d10176 0x6a408d8ae284e7 0xe9411f874b0342 0x2c6415c8ccd0b5a))) (q (q (w 0x16dc2ad8be50c1a 0x1eec3c287c90f7a 0x27a45e641a18266 0x30413987cd0342) (w 0x2fc08282370146 0x1f4400f80ed0f82 0xae4566401f8176 0x16dc2ad8be50c1a)) (q (w 0x4cc3dd8b8713d2 0x27bc34741058f82 0xae418d81a185c2 0x1f1c2db85dd0c22) (w 0x5a409987bb0022 0x1f040608105198e 0x17c2082c7670f9a 0x190c44e86e70af2)))) (q (q (q (w 0x3044f080cd0c76 0x2ec00f8049020a 0x1f4405f80ed0f82 0x160200fc1330f76) (w 0x28a05dc5491566 0x52405140bf8552 0x5261118220820b 0x2d20b4c23f0145)) (q (w 0x2ac05140b58446 0x6a611d80a28157 0x28a059c0b30145 0x86c0514221846a) (w 0x8d614d80a28437 0x28a11bc29d0145 0x54c051414f829e 0x8ee111825882a7))) (q (q (w 0x28a11fc2230565 0xaac0514259855a 0xa6e4e780a284e7 0xada14ec9570145) (w 0x2a4405142a98446 0x29605280a28557 0x28a156cae10145 0xb2405142b395b2)) (q (w 0xb2646b80a2856f 0x28a174cac70145 0x2ccc051432d9536 0xe7663180a286b3) (w 0x28a1d2cccb0145 0x303c05143d1903e 0xe6111803887b3 0x116a04dc2230135)))))))) (q (q (q (q (q (q (w 0x2f1405143fb8446 0xad615a80a287fb 0x95a1ffc2231c05 0x2b405142578446) (w 0x5560aa80a2815b 0x3702200cb8d0145 0x31d405142238446 0x116e29e80a28827)) (q (w 0x28a23bc50b0145 0x3dc05140a7814e 0x127654780a281ef 0x11b2026c04d0145) (w 0x115c02340a38706 0x27ac3df446d888a 0x12ae2e6892c8953 0x131e0ae81df1211))) (q (q (w 0x1c6c18286991491 0x13261d3857b1116 0x292c21d82770fb9 0x119c23084c90a2a) (w 0xb0413583a70ea2 0x20b420a86628993 0x5743b884c908b2 0x126c24980d704d6)) (q (w 0x138c2b988071066 0x214441d82c10a82 0x245c13a8c7881af 0x20e43f988511076) (w 0x20b43f980d7105e 0xc1c25440d79072 0x19ac5af890b00b2 0x138c44b88bf1236)))) (q (q (q (w 0x1d4423084670422 0x1e1a135c541074e 0xb844c4857b192e 0x9ac34786db0e1e) (w 0x284c3a881e308ce 0xb042a084e3098e 0x16d2135c211074e 0xf42183c5df0436)) (q (w 0x5a2254c29b147a 0x2bb211ac21b046a 0x108c72144c78b7e 0xf2c6468725012e) (w 0x25e2078b7d0b7e 0xb8a264c27b16f5 0x3742037c08700de 0x16545ef40878182))) (q (q (w 0x246444e89c28997 0x135621a8e0689a7 0xfe226dc11f1679 0x22fc44a89111b9a) (w 0x66e0cd8e2489d3 0x13ae2df85dd0c19 0x6243ae88891549 0x30ac12e82948313)) (q (w 0xb0434c868705c2 0x84414180ee84bb 0x3bc2cb8c5489db 0x281441d44f18582) (w 0x19ea27ec2850506 0x2bec41d4503963e 0x9d414182850ee2 0x14564bf88388a17))))) (q (q (q (q (w 0x18aa28bc4fd0fe5 0x12b229ec2910866 0x117622e8a630a4a 0x3f2175c29105d5) (w 0x12d207ec3cf079a 0x297a2a2c52902a6 0xb4430745538b46 0x225445f841e8acb)) (q (w 0x54e0a98168883f 0xfaa2bcc4571685 0x29043e7457f9936 0x1a644d9808c8b03) (w 0xb4015804d03a2 0x37444de87cd0606 0x1f0c26e87d30166 0x17240f386b5028a))) (q (q (w 0x31c0b684270896 0x31c46d18e59016e 0x16041c88423080e 0x4cc3dd80110f0a) (w 0x1f3c2dd84110796 0x5160f38208809b 0x2df4050810d0355 0x1f0c20887d31b36)) (q (w 0x2863e7804d01da 0x2843e88a170f75 0x368c2268049084e 0x4cc07687c30f0a) (w 0x1eea026c04d0f9e 0x15042e6813318aa 0x2863e780110f8e 0x18cc15e8737143d)))) (q (q (q (w 0x301419b40ed8b9a 0x3f418d83e50606 0xe5c1da874b13e2 0x1e4c24484850246) (w 0x1343e080110f8e 0x37dc0b6c7cf082a 0x4cc3dd80a10f9a 0x1c7c02440a18f9e)) (q (w 0x1f3c20a81330142 0x167c19e40498bca 0x1d2c637831b00b6 0x12143e68123072e) (w 0x443e3816d0912 0x1343e081330f76 0x1d9c20a8d9b09ba 0x2863e7804904be))) (q (q (w 0x1a4c4a3831b1755 0x1eec00887c718de 0x1343e087cf0266 0x1f120d5c74b09ba) (w 0x6ac3e687690642 0x179402687c10246 0x97c3b384151b36 0x6aa0e8c7cf0fa6)) (q (w 0x4dc24687cd0762 0x1d9c0508c0d03a2 0x10540248d9b04be 0x315c3e940498f9e) (w 0x1d2c66388a90716 0x1f3409184c51bc2 0x10fc0b68489090a 0x1f1c024828d0896)))))) (q (q (q (q (w 0x1f0409987bb0022 0x1263e78415009a 0x36ac2ad80870f99 0x16dc62b8d31084e) (w 0x7c02687c10f0a 0x7e3e780490f86 0x1f0400884bb0f8d 0x1f4c3e781330f76)) (q (w 0x1243e1804d003e 0x17242798b4a803f 0x1362df8d308093 0x3282050c39b0af5) (w 0xe0c43641339712 0x21a209bcae90e06 0x24aa0b6c379192a 0x27444c441ab994a))) (q (q (w 0xb0417041d18af6 0xde414282928413 0x7ae0f5801e8527 0x341c2718d031489) (w 0x33cc2458873072e 0x30401c885d0636 0x103c225834b1072 0xaf609288df082a)) (q (w 0x7a190cb951071 0x24743ae437984a6 0x217404c801e890b 0x139427085f710e6) (w 0x1c844298b55054a 0x185421f87af07f6 0x112c5e88c8d081e 0x44660458189ba)))) (q (q (q (w 0x340c06945838e42 0x160615e85808b0b 0x1676008825317fd 0x138c2d7c03910b9) (w 0x16042ce88731072 0x113c5f681ac8b3b 0x16ba0d6c4dd06f2 0x94c41c885309c2)) (q (w 0xaf42c0859d035a 0xb445ed41ad803e 0x360c33842d18f5e 0xbbc13a867d0456) (w 0xb4443d88d11196 0x1ebc42e8d2f0636 0xb6423980c104a6 0x7c10281ad0422))) (w 0x145401c844b1c4e 0x5a3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,32040297616816628276838419),(2,67),(3,1805979735667294212),(7,119860593524869),(8,2040039),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,168),(17,99143871166988698312605766),(19,15680038727219794739205),(20,62871669760841434258440337),(24,120960776290437),(25,9408965512754752176327),(28,139103723774005),(29,193528878473313),(30,4611924736697375571976),(32,9076843046387410083975),(35,131956026753228),(36,76473745677192016638050391),(38,1148557007966101666),(40,7305658333200229924999),(42,12101573076290661130247),(54,70126146921143557438939268),(55,6491044560912472950663652927741960),(62,38387564232380474274095152),(64,15348200035464847679556),(67,62128917282903),(69,9335183037310023884969),(71,7674638256168252833927),(75,1148557008301645986),(76,76473819441644812828483746),(77,619044376919515665840421158965),(80,13577312605488510992463),(81,274854728797776962301364633666),(82,118208037281844),(83,77074998466174753690492980),(85,10000425012),(86,59243416400315122732539956),(88,9408947489558740271319),(89,10000310324),(90,702643465285042229),(93,945897415875457571913156132911),(95,103915459944500),(97,563017030878797853),(98,123709554925715),(107,529896369939466217968622026805),(112,1139516821147631763),(114,4868323061667661521313334088073349),(117,10478448742390829391884),(118,420610109544294034534921802653665629536309),(119,292768064666484758),(120,6936846556150277352340245331492868),(123,631423777755149876451595157556),(125,572010485164728385),(126,14161658060),(130,95119098552372),(133,62568405198181712555810952),(135,477902286114187410320435323021),(152,6247244631740855199448113017634822),(153,7464813136390581461053062255345711),(154,139103322169492),(155,34894767841060027128888498719814821849828503699500),(156,89618586804285),(158,1148557007965052981),(159,1441214007528095761),(162,5172640921855542100135870677573842),(163,1315079681447600132),(164,102266595065909),(167,125905424130100),(169,8449455560357066211380),(170,594281345004146868788713799732),(171,55528894382085),(172,13023973341918680359004),(176,1324114368627269655),(180,846774597487591476),(181,1751958533525987372),(182,111225344864159682423021613),(183,126455515504774),(184,14647169694375189299223),(185,1148553160883331262),(186,38387564173825980926386238),(187,124833692506833550320599127),(192,122113314269304002955452469),(193,136905304703040),(195,8302025743847260397717),(196,614076596539639133972722679824),(197,1148550411634155682),(200,102266259734690),(202,130568674500338612504674366),(205,13134550210374361554989),(208,3210048756537667059734),(209,8892375593003582464162),(211,7895909093815544946774),(212,12684795956),(213,3991987215781210376314564201951288103161774124),(214,1139534413735731253),(215,1135037413527748797),(216,138554371768461),(219,139104328851662),(220,12013690932),(222,114859316620756203868667949),(223,170427658133519),(224,77078356133924824908570786),(225,20669964324),(226,140204444614875),(227,129359121261711106125381646),(228,69823350874141),(229,59485508672314747789346716269643661378),(230,557135586046667262227242877063),(232,34156213174255431157776464),(233,628947897750361596845895565510),(234,1144046262788145343),(240,1441220604597739537),(243,9408979007059281985743),(245,12953460911),(248,66498041319243261519470732),(249,314474553079777631738687881296),(250,14610393331157719957548),(254,468418346409443345),(255,1148536115432759443),(260,175930383802428),(261,65799361937179488462671738836804452414),(262,1071984270166769830),(267,68723839295510),(268,68723033743382),(269,12550823988),(270,68725315739701),(272,12013838388),(273,85771907293237),(274,80273342496881),(275,4612235510913610252317),(276,812186593374793230412621152326),(281,63475837256996001871011892),(282,842263300809064500),(283,139100906020916),(284,9335174030110769250472),(285,16644374581),(286,436899197472710678),(287,9298023808194401632309),(290,170428396429350),(294,12953395252),(295,18790662149),(296,911231467481445198121057140781),(298,563003286044237884),(299,76473745650163272652611637),(300,139100905775156),(301,69520577224711166858862737),(302,8782597832631763190715382524772374),(303,16711950493),(304,1720444885033402462),(305,609134811680946110720869097650),(307,9298023808193461977243),(308,33854018585804027250196524),(309,314470926044064370817350770741),(310,7933027779539941597317),(311,1585335794821365789),(312,3375191),(313,139100905906228),(323,14905446628856040898589),(326,138555177050236),(329,7708107968795214563182757821292597),(330,307041168527758110209454997532),(331,123709487816756),(333,851275997957562420),(334,1139514621251829812),(336,572019281996005463),(338,1139531665762689197),(340,1135011021691519029),(341,1139529467074682932),(342,1148557009375043636),(344,2924897),(345,990910128676118580),(346,66498890018109781162639412),(347,68916889231285581740482612),(350,1139534414675976245),(356,1148557007965921332),(357,10537312308),(360,9335137992516650410037),(362,129359711841280129877147701),(365,38388006967746293205090369),(366,169333179768885),(367,114859759342613973703311405),(372,9335043396580154703924),(373,562979092895604744),(376,80273342496835),(377,8276134276314787336632057165553712),(378,15680241429891399680048),(379,218259904036963),(380,138554573168781),(381,887298196832829572),(382,4706091024053079385247435927371908),(383,950348591616016516),(384,124804368744580),(387,9408947487359112798260),(389,1459221259950268420),(393,125358017388676),(400,12618689956779578343446),(401,2576145827664243249198766473338924),(404,1139543211977146573),(406,1139543211641249844),(407,126457663250566),(408,71939572733229025648033926),(410,16979828788),(412,16711868566),(415,77078245480487479987011759),(416,15053020595190753755202),(418,923326993851793540),(420,932334193106534532),(422,77078319244940828349309135),(423,986377388634980484),(424,119860593524899),(427,114860939934234693262360653),(428,896305396288897076),(430,484580867950477526198262923972349360717860),(436,1139535514053419196),(439,572025876515299350),(443,15976276645352011350038),(444,2040001),(447,1148550411634647238),(448,1860056472676393039),(450,1842030525603495980),(451,1139531666500911292),(454,69827377504309),(456,15436669071),(457,131957436235919),(458,1148550410023567522),(462,990907379896852532),(465,32038895664264827462058000),(466,9408979020803512483892),(470,34156139369260889183625233),(484,1801489334743490578),(488,9408623198495906701364),(489,572025879401078844),(490,1966243),(492,9335097462319832473652),(493,136903627391069),(504,84628718488134521172017170),(506,140203907670243),(509,76473007712840831697797173),(510,140204712370228),(511,702644564997996597),(512,8892375604550803234868),(514,118761685827734),(516,25568968757),(517,120411020042388),(521,1139528916379344948),(526,2555893128923655251886275052093448),(527,15237582622516214161430),(528,855770251199127694),(529,1108004270019068039),(530,1126023616599310493),(540,262472305979671133941301526556),(541,307041169708493860410606764060),(543,139103322202328),(544,563017030878855221),(547,139102919516317),(551,1139547060267884750),(552,1121528813467656361),(557,103365100068916),(558,4888635187877549298316761127026844),(566,131956228079773),(568,12913288357382778961998),(571,1085494519158644788),(575,572025878663061569),(576,38387896287284599928258607),(578,9150233641035665801238),(583,9335133490567028867232),(586,8194863516362811662362238727618613),(588,118761350340756),(590,990910679371456564),(593,193520556818511),(596,5172559195142712144406017662394420),(597,4686035998005518549021),(598,8707908163813708087502),(605,572013784035156033),(606,107598382910851810972704773),(607,13208377720715449483311),(608,31435871731111196553953302),(609,124825649627337670324174911),(610,139102718140621),(611,140202162569366),(612,15089999660526313381934),(613,4612122919273859915805),(614,63145470000283397004500115044417675293),(615,8302025743848468701344),(617,15385147566805177827381),(618,2535563672762512274618839613325341),(620,9335183030162929942732),(621,132506252320925),(628,124830151204862002740256790),(629,140203706245335),(630,292768064196550678),(632,572017630178148374),(638,8154424698183241670709),(639,13208440776058034995287),(641,551315923019910383822771350907974771392556),(642,1612349146651205719),(644,391848905870377013),(645,71334925355913894225748021),(646,279808000370424893023302664236),(647,572019281996030039),(650,14362878038),(651,8154424756458767228981),(655,1265580220942393389),(656,13429734148748914294828),(657,500916249433740747871160036878566971506754),(663,139104395944152),(667,1085491220019650705),(668,123709823779009),(669,1135039063399170220),(670,1878069770600226845),(674,8892375604548789968948),(679,1148549857918845078),(680,131951194325124),(681,140203706310846),(690,77078245480485827833594018),(692,1144046262788341966),(693,631418941572179510276503642246),(694,1080995317645164718),(695,1144046262788145326),(696,1144045712428351662),(698,1013430327178821792),(699,314470926228504788307146055702),(700,7564011834922329342097),(703,99140034721629317116977231),(705,119860593524838),(706,18792513680),(719,2695489),(770,14093884496543895789647),(772,210015244501051),(773,140204243116195),(777,17114710206),(778,16712007895),(782,74357719601440902302318798),(784,20671078453),(785,1751958533056086060),(786,1823994134176776196),(787,1842008532686258180),(789,1878069770264739893),(793,3547445),(795,3547409),(798,3449113),(800,3514649),(801,3547417),(805,3514653),(806,3547421),(808,2293767),(812,8620969961438410949266135018946574),(813,65289927286972264288927876),(814,1783483730447679532),(815,53174799185892145231849694438059335686),(816,1819512527466643500),(818,12876304794493026664514),(819,14942340130748496445506),(821,210015244632123),(823,11252991316006586122306),(825,4612194978517769166877),(830,47832917049397),(835,3547447),(836,968378384227901575),(838,285879952189649323800356369704677015495351146732011564),(844,3547457),(845,3252549),(847,3318085),(850,3318111),(853,3023177),(854,3481929),(855,1616849446199934984),(859,14610298737421724516418),(860,1026900988382969956),(861,864771401797632064),(862,1134987379439861884),(863,1143994578694602878),(864,15638257893),(867,3449175),(869,3514711),(871,8560329705974398263431),(872,628946386297930151885222052014),(875,963850593599782998),(876,1035908187637710950),(881,8117436690524915531916),(882,1008886589873487968),(884,1013425378033901716),(886,3416421),(887,14056914439506230026321),(889,1148553161017704667),(891,3383655),(897,277331515939669825596911108140),(901,657604719426961424),(902,1441221708136063035),(906,3481969),(907,65591494578024475215929478),(910,1860053722890649650),(912,136354073264332),(913,4686035996358532907030),(915,140204712886445),(916,9335178533160573698252),(918,32988906012694),(919,1139547611030364308),(924,14130714927699797540944),(925,13577366650332836798481),(928,1616862092596879382),(931,88514981232656),(932,61146779990770191806619569453269368848),(934,1950128466028929083),(936,4685968444013859700798),(937,14648255077280829849604),(961,8301958157414907936913),(963,15053034108739421585474),(964,4462608014786254092587878518456456),(965,13208440776058035019846),(967,4612194978515957301277),(968,4612194980717128065053),(969,1085491220020134095),(970,140204712763580),(972,9408979020254428192974),(974,114861087508177387602190381),(979,626473226597632967273738862802),(982,37783101282018770190213128),(984,140204511649982),(986,77078171576397250046582941),(997,218271849136151),(1002,38386973832963681820311574),(1003,986391683225854100),(1004,3837359667078345818120),(1005,9408614185798959579278),(1006,4169401060404111065148),(1007,869299744127860893),(1009,131951932645510),(1011,562979093835128840),(1015,572019281995890755),(1016,9335043396581027332258),(1028,140204713099454),(1029,13171538280711226884156),(1030,218257487486980),(1031,72845344589573134576918664),(1032,1720444883154198590),(1035,9335174029560409424020),(1036,277318517883936931955645480969),(1037,1445725307562344510),(1041,136349240836228),(1043,507587455961990950708201242668),(1044,74357424381469331744735366),(1045,3023129),(1050,572017632325853249),(1058,238052656554037),(1061,138555176222816),(1064,4686036006804967137333),(1068,128462463042712374295805999),(1078,1720444884026400827),(1080,12987079847173117673559),(1087,1540298698364862486),(1089,2892057),(1090,1720444885033271358),(1093,279807698323500494243930701892),(1094,51682885550102),(1095,423386198426435592),(1096,20670021685),(1098,3383639),(1099,3383607),(1100,4237311749177297981555786200275051154778791982),(1101,4161183766),(1102,3416445),(1103,3121505),(1104,1589839396126687324),(1105,2293847),(1106,14093884496544566927422),(1109,123709554950301),(1110,139104999710877),(1111,421967749342211455522532582618571519180804),(1112,1589840493758890006),(1113,1544804497485185046),(1114,123709555220637),(1115,15385134050510213914643),(1116,170428463489046),(1117,140204713017564),(1118,13134644792563942072388),(1119,3383679),(1120,3137917),(1122,314474553079800153585719410768),(1124,139104798736604),(1125,106115691282594),(1127,140204712886460),(1128,136350247157824),(1129,1387164214124494853),(1134,210562987049040),(1137,468430991934406694),(1138,139101979844796),(1139,3514721),(1141,2629941),(1142,3137879),(1143,1720444885033402430),(1144,140204713017532),(1145,1860056471401144342),(1146,572025878461734977),(1148,572010484829003824),(1149,38388006967746290789105712),(1150,436899747497435206),(1151,869296994543542434),(1152,136905774579798),(1153,1148541612990840974),(1155,139104060145843),(1157,262470492037476332793191841836),(1159,15237582618118167650308),(1161,1477237858623922246),(1162,18792521943),(1163,1139547610292166844),(1164,3416373),(1165,20804255763),(1167,1585336894333083677),(1168,1139531666702352538),(1170,140204712927420),(1175,3121509),(1176,1391681012522254396),(1177,14020097521897922011165),(1178,4169428084752600719382),(1184,169330361204789),(1186,1585329197751574557),(1187,3449161),(1188,3837359668177857445896),(1190,140204713099502),(1191,3137847),(1192,38387896273771601955635238),(1193,136904499298368),(1194,76171182117838041390874820),(1197,4612235510914415722556),(1198,1080995317242536077),(1199,126035128889807458127020068),(1200,1148557009375502556),(1201,175930383802416),(1202,986392782737481870),(1203,170428463489062),(1204,1139514621251829917),(1205,4686022487209388245054),(1207,3579091739247999860806),(1209,1711437685778513980),(1210,193521630584926),(1211,4612172460519632535612),(1212,126035128867289459990233148),(1214,117661570228358),(1216,869291495843684413),(1217,2398355985748044693540),(1218,292768064666509362),(1219,68723839320117),(1220,193521630584924),(1221,1031445275443699845),(1223,188023401275411),(1224,446468079780833630306850659425438015209538),(1225,1148555905367113890),(1226,594278926303732231058777817224),(1227,32040297616812779986280454),(1228,572025878663061566),(1229,1585329197751713809),(1230,3468379744108309430294),(1231,896320790189949063),(1232,14020088513050473963612),(1233,1044961022799282309),(1234,2891784),(1235,4169432573503988703240),(1236,3514697),(1237,114852565098909483380736049),(1238,3375126),(1245,9076816018191838306482),(1247,1013430876867543236),(1250,1085494519158989007),(1251,13209264929842041069615),(1252,12101573076292473503812),(1257,1612350795918622799),(1259,66497856775238581174190193),(1260,16980336797),(1261,17114554525),(1263,17047003262),(1266,76171182117838041390915780),(1269,2695176),(1270,508942496181698577),(1271,1860034479557951510),(1273,6510313489),(1274,53332488617992),(1275,9335097462319832473764),(1276,47834259308566),(1277,140204713017569),(1279,37783101282034714921148469),(1280,136905372655785),(1281,136903559659584),(1283,2629719),(1284,35738289045526),(1285,963856642323177606),(1287,226506979418206),(1288,135255031472278),(1291,572025878327337020),(1292,1824111785142272006),(1293,990895282853224595),(1294,62870636653085369849487502),(1295,14020088513050473570349),(1297,311992929939422362203222278210),(1298,140203907670235),(1299,118761685811348),(1300,1441220604597764125),(1303,1085498367650930864),(1304,124825649627337670324174870),(1305,12101573076290661130248),(1306,7674638264415596716168),(1313,869298643609600157),(1314,468418346409443336),(1317,279807395833728110513388732462),(1318,626464157218722869561577939092),(1320,124826276857169123924820030),(1322,14020088513050473963580),(1323,8377266591295115421459993787416598),(1324,121503618965526),(1325,8892375604549595537584),(1328,1477242807164370961),(1330,314474553079800153584981114928),(1331,855780147206471825),(1332,1135012671898640540),(1333,1148555360443285615),(1334,139104798736572),(1335,140204712845505),(1336,38387896273771601955954735),(1337,108313439338637),(1338,72846082459336082153635976),(1339,1085493419445690537),(1340,520012606274994458467547663706357156675663),(1341,9408924972108614082722),(1342,1139516821281816738),(1343,53332488618006),(1345,9408947495604107706530),(1346,1148544913069760719),(1348,1130533264211607716),(1349,1148553156588044450),(1353,13208364209916567371863),(1354,5172611206156221633643797888123037),(1356,1135039063399170237),(1359,1720545490481061935),(1360,15791480342336852787280),(1361,1148524020469465245),(1363,188022797295635),(1366,14020097521898996146236),(1367,1711436584052031547),(1368,136353871487108),(1370,218257487446025),(1371,170427591024662),(1373,14020088501504192159789),(1375,13208337187768711766095),(1376,9408924972660920287408),(1377,9408924972111030304974),(1378,980554901272097694701622673437),(1380,120960709066900),(1383,981902380337037398),(1385,108312969494662),(1386,1477237858892283921),(1389,118761685434439),(1390,14093884496543492988990),(1391,14093884498192760496175),(1394,1085494518219399313),(1395,9408947495604308951197),(1396,2271899778577775274351287710793772),(1397,1116978477883990077),(1399,53332622835720),(1400,35738289143830),(1401,35738154827784),(1402,468418346275225608),(1407,1085473625820594321),(1409,1540287703248683030),(1415,8412697201091672653972),(1417,314470019275912682452529192982),(1418,197366498344998),(1419,1148553161084338338),(1421,4612235510912603635741),(1422,4612235516959917588540),(1423,122408425186410819356295234),(1424,8781695141198728511496),(1425,119688342092277903713206338),(1427,1585335794821480477),(1429,1108003719927218247),(1430,193522435891277),(1431,1148557009711145135),(1436,15436906723),(1437,9408965512754752176334),(1439,7637744768020833730696),(1442,20937876497285489741964483696322510914),(1443,140204713058509),(1444,7674638264415596716172),(1445,139103523110999),(1446,6493974569610130817159),(1447,140204444549336),(1449,13134644787616005505101),(1450,130307430326404),(1451,9408911461862038323398),(1452,108211847831768195333365839),(1453,1396172513696170031),(1454,140204243116222),(1455,51509735027119074660946957828498800644),(1458,14020088513050138124341),(1459,131407076188294),(1462,1585329197751713884),(1463,193520556818449),(1464,18790662161),(1465,1139548160853319900),(1466,62569032400989367489888392),(1467,940937797626638517488289628182),(1470,140202833797270),(1471,111225344855152483302383633),(1472,34156213156237184021954608),(1474,71939646596776409890603142),(1476,13577312602188096593959),(1477,120960977502356),(1479,1139543212379906212),(1483,140204712624285),(1484,33853833920188962826453008),(1487,38387232159456451411697686),(1488,140204713124030),(1489,4685981958660562739208),(1490,38387564200843730399445000),(1491,139104060448956),(1494,3407894),(1496,563003285842878486),(1497,563012082338471996),(1498,58488567378209362966962027421277470764),(1499,1139548156356477085),(1501,9224480049372071608498),(1502,35737684910102),(1503,1031448024223162516),(1504,314468809833471633322033012780),(1505,136905708339425),(1507,3547158),(1508,3547223),(1509,1108003719927685255),(1511,1139547611500151004),(1512,139103322169540),(1513,9335178522162974015650),(1514,14094852773212156780609),(1515,1080994217999245484),(1516,38387896287281850679541840),(1518,53332153065494),(1520,132506252443793),(1522,140203907473598),(1523,4169432588352093732872),(1525,139104060186781),(1526,9335137994716076425385),(1527,1139548160517439645),(1530,9408979014206107426978),(1531,118761685573767),(1532,118761685328007),(1533,131957302001805),(1536,118761685901447),(1537,169333179818037),(1539,1108012516356276359),(1541,9335137996365948010660),(1544,5838905380),(1545,1387177408264028189),(1546,138003206561927),(1547,1441220604597878813),(1550,74357719601440902302277839),(1552,1148538865957093530),(1553,140201759989950),(1554,1080990367291875392),(1558,1396185709312221237),(1559,125908712800453),(1560,17114316911),(1561,572024229797994543),(1564,193520556802065),(1565,1108003719927611415),(1567,4239536171769933726358021562695837),(1568,27490341011464),(1570,2547799),(1571,138003474841748),(1573,2576128491667288936085707345477676),(1574,124809335308436),(1575,193520556818509),(1576,30830043577577798159613956),(1577,136355548766289),(1578,572024230267854908),(1581,136905774579814),(1582,6912622599),(1586,170430141284405),(1587,2535563670948496279326199803977774),(1588,1148550411634647206),(1589,9076870068535266394247),(1590,14093884498193834369086),(1593,309519165997544756919495245870),(1595,84931097580054907558871062),(1597,12101573075742046683204),(1600,1062977070778040357),(1601,9076838533990616522902),(1602,126045163959114853190877234),(1603,104464343285787),(1604,1711436585125765173),(1606,139103322169477),(1608,5838979125),(1612,13577312605488242360365),(1615,66498188942734347585355909),(1616,13208422760010325221414),(1617,5152328798668263857952305454391436),(1620,1720444884832075841),(1621,111225344855152482161532945),(1623,8302025743848468381841),(1624,9335137996364336988305),(1627,140204712976559),(1628,1819512527936544812),(1631,122112871452837652644347933),(1636,17114734767),(1638,140200551743650),(1639,59243416400319521383055493),(1640,14020088505352482988085),(1641,1040450275608510671),(1642,53171412006145085557749892663562256388),(1644,26644512834),(1645,123709823778973),(1646,6494042131851214160008),(1648,119697677108564913964982318),(1649,76472675441733133644497041),(1651,139103053660188),(1657,1085491220020060320),(1658,945897415875457571913424764975),(1659,1013415480079679516),(1660,6912983127),(1663,8412706208290927378564),(1664,175926223011899),(1665,16644177929),(1666,74357830281905344559308966),(1667,1117016417277452433),(1668,111527465611576749402406934),(1669,77078356133923176916418720),(1671,9335083946569658286237),(1674,3023169),(1676,227054990278726),(1679,4169428084752130891798),(1680,172884213794315999365151217887529065201710),(1683,14093884496541143916583),(1686,1148555360443424943),(1687,9335137989766461898914),(1689,1148557009912299682),(1690,62129386864657),(1691,140204712976591),(1692,9335137989765186732189),(1693,1040450275608117380),(1695,16644571189),(1696,16643530805),(1697,15238055566999756218455),(1698,1148557009375387855),(1699,631424986976148929154229993622),(1701,51510140682745135012031167555195731990),(1702,1148520720055378070),(1704,66497893727275173822021780),(1705,18858082357),(1706,986376289861664908),(1707,553978492455714838),(1708,1441214007528112145),(1710,12138466567739165966416),(1711,1117024113858846924),(1712,140204713099327),(1715,34156213174255431157792848),(1716,1148555360643489814),(1718,7121289985950399873184),(1719,1148557009912471759),(1720,1540287703248429078),(1722,837764099563708551),(1723,136355549839465),(1725,139103590449315),(1726,8892393620598513016977),(1728,14906410425567597305885),(1731,1044962114592628775),(1734,140204713123903),(1735,6308945927),(1737,122113314206249757130080309),(1738,9335083949318437355677),(1740,2293777),(1742,9408956501705730130095),(1743,4612172442925433061398),(1744,1013430876330262673),(1745,136903963369634),(1746,15089945617330784911409),(1748,1463728157374275628),(1752,1711436584253612092),(1754,626455997559812842367019565201),(1755,1441187619047596049),(1756,8117414157133615865989),(1757,932349587208978577),(1758,139104865722574),(1761,135255031472326),(1762,218271849136146),(1763,14905446626656480772125),(1764,72544035543912610829885504),(1767,1400689311288639550),(1769,1441321209911746605),(1772,4612194980717128024093),(1773,1148536666665402503),(1774,76473745596118427521188009),(1775,1540300897656692758),(1777,1076480171736342663),(1778,8681151116851648422435048407965725),(1780,9335174025162899816664),(1781,4026966038),(1782,5838962741),(1783,1139543209829220509),(1784,1139547610225057961),(1785,1148557009375502524),(1788,6490650879657268016648745269075997),(1789,140203907473601),(1790,139103053660256),(1791,17113669695),(1792,1022615545308111225603223969814),(1797,1031445275376517253),(1798,896320790190014599),(1799,136354543149262),(1800,193520556679197),(1803,855786744276295822),(1804,1044961022799651021),(1806,468422195371622408),(1807,2150098845719558013830938960642052),(1811,1139543211641413805),(1812,8892393607403165769904),(1813,14020097521898996146268),(1814,66497856833787026402918545),(1816,68725315641373),(1817,9408884439714182652111),(1818,21104029996757999467943174895263260718),(1819,3448854),(1820,9408852906269715587232),(1821,8892375605649576943782),(1823,1148550411634647175),(1824,1010196854899879905402200621122),(1827,37783470270965980770877486),(1828,3800421128089433776150),(1829,16711491636),(1833,269902968640626434001976442908),(1834,129757943210147),(1836,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7413a8d531b31 0x1ebc4658be105de 0x113e15e844f1c4e 0x234422782050475) (w 0x7a11dc2d908e6 0xb4411d844f88a2 0x23fc4688d6c8477 0xe1c20a88391696)) (q (w 0x17ec47285310bb6 0xf5416c8473174e 0xa9622582a50476 0x122c0678d071a05) (w 0x150418d8a310c72 0xe4225887310ba 0x11461fd848e85a3 0x30417682d1082a))) (q (q (w 0xd1c11d81ad057a 0xbb422842d1854a 0xbb46854451882a 0xb4443d89fb0a62) (w 0xd1c15284510896 0xa9628a82bd0476 0xe5c29f8d090af5 0x122a168c48b0c26)) (q (w 0x15a40ec80750782 0x21cc17682e705a2 0xc6c471815b0182 0x6b400f88ff10ba) (w 0x17dc28885150072 0x17642fd8a7d0532 0x112c15e82a5008e 0x6b61bc823b07aa)))) (q (q (q (w 0x10fc1fd8125091d 0x8ec15e81ad081e 0x6b6126801e824b 0xe2c60e4125824a) (w 0x3044f782708477 0xdc55b8e1e849b 0xe744118a0915e2 0x504012830308b6)) (q (w 0x91c2cd84a1093e 0x17ec2d580051236 0x91e19a877d10ce 0x262138cbc90de9) (w 0x13846bb885d065a 0xb046228271048e 0x1ebc400885310f6 0x144441c85fb0182))) (q (q (w 0x4942258ba7124a 0x281c17040999c96 0x91e400887b0582 0x392c3d783a510f5) (w 0x9c617082c10896 0x9c2152ce4b10e5 0x9c61528275140e 0x4fc3ae81231a15)) (q (w 0x112c7258247140e 0x9d41388573024a 0x392c40040998132 0x286204cc1250132) (w 0x392c41c42478172 0x10546ee40998132 0xa966f8880084e3 0xb0461686870329))))) (q (q (q (q (w 0x21ec08f8d0a832b 0x6562258873032a 0x18e45b88be10eb9 0x332443d82c113de) (w 0xc6c3be81951a72 0x21740608e4909c2 0x37c43d788530072 0x9c441c41958896)) (q (w 0xa9404c844b032a 0xf1c5814099824a 0x65600288af0486 0xe1c2fd88e509b1) (w 0x26400f42438896 0x150458982a084e3 0x16fc58b42a58182 0x1374367801e857b))) (q (q (w 0x22fc693896685a3 0x208a173c2c7112e 0xbb600f805f00ba 0x9b2044c1db0112) (w 0xd1c1e0426d815e 0x53400f432d8696 0x125c53b801e829b 0xe1e27a801e8697)) (q (w 0x193a0c5c18b003d 0x13cc138416b82d6 0x36646be8754873b 0x142c44886790c82) (w 0x7c04c85251c96 0x266092839d0fe6 0x384402c880d1589 0x190447380d3019a)))) (q (q (q (w 0xf1e725801e873b 0x22e5b9808b17d9 0x1a446b782091079 0x13f411583fb9232) (w 0x110c22a8acf0422 0x37a2228c01f1c96 0x13e42d085c516e6 0x1c7224fc01f08a2)) (q (w 0x2034347814303ea 0x7d607782e11306 0x76415c8d33107a 0x3f40b1807f0abe) (w 0x26c1e183cf05fe 0x20cc0c781b503de 0x124c59c8797100e 0x20bc0ab80111062))) (q (q (w 0x2d542958e4b0422 0x11442fb801f093e 0xfec1e6826280ff 0x644132822b0b6a) (w 0x2ce424f82110f2e 0x17ec00f8e4b0022 0x11442fb852d0a56 0x20f416081f484c7)) (q (w 0x5242da83c31a66 0x63c0da807f0016 0x1e5c403883304c6 0x4441884931672) (w 0x84424f882f02ae 0x2e00f84511c96 0x22fc38e88110791 0xb8405c868f000e)))))) (q (q (q (q (q (w 0x175c41e82c101de 0x124c0ab800b0b96 0x20c462e8807105e 0x84404c882d0022) (w 0x226a003c01f1c96 0xb040da865d101a 0x233c3b8883d1a72 0x9d414182770502)) (q (w 0x22c417800702ae 0x20cc2288e4b0422 0x280c00f8797100e 0xb5c2258bd2800f) (w 0x2e2eb8ba10f2e 0x2c41685170fb9 0x2e8416b8bd3084e 0x1c41b879705b2))) (q (q (w 0x392c5018d8d0bae 0x1ce4303400b803e 0x201c419826a80ff 0x1c41b80111062) (w 0x280c1e3800b107a 0x20b409280d68117 0x20dc005883d0116 0xf1c0088831000e)) (q (w 0x2e1d58caa800f 0x7a045c4ef003d 0x13dc00f4099820a 0x3be0b3801e81af) (w 0x7a082c14f003d 0x23fc00f414f82ca 0x59e3d385f682cb 0x163a0c7c53d0db9)))) (q (q (q (w 0x15545618a7b0712 0x38ca0fac4e706fe 0x6ac636426387ea 0x1bdc45f8c89143e) (w 0x10a4388870f113a 0x124c462857b085e 0x15041d385cd0a26 0x10bc46241ab89c6)) (q (w 0x373c45c42658a32 0xa06271885c84ef 0x161a1e4ca890bf9 0x442b8801f09f2) (w 0x208c17d818d0aa2 0x18041b583610686 0x16dc27c8bc287eb 0xfd43db801f0f5e))) (q (q (w 0x7a1fac55105f6 0x94c41143fb82fe 0xc4a24fc01f08a3 0x110472543f587ea) (w 0x144409c85cd003e 0x13cc6058e550d7a 0x1e3456983010aa2 0x1ebc1fa82fb093e)) (q (w 0x16dc5e1444185f6 0x11043db882309e6 0xfd617d855107ea 0x154212acdb104a9) (w 0x128600f84419402 0xbec36b84d98f5e 0x13be27c801e89cf 0x5fc103805b0e15))))) (q (q (q (q (w 0x13e409d8ad300a6 0xbec3d7801f0aa2 0x30420e86bc8277 0x2d3c1ee8b551176) (w 0x1ae417882250f6e 0x7c2a884f909ce 0xbec3d780110db2 0x1b845b7417f8276)) (q (w 0xcec10386ad0e16 0xc0c189831b0da2 0x7c2a884f9031a 0xbec3d780110db2) (w 0x1b9423286010276 0x4ee0bf84e707ea 0x1ae400884e10db1 0x30ba09dc8230276))) (q (q (w 0xae42db8b5d17ca 0x14441e985090f6e 0x94c3c68139095e 0x1af417d84410dae) (w 0x2b4c09d84f31816 0xf1c00f85510602 0x35bc1a841399046 0x4ee2db8b470c16)) (q (w 0x1afc25d82710dc9 0x1ebc00886d90276 0x15443c684d90dae 0x114435e81391af6) (w 0x13cc22e413b803e 0x10547258b4b0472 0xd241a78721066a 0x1af42a8813b068a)))) (q (q (q (w 0x1242db86be82ff 0x109c6fe8e4b01f6 0x4e42a8817f07ca 0x1c8424f86bb05fe) (w 0xd241a783450d7a 0x116405a40498276 0x26a05ac3e907ca 0x175c2db88cf053e)) (q (w 0x2ef435f801b19ce 0x2d420a86e50976 0x1c842c180490182 0xd2417f81390602) (w 0x1af409d8345069e 0x185200dc49f0d76 0x1b5c411804989de 0x38200dc5510036))) (q (q (w 0x16fc37940b5843e 0x2c62df80b081c3 0x368207dc123195d 0x140438141398246) (w 0x5fe2a68a708277 0x2ba20aac3d502a9 0xb043ea418d8a02 0x89608d89d6843f)) (q (w 0x43a03cc0790399 0x5c053410f8fbe 0x73614284d2814f 0x1e220b9c5a502e5) (w 0x46c25442398242 0x7de0fb801e84a7 0x7a0fcc1f9003d 0x52c00f41fb83f6))))))) (q (q (q (q (q (q (w 0x80e101801e8297 0x7a102c205003d 0x7bc00f4207840e 0x7b60f6801e83df) (w 0x7a0bdc17b003d 0x17400f405f80be 0x5f60be801e80bb 0x7a0bcc179003d)) (q (w 0x54400f416382c6 0xe05c8002803f 0xfea0a8c1050961 0xe1c0a8429f82de) (w 0xbee1428a1685e3 0x15aa180c4a11045 0x1aea19dc40f0796 0x1b5c00d821d093e))) (q (q (w 0x6e41183c70602 0x10ea180c3cf0dd1 0x4a453a434586b6 0x841164349840e) (w 0x17c0494021819e 0x37aa1a7c06303f2 0x158c3094351850a 0xde43fc43d385ae)) (q (w 0x1d421043e58022 0x11d405d890a87d3 0x2ee2e6842f08ce 0x7ee0fd81ef0321) (w 0xfd6293830d0969 0x1642210c3cb137d 0x304441c4441840a 0x4140a084490842)))) (q (q (q (w 0xc3426e84970962 0x87443c4451882a 0x1d74103859088bb 0x8c433c86411b32) (w 0x127e1da8801050a 0x16a42fb88790882 0x149c0a08105095a 0xa0443983b507ea)) (q (w 0xd1c1a184dd08a2 0x1642220c4150892 0x1592228c205070e 0x13fc549887b0a7e) (w 0x18cc0e144a18f5e 0x168c41c84a10e02 0x28ca0e1c4910b52 0x70a254c75d1a06))) (q (q (w 0xd0c25684b5029a 0x108442e8441068e 0x11444398449061a 0x134e20a837106ce) (w 0x1a43be8d0305d5 0x17dc43c81c300d6 0xc3421084410b52 0xd9c22888730892)) (q (w 0x12ca035c41506e2 0xc3442e806b02f2 0x1ae269841506e2 0x1d7468183ab1c39) (w 0x4b4245406980d2 0x128437f89a90952 0x2a242d1849100d2 0x21cc03581410966))))) (q (q (q (q (w 0x11041b8836708a2 0x108441c885d0636 0x1a620a8449061a 0x2e92035c3650a71) (w 0x28c2096c85d0182 0x184c2a7853f016e 0x2344465812d10f6 0x217418d87af08e6)) (q (w 0x4b61d5857305b2 0x124459d84ff10f5 0x5342598a890b46 0x1a9c37b812d0a6a) (w 0xc6c1a185730952 0x4b6681875d10ba 0x5e61da852708a1 0x11241b980690359))) (q (q (w 0x341c0964069861a 0x20e4220834700d2 0x21cc224830d0842 0x1124035841502f2) (w 0x1ae0f8808e80d3 0x4142fb849f10f1 0x12b425a85a90282 0xd1c1a18527070e)) (q (w 0x1a420a8449061a 0x12a42cf813e825b 0x21fc4d541798eba 0x18e444e88951462) (w 0xb9406080cd0c76 0x1df4145831b140e 0x110469a875d00ce 0x200441c885d0636)))) (q (q (q (w 0xc34210812d10e6 0x105443c80690892 0x1a6431b806e8387 0x79452286b1016e) (w 0x341c3ae8d030952 0x21ea037c3970906 0xdcc0e188bb054a 0x2004096887300de)) (q (w 0x20e442e831b00d2 0x1104224830d0842 0x312a0e1c347082a 0x77c0bb82a10e1a) (w 0x1a644a38a2903c6 0x219c39b872b0e62 0x21e4400877d1042 0x7c615d880082ef))) (q (q (w 0x1a7c2bd86ab0045 0x242c330850d0736 0xb840f181df03e2 0x2084433849b1452) (w 0x21e4400877d0516 0x2862a180a083e3 0xbae38a898f07e2 0x1a4c34a88950c7a)) (q (w 0x208443381f10d1e 0x5dc2f8842d0636 0x21e4400877d0516 0x223c0468d0282ef) (w 0x30417f841900f6 0x5ec13a80ad0be2 0x5442d9816902fa 0x31341f583010322)))))) (q (q (q (q (q (w 0x2d9408282cb046a 0x105421088390f5e 0x3464395407b8b9e 0x20e418d83c500f6) (w 0xbaa03dc4150842 0x1cac3998643112a 0xe6c01140ad8e6e 0x2ad431386b70d46)) (q (w 0x41a011c05900ae 0x17c466882750596 0xcf41cd843902fb 0x11cc25481290046) (w 0x8e073882110ce 0x1d7421c812902f9 0x219c239800b0142 0x8a005c0e71042))) (q (q (w 0x1c4c44a8947131e 0x1ec056800b0e1e 0x219c24d847302ee 0x108441c831b1042) (w 0x2e20a88791002 0x2a011c1ed1691 0x144429882f90a6a 0xd1c1a9806f0386)) (q (w 0x20e442e831b0882 0x105409688731002 0x1a4224830d0842 0x12c40a08c108017) (w 0x108441c86c102a2 0x125c20a8449061a 0x3204117400b8016 0x214c28884970d82)))) (q (q (q (w 0x1a62e68aad0bda 0xc4c38e849b05ed 0x19741b6802d0786 0x9d413f810707ce) (w 0x125c36084ae805b 0x1ee21e804680df 0x22f2056c3cb0289 0x7c4d1412d9016)) (q (w 0xffa00fc6c1092e 0xc4451341458062 0x5f656d8a5082ef 0x36406d8d750035) (w 0x89206dc113022e 0x9040ca41c388da 0x7c61af813a832b 0x194117c05d1699))) (q (q (w 0x1534477424183f2 0x263c55a42c38586 0xbde1c48e2885d7 0xcfa17fc5bf15cd) (w 0x1e542fb829d06c6 0x131a180c5d70a56 0x53c682430d865e 0xa6404d432f8116)) (q (w 0x1ca445d85fb06d6 0x70204dc5d70592 0x6400d41c19a6e 0x100a007c00f002a) (w 0x41425a401585ee 0x376c4144019870e 0x103c54242998b7e 0x158c0fb81908593))))) (q (q (q (q (w 0x184430982ef0bbe 0xf9c24c807a83ef 0xebc007407b86b2 0x22c1028ac1145e) (w 0x15c219fc555144a 0xd66177858d0552 0xd8e299814d095d 0x100a1a0cda50681)) (q (w 0x184c2d58c1516ce 0xaf21b3c5bf0c22 0x11a15ec3870a8a 0x23c048806700e6) (w 0xedc1d8804680e7 0x274c639404780e6 0x2f945ae800e811f 0xdc603b800e86db))) (q (q (w 0xdce15c8c310985 0x5921d7c2d306cd 0x59630882ef0bbe 0x2cfc0d983650779) (w 0x7e40d9c0650126 0x13ac131800e86cb 0x158c63542638aaa 0xc04275800e876b)) (q (w 0x7e404943019a8a 0x98a1ffc11b00ca 0x8142aa808b145e 0x174064805084c7) (w 0x42a028c32b01de 0xc7402a410b83f2 0x1d40f681d880ab 0xcae2b1814f05ae)))) (q (q (q (w 0x22ea220c36b1531 0xc1c0c844498a62 0x2fe05f815288a3 0xdb20a9c21b1375) (w 0x9fc557421b8b7e 0xc042ae829c8907 0x2062180c5bf1be6 0x7e450e449180b6)) (q (w 0x183403b838b199a 0x12661ea8b3b0c22 0x127e02e805f0aa1 0x333414d809906c9) (w 0x3a04cc3d505ae 0x19c11742d78886 0xd96136800f0036 0xfea1eac3110579))) (q (q (w 0xfc221c105070e 0x12e193840d0096 0x5c00680130035 0x11401f8994801b) (w 0x103404f81488027 0x2ce4166838f0b6a 0x175c5fa8809129a 0x5e00683cb0b7e)) (q (w 0x23201fc00d0381 0x332022c34f0212 0x334c03d409f8cbe 0x16fc2078ddb1b86) (w 0x264a03dc00d0796 0x15543d88553065e 0x53c2284109801a 0x34634849708ee)))))))) (q (q (q (q (q (q (q (w 0x7060578e0a8293 0x1e620c5c00d0315 0x3404b4017802e 0x2fd459c809a812f) (w 0x16fc5a38455007e 0x2b2201fc00d0796 0xe1c52d409b985e 0x203c1b88090859b)) (q (w 0xecc00740918236 0x246103880f0122 0x34ca0bac46702e9 0x18cc6e94327801a) (w 0x46c04843718d32 0x1d42228c0530123 0x128623383990a96 0x16a42af8e19001d))) (q (q (w 0x21da256c5910b12 0x3402644d3864e 0x340c1d48aee809b 0x6ec13444d98eba) (w 0x139e0068da284d3 0x1a5a275c4271a82 0x2bca104c209073a 0x8541098ab50682)) (q (w 0x341ed42138d6e 0x6c01781b2842b 0x40c11780d9093e 0xabc0c2811b19c6) (w 0xbe006806503f2 0xb82081c3271099 0xedc00742af9036 0x33cc00743b18762)))) (q (q (q (w 0x6a1edc11f09b6 0x4a459f804700c2 0x19c0074047893e 0x4a468380470126) (w 0x1e4c0074047893e 0xf9a049c329087e 0x14942564145828a 0x7b466e432996e6)) (q (w 0x1fe2a0807e887f 0x224416e828f1215 0x19ac64c80ba895b 0x19c433b88bf0e2a) (w 0x11d42a084e3095a 0x118421785cd1866 0xde43fa40bb88ce 0x47416782ee89b7))) (q (q (w 0x20041538d0f03d6 0x346f744f3801a 0x1184233834489eb 0x15045ec84931116) (w 0xd14603885c868b 0x1f8c1e5882110ce 0x109c1d38d770dc6 0x144407384eb1002)) (q (w 0x21cc42985cb0b42 0x2fac15385e517f6 0x109c27984f5115a 0x6a1a2c4eb1002) (w 0xd92279c7e31c16 0x21221b2c8cb1b76 0xbc1b24345868a 0xa9c50d84470406))))) (q (q (q (q (w 0x2b221b2c00d023a 0x13d63f1801b193e 0x2dcc1c385d90651 0x13de0068d2f040a) (w 0x22e2185c0250615 0x1504301896702c2 0x119c58f85230cae 0x5842a4852282c3)) (q (w 0x151c3a4416188ce 0x203410586b7058e 0x16402d8643019a 0x11ec57786090dce) (w 0xcda0b0c3a702c2 0x371c35682310616 0x64406981b50c7e 0xc5404a80b5156a))) (q (q (w 0x301c206869b0036 0x17041e58b1f1646 0x2d40c84095801a 0x36ec4ca801b00ea) (w 0x340c090820300a2 0x232c04a8aef00a6 0x7c24b8ab106c6 0x19e40b084dd0502)) (q (w 0xe7434287190e86 0x179441088671002 0x212443983a70936 0x1df42158431001a) (w 0x200427b8849068a 0x71a04ac42709d6 0x152454f81bf1712 0x1c64342890b1782)))) (q (q (q (w 0x119c53c41618e86 0x50c13a827d02c2 0x1d0c33c822d0456 0x35dc1d3839d0e32) (w 0x21cc429882110ce 0x10ac21884270422 0x212404a83450efa 0xe645774095842a)) (q (w 0x2bfc4858b1f1a06 0x50c13a827d1b8e 0xe7433c822d0456 0x50e108882110ce) (w 0x18ec3338919197d 0x340c39080d306ea 0x17fc57f85d90a56 0x6d441088670bf6))) (q (q (w 0x3471388cb1a5e 0x1d740908a6682c3 0x19e405b86411b32 0x58413a822b0e5a) (w 0x346978e271196 0x10c440084270422 0x1df442484eb0856 0x25610a8095068a)) (q (w 0xfe5fa803f0e51 0x109c04a804d10f5 0x29bc43d4095842a 0x286c3ef811282c3) (w 0x13cc55881b581b2 0x1704603811d003e 0x1cda0e3c00d0796 0x120444c880d06ee)))))) (q (q (q (q (q (w 0x35dc289849502ae 0x2ec42e81c710a6 0x13ac40084270422 0x11d443985cd0852) (w 0x2c7c32b8b2308ce 0x1df44338821085e 0xc8c44240bb8866 0x227445f8a1f04c2)) (q (w 0x71e2e686dd0db6 0x2084217842912ea 0x21e405d887310ce 0x47406381b48177) (w 0x25405d40c7801a 0x6a05dc2151092 0xf2c2e08c07003e 0x19e43208cd8836b))) (q (q (w 0x6d442e8c33095a 0x6d643388210b9a 0x37ac44d828f1781 0x8440ab880d0417) (w 0x31c0da88530463 0x200421384671646 0x10bc410886709d6 0x31e219877d0852)) (q (w 0x6d61cc88dd0c09 0x19e432087cb0415 0x30cc0da86b7095a 0x2ac406d420b8b9a) (w 0x4741a5801f1196 0x82c42e40db801a 0x36e410886701b6 0x342118c2310d6d)))) (q (q (q (w 0xc32e8ab5101a 0x22fc17381bd0c12 0x1b6c3218633113a 0xe6423d86e70dba) (w 0x17340ab820b0462 0x17c11c41578422 0x3408e8db900c2 0x286c08780fe8417)) (q (w 0x3408e80a901b2 0x36c0ab885281ff 0x38b206dc82110ce 0x2122087c2a3024e) (w 0x2004063887901b6 0x1df4214842f09d6 0x31e42488790866 0x1aa06dc5c1180d))) (q (q (w 0x3408e83b900ce 0x25406380ba80cf 0x3574254406b842a 0x288c1c1837d1aee) (w 0x208443383ef0416 0x185a05dc1c110e6 0x252429f8303188e 0x82c05d8d031ace)) (q (w 0x2bc43d85bf05a6 0x7046bb8873074e 0x10a421784eb1002 0x21cc429851300d6) (w 0x21e4219877d0382 0x109c10a8849012a 0x6c70684c6815f 0xb4c0ff811d1562))))) (q (q (q (q (w 0x1df4035887b015e 0x212404a88790866 0x2be10a84eb1002 0x21e421982ff0ef9) (w 0x21ec0578849012a 0x854275880100d6 0x2344267406b801a 0x51411184050cb6)) (q (w 0x11cc213803107ce 0x1ac275840f0796 0x103c2444095801a 0x200421380950256) (w 0x1ae10a806b09d6 0x262437386430b09 0x21cc0358121012b 0x64403a8994815f))) (q (q (w 0x6c46580b51b76 0x1b0424b801f06c6 0x196205ac00d0406 0x152416381bf1712) (w 0x2d46bb822b1b8e 0x2dc05c862500a2 0x19443ae805300b2 0x190c6cc80d3019a)) (q (w 0x1a1438c87430cf2 0x26241ce86e70dc2 0x2084433806b074e 0x58405788730422) (w 0x21e2057c8490efa 0x1ac05780b58ce6 0x2be3be884910e6 0x190c3358d990e91)))) (q (q (q (w 0x1c643a186ff138e 0xe745c086e70d0a 0x2ee2a083a71312 0x31e410886700d6) (w 0x31c43d85d7007d 0x217443982d90502 0x2bc3be8849001a 0x1434099890a807f)) (q (w 0x146c37b871513a6 0x1b842c985cf0ba2 0x2ecc4ad89770db6 0x208443383a71312) (w 0x21740358281018f 0xfc43c88730522 0xfe3be8849015e 0x21ec41088670175))) (q (q (w 0x217416c806b002e 0x21243be88730502 0xe9c61d8a7e802f 0xc941e585c100d6) (w 0x212400b8873036e 0x1ac3be80b5007e 0x262200bc8731092 0xd9404a403f934a)) (q (w 0x47450d84f50192 0x1164153887300d6 0x17c5ba40959092 0x1dc08b8ab100c2) (w 0x5a057c203023a 0x23042414095812a 0x119c5e0890b18da 0x23140f9851b08c2))))))) (q (q (q (q (q (q (w 0x219c0358c5304ca 0x17344398c331042 0x2d642e88730502 0xb9c0018dc50cb9) (w 0x1b6c13f828f0c86 0xe9c4c4895b0dce 0x3fc00d40038b9a 0x62205dc20b1562)) (q (w 0x10344658ab100be 0x11b41928077015e 0x4743ae80510176 0x3fe00683cb0b82) (w 0x12dc41088670005 0x25443c806b016a 0x592001c84910e6 0xb4c08e80c704ea))) (q (q (w 0x1ac00685bf10e6 0x5c42e88730502 0x21ec424809510f2 0x16c01f40038006) (w 0xc439806b01fe 0x214a001c849002e 0x50c53e8029059a 0x1b9c3ae891f15fe)) (q (w 0xb1c1cb839f0752 0x33444d8a7f0c86 0x5e006877d040a 0x371c0908c8701d1) (w 0x21646cc8a190eba 0x1b9c37086430c9a 0x84462e882110ce 0x2bfc0908db48053)))) (q (q (q (w 0xa423e83a90eba 0x219c1ce87430d0a 0x2dc05c800d1042 0x29b200bc77d002e) (w 0x36f417b840d14fa 0x226c697852d016e 0xa615c82cf1196 0xf2c102806b002e)) (q (w 0xf2c0144017801a 0x5c0b04029801a 0x44c0908d02802f 0x34c07482d301aa) (w 0x19e405b86410c96 0x12ac609872d10f6 0x1ac00b88790522 0x212442e82110efa))) (q (q (w 0x1d41df40178006 0x38ec517858f03b2 0xfe045814f0ab2 0x10340ad80b71881) (w 0x36f468183251c76 0xfc53e8d2f15fe 0x22c2e083cb0052 0x5c00682050422)) (q (w 0x102449940298006 0x21ec01488790522 0x21243be801704c6 0x37bc00140178006) (w 0x2242014c00d002e 0x5c444d403f9262 0xea44fa40958422 0x2ea05ac75d1a06))))) (q (q (q (q (w 0x3c4b2844500e2 0x2ea057c11d015e 0x2ea033c45700ce 0x14a40a684b507ba) (w 0x214c1178405070e 0x25412d8065016e 0x2bc15c88cb1136 0x208403580b500ce)) (q (w 0x256006811d040a 0x2be00784450175 0x30cc14780950cb9 0x173401f827f10ba) (w 0xc00b82ff10f6 0xa443c806b1092 0x2ba014c00d10ce 0x2d4572805100ce))) (q (q (w 0x2124001801700d6 0xa3c32e40038052 0x16466a401784fe 0xdc406986510172) (w 0x190c34c83a714fe 0x34fa014c9890dce 0x36f402640038006 0xa4c23e404d9a8a)) (q (w 0x227434b86e708f2 0x14631d86410c86 0x19e43d85cd007d 0x49443c829100d6) (w 0xb2419d40958006 0x2df46ed81451c1e 0x103c1e5877d012a 0x103c45a40958006)))) (q (q (q (w 0xe40080950006 0x232a04ac00d0321 0x344c940af801a 0x2ee0068968816b) (w 0x1c5a06ac00d0535 0x3452140e9801a 0x44e006829c81ff 0x2a0a090c00d1515)) (q (w 0x343f84133801a 0x5160068a7a8287 0xf420a6c00d0749 0x3454a4157801a) (w 0x5960068d9482c3 0x29320b8c00d1a71 0x345db4189801a 0x6fe0068c3e8323))) (q (q (w 0x34ea0e0c00d0569 0x340d141f3801a 0x7fe0068ccc8347 0x94a111c00d0fb5) (w 0x340fa4231801a 0x8e6006839483eb 0x7ea0fbc00d03ed 0x3415e41fb801a)) (q (w 0x96e006830084a7 0xa006c00d07a9 0x112c04940039a82 0x79c0db4093881e) (w 0xa44113416782ce 0x79e2088002836f 0xa113c53303fd 0x204c014426386f2)))))) (q (q (q (q (q (w 0x1fe4008885710b6 0x2dc20340298022 0x9961e583a714fe 0x21bc3fd82c100fd) (w 0x99213ec5010a0e 0x79c001806b0b76 0xc22c84e684cb 0x1dec14182088527)) (q (w 0x1ffc431881d0526 0xa4e131826510ee 0x1fda14dc0d70b91 0x1fbc13588030356) (w 0x6ae1d384e304fa 0x21f442a89ff1009 0xbec3ff41ab8356 0x6ac43b887504d7))) (q (q (w 0x1ac01482930536 0x98c0f380030b76 0x175c1e581668053 0xc2dd829b02cf) (w 0xeba0d5c02903ce 0x139442742638022 0x14448a427d89c6 0x207443a82630ffe)) (q (w 0xa403581ab04ca 0x1b72014c00303ce 0x146142847d0c56 0x1e2a0d5c5bb0535) (w 0xce418a80b70e82 0x15041e585bb0806 0x20fc42087f5109a 0xde400881ab04ae)))) (q (q (q (w 0x172406b825684c7 0x98c42342578b76 0x2b40b3425784ae 0x2b600882570162) (w 0x59e09183b10919 0xa40f380ad0005 0x274c7238cd0815b 0x19fc37c873716b6)) (q (w 0xfc31586330b26 0x95e14282111806 0x144c71586ef1189 0x20143fc82638a82) (w 0x2182132c27d0fee 0xde413282fb04ae 0x212c0d58011000a 0x21dc1bc826a8357))) (q (q (w 0x1fd20d5c84b0356 0x44035884104ae 0xd9a12bc0050006 0x2df414c8e39021a) (w 0xf2c0088257021b 0x6ac425800306f2 0x1ac0f38029015a 0x43442342578006)) (q (w 0x1ac1e581ab04ae 0xa40f380030022 0xe0018049015a 0x107c395867100d1) (w 0x53c03a81d90a7e 0x80c177827501fe 0xae44cd811d0eba 0x8440608723038e))))) (q (q (q (q (w 0x217423288671042 0x21cc00188390a1e 0x10a421784330efa 0x143c42e803910f2) (w 0xc41c887b10e6 0x304c48984388053 0x106423586710d4e 0x150418d82a11462)) (q (w 0x219c410885d0502 0xc41c80c10422 0x146c1c08bc08093 0x304c061867d0ce2) (w 0x8442e6842d086a 0x75c4cf897c80d3 0x18740e981d50ade 0x3fc50d406b8476))) (q (q (w 0x3bc0a7877d1046 0xe24681820d0fce 0x49443c81390716 0x1a2056c6c1003e) (w 0x109461740698522 0x122c03580ad0b42 0xf5c36084970006 0x125c360800b12aa)) (q (w 0xfa404a40ad824a 0x37408785e1015e 0x336c39083c1084a 0x20e40608484815f) (w 0x1544cb410d8006 0x1cac33886a7037a 0x1c8c487899d058a 0x120421c84690836)))) (q (q (q (w 0x4341d5835b0612 0x30410885cd0eba 0x219c001883900d2 0x144c02484b71042) (w 0xc41c8d031746 0xedc1e680ae80ab 0x15409c848b0762 0x12405688531aee)) (q (w 0x1a43be8211084e 0xa4424812510f2 0xc41c887310f6 0x832057c82110ce) (w 0xcb41e08de30712 0x121c24b89e51c32 0x4364c580c50aa2 0xf3421285a100d5))) (q (q (w 0x43410180470aea 0x125c360855101de 0x109c4c58049018a 0x49443c80690efa) (w 0x20e4439887b1092 0x12641088670006 0x1c8405480d90f05 0xf3467f4047808e)) (q (w 0x82c07d8047068e 0x1df421380550406 0x2124092887900d2 0x219c001883910e6) (w 0x1246bb88531042 0x200401488d1015e 0x143c424402990f6 0x20e401c812510ba))))))))) (q (q (q (q (q (q (q (q (w 0x357448940478006 0x23ba024c35f06aa 0x10da02acc65129e 0x12420c846b0cca) (w 0x2084287831b0542 0xa042a0883910ce 0x20e443c803910ba 0x304a024c87b0006)) (q (w 0x602035c2850426 0x199c21c806b11d6 0x1cdc3438c2c80d7 0x1ac1af8b650153) (w 0x219c410841908ca 0x20e443d85cd10e6 0x23d443d406b8006 0x124001883900d6))) (q (q (w 0xfca035c8730052 0xc41c83171282 0x3b4130873f0d8e 0xa14035854708d6) (w 0x219c41080290092 0xc41c887b10e6 0x21e402388008053 0xa92023c87b10e6)) (q (w 0x217402380498502 0x21cc43d88790072 0x13a2023c0031072 0x21ec41c86c10182) (w 0xa4033804680d7 0x2f042a4805480cf 0xa3c13f846b1896 0x1d4c476826080ab)))) (q (q (q (w 0xb1c1278547002e 0x1ac13b86391782 0x219c41080c100aa 0x21ec2e688731072) (w 0x214c147800310ba 0x1a32035c067008e 0x1ccc45f83810e2a 0x139428989a10e56)) (q (w 0x20e4433882100d6 0x21ec2e688730052 0x19c147827f0006 0xdc3f1406b808e) (w 0x924056802d132e 0x255410880c105ce 0xc41c88670d82 0x9fc43d85cd0bca))) (q (q (w 0x1df4226812b051e 0xd4c42e84970522 0x212439b86870e56 0x17ac39a88e710e2) (w 0x21cc43d85cd0a32 0x11c01480031072 0x33d453083a2805b 0x214c6bb830514ca)) (q (w 0x22fc4a38715005a 0x17ac39587310e66 0x219c03585190742 0x21ec2e688730052) (w 0x19c147827f1002 0x3046ef402d808e 0xc41c872b112a 0x1b146428016806f))))) (q (q (q (q (w 0x30413b8ddf058e 0xf1423485cd0422 0x219c01b8e2b0bde 0x11c2e688730052) (w 0xc41c802d10f6 0x1cac0608a30802f 0xa042a085cd0bde 0xc41c831b096e)) (q (w 0x31cc1d088c4805b 0x11a42e68c3300aa 0xa04016827f08d6 0x20e443388210542) (w 0xa400b84b70006 0x5e439887b008e 0xa1401480a912e5 0x20e400b887b008e))) (q (q (w 0x109c09e40178006 0x212404380031072 0x21cc41c8879024a 0xa60018801002e) (w 0x7dc309856301fd 0x20e2016c5bd0256 0xb201bc0031bda 0x8446a5402d85a6)) (q (w 0x8407840478182 0x1a1448c86410d96 0x2c5df40558cfe 0x158400981c28017) (w 0x2d404a86171a9a 0x80c19580530366 0x16f411680cf0282 0x47416980c10422)))) (q (q (q (w 0x24643208b710eba 0x219c023867f0d0a 0x5c400860110e6 0x9d400188390182) (w 0xa4148877d051e 0x1df44008017005a 0xdc42e80290522 0x10bc6338dec8027)) (q (w 0x21fa016c46308be 0x30401f82d50d96 0x19e27180c6806f 0x1a1444e86cb16ed) (w 0xa3c0238c730cfe 0x118c016806704fe 0x304433882108be 0x20e418d88e302ba))) (q (q (w 0xaa2023c4e30006 0xbbc254822f01e6 0x7ac353809d0196 0x15b45188903022a) (w 0x184c611853f0726 0x179446882d30a72 0x138c18d84b70052 0x20e400980c110e6)) (q (w 0x200400b88490006 0x4c023842700cf 0x21cc00b86010052 0xc6c433803680d7) (w 0xa400980031072 0xde03580170c02 0xa443be844d00cd 0x18040238849006e)))))) (q (q (q (q (q (w 0x4c4398029002e 0x49c31082ee806f 0x12a415c877d0406 0x18cc3568c651826) (w 0xc8436686c90d0e 0xc6c0148801006e 0xc41c80c10422 0x4e439801309c6)) (q (w 0xa62718433018d 0x4c01c835110f1 0xde00188390182 0x10ec4898bc70d61) (w 0x392422f8a7f0182 0x20841d389350636 0x30442e8d1f10ce 0xc14088390026))) (q (q (w 0x3041a8803710e6 0xde00980031072 0x4c42e803908b9 0x3672023c0031072) (w 0x1df40b2844913b6 0x20e40608e4904e2 0x1c9c0ff86130006 0x4c023845d0896)) (q (w 0x212400b80031072 0x223441c4013806e 0x2d1c39040178006 0x5c232887b1bf6) (w 0x49442484170a5e 0x200400980031072 0x12e445b8b5e802f 0x92430481bd0042)))) (q (q (q (w 0x98444e85cd0422 0x190c319874315be 0x1b3436286cb0d0e 0x219c41084650642) (w 0x217418d801710f2 0xd62010c0031072 0xae421383bb0272 0x19f401f85111a06)) (q (w 0x1df414880c3007a 0x84443c887b0b9a 0x4c0018839040a 0x27bc4c08890806f) (w 0x33c31d86391232 0x81418d8d03008f 0x14dc00980031072 0x4c42e8037089a))) (q (q (w 0x2004010884911a2 0x20e442e831b002e 0x340a010c87b0006 0x38c441c40378a6e) (w 0x332407f40678006 0x814033877d1546 0x5c43c80210026 0x200441c885d0636)) (q (w 0xf1402a40178006 0x6f44cb8249133a 0x19c436d83570ca2 0x22c274872b0c72) (w 0x11942e68211096e 0x864cc82c5058e 0x514551808b02c1 0x1df4010887b03ea))))) (q (q (q (q (w 0x4c43388211c62 0xc41c803910f2 0x1642010c801002e 0x30c68185110776) (w 0xf61088013007a 0xb9c16e81bd132d 0x18ec31c8919113a 0x11c62080cf063a)) (q (w 0xf43be844d006e 0x844001883910ce 0x22c00982050b9a 0x20e401c8879096e) (w 0xcfc43d80030026 0x8442488d10026 0x20e40608801002e 0x13146af40138006))) (q (q (w 0x5e29785890b22 0x340a010c0c11c91 0x4a01bc0530122 0x276c1ed40139a82) (w 0x35c41154039889a 0x18ec31c8919112a 0x394c2f6403d819e 0x7c2023c5cd12e6)) (q (w 0x73434b8dd30262 0x18ec32089190c56 0x2db202ac28501a6 0x19e2198933113e) (w 0x2cfc01a830f0779 0x7e41a780630296 0x10cc265896e806b 0x21e4092880080c7)))) (q (q (q (w 0x217c287887c80d7 0x21e008883b10ea 0x1dec3bb850f0f01 0x2a61bc8012813b) (w 0x1d643b0850f0ead 0x1dc2056c7550eb6 0x19e41b883d00ce 0x2012057c1c91b91)) (q (w 0x27405788610042 0x2d627182a4815f 0x211c42687f51082 0x440018007015e) (w 0xe9c0db40af8026 0x11942e688370ee2 0x19e41e883b00ce 0x2be0098379015d))) (q (q (w 0x30e45180c118ed 0xc6c27180c58a82 0x27471880868197 0x4400180af00ce) (w 0x32c42040678026 0x1a401f40878022 0x20b201fc5cd0522 0x19c423884d010e)) (q (w 0x2012033c0130006 0x3046b440699b92 0xc2eb8013000e 0xec193406780ce) (w 0x175c2db8a570db6 0x136a01dc4e30636 0x4442080c11c92 0x63c13740878ee6))))))) (q (q (q (q (q (q (w 0xc41b883b074e 0x2be718885e813b 0x3040618dff1135 0x30472488028187) (w 0x2bc1bc80cb9c62 0x19c04e80130022 0x1441bc876a813b 0x1de43b68935005a)) (q (w 0x238c0ae80c1074e 0x443bb84e30636 0x1dec00980030ee2 0xe9c028402d8efe) (w 0x19c04e802c80a3 0xc043882c805b 0x280a016c02d0026 0x2012033c0130006))) (q (q (w 0xc6c14d85b7018a 0xde461287f904e2 0x19c20a80030022 0x4c01684731096) (w 0x21c09287fe810f 0xb423980131096 0xf142a1846e810f 0x130c01f83f90daa)) (q (w 0xc6c01e82eb1606 0x30461287f90ff6 0x224433888950cfa 0x11cc00883790522) (w 0x4c0438183000a 0x59a01ec02d00ce 0x71409f8755082a 0x214448c883d0d22)))) (q (q (q (w 0x1c418884b1122 0x11cc00980110006 0xa0c0168ded0506 0x8441b403f807a) (w 0x44001803f10b6 0x1e02010c03d0026 0x9c415280d7169e 0x443bb877109c6)) (q (w 0x11cc425877b082a 0x2a43b580130006 0x19c2016c021005a 0x1e04448867d06e6) (w 0x138c18d828510a2 0xc3b880110eee 0xb400980a90ed6 0x20ea010c0210ef6))) (q (q (w 0x1a43fa4007800e 0xb6003801106f2 0x1c3c2bd81ff14d5 0xc6c1d385b714ae) (w 0x1c9c28880c10bae 0x200c61284591176 0xf9401683790fea 0x4c00380210022)) (q (w 0xb600981830006 0x22540c08aa71431 0x1b9c36d86990c86 0xe9c2328d8f08f6) (w 0xf41938860807b 0x116400888571026 0xf6008884110be 0x6fc4ca403f816a))))) (q (q (q (q (w 0x226c03980710572 0x5ec2e388170fc6 0xbe22c802f0236 0x21e0f680bb0285) (w 0x1164043802f07f5 0x14c02d89d9015a 0xec522815b13be 0xfc00880c111c6)) (q (w 0xb401e84e30636 0x4c0108003000e 0x116401f8103074e 0x4c0038021005a) (w 0x2574039402f8006 0x8940f6843f0c26 0x276c11f812103fe 0xd841f5403b8236))) (q (q (w 0x2cfc117800f0fc6 0xec03283ff03f2 0x276c24c85ab0bbe 0x25740ec403b8236) (w 0x2540f6843f00e6 0x1c408d81ff1c2e 0x1d7a01fc11b0482 0x2914029805b0076)) (q (w 0xc6c16c80110182 0x21f42db83a709c6 0x1c016803d0a1e 0xbc42580210006) (w 0x3d459f40738026 0x46c15c81db022a 0x189c6c982f300ee 0x1d7c4c789c90c4a)))) (q (q (q (w 0x1a6444a89470e2a 0x14c02b805900b6 0x1b9c36d86df0dc2 0x26245f388fd06ea) (w 0x138c039842708da 0x2094435884b0636 0x1c010803d005e 0xbe01680030026)) (q (w 0x4442d84bb09a5 0x21d4010845910ea 0xc003802d108e 0x123a016c013005e) (w 0x245a017c24301f2 0x1054229802f030e 0x4c14680210e5e 0x354411f402d805a))) (q (q (w 0x127c3f1822501b2 0x126401d85df00ba 0xb42f280210022 0x45a017c0130b6e) (w 0x42c0ff82231416 0x27ba01dc077007e 0x36435381150572 0xec029849f067a)) (q (w 0x11b4017403b80ee 0x56c3a787470076 0xc6c1d384c103fa 0xde40348c2513b6) (w 0x4400182110182 0x4c01083e501ce 0xbe00984db00ce 0x4441888510059)))))) (q (q (q (q (q (w 0x261a01dc0030026 0x2840b682291b52 0x10a451183190a86 0x211402886b10e36) (w 0xe9c2718833100e 0x20c401d82851766 0xc016802f0022 0x2114373403b8026)) (q (w 0xb41d3803b08f6 0x874016403b805e 0xee01d802f805e 0xec001802f1059) (w 0xb410e8182805f 0xbc00188370026 0xb412f8012805b 0x3041b740218042))) (q (q (w 0xbe23381b4805b 0x17c0308d550121 0x1c1c680668077 0x69a01ec0130006) (w 0x2ad43aa8ce10122 0x2d7402a8d9900a6 0xafc32086910e6e 0x246431982b90576)) (q (w 0x300c4c280b90cf2 0x20cc40385731bd6 0xa141088c5d0042 0x4c0088831000e) (w 0x24045e1882d0006 0x13bc033803d107a 0x1e00980030042 0x1fd43fc846519f1)))) (q (q (q (w 0x4c00380110152 0xfe5978190807b 0x30a028cded000d 0xc6c6f987f709c2) (w 0x15413a805080ab 0x2a440187f9100a 0x8401e8011000e 0x2dcc5e740518026)) (q (w 0xa345e1844b0b42 0x4c01084ef00a2 0x33c228874e80a3 0x276c16a864116e2) (w 0x1dac06088050ff6 0x443fc85e50196 0x2a401080070026 0x6a01ec03d00a2))) (q (q (w 0x33dc455403b8076 0x105406082190ed6 0x1c028803d0152 0xecc198403d8026) (w 0x3c03a805d0abe 0x32c44ec81710122 0x1d5c4258459040e 0x39245b8802d0ee6)) (q (w 0x30401084ef0006 0x2f5400888410c82 0x1a1436586870e8a 0x4c01e8007185a) (w 0x1ddc13a8b96805b 0x316c6b084ed0a12 0x4c008885f10c2 0x2152028c0070182))))) (q (q (q (q (w 0x924194819511a6 0x1a5c0f789d91ba6 0x5c448c8897112a 0x324431d86390c82) (w 0x21bc3c080cd08b2 0x84401084ef10fa 0x1c06080511c92 0x3a02ac013007a)) (q (w 0x64c43585dd104e 0x4cc5d086110ab6 0xafc22f84630c26 0x324444682b90576) (w 0x30400980050042 0x175c01f4057800e 0x15402b884b0ee6 0x144724831b0042))) (q (q (w 0x4c01e80070182 0x2dcc2d48c0a807f 0xfe016803e80a3 0xb401f85b700a9) (w 0x874003402d8026 0x2322016c02d007a 0x9c42928bc30896 0x4c01084ef0006)) (q (w 0xc10e884a8007 0xb42398013007a 0x328c2c44003800e 0x614100852900ca) (w 0x4e70089ee800f 0x6a010c0050739 0xe6c1a0402d81b6 0x199a01ec57b0afa)))) (q (q (q (w 0x384448f8b1f0946 0x3c0d78014807f 0x15622a82d6802b 0x30bc7058bcb0035) (w 0x7b451a40578796 0x1862178e4080b3 0x19e3eb8579001d 0x1a6001825917dd)) (q (w 0x30bc04a800302a5 0x11dc4e2832f05e2 0x1ce00185c1092e 0x7c0a483cf05f9) (w 0x38fc1bf85bd070e 0x1041fd40758006 0xc0d6404181de 0x21e05b817c80ef))) (q (q (w 0x2eea04ec3e302d1 0x2860dc845b0bea 0x276001809d0bf9 0x110a050c0030141) (w 0xc0f7816300ba 0xaac2d981688153 0x2b600182cb04b2 0xb61e583110059)) (q (w 0x108a046c08d025d 0x2cc00d83cb07c2 0x3002057c0030156 0x2cc00d805507be) (w 0xf1a05ac0030156 0x30e43c80bb8006 0x1df4062c2750411 0x16a42d88069013a)))))))) (q (q (q (q (q (w 0x14941c380191816 0x414433880110e6 0x96c43d8003000a 0x6600180bb10e6) (w 0x16840b480b50bf5 0x219c06280030b4e 0x32e00183350efa 0x742067c0b302ed)) (q (w 0xba448384270a22 0x34e00183a702d2 0x2d41ce8aa10791 0x3141d380d3015e) (w 0x219c42e82810a82 0x6406583350efa 0x41400280bb1002 0xb205ac0030186))) (q (q (w 0x1b0403781510142 0xf2c06580b5092e 0x30c4008005020a 0x23c205ac0030176) (w 0x21ec2df8809044e 0x31605d80c3016a 0x351c18680430119 0x29cc55883bd098e)) (q (w 0x26c5648e0b068e 0x7fc30b83930176 0x36f40e781a90b7e 0x44c0ff8d2d0c2e) (w 0x11cc062825904e6 0x175c2df80190ae6 0x30c05d80b510f6 0xed441140198006)))) (q (q (q (w 0xc1c4fb80a1012a 0x125c360806f003e 0x2d443d85bf0032 0x2ec08280c30796) (w 0x6600181ad0006 0x129c1fd81db00f9 0x1f600181050a22 0xb8427880870d1d)) (q (w 0x150403e809d04ea 0x169c2e0885d0502 0x21ec2118c150582 0x2fe45fb88731002) (w 0x49404b80ab1046 0x32342078bd10126 0x2ec00c8849026a 0xc06183cb020a))) (q (q (w 0x1f62e08c828033 0x1b044398d43141d 0x119425d885d171e 0x142043c003020a) (w 0x1460018105070e 0x144439804910b9 0x127c03c40498896 0x286c07480670312)) (q (w 0x48c2258259015a 0x41417440798006 0x2e12046c0030896 0x7b4011853f045e) (w 0x9d408984f1029e 0x14403c806d011a 0x54400f81050896 0x48c24b86c107b2))))) (q (q (q (q (w 0x1c404440238006 0x2ac504806d1046 0x7c08280230596 0x48c24b86c107b2) (w 0x21cc16089ed0eba 0x304001844b00a2 0x20e404388490092 0x7ea011c8790032)) (q (w 0xe1c6f98017046e 0x379200bc0030a4a 0x228c53f86410862 0x2f7411e80498182) (w 0x21cc1d380518182 0x105c056877d002e 0x20e4410886708e6 0x21ec08288790032))) (q (q (w 0x5e00188010046 0xa0418d80131359 0x21cc65b80c110ba 0x112c49289610226) (w 0x8c43d80171092 0x200443c80191072 0x5e05d80770006 0x1b0403784410961)) (q (w 0xc08280170bca 0x8c424f80588033 0x48c165844d014e 0x116c01640238006) (w 0x333a02cc01902a2 0x2a400d831100be 0x8d408d8007012a 0xe1c08282cb014a)))) (q (q (w 0x1b0402c40078006 0x152c26a4059892e 0x1b600180ce80bf 0x1fca03cc3b10045) (w 0x1c2c2408780ee 0x1e3be80730c02 0x204438682df1769 0x22fc34b86e70586)) (q (w 0x18e43208643113a 0x219c00280070c76 0x21742e6802f0582 0xb0458d801700e6) (w 0x1e42480170b9a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,53),(2,67),(3,74962293178198011235262529),(5,125909182554260),(6,9408924971010578489396),(7,14631420108),(8,2040039),(9,124830999183119046094143510),(10,343045504505801638366567232761482383433904),(11,1876092),(12,1080990919531708605),(13,9798992004),(15,15504023685),(16,1932114066244640797),(17,9408920465211458298001),(19,15680038727219794739205),(20,74958013011088825471434781),(22,1040457422433984658),(24,120960776290437),(25,9408965512754752176327),(26,594278925086175058002839666821),(27,1117025213370048521),(28,140203907621021),(29,72843684297031509989269638),(30,500914421684394363645333125108622170791994),(31,122416726315824528765763613),(32,74357498236005666025406599),(34,515036255462052825211459403909),(35,63140905975320217622819762066220875804),(36,18777495616067495444230115302991994909),(37,4990069518816182696342473566904372),(38,1148557009845362903),(40,279806488991775937252460863517),(42,16980353230),(43,609135718449129328132312170642),(44,8855477612803018489908),(46,9731907719),(47,172884213834880819176954398069029784272925),(48,123315045764145496264917058),(49,37782510954693659789369373),(51,7600905323069748445329),(52,139105000063133),(53,136354542354496),(54,125908578656389),(55,129757876101284),(57,132506655170775),(58,77077913371533560929501376),(59,193),(60,9408920465212129386641),(61,9408920468511134507060),(62,1040449725517127830),(63,314473646385435442613838282814),(64,15348200035464847679556),(67,14362001472),(69,16175145191),(71,59485488392382837678799481556271841326),(72,1085487367500996744),(73,139104395993303),(74,12483674284),(75,140204712927447),(76,5172608727856926215956153263783988),(79,6491064353746599759747277153083398),(81,274854728797776962301364633666),(82,118208037281844),(85,10000425012),(87,135254360236181),(88,1148544363515281623),(89,10000310324),(93,249),(95,8449410521610939695156),(99,614056042586844165162639523900),(106,103915527053364),(109,127008023134343),(112,1148549861811642583),(114,4868323061667661521313334088073349),(117,10478448742390829391884),(119,15503515783),(123,631423777755149876451595157556),(126,14161658060),(130,15369281588),(132,9408947495606859317420),(137,139100905914420),(150,37783101291044113199169596),(155,34894767841060027128888498719814821849828503699500),(156,123709823770769),(157,33853944789819433645621292),(163,1315079681447600132),(166,1148557009375428660),(168,1044961022799544372),(170,72544109497576520995094580),(171,1148513574035103796),(172,13023973341918680359004),(180,846774597487591476),(181,1319612969298419756),(183,126455515504774),(185,140203706179774),(186,4685981954811802279998),(188,74958713987364174378311740),(191,4686022491058282995759),(197,17114734823),(198,277331515718263861816842534956),(205,13134550210374361554989),(208,3210048756537667059734),(209,1085495067505320125),(214,1581108),(216,138554371768461),(224,8117540285413791416372),(229,59485508672314747789346716269643661378),(240,1441220604597739537),(249,127008090284164),(253,16174760113),(255,17114325164),(259,16174686353),(262,1071984270166769830),(266,16711868509),(267,68723839295510),(269,1148550410560700606),(271,4685909891719199424534),(272,12013838388),(280,77077138351537698848776244),(281,63475837256996001871011892),(282,842263300809064500),(284,140203907473580),(289,1139536065151566012),(290,170428396429350),(291,1824111785142312966),(294,5839044670),(296,911231467481445198121057140781),(297,9408924971010579005492),(298,1711436584387829820),(300,139100905775156),(302,8782597832631763190715382524772374),(305,38388006967746843095375964),(307,9298023808193461977243),(308,33854018585804027250221100),(310,968387180119597189),(312,139103523578070),(320,136354877808745),(323,14905446628856040898589),(330,307041168527758110209454997532),(331,123709487816756),(332,9408875424267852464334),(335,70126183832651601462493318),(338,4685981958661636546625),(342,1148557009375043636),(343,4686022485558174400572),(344,2924897),(345,990910128676118580),(347,68916889231285581740482612),(357,10537312308),(360,1040455773166035049),(365,38388006967746293205090369),(374,136349240926345),(378,15680241429891399680048),(380,138554573168781),(387,9408947487359112798260),(393,125358017388676),(405,140203236122769),(410,16979828788),(416,2292174755704676234238833057022001),(420,8892344039765556953224),(422,77078319244940828349309135),(430,484580867950477526198262923972349360717860),(436,1139535514053419196),(438,1148553161084600510),(444,2040001),(450,1842030525603495980),(451,16175145189),(456,15436669071),(470,34156139369260889183625233),(472,123709689569425),(489,17114652847),(504,84628718488134521172017170),(506,1085495068914720932),(509,1044931881714614408),(510,140204712370228),(512,8892375604550803234868),(517,120411020042388),(521,1139528916379344948),(526,2555893128923655251886275052093448),(528,123709823836356),(545,8892362064610836152372),(547,139102919516317),(551,136905372737751),(557,103365100068916),(568,12913288357382778961998),(575,572025878663061569),(576,38387896287284599928258607),(578,9150233641035665801238),(584,33852358140129020014116873),(590,990910679371456564),(591,131951194415241),(592,572013784035090494),(606,107598382910851810972704773),(607,13208377720715449483311),(611,140202162569366),(612,15089999660526313381934),(614,63145470000283397004500115044417675293),(618,2535563672762512274618839613325341),(620,136349106315358),(641,551315923019910383822771350907974771392556),(642,1612349146651205719),(655,1265580220942393389),(656,13429734148748914294828),(669,1135039063399170220),(679,1148549857918845078),(699,314470926228504788307146055702),(703,99140034721629317116977231),(777,17114710206),(785,1751958533056086060),(787,1842008532686258180),(798,3449113),(800,3514649),(801,3547417),(806,3547421),(808,2293767),(814,1783483730447679532),(816,1819512527466643500),(823,11252991316006586122306),(835,3547447),(836,968378384227901575),(844,3547457),(850,3318111),(855,1616849446199934984),(864,15638257893),(886,3416421),(891,3383655),(902,1441221708136063035),(906,3481969),(912,136354073264332),(925,13577366650332836798481),(934,1950128466028929083),(963,15053034108739421585474),(967,4612194978515957301277),(968,4612194980717128065053),(974,114861087508177387602190381),(982,37783101282018770190213128),(984,140204511649982),(986,77078171576397250046582941),(1003,986391683225854100),(1004,3837359667078345818120),(1030,218257487486980),(1031,72845344589573134576918664),(1032,1720444883154198590),(1041,136349240836228),(1045,3023129),(1050,572017632325853249),(1061,138555176222816),(1078,1720444884026400827),(1089,2892057),(1098,3383639),(1099,3383607),(1102,3416445),(1104,1589839396126687324),(1105,2293847),(1106,14093884496544566927422),(1112,1589840493758890006),(1113,1544804497485185046),(1118,13134644792563942072388),(1119,3383679),(1137,468430991934406694),(1139,3514721),(1143,1720444885033402430),(1145,1860056471401144342),(1146,572025878461734977),(1148,572010484829003824),(1149,38388006967746290789105712),(1157,262470492037476332793191841836),(1165,20804255763),(1168,1139531666702352538),(1175,3121509),(1178,4169428084752600719382),(1186,1585329197751574557),(1187,3449161),(1192,38387896273771601955635238),(1193,136904499298368),(1199,126035128889807458127020068),(1201,175930383802416),(1205,4686022487209388245054),(1212,126035128867289459990233148),(1220,193521630584924),(1224,446468079780833630306850659425438015209538),(1235,4169432573503988703240),(1257,1612350795918622799),(1261,17114554525),(1269,2695176),(1270,508942496181698577),(1271,1860034479557951510),(1273,6510313489),(1276,47834259308566),(1288,135255031472278),(1291,572025878327337020),(1292,1824111785142272006),(1293,990895282853224595),(1297,311992929939422362203222278210),(1299,118761685811348),(1300,1441220604597764125),(1317,279807395833728110513388732462),(1322,14020088513050473963580),(1324,121503618965526),(1332,1135012671898640540),(1343,53332488618006),(1359,1720545490481061935),(1368,136353871487108),(1371,170427591024662),(1373,14020088501504192159789),(1375,13208337187768711766095),(1385,108312969494662),(1386,1477237858892283921),(1390,14093884496543492988990),(1397,1116978477883990077),(1402,468418346275225608),(1415,8412697201091672653972),(1418,197366498344998),(1421,4612235510912603635741),(1422,4612235516959917588540),(1423,122408425186410819356295234),(1424,8781695141198728511496),(1427,1585335794821480477),(1429,1108003719927218247),(1430,193522435891277),(1436,15436906723),(1442,20937876497285489741964483696322510914),(1449,13134644787616005505101),(1450,130307430326404),(1451,9408911461862038323398),(1452,108211847831768195333365839),(1453,1396172513696170031),(1455,51509735027119074660946957828498800644),(1463,193520556818449),(1464,18790662161),(1470,140202833797270),(1471,111225344855152483302383633),(1477,120960977502356),(1484,33853833920188962826453008),(1487,38387232159456451411697686),(1494,3407894),(1496,563003285842878486),(1515,1080994217999245484),(1516,38387896287281850679541840),(1518,53332153065494),(1520,132506252443793),(1522,140203907473598),(1533,131957302001805),(1547,1441220604597878813),(1552,1148538865957093530),(1554,1080990367291875392),(1564,193520556802065),(1575,193520556818509),(1576,30830043577577798159613956),(1578,572024230267854908),(1582,6912622599),(1589,9076870068535266394247),(1590,14093884498193834369086),(1597,12101573075742046683204),(1616,13208422760010325221414),(1620,1720444884832075841),(1628,1819512527936544812),(1636,17114734767),(1641,1040450275608510671),(1664,175926223011899),(1665,16644177929),(1667,1117016417277452433),(1674,3023169),(1680,172884213794315999365151217887529065201710),(1707,553978492455714838),(1708,1441214007528112145),(1723,136355549839465),(1728,14906410425567597305885),(1731,1044962114592628775),(1743,4612172442925433061398),(1755,1441187619047596049),(1761,135255031472326),(1772,4612194980717128024093),(1773,1148536666665402503),(1775,1540300897656692758),(1788,6490650879657268016648745269075997),(1799,136354543149262),(1800,193520556679197),(1818,21104029996757999467943174895263260718),(1819,3448854),(1836,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c017c1ad1001 0x12c39040078006 0x29400689db1046 0x1df4165823503f6) (w 0xe1c1fa85bf0796 0x3aa025c003020a 0xae465c81190332 0x1a6432682e11452)) (q (w 0x462044c28b0866 0x16c40ff816904ce 0x144429084af0326 0x1b9c39b8b2d0be2) (w 0x94c38280af0112 0x2f42068a190722 0x179424d80b70172 0x1cc1e58867000a))) (q (q (w 0xb6408283870b7e 0x12c145843301ce 0x226001801710e6 0x208c0b78a6908b5) (w 0x34558840d009e 0x16fc03983cb0bca 0x5c07382d9020a 0x81c221400d8006)) (q (w 0x13e00180531a06 0x34027808901a1 0x4ea006c8730096 0xb8459682bb057e) (w 0x227434b86e70be2 0x18ec32086430a3e 0x12c219828b001a 0xbc43980170936)))) (q (q (q (w 0x2124439800710f6 0x1d341a040078006 0x31b428c84610e8a 0x217403f88fb17b2) (w 0x5d42e688670502 0xb40a8400d874e 0x29400684970d82 0x14160878f0efa)) (q (w 0xc4248007002e 0x153c08d8178801b 0x16b40b480bf04ea 0x2dc26383150066) (w 0x21ec2df8573020a 0x1c14082cb001a 0xb63be80cd0006 0x109c15980a500ad))) (q (q (w 0xb432186e71312 0x1c2b9884901c2 0xb2c006887b0b7e 0x162006c0030efa) (w 0x31a016c003020a 0x217400684330516 0x5c2b9802d0502 0xc0178849000e)) (q (w 0x144426a85f0800f 0x2dc50885a3095e 0x362398005002e 0xc0c0ce819f004d) (w 0x108409b8627009e 0x10d43c3815b02be 0x367c1258427085a 0x227448d800d142e))))) (q (q (q (q (w 0x1a4434a8897117e 0xabc2a5854d0d1e 0x17341608c5505c2 0xe1c43380050936) (w 0x1dc400828b020a 0x1c14b877d002e 0x20e4439807310ba 0x68c22d400d8006)) (q (w 0x376c6e188231cb2 0x3443d821b0b7e 0x21cc1c383f500e6 0x103c03683cb020a) (w 0x360018839000e 0x31ac2688e0f0381 0x125c36085c119a6 0x315429f854110ba))) (q (q (w 0xa2c20783cb0b9a 0xc14b877d002e 0x21ec5588b7c804f 0x1c207806d004e) (w 0xc017800d1072 0x1274213851e800f 0xafc59683c31216 0x22544f786e707ee)) (q (w 0xdc06886390c86 0x143be82cb0816 0x85c1f7841710ce 0x21240608bdd1762) (w 0x2cb40c6400d8006 0x147c44e86e70be2 0xa2c451863b0c86 0x217418d800d0866)))) (q (q (q (w 0x1424d887300ea 0x11fc43d82d907de 0x30400b8bdd1762 0x2642013c849000e) (w 0x4c35386db165a 0xa0442e831b126a 0x4e1d38867000a 0x116c0d280411045)) (q (w 0x640a8836b0a76 0x1b04037801f0b7a 0x9c2b98013092e 0x179424d847f10f6) (w 0x1c0608105002e 0xc01780031092 0x9d43eb80368027 0x1a3c31c82e101a2))) (q (q (w 0x30416089ef023e 0x21ea013c0030596 0x252013c0270072 0x168c61080e30802) (w 0x332470780fd0e42 0xb0443d8be506da 0x682016c0030572 0x9e060802715d6)) (q (w 0xb400380170636 0x4c1c3810507ea 0x169c26b40338006 0x208c16580ef02d2) (w 0x9d4145845b0efa 0x3040138d9f062a 0x1bc00f85110006 0xb4019885d092e)))))) (q (q (q (q (q (w 0x41400b838707ea 0x7e0018013000e 0x1212013c31b0499 0x1ed425982310606) (w 0x41c0b482f90b62 0xb2c43980170bca 0x341c011402d8006 0x47c016827502f2)) (q (w 0xb2c226800b13b6 0x4c06081050efa 0x1c18d82a510f6 0x217400f88730502) (w 0x23c2f6400b8006 0x16542cc83c50dee 0x1445189f90c72 0xa2c18d80c1042e))) (q (q (w 0x2c009cbad113a 0x217418d88e302ba 0x5c00f88730502 0xbd2005c0070182) (w 0x18fc1d581e50a7e 0x10c068875d041a 0x3bc1fd8053093e 0x14ec22d81a502aa)) (q (w 0x640a8851106d6 0x2c24b86c100de 0x30408280170bca 0xc00f8873000e) (w 0x1e05d8003005e 0x5a2005c0771001 0xc16540178006 0x7e00180aa8033)))) (q (q (q (w 0x51a011c0030165 0xc110402d8006 0xce0018258805f 0x44a020c00301a9) (w 0xc05240438006 0x13e00182ac8097 0xa52029c003056d 0xc19a40578006)) (q (w 0x1b6001814c80b3 0xff2037c00302ad 0xc14b40738006 0x226001823280eb) (w 0x3da046c0030825 0xc118408f8006 0x27600183068137 0x1ea04cc0030131))) (q (q (w 0x2ec42440038006 0x28605d887280f7 0x3282052c84b10f1 0x29e4a88597162a) (w 0x2a63fc837910b9 0x17408880dd0121 0x17608d80c900e2 0x36c2d88ad3002d)) (q (w 0x32a418a853f09a2 0xf2c3588745066e 0x5e2e083a90606 0x1f62038cadd04d1) (w 0x2c7c1d4805b060a 0x184334896b03d2 0x5fc1c286230cc2 0x23ba048c5cd0942))))) (q (q (q (q (w 0x1982038c5cd00e2 0x19a055cb2d0a06 0x2dc3ae807d0236 0x239c0558ab703ba) (w 0x1c43a287430d0e 0x9d4048885d00cf 0x258c170870d032e 0x1df400c88670796)) (q (w 0x173416088531636 0x2cb41f84071800e 0x239c48d881115ba 0x1a5c44b88bf0c7a) (w 0x1c4048c68f0d26 0x1c62e682c110ce 0x1c340cb827500cd 0x219c1e5896305c2))) (q (q (w 0xb0458d877d0032 0x1384048885d0b9a 0x214c43385cd00e2 0x2b52033c0070582) (w 0xc0c08d875d13d6 0x111c0468053006e 0x1c43c83cb08b2 0x344000880c80e3)) (q (w 0xa1c248865d1432 0x1a1c321891b153e 0xb8413c8963032e 0x8434240018582) (w 0x24601f8287153e 0xb844b180010dce 0x843a140ad8582 0x1c43be80ad015f)))) (q (q (q (w 0x9d4033887310ce 0xb42056c2c105c2 0x74007801b06d2 0x2dc05e8c5100fa) (w 0x1a1c12e891b048a 0x77402b85d5002e 0x14c01b811b0eba 0x12c22c8447011a)) (q (w 0x219c1e580e70032 0x137413a819710f2 0xb0442984e110ba 0x2bc0004017800e) (w 0x1b9c3a280908003 0x2b400b877d0002 0x21cc433896305c2 0x1c2000c0670582))) (q (q (w 0xcda00bc8790066 0x2dc2e083a91656 0x46c068885d0eba 0x14c01b830309c2) (w 0xcc223808d002e 0x18f4010877d08b2 0x43498697128e 0x214c439806710f2)) (q (w 0x1c00283cb10ce 0xea000c8011072 0x5e025801900ba 0x6a000c0011091) (w 0xfa00fc01f0046 0x8e6c0809f1106 0x38da010c0210d2d 0xfc01186df017a))))))) (q (q (q (q (q (q (w 0x844b18d8103be 0x1840ac80aa8043 0x1204264827b0512 0x21e42e68513163a) (w 0x5d4010877d00b2 0x214c1608d77074e 0x4002857310ce 0x64008849000e)) (q (w 0x11ec171808501a1 0x23cc458868f0c72 0x1dc00040218582 0x2d4c1588b2c8003) (w 0x14744508b2c8047 0x605d80008067 0x313c6ef837b0cdd 0x22c4459847b03d2))) (q (q (w 0x87c01081970376 0x200447c88350582 0x304002846510ce 0x8603b80bb0002) (w 0x30447c85771069 0xb04010800108ca 0x1ec03b80bb1002 0x8621a8d208003)) (q (w 0xee00380bb10a5 0x7c018843d161d 0xf2c06d81f319a6 0x29201fc007081e) (w 0x14e00084730126 0x14c02bc0bb1071 0x3c06f810080a7 0x15642ab8041012a)))) (q (q (q (w 0x203c0d880650b16 0x81c1dd808b0692 0x2020c0070252 0x17c42e405980ea) (w 0xfc50b8c55055e 0x11cc02c877d0516 0x219c00285cd0002 0x113c00582c100a6)) (q (w 0x10b405140538002 0x285c62a82af086a 0x4239828b0582 0x1df441088670b9a) (w 0x284029805680b3 0x15e003827080a7 0x285c58e8021055d 0x14c3be828b042e))) (q (q (w 0x1734160882110ce 0x2d4c71a40218076 0x27bc39586eb008e 0x23d45cf831b08d2) (w 0x124c0bf802101ce 0x2084433800108e6 0x173416080530182 0xbb402040218076)) (q (w 0x2dc413a875d1436 0x11cc3958639008e 0x39c43c882110ce 0x400c844d023e) (w 0x92c6c388ee8083 0x11e44b88bf13de 0x1a3c0208c170ef9 0x23d42358469008e))))) (q (q (q (q (w 0x8442e808b0083 0x15c43c82c10182 0x2004000805307de 0x138401d402180ee) (w 0x11c020885c808f 0x15c43c82c10182 0x2004000805307de 0x2ec01084dd00ee)) (q (w 0x22f2010c0bb10e6 0x1fc39e83330dda 0x2020c2db18da 0x103c121403f807e) (w 0x2941708275000e 0x11e160800108e6 0xd7452584bd16bd 0x21b42cb85d304a2))) (q (q (w 0x1c5448d89d3114a 0x225c37b88bf0dda 0x11c34786910d2a 0x150424980a702ba) (w 0x219c42980050042 0x27a023c0070582 0xfc42e40538ca2 0x214c01084e5008e)) (q (w 0x1d402c403f800e 0xfe05d8001007e 0xfc00080571075 0x15e01f8838808f) (w 0x4441884df0081 0x11c2e6851300ae 0xb0401f882f0042 0x193c016403f800e)))) (q (q (q (w 0xfc03540418c46 0x214a023c0bb0002 0x98a02bc00712a6 0x440548c25042a) (w 0xfc02b85731002 0x4602380770042 0x46008803f010d 0x9c2012c0250081)) (q (w 0x1c000801107de 0x2e2c0728312807f 0x4e424583b1076e 0x6408f89ed0eba) (w 0x842b98001089a 0x1c00880c10582 0x1df41458b1c8023 0x173405d82c10022))) (q (q (w 0x11cc01f80a50a26 0x2c01d80210002 0x1c42940018176 0x109c0b983ea8023) (w 0x31ec23e853f0606 0x1bdc4a388e70a0a 0xe9c34786930d2e 0x154036402185ca)) (q (w 0xa7a01dc04f0472 0x240158185034a 0x1a40178b5517ae 0x11ea004c007011a) (w 0x190c373898908e2 0xe9c25f89d3013e 0xbe0008d810d4a 0x1a1c3218b5b00a5)))))) (q (q (q (q (q (w 0xbe62e802f0e02 0x11ec4a2842b1445 0x1bdc47389d31312 0x1df4017868f0d2e) (w 0x83c26f83a70012 0x16d443984fb1092 0x2ce41e5804d012e 0x442498005096e)) (q (w 0x16fc43c85d710ce 0x1c000887b1072 0x1cc024877c8013 0x21cc49a83a708be) (w 0x9c44248bdd0076 0x21e400483ef0182 0x1c002886710f6 0x2d645a240098002))) (q (q (w 0xbe0008c3916de 0x36da01fc27b1a01 0x1abc55f4041857e 0x219c03084d90632) (w 0x784020838513e6 0xfc43380830752 0x1d7408d80168083 0x276c01b8041002f)) (q (w 0x21ec0048493000a 0x21cc00884e11072 0xbc00b40478002 0x1a3c34b86f711ce) (w 0x20e44338005008e 0x4427084930046 0x10200bc8730012 0x159c037402f80b6)))) (q (q (q (w 0x184c00d826d006a 0x127c08d80990d12 0xba00dc04b0032 0x6c3ae8b7f1a2a) (w 0x1400b85730a26 0x21ec41c80090926 0x4239801109c2 0x66c4978aba802f)) (q (w 0xfc01782bf1732 0x124c00282e11452 0xa2c01484e110ce 0x5c3be84330022) (w 0x2d6451140298012 0x22744738255164e 0x1a3c34886970dee 0x1df401480010516))) (q (q (w 0x124c0028023002e 0x4427088670012 0xd3400a808e802f 0x370c1c7834303f6) (w 0xf2c6ed801f0b7e 0x21ca00ac007081e 0x109c1818015025a 0xa2c00f8031144e)) (q (w 0xa646ed80b11562 0x103c5be809d0efa 0x12dc59c80750796 0x16fc00485e50022) (w 0x21ec41c80171092 0x18a00ac0070002 0x133200bc463063e 0x1bfc34c889d11ce))))) (q (q (q (q (w 0x8c0e587010df2 0x18c00b879108be 0x418d84e10926 0xa2c6ab8b1a802f) (w 0x16c4d3841c8053 0xbe000831b09c2 0x21cc14481e30041 0x8c5ee800d1216)) (q (w 0x21ec24984731762 0x138418d88e302ba 0x219c01382b9042e 0x6407380050012) (w 0x400a80c10022 0x212401c80788043 0x1d7443d89db0042 0x2400a80c1005e))) (q (q (w 0x8600080050022 0x21ec5f08be51c1d 0x4c43940238002 0x1df400b88490046) (w 0x57401382b90042 0x1d74270831b11c6 0x2400a80c1005e 0x26a004c0050022)) (q (w 0x944bc40118656 0xa2c3ce81df12be 0x1bb4514803f0a26 0x11340084013913a) (w 0x21740c5887a802b 0x21ea00bc0010012 0x222010c00100e6 0x340c1d687ad0606)))) (q (q (q (w 0x144c06d801b0eba 0x21246bb802110f2 0x21ec42983cb00ea 0x21cc41c800910ba) (w 0x6e0008007002e 0x1d74016816b1ab1 0x1bb44908045094a 0x74015800f077a)) (q (w 0xdd40408193034a 0xc0c5eb8b5506d6 0xfac6fc851117f6 0x109c218842b0bfa) (w 0xf4c02185d710a6 0x21241e580db003e 0x1df443c8d77012e 0x219c00b88730036))) (q (q (w 0x2442e887b000a 0x3e00080071072 0x190c53f80bd048d 0x360400789890dce) (w 0x6c3be8867000a 0x21ec04b8849074e 0x5c43988791072 0x15fc511400f8002)) (q (w 0x262423d84270856 0x1a5c4a388e71c22 0x36c00f800f0d26 0xf2c04b8849074e) (w 0x2442e8867000a 0x35dc00d877d10e6 0x21ec41c8879002e 0x214a007c0070002)))))))) (q (q (q (q (w 0x1c3be828b1bb2 0x740018848803b 0x5c439801b001e 0x2442e887b1072) (w 0xae43d840038002 0xdc5ab8b210b52 0x1df400689db062a 0x22c2aa803b10f2)) (q (w 0xc43d800910ba 0x242a006c00108e6 0x4242e581930066 0xa415c82bf0f62) (w 0x2ec45ee800d0866 0x1401d8879042e 0x21742de885310ce 0xc060887b0012))) (q (q (w 0x2bd2006c0070002 0xfb400883031a06 0x2964000801910f6 0x35dc060800910ba) (w 0x105c0068873074e 0x1c239800307de 0x3c028877c801f 0x140068873074e)) (q (w 0x2dc2006c00310ce 0x52007c73b1056 0x2442e887b0032 0x9c443c800f0eba) (w 0x21cc006884907de 0x214c00180c1002e 0xf2007c001000e 0x172c38a86170a7e)))) (q (q (w 0x295434a8305085a 0x227400989790be2 0xa2c6cf82b9175a 0x1410b800f0efa) (w 0x2442e85bd10ce 0x144c6bb80c110f6 0xc1f7827110f2 0x5c439800d1092)) (q (w 0x2ec000800710a6 0xbb0016 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h16 h20 h27 h28 h36 h44 h58 h59 h64 h79 h92 h100 h106 h111 h122 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4076 u60 60),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1224,Z2211,Z3211⟩,⟨(R u79 Z346 79),Z1511,Z2476,Z3575⟩,⟨Z720,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z3792⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),(R Z2884 u64 64),Z3960⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4097 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1282 u91 91),(R u101 Z2310 101),Z3322⟩,⟨(R u65 Z449 65),Z1539,(R Z2563 u58 58),Z3639⟩,⟨(R u79 Z811 79),Z1785,Z2776,Z3839⟩,⟨(R u85 Z1103 85),(R u36 Z2023 36),(R u121 Z2935 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4134,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z1352 27),Z2359,Z3437⟩,⟨(R u27 (R u12 Z522 12) 27),(R u27 Z1560 27),(R Z2618 u59 59),Z3703⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),Z2811,Z3884⟩,⟨(R u21 Z1142 21),(R Z2060 u100 100),(R u121 Z3039 121),(R Z4024 u20 20)⟩⟩,⟨⟨⟨Z284,Z4153,Z284,Z284⟩,(R u21 Z1467 21),Z2385,Z3524⟩,⟨(R u79 Z656 79),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u36 Z2650 36),Z3761⟩,⟨(R Z959 u20 20),(R u101 Z1932 101),Z2849,Z3917⟩,⟨Z1196,(R u106 Z2158 106),(R u121 Z3150 121),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4084,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1228,Z2220,(R (R Z3234 u59 59) u64 64)⟩,⟨Z400,Z1515,(R (R Z2484 u111 111) u128 128),Z3602⟩,⟨(R u79 Z752 79),(R u36 Z1728 36),(R u101 (R u85 Z2736 85) 101),Z3821⟩,⟨(R u85 Z1062 85),(R u101 Z1985 101),(R Z2907 u128 128),Z3984⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4101,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1310 u28 28) u58 58),Z2332,Z3328⟩,⟨(R u106 Z492 106),Z1543,Z2583,Z3653⟩,⟨Z818,Z1810,Z2792,Z3868⟩,⟨(R u85 Z1108 85),(R u36 Z2029 36),(R u121 Z2939 121),Z4009⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4138 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u106 Z2366 106),Z3454⟩,⟨(R u79 Z556 79),(R Z1577 u15 15),Z2626,Z3721⟩,⟨Z920,(R u101 Z1894 101),Z2815,Z3899⟩,⟨(R u85 Z1156 85),(R Z2086 u42 42),(R (R Z3099 u122 122) u128 128),(R Z4028 u20 20)⟩⟩,⟨⟨⟨Z289,(R Z4157 u60 60),Z289,Z289⟩,(R u85 Z1484 85),Z2394,Z3545⟩,⟨(R (R Z694 u10 10) u16 16),(R u92 Z1637 92),Z2675,Z3769⟩,⟨Z981,(R u101 Z1936 101),Z2853,Z3944⟩,⟨(R Z1205 u20 20),(R (R u106 Z2167 106) u122 122),Z3178,(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 (R u27 Z1239 27) 57),(R u106 Z2252 106),(R (R Z3260 u111 111) u128 128)⟩,⟨Z404,Z1519,Z2488,Z3615⟩,⟨(R (R u79 Z772 79) u111 111),(R u106 Z1758 106),Z2753,Z3827⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),(R Z2911 u128 128),Z3991⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4126,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2344,Z3337⟩,⟨(R u106 Z504 106),Z1547,(R Z2591 u122 122),Z3660⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1815 u100 100),Z2796,Z3876⟩,⟨(R u85 Z1112 85),Z2046,(R u121 Z2943 121),Z4013⟩⟩,⟨⟨⟨Z139,Z4143,Z139,Z139⟩,(R u92 Z1435 92),Z2370,Z3496⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1588,Z2641,Z3746⟩,⟨Z925,(R u101 (R Z1904 u69 69) 101),Z2830,Z3904⟩,⟨(R u85 Z1166 85),(R u121 Z2102 121),(R u57 Z3112 57),(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4161,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1493 85),(R Z2408 u15 15),Z3563⟩,⟨Z702,Z1659,Z2682,Z3780⟩,⟨(R u92 Z1017 92),(R u101 Z1941 101),Z2858,Z3951⟩,⟨Z1216,Z2181,(R (R Z3184 u58 58) u64 64),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2278 37),Z3317⟩,⟨(R u65 Z437 65),Z1530,Z2537,Z3619⟩,⟨(R (R u79 Z776 79) u111 111),(R u36 Z1771 36),Z2767,Z3831⟩,⟨(R u21 Z1079 21),(R u36 Z2016 36),(R u57 Z2926 57),Z3999⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4130 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 Z1325 92),(R Z2351 u42 42),Z3432⟩,⟨(R u27 (R u12 Z515 12) 27),Z1553,Z2607,Z3666⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1841 36),Z2802,Z3880⟩,⟨(R u21 Z1131 21),Z2053,(R u121 Z3027 121),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4149,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),(R u106 Z2374 106),Z3517⟩,⟨(R u79 Z645 79),Z1606,Z2645,Z3756⟩,⟨Z932,(R u37 Z1909 37),Z2839,Z3911⟩,⟨Z1180,(R u106 Z2147 106),(R u121 Z3137 121),Z4037⟩⟩,⟨⟨⟨Z336,(R Z4165 u60 60),Z336,Z336⟩,Z1503,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3569⟩,⟨Z709,(R u37 (R u1 Z1678 1) 37),Z2691,Z3786⟩,⟨(R u92 Z1030 92),(R u37 Z1960 37),Z2875,Z3955⟩,⟨Z1220,(R (R Z2195 u44 44) u59 59),(R (R Z3206 u122 122) u128 128),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4077,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1225,(R Z2217 u111 111),Z3231⟩,⟨Z353,Z1512,Z2479,Z3577⟩,⟨Z721,Z1712,(R u37 (R u21 Z2716 21) 37),Z3810⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R Z2885 u64 64),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4098 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1288,(R u101 Z2320 101),Z3323⟩,⟨(R u65 Z450 65),Z1540,(R Z2565 u58 58),Z3641⟩,⟨(R u79 Z812 79),Z1791,Z2778,Z3854⟩,⟨(R u85 Z1104 85),Z2025,(R u121 Z2936 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4135,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u27 Z1358 27),(R u106 Z2361 106),Z3439⟩,⟨(R u27 Z528 27),Z1562,(R Z2619 u59 59),Z3716⟩,⟨Z901,(R u101 Z1889 101),Z2812,Z3885⟩,⟨(R u21 Z1143 21),Z2064,(R u92 Z3087 92),(R Z4025 u20 20)⟩⟩,⟨⟨⟨Z285,Z4154,Z285,Z285⟩,(R u85 Z1475 85),Z2387,Z3525⟩,⟨(R u79 Z660 79),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u36 Z2653 36),Z3762⟩,⟨Z968,(R u101 Z1933 101),Z2850,Z3941⟩,⟨Z1197,(R u106 Z2161 106),Z3155,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4085,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1233,(R Z2221 u111 111),(R (R Z3236 u59 59) u64 64)⟩,⟨Z401,Z1516,(R (R Z2485 u111 111) u128 128),Z3610⟩,⟨(R u79 Z753 79),(R Z1737 u42 42),(R u101 (R u85 Z2742 85) 101),Z3823⟩,⟨(R u85 Z1064 85),(R u101 Z1987 101),Z2908,Z3987⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4102,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2333,Z3331⟩,⟨(R u106 Z495 106),Z1544,Z2586,Z3654⟩,⟨Z819,Z1811,Z2793,Z3873⟩,⟨(R u85 Z1109 85),(R u36 Z2030 36),(R u121 Z2940 121),Z4010⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4139,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u106 Z2367 106),Z3456⟩,⟨(R (R Z562 u76 76) u91 91),(R u79 Z1582 79),Z2630,Z3722⟩,⟨Z921,(R u101 Z1895 101),Z2823,(R Z3900 u20 20)⟩,⟨(R u85 Z1157 85),(R u121 (R u106 Z2093 106) 121),Z3105,(R Z4029 u20 20)⟩⟩,⟨⟨⟨Z293,Z4158,Z293,Z293⟩,(R u85 Z1487 85),Z2399,Z3546⟩,⟨(R Z695 u16 16),(R u92 Z1643 92),Z2677,Z3775⟩,⟨(R Z983 u91 91),(R u101 Z1937 101),Z2854,Z3946⟩,⟨Z1213,(R (R u106 Z2168 106) u122 122),(R (R Z3179 u58 58) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4089,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1242 57),Z2255,(R (R Z3261 u111 111) u128 128)⟩,⟨Z405,Z1520,(R u57 Z2490 57),Z3616⟩,⟨(R (R u79 Z773 79) u111 111),(R Z1761 u100 100),Z2764,Z3828⟩,⟨Z1076,(R u101 Z2000 101),(R u57 Z2923 57),Z3992⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4127,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1315 92),Z2345,Z3339⟩,⟨(R u106 Z505 106),Z1548,(R Z2592 u122 122),Z3661⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1819 36),Z2797,Z3877⟩,⟨Z1128,Z2047,(R u121 Z2944 121),Z4014⟩⟩,⟨⟨⟨Z141,(R Z4145 u60 60),Z141,Z141⟩,(R u92 Z1438 92),Z2371,Z3500⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R u79 Z1589 79),Z2642,Z3752⟩,⟨Z927,Z1905,Z2832,Z3905⟩,⟨(R u85 Z1168 85),(R u121 Z2106 121),(R u57 Z3117 57),(R Z4033 u20 20)⟩⟩,⟨⟨⟨Z333,(R Z4162 u60 60),Z333,Z333⟩,Z1496,Z2435,Z3564⟩,⟨Z705,(R u37 (R u1 Z1666 1) 37),Z2684,Z3782⟩,⟨(R u92 Z1020 92),Z1957,Z2859,Z3952⟩,⟨Z1217,(R (R Z2191 u44 44) u59 59),Z3192,Z4069⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4093,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1268 121),(R u37 Z2281 37),Z3318⟩,⟨(R u65 Z440 65),Z1532,Z2541,Z3620⟩,⟨(R u79 Z805 79),(R u36 Z1773 36),Z2768,Z3832⟩,⟨(R u21 Z1080 21),(R u36 Z2017 36),(R u57 Z2927 57),Z4000⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4131,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1326 92),(R Z2354 u42 42),Z3433⟩,⟨(R u12 Z516 12),(R u27 Z1554 27),Z2613,Z3668⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u36 Z1842 36) u44 44),Z2803,Z3881⟩,⟨(R u21 Z1133 21),Z2057,(R u121 Z3028 121),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4150,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1447,Z2375,Z3519⟩,⟨(R u79 Z647 79),Z1608,Z2646,Z3758⟩,⟨Z936,(R u37 Z1910 37),Z2840,Z3914⟩,⟨Z1182,(R u106 Z2152 106),(R u121 Z3138 121),Z4040⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z4166 u60 60),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1504,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3570⟩,⟨Z713,(R u101 (R u65 Z1692 65) 101),(R Z2694 u100 100),Z3787⟩,⟨(R u92 Z1033 92),(R u37 Z1961 37),(R Z2880 u64 64),Z3957⟩,⟨Z1221,(R Z2196 u59 59),(R (R Z3207 u122 122) u128 128),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4078,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1226,(R Z2218 u111 111),(R (R Z3232 u59 59) u64 64)⟩,⟨Z372,Z1513,(R (R Z2482 u111 111) u128 128),Z3578⟩,⟨Z722,(R u36 Z1724 36),(R u37 (R u21 Z2719 21) 37),Z3816⟩,⟨(R u85 Z1060 85),(R u37 Z1974 37),Z2898,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4099,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1293,(R Z2325 u111 111),Z3325⟩,⟨Z455,Z1541,(R Z2567 u58 58),Z3649⟩,⟨(R u79 Z813 79),Z1808,Z2790,Z3861⟩,⟨(R u85 Z1106 85),Z2026,(R u121 Z2937 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4136,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u106 Z2362 106),Z3446⟩,⟨(R u27 Z532 27),(R u27 Z1566 27),(R Z2620 u59 59),Z3718⟩,⟨Z903,(R u101 Z1890 101),Z2813,Z3886⟩,⟨(R u21 Z1144 21),(R u57 Z2076 57),(R u92 Z3088 92),(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z287,Z4155,Z287,Z287⟩,(R u85 Z1478 85),Z2388,Z3540⟩,⟨(R Z669 u69 69),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u36 Z2659 36),Z3763⟩,⟨Z969,(R u101 Z1934 101),Z2851,Z3942⟩,⟨Z1202,(R (R u106 Z2164 106) u122 122),Z3158,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4086,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1234,(R Z2222 u111 111),(R (R Z3258 u111 111) u128 128)⟩,⟨Z402,Z1517,(R (R Z2486 u111 111) u128 128),Z3613⟩,⟨(R u79 Z756 79),(R u106 Z1755 106),(R u101 (R u85 Z2745 85) 101),Z3825⟩,⟨(R u85 Z1065 85),(R u101 Z1988 101),(R Z2909 u128 128),Z3988⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4124,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2339,Z3333⟩,⟨Z502,Z1545,(R Z2588 u122 122),Z3656⟩,⟨Z823,(R Z1813 u100 100),Z2794,Z3874⟩,⟨(R u85 Z1110 85),Z2031,(R u121 Z2941 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1431 92),(R u106 Z2368 106),Z3458⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),Z1583,Z2636,Z3724⟩,⟨Z922,(R u101 Z1896 101),Z2824,Z3901⟩,⟨(R u85 Z1158 85),(R u121 (R u106 Z2096 106) 121),(R u57 Z3106 57),(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4159,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1488 85),(R Z2404 u15 15),Z3547⟩,⟨(R (R Z697 u10 10) u16 16),(R u92 Z1644 92),Z2678,Z3776⟩,⟨(R Z986 u91 91),(R u101 Z1938 101),Z2855,Z3947⟩,⟨Z1214,(R (R u106 Z2169 106) u122 122),(R (R Z3180 u58 58) u64 64),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4090,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1245 57),(R u106 Z2261 106),(R (R Z3262 u111 111) u128 128)⟩,⟨Z406,Z1525,Z2511,Z3617⟩,⟨(R (R u79 Z774 79) u111 111),Z1765,Z2765,Z3829⟩,⟨(R u21 Z1077 21),(R Z2009 u111 111),(R u57 Z2924 57),Z3997⟩⟩,⟨⟨⟨Z87,Z4128,Z87,Z87⟩,(R u92 Z1316 92),Z2349,Z3341⟩,⟨(R Z506 u76 76),Z1550,(R Z2593 u122 122),Z3663⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u36 Z1839 36) u44 44),Z2798,Z3878⟩,⟨Z1129,Z2051,(R (R u121 Z2945 121) u122 122),Z4015⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4147,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),(R u106 Z2372 106),Z3501⟩,⟨Z618,(R u79 Z1595 79),Z2643,Z3753⟩,⟨Z929,(R u37 Z1907 37),Z2837,Z3908⟩,⟨(R u85 Z1170 85),(R u121 Z2109 121),(R u57 Z3118 57),Z4035⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4163,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1500,Z2437,Z3566⟩,⟨Z706,(R u37 (R u1 Z1672 1) 37),Z2686,Z3783⟩,⟨(R u92 Z1023 92),Z1958,Z2863,Z3953⟩,⟨Z1218,(R (R Z2193 u44 44) u59 59),Z3193,Z4070⟩⟩⟩,⟨⟨⟨⟨Z35,Z4095,Z35,Z35⟩,(R u121 Z1271 121),(R u37 Z2287 37),Z3319⟩,⟨(R u65 Z443 65),Z1533,Z2560,Z3632⟩,⟨(R u79 Z806 79),(R u36 Z1774 36),Z2770,Z3833⟩,⟨(R u21 Z1083 21),Z2019,(R u57 Z2928 57),Z4001⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4132,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1328 92),(R u106 Z2356 106),Z3434⟩,⟨(R u27 (R u12 Z520 12) 27),Z1557,(R Z2615 u59 59),Z3670⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u36 Z1843 36) u44 44),Z2804,Z3882⟩,⟨(R u21 Z1140 21),(R Z2058 u100 100),(R u121 Z3036 121),(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z173,(R Z4151 u60 60),Z173,Z173⟩,(R u21 Z1449 21),Z2379,Z3521⟩,⟨(R u79 Z648 79),(R (R Z1627 u16 16) u28 28),Z2647,Z3759⟩,⟨(R u27 Z954 27),(R u37 Z1911 37),Z2841,(R Z3915 u60 60)⟩,⟨Z1190,(R u106 Z2154 106),(R u121 Z3143 121),Z4041⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4167,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1506,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3572⟩,⟨Z718,(R u101 (R u65 Z1698 65) 101),(R Z2696 u100 100),Z3789⟩,⟨(R u92 Z1035 92),(R u37 Z1969 37),(R Z2881 u64 64),(R Z3958 u60 60)⟩,⟨Z1222,Z2198,(R Z3209 u122 122),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4083,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1227,(R Z2219 u111 111),(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z378 u16 16),Z1514,(R Z2483 u111 111),Z3579⟩,⟨Z723,(R u36 Z1725 36),(R u37 (R u21 Z2720 21) 37),Z3820⟩,⟨(R u85 Z1061 85),Z1983,(R Z2906 u128 128),Z3983⟩⟩,⟨⟨⟨(R Z61 u10 10),Z4100,(R Z61 u10 10),(R Z61 u10 10)⟩,(R (R Z1309 u10 10) u28 28),Z2329,Z3327⟩,⟨Z491,Z1542,Z2579,Z3652⟩,⟨Z817,Z1809,Z2791,Z3866⟩,⟨(R u85 Z1107 85),(R u36 Z2028 36),(R u121 Z2938 121),Z4008⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4137,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2365,Z3452⟩,⟨(R u79 Z551 79),(R u27 Z1571 27),Z2623,Z3719⟩,⟨(R Z904 u20 20),(R u101 Z1891 101),Z2814,Z3896⟩,⟨Z1154,(R u57 Z2080 57),(R u92 Z3098 92),(R Z4027 u20 20)⟩⟩,⟨⟨⟨Z288,(R Z4156 u60 60),Z288,Z288⟩,(R u85 Z1481 85),Z2390,Z3542⟩,⟨Z671,(R u92 Z1633 92),Z2674,Z3764⟩,⟨Z972,(R u101 Z1935 101),Z2852,(R Z3943 u20 20)⟩,⟨(R Z1203 u20 20),(R (R u106 Z2166 106) u122 122),Z3168,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4087,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1235,(R u106 Z2250 106),(R Z3259 u128 128)⟩,⟨Z403,Z1518,(R Z2487 u128 128),Z3614⟩,⟨(R u79 Z771 79),(R u106 Z1756 106),(R u101 (R u85 Z2746 85) 101),Z3826⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),(R Z2910 u128 128),Z3989⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4125,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1313 u10 10) u58 58),Z2343,Z3334⟩,⟨(R u106 Z503 106),Z1546,(R Z2589 u122 122),Z3658⟩,⟨(R Z829 u76 76),(R Z1814 u100 100),Z2795,Z3875⟩,⟨(R u85 Z1111 85),Z2045,(R u121 Z2942 121),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4141,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1433 92),Z2369,Z3488⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u79 Z1587 79),Z2639,Z3742⟩,⟨Z924,(R u101 Z1898 101),Z2829,Z3903⟩,⟨(R u85 Z1159 85),(R u121 (R u106 Z2100 106) 121),(R u57 Z3111 57),(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨⟨Z300,Z4160,Z300,Z300⟩,(R u85 Z1490 85),(R Z2406 u15 15),Z3551⟩,⟨Z701,(R Z1656 u128 128),Z2680,Z3778⟩,⟨(R Z988 u91 91),(R u101 Z1939 101),Z2856,Z3948⟩,⟨Z1215,Z2170,(R (R Z3181 u58 58) u64 64),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2274 u76 76) u100 100),(R Z3263 u111 111)⟩,⟨(R u65 Z434 65),Z1529,(R u121 Z2516 121),Z3618⟩,⟨(R (R u79 Z775 79) u111 111),(R u36 Z1770 36),Z2766,Z3830⟩,⟨(R u21 Z1078 21),Z2011,(R u57 Z2925 57),Z3998⟩⟩,⟨⟨⟨Z88,Z4129,Z88,Z88⟩,(R u92 Z1317 92),(R Z2350 u42 42),Z3399⟩,⟨Z512,Z1551,Z2594,Z3665⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u36 Z1840 36) u44 44),Z2799,Z3879⟩,⟨(R u21 Z1130 21),Z2052,(R u121 Z3026 121),Z4016⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4148,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u92 (R (R Z1443 u76 76) u91 91) 92),(R u106 Z2373 106),Z3505⟩,⟨(R (R Z644 u5 5) u15 15),(R u79 Z1599 79),Z2644,Z3755⟩,⟨Z930,(R u37 Z1908 37),Z2838,Z3909⟩,⟨(R u85 Z1171 85),(R u106 Z2145 106),(R u121 Z3132 121),Z4036⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4164,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1501,(R (R Z2456 u44 44) u64 64),Z3568⟩,⟨Z707,(R u37 (R u1 Z1677 1) 37),Z2688,Z3784⟩,⟨(R u92 Z1026 92),(R u37 Z1959 37),Z2869,Z3954⟩,⟨Z1219,(R (R Z2194 u44 44) u59 59),(R (R Z3205 u122 122) u128 128),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4096,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1280 121),(R u37 Z2296 37),Z3321⟩,⟨(R u65 Z446 65),Z1536,(R Z2562 u58 58),Z3635⟩,⟨(R u79 Z807 79),Z1782,Z2771,Z3835⟩,⟨(R u21 Z1086 21),(R u36 Z2022 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4002⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4133,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1339 u122 122),Z2358,Z3436⟩,⟨(R u12 Z521 12),(R u27 Z1558 27),(R Z2616 u59 59),Z3680⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u36 Z1844 36) u44 44),Z2806,Z3883⟩,⟨(R u21 Z1141 21),(R Z2059 u100 100),(R u121 Z3037 121),(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z179,Z4152,Z179,Z179⟩,(R u21 Z1452 21),Z2383,Z3522⟩,⟨Z654,(R (R Z1628 u28 28) u64 64),Z2648,Z3760⟩,⟨(R u27 Z956 27),(R u37 Z1913 37),Z2842,Z3916⟩,⟨Z1191,(R u106 Z2156 106),(R u121 Z3144 121),Z4042⟩⟩,⟨⟨Z345,Z1507,Z2472,Z3574⟩,⟨Z719,(R u101 (R u65 Z1703 65) 101),Z2700,Z3791⟩,⟨Z1038,(R u37 Z1970 37),(R Z2883 u64 64),Z3959⟩,⟨Z1223,Z2205,(R (R Z3210 u122 122) u128 128),Z4075⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
