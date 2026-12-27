import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2739529 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109963242962996) (lf 57349) (lf 57349)) (lf 56627600613383) (lf 114912455598217) (lf 1925347)) (node (lf 79790579942186610048679940) (lf 12685025453) (lf 5436465225) (lf 140754200477928)) (node (lf 10268876947) (lf 101716973740181) (lf 14832853147) (lf 3211535)) (node (lf 12819112091) (lf 4161241120) (lf 15504023779) (lf 10939924496))) (node (node (node (lf 873787397950718084) (lf 15302418532) (lf 873787397950718084) (lf 873787397950718084)) (lf 26391030841380) (lf 1695939) (lf 8523735119)) (node (lf 110511187435657) (lf 4228243471) (lf 123709085556881) (lf 16846135485)) (node (lf 10268893331) (lf 4161060886) (lf 1826911) (lf 3162411)) (node (lf 794657) (lf 55530236715013) (lf 128108474179749) (lf 98966247473176))) (node (node (node (lf 13221601413) (lf 15772221512) (lf 13221601413) (lf 13221601413)) (lf 128105521160357) (lf 15906513101) (lf 7382859824)) (node (lf 113811198697607) (lf 3288719401) (lf 14832787653) (lf 69827176415294)) (node (lf 17593863929864) (lf 4501284810151336230938) (lf 15101321431) (lf 3342663)) (node (lf 1368227) (lf 56629748359175) (lf 131407143526599) (lf 548899))) (node (node (node (lf 11208417415) (lf 126459138850916) (lf 11208417415) (lf 11208417415)) (lf 1925293) (lf 7449862223) (lf 2056403)) (node (lf 14161191059) (lf 3959857203) (lf 51682885550102) (lf 3187075)) (node (lf 119859250946194) (lf 103916332548268) (lf 53332622934048) (lf 3342691)) (node (lf 95119098552453) (lf 8486466157489772093634) (lf 136904835899593) (lf 17046683683)))) (node (node (node (node (lf 548871) (lf 126455917625396) (lf 548871) (lf 548871)) (lf 96218610196615) (lf 8560226109437932765320) (lf 7315693613)) (node (lf 92918464454791) (lf 11611185293) (lf 6510223437) (lf 140754200363192)) (node (lf 12147957909) (lf 101716973625493) (lf 16846119067) (lf 3211543)) (node (lf 12819030159) (lf 1597507) (lf 55531981545509) (lf 13087408144))) (node (node (node (lf 2483101701) (lf 1925187) (lf 2483101701) (lf 2483101701)) (lf 97318121824421) (lf 1925339) (lf 140203773452495)) (node (lf 3020038157) (lf 12819243183) (lf 1008921229322190992) (lf 15906611389)) (node (lf 118207768879239) (lf 136901614182553) (lf 69825498701911) (lf 3309867)) (node (lf 6509830161) (lf 125907840344261) (lf 1044961022799544484) (lf 117657945423896))) (node (node (node (lf 1105927) (lf 125358687682646) (lf 1105927) (lf 1105927)) (lf 128105521160329) (lf 13758931085) (lf 1007715)) (node (lf 114908697059465) (lf 3288702993) (lf 14765670596) (lf 9445881521099734106334)) (node (lf 101715631349909) (lf 12819325083) (lf 140202699612375) (lf 3293515)) (node (lf 29140078370853) (lf 98531217785703672605851654) (lf 9076870068535266394310) (lf 13423108168))) (node (node (node (lf 1122313) (lf 139653278580836) (lf 1122313) (lf 1122313)) (lf 1532067) (lf 14966989007) (lf 1728691)) (node (lf 14161240211) (lf 12550840499) (lf 1108007568553951382) (lf 3260675)) (node (lf 4093911061) (lf 516143) (lf 123710025212065) (lf 3211631)) (node (lf 125905424130181) (lf 1646665) (lf 1117020816129425608) (lf 13087604776)))) (node (node (node (node (lf 1204357) (lf 139650057355316) (lf 1204357) (lf 1204357)) (lf 783718705347707014) (lf 630851) (lf 15906676909)) (node (lf 110512261111943) (lf 15906218125) (lf 5436416017) (lf 13946306040904549089338)) (node (lf 1677910035) (lf 828761849185206420) (lf 6510321741) (lf 3178789)) (node (lf 999903581619568782) (lf 811075) (lf 486444291670442020) (lf 126453501706256))) (node (node (node (lf 4630814725) (lf 16644595832) (lf 4630814725) (lf 4630814725)) (lf 97318121824393) (lf 6241787981) (lf 1144045712696983726)) (node (lf 112161729912964) (lf 11745419407) (lf 6107619411) (lf 137454792966332)) (node (lf 18143619768341) (lf 136351858360472) (lf 12913153249393756520526) (lf 3195205)) (node (lf 123705863905425) (lf 13758931077) (lf 61029808136231) (lf 10201423896))) (node (node (node (lf 2617434119) (lf 136353804124246) (lf 2617434119) (lf 2617434119)) (lf 8560118005452542083208) (lf 8707854109071898083468) (lf 811059)) (node (lf 7674638256168252850316) (lf 3288670225) (lf 14765555860) (lf 9445881518900173848766)) (node (lf 828750302635278484) (lf 1548349) (lf 14967038159) (lf 3227987)) (node (lf 55528088969221) (lf 113812943986823) (lf 9076870068535266164902) (lf 15033720928))) (node (node (node (lf 40134925950983) (lf 139653412798566) (lf 40134925950983) (lf 40134925950983)) (lf 3288703013) (lf 16040714439) (lf 16712130775)) (node (lf 29138736029715) (lf 1482805) (lf 1794139) (lf 3350935)) (node (lf 4093812749) (lf 8523341871) (lf 1013431976714698912) (lf 3252619)) (node (lf 8412490009117514285188) (lf 43985364631620) (lf 1117020815994978472) (lf 125355600674856)))) (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 1695949) (lf 1957999)) (node (lf 92919001325701) (lf 7449485359) (lf 114912858284177) (lf 17114816731)) (node (lf 5838675991) (lf 4228177943) (lf 15101305037) (lf 3326245)) (node (lf 2214797329) (lf 1859779) (lf 128108474425541) (lf 139647641436176))) (node (node (node (lf 11074084997) (lf 123158724870216) (lf 11074084997) (lf 11074084997)) (lf 101716705222821) (lf 7315628109) (lf 7449976881)) (node (lf 11745239183) (lf 16040452239) (lf 1794259) (lf 69827243532351)) (node (lf 144128933447761928) (lf 8254890043) (lf 140202833862875) (lf 3162439)) (node (lf 319523) (lf 47834058006599) (lf 60480052314150) (lf 11274616867))) (node (node (node (lf 10134560903) (lf 15033262176) (lf 10134560903) (lf 10134560903)) (lf 10994736881380318609442) (lf 7449747535) (lf 2023651)) (node (lf 1812127763) (lf 97318457409704) (lf 52232641372183) (lf 141304358969569)) (node (lf 1269787) (lf 499765) (lf 1843297) (lf 3277151)) (node (lf 88253503491431971867082756) (lf 127008023109831) (lf 128108608659625) (lf 1925155))) (node (node (node (lf 22541666230281) (lf 17047576702) (lf 22541666230281) (lf 22541666230281)) (lf 7315234853) (lf 16040714383) (lf 2039929)) (node (lf 29138736029701) (lf 29140413874196) (lf 6376087579) (lf 3326217)) (node (lf 414364153214615572) (lf 4228358177) (lf 1153045214430625952) (lf 3277179)) (node (lf 3154452519) (lf 128106595147973) (lf 876643) (lf 136350717116456))))) (node (node (node (node (node (lf 155653) (lf 117659824472116) (lf 155653) (lf 155653)) (lf 6912598055) (lf 128106595131529) (lf 2056427)) (node (lf 79791760533807327459983364) (lf 11879686285) (lf 6510223439) (lf 1153058410315186360)) (node (lf 12147925139) (lf 99517816152213) (lf 16846151899) (lf 3178773)) (node (lf 14966595739) (lf 34088887386144) (lf 8634112179769926238370) (lf 92368640737296))) (node (node (node (lf 1089541) (lf 15435874371) (lf 1089541) (lf 1089541)) (lf 22542538801160) (lf 1794255) (lf 8523735087)) (node (lf 110512261177481) (lf 7449600047) (lf 123709085524113) (lf 17248919773)) (node (lf 118207768879251) (lf 101716973658265) (lf 53332690034775) (lf 3195179)) (node (lf 2214797329) (lf 11953832472922519257092) (lf 130307497435301) (lf 10201096216))) (node (node (node (lf 11074183301) (lf 136352864600136) (lf 11074183301) (lf 11074183301)) (lf 128104447385737) (lf 14027432077) (lf 60480387940400)) (node (lf 13892968591) (lf 401455) (lf 14832787605) (lf 69826371108926)) (node (lf 101715094462613) (lf 12819341499) (lf 140202833862863) (lf 3162443)) (node (lf 1466531) (lf 56630687948871) (lf 127008828350631) (lf 1597475))) (node (node (node (lf 13355901063) (lf 15301697636) (lf 13355901063) (lf 13355901063)) (lf 1433763) (lf 7449731087) (lf 2056371)) (node (lf 10403111059) (lf 3557187603) (lf 122609976533143) (lf 3195139)) (node (lf 2214813717) (lf 1564735) (lf 53332622835744) (lf 3178861)) (node (lf 125905692598437) (lf 7896134315035445444742) (lf 136904835899561) (lf 17046986878)))) (node (node (node (node (lf 548883) (lf 12080472116) (lf 548883) (lf 548883)) (lf 127005338443943) (lf 1044945627757707400) (lf 7315497005)) (node (lf 110510650499207) (lf 15906218149) (lf 53331750395921) (lf 2056315)) (node (lf 12147925125) (lf 103915996881045) (lf 9224371956933029675162) (lf 3227927)) (node (lf 855771900466610318) (lf 565315) (lf 59930162274341) (lf 109960827043856))) (node (node (node (lf 4630585349) (lf 1597547) (lf 4630585349) (lf 4630585349)) (lf 101716168335525) (lf 1053962173398220994) (lf 140203773452463)) (node (lf 9887797121270329483268) (lf 11879702671) (lf 1008921229322158224) (lf 140754267504860)) (node (lf 14429642899) (lf 101716906541208) (lf 69825498701903) (lf 3326251)) (node (lf 10805780625) (lf 15369576645) (lf 1062975421309026468) (lf 123155503644696))) (node (node (node (lf 1543577607) (lf 126458199326806) (lf 1543577607) (lf 1543577607)) (lf 6789194545579406164104) (lf 15906611405) (lf 1007699)) (node (lf 6493974569610265067656) (lf 401453) (lf 14765670548) (lf 9445881521099734106302)) (node (lf 101715094446217) (lf 12550824091) (lf 14967070935) (lf 3342667)) (node (lf 55528357437477) (lf 98531217821735768159698950) (lf 9076870068535266394278) (lf 14362001443))) (node (node (node (lf 22541129293831) (lf 15435915366) (lf 22541129293831) (lf 22541129293831)) (lf 1925307) (lf 16040730831) (lf 1126035161941164210)) (node (lf 7748434236364146507923) (lf 12148170899) (lf 1108003719927611542) (lf 3293443)) (node (lf 6241394709) (lf 1040447) (lf 141302345490593) (lf 3260783)) (node (lf 125906229502117) (lf 40136939708425) (lf 1117020816129425576) (lf 109962437656616)))) (node (node (node (node (lf 1335429) (lf 13422362691) (lf 1335429) (lf 1335429)) (lf 1035923583082487970) (lf 745551) (lf 130307497500845)) (node (lf 84122371432581) (lf 1433647) (lf 6510223377) (lf 2089211)) (node (lf 47830433718291) (lf 846776247694688404) (lf 15101305051) (lf 3195173)) (node (lf 999903581619536014) (lf 1614019) (lf 55531914428452) (lf 9664552976))) (node (node (node (lf 2508919334607006007301) (lf 17046683715) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 128104984289447) (lf 7315529805) (lf 1076488969238724782)) (node (lf 1216014781417381894) (lf 16040452263) (lf 5839151123) (lf 140753327849660)) (node (lf 13745439023113) (lf 1531963) (lf 12913288357932669026382) (lf 3227973)) (node (lf 123156108083344) (lf 15369543813) (lf 60480052543558) (lf 15771828248))) (node (node (node (lf 4764917767) (lf 139652339056726) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034123400) (lf 1695823) (lf 679987)) (node (lf 7674638256168252850312) (lf 401425) (lf 1761367) (lf 9408965512754617893054)) (node (lf 828746454143238280) (lf 4094124085) (lf 17114587351) (lf 3277139)) (node (lf 29140078338053) (lf 127008023060679) (lf 9076870067985174806694) (lf 15302156388))) (node (node (node (lf 22541666164741) (lf 16643981419) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 13893165199) (lf 17114783975)) (node (lf 3556941843) (lf 33538661720085) (lf 6376104027) (lf 3178761)) (node (lf 6241624085) (lf 17114325179) (lf 1153045214564941984) (lf 3162491)) (node (lf 8412526037914533249156) (lf 40136872591368) (lf 1925227) (lf 126455112319016)))) (node (node (node (node (lf 1597575) (lf 15033172035) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 1679555) (lf 8523735143)) (node (lf 110511187370117) (lf 4228243495) (lf 123709085573265) (lf 17114816699)) (node (lf 5838659603) (lf 4161159206) (lf 1843421) (lf 3211559)) (node (lf 270361) (lf 1613893) (lf 125909316706469) (lf 10200834072))) (node (node (node (lf 13221568645) (lf 125357748158536) (lf 13221568645) (lf 13221568645)) (lf 97318121808009) (lf 3984911095072614285324) (lf 7449747505)) (node (lf 13892722831) (lf 8781505959783715618958) (lf 1728659) (lf 69826438225983)) (node (lf 17593863946260) (lf 4228341811) (lf 15101321435) (lf 3211591)) (node (lf 417827) (lf 56630151028807) (lf 128108608643271) (lf 11275624488))) (node (node (node (lf 11208302727) (lf 15772418144) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 6375989319) (lf 2023635)) (node (lf 10134659219) (lf 97318457409680) (lf 51682885648454) (lf 17249018081)) (node (lf 12550627475) (lf 499757) (lf 53332690051153) (lf 3293535)) (node (lf 88255274378863047984037892) (lf 118211393151111) (lf 136904835915977) (lf 1335403))) (node (node (node (lf 40133852274697) (lf 139654620758136) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 8781650092566125265038) (lf 141303956299961)) (node (lf 3556941829) (lf 32988905898004) (lf 4501428942933745877018) (lf 3178765)) (node (lf 414364153214615564) (lf 4228259873) (lf 1859683) (lf 3342715)) (node (lf 56628003282983) (lf 110514274869385) (lf 1007723) (lf 139649252048936))))) (node (node (node (node (node (lf 548869) (lf 123157382692916) (lf 548869) (lf 548869)) (lf 6912532487) (lf 1044949476249747652) (lf 1941613)) (node (lf 79791760605864921497911300) (lf 15906250925) (lf 53331750395977) (lf 140754200477880)) (node (lf 99516071190661) (lf 103916265447589) (lf 14967070875) (lf 3277077)) (node (lf 12819112087) (lf 4161142816) (lf 1876069) (lf 98965710602256))) (node (node (node (lf 872488965) (lf 15436636262) (lf 872488965) (lf 872488965)) (lf 26391030841352) (lf 1925327) (lf 69826438291503)) (node (lf 110512261243017) (lf 4058562945784431820814) (lf 1008921229322191048) (lf 17248919741)) (node (lf 10268893319) (lf 136901614280873) (lf 69825498701915) (lf 3244331)) (node (lf 53328528744465) (lf 11953940561512599404548) (lf 1062977070778040516) (lf 13087473688))) (node (node (node (lf 13221666949) (lf 139651399532616) (lf 13221666949) (lf 13221666949)) (lf 101716705222793) (lf 14832738501) (lf 7382630448)) (node (lf 927837190414786694) (lf 3288703017) (lf 14161584277) (lf 141304358887647)) (node (lf 88520954929289) (lf 12685107355) (lf 15101321423) (lf 3195211)) (node (lf 1859747) (lf 56630687883271) (lf 131407143297191) (lf 1335363))) (node (node (node (lf 13356032135) (lf 15772450916) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 4058707078566841466894) (lf 1859795)) (node (lf 12013723795) (lf 483379) (lf 1108007568553951430) (lf 3227907)) (node (lf 4093911067) (lf 516155) (lf 53332488618016) (lf 3309933)) (node (lf 99517145063557) (lf 8486430125394151096454) (lf 128108474212521) (lf 98967321215016)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772057652) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 1044949476249747592) (lf 13429720636300764741676)) (node (lf 92919001325703) (lf 12684992653) (lf 6510223433) (lf 8523833435)) (node (lf 810731505810817156) (lf 846777897163571364) (lf 1810525) (lf 3277079)) (node (lf 999887088542466190) (lf 581699) (lf 59380406698052) (lf 117657408552976))) (node (node (node (lf 2483200005) (lf 1925315) (lf 2483200005) (lf 2483200005)) (lf 92919941079177) (lf 1679437) (lf 131407143362735)) (node (lf 95117487743109) (lf 16040468655) (lf 1008921229187940496) (lf 140754267504828)) (node (lf 14429642887) (lf 136351858458792) (lf 69825364451415) (lf 3350935)) (node (lf 15100813465) (lf 13490495621) (lf 1062977070777794724) (lf 125354526933016))) (node (node (node (lf 2617319431) (lf 14362173526) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034123428) (lf 14832738445) (lf 1007667)) (node (lf 7674566190327676371080) (lf 3288670225) (lf 14094467220) (lf 9445881521099733975230)) (node (lf 6789122479188201341064) (lf 16845856923) (lf 17114587355) (lf 3178833)) (node (lf 29139809902597) (lf 118211393167559) (lf 8781695141208057757862) (lf 14362632278))) (node (node (node (lf 22541666164743) (lf 15772467302) (lf 22541666164743) (lf 22541666164743)) (lf 1053944579064430754) (lf 14027448463) (lf 17114800375)) (node (lf 1220629) (lf 12550824083) (lf 1108007568553853078) (lf 3318163)) (node (lf 4093911053) (lf 8523341871) (lf 141302345474257) (lf 3285391)) (node (lf 125906229436549) (lf 44535120453641) (lf 1049465172316979368) (lf 117659019165736)))) (node (node (node (node (lf 1597573) (lf 13423370312) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 745539) (lf 15906480301)) (node (lf 92918464454789) (lf 3288719399) (lf 101553310987325458780586000) (lf 2056411)) (node (lf 1677910023) (lf 846777897163456660) (lf 15101305051) (lf 3227941)) (node (lf 999903581216882830) (lf 1630403) (lf 59380406452260) (lf 15771762704))) (node (node (node (lf 9463472261) (lf 17047249022) (lf 9463472261) (lf 9463472261)) (lf 101716168335497) (lf 6241755205) (lf 1144045712696787118)) (node (lf 9731956871) (lf 12819226767) (lf 12470404365078690807826) (lf 2089087)) (node (lf 18143619751945) (lf 4228358203) (lf 12913288357382577635406) (lf 3293509)) (node (lf 1335331) (lf 8412634141899923931268) (lf 60480052543526) (lf 136349643374616))) (node (node (node (lf 4765048839) (lf 125359358771296) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034107016) (lf 5436465223) (lf 67076786634802)) (node (lf 7674638256168252833928) (lf 97318524493969) (lf 52232641470535) (lf 17249067257)) (node (lf 828750302635278472) (lf 499771) (lf 17114587343) (lf 3211615)) (node (lf 55528894341157) (lf 118210990497927) (lf 136904835916005) (lf 15435874339))) (node (node (node (lf 40133852209157) (lf 16644923512) (lf 40133852209157) (lf 40133852209157)) (lf 7315267629) (lf 16040845519) (lf 17114783959)) (node (lf 1677893637) (lf 32988906012708) (lf 6376087635) (lf 3211529)) (node (lf 270233571573268492) (lf 17114325167) (lf 9445746397716005126304) (lf 3187075)) (node (lf 8412526040113556504708) (lf 43985364631560) (lf 893035) (lf 11275165736)))) (node (node (node (node (lf 1335443) (lf 15033983072) (lf 1335443) (lf 1335443)) (lf 22542605918217) (lf 1794253) (lf 7449927759)) (node (lf 110512261111941) (lf 3154436111) (lf 123709085556937) (lf 17249034477)) (node (lf 5838659591) (lf 4161159190) (lf 15101305037) (lf 3227943)) (node (lf 6509830169) (lf 55530505183301) (lf 130307766132933) (lf 10939990040))) (node (node (node (lf 10000375941) (lf 126457259802696) (lf 10000375941) (lf 10000375941)) (lf 128104984289445) (lf 14027432133) (lf 7315529777)) (node (lf 11745222791) (lf 1450033) (lf 14698602707) (lf 69827176546398)) (node (lf 13745371906056) (lf 4228341787) (lf 123710025162959) (lf 3227975)) (node (lf 811043) (lf 56630687899719) (lf 131407277777095) (lf 12080021539))) (node (node (node (lf 13355786375) (lf 136354475212896) (lf 13355786375) (lf 13355786375)) (lf 1417379) (lf 7449731143) (lf 2023603)) (node (lf 10403094675) (lf 1466419) (lf 51682885648406) (lf 141304291852512)) (node (lf 14698111123) (lf 12685107381) (lf 53332689952801) (lf 3318163)) (node (lf 88255274414894044026257412) (lf 127007486173319) (lf 136904835915945) (lf 1925283))) (node (node (lf 40134926016521) (lf 7315234829) (lf 1712209) (lf 136905775456441)) (node (lf 10182836929063844724740) (lf 103916265447603) (lf 14967087323) (lf 3293453)) (node (lf 414364153214566412) (lf 4094042145) (lf 6913040483) (lf 83572547584016)) (node (lf 2751782919) (lf 114912455614601) (lf 1941739) (lf 12080144436))))) (node (node (node (node (node (lf 155655) (lf 125356405981236) (lf 155655) (lf 155655)) (lf 88859811084653856798556166) (lf 936859236700815496) (lf 7315693645)) (node (lf 84122371432583) (lf 12684992677) (lf 5436448841) (lf 136905708339384)) (node (lf 10268876933) (lf 103916265447573) (lf 14698569883) (lf 3293461)) (node (lf 14966595727) (lf 4026925088) (lf 59930162520101) (lf 9664225296))) (node (node (node (lf 1409359877) (lf 876611) (lf 1409359877) (lf 1409359877)) (lf 26391030824968) (lf 1794243) (lf 110621361574202983892762670)) (node (lf 7379454313395251101828) (lf 11879702695) (lf 941365585509941392) (lf 17248788669)) (node (lf 14429659287) (lf 136901614280857) (lf 53332690001999) (lf 3260715)) (node (lf 6509830169) (lf 13758963909) (lf 1062977070778040484) (lf 109961363914776))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (lf 128105521225897) (lf 15906480325) (lf 7248412720)) (node (lf 44532435656713) (lf 3288703017) (lf 14832672917) (lf 141304358887615)) (node (lf 101715094462601) (lf 12819325107) (lf 17114603743) (lf 3244363)) (node (lf 1351717) (lf 98530627489893313900199942) (lf 135805189808295) (lf 1597603))) (node (node (node (lf 7305658333200028598407) (lf 136354743648356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925295) (lf 14027448519) (lf 1859763)) (node (lf 12013756563) (lf 417811) (lf 999917328870719638) (lf 3252619)) (node (lf 2214764557) (lf 8523341883) (lf 141302345490653) (lf 3342701)) (node (lf 125906229469349) (lf 8486466157489704943750) (lf 136904835670185) (lf 11274838056)))) (node (node (node (node (lf 1106053) (lf 136351522422836) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 1044949476249731208) (lf 15906676941)) (node (lf 110511187370119) (lf 15906349229) (lf 53331750363153) (lf 8523833403)) (node (lf 1237015) (lf 846777897163571348) (lf 6510321755) (lf 3293463)) (node (lf 999903581619568790) (lf 680003) (lf 59380406698020) (lf 123154966773776))) (node (node (node (lf 4630683653) (lf 16643981379) (lf 4630683653) (lf 4630683653)) (lf 101716705222823) (lf 5436448837) (lf 140203773255855)) (node (lf 112711552868493) (lf 12819226791) (lf 1728595) (lf 140754267373756)) (node (lf 1253401) (lf 136351858458776) (lf 69825364418639) (lf 3178821)) (node (lf 15100813457) (lf 15369609413) (lf 1892455) (lf 126454038577176))) (node (node (node (lf 4764803079) (lf 15772336214) (lf 4764803079) (lf 4764803079)) (lf 8560081976655523119240) (lf 15906480269) (lf 811091)) (node (lf 7674638247921714299016) (lf 401449) (lf 120960373522580) (lf 9445881521099197104318)) (node (lf 720660063086346376) (lf 9224227824150620029082) (lf 140202699579599) (lf 3211601)) (node (lf 55528894308389) (lf 127007486189767) (lf 9076843046387410583718) (lf 15033172003))) (node (node (node (lf 40133852209159) (lf 136354877866086) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 14966972615) (lf 16712130791)) (node (lf 1677893651) (lf 837768498751226002) (lf 9076798001593970114710) (lf 3326211)) (node (lf 6241624097) (lf 8523341883) (lf 1153045214564942032) (lf 3342703)) (node (lf 6641602578041397330052) (lf 44535120437257) (lf 1117020816129196200) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 1035923583015338118) (lf 12175328519692063703106) (lf 1067481769849749676)) (node (lf 110510650499205) (lf 4228259887) (lf 123709085573321) (lf 2056379)) (node (lf 47830433718279) (lf 4228276247) (lf 1810651) (lf 3309861)) (node (lf 1318945) (lf 1728707) (lf 130307766132963) (lf 136349106503696))) (node (node (node (lf 10000343173) (lf 117661166649416) (lf 10000343173) (lf 10000343173)) (lf 128105521160359) (lf 7315497029) (lf 7449976913)) (node (lf 113809185431687) (lf 16040583343) (lf 1761491) (lf 69827243663455)) (node (lf 144128933447761928) (lf 4094124083) (lf 123710025195735) (lf 3342661)) (node (lf 303139) (lf 1630279) (lf 56631426072614) (lf 139648178307096))) (node (node (node (lf 9597689991) (lf 126458870415456) (lf 9597689991) (lf 9597689991)) (lf 385069) (lf 6376005711) (lf 2056439)) (node (lf 1543675923) (lf 97318390276241) (lf 52232641470487) (lf 17249067233)) (node (lf 828750302635262088) (lf 4094074925) (lf 9371954918371161194702) (lf 3244383)) (node (lf 55528894275589) (lf 127007083520135) (lf 128108608659657) (lf 15436374118))) (node (node (node (lf 40134925950981) (lf 17046683755) (lf 40134925950981) (lf 40134925950981)) (lf 4094009381) (lf 14966972559) (lf 16577781975)) (node (lf 3556974613) (lf 32988906012692) (lf 8255168603) (lf 3293449)) (node (lf 414348759649124364) (lf 139650796044462) (lf 1153045214564843680) (lf 3219847)) (node (lf 1368103) (lf 43985364615176) (lf 909419) (lf 15771959336)))) (node (node (node (node (lf 1597587) (lf 15301640259) (lf 1597587) (lf 1597587)) (lf 26940786647049) (lf 1925325) (lf 7449927727)) (node (lf 92919001391241) (lf 7449468967) (lf 114912724066449) (lf 17249034461)) (node (lf 10256777027746147745798) (lf 3355754518) (lf 1810637) (lf 3309863)) (node (lf 270353) (lf 42336097181701) (lf 130307766132901) (lf 92369177608216))) (node (node (node (lf 11074117765) (lf 13422649416) (lf 11074117765) (lf 11074117765)) (lf 101716168319113) (lf 14832771277) (lf 7382859856)) (node (lf 13892706439) (lf 3288719401) (lf 14430134419) (lf 69827176546366)) (node (lf 17593863946248) (lf 8254906427) (lf 140202833862871) (lf 3293511)) (node (lf 1351843) (lf 47833655336967) (lf 128108608413863) (lf 12080930868))) (node (node (node (lf 13355835527) (lf 139653010145376) (lf 13355835527) (lf 13355835527)) (lf 1532077) (lf 5302181903) (lf 2056419)) (node (lf 12013707411) (lf 434227) (lf 47834259308566) (lf 3162371)) (node (lf 14698373275) (lf 12685058221) (lf 53332622934096) (lf 3309923)) (node (lf 99517413531813) (lf 127008023044231) (lf 128108608430249) (lf 16644333688))) (node (node (lf 40134926082057) (lf 11879686309) (lf 53331750412361) (lf 141303956185273)) (node (lf 99516071190675) (lf 101716973740197) (lf 16846135515) (lf 3326221)) (node (lf 10805797007) (lf 4161241136) (lf 106993846205060452603936802) (lf 9663963152)) (node (lf 6912548903) (lf 128107132035269) (lf 1958123) (lf 13087703092))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x136a348c5fb0d21 0x192c360487d877a 0x64c031847a90ff 0x220615482ad0a8a) (w 0x220e047809b0041 0x221633a854f09c9 0x32443c3bd09c1 0xc6a444c06d00e6)) (q (w 0x76c12c837103f2 0x1b8437387110e4a 0x222e00686df0dca 0x223632e86670b95) (w 0x185a447c61b0d7d 0x111c18981e703be 0x1b22448c669098a 0x4fa449c65b0cc2))) (q (q (w 0x193418e489580f6 0x151429d842a912f 0x226e32984dc9133 0x227635586610995) (w 0x1aaa44fc2df0639 0x19d427448a18d26 0xc3a452c1271147 0x8211fc313047e)) (q (w 0x13b2453c121024a 0xf34273c4e70cb6 0xeb426648a98a7a 0x3dc17b48ab8216) (w 0x22be36a88a0915b 0x552458c80f1022 0x15f42d948b3835a 0x22de08484ca916b)))) (q (q (q (w 0x1aba45cc7770e89 0xc9c3fc48bb8d26 0x6b40a748bd8646 0x1a4c1af86ae917f) (w 0xdd413648c18dae 0x231636a86809187 0x2174463c66f0bb6 0x232642b885f1072)) (q (w 0x232e25b85531145 0x1a22466c8031022 0x17843da48cf8bce 0x1692468c7a70f5a) (w 0xf4c27548d38bca 0x235e2a084e891ab 0x136c46cc64b0d79 0x23761d384c891b7))) (q (q (w 0x22f43f28329101d 0x237e34986ac917b 0x19d42a983d509d9 0x79c432826c89db) (w 0x139a470c1bf03be 0xdac36048e387aa 0x239e19288ce91cb 0x22ea474c20d00cd)) (q (w 0x197418748eb8dae 0x1c26384811e91db 0xa76150829d0635 0x1ac2150c2df05f1) (w 0x214a477c50d0c0a 0x1f92478c66d0ce2 0x42440048f38212 0x23de084880e91eb))))) (q (q (q (q (w 0x2042376c6ed0e1d 0x1d743a4470f8212 0x23e612c84170e52 0xc3a47dc6710d09) (w 0x8247ec10305d6 0x118c46d48ff8206 0x179c343445f88be 0x236e1ea802088c7)) (q (w 0x1cae12c86f10e55 0x136a480c4b70995 0x19442c9490390fe 0x241e1b18384920b) (w 0x1c2a452c5531149 0x10f4206470b8ee2 0x20c401049098816 0xf5427548318fbe))) (q (q (w 0x243629485629217 0x243e1898669099d 0x244633686d50d05 0x1aba46dc39511b5) (w 0x70412849138ad6 0x18143594915837e 0x24662a38192922f 0x1b0248dc54109cd)) (q (w 0x1a54285491d8d1a 0x1ca63948258923f 0x23aa490c66d0d09 0x151c2bb49238a36) (w 0x186c3614925835a 0x177c1068252924f 0x13f4222842a9253 0x1f3440c88a69257)))) (q (q (q (w 0xf3c41b48a7824e 0xb7418f492d87b2 0x24c61ac82f6925f 0x154c422493385be) (w 0x24de0e782fa926b 0xbda47fc10b11fd 0x3dc499493985be 0xe9c28f84d09277)) (q (w 0x19aa49ec4b90856 0x8421582eb09fe 0x133426583ad074e 0x134227fc8ff127a) (w 0x220c1d3840f087e 0x220e25c84bb0856 0xe9c49ec5170855 0xe5444184cd0996))) (q (q (w 0x41c08080209107 0x220e1ca8883127f 0xe124a0c0a1029d 0x25161b58943859e) (w 0x252636a894790a6 0x103a4a5c197070d 0x64a4a6c47d00d2 0x6a43c680d3028e)) (q (w 0x12dc274494f832e 0x133449584ca92a3 0x24ae25b84e9127e 0x132c177869f0cd5) (w 0x12dc49581430246 0x84413282670287 0x24fe1b583849257 0x1eda4a9c36b0635)))))) (q (q (q (q (q (w 0x1e8416f89530daa 0x1a1c0fb879f064a 0x73c17a49558cde 0x19ac34f84ca92af) (w 0x7041e7888292b3 0xe1a441c5bf00ca 0x16a24adc2d30352 0x70427f495d8756)) (q (w 0x257e1b1831a89ff 0x158a4b0c52909b5 0x25962948963891a 0x86419549678342) (w 0x19bc340868712aa 0x71c11049558b7e 0x25ae1cd83f092d3 0x24fa4b6c4af12c1))) (q (q (w 0x1934472496f8342 0x14a44b9c95312e3 0x25de167896e92eb 0xc943cf88c50f6e) (w 0x16fc337868712aa 0x25e61ac838692ab 0x1b224bdc2df0635 0x1dc4372497d8d26)) (q (w 0x9b24bfc00d0e4a 0x73c110498186be 0x261630286469307 0xfc24c0c35d1301) (w 0x5840ca4987876e 0x262e0fb831e9313 0x191a4c6c2df05e9 0x65c069498f859e)))) (q (q (q (w 0x264e174826c9323 0x164a4cac60f0b49 0xd241bb4997839e 0x1bba4ccc193031a) (w 0xdac4bd46ef8de2 0x266e34a866a8de3 0x1a024cec48d0ac9 0x9b24cfc66f0b7e)) (q (w 0xb3c11249a18d36 0xfd24d2c07f1347 0xfd24d3c07f091a 0x46427049a980fe) (w 0x26b616f831e9357 0x5024d7c5291355 0x19bc34049b181ee 0x26d6087813e9367))) (q (q (w 0x15924dbc4930ac5 0x1b9400649b988fa 0x69c4a249bb8dce 0x4fa4dfc7eb137b) (w 0x1fc1f949c180f2 0x2716087813a9387 0x824e3c2bd0709 0x82c13649c985d6)) (q (w 0x25fe4bf82589397 0xfc24e6c48f0ac9 0x1c9412c49cf891a 0x2746328831a8e4b) (w 0x105a4e9c3630da5 0x7944e447478e8e 0x21a24e4c315061e 0xb3c4c149d58daa))))) (q (q (q (q (w 0x2766143830e93af 0x1e0a4edc1a70ac5 0x22224eec07f00f6 0x169a372c6e70dca) (w 0x193436046e78c22 0x324efc9531113 0x158236fc6e10dbe 0x46426f46e1833a)) (q (w 0x268630189a093c3 0x15824f1c54d0da5 0x45409f49e58a42 0x27a6076813a93cf) (w 0xc824f5c6930d95 0x3e40a049ed86c6 0x27c603a814093df 0x14a40fb86f11005))) (q (q (w 0xbbc135842a93e7 0x1114072851713eb 0x39626689590996 0x147c28b89f50cd5) (w 0x8402284c90d3e 0x12dc27480e501b6 0x704337839507b2 0x27cc072c5c300ca)) (q (w 0x269441b49f38a42 0x69c4b149f58fda 0x27e631d856293ef 0x267c0fb89f312e5) (w 0xf4c4fb884493e7 0x27de1db89ab10a6 0x3944298119063d 0x7dc16f89f70a42)))) (q (q (q (w 0x267c4f986d51022 0x26044e440e592aa 0x27260e0820b064a 0x211427fc3cf09fd) (w 0x21e44e487fb134a 0x1b542e181f70cde 0xe540e0806511fe 0x19bc1ca84fe934b)) (q (w 0x24f227fc5c300ca 0x12dc26684cb088a 0x1b8249ec39507c6 0x8644fa85290a1a) (w 0x27244b684ca9393 0xe540e0806511fe 0xedc0fb821913ea 0x23fc27f893d07b2))) (q (q (w 0x26941ca81c100ca 0x25b64aa899f01ca 0x8644b682670421 0x27d24b6c0650382) (w 0x24f424683d9121a 0x1fdc0d384ff0fd6 0x70403288ff03ee 0xc9434344ff872a)) (q (w 0x3944d2896d09fe 0x25542df866f133e 0x137c329831e81cb 0x243608c83b709ff) (w 0x16a249ec11909fd 0x194c26f49558766 0x269603f813e92db 0x273a4e4c64d12a5))))))) (q (q (q (q (q (q (w 0xb4c1c349f38736 0x27de294855e93eb 0x4ea4fdc50d0ac9 0x14a42b049fd81ee) (w 0x27964f286d293ff 0xe1a500c3b309a1 0x1fc0a04a03859e 0x1fb429487fa940b)) (q (w 0x28261b986d2940f 0x50a505c19d1339 0x20444ba880307b2 0x203410886d504ca) (w 0x1a1c34083270652 0xe5433781c103ee 0x3942e185bf00ca 0x283604980cc8287))) (q (q (w 0x1a1c34083291255 0xe5433781c107b2 0x3942e185bf00ca 0x1fb20a1c14305e2) (w 0xca434345c392ea 0x3942df866f1257 0x28460d580d2941f 0x1a1c340894f1291)) (q (w 0x119c237866f12ea 0x170c15382af08e6 0x7040fb8a0f0422 0x50c1f180e50b7e) (w 0x1e62157c065072a 0x268c034807d1422 0x283c10887fb054e 0x7040fb86d5108a)))) (q (q (q (w 0xf8c239846701ca 0xabc3408065072a 0x50e2df866f0286 0xca410882671105) (w 0x19bc0e081430d0e 0x39607285bf00ca 0x6320a1c3290d11 0x27c3fd42af81ba)) (q (w 0x213a2dfc1570f32 0xd2c33545c392a2 0xb341c3434d869a 0x252608784de9107) (w 0x22e620b88b90ea9 0x1a6c504494f8a6a 0x283e05281569413 0x15c2508c3270d0d))) (q (q (w 0x1fc1124a138a82 0x39436d885e942b 0xe6c2684a17933e 0x286e23385709433) (w 0x285a50ec6050c81 0xe1a4cfc99f0daa 0x12dc2664a178336 0x28860cb8380943f)) (q (w 0xbe4511c6510b1d 0x137c32785b2944b 0x28a605c80d2944f 0x173a515c61b0d79) (w 0x28b633785d50b02 0x1392517c62b04d9 0x14dc2724a318a7a 0x12fc2754a33897a))))) (q (q (q (q (w 0x28de25b84ea946b 0x1b3251cc4b902c1 0xe6c2d54a3b8a8e 0x28fe2be85b4947b) (w 0x1a1a398c7770e61 0x11c431a4a418bc2 0x291632785b69487 0x1a1a47fc39511fd)) (q (w 0x7fc2dc4a478bb6 0x552525c61b1493 0x186c51f4a4d80b6 0x55c01c8310949f) (w 0x19242d94a51820a 0x2956084831094a7 0x295e28e849d0af1 0x226252cc6050d59))) (q (q (w 0x16aa44cc7ff101a 0xedc2e94a5b8616 0x297e28684d094bb 0x1a1a530c03b09a1) (w 0xc3a531c66f0baa 0x12441fb4a658212 0x291426f4a6780fa 0x29ae28d86b294d3)) (q (w 0xc52536c39b0b25 0x173a537c0370072 0x4242664a7180ba 0x29d6333830c94e7) (w 0xc4253bc39b07ed 0x19dc2e94a798cce 0x29f625b8a7294f7 0x139a377c6ef0019)))) (q (q (q (w 0xb443cc4a7f8a6e 0x2a0e1de85b89503 0x1912542c0b90325 0x2a262488a878c36) (w 0x228a4ecc9d90621 0x186c3204a8b8a7e 0x2a3e2488646951b 0xef4548c57d0b6d)) (q (w 0x2a5613f82d89527 0x1df254bc0bb08f5 0x146c2654a998922 0x27642d186169537) (w 0x227433484470622 0x42428d88b709a2 0x2a742fe889c953b 0x1b3254ec1090a36))) (q (q (w 0x26864d0826d06e6 0x1b3e36786570da1 0x6fc01f828903e1 0x84e0e082128513) (w 0xf9a177c1c305dd 0x17fc31943e7872a 0x18c62ff86308c67 0xf921f0c39507c1)) (q (w 0xe642c143e5872a 0xf8e1ca83e28b07 0x8421dac3930769 0x70410b42118382) (w 0x8560e08214842f 0x185a31ac5ff0c69 0x6fc0f846178bfa 0x7be0df81ee83e3)))))) (q (q (q (q (q (w 0x7d20f9c1bf03e5 0x19c434041f5837e 0x2a7e33886868da3 0x1832521c5ff1485) (w 0x6e4103460d8bea 0x12d61c784b4840f 0xf1a1d2c38b0749 0xe341e543c7871a)) (q (w 0xf261c683c88797 0xe8a0ecc1b703b1 0x17dc31343a38716 0x15fe2fc857e8c4f) (w 0x7720edc1b703b5 0x4b427641dd836e 0x24a6048892889db 0x2242523c66f148d))) (q (q (w 0x14bc22f48918bfa 0xaae155888088bf 0x32440c1b71115 0x1b8c00646eb8dd6) (w 0x36374800c8dc7 0x962374c72104b1 0x1c9c12c47218e46 0x1c8e3a1841684b3)) (q (w 0x105a393c745082d 0x1d2c20b47438e92 0x1d163a884b4882f 0x15fa25ac7530969) (w 0x1d7c2bf47498ec2 0x1d2e3bc86908aff 0x1a423a8c77b0d21 0x1dd439c46918ee6)))) (q (q (q (w 0x1ba63ba86e88e73 0x1a42391c7750e45 0x1ddc38946918eea 0x1b8e3bb86e28e27) (w 0x1c9a390c7770e41 0x1dc438a47278eee 0x1c763b8871c8e2b 0x1cf2399c7710e65)) (q (w 0x1dc43a2473d8ee2 0x1d4e3b6876a8e8b 0x962006c76d0019 0x1d7437b42598eda) (w 0x1bf63ae86fc8def 0x1cd2383c75d0e0d 0x1d7439f47358eba 0x1d6e3ae875a8e7f))) (q (q (w 0x1d0a375c75d0dd5 0x1cb438c47438eba 0x1be639686f88e33 0x8237fc72d0dfd) (w 0x1084010472d905a 0xe5e1cb80208843 0x821c9c3930041 0x20ac010475d8f86)) (q (w 0xe261c480208ebf 0x821cac3950041 0x106c01043998732 0x109e21380208837) (w 0x823b0c7e90041 0x2054010476b9042 0x1dc641a80208edb 0x823b9c8190041))))) (q (q (q (q (w 0x1e940104775904a 0x1de640e80208eef 0x823bdc7ff0041 0x7c21540218f12) (w 0x1e263e3842a803f 0x10aa00ac0150855 0x1f743c4401b8036 0x1cb63ee872c8857)) (q (w 0x1d722c1c1c50b05 0x1f6c3af475d836a 0xe263e283888ebf 0x1d221ccc1c50731) (w 0x6f42bf4749837a 0x1d863dd87608aff 0x1db23b5c7d30ed5 0x1f8c3b8476d8f92))) (q (q (w 0x1dce3e687728ee3 0x1dda3bac7d70ee9 0x1f443bc47778f3a 0x1dee3df877a8ef3) (w 0x2892010c7810041 0x241417a4781839e 0xeb41cb4789839e 0x146c26584d10976)) (q (w 0xb8c170897e8f4b 0xbec17b81cd0f87 0x276401c81f08f8f 0x7c41840398622) (w 0x1fa643a80150036 0x1aba3ffca2305e9 0x206630b8815851e 0x132c26884470cc2)))) (q (q (q (w 0x7d240ec51b113a 0x177c494825104fe 0xe6c2664821841a 0x41c3b04825895e) (w 0x10dc47c482b8202 0x163c2c985f504ea 0x20041de8808905b 0x12cc1df89ba906b)) (q (w 0x202243ac4dd09c2 0xb4c1c2488b8c36 0x28960f28310920b 0xe4a40cc8190d55) (w 0x2a8626888b70976 0x2a8e26484471031 0x2a9628d88a10d26 0x2a9e1688079044d))) (q (q (w 0x13aa554c39b099d 0x11f406a4aab821e 0x2abe1a88386955b 0x2ac615482b50195) (w 0xfda559c0430619 0xa2c30b4ab5891a 0x1abc186844b156f 0x2ae632b865d0d5a)) (q (w 0x2aee0fd820112fd 0x7c255ec6930d99 0xc3418780430516 0x2afe35986af0cc6) (w 0x16d2560c1111375 0x2b0e2be861b03fe 0x105a48ec5251239 0x13ea562c4830912)))))))) (q (q (q (q (q (q (q (w 0x198c35844fb8d1a 0x2b2607a8140958f 0x191a565c1ff147d 0x892477c56511de) (w 0x1b22566c13f0632 0x1902567c6190a42 0x882568c5f50bee 0x3aa569c1b9036e)) (q (w 0x183256ac4bf0256 0xc723b2c7430eca 0x2b660888ad785ce 0x2af256dc5250ac1) (w 0x2af256ec6750aa6 0x181446f4adf8cea 0xe4440f88330b1a 0x162432a4ae18716))) (q (q (w 0x2b8e329831c8b13 0x342572c6970d5d 0x143c56d4ae78176 0x2ba622480b095b7) (w 0xc4c575c0470769 0x14843604aed888e 0x4ea577c4e90d16 0x1c92578c11101de)) (q (w 0xd941b48acd0dca 0x2b4c1c3835b070a 0x7fc2db46e595e2 0x1b92578c57d159b) (w 0xe22579cad1034e 0x13b457ac1030216 0xdac1988833062a 0x204c2c981c7070a)))) (q (q (q (w 0xe2c1c8881f134e 0x8640978af3071a 0x205c57944ed834e 0x2bde1e8840695e7) (w 0x1aba276c4ed15e5 0xf344424af38896 0x2bee28f88dc95f3 0x139406e810b11b5)) (q (w 0x145c2a4850b0996 0x1f7c57c8afb0fd2 0x236e33a8693096e 0x1fa257ec10b0995) (w 0x1baa57fc5510a96 0x186c2d94b0181de 0x191a582c57d1607 0x2aba2c5c2270b16))) (q (q (w 0xc6a276c4ed034e 0x7f418f4b078c9a 0x5400d87709613 0x181431f4b0b90f2) (w 0x17d42fb863e961b 0x2c46230863e961f 0x2aa560c1151581 0x5e60bc817b01ea)) (q (w 0x238a276c2cf09d9 0x4b448548e3825a 0x2c4e17286549217 0x1b4a58ac55109cd) (w 0x4b44184b178cea 0xa6435f4b198256 0xcc418a4b1b852e 0xa545838b1a963b))))) (q (q (q (q (w 0x1c8c3a64b07852e 0x19dc1e984e48e9b 0xe8c3778736963f 0x163a590c38b005e) (w 0xacc4c04b238bf2 0xc82592c1c10bfe 0x1952593c297052a 0x19dc4a84b298afa)) (q (w 0x2cb60e38b1c9657 0x28fa597c0530b6d 0x163a598c299052a 0x11842d94b338afa) (w 0x1445974b3588b6 0x2cde21783a2965f 0x1d1a59cc57d0b19 0x3bc4dd4b3b88fe))) (q (q (w 0x198c3574b3d8e8e 0x17dc35e4b3f8626 0x1a3c3604b418bf6 0x19442c64b4386ce) (w 0x2d1e279894e968b 0x2b2a5a4c4390b19 0xf4c2e44b4b8c32 0x2d3e2be8b2e969b)) (q (w 0x133a5a8c5530da5 0x2cdc2ca4b53896e 0x2d561a88380966f 0x18143554b5786c6) (w 0x158c22c86bc96b3 0x17d45914b5b8a56 0x2d7602383929647 0x279a5afc48f07ed)))) (q (q (q (w 0x6c3b54b6180da 0x89a5b1c015003e 0x13225b2c1d100e6 0x87418f4b678736) (w 0x2dae0e3822696d3 0x3b45964b6d963a 0x6fc5ae4b2d844e 0x2dbe29084e696bb)) (q (w 0x71c2ca4b71821e 0x2dbe1db8b6e96e7 0x2dd62fa85f90b19 0xe525bbc68f0d7d) (w 0xb143944b79803e 0xdb447c4b7b857e 0x5400d877296fb 0x15545bfc84f003e))) (q (q (w 0x2e0e03f83f69703 0x1b4a5c2c3690709 0x12dc2774b878cbe 0x2e2e1aa83809713) (w 0xc725c6c1f70445 0x1984264497192e2 0x2e462be8592971f 0x1fa25c6c1c71719)) (q (w 0x11742db4b938a3e 0x2e560ff857d1596 0x103258fc4b7163d 0x11141da4b9787a6) (w 0x40c5ccc4cb099a 0xe6c1f94b9b8022 0x12dc4da84e8973b 0x541da4b9f8ce2)))))) (q (q (q (q (q (w 0x132c26684451743 0x14ac29287429747 0x2e1615f8b84974b 0x2e9e29585250e8d) (w 0x1b0a5d4c47f0ac5 0x13cc29a4bab8c32 0x21e400f8b0a975b 0x2ebe2a988329617)) (q (w 0x1b925d8c6d511bd 0x1fc1678813107e 0x24d64df89348dcb 0x24d4372c6e5173d) (w 0x1b9427649358432 0x26fe29085628dcb 0x24d43728b9f891a 0x119c25246e589da))) (q (q (w 0x180c3648878926b 0x70c0df830c9767 0x2ece2ff8bb2976b 0x13ba5dbc6630621) (w 0x173a5dcc10f076e 0x1b925ddc4ef0cca 0xf545bc46e5834e 0x6c1c94b79879a)) (q (w 0x2efe25b88aa977b 0xf345e0c55109c9 0x14141d38b789787 0x3ac266895109d6) (w 0x12dc17581030256 0x22c2064bc5977e 0x25c61b58970978f 0x1484087812b0ee2)))) (q (q (q (w 0x2f2633884e509d6 0xe540e1899b0855 0x18044ac499b8732 0x741758103178a) (w 0x242c5e48afb1336 0x19c425b8bbf1786 0x17241598210978b 0x26fc2724bc98b9e)) (q (w 0x2f3630085829797 0x13325e2c6d51789 0x2f142764bcf8206 0x2acc1874bc58dca) (w 0x2f460ff82209567 0x2ec426685fd1779 0x70c17582fd0602 0x2bec40c866b0a2e))) (q (q (w 0x176c5e686850d26 0x2f3c1ca4bbd8d02 0x2efc25b83d507f2 0x2efc57c8bbc97a7) (w 0x18ca5dec671096e 0x2b7c4be8bd5856e 0x2bce5798bb095bf 0xc825ebc059080d)) (q (w 0x2f145de4bd9821e 0x29625dec6e509da 0x4ac4cd4a5986a2 0x2f0c57d895109ca) (w 0x2aaa4cdc4b71216 0x2c2c215897117a6 0x2f0c4cd85210a96 0x2ef425b8afb177e))))) (q (q (q (q (w 0x1b943388bc50d02 0x86c32046e589da 0xe5a4cdc58f147e 0x4b43b84aab897e) (w 0x2f161cd8b90977b 0x14341c383511175 0x13b436a82cf1416 0x251c3728837034e)) (q (w 0xc4a4a3c6e5034e 0x19b44624bd3898e 0x214a5edc4ed118b 0x69c1678bdb127e) (w 0x241c4f54bdb8dca 0x19b436a8acb0c32 0x2b0c4294bdd859e 0x2f6c2ed884b17ba))) (q (q (w 0x212427681a7128e 0x186c4cd44ed8dca 0x11ac31a46e58afa 0x266e03d8b5e928f) (w 0x11fc1f8845b0ac5 0xda4598838488ff 0xb438a81d89663 0x2f6e38e820696bf)) (q (w 0xfc25eec4470769 0xeec1f84bdf88b6 0x2cd659a856297c3 0xc6a5f1c055078d) (w 0xc7a5f2c3690406 0x1bac5608be7840a 0x16ca5f4c7290e4a 0x2cd422cc45908aa)))) (q (q (q (w 0xe2c1c8858c966b 0xe2c1f8881297d7 0x15242724bed871a 0x2fc613c81d897df) (w 0xf924cfc99f0b95 0xf8a5f9c5bd08e2 0x138e031846f09c6 0x81a5fac3ab03e1)) (q (w 0x168c2674bf7823a 0x34c01a80b097f3 0x41c0ab403581a2 0x125c2bb4bfb8136) (w 0x63415a80c497fb 0x1b6c34242b5831e 0x300636c892097ff 0x2c2601c10102a1))) (q (q (w 0x34c141803d089a 0x4140ab403d819a 0x15a4489444d8136 0xb4c3028a8e8ad3) (w 0x301629084da9227 0x2062603c51b09a1 0x19a45394c098b3a 0x2946528803b1817)) (q (w 0x582606cbf30d91 0x49c46b4c0f868a 0x304630285ac91af 0x1632538c05b14e1) (w 0x24c0ab4c138c0a 0x305e2498646982b 0x159260cc08f072d 0x11bc1f24c1b8926))))))) (q (q (q (q (q (q (w 0x12fc60ec4eb09d2 0x4940aa4c1f8ce2 0x308e04381ab1843 0x309630e83bb0b65) (w 0x7c2613c52111c5 0x55a614c0470b42 0x2fd2615c15100b2 0x11f42044bf5875a)) (q (w 0xc444ec81f0985b 0x30be30886b083e3 0x172a522ca4510f9 0x1692072c5c901ca) (w 0x1342618c5d50b02 0x40c3b04bf597ea 0x16040724c338216 0x137261ac66f0baa))) (q (q (w 0x188435e4c378232 0xee422f84649873 0x12dc264445f8c42 0x30ee3368abc88cb) (w 0x132261ec9d91851 0x2fd41884c3f8756 0x125c5eb88a89883 0x144c26385190036)) (q (w 0x6ec18d4bd787aa 0xe344f04c438372 0x16043354c45871e 0x132402284ca988f) (w 0x312e0ce85649893 0xc5418782eb16b9 0x313e0ce89fc989b 0x205a628c1a70275)))) (q (q (q (w 0x3741c44c53988a 0xe3c16f865498ab 0x6b42b94c578722 0x31560838c5498b3) (w 0x205a62dc9611065 0x31542654c5d92c2 0x374022810c98bf 0x140428384cb0992)) (q (w 0xe2c1c689ce98c3 0x2bd462a8c6098c7 0x318628085070996 0xd9413882590e95) (w 0xbd41c3836906d6 0x1f041ac81a10702 0x319616f8415104e 0x2fb2633cbeb103d))) (q (q (w 0x15c2634c47d0946 0x196c2654c6b835e 0x2522636c6930da6 0x5d24a4c38f071a) (w 0x96407e80a906b6 0x3194348874b0e06 0xe3426f83170caa 0x1441387c1071e)) (q (w 0x2a620a83910016 0xd941b5836902b2 0xdac1b480a8862f 0xf3c2e440a986ca) (w 0xc5a20ac6730c52 0x147c2654317825e 0x20a4074801f0d23 0x31be049814e8e07))))) (q (q (q (q (w 0x64c05d87030712 0xd8c18b87870356 0x30140d08c551292 0x207a18bc38f071a) (w 0xe5c3028beb1402 0x1f1426586b10976 0x3f40bb47038d26 0xb3437e87070156)) (q (w 0x1441387c116f6 0x582383c4110016 0xc8c18782e905d6 0xd543fe87070fce) (w 0x9cc381850d06b2 0x5641c0838506a2 0xc52381cc55025e 0x2582602c32303ce))) (q (q (w 0x20ca638c38f071a 0x68418b8c710e06 0x6841c0431798c2 0x1f9c602881e8e07) (w 0x1ac430282cf17d6 0x1c2c3924c738d26 0x1f0444f8353023e 0x1c2e0058009104e)) (q (w 0x143462fc4b718bd 0x1f9c191830e98eb 0xb7463a870718aa 0x964386811f063a) (w 0x2c00488270f82 0x1ff41a8881702b2 0xe141398b070e16 0x2c4a383c12f0702)))) (q (q (q (w 0xce61c8838f0672 0x2292383c3810e0e 0x2296419870b896e 0x2292383c8170e0e) (w 0x206c0d0870706d6 0xc5e40d8317102e 0x2d32383c53d1435 0xe3426f4a1b8cee)) (q (w 0xec0a74b13871e 0x2c4c0878c5509a2 0xc5c62f8817035a 0x2941f9881298ab) (w 0x53c0a8832d00d2 0x31541c480dd1542 0x1f141c68b13021e 0x317c40b86790716))) (q (q (w 0x172a62ac317035a 0x541c44c5f8452 0xcb40ab4c75803e 0xc5c28d8c5498ef) (w 0x315633b84ea862f 0x54a63cc28b03dd 0x19dc46a4c7b814a 0xe441c68acc91ab)) (q (w 0xe441c5859298fb 0x32061d584cc98ff 0x1b3a63fcc7f103d 0xf4c2054c838a8e) (w 0x321e2aa86ce990b 0x1952644c9e1102d 0x322e1c8838f0d16 0x31fa646cb031045)))))) (q (q (q (q (q (w 0xc4c19881c703ce 0x19dc6464c7f861e 0x311440b854109d2 0x31fa646c391071a) (w 0x31fe33c838106a2 0xdac4198baf1145 0x66c622881718fe 0x16044ae4baf8f46)) (q (w 0x323e1d585ac98ff 0x3a406e8317175d 0x1ff25d7c0e701c6 0x1e8c5d78c919276) (w 0x7941984baf862e 0x324457a830f0626 0x31840b0834b068a 0x2ebc1c487a30cf2))) (q (q (w 0x155400a4317862e 0x9941a289a115e6 0x20a43e2816104be 0x97e34986d50cda) (w 0x3b46284baf8712 0xf642c183b3099a 0x154427484e5021e 0x147c0b08015069a)) (q (w 0x205c33884b71892 0x20cc1c4882918e2 0x303c357434d975e 0x1b6c28d8c490cc2) (w 0xd641c045838712 0x2d7418987fd175f 0x31725aec389020e 0xdac5ae84cd096e)))) (q (q (q (w 0x97c0d083451066 0xd343d1810702c2 0xe3c1c685831036 0xca4231425f8712) (w 0x160e1938ab2869b 0xc5c4178c6104bd 0x97c1a5816084bf 0x11bc275425f98c2)) (q (w 0x2d76338834b89d2 0x206a607c67109d1 0x3a45ae4c5d8a36 0x2d76414801f01c6) (w 0x2d7428f80dd1201 0x206c5d88c5a96bb 0xe3c1c6851d0896 0x1ac422384ce98b7))) (q (q (w 0x6ac4a04c5b98b6 0x3246193830e9283 0x1b242cb86291799 0x1b545d8866b0d02) (w 0x258429088330cda 0x6841c7838d0ac2 0x317428680e701d2 0x7c06e80e90996)) (q (w 0x20a406e80e918b6 0x206a2cbcb5d102e 0x20cc5aecc711536 0x147c4804c5b8d26) (w 0x13a42a8801f18bb 0x205c32b88291927 0x37407180e918b6 0x27c0a645978b2e))))) (q (q (q (q (w 0x1b5461d4c5b8356 0x325663888329877 0x60c0c0881b1876 0x38c06e8151035a) (w 0x60e2ed89b28303 0x2d7607480dd16b9 0x16641da85db1799 0x1aac340851f099a)) (q (w 0x19b436a86930cd6 0xd841478b5d1066 0x3740088181064e 0x39e1a280e701d2) (w 0x60640b86711925 0x3a406e882901ce 0x602073c59701c6 0x38c07387a3188a))) (q (q (w 0x20a412f80dd01d2 0x38e18b882f18c2 0x39e4118c7d0fcd 0x22120c0c4b71911) (w 0xb341c2425f87b2 0x165e25b88d6862f 0x205a2ccc5d51365 0x19b43404b5d8a82)) (q (w 0x31f60d7857698c3 0x13a2649c4b709c9 0x185a64bc4e500c6 0xf6c2734c99888e) (w 0x6c64ec12d1937 0x12dc64b4c9f8a3a 0x2c0c4194ca18ce2 0x328e1b5888e9607)))) (q (q (q (w 0x172410784750c69 0x12f400d4ca58b9e 0x242427584e708d2 0x16c0308671081a) (w 0x32a609684ee994f 0x7ba655c06109d5 0x251c20646138c26 0xe3c1c684da995b)) (q (w 0x32c6290856e995f 0x15142b74cb388fa 0x196c2ce8680996b 0x1e8a65bc89d180e) (w 0x2f543664cb9988a 0x32f63368cbb8d92 0x169265fc1190639 0x7fc3784cc18756))) (q (q (w 0x331608c813e9987 0x34c14183491185 0x6ac05a80cd0326 0x11f424780690f0e) (w 0x1f141c68bed07e6 0x230e409838b1052 0x134433486a7061d 0x331e0848bed94e6)) (q (w 0xb4c62280a90709 0x24cc3fe40a98f0e 0x1582664c0ed0212 0x12dc265850d184e) (w 0x332e2a8801a984f 0x13ba666c4b715f5 0x14240b04ccf87b6 0x1ad436e45098d2e))))))))) (q (q (q (q (q (q (q (q (w 0x5dc24780aa99a3 0x309c28688130aca 0x1ff407e8109116e 0x1ca438286fd06b2) (w 0x2c1c19c827304b2 0x209c3e083850702 0x564208800b000a 0x205c25b836b025e)) (q (w 0x1414665400b8342 0x3f61ea8ccd09ce 0x2e45284d30015 0x1aba19cc08d0659) (w 0x2c07144118cc2 0x49404788c28017 0x494664814e891f 0x65c0d580a88a0b))) (q (q (w 0x20cc24781590a0a 0xe3426d852112c2 0x140426540a9871e 0x2a440b41598a0e) (w 0x19aa005c0e30016 0x90418940a985ba 0x3f44094241861e 0x38c414812d18c6)) (q (w 0x123e32c895c81fb 0x2c3d180fd18a5 0x141c45b8cb88017 0xd14147816106c2) (w 0x146c28486af0d56 0x14160cf838481fb 0x31a43c3870585a6 0xe3426d85210ae2)))) (q (q (q (w 0xf5c20547c1871e 0x1e8c0d687c0904f 0x1b5c419836b188a 0x146c071801701fa) (w 0x327a07ec00b1036 0x319a3e0c5410a02 0xf6c302801b0c1e 0x4b41a284e70d62)) (q (w 0x5c2a0850902c2 0x20ca1edc8290f82 0x141c284ca8b191a 0xf6e09687a307b6) (w 0x1f0632b8661192d 0x206c07e83db102d 0x2c0a1edc0e30016 0x6b464f85730dae))) (q (q (w 0x208c1c88829071a 0x229609484e707be 0x1ff4461c0ed1265 0x141c28088b702b2) (w 0x205c1ed8541114a 0x2c40d80e301fa 0x38e0cd83808017 0x205a07ec54111c5)) (q (w 0x151c2ba41599626 0x141e1d584d087b7 0x6b43d148a58212 0x2a2e1c7838d13c2) (w 0x208a581c4b711a9 0x6c63a4c27963e 0x17940734c539052 0x146c45240e78bae))))) (q (q (q (q (w 0x31d625d8c8098d3 0x1322646c5810b51 0x2bd464484b717ae 0x2f5e1c78829071a) (w 0x31a43d183ab180e 0x32262a2857098d3 0x311424b87a3035a 0x301c3d283a70036)) (q (w 0x12dc25c88170a36 0x327e54d88290f8a 0x208a65cc537123d 0x2be458f8833160a) (w 0x205c65c801b0a7a 0xe9c26384c5188a 0x42457a87a317ae 0x2c414838d193e))) (q (q (w 0x2a6a5ebcc69103e 0x6061c7838d0302 0xfcc0878069029d 0x12dc40b8a8b1626) (w 0x2a2e1c5838d1536 0x566093810f02b1 0x204c0c08a8b0f45 0x43c284418197ae)) (q (w 0x205c25b819b0276 0xe3408487a313c2 0x6060c080ed071e 0x2d72284c36b06fd) (w 0x142a545c52109b6 0x1b3a5aec5390d32 0x2a2a5ebc46908d6 0xad2545c38f071a)))) (q (q (q (w 0x53c02b846d0192 0x15c40ac80c9831a 0x3dc3d181ad1516 0x2c1ac82f701da) (w 0x146c0c087fd05be 0xd4464586b082b3 0x1aaa0c0c2df1272 0x110426482b58cc2)) (q (w 0x6b42bc4a8b887a 0x322e1b5831c98d3 0x332608c8c9f85be 0x332e1c8838d0b65) (w 0x191263ec54718f9 0x325a669c2d30922 0x17743434cd5897a 0x332e30d8cca99af))) (q (q (w 0x23ea545c43f1515 0xb3c3224cd9864e 0x3376385832a99b7 0x235266fc9fb0991) (w 0x329c2e74ce1897e 0x176c1e986711792 0xe60528038994f 0x24e24bac1ff12e9)) (q (w 0x25342b24ce381da 0x3b4286819d0282 0xeac25b8c810992 0x204c62280e7102e) (w 0x25360ac881b18c6 0x2142738493137d 0x4ec0a086f7021e 0x7641ea819d0e2e)))))) (q (q (q (q (q (w 0x6043fe84ed15ea 0x204c004800501da 0x2fac304860518c6 0x206c2c98c45102e) (w 0x207c1c5839102b2 0x240440b4005929a 0x309a002c005188a 0x20cc2b08b050a42)) (q (w 0x145c6298af9033a 0x142868ccd096e 0x253440f8c45102e 0x206c1c68c631026) (w 0x19dc5e1400582b2 0x20cc1c68b051046 0x206c631881315f2 0x39c205400982b2))) (q (q (w 0x41c0808421011e 0x2440f83ab1902 0x1f146318813079a 0x143d181591036) (w 0xeac2024009896e 0x6060d0897881cf 0x147c28b800918a5 0xe2e1e7840c8013)) (q (w 0x25024a6c3630e05 0x2840d580bb007a 0x159423e84930f0e 0x204c589810f0342) (w 0x206c004881718c6 0x143400287a302b2 0x2628f851718a6 0x139c0478469080d)))) (q (q (q (w 0xf942724af58252 0xc4433488b69627 0x319462b4c278646 0x190a622c1591036) (w 0x1ac463986050926 0x31b430c82b91302 0x206c41487c50212 0x1a4c00287a302b2)) (q (w 0x63c0d587870012 0x143d1800b032a 0x18143088c668017 0xdcc4c0826d0d62) (w 0x136c290800b06ea 0xe3c41487c5071a 0x1a4c62287fd0012 0x56440d8c951292))) (q (q (w 0x56608489008017 0x143d18c450ffa 0x1600588170012 0x13a2004c3ab08c9) (w 0x31e42d2400b897a 0xe3e33281958b52 0x1ac2321c10118e9 0xd8c1bf4787930a)) (q (w 0x252636a86848f47 0x2282622c51b0991 0x315e28d8c538dae 0x54a632c1ad02a1) (w 0x15c2633c03b008a 0x3fc1884c6d8a42 0xe40a94c7383ce 0x31d629f86c88073))))) (q (q (q (q (w 0x2aaa63cc89b063d 0x19dc27384e907be 0xf7c05a88e89557 0xd9406b897e91d3) (w 0x325618d8be5063e 0xc32672c2ad0c69 0x1722673c1e705d2 0x19dc1f14ce98ce6)) (q (w 0x105a675c5cb0b9a 0x2df2676c43909e6 0x11c0f74b7d86de 0x2a5e24c8a9699df) (w 0x5400d801f0eed 0x36c1574cf18f66 0x145425e8cb8855f 0x33ce1a481609973))) (q (q (w 0x196c51dc6d71475 0x127400d4cf58cc2 0x296c3584cf7892e 0xc7252dc6650cc2) (w 0x9b267cc1191136 0x1abc355828f0686 0x37c18082ee99f7 0x1f0e3e182f699fb)) (q (w 0x2fbe33a84bd17dd 0x93a679ccf30319 0x78604a81e105ae 0x76a46ec51911b9) (w 0x1bac38a811d1612 0x1d4267fc7290e4a 0x11e4319475189ee 0x15426f4d018572)))) (q (q (q (w 0x1f82681c11d063e 0xb3c5694d0592a6 0x341e0cb814e95a7 0x1382684c52909b9) (w 0x42c5124d0b876e 0x79401b82509a1b 0x29b653684ce9a1f 0x1b4c688c52109b9)) (q (w 0x236646c84dc9a27 0x56268ac0790281 0x14fc55e4d178a36 0x310c3f083630cea) (w 0x34660dd81b912a6 0xc4268dc51b0d55 0x6e418f4d1d8cd2 0x1b5c6824d1f8376))) (q (q (w 0x6ec0dc8a9d1a0b 0x6ec0dc8d04953b 0xc8c56987b89a0b 0x6ec4a94a9d953a) (w 0x4643e54d218372 0x6ec0dc8d19063e 0x2a7654e879b1a0a 0x3202682c1eb0dcd)) (q (w 0xd8c56e4d19896e 0x34961a886b09a47 0x191c1c3850d0c0a 0xb4c24981a90aca) (w 0x43c0848c5a9a4f 0x1dfc56987b91a3e 0x2a743e786931a4e 0xc3c0ef89929a53))))))) (q (q (q (q (q (q (w 0x264e3ec81b5062a 0x1d7413680dd069d 0x6d40f281df0606 0x17146874d2b8fb2) (w 0xbac277875d0b7a 0x264c695830d0cd2 0x23a604488e89327 0x18ac47489811325)) (q (w 0x1b4c30c85b50faa 0x4643e586750aa6 0x6d40dc8d290f36 0x347c08781bd0fb2) (w 0x310c56987b906c6 0x1f3c3498d270efe 0x17042774993953a 0xc0425b85c18cd6))) (q (q (w 0x79425f875c9a1f 0x782694c3130b82 0x1d7413685bd0b8a 0x19a417582e909de) (w 0x23a44c08d0f1a52 0x18642da87d50c56 0x1f2c33a85530da6 0x264c191879b0232)) (q (w 0xd8c3dc8d270efe 0x347c0878c4315a6 0x1f640da81b90d26 0x6d654e87cf037a) (w 0x6e633f8ca51791 0x1f820dec5811699 0x1b3a0dac1b51a42 0x1a120f0c6190a42)))) (q (q (q (w 0x197452a45bd864e 0xc8c62d475d8d0e 0x1e6e23883e28eff 0x186431f47b98b96) (w 0x1f3e1d584ce8f97 0x1f5610683d70b9d 0x185a3ecc351122d 0x26aa3f0c44f0522)) (q (w 0xd6417a48e9877a 0x6d43de81b7122f 0xb5451441b58376 0x6ee052814e836f) (w 0x104628d84111535 0x25823dec4690af1 0x264e5ad84550c96 0x33824d5c1a7070d))) (q (q (w 0x12dc54d4a298246 0x2b4e07682a0953b 0x1d222bfc3910afd 0x12dc60743918722) (w 0x252633689488e93 0x311a072c66f01c9 0x17d46764b4d8cde 0x303e1918c7296b7)) (q (w 0x307a3aec3270eb9 0x1a4c5794c1f802e 0x2086007882095e7 0x2a82552c6d71549) (w 0x17d43b24aa18212 0x2b7e33a8ade8ecb 0x170222fc52f08bd 0x276462045c18cee))))) (q (q (q (q (w 0x12b420c84aa93b3 0x173432c85d08957 0x17361758c0e895b 0x2bca2e8c4bb1735) (w 0x2444104af38daa 0x117e240845e9043 0x2e6e3fc80a30f2d 0x303e3fc80911061)) (q (w 0xa8251ac0db1469 0x15f44cb4c41839e 0x6d407a8b00932f 0x2cfc3308bf89603) (w 0x25fa621c6af0d66 0xa5c19a80d7165e 0xc7c11082f905ea 0x6d40ff82df12f6))) (q (q (w 0x88413982f492ff 0x25fe0ff82df12fe 0xb7c4bf802705f1 0x15f40ff8223000a) (w 0x25fe56585f7039e 0xbe21c8c3910ca9 0x1b41114c5b83ae 0x1b5c4be4c738402)) (q (w 0x33b60ff831e99c3 0x2a4a687c4470d65 0x30f452a4d1f83fe 0x1a1432d865d14e6) (w 0x31e261ec3270212 0x44c26f4d2183fe 0x34ae1de8d298966 0xcde19a83370635)))) (q (q (q (w 0xa6414b89d10b69 0x11c2d083b493a3 0x34be1de85b29a5b 0x34c642b8acb0fdd) (w 0x4f2699c57d1a5d 0xab44a34d358232 0x2d8e4328b629a6f 0x34e609481230ee1)) (q (w 0x34ee39387550a65 0x163269ec3bd09bd 0x34fe327839d0c0e 0xc7a6a0c8ff0995) (w 0xfd26a1c11b05ce 0x41460a4d4588ae 0xf861f08066982b 0x5326a3c62b0da5))) (q (q (w 0x4843bc4d49824a 0x17fc5174d4b824a 0x15ca517c6730ba6 0x1b544be47bd8f7a) (w 0xa5414f86449a9b 0x30e63258c389a9f 0x18fc32282750ec9 0x12d627a84b49aa3)) (q (w 0xc7418d8051023d 0x18403284e6823f 0x16402e84e69aa7 0x15040958aaa9aab) (w 0x23e26abc01d0022 0x164c2c784370c12 0xf4c5194d59836a 0x14b435e4a338cee)))))) (q (q (q (q (q (w 0x6bc0c64d5b8d1a 0x357e44b86be9abb 0x23e26b0c7410791 0x358e0da852d0a5e) (w 0x3596250849b0029 0x15826b3c665099d 0x1f1a218c5630862 0x6d455d47c7836a)) (q (w 0x20b60da882c9577 0x3236fc1b50dbd 0x6d4371400d836a 0x1bbe0da86ee8dc7) (w 0x1baa4ddc1b51375 0x6d439446eb836a 0x1cae0da872a8e53 0x1ba2392c1b50e49))) (q (q (w 0x6d439046e9836a 0x9660da82588e43 0x23e243ac1b510e9 0x6d45bd48f9836a) (w 0x2c860da8b2096f7 0x2b0259ec1b51679 0x6d45f44ac1836a 0x32560da8c9497d3)) (q (w 0x1f0a5bec1b516f9 0x6d467f47c3836a 0x12dc1d58c44836b 0x23e41ce858c99ff) (w 0x1bac38f82069ad3 0x212463f884a9ad7 0x175c0de4c7f906e 0x35b63758728837b)))) (q (q (q (w 0x92a164c2c911f1 0x28c3be4d6f813e 0x35ce36f86f29ae3 0x1bac38b4d75810a) (w 0x35326bcc1db1aef 0x12343224d7b8cda 0x19b433788709afb 0x5400d87789aff)) (q (w 0x105a6c0c85b003e 0xd945bd4d838dde 0x16d26c2c381070e 0x343a6c3c31f0ca2) (w 0x2a643d34d0f888a 0x272e0e089ca9533 0x53a51cc0e91471 0x139a6c4c1291aaa))) (q (q (w 0x35e26c5caab07ca 0x35e617a82f7005a 0x363612d826506c1 0x1d1a6c7c1d505e9) (w 0x13426c8c5270a46 0x133a6c9c3ad020e 0x7dc52e4d958216 0x32fe16f8cbe94bb)) (q (w 0x1ab26cbc1cf044d 0x28526ccc5fd0c06 0x18042ff89a914ba 0x17f42eb8cc094bb) (w 0x1741f14d9b8c02 0xc3c6268c0a9b3b 0x317a605c1091856 0x317e30085ff047a))))) (q (q (q (q (w 0x1eca6cfc07f1a69 0xf7c6544da182aa 0xb7c0ff831a9953 0x55406d81569b47) (w 0x28f651e83f69b4b 0x330630085fd1981 0x12526d3c1ff0449 0x14a429784330e9a)) (q (w 0x2a3446c86451ab6 0x1d3641485f30c36 0x2c4a6d4c6711481 0x36ae3388ca1096e) (w 0x26b26d6c51b1141 0x36c608c8daf83fe 0x346e30185fd1a35 0x2c126d9c1010e59))) (q (q (w 0xedc6164db5876e 0x36de0ff8982985b 0x89261ecc3d0d11 0x17946604db980f2) (w 0x36ee44388411983 0x283a6dec4930c89 0xedc2564dbf8212 0x370e05880cc9b83)) (q (w 0x27826b0c6ef1ac1 0x24326e2c31f0ca6 0x213c2e585c903ee 0x24362ff86011436) (w 0x1aaa50dcd9b10c9 0x170a6cdc5fd0c06 0x33bc2d245c3824e 0x17f41308cef8b4e)))) (q (q (q (w 0x8a42d34dc78c02 0x372e1d985aa9b93 0x1cb26e6c11b09b9 0x283c6e7c0ff020a) (w 0x17c4c44dd187ae 0x5826e9c01700c6 0x1845264dd581fe 0x9842ef82d8949b)) (q (w 0x128c16d4dd784ce 0x17c4cc4dd9881a 0x10a46e94ddb80c6 0x3776133826b06ee) (w 0x377e02280dd0729 0x3786294811912e1 0xb626f1c3511b31 0x271a6f2c26704c2))) (q (q (w 0x180c33986d306c6 0x379e42d81a10bfe 0x6846f3893f10f1 0x169a6f3c85b057a) (w 0x9ac133886511c2 0xe12470c6010bfa 0x19cc6704de98342 0x37b66f385ff1bd7)) (q (w 0x254c1a882dd0619 0x8a46f688790a12 0x379415e81f7045e 0x46457189e08453) (w 0x1ecc1918dd09bdb 0x65c6ed8ceb1bda 0x21e4427836b070a 0x12b43398677076e)))))))) (q (q (q (q (q (q (q (w 0x99c2ff82290b96 0x379415e8601084a 0x33ae1ac837e8453 0x19cc3694dd1857a) (w 0x180c1b1836b10f2 0x37444064ddb8bfe 0xe52114cddb0452 0x41407f8ce11bba)) (q (w 0x203418a819b0f66 0x17fc62f85d306b2 0x8cc6f386010fba 0xdfc1a88385048e) (w 0x376c15e8de50452 0xc341ac880c820b 0xd44082823d0cba 0xaf4114824706fe))) (q (q (w 0x3112082cddb1bca 0x12dc6244229896e 0x12946e14c5f8a36 0x21e43d985470356) (w 0x138432588e50232 0x99c13082db09b6 0xedc2908425083e 0x17c02e800f020a)) (q (w 0x240a20fc3df109e 0x172c339887906d6 0x1c6c13b87208c97 0x192434682071ab2) (w 0x239402886210c46 0x25c42848b430d86 0x20a42f9836b13be 0x148410c85af057a)))) (q (q (q (w 0x37942ec8865020a 0x370c2a988789b87 0x154c0824ddd820a 0x25ce4b988789bcf) (w 0x7dc08285211bce 0x19dc2ff86010b96 0x109420f83e31bba 0x28bc6e18878883f)) (q (w 0x1f742ff8261095a 0x25ca6e1c60104d6 0x370c0fb823319d2 0x14846f286010bfe) (w 0x41c6d94973820a 0x31e4087815319d3 0x213c290890d0f66 0x7dc11785c70462))) (q (q (w 0x375c08283d307ae 0x192c6f28973083e 0x107c6eb83d3109e 0x4142908973076e) (w 0x363a082c6010bfe 0x2f9447c441f86ae 0x1a34219827b08b2 0x19145bb864d0c92)) (q (w 0x17cc30d888f151a 0x41443682bd1052 0x171e15e850906d6 0x34bc2d984d90e99) (w 0x186c44786c30c92 0x192e082886d057a 0x29923a6c19b0f65 0xc4a486c3510646))))) (q (q (q (q (w 0x3b411cc30f0472 0x24343d981190276 0x1b3a4b9c35106f2 0x69c42d85470dae) (w 0x4843964d8f8bfe 0x343411d814d024a 0x1ecc1918a550212 0x25cc1c381971b1e)) (q (w 0x213c32e82bd06c6 0x363e2e388790cea 0xe141bf890d0e99 0x363e32e82bd1b1e) (w 0x137432a84f70e95 0xc7c10289bb0966 0x964392857d1052 0xc6464a4db38be6))) (q (q (w 0x7540eb8db3023a 0xdfc17a82f706ca 0x2f9415e88290be6 0xd64082886d05be) (w 0x370e0e389169b67 0xb7c6d988650b4e 0x19d44278d8f101a 0x18042fe85c710f2)) (q (w 0x375e0e3898c9b1f 0x18042fe83590b4e 0x379e1b488f89bbb 0x180c1b58b5110f1) (w 0x21e25a8c3630bfe 0x2d441bf4def8a12 0x37c66c782bd06b2 0x213c6e8836b1b65)))) (q (q (q (w 0x36ce6ee88651be2 0x374609081e50e59 0xaf46eec1a1070d 0x37ce4d587b29be3) (w 0x1b4c2a38df110b5 0x1e8c6c785ff0c06 0x37be15e8def057a 0x21e26f8c4d90641)) (q (w 0x1484325885b19c2 0xe1467c81a3034e 0x17fc48689730f66 0x2d7c09d464b857a) (w 0xc741b283790e4a 0x94419187b30232 0x8642f981c704ee 0x158c42d490d901a))) (q (q (w 0x21e436985210a8e 0x180c1b1836b06f2 0xc0c12849738bfe 0x4643d98323029a) (w 0xe1418e8197021e 0x37bc32582dd057a 0x363c6d9880d109e 0xedc25884da8607)) (q (w 0x1b4c20487430a42 0x1ca443c847d08b2 0xd8c1b2836b12e6 0xe6c21b827b0606) (w 0x180c48685930b1e 0x15f441485f30bfe 0x37bc32582dd17ca 0x2034082886d11c2)))))) (q (q (q (q (q (w 0x2d7e4278d8f1b66 0x91453780910e59 0xd4432582eb16be 0x20346c7884f1bde) (w 0x34d43d94b5f9b66 0xc5439680ed011a 0x1a4122823b14de 0x163c31b89728477)) (q (w 0x34bc11d890d0606 0xbac5f28b5f1082 0x37bc1a8864b05ba 0x23842be8d8f109e) (w 0x4144368db3101a 0x9dc13d858e8477 0x1ecc1918154848b 0x1eca181c1970336))) (q (q (w 0x20340cd8303024e 0x363c15e8b51070a 0x1eca181c23b1b66 0x67c0cd8795013e) (w 0x8ec1818b51070a 0x21e211dc2bd1b1e 0xc0e5a8836b0cea 0x17fc301867518e9)) (q (w 0x2640f282508c97 0x243629489da91c3 0x1c224b9c1a70709 0xef452247098dc6) (w 0x29be2a9884e948b 0x29a25a8cd730105 0xb62534c3c5023a 0x8ee13382610476)))) (q (q (q (w 0x27925afcde306fd 0x1ac4186850d0cba 0x25e4406838706a2 0x91c0d089c706c6) (w 0x180c13082d9047a 0xaf42fe82670bfe 0x1b5c42d423b8476 0xd8c64142478476)) (q (w 0xe1263ac5ff13cb 0x17f46d64c838336 0x8ee11d885b048e 0x91e33685470d91) (w 0x139a364c6db1a35 0x69c6d04d73824e 0x65c1c24d8f832e 0x36b61b589c69b43))) (q (q (w 0x8ec2e3c5c710f1 0x36ce32e830c8477 0x1eca6f1c07f044d 0xd843584def9906) (w 0x37c44ef4df58a36 0x37c60ff836b1496 0x8526fbc2bd0a11 0x32aa10ac05b0462)) (q (w 0x99c10b823180ca 0x12dc33a81050476 0x37261198dc89957 0x99c54988650426) (w 0x8ec0fb86010bfa 0x37226fcc10510da 0x372611d86010bfa 0x21046558df9109d))))) (q (q (q (q (w 0xedc6ec45c78b8e 0x8540fb82611522 0x8ec11985c704ce 0x3724432810510da) (w 0x1cac3b74cab9bca 0x14d426a86548edf 0xe0c3aa833f0676 0x13cc1a8872711f2)) (q (w 0x180c2b2856311de 0x117415e88290be6 0x103423e8a3f0c3e 0xe6c2c686070c12) (w 0x99c10a85c70816 0x32ac42d8a91076e 0x15f411d81f70466 0x21b46f28dc910ca))) (q (q (w 0x18410b4233820a 0x32ac42d82331b1e 0x8bc1338105042a 0x2194527823b1bca) (w 0x8ec0fb8de51b92 0x23e2082c10510da 0x17f42d342158c3e 0x6842b0422f8c02)) (q (w 0x98419383608467 0x2d546cc423b84d6 0x171e630887906d6 0x36642e3823b0e99) (w 0x171e0e78b328477 0x91a527c2cf12e5 0x1a22123c5ff0c06 0x464513423b8476)))) (q (q (q (w 0x1b0a630c3bd0c36 0x363e30d8cab86d6 0x18042ff80e510da 0x2a7c4278dc98a52) (w 0x1b6c42d86d510f2 0x36dc4324dd98476 0x1fdc6e3880d059e 0x21b46ec8329064e)) (q (w 0x8ec36d885b01ca 0x32aa6f2c6010bfe 0x37ee30d8df98a52 0x216c36a8dc910f1) (w 0x23e26e4c23b0db6 0x8bc2764dfd8596 0x216c19282ff0fee 0x19ac6f287b30db6))) (q (q (w 0x180c6e4884f096e 0x8ec6ec867b0c02 0xd6416e88ac845f 0x12dc3358de50f66) (w 0x18043018dc9109e 0x8bc4068dd90cf6 0xb3c5e8422f8476 0x132a33dc1c70477)) (q (w 0x1584335850d19fa 0x18041358603095e 0xd8c369852109ba 0x17fc3018119197e) (w 0x71c17d4cfd834e 0x37661de8b049b93 0x213a541c1ff1505 0x12344fb4de591f6))))))) (q (q (q (q (q (q (w 0x21e46ec8de493ef 0x21942f388411242 0x8bc2ee886d0bc6 0x10944df8daa9243) (w 0x6844b2884f091a 0x252443c86db10b6 0x17742f388411242 0x374a490c22f0fee)) (q (w 0x2b0c43c4dd386ee 0x176c43689211292 0x379611785e110ca 0x15842868aaf0d61) (w 0x19a435388b69bff 0xd8c4b94e01862a 0x158c29086d31c07 0xb3c2ff86030cda))) (q (q (w 0x21040d38921091a 0x12344864e059bca 0x73c40684ed121b 0x210403f82270b0a) (w 0x28f44324e07859e 0x21e411381c71c0e 0x18042fe807f1c0a 0x21042468921059e)) (q (w 0x26fc6a64a3d9bca 0x210424685ff0cda 0x213a6a6c1a11bca 0x158c29085290b86) (w 0x1ecc10c85ed0cde 0x12346a68879147a 0x8bc4908de51082 0x21b430d8d7c8b87)))) (q (q (q (w 0x37944208921059e 0x170a51ecd4d10f2 0x170e1178a3d0baa 0x28f6304860711f1) (w 0x216a2e1c1a10b85 0x216a6a6c5c31802 0x91a2e1c5c317fe 0x2b0c43642478db2)) (q (w 0x121c3234de58cde 0x381e1a8837e9c0b 0x353443c8de51241 0x213a6f2c5c310ca) (w 0x186c2e186711506 0x17542f0886d1082 0x8bc6a688791bca 0x91c42d45c39242))) (q (q (w 0x203467e8a6e848f 0x19f443c8bb3064a 0x248611785c30cfe 0x69c49089430fed) (w 0x19f443c86cb06c6 0x17fc301822f0cfe 0x91e43c82470b86 0x1fdc490c2cf16bd)) (q (w 0xd8c12387b30652 0x17fc30188790d96 0x8bc2e1867d0cfe 0x9841928360848f) (w 0x170c33f8d9904d6 0xd446f9467d845e 0x8bc2e1867f1b32 0x19f633e87f7059e))))) (q (q (q (q (w 0x19f633e86c910b5 0xdfa364c05f07c9 0xdac4904a6f859e 0x91c33e83290fee) (w 0x8be11785c30cfe 0x2b02123c3511159 0x3c45f445c380ea 0x248602181ee8cfb)) (q (w 0x4ea541c35105ed 0x2fc42c64b5f8222 0xb9418d4bb38b26 0x33f608784dc97e3) (w 0x353637787370749 0xe026f2cb4f0dd5 0xf145484df386d6 0xd446f94e098402))) (q (q (w 0xe745a485649c17 0xd9c5bb4b49890a 0x115461c84da9c1b 0x383e28d86b09873) (w 0xe1c1a885fd0c06 0x1fdc167885b0e9a 0x384603c84948e9b 0x384e0a080730dd5)) (q (w 0x366a70ac72b1589 0x1ad42b0850d0dba 0x1ecc0ce822f0ab2 0x2c7c4cb886c9b37) (w 0x89c03f88410746 0x2e9c4068733039e 0x16145b2860709da 0x14843d988290be6)))) (q (q (q (w 0x210270bc529109e 0x21b4004867714ba 0x19142b2861b0a1a 0x3b40be4a5d8f66) (w 0x1d94640827d04f6 0x1234244855b1082 0x20a470b886514ba 0x12dc2958525033a)) (q (w 0x1ecc6cd8529109e 0x5f63fb874d059e 0xe6c2e98b8d0b55 0x1fc4d48b83076e) (w 0x21b433b81bd1082 0x17f42ff863f0c36 0x210213ec7b30c02 0x191c436848d163e))) (q (q (w 0x2a41234a5d951a 0x21b4358880d0cee 0x9f430d850d09da 0x17f4301863f0aca) (w 0x91e42787b30c02 0x122431d8e0d11f1 0x297416082c7048e 0x14ac294884f096e)) (q (w 0x6746cd85210a4a 0x1d3441485f302fa 0x315a0bec7f70f66 0x143469242478bfa) (w 0x180c0d38dfe84fb 0x29763a687b30bfa 0x2e3608981170ddd 0x191c15182790e51)))))) (q (q (q (q (q (w 0x19441728ac50b6a 0x350c18f86eb0dde 0x7fc039806d0442 0x21b429181191b4e) (w 0x1b4c33a8673109e 0x17cc2ff860306c6 0x1ecc0be88791052 0x2974290874d0fee)) (q (w 0xb3c3a687b312e6 0x1b5c63a417d8fee 0x216c2ffc36b10f2 0x297667c87b28e9b) (w 0x10cc306474d8e9a 0x3496311872498eb 0x1d3442783031bdd 0x17fe2ff8a5c8e9b))) (q (q (w 0x81a325c6d70c95 0x1c6c4ef889700a2 0x1b0c5a1861b0e42 0x5f410c85f30d82) (w 0x21e418182c30596 0x1d342ff884f0c96 0xc0c427417d90b6 0x43c054831c8bff)) (q (w 0xb2c1bf40a992a2 0x191413a863e8c97 0x120c0138b3c8e9b 0x10c409d813f0962) (w 0x138426e80550ac6 0x20a42f98c79033a 0x17fc3d9811902fa 0x158413e83808bff)))) (q (q (q (w 0x5f42fe8603034e 0xfc20bec5ff0f66 0xdac071427d873a 0x1b5c1a888790bff) (w 0x180c28d8d1b0d62 0x297642d87b30bfa 0x464027804d1b89 0x20a42f98b3c9a37)) (q (w 0x5f429185270f66 0x14442b24d9b804e 0x366a6f7c4891b8b 0x46409d813f1a36) (w 0x29743d9819d1bde 0x1b7433a80a89b37 0xc0c1c083511b32 0x5f429086010c06))) (q (q (w 0x12dc3d9819d0ab2 0x29746cd884f045e 0x5f6390871a8153 0xe6c3d9c45717bd) (w 0x5f60be820694bb 0x2f7e1b683670e51 0x294e30d8a53111d 0x180c1bf83511c1d)) (q (w 0xc8c4594d998bfa 0x28926cdc0a9013e 0xc746e7872d05ba 0x366c0878121024a) (w 0xb4c3fb87950646 0xdac0548d99059e 0x53404680c48e5b 0xc8c21282670efe))))) (q (q (q (q (w 0x26640c78dd50152 0x9ac1bb80a90852 0x9846fa40c584ce 0x1cb42fe826b0c06) (w 0xd44671472d90b6 0x36660fb8320944b 0x216c396824710f1 0x14241a886ac848f)) (q (w 0xb3c36e85fd0c06 0x8bc12388790ab2 0xb243ca472d8fee 0x6ac22e8431070a) (w 0x31414f8961032e 0x277c43f86c3123a 0x2d0c4b8836b021e 0x155c05488290be6))) (q (q (w 0x134c21484250ab2 0x1cb412388790a52 0xb260d08246818b 0xbd22abc6490b69) (w 0x1c84371835703a6 0xa7c2d882070e36 0x47443f86c312c2 0x25c4378836b0236)) (q (w 0x2d0c41485f305be 0x1cb410c82470a52 0x316062880d10f2 0xb7c17a81cf1435) (w 0x6d40ff8d4283a7 0xb40e781c910da 0x17cc49c82f503a6 0x21d20e9c2df1052)))) (q (q (q (w 0x604123472d8236 0x21b413b8bd090b7 0x14842918ddb11f2 0x23bc28684830ac2) (w 0xe1c6f783510d62 0x180c1b283690592 0x91c41485fd0be6 0x91c1678de9059e)) (q (w 0x366e0d085649437 0x7dc18c8d0b145d 0x180413587dd04c2 0x120c28788f88c03) (w 0x20a42f985630ac2 0x23e23eec2471bde 0xd943ee85270a46 0xe1c1c082970596))) (q (q (w 0x91c6f788290be6 0x1dfc6e883148fbb 0x11f406980b51b9e 0xd44358850d0aca) (w 0x6ac04f82c90fba 0x349c3fb87950646 0x4142fe86031436 0x17f6123880d0152)) (q (w 0x2102301c36511f1 0x1c940e981b50e5a 0x73c0e4836506d2 0x17cc17a837f039a) (w 0x1cb62fe82df1052 0x74c6ed85ef1b8d 0xd941b4852110ca 0xbd41bf872d039e)))))))))) (q (q (q (q (w 0xb3c17882df06b2 0x74e11785fd0fee 0x31e4117c11d1375 0x754394472d9a86) (w 0xf146dd86eb10ca 0x1374270886d0966 0x20a42f983190c02 0xbd401681d3018a)) (q (w 0x18062fe82df05ee 0x1cb439282cb10b5 0x17cc1b283690c02 0xbdc17a802d1052) (w 0x91c38185fd05be 0x76a300c5fd06b2 0x1c543a584b31652 0x1ca439282590dd6))) (q (q (w 0x191a2f9c8290be6 0xb2c13c83870aba 0x1cb61028a688abb 0xda46ed886d0be6) (w 0x86406286b506ca 0xb4291852103a6 0xb7c17a855d05ee 0x1c0c12385fd0c02)) (q (w 0x3162fe8359048e 0x74e14d82a30b69 0x213c18182c90701 0x3438642c9818a) (w 0x1a45ce400d823e 0x157628682328607 0x31442780a902b2 0xb241ac880d048e)))) (q (q (q (w 0xb2623e8406848f 0xc5a2f9cce90151 0xedc52545fd8352 0x228c33b887910da) (w 0x1fdc25b84e709d2 0x91c29080c5109e 0xc8c0fa824e8c03 0x31ec66083ad07f2)) (q (w 0xf9410b84cd014a 0x109413382610be6 0x374c05484b7020a 0x139c27488a30cee) (w 0x9ac1338601096e 0x1484062884f0852 0x3144278127048e 0x72c39440a98152))) (q (q (w 0x45c09e40c58e86 0x115c322410580da 0x68c482424788c2 0xe140b4837e84c3) (w 0x99e08e86ee82d3 0x137a135c6d71579 0x10965c686ef078a 0x15e2214c1af0f31)) (w 0x16c419045f3835e 0xb4c32346019abe 0xd5c0ea82fa8e1b 0x3ab)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,125908847091913),(5,1108007568822427798),(6,212945636320730506980732485636),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(26,62871669684270893737582734),(28,564561413225786108994502443156),(30,66800826099900788803485832),(84,235),(98,17614319690372888063741565640026431525),(100,67103094448295342832271508),(113,4161241113),(114,9187550532977523703905),(115,1044961021591625926),(126,123709488177287),(130,391835709247488007),(143,10256777048638680662034),(161,1153058409375146137),(172,120960708944025),(180,4161142805),(188,5435913577717680563731221784502288),(190,262474118076930293647676858374),(192,6509994032),(193,140754200355017),(202,70126147164355531113824388),(218,144296340689158281091032394228289358675972),(219,7674633757517434462344),(220,42706601713198246966761859185775157416),(221,7416352313939464470676),(222,9076870067985376272585),(233,56631426015279),(234,55528894341140),(236,10773132750418941878276),(237,10773348923201055662084),(238,10773348927599370608644),(240,1153061705090981983),(247,810742502202318980),(248,68915560935102388437680260),(249,1026919682362613892),(250,1026919682631049348),(259,10847144907794660253702),(264,95668787273862),(265,126455515512999),(266,2251609940426824538008949281472556),(267,126455515504774),(276,15101255876),(279,14647106643978392584196),(280,1108003719927357575),(281,6510329948),(284,6936791021115759992980),(285,6912548900),(287,6936791021115222950025),(288,8597029514596345782420),(290,55531914371117),(291,6375989296),(300,1806001728584532012),(303,1148544913002610895),(304,4160954385),(307,15089828501747421822980),(309,1148553160011006142),(318,454907547997511750),(324,125355601207437),(334,3355828239),(336,3557064724),(341,68009752131199995640807559),(343,999887088206897294),(346,140753327849683),(356,905332389907071057),(375,102266662445202),(385,108311089848390),(395,34087612186641),(411,4094124070),(412,9150418325457316421767),(421,1108003719927685270),(422,1121531560635736217),(452,80273342496835),(453,8560329696078257004680),(455,70126147096801536703266948),(456,15053092659383337893938),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(465,1459208065542299652),(466,1459221259950268420),(474,1026932878649892996),(483,12027664488512367419398),(484,12027736546106405347334),(485,12027736550504854511622),(493,9445881507354093682848),(496,4665484109443757495728421985124487),(497,963883583378350214),(498,1035941177416278150),(499,1035945575865442438),(520,140752589389972),(522,9408884439714182586569),(523,15053020595190753755202),(525,923326993851793540),(527,55528894382125),(528,932334193106534532),(530,1012666085185398941849200246788),(531,986377388634980484),(532,1144038011215790096),(533,119860593524899),(536,53332622811168),(550,7416419879479216906373),(556,56631426162767),(559,69824827482185),(561,1121531560635859113),(562,14765711556),(575,436892599463739424),(583,1112516666678911140),(597,123159329702032),(598,1071984270166769830),(602,1801492083522560018),(625,122608969900183),(627,122060220711062),(630,8412530502476195242009),(637,4685896383670841393178),(639,47833453740054),(642,4161142801),(643,125908846977172),(644,8523317296),(683,67627347927078),(686,14831853662),(692,1126023616867565729),(703,222108194734179),(705,9187325324955051303045),(708,4501460462632102674469),(709,3726602628795891785736),(715,135255031472281),(716,140754200355045),(734,1153058410314768537),(735,628929156448322688293152292880),(736,619042261483807790925434208406),(737,14647043593583743655945),(739,486445391383273513),(742,1031423831812808851),(744,125357748822163),(761,1153045214430625937),(766,53330475032593),(767,8523317273),(768,572013782290120726),(769,262470492037476332793527386156),(774,1639370194458083372),(777,71637304344289428509073540),(779,130307430383788),(787,13503584176538181550126),(792,139654017630382),(793,131407076245678),(794,139654017433774),(801,125907571515539),(805,4161241133),(829,11073806377),(830,144296838723706290206013813650359027146756),(840,14094540948),(868,1035941177416278159),(871,1153061708313116862),(872,140754200363223),(879,1751936540138848260),(880,53332622934041),(881,1769950938648330244),(882,572016533216993321),(883,1044961022799356068),(884,1751958533056086060),(885,1823994134176776196),(886,3318039),(887,1842008532686258180),(888,8523259942),(891,3318025),(892,3350793),(894,3318029),(895,3350797),(897,6510067772),(898,507921),(899,8302025743298712887456),(900,25994340200031293565616132),(901,17114521753),(902,7248412689),(903,1143998427991883828),(905,3219749),(906,3252517),(908,3350821),(910,3252519),(912,1769972931565568044),(913,14352044320389790793794),(914,1783483730447679532),(915,14499618272979467206722),(916,1819512527466643500),(917,1842030525603495980),(918,6912925703),(920,3219781),(921,3252549),(922,3318085),(924,3187015),(926,3252551),(927,3318087),(929,14942340130748496445506),(930,1787978535861379090),(931,14610298737421724516418),(932,136904097587350),(934,7382630445),(936,1837537925454880826),(937,3285359),(941,3318111),(942,1121523862712123545),(943,80273342496875),(944,756685010740740136),(946,32946918338680239438708780),(949,1026900988382969956),(950,900800198816596040),(951,1652879341253935148),(952,1143994578694602878),(953,963850593599782998),(954,1035908187637710950),(955,684627416702812184),(956,1008886589873487968),(957,810728206269186100),(959,6678482547142590365841),(960,486444288650321940),(963,1126020865738801200),(964,454900949786730537),(973,1076477972109123718),(977,12818284592),(978,1013420427949801606),(985,52232104517700),(988,4990047236500344315685013342699654),(990,1153045214430617760),(992,138003609215111),(993,2150098844208105591415719610859524),(995,2150098844208105591415721020260358),(997,16039903312),(999,1031445275041407124),(1002,74357498236005667703169159),(1004,140752253198397),(1008,15906668685),(1012,1117012568181407864),(1023,486444289120182308),(1034,1153058959466922157),(1036,1153058958862942412),(1038,140752791019668),(1040,69823878703367138647023751),(1042,9932791877),(1043,8560329692229227577479),(1045,756688860038086696),(1046,2048766033420227578026672261546020),(1048,1116972980930379896),(1050,8486403092793753395252),(1082,119989355976491107170304004),(1086,463922444504809545),(1087,69825297276990),(1088,172881056695185275556332245608118544809988),(1089,32988100558865),(1090,1148536116574019782),(1091,463922444504735766),(1092,69825297104947),(1093,1035926878865449012),(1094,1071984270166614182),(1095,69827176489022),(1096,8744707058774215925929),(1097,1153061708313116883),(1098,328780366661992465),(1099,8254898198),(1100,1013432525396541492),(1101,51682885394454),(1102,140753327849620),(1103,4161183766),(1104,140754603049180),(1105,1148539965200285846),(1106,1031445274437263513),(1107,84122774044758),(1108,1013428127551529110),(1109,115462211281029),(1110,32988906012697),(1111,140204444582108),(1112,8707854093673433071668),(1113,1013411081497002120),(1114,60480052568134),(1115,120960373399705),(1116,12950091770787864870978),(1117,140754602918076),(1118,833250051756556328),(1119,1013394038865428616),(1120,1148541614803034285),(1121,1220661),(1122,17114800360),(1123,140204444541129),(1124,8264708864552471363656),(1125,17114521750),(1126,810730404755193908),(1127,1153058407294894249),(1128,8596867351469420511256),(1129,8707894651363880632489),(1130,1040449725517078678),(1131,1108009217821393049),(1132,572017632124526614),(1133,9408956488510449557624),(1134,123709152665801),(1135,140754603049148),(1136,70124486754712069675884677),(1137,122060220735623),(1138,8523825246),(1139,1153058407294869673),(1140,463922444504735769),(1141,140202833838268),(1142,1112492474403037332),(1143,9224218766916404510752),(1144,136905774579798),(1145,756688860037414952),(1146,900804048113434676),(1147,1116976830227611700),(1148,262470492037476332793191841836),(1149,140754200223928),(1150,103366442524819),(1151,896315842521899142),(1152,14765711508),(1153,572008835561603134),(1154,4161011729),(1155,12818186272),(1156,1044947826982305928),(1157,1108003719927636103),(1158,572010484829069337),(1159,8117450201325408387220),(1160,140204444549304),(1161,15905398801),(1162,1044936279962443912),(1163,3557179428),(1164,9408852891972372971662),(1165,123709488152726),(1166,69825498669118),(1167,999920078253867162),(1168,810742502202318997),(1169,17114603708),(1170,1153061707440586905),(1171,69825901346878),(1172,8523301086745796616327),(1173,1121531562716111001),(1174,1040445326731427912),(1175,12012797974),(1176,3557179412),(1177,434196),(1178,1008921229187940551),(1179,454896551270359060),(1180,4026966036),(1181,434201),(1182,47833453740057),(1183,8523218976),(1184,905307647808536721),(1185,4161085472),(1186,8523161632),(1187,139654017458350),(1188,17114800312),(1189,10805018672),(1190,12818587708),(1191,311992929939422362203222278210),(1192,135254830145686),(1193,8523235366),(1194,1044961022799282309),(1195,454896551270432809),(1196,9482734463653950931092),(1197,6510051345),(1198,1044961022799585444),(1199,12818202662),(1200,572010484829143110),(1201,53332622778400),(1202,572010484829069344),(1203,69825498636361),(1204,90712930852902),(1205,108307264643142),(1206,47833453846550),(1207,8523620400),(1208,8523595798),(1209,53330475089945),(1210,572013784035156009),(1211,8523620393),(1212,3557163040),(1213,4161183782),(1214,1153061708850118878),(1215,56631627259945),(1216,1053946228801650850),(1217,454892702644117542),(1218,15905456176),(1219,109406776270916),(1220,67103426624814250410000526),(1221,11207589910),(1222,4026966052),(1223,7248412713),(1224,7674638247921714266145),(1225,4685909891720273322016),(1226,1044961022799618244),(1227,463926291520200745),(1228,9371945884229978734734),(1229,436889300592959505),(1230,53332488560672),(1231,616568497283720817802066059390),(1232,633902378211967181993612247202),(1233,2751774728),(1234,328785314934104086),(1235,436889300727308313),(1236,360328107062009881),(1237,53330340872217),(1238,3557081110),(1239,572010484829044761),(1240,29139205824520),(1241,140754200363239),(1242,83015275585544),(1243,53332622442513),(1244,114905475416096),(1245,1787965337157812228),(1246,69825498259481),(1247,122602056712224),(1248,184665178586136593),(1249,328801260268757017),(1250,83015275585556),(1251,11878776864),(1252,8523833382),(1253,8634116660276118233255),(1254,436899746289025041),(1255,53331213467716),(1256,56628137549862),(1257,9408965512754617892927),(1258,1157562008733728868),(1259,55528894308390),(1260,66498336498684085033828500),(1261,53332622835737),(1262,756683907134595081),(1263,69825297104934),(1264,47834259308569),(1265,9408965512754617868478),(1266,1153061708313141311),(1267,17593863831559),(1268,81915763957782),(1269,1153061708850118846),(1270,12818104342),(1271,238708374114467845),(1272,328780366661976069),(1273,108308405493830),(1274,4026794001),(1275,572010485164728393),(1276,499952891260706848),(1277,121502545084448),(1278,29139205824534),(1279,572010485164728352),(1280,125908846542981),(1281,4026867744),(1282,328785314934104084),(1283,9371909852130196578344),(1284,1148553160883421371),(1285,53332488560665),(1286,62870046267194771252543621),(1287,7416419872882147139732),(1288,1121531562716209305),(1289,1013430876867526816),(1290,328789163828887577),(1291,4026925081),(1292,14765162565),(1294,15905701936),(1295,14430011540),(1296,10805035068),(1297,59380406312996),(1298,12684795957),(1299,495452589698629654),(1300,1040449724912705683),(1301,69827176489054),(1302,1121523316177813670),(1304,9076811512392852299974),(1305,1040455223679312073),(1306,1108003719121903763),(1307,135254360244374),(1308,14161494171),(1309,1148555360443572414),(1310,269902968825080357342314709038),(1311,60480052568102),(1312,1121531562515046584),(1313,139654017376430),(1314,463922444504735782),(1315,136904701452472),(1316,60480052314153),(1317,69825901150249),(1318,828754151395762311),(1319,53330475032601),(1320,6789217058628868055173),(1321,69825901150270),(1322,828761849185206425),(1323,1153045213423935648),(1324,140754266464317),(1325,71335072956956809935364245),(1326,108308271325257),(1327,13154549853),(1328,120956212289669),(1329,136904701681848),(1330,846777897163571353),(1331,40136738152465),(1333,140753327890620),(1334,8117513229724589768740),(1335,4161241129),(1336,9076843046387410083975),(1337,115461875736729),(1338,1022420481855627428),(1339,108307264643080),(1340,1022418282630906004),(1341,8781690634858913120422),(1342,118210654806169),(1343,1013430327111630998),(1344,1143993478645424169),(1345,103907406004244),(1346,8191210148874247389329),(1347,69825901232176),(1348,572013782424223761),(1349,17181581517),(1350,69826236964912),(1351,59378527240209),(1352,56631627399206),(1353,463926292795432998),(1354,97318457376933),(1355,8781650092015966797969),(1356,900803498022150168),(1357,15101214868),(1358,15101255828),(1359,136904768676024),(1360,8117382633035467374724),(1361,9445858995953563566290),(1362,140203035205842),(1363,22542404493329),(1364,120960373129285),(1365,8523395679379461947524),(1366,6493974569610130817105),(1367,12683968544),(1368,7047444454062500708488),(1369,846777897163571333),(1370,53331213451272),(1371,130307430383781),(1372,9445845480204194480309),(1373,2150190453584585897409895756611588),(1374,1153061708849987774),(1375,77379665161529163200766120),(1376,1787965337627713540),(1377,69825901404201),(1378,15053020599039849799746),(1379,129757137567923),(1380,17593863831557),(1381,60480052568105),(1382,56631426072617),(1383,9445881521099733065823),(1384,876592),(1385,9999654948),(1386,968371786755506323),(1387,4160929811),(1388,4160954387),(1389,69825498669088),(1390,140754602877118),(1391,9445881510103007027406),(1392,1153046861549912131),(1393,5570543638),(1394,140752253845691),(1395,7674777876553801015436),(1396,108313439215748),(1397,1026932878649893029),(1398,586852494772573226141796941972),(1399,75869171947291624485150782),(1400,56631627399209),(1401,140204444328124),(1402,64987400661665223802036359),(1403,7674777890300112208007),(1404,1148536116574019785),(1405,14094541001),(1406,120960373399685),(1407,1117015317564457080),(1408,1823994134646661126),(1409,127008023060630),(1410,69825901404230),(1411,8523227183),(1412,27490542338055),(1413,1144034165945630846),(1414,15905701968),(1415,876624),(1416,59380003897423),(1417,609136020754357694537387278470),(1418,118211393142934),(1419,9408965508355497582782),(1420,1117010915222388856),(1421,69827176046639),(1422,74960337607122626161082516),(1423,127008492937417),(1424,2804229396311583113222),(1425,7181475876),(1426,131404324577447),(1427,3288719382),(1429,127008492937366),(1430,5030503101870477696266551345455112),(1431,56631425687559),(1432,56631627210784),(1433,59380540940324),(1434,463924644199129120),(1435,97926976340412981831827460),(1436,59380540940356),(1437,980480551227314684194674253890),(1438,2150158270771006118223683948429316),(1439,9445723861023552995476),(1440,8523702366),(1441,8523595835),(1442,59380406452275),(1443,311992929939435873002104389698),(1444,3726683708984293662752),(1445,131398552559657),(1446,9224493560170953719986),(1447,56631627014151),(1448,178283313818643190094904737796),(1449,120960709066900),(1450,12684083232),(1451,12819341344),(1452,140754267373677),(1453,15053034108739421585474),(1454,9408852908469007302810),(1455,17593863929875),(1456,22542136057863),(1457,1026940575633997924),(1458,454889953395154949),(1459,14765670469),(1460,225202523840102409),(1461,90712930852872),(1462,5030503101870477696321527396769800),(1463,118207567093831),(1464,118210788319255),(1465,90716957876292),(1466,7181475908),(1467,69826370846779),(1468,579421832775745762476176982148),(1469,1819512527466668073),(1470,314468809833471633322033012780),(1471,981902380337037398),(1472,9408843900169905340502),(1473,360328106927792153),(1474,3154452512),(1475,9408947493957323702462),(1476,1108007568553853078),(1477,4161232928),(1478,15089828501747556081668),(1479,16846127300),(1480,56631627382820),(1481,1117014218254172280),(1482,56631627472937),(1483,8560329699926614810760),(1484,1026936177184374916),(1485,9150490359409638965264),(1487,122602056654880),(1488,70730573144651400432124101),(1489,70730573144653599589597332),(1490,122408425186410819356295234),(1491,119688342092277903713206338),(1492,436900846203641888),(1493,131400163115070),(1494,12913288357382778961998),(1495,4161183776),(1496,140204444582076),(1497,88255311515560969450618884),(1498,103366442524835),(1499,1130504673687797908),(1500,9076798001593969074199),(1501,609136625549340423124380074134),(1502,9371914346387263750270),(1503,118210990350469),(1504,1108003719927685318),(1505,1108003719927685321),(1506,108308808376356),(1507,8560226109437932347527),(1508,74357498236005667501834374),(1509,74356870952116169260793888),(1510,15436906723),(1511,115461875736723),(1512,56628070391844),(1513,8154348193072454975652),(1514,131407076245695),(1515,1153061706366836926),(1516,10133946406),(1517,14647174186978827886598),(1518,1067478469435760772),(1519,1819524075560099884),(1520,463914747386470468),(1521,12027664488512367419431),(1522,6912622639),(1523,56628204453895),(1524,17614360195764927892965315670062546948),(1525,7248584771),(1526,9482509260580891861140),(1527,140202431144134),(1528,4161232934),(1529,1076488417469587590),(1530,8117472710526579810452),(1531,88859811269304740122779671),(1532,8744788136213368578196),(1533,905324690909896837),(1534,9445746397715132653728),(1535,136905708282040),(1536,140204444491960),(1537,828750302635278483),(1538,8449455562006065258644),(1539,15101100180),(1540,77380476894854341514068165),(1541,846777897163423897),(1542,5192928283521803745930055792517254),(1543,74960817064825511073480744),(1544,1044961020786016365),(1545,130298906689604),(1546,6789217058628868120709),(1547,59380137852945),(1548,63778253305456582278062212),(1549,53332488224785),(1550,74357424376962982666748038),(1551,9187514494832574906515),(1552,828750302635163783),(1553,101165338599559),(1554,56631426146377),(1555,8117382636884496425108),(1556,1049447026616762533),(1557,828750302635262087),(1558,8560194581487600410695),(1559,1126025815689494701),(1560,1121526065091354820),(1561,815243901531111464),(1562,1121527164602982497),(1563,51682885648409),(1564,572008835561693263),(1565,140204444467390),(1566,9445854463213723517081),(1567,125908847050953),(1568,55528894308372),(1569,9445764411012855275668),(1570,15101214916),(1571,9224480049372071608498),(1572,14765670533),(1573,53332488618009),(1574,7268863942938726662278),(1575,53329870921750),(1576,53327991848980),(1577,140203572076764),(1578,1040449725517054102),(1579,17114693857),(1580,1153045214564941977),(1581,454892702778163205),(1582,14430085268),(1583,15101255813),(1584,572013783363952665),(1585,6510157891),(1586,1013411081497002132),(1587,887310291930628229),(1588,1153045214430625945),(1589,1013431976714698897),(1590,1013430876397371487),(1591,5903647236803349586053),(1592,69825498636355),(1593,463893304023654407),(1594,1639370194458124332),(1595,74960042400666252867698824),(1596,51682885287958),(1598,1153061707440586897),(1599,70125593482758460514418760),(1600,125908175888532),(1601,4161142809),(1602,8560329699926145007752),(1603,1153061708312993982),(1604,1013430876397756576),(1605,8523235350),(1606,1044962122512498852),(1607,1062977070777835684),(1608,9187325324955051303060),(1609,135254830145734),(1610,2150190453584290749503065928286212),(1611,1108007568553951367),(1612,130307430326444),(1613,999917328668999815),(1614,122060220784775),(1615,8523259926),(1616,136904097587335),(1617,8523825255),(1618,628947897455209185317934907527),(1619,75264266387692935362191528),(1620,9076838537839242788999),(1621,8523726942),(1622,76775608134141813517041800),(1623,6308945987),(1624,1153045214430625887),(1625,1153045214429700177),(1626,1153045214430625999),(1627,77380439965332999029547156),(1628,123709756727450),(1629,77380661420849021262217422),(1630,77380661420850670529659086),(1631,47832916992025),(1633,69825901010985),(1634,47830903496712),(1635,1157532868723253401),(1636,69824827269145),(1637,8523669571),(1638,14430085321),(1639,74357129229057803783684231),(1640,141303889002623),(1641,7382573073),(1642,1108007568822427783),(1643,1121531562649125033),(1644,1153058408234393753),(1645,7382630441),(1646,1148536114896076968),(1647,945863680397541408),(1648,1148553160883445982),(1649,9999712309),(1650,139654017433777),(1651,8449455565305607004329),(1653,4161183792),(1654,56628204609558),(1655,71335183677961894102401192),(1656,981897982155882520),(1657,67103426629303556386209934),(1658,140202833764542),(1659,8634089656273023344775),(1660,51682885484569),(1661,77380476881336393859973282),(1662,83019436843090),(1663,125909182636233),(1664,16040902799),(1665,47834259144711),(1666,1044961022799421613),(1667,689133216292995105),(1668,572010484829143062),(1670,828761849185247365),(1671,140751247286460),(1672,122601385639958),(1673,631424986976139899957829845014),(1674,184665178586120209),(1675,123709488013465),(1676,125908511432852),(1677,47830433603591),(1678,950360688592978068),(1679,463926292795433001),(1680,463922444504473622),(1681,140754602876991),(1682,14610393324560650289196),(1683,16778010641),(1684,47833453633555),(1685,463918595274121235),(1686,1049450876786745509),(1687,495452590436966473),(1688,8486511172589284270176),(1689,495452590638293065),(1690,47830433693704),(1691,139654017458353),(1692,9371914347487110922366),(1693,311992929976338370547801489474),(1694,463918595878494230),(1695,55530907869257),(1696,8117513257767505510534),(1697,5838782483),(1698,427885400209014792),(1699,77078245480481981489201327),(1700,6789122479188067025031),(1701,1008890439305035872),(1702,30225949706249592599789572),(1703,5369094183),(1704,33249149793584996378312770),(1705,122060220457095),(1706,122060220211335),(1707,127008694263955),(1708,2150185511497016057562679470309412),(1709,69826371084375),(1710,8302034716959037333646),(1711,69826370846742),(1712,252563344724350999821138575364),(1713,2576128491667288936085707345477676),(1714,8634089656273022886021),(1715,124809335308436),(1716,147019596829555599771721415410340885545004),(1717,252559716987521837668862312452),(1718,262463237744553761983627837444),(1719,55617081717386495296479377),(1720,7416352309540343185424),(1721,122060220711065),(1722,178283314408939000453610389508),(1723,1319590975911280644),(1724,2028404386586195586886435954900998),(1725,140204444598494),(1726,60479649685552),(1727,136905774579814),(1728,1008926177124515936),(1729,262470492037476332790507159556),(1730,1819512527600820256),(1731,60480052051990),(1732,8191322730618124664967),(1733,549710364806472495737670254724),(1734,12685050031),(1735,8523669598),(1736,119687567288493311217205314),(1737,120959769190533),(1738,990907379897245829),(1739,454892702644117512),(1740,11207688214),(1741,6510313552),(1742,963883583378350217),(1743,391853302507315220),(1744,10805035056),(1745,56629010014249),(1746,828750302635253896),(1747,56628070391816),(1748,1121522215726686392),(1749,9187514498681872695496),(1750,11879309344),(1751,56628405936150),(1752,463918593932075033),(1753,1112492474403037348),(1754,109409930633317),(1755,463926290513526825),(1756,216195324652494865),(1758,60479649480721),(1759,7416419879479820943513),(1760,1071984270166507591),(1761,11073396786),(1762,53331683287072),(1764,90713736257556),(1765,1062975421308764293),(1766,51682885648403),(1771,11073454133),(1772,572013784303591497),(1774,6510051376),(1775,7342691439533838475398),(1776,69825498636313),(1777,328789163828871193),(1778,122407539720160235898421252),(1779,262470492037476332793527484460),(1781,1148548762367172830),(1782,47833453936665),(1783,6510190624),(1784,69825901289513),(1785,8523317280),(1787,11879309372),(1788,69826371133527),(1789,69825901371479),(1790,262470492037476332793191866414),(1792,77680273127308999441719444),(1793,105009870405657),(1794,59378795880496),(1795,12684083248),(1796,463926292795170823),(1797,12684615712),(1798,8523726907),(1800,6815127335798129937043953392230409),(1801,1002751380609958807027170033670),(1802,262472608100405034161413668908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739529,get4 s2739529 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739529 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28fa3a5c8eb1089 0x2eac25647958436 0x1fde1678ad08fbb 0x20361e181fb11f1) (w 0x1acc59f860516e5 0x9c01682269053 0x17ec2fc86549083 0x7241ab82fa8bf3)) (q (w 0xb7c0e48880909f 0x219630885aa90b7 0x19a42dc1cf10b5 0xcd4360486d816a) (w 0x15fc32a48798d1e 0xb1c16087248aff 0x22061a88dc8858f 0x137a50dc6951615))) (q (q (w 0x1ae41c84a2f8236 0xe4618f831d03fe 0x1c61df807107e5 0x15fe35b861b0afd) (w 0x1ade339862b19c1 0x88a534c11b15ad 0x350c37780310056 0x2b5e0ff83c88447)) (q (w 0x2602136c0a904d9 0x2a44d049818152 0x5605480149343 0x7a00dc0a90035) (w 0x2a45d1401f8152 0x2e760548ba09653 0x33ea5bcc0a916f1 0x2a46534ba18152)))) (q (q (q (w 0x2eae0548cf69747 0x272a63dc0a91ac9 0xa6431340a98152 0x1dea4e5c63f0c8e) (w 0xda43944ca7802a 0x33a65be8d3a9983 0x15bc355849d0c2d 0x33de36b86931182)) (q (w 0x33ee24e84971615 0x5400f801b0ee9 0x340e16f8d029a17 0x329e00f801b194d) (w 0x359600a801f0ec1 0x64a6ddc37504d9 0x49405f8cf399e6 0x32362ec8c8c9b8f))) (q (q (w 0xbd46bc827106fd 0xd4c1ab87289b93 0x37461df84de9b9f 0x374e0e181bf0621) (w 0x351a6eac3750d9d 0x1b3a6a3c67306ea 0x4746e84ddb8c32 0x32360f38c8c9ba3)) (q (w 0x76a6f4c0b90195 0x1a41644df58e22 0x19a164c1410ac6 0x1aca6ffc209017a) (w 0x71c2c74e0f850e 0x386623e83f69c2f 0x386e2a685551b01 0xe126b2c01b1ac9))))) (q (q (q (q (w 0x81a70ec3690586 0x2346a44e1f8536 0x388630285949a93 0x388e104808d0495) (w 0xfca712c6230d7d 0x389e1df84df0096 0x1902714c27905e9 0xb7c2fc4e2b8c46)) (q (w 0x1ee63dc85ce9c5b 0x290c2e54e2f8bba 0x22ee36a88ba9c63 0x1b9a719c0230dd5) (w 0x49441841e383c6 0x12843f44e358242 0x6a44e64e378936 0x38ee08c813a9c73))) (q (q (w 0x206435584410ae9 0x38f634986d70a8e 0x9b271fc54d0fd1 0x18145634e418dce) (w 0x29d47204e43861a 0x954153898119ce 0x4944594a7584a2 0x11046344ce7811a)) (q (w 0x2ec2720c8190d56 0x172a722caf30c2e 0x29d2723c6bf0c32 0x35aa53ac1e7122a) (w 0x392635f80750c46 0x4ea66bc66f19ad 0x77c1364e4b8336 0x3936187831505d2)))) (q (q (q (w 0x393e30f82030b69 0x1b4a728cd4f1ad5 0x68c44a4e538c5e 0x1542d88d60912b) (w 0x37aa72ac9e10d7e 0x150c3f44deb8c52 0x155471f4e578a72 0x38ae1618e2a9c7f)) (q (w 0x35aa72cc06f0279 0xedc26d4e5b823a 0x103c23383e69cbb 0x18642564e5f8816) (w 0x30461cd8c109cc3 0x1dc2731c6590b51 0x9b2732c1250242 0xd946f34e679412))) (q (q (w 0xa9e15382169bcf 0x1912734c25504a2 0x1a1a735c47d057a 0x14a443e4e6d8bc6) (w 0x39c60d28c1a9cdf 0x1fa24fac1a313e9 0x19bc7174e738a72 0x39d61028d6c9c5f)) (q (w 0x2412730c3b71cc1 0xd5c0ed4e778352 0x1bd20edc2f705f2 0x14743f442f98e26) (w 0xda46b647138a2a 0xf8c2e94e7986ca 0x217452b88429cf7 0x305e1698c1694af)))))) (q (q (q (q (q (w 0x27aa660c3651981 0x39f6339862b06ea 0xbea73fc61111bd 0x6a44db4e818052) (w 0x3a0e5218c34936f 0x3aa742c2d31511 0x73442d40eb8cba 0x3a1e1e785ce90b7)) (q (w 0x2662744c5db0d01 0x3a2e316847508f2 0x1a4c36584751579 0x1e6e3cd8bc89d1b) (w 0x34524e0c1a51381 0x213c3e34e8f834a 0xbec3ec87809d23 0x1f662f086808f03))) (q (q (w 0x2682749c4990811 0x2af41ba89811cfe 0x3a5e14381ee9d2b 0x245274cc0610b9d) (w 0x18ac2e54915814a 0x3a7671885ce9d37 0x28aa74fc3cf0959 0x6c3b64ea18c92)) (q (w 0x3a6a751c01f002a 0x3a6e339826d0152 0x20a4cac3a91329 0x7dc7304ea58352) (w 0x36ee1b98dba9cc3 0x3592753c63313d5 0x125c65a4ea98a76 0x3aae0fc89d6996b)))) (q (q (q (w 0x3ab62a685551d45 0x33ba757c54d1ac9 0x341a758c6ab0cbe 0x10cc3b24d07821e) (w 0x373c0fc86f09d67 0x1b409f4eb58dd6 0x3ae608986ea9d6f 0x206275dc1a71409)) (q (w 0x3a347534ebd8882 0xd0e1a183609d4f 0x1b9a75ecebd0d55 0xfc2707c6111c1e) (w 0x147444c4ebf890e 0x6b436d85790aee 0x85630e82149d83 0x173a739ce730ae5))) (q (q (w 0xae473d4ec387ba 0x2ba215cc0c3017a 0x19c45ff4ae98082 0x6f633b81bc9cf7) (w 0x238221ac4351641 0xc8c6df48e18646 0x2eee33b8bba9643 0x35825a8c00516a1)) (q (w 0x2ed47264d61871a 0x36fe00b8dc6976b 0x3a2a60dc1a91835 0x17d451e4dc78c52) (w 0x8562fb8214947b 0x2742158c2b10571 0xe3440642b98406 0x115e22b8c38871b))))) (q (q (q (q (w 0x1a22406cb231ab1 0x196c26484471812 0x1a1432b851b0d56 0x108c6df49d18db6) (w 0x30e60cd8a049647 0x2e826acc6db0305 0x1a226dfcabd0d6e 0x25d442a4e4d864e)) (q (w 0x360e03b8d829d17 0x762762ceb30c89 0x1ec0a04d779aee 0x17844344ec78346) (w 0xd8c6d14ec9908a 0x1a5428a8e409d97 0x12b423686349d9b 0x8340338dff081a))) (q (q (w 0x23c2064dff87ae 0x3b4650287f89d9f 0x3b4e2aa8629152d 0x189a4c4c3751311) (w 0x1ef4739476f8ede 0x1c4c2a18bfc9ce7 0x1b5c4218a571ce6 0x83c516471390ba)) (q (w 0x7fc4d14a5787ae 0x1b543368e949347 0x15541ba8e5297fb 0x39ce24d85749ca7) (w 0x4fa154c2a90d9d 0x24444224e959a36 0x2ed64c08bb49dab 0x3b5e4ef8e610d85)))) (q (q (q (w 0x32224b0c52912c2 0xdac4b04c89892e 0x3b6e1eb83949db3 0x9b276ec15f0a15) (w 0x1aba572c98115ca 0x14bc6b04edf8cbe 0x3b8e0878c9e9dc3 0x4ea3c0c1cf0f01)) (q (w 0x75c3e14ee58226 0x1afa0eac1d505f6 0x1b6c3404ee78d16 0x3bae3fc87ef1dd3) (w 0x22662b98a8b1131 0x2fd2776c6951031 0x65414586a30086 0xeac4ae86810b4a))) (q (q (w 0x6540218c069ddf 0x16042eb83ab12ba 0x378e1678de29de3 0x3bce28b851f1ac9) (w 0x134277ac50d1339 0xecc4aa8ef78086 0x1a4c40a88a09df3 0x117622e8d60902b)) (q (w 0x3bee28b851f19e1 0x17ca77ecd7d0f4d 0x21143cc851b0946 0xdb471245f390be) (w 0x16042eb895c9dff 0x183c1d785aa9e03 0x2e4e28b8b929e07 0x18fa782c5dd0d01))))))) (q (q (q (q (q (q (w 0x15346534f07890e 0xb2c5ef4f098aaa 0x16040f489549e17 0x3c3e6e781d49e1b) (w 0x3c461aa835b0e51 0x3c2e1c08f0b070d 0x181c1ce84870875 0x14b425884fa873b)) (q (w 0x105c3038f068877 0x34fc3a344fb9ab6 0x3c1e26e88750962 0x36fa789c43d0769) (w 0x1a4c33986d70a8e 0x1d0c243827c9b7f 0x21b213ec4d90a5a 0xdf43c3486d8112))) (q (q (w 0x392469a437d86a2 0x37b41df832114d2 0x1e1e08c8897000a 0x357c30c8dc11bd9) (w 0x366608c8d990232 0x8642d7836b0f0d 0x4ec1bc89388f0f 0xde608c82df063a)) (q (w 0x20146e0c51b1b7d 0x39263df811918a2 0x1e1c1bcc3791022 0xdac2ef8d988f0f) (w 0x1e1c1bc8cc91002 0x12cc2fc872086f3 0xcd41038d6b0e36 0xa6c0148d1b04ee)))) (q (q (q (w 0x32fc18f8d351272 0x46400282df0542 0x31e473088d88f0f 0x2da43c34e61935e) (w 0x2da608c82df0542 0x20442518c6d12e1 0x314472488050a36 0x1e1408c813b032e)) (q (w 0x1f946cf80791002 0x16bc1bc8d3516d2 0xbec138838686f3 0x4647304b6986ae) (w 0x3a243f54d358a52 0x60c41c4e498cde 0x3a2621688f89cc3 0xde61bc89330f41))) (q (q (w 0x2586294887f12c1 0x47418f805509c1 0x327c5fb86f09e2b 0x18a477d8ba09e2f) (w 0x148461d8d7b06ea 0x3bee36a86930f3a 0x119c2538c7b0769 0x1a2c7234f19887a)) (q (w 0x29b2723c6570cbe 0x6c1f14f1b8cc2 0xebc2e785cb08e2 0x1a5c34a84cf0152) (w 0x17642c086570cc2 0x1ffe0e787fe9e3b 0xe4a78fc2cd044d 0xebc215801b003e))))) (q (q (q (q (w 0xe5c2674f218766 0x6c00a8b9d003e 0x69c1c04f238856 0x11f450c83f69e4b) (w 0x141c41087a49433 0x3ca60278d609e4f 0x236403f806d08b9 0x3ada22ec13f09c2)) (q (w 0xb42c848d9822e 0x35ac4038a3d005e 0x14b42ec865105ca 0xc741908a691c4a) (w 0x25c46cc845f077e 0x225c00285af1bda 0x164610c811906d6 0x3c9a4b0c36b12c1))) (q (q (w 0x177c4b088050a36 0x1efc07685911002 0x1f9416781688b23 0xcbc664836b0b22) (w 0x7240da459186f2 0x37446b54961839e 0x1354190852f1caa 0x1408c8ded19f2)) (q (w 0x1b6c2cc881c99f3 0x12e421583949ba3 0xf5c1d683a70976 0x103420784cb079e) (w 0x7041cb4e558bb6 0x199425d85cf14e2 0x132c268803b07f6 0xfee33785db1caa)))) (q (q (q (w 0x259440085db1a69 0x3b46e88805033a 0x164666483790b22 0x258272ac4b91e41) (w 0xde24b0c00505be 0x141c40e4eb781ee 0x2872793c6d70a36 0x2d6c4e54a1d8546)) (q (w 0x389c37186ef0ed2 0x1344265839b095e 0x123450589630a4e 0x2e41ba82ba8ed3) (w 0x149c79449cb85aa 0x35d2713c4dd09be 0x11ea794c0051a36 0x3cae05d83cf0932))) (q (q (w 0x3cb631485551af5 0x2a5c1b182610f09 0x19cc31483cf0da6 0x12bc713813e9e5f) (w 0x389e40083a7099e 0x20841d6815d0ef5 0x12e43e784cf0a16 0x389c7848f2f194e)) (q (w 0x370440286930b5e 0x57640087bf0232 0x5a45b08b011981 0x2086167838706b6) (w 0xcbc3b4815d0fca 0x1ff440580ed0b5e 0x6741bc80f501de 0x16444088dc1100a)))))) (q (q (q (q (q (w 0x20020aeceb70f7e 0x39dc3c28a0b1e56 0x18a42aa86d306c6 0x143428b851f194e) (w 0x2014339869302ba 0x1efc2c888111b82 0x147c653415d9d6e 0x18143e589ea8ed3)) (q (w 0x1a4c3df88b11742 0x1da23e5c48d1022 0x39f43e588b18a2e 0x200433c86731e5a) (w 0x201440886d50306 0x164475b815d1ba2 0xd820aec37901da 0xec0664345868a))) (q (q (w 0xb0c6b545918082 0x1424378811d059e 0x8dc2e447cb993e 0x1c7478b42378ba6) (w 0x86c1034e278e4a 0xd640b482f5160e 0xb7c00286e30e36 0x3ec784c6f106d6)) (q (w 0x16bc64f811d0236 0x1edc0ae87a106f2 0x182c6924f1782ba 0xb1c24386470c8a) (w 0x3c043d642c78e8e 0x3732692c1c7039e 0x2b6c59d4dcd8966 0xe0a59dc4310ac6)))) (q (q (q (w 0x47406b8eb50342 0xb3c1b58c9f1082 0xb3c0c04383800a 0x5743ce8dc08303) (w 0x149c1e44f2b9e2e 0x35c39c84dd09be 0x20c5a886f30966 0x21041108227009a)) (q (w 0x1e7c6928d27059e 0x1bce28888f88107 0x149c291829706ca 0xe1c1c0856504e2) (w 0xd640d082f512c6 0x1439cc48d05be 0x3cbe3d587b11a4b 0xaf41698d7104a9))) (q (q (w 0x68417a8387038e 0x20c3d085df06b2 0x16bc1978f2f0f4e 0x1eac78b869306f2) (w 0x5743d082df1e56 0x3bec0d085628107 0x37443d58d71891a 0x60c3d3837901da)) (q (w 0x5740418f170daa 0x181423e898e8107 0x3bfa0aec6ab0af2 0x11dc2b843798c9a) (w 0xecc63d8f23141a 0x12e426883b10082 0xb4c3c14a0d8996 0x6c44bc8c7b859e))))) (q (q (q (q (w 0x3cc3754efb832e 0x129c1db886c9e2f 0x15c423e843d07e2 0x3cae1cd83e91646) (w 0x1ee26ffc5df1bfd 0x6b40a781bb0492 0x196c26983970382 0x26445f41bb8cca)) (q (w 0x6ec04688be8493 0x20c54d84bb0492 0x31920ddc32d1186 0x6ee04181bb1186) (w 0x3cac1a48a390991 0x92605a8d5d0326 0xedc12485211205 0x1c143c2424990da))) (q (q (w 0x20446ff88010492 0x1dec0a5832d041a 0x20441b58101020e 0x1e1463d85048493) (w 0x9240aa8c23011a 0x404083877b0a36 0x6b4408836b0106 0x1dea124c1bb0106)) (q (w 0x53c0a8803b0672 0x2a6c60384bb035a 0x6ee04181bb0492 0xcb2124cc9f0ee1) (w 0x540ab846b046e 0x15c421e82490076 0x137426f8521076e 0x301c087851b035a)))) (q (q (q (w 0x12ec33284af0cb6 0x20c4618a9b0972 0x10f4235801a846f 0x20c09282368493) (w 0xdf41bf42378376 0x1e141698491070a 0x312450688010cc2 0x4943bd81071b26)) (q (w 0x146c1b581ad0242 0x20c0dd82371022 0x24e407d87ca8377 0x327c08d8359046f) (w 0x327c08d82368673 0x142d78338846f 0xa6c395434990be 0x350c5348dcd0722))) (q (q (w 0x310442d84b30236 0xa8449c827705be 0x9dc08e8b0884ef 0x1bac2bf427785be) (w 0xc7453481fd09ae 0xdbc19b8b7710f2 0xa8462081cd04ee 0xd2440241cd85be)) (q (w 0x3b43c041bb8376 0xd26511895684ef 0x1e043c480ed1551 0xbd40168f0886fb) (w 0x31121c8c2df1272 0x2a2c330857f876a 0x5242ea85791c82 0x146c36d8d59020e)))))))) (q (q (q (q (q (q (q (w 0x19bc6e889d11dd2 0x216e1948cd68f97 0x21b616783590a11 0x201442f885b0fde) (w 0x21e604181bb0f96 0x37340fe88411e11 0x2d0400281cd0de2 0xb7c4ab41cd859e)) (q (w 0x288e07d8c5a9207 0x145c554c4b90991 0x316e08c8c4e9613 0x29b2632c19d1c75) (w 0x2702536c4af0c9e 0x2f4c2d549c18232 0x10ac25c866a97a7 0x33a6ffc1c3038a))) (q (q (w 0xd0c7224e418162 0x3c261b982ee9c8b 0x6c1cb810d099d 0x3c84215801f002a) (w 0xdd45d04f2b8c1e 0xca43424f2f8d26 0x31245ee84c89e63 0x29644ab4f338d56)) (q (w 0x3cca52cc2df0b8e 0x34f279ac6570cb6 0x3cde0ff831f0ca6 0x2f7261ec3271879) (w 0x111c2684f39801e 0x3cee34988a11032 0x27b60ff89ed1875 0x3cf62d58921099d)))) (q (q (q (w 0x392a79fc55512f9 0x147c6c04f418232 0x34cc3d34f438a2e 0x346c3754f458f5e) (w 0xc7a7a3c0f101f2 0x1634328857d1ad6 0x3bc68d84cf0736 0x4ec09f80ed01ea)) (q (w 0x3cbc3674f498232 0x3d361de8dec9e97 0xda41b28f470e51 0x32fc20f813b027e) (w 0xed27a3c2df0232 0xc8c60386691a1a 0x3d3e28d88b70212 0x15fe28d8c490afd))) (q (q (w 0x3cea7a8c619190d 0x31127a9c51b0212 0x7fc49e4f55872e 0x2d7445b83449eaf) (w 0xd1628d88eb0972 0x2d760ff83bd1279 0x2f5c44988b70685 0x3d662a1856f08d6)) (q (w 0x18b410783dd0ba5 0x1a4c75e89249eb7 0x344455e4f5d8a36 0x3b4267865b095e) (w 0x46465f893906c6 0x289c1b18dda9a23 0x3d7e08c8ded1bb7 0x36341a186330d9d))))) (q (q (q (q (w 0x3d8e32d84ce9ec3 0x210a7b2c0db0219 0x12742b74f6796ba 0x3cec13b88049ed3) (w 0x9de3f78855187a 0x20147b5ce7d15c9 0x46479b88571b2e 0x1f4413b87ab00fe)) (q (w 0x1fbc167881510aa 0x4640cd89fc84ef 0x1a0479685ec93fb 0x33126cbc66d1e62) (w 0x66c3f78f6d80fe 0x201419289489edf 0x15fa7b8cf6f13fa 0x19846224f738cc2))) (q (q (w 0x29ac3578bdd1eeb 0x146c7bbc3070216 0x3af45458f729ef3 0x195c7744f7b8a36) (w 0x146c65b8a9a9efb 0x1abc2ce8f74996f 0x31127bac51b14d6 0x146c7908f2b056a)) (q (w 0x3cae2158396856b 0x146c3578f751ef9 0xd0c6c68ea69efb 0x3dfe28d88eb102a) (w 0x13826f5c5431bd5 0x3d7e08c8f5f0a42 0x27aa05fc0bf08f5 0x1634797839b1ec6)))) (q (q (q (w 0x255a7b1c6050d52 0xc6443f4f8186b2 0x2916522888710fa 0x1fea7c1c87910ad) (w 0x1eba7c2c2df1f02 0x69c6624f87833a 0x21f414f8bda998b 0x21fc36189df1676)) (q (w 0x25c41b581a1023a 0x134c3fa87fb140e 0x3e261498f1097b7 0x37127c5cf111b09) (w 0xafc1c24f8d890a 0x2e165c28f8a857f 0x1f478f4f8f8e86 0x2e2e1b38b8a9e3f))) (q (q (w 0x30627c8cf11070d 0x3e4e265814f0976 0x22841a886050691 0xd2634981cf0d5e) (w 0xe4a7c9cd931f25 0x3e4c26881250242 0x6743d04f959b26 0x3e661a888829f2f)) (q (w 0x384e5808ee51c25 0x11727c8cb7b1f21 0x1c0008e09022e 0x65a18f911c26) (w 0xd9c35d87951059 0x45e2be83870702 0x2ccc26c821d1521 0x2c04302813b0282)))))) (q (q (q (q (q (w 0x45c1a88f110d66 0x4296852f1c12 0x8761b682be822f 0xafe068828d0069) (w 0x2842578e5d080d 0x10b46f3445d95f6 0x143c6f347959032 0x1f9c3fa82cb0906)) (q (w 0x15842b18431059e 0x20b61a883870702 0x1fec16586930f29 0x148c16787e70fea) (w 0xe1c1c0882d0a4e 0x180a3cac1a106a2 0x1f9c3fa82cb0912 0x148c1678603852e))) (q (q (w 0xe042b085650a4e 0x14340d08351070e 0x356c3a147958f2a 0x264c1c38f0b0c76) (w 0x2d0463885630862 0x1422416c1a10a52 0x20b43ca4993859e 0xb0c788479586a2)) (q (w 0x3304416c3850702 0x159429184890e86 0x114c13781a10ac2 0x112c2868ef30c2e) (w 0x1f9c34988df0d5e 0x1a2c4724a918fea 0x31c62b0850d0d5e 0x2a443fd8a070342)))) (q (q (q (w 0x1d0c7884a9189a6 0x190441982a30a1e 0x1acc35786050d26 0x158c218850d0906) (w 0xe141c387f70ac2 0x1d0c7c84e5d859e 0x190441984890546 0x1abc3028693131e)) (q (w 0x3e6e16787f70d66 0x148c2448ae11bcd 0x1902570c7f70a4e 0x1d9447c8de78546) (w 0x15941ad8ae09f3b 0x149c2918f9b0a1a 0xe1c1c283351cba 0x2a460d08a91059e))) (q (q (w 0x2a44570c52918e1 0xb623cac7950342 0x28420342818502 0x31c63458b589523) (w 0x1aba67ec4af19f9 0x3d6c00d4b8f971e 0x26043178dd49cbb 0x3e7e0ff8d869f37)) (q (w 0x1d8420383d11ac9 0x364c050845d1612 0x143423e83ab0c86 0x258c2b085630fd6) (w 0x143458688a088bb 0x1b3c30186190aca 0x117429085270a46 0xe1c63d838106c6))))) (q (q (q (q (w 0x2c361a887950ff6 0x319427080551601 0xe041658cc118f2 0x1f9c1a88119070e) (w 0x2fa27d0c79f0fea 0x3c41b483650596 0x32fc3f9838701f2 0x1f94041813b05be)) (q (w 0x1e7c08c87f50fce 0xd946e288f8997f 0xe1c1c082cb0c06 0x148c65f89810526) (w 0x1fd45868fa10a4e 0x180e1a887e70f76 0x280c1c3845d18f5 0x32fa22ec3510a52))) (q (q (w 0xb2c70a4b0d9406 0xe1c5a1856315b6 0x117458689810526 0x1eec3fa86030a52) (w 0xd443ca8a030fce 0xab4154445d8342 0x3bc79442a985b2 0x464632813f01ea)) (q (w 0xaa401a81ab0f3e 0x2ec2b2847d091a 0x3bcc3c181a10aaa 0x349c308860f0a1a) (w 0x1fec34988df0d5e 0x19040f085608553 0x237c35786050a1a 0x12247ce41e18d26)))) (q (q (q (w 0x15842b285270a46 0x1c3c62186038a1a 0x16140c0835b1022 0xd8c0f083350fee) (w 0x3192586c005059e 0x180c6218cbf81da 0x16140c0835b1022 0x1edc41983350fee)) (q (w 0xd8c0f08a03161a 0xaa40d082cf070a 0x2b820f0c45d0f2a 0x78622e81e10342) (w 0x196c154c109099d 0x18640cd89eb0f56 0x201422386050c82 0x1a4c1a488191142))) (q (q (w 0x34c222ec2cf10aa 0x3d0c74686731ea2 0xe1c1bf836308ba 0x7843f78855059e) (w 0xda44b0445d86a2 0x3ec1bf82f50c07 0xb7c49c833301e6 0xd4442c880506c2)) (q (w 0x33457485a88667 0x1a40e3857b08fa 0x369c11085b7131e 0x215c2f783bd03fe) (w 0x229405c8e7d1072 0x1eac3c783331302 0x1f4433c819b033e 0x1fbc1678aaf032e))))))) (q (q (q (q (q (q (w 0x11744508605102a 0x2f5a199c1e110be 0x363414082bf0f46 0x3e6c3f782cf06a2) (w 0x67c3c780bb0aaa 0x65c199851f1e86 0x1f4442f82cf155e 0x2a32140c1e10fde)) (q (w 0x3cf215fca2b18e2 0x197c33085ef0756 0x2a3430286ab1d62 0x1bba199c6790b5e) (w 0x88407980fb0402 0x105c3b281c9109e 0x2a346ad86450866 0x264c3f741c98c36))) (q (q (w 0xafc29781c888bb 0xd4422e82808f2b 0x19845ac428183c2 0x321a1bec37d0ffe) (w 0xdfc30c87a386c6 0x1fbc16783590c82 0x1abc7a188df0c0a 0x784140885f0d26)) (q (w 0x67c573878e9143 0x4241984a2b832e 0x3a3432e8ab90626 0x11f4515838506c6) (w 0xa2c14882cf131e 0x1fbc33c8617050a 0x3d0c46f844b0c0a 0x201414086930d5e)))) (q (q (q (w 0x1e8c1bf444b83c2 0x1c5401481dc8f47 0x7fc6d387250442 0x19cc79f4ab98c3e) (w 0xd6c1aa8ab910ae 0x216432086190f46 0xf442054ab9859e 0x112c2c28ab895c3)) (q (w 0x237c30287ef1142 0x217c34986af1e86 0x3e0a225c1e10502 0xb84171802f1576) (w 0x255c3c482fb0c12 0xbc442c881b0ffe 0x2032170c1cf1306 0x186c2be81fb1ab6))) (q (q (w 0x172c1e785f083f7 0xb8e32f86570ba6 0x112c35a81e110f1 0x3d6c546885685f7) (w 0x42c5728d810ef2 0x183c32b86950206 0x3b7c62186050c22 0x1ffe3e886b30d5e)) (q (w 0x367a450c61b1f3d 0x20e41898ab981da 0x19742eb859f1577 0x7dc1db85d3095a) (w 0x160408c8c7909c2 0x167c16e8aba95cf 0x1aec6cc831d0bae 0x1814320861915ce))))) (q (q (q (q (w 0x2aee08c88a110ae 0x112c35a835905c1 0xb860f087ef059e 0x358c084842f1051) (w 0x1abc34588e50662 0xd6c1aa8e2b131e 0x1acc22e8abf0c0a 0xa0442c881b0cf2)) (q (w 0xb8440287ef0896 0x28aa217c1e110aa 0x263c142829108fa 0xb8a22ec6050c2e) (w 0x71c30c822103ee 0x198c34583130d7e 0x1eac084845d0d5a 0x2b0c1c288570336))) (q (q (w 0x21543f782cf06d6 0x2014217851f1e86 0xa0433c885505c2 0x3e0a170c1e10896) (w 0x112c35a8605151a 0x78417887ef059e 0xbec0e4885685c7 0xb8c3598f4308a6)) (q (w 0xa0442c881b05e2 0x7843f782cf0896 0x2a42171c2e10b0a 0x121c41c83ab079e) (w 0x5943c7843b11f2 0xe141ad8355033e 0x114c42c881b06fe 0x263c546885708fa)))) (q (q (q (w 0x2aec3d582cf1c56 0xbee30282cf06d6 0x2ac406181210325 0x1a429084210f1e) (w 0x23947ad8197033e 0x37c442b8385044e 0x1eaa061c36b0fa2 0x2c41b580c31906)) (q (w 0x71c0f581ed04da 0x198c345869717a6 0xbec35686570cbe 0x1ffc286851f1e86) (w 0xa043e882e3100a 0x7843f782cf0896 0x6ac7ca40c385c2 0x1ce449c87eb01da))) (q (q (w 0xd643fa87bb0fce 0x1a4c69387830fca 0xe041658cc083c3 0xb0c4774281870e) (w 0x1d0c14083511e22 0x3e34293852305c3 0x3e543f5848d12c6 0x1fd43dd87e70356)) (q (w 0xb8e69387830342 0x1fec34981e10212 0x1564061867919a2 0xbee1b48f1083c3) (w 0x34c15e8387070a 0x1fac0d580a10176 0x122424687830e86 0x114c291847d1a4e)))))) (q (q (q (q (q (w 0x1a7c77985610aca 0x156406181e10a1a 0x7860d087f50fce 0xd447888a1d0d61) (w 0x6841c38973085f 0x50401281748897 0x76459b417581ea 0xcec19e88ad02ea)) (q (w 0x18f478887290702 0x1ccc22582c30596 0x2b143a187470e32 0x158c4b1850f0906) (w 0x1fd43f384310ac2 0x1224477433b8342 0xe1c22583510e86 0x1f9c7a3463d8342))) (q (q (w 0x1a5e0d0879f0fea 0x2cf40278a6d09bd 0x764725813f01da 0x1c5419e8175171a) (w 0x14446c8841711f2 0x1c6629185270342 0x1bfc399c33d02f1 0x15942448ac511f2)) (q (w 0x1f9c1c086970e32 0x149c3cf81a10fea 0x143419d46978a46 0x1a5a19dc1a10ac2) (w 0x18f416182cb1e22 0x1f9c29387431a4e 0xcec29181a11bde 0x30c33c86dd0d26)))) (q (q (q (w 0x1a5e3fa879f0ab2 0x1fd41c382fb12e5 0x1ccc1c042fb8342 0xb0c16588f91e22) (w 0x1bfc34b850d05f6 0x149c2918743082e 0x1a4c6938def0676 0x6840f0879f0dba)) (q (w 0x1f9c2ac80c30cf2 0x3e4a0f0c7f10fea 0x53217dc4cb19fa 0x3734133433b810e) (w 0x226c78a4267995e 0x373465786ef04ce 0x1224288855e84cf 0x1ce0398ac88d2f))) (q (q (w 0xf0e30e83c31169 0x280c1c28743085d 0x143428782cf0906 0x32bc21885610ac6) (w 0x3e3a217c7f70342 0x140d085230a4e 0x37bc349842f0fee 0x30c33c81a10dba)) (q (w 0xe1a0f0c1e10ab2 0x18f2217c35b058a 0x65231ec50d0a1e 0x1bfe1d588a51b26) (w 0x3bc03684251ac1 0x2e3426f813b027e 0x2d9c1f9442580e6 0x1c6643e83bd095e))))) (q (q (q (q (w 0x1ffe24f84991ac9 0x20a624f84991615 0xb8a44dc00517b5 0x143fa873911e6) (w 0x1fdc7c742e38d26 0x149c7c6800505c6 0x3e3a171c9630a46 0x148c1718a0710ee)) (q (w 0x134c4b185290a4e 0xb8e77a8f8d000a 0x1ce6291850f0ac1 0x1cac456c7651bcd) (w 0x120c1c2835b06aa 0x158c1678a03158a 0x20fc39c8a1d8862 0x149c6f78f8e9523))) (q (q (w 0xb8c3f5883f1522 0x1ce400281e10b0a 0x23c249802085c7 0x136c1db84070142) (w 0x11f46c98c3f095e 0xeac2b085630a1a 0x80c1524a918c86 0x330410a8ab18586)) (q (w 0x2cc1ad83551e22 0x175c3f9872d0502 0x2843ff8701081e 0x1fd43c187430e4e) (w 0x22b478840b3800a 0x1d0c1c2821586b6 0x2cc3fb82cf1406 0x1b743498def1a4e)))) (q (q (q (w 0xeac5848a910a4e 0x30c33c873905c6 0x140f085850ab2 0xb8e25c8edc8167) (w 0x4fc270804f1679 0xcf40ba8b8d1c96 0xb2c78888f91e4a 0x2b143a1844b0586)) (q (w 0x37bc39c87f50f3e 0x120c2b0850d195e 0x1fdc50e433d8ac6 0xcf639c8caf067a) (w 0xb0c225cf110501 0x1d0c34985650c7a 0x18f66f787e70fea 0x3c4447c87331e49))) (q (q (w 0x1bec3a182c30596 0x25ca37dcdef0e46 0x156c37d8387042a 0x1fd43cf87430c7a) (w 0x1a4c6938def0fce 0xd540028f9c842b 0xb3c501838506b6 0xcf429382150fee)) (q (w 0x1ce46f786dd0d26 0x16142ac80c30cf2 0x2ce0d080b303c2 0x5ae0b7816b1271) (w 0x158c2b0850f1589 0x18245be86c083c3 0xa42c985950c92 0x105c13383a1156a))))))))) (q (q (q (q (q (q (q (q (w 0x2d0422f89f70a1e 0x3ec49942158d2e 0x35e45ba872884cf 0xa5c13883650dd6) (w 0xe1c1c08435005a 0xcf616f893905ea 0x389a21ac3231769 0xdac1ab86c3053e)) (q (w 0x2d045a183910de2 0x3c541ac833c8723 0x14059821905be 0xcf64b18dcd0ac2) (w 0x156e5da8f890501 0x200404f81b70869 0x1efa0dbc7c90f16 0x6dc17d8a0f0646))) (q (q (w 0xa0470e8f10836f 0x202c21ac74305f7 0x120c24981b70212 0x156a0dbc47d000a) (w 0x42419187431ba6 0x120c24987850f26 0x2cc39c81b70356 0x14342188563000a)) (q (w 0x6844b1833d0ac2 0xcf60d08962836f 0xeac05285e5081d 0x18f6165872a8ab7) (w 0x6fc0e08d6f0041 0x1a5e00e80130032 0x5f2117c11b045d 0x227c18f836906ca)))) (q (q (q (w 0x12345878d248df7 0x1c8e3a1844a8e03 0x3e3417047339f1a 0x148c2938005091a) (w 0x1a4c0db848d161e 0x2ed4149873285c3 0x204438787e30646 0x2cc38082e110ee)) (q (w 0x148c2938529000a 0xac1d242e1836e 0x25aa380c3f507e2 0x6841704733877a) (w 0x1b8c2598a2e85c3 0xfd401580810dea 0x141de872d07e2 0x22b632f85d28fff))) (q (q (w 0x26521c5c4990715 0x9c439549f78cca 0xbd420b836906ca 0x25e41ac85110702) (w 0x149c0028b0f05be 0x28762b281b70a46 0x218c716882516e9 0xd94138848911f2)) (q (w 0xe0417a80ed06d2 0x144bc83591272 0x20fc0da482585be 0x3cc1b4836504e2) (w 0xe0417a85850ab6 0x99c1ac88251272 0x2cc50e847d12f2 0x6dc2918527000a))))) (q (q (q (q (w 0x6d60d082df05c2 0x2ed41498def0e45 0x1f2440088f50646 0x283a391c005107e) (w 0x1e4c08483230356 0x37bc21a47939016 0x1c8c6938793104b 0x148c29380050166)) (q (w 0x6d434982e1036e 0x68441241b58342 0x140da887705c3 0x6dc29185270a52) (w 0x158c1f684e0836b 0x2cf20dbcf8d1b22 0x10c427084550a1e 0x3712218c5630ac2))) (q (q (w 0x2142188d910916 0x26ec37186f5036e 0x20920dbc02701de 0x120c218c0050e72) (w 0x11560da87b10ac6 0x1ec422a85270861 0x12345874431836a 0x3bc0db8d7508ab)) (q (w 0x4fc68d8d27004e 0x864218811918a2 0x68434980050166 0x1e9c10a87ac8863) (w 0x1ebc76c85df0bb2 0x21fc36184db0b62 0x1edc294836b13be 0x6d421880050166)))) (q (q (q (w 0x21dc68d81b6836b 0x4646288de1027e 0x1421881b5034e 0x29d2059c0b30432) (w 0x13542d941b58bca 0xe6c48741b78c9e 0x1814599858d038e 0x257210ac57d0d62)) (q (w 0xac2ca44318bca 0x20c3d7402b8052 0xeac76d840a8917 0x6fc78680a50c86) (w 0x4841ca44d59e02 0x94c15684ad07ae 0x2ed40a9820b11c2 0x16360848323014a))) (q (q (w 0xd7417488910cd5 0x16c634986731d36 0xf9c00d89f715f5 0x156c584840b08ce) (w 0xe5a391c3ab014a 0x7142184793802a 0x3a040a0487f837e 0x13540f380829123)) (q (w 0x3e1443448e19e02 0xef408c8f5f193e 0x347c3d6490f8fe6 0x277e3d3879f0f5e) (w 0x27de3f98c610fd5 0x30e2507c3bd1385 0x3b943754a1d81da 0xe1c1b38b7b1602)))))) (q (q (q (q (q (w 0x3c6a517c19b0702 0x19e458e8215038e 0x1bac78842158afa 0xd9403b89609523) (w 0x369c6a1822106d2 0x21524b0c1ff1b46 0x3c8255dc8571a3e 0x14840c984f10176)) (q (w 0x6ac299810f06c6 0xc7c18d887d0b52 0x15ec0e3878f0eae 0x1dc4dd86510c9e) (w 0x16dc110861d00fa 0x29246d3872d1a86 0xb3c1de881b03fe 0x16b203ec0b30f56))) (q (q (w 0xe6c0e384d10d46 0x1fc50e8a0f044e 0x1b7435a8abb00fa 0x30c3f78839059e) (w 0x19e42f780b310ae 0x29142908c5880fb 0x2aee0d785748637 0x3af448789250f3d)) (q (w 0x1fc46ec87fb0d26 0x1f428d87eb0fca 0x74c3758f90921f 0x12cc5978077066a) (w 0x1c641c383850c9e 0x1484167887d110e 0x3dec2bc856f032e 0x2b2600287f70a36)))) (q (q (q (w 0xf0c1a981fb1089 0x275c0e7837d0692 0x1456488011076 0x7ee03e890f0a36) (w 0x1fec7a98f5f0f3d 0x1fac3f883bd1bb2 0x243e084881c86fb 0x74c1a881170e95)) (q (w 0x15f40cd8385070e 0x2d74409883b059e 0xdf448789df0fee 0x45e03e851b03f6) (w 0x183c7ac83451ac9 0x146c62b88eb102a 0x7ec18d87fa83f7 0x252a18dc51b0f3e))) (q (q (w 0x1a4c475815d06a2 0x2a2c50d437d859e 0x146c3de857902ba 0x286e4088efb0e97) (w 0x356c564c26f1d65 0x117c1998a8d19b6 0xb3c1be8a1b0c36 0x258250dc5850a36)) (q (w 0x1fdc50d87a1059e 0x2b2218dc0050636 0x2a3466d8d5b0a5e 0x211430d82bf0666) (w 0xc6c3f582cf06fa 0xc6e2c2851b000a 0xef47af89f70ff5 0x1f408b831b16ba))))) (q (q (q (q (w 0x1fac6d888008667 0x45c03e831b0666 0x43c6ae8c7a8637 0x3c8454680c10a42) (w 0xe4c43e8d3d02c2 0xd744c086050766 0x12bc25d84b90ff6 0x7ec208889d180e)) (q (w 0x1eec3cf8109116e 0x252c3a540c18a36 0x424208837d06a2 0x27920fdc2cf0a36) (w 0xd44320837f0c32 0x1edc62b88eb0c0a 0x7ee167851b03f6 0x1d942ba827b1295))) (q (q (w 0x356c290843308fa 0x117c5228a8d19b6 0x30416781fb0c36 0x3062c2851b000a) (w 0x383c1b18a8515c9 0x15ec08781af111e 0x289c29087830c92 0x186c5228cd31a5e)) (q (w 0x146c3dd8f5f0ff6 0x2e3439b4333877a 0x66c039813f074a 0x3045ae83328823) (w 0x3c840d687bc8183 0x42445b8c070972 0x2a3442243338a36 0xd4453588eb0c0a)))) (q (q (q (w 0xccc3d3819b070e 0xc6c06087eb059e 0x146c33c85ef022e 0x2c143fd40c180fa) (w 0x347c43441178fe2 0x1b5c1de81170637 0x45c6f8807d0182 0x1f406086d7077a)) (q (w 0x15d6706838c8667 0x181c58285b51ab6 0x15f430d86e50c12 0x1fac41f883b108a) (w 0x1f406086d70666 0x34bc3248ca28667 0x1cde3fd86e58c36 0x11f40d88c6d10f9))) (q (q (w 0x34bc66d87990c9e 0x1994622496199a6 0xfc4302839b0b4a 0x2cbc6c149e5931e) (w 0x1c6432784b10966 0x15c4290887d110e 0x121c24887990362 0x258430e89e508fa)) (q (w 0x3532327c3bd0a36 0x89c24382010062 0x1fc50789a9142a 0x1eda100c3bd1a56) (w 0x161416782010c9e 0x1cdc6f880050fee 0x31c11342018dae 0x9ec13c8495070e))))))) (q (q (q (q (q (q (w 0x115c39387650e9e 0x356c5468cdb0866 0x2114063c61b059e 0x8043f58813107e) (w 0x30436b83330b0a 0x1f433c85ef0166 0xe1c0cd81fa8183 0x23ac1a483511012)) (q (w 0xb3c28d88710dae 0x21841ac87888403 0xcce0768c4084f7 0x218413d839b180e) (w 0xd4457686b084f7 0x301c33086690a12 0x9ec4048109116e 0x218410082cf0a36))) (q (q (w 0x9ee03e80c10fe6 0x4fc000827d1e21 0x117c0cd8387043a 0x9ec3d7807f059e) (w 0x21ac41188610402 0x1f4060883d0fe6 0x11f40cb83da8003 0x18141a8898f070e)) (q (w 0x146c62b86d711d6 0x13640e6427b859e 0x21c44f28c9f046e 0x736411883d04f6) (w 0x2bc2d6803f03dd 0x342c790860f08a2 0x15c43c885450a76 0x6b40e6847d0922)))) (q (q (q (w 0x146c33c85ef1012 0x1ebc3f9883d0002 0xb62057c07d0182 0x6c424d80d30556) (w 0x2a843c880b7010e 0xecc6828f2114ce 0x301c33284b90736 0x1ebc0578109116e)) (q (w 0x1fcc28d86790bde 0x1f4060883d0fae 0x30445c140af8002 0x2c0478840b7931e) (w 0xe1c10e8071039b 0x121c0cd8411140a 0x1fc11381c7016e 0x161413d8871015e))) (q (q (w 0x21ac41e82cf0002 0x1f406087f31046 0x3dfa000c6790bde 0x1b5c5528f530cb6) (w 0x7541bc82f680fb 0x3e5407688f306b2 0x1fec08b83c5035a 0x1eec3f387f100fa)) (q (w 0x2cc3f7851b0fea 0x230c3f240af8002 0x146c05788a50a0e 0x2be00080b30fde) (w 0x3af41db84c50809 0x1b5c7af8aa51e76 0x125205bc51b0d26 0x1c9c5ef874f04c2))))) (q (q (q (q (w 0x191430486070e86 0xe9c75440c18c82 0x6bc20285711912 0x356c0608c7b0946) (w 0x1fec08b861b076e 0x17ac3f883c3016e 0x1fd43f383e90cf2 0x1e7c05987ef0a36)) (q (w 0x33d2057c001015e 0x1f9205bc6d71e5e 0x296c2d586b11102 0x45e07686650cc2) (w 0x359463d81af1911 0x45c302860f151a 0x141c58480b70ff6 0x146c05783ab187e))) (q (q (w 0x405987ef0f76 0x1bac0cf8f8a815f 0x350c110802916a2 0xb3c0ff8da71c9e) (w 0xfa442a857d1c12 0x405788591036 0x3a8422c41178166 0x186c0e486450a5e)) (q (w 0x75632881d28393 0xd6417b837f1d22 0x3b402481ef859e 0x22942838779100a) (w 0x2cc42c881b1b26 0xf463b427b8c86 0x1e3c05d80a10932 0x20144bc8197033e)))) (q (q (q (w 0x25a45e9427d8cf2 0x29cc0ff86690cca 0x1a8c35382cf04fa 0x45c1d5827b1e86) (w 0x30c05780010f56 0x44c72541178166 0x74c3948b010dd6 0xe1c1c2835506b6)) (q (w 0x38241678b650336 0x216440d88550afa 0x9ee05781170166 0x9e43a78e11044d) (w 0x10cc22b87650e4e 0x186c6ad8a8d0c8a 0xaae0cd897884fb 0x31cc7094349859e))) (q (q (w 0x3c44392871503ba 0x181432081dd8c3e 0xd441aa835b0d62 0x206c0cd8073070e) (w 0x1a4c167858510b2 0x30c33c86dd0692 0x10943b343498166 0x10cc3b2860d0962)) (q (w 0xe1c1ad8cdb0c82 0xd6c0ee82cf0336 0xaac039838706aa 0x3d0c22982cf0336) (w 0x45c13d85850692 0xfa4059881b10b2 0x3b3a08bc0af0002 0x1dec1db81dd9756)))))) (q (q (q (q (q (w 0x1c3c0808ecd160a 0x207428d8d93121e 0xafc6598cda84f7 0xdf413d87b70c36) (w 0x207416780ed0f02 0x1e54434427b8a36 0x1eb4487807d100e 0x146c167827b10c6)) (q (w 0x45c00286790bd6 0xf9a13dc001015e 0x103c20584971756 0x89c1cd80691612) (w 0x15d21a4c1cf132e 0x28fc6ad86090c0e 0x222c1bcca8d160a 0xf6e3fb82cf1022))) (q (q (w 0xe32208c7e31f29 0x2c141b38a3f1ab6 0xdfc0cb84110c36 0x181c3588351070e) (w 0xe6c59c86050c12 0x42445b8c070cc2 0xd9e16786d70a36 0xd9c3db861b06f1)) (q (w 0x134c3fb834907b6 0xb3c08b86d70002 0xb3c0e44367815e 0xf445b141c990c6) (w 0x12e45d583a71d9e 0x42445b8aa1180e 0x21a46c981c9100e 0x1b5c1b387d30f5a)))) (q (q (q (w 0x146c057800504f6 0x19e42f58001022e 0xafc65986448393 0x65c68a427b8c36) (w 0xdf413d874b0be6 0x2cc40e80ed059e 0x285a15fc51b07d2 0x74c6b6436786a2)) (q (w 0xe14089835506b6 0x3b40cd8e4b070e 0x4bc4198367042a 0x356c06042158afa) (w 0xf6c10a8ccb0c36 0x38241e18b650692 0x146c1f480b309a6 0x72415f86d70fee))) (q (q (w 0x45c00086790bd6 0x21a2060c0af059e 0x1b5c060881f018e 0x2cc0e487f7057e) (w 0x45c057800107d2 0xb3c4a5815c8183 0x19841d58b8f06a2 0x45c060851b187e)) (q (w 0x1f1a0aec001015e 0x1241bf82f703aa 0x1edc6c9877106b2 0x24820e4c84f000a) (w 0x18142d586b1050e 0xbc43fb81c9151a 0x72616780ed0756 0x1ac20eac70f0f6d))))) (q (q (q (q (w 0x6c3078f031d2e 0x23c5d5840707a2 0x2c246c988a50ef6 0x12ec33286610756) (w 0x31a10ac51b187e 0x7240ea82150f62 0x16141f480b3000a 0x12ec33286610a0e)) (q (w 0x9f2063c51b187e 0x151405f41c99996 0x6c05fc61907a2 0x181430787710c82) (w 0x36c44088a5b0216 0x1fdc16781c919f6 0x12ec0ae86d7018e 0xeac61f85071612))) (q (q (w 0x45c28d80c10b0a 0x41f480b3015e 0x3b3c1e88d0a815f 0x1e9425c83a71756) (w 0x3063eb8a9b180e 0x3b462081091011 0xcc44ec40c18182 0x31e28d8a9b0cd2)) (q (w 0x392c10e8eb91e21 0x3b4082819b145e 0x2d946648809018e 0xb3c10080c10f5e) (w 0x433c85eb10c2 0x215c43588230fe6 0x852060c0b3015e 0x146c28380ed1266)))) (q (q (q (w 0x31c15587ae818f 0x1fcc00080c1059e 0x31e05780b310ae 0x19046858bab017d) (w 0x42c302860f072e 0xb3c063880914b6 0x30fc2838b090976 0x1f5c28d80c10756)) (q (w 0x405788570fe6 0x2b8c69e40018166 0x1aac7b186ae815f 0x18ec3ff40bf8d26) (w 0xd643d140c185a6 0x1f4446180bf1e86 0xd4446f40c78166 0x147c7a186170f46))) (q (q (w 0xc8c5da825b017e 0x30406388050212 0x86441c8d330c32 0x43d5857d0fa2) (w 0xc7205fc0b310aa 0x1bac66082811a0e 0xd64133893901e6 0x230c16f841f018f)) (q (w 0x15546ea410590b2 0x2ed479d8f430c5e 0x41440281090646 0x1eac3e880bf014a) (w 0x21543968001000a 0x13646af40bf8166 0x2c141b586c3020b 0x215405f885f0c36)))))))) (q (q (q (q (q (q (w 0x34fc20b40bf8166 0xd9469e872b0962 0x2a4c0608ceb0632 0xf0c42c80051a66) (w 0xb7c20f857d1c9e 0x31a08bc0b310aa 0x107c08b8839014a 0x216410c88c305be)) (q (w 0x215439680050f56 0x34fc69d40c78166 0xc644438d3d0962 0x71c7008a54822f) (w 0xc8c663839b0b26 0x15f406388050212 0x2fc05987ab10aa 0x8bc5f340bf8002))) (q (q (w 0xd9466087250dd6 0xf0c08b8a92818f 0x45e1b5884510ee 0x34cc1ac80c106fd) (w 0x136449340c1908a 0xc74060815d960a 0xb7c00280b3022e 0x72646184108183)) (q (w 0x5761b5815d193d 0x8640d680c10392 0xc0c0a940c18a36 0x2bc1918c07021e) (w 0x211440881d5077a 0x2c140828926815f 0x2bc0e4c61b020b 0x2be00280b3022e)))) (q (q (q (w 0x204408bc1ad1641 0x24143cc420186d6 0x204459081970362 0x45c445810484fb) (w 0x304057820104fa 0x2be05f800100fa 0x1b0c32484d90b65 0xdac6af80c18d7e)) (q (w 0x2bc03e88690c36 0x10647b040af817e 0x23ac40a85471032 0x41628d86930dae) (w 0xbc4082815d0f6d 0x18647a241058f5a 0x151c40c8f4b1ed2 0xdac3db86930dae))) (q (q (w 0x5763ce87ad0a36 0xdfc13880311aed 0x18141a88b331672 0x80628d8c5711d6) (w 0x29a410081c90f6d 0x2bc3d6810502ba 0x1400082190e5a 0x42c3bb40af817e)) (q (w 0xdac3008dec817f 0x66c5d741058232 0x392c580844a82bb 0x46439681c98336) (w 0x206c2be8e4f04fb 0x1952143c0b310b2 0xb9c2fc8d3b09ee 0x1cbc36f84b31b9a))))) (q (q (q (q (w 0xef421680310746 0x3d7c40c8b331672 0x2cc62b86d70c0a 0x1cb4002851b0afa) (w 0x21dc13e42ab8786 0xaae00282ab057f 0x141558693057d 0x2bc2be81d3050e)) (q (w 0x2fac3028c5683a7 0x57405742ab9066 0xaac10042bf83a6 0x722100cad90e5a) (w 0xc84101820110ee 0xafc15581190e5a 0x410c828703a6 0x1b5c68841d3815e))) (q (q (w 0x146c43488eb06a2 0x9f2100c0b310aa 0x8044038ae50526 0x23ac1478617088e) (w 0x21a428d8c570dae 0x215440f87d310c6 0x41405780b303a6 0xe941f940af815e)) (q (w 0x20e41de81d3890e 0x67c23e80810ab6 0x1bd439782810c8e 0x1b7c37582cb04f2) (w 0xbd407980c70dc6 0x8641ac82671272 0x1eac42c80050b0a 0x2cc39682df06d2)))) (q (q (q (w 0x31e2f287228103 0x3722100c3b30ef1 0xb7c534872d06b2 0x1404085850432) (w 0x301a040c001015e 0x1b5c7ac83451e42 0x315c308851b11d6 0x35e4165864084f3)) (q (w 0x151c7a580f30c32 0x24e407682790f3a 0x1b5c475860506a2 0x146c002858518ae) (w 0x2c8a143c72d05be 0x21f43b88f210a42 0x12bc25d84b90766 0x24e40768a9b180e))) (q (q (w 0x10ac7aa42ab86b2 0x404083801b1e42 0x1b5c13c8f59068a 0x1844307851b11d6) (w 0x6b4155427998ae 0xa1c3db80c7108a 0x2bc10c84d30102 0x192469740818002)) (q (w 0x302143c61b0d7e 0x2041b58c9f0c36 0x1de41568e228103 0x133c2a683b30da6) (w 0xdd47298f431b02 0x304372885e8183 0x2ed432e86630cd2 0x20e453c8f030622)))))) (q (q (q (q (q (w 0x31c0f381090646 0x1f443d588050b9a 0x2cc00080af0102 0xc8c68e40c189a6) (w 0x7544088a9b03ce 0x23d40f38c268557 0x9e415586e51002 0x146c2698081018e)) (q (w 0xaae00080af0182 0x18fc23e8abb1531 0xdd42a386cf0c32 0x199421842bf87d2) (w 0xafc5724303987e 0x315c36b88c10c0a 0x1e843ce851b0f6e 0xc0c3d386e5057f))) (q (q (w 0x146c15587a103ce 0x2bc00080810182 0xe7c03a83f28103 0xd5c7148a8c815f) (w 0x3b1471540c18596 0x1b8a12bc2570586 0x14cc69d8755015e 0x138425885f708c2)) (q (w 0x1cb44f08005144e 0x2cc69583bd0232 0x3bc1698d74815f 0x392c07a813f15a2) (w 0x1cb408c819b04fa 0x8646c38203000a 0x9f2057c0af0232 0x1405785f70c3e)))) (q (q (q (w 0x2060408001020a 0x21c4057c6d71eb9 0x2043d780b310ae 0x4144118338820b) (w 0x37dc12942038102 0xc3c046820906a2 0x2ed433483b10836 0xc8c7a785d1180e)) (q (w 0x80c4048109116e 0x433c83e90bd2 0x215c3d7851b0fae 0x41608280810166) (w 0x20f410181171011 0x215c3d78001020a 0x95a082c0b30102 0xe44713852d0c46))) (q (q (w 0x14408d835306ae 0x117c3788c9f046e 0x161443588230432 0x2cc42b827910e2) (w 0x1ebc08280c7107a 0x31e04084d30002 0x22dc191866914a9 0x414063880903ce)) (q (w 0x215c28d80010f5e 0x1e1a063c0b30102 0x204000821901ee 0x2dc7a44105818e) (w 0x20244c0819b0526 0x315c4758605020a 0x208c000821910e2 0x2cc42b851b0fae))))) (q (q (w 0x45e0408861018e 0x1d1c0b981710739 0x1bac4dd852d1e16 0x9c077806f1e0e) (w 0x117c0cd8e4b027e 0x5c6430886b1046 0x12bc26f8ee109b9 0x3bc3d28a9b0092)) (w 0x392c09f80ed004e 0x4640b8883d0336 0x20442b87d7022e 0x8bc0c70166))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,126455112474711),(2,67),(4,125908847091913),(5,1108007568822427798),(6,212945636320730506980732485636),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(21,59380405968901),(26,62871669684270893737582734),(28,564561413225786108994502443156),(30,66800826099900788803485832),(56,391853304319385607),(57,22542136057861),(62,1148544364119335065),(64,126451958210647),(65,127005673848919),(84,1040433780048076967),(87,140203035205785),(89,8120967255),(91,1148541614803280034),(95,6678405983749633261592),(96,572013781082062893),(97,1153044661184438359),(98,17614319690372888063741565640026431525),(99,126451958079512),(100,67103094448295342832271508),(113,4161241113),(114,9187550532977523703905),(115,1044961021591625926),(117,9113637413006729183379),(126,123709488177287),(130,126451958079541),(139,126459139006551),(143,10256777048638680662034),(161,1153058409375146137),(172,120960708944025),(174,4161183769),(180,4161142805),(181,6241558561),(186,270233571573309445),(188,5435913577717680563731221784502288),(190,262474118076930293647676858374),(192,6509994025),(193,140754200355017),(202,70126147164355531113824388),(218,8449514110451293954184),(219,495452590235639891),(220,42706601713198246966761859185775157416),(221,9372063009157713494103),(222,1071983720276877513),(228,3911007006492276736006),(230,32038969464750270505459718),(233,97926681102431411750633476),(234,1143996227424518168),(236,10773132750418941878276),(237,88255274419400942389723140),(238,70125999554376894405353607),(240,15053020599040118112288),(241,1044961022799356073),(247,32040334546333572513562630),(248,68915560935102388437680260),(249,1026919682362613892),(250,1026919682631049348),(253,9445746375169707155480),(256,8449617700387199959136),(259,10847144907794660253702),(264,95668787273862),(265,126455515512999),(266,8449622206187327135796),(267,126455515504774),(270,69822142816288),(273,123615875099849319499743238),(276,15101255876),(279,1787976885251268612),(280,1108003719927357575),(281,6510329948),(284,6936791021115759992980),(285,6912548900),(287,6936791021115222950025),(288,8597029514596345782420),(290,55531914371117),(291,6375989296),(292,1076480171736342663),(300,1806001728584532012),(303,1148544913002610895),(304,4160954385),(307,434181),(309,1148553160011006142),(310,102266259734690),(315,42540468496129295709849572546091606089),(316,140203102314649),(317,9445746396610251513904),(320,222108462841888),(323,572013783363952702),(324,125355601207437),(334,3355828239),(336,3557064724),(339,126455716831366),(340,990907379897245849),(343,999887088206897294),(344,74357461319992925010387087),(346,77379702077551802907525272),(348,6912614447),(351,8301719449586790465560),(355,8032148671855894959514784274792489),(356,497711744852354372390789259284),(368,477434892855656514),(369,1126021967399051451),(375,102266662445202),(380,2400521),(381,27112849440),(385,1031445274437165220),(395,34087612186641),(397,76775201828336747885961257),(409,81920394698793),(411,4094124070),(413,55616491349509745386070151),(414,6510329929),(417,105016045502636),(421,1108003719927685270),(422,1121531560635736217),(435,12683968537),(449,38387305919405098889715733),(452,80273342496835),(453,8560329695528098078856),(455,70126147096801536703266948),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(462,454914145067278348),(465,1459208065542299652),(474,1026932878649892996),(483,12027664488512367419398),(484,12027736546106405347334),(485,12027736550504854511622),(496,4665484109443757495728421985124487),(497,963883583378350214),(498,1035941177416278150),(499,1035945575865442438),(509,9187519001181518635156),(522,9408884439714182586569),(523,15053020595190753755202),(525,923326993851793540),(527,55528894382125),(528,932334193106534532),(531,986377388634980484),(532,1144038011215790096),(533,119860593524899),(535,3020234784),(536,1031448572972048548),(538,3911115110478942584864),(541,572007736318550042),(549,222108462727200),(550,7416419879479216906373),(554,7181443145),(556,56631426162767),(558,586852495658061986466516770849),(559,69824827482185),(561,1121531560635859113),(562,14765711556),(575,436892599463739424),(581,810731502656217112),(583,1112516666678911140),(597,123159329702032),(598,1071984270166769830),(602,1801492083522560018),(618,8560329707622726181017),(625,122608969900183),(627,122060220711062),(630,8412530502476195242009),(637,8275537588309231223617627986927682),(639,47833453740054),(642,4161142801),(643,125908846977172),(644,8523317296),(683,67627347927078),(685,1031438677367398553),(686,14831853662),(692,1126023616867565729),(703,1026944424193130696),(705,9187325324955051303045),(708,4501460462632102674469),(709,3726602628795891785736),(710,70126220838733588192313497),(712,7674732831760427630725),(715,135255031472281),(716,140754200355045),(728,42373949871194260928014147893679431842),(734,1153058410314768537),(735,628929156448322688293152292880),(736,619042261483807790925434208406),(737,14647043593583743655945),(739,486445391383273513),(742,1031423831812808851),(744,125357748822163),(766,53330475032593),(767,8523317273),(769,2150150838596634441062523615723524),(774,1639370194458083372),(777,71637304344289428509073540),(779,130307430383788),(787,13503584176538181550126),(792,139654017630382),(793,131407076245678),(794,139654017433774),(798,1842030525603520558),(801,125907571515539),(805,4161241133),(829,11073806377),(830,144296838723706290206013813650359027146756),(840,14094540948),(843,6789194545579204747280),(859,1148544913673797807),(868,1035941177416278159),(872,140754200363223),(880,53332622934041),(881,1769950938648330244),(883,1044961022799356068),(884,1751958533056086060),(885,1823994134176776196),(886,3318039),(887,1842008532686258180),(888,8523259942),(889,2150175606465544500002193808932908),(891,3318025),(892,3350793),(893,262474117892480867309090684934),(894,3318029),(895,70126147164368726662643865),(896,11953940563712092479558),(897,6510067772),(898,507921),(899,8302025743298712887456),(900,25994340200031293565616132),(901,17114521753),(902,7248412689),(903,1143998427991883828),(905,9408956458268443279432),(906,3252517),(910,3252519),(912,1769972931565568044),(913,70126184071364374428983449),(914,1783483730447679532),(916,1819512527466643500),(917,1842030525603495980),(920,3219781),(921,887265757279944777),(922,3318085),(924,53332421566496),(926,3252551),(927,3318087),(929,14942340130748496445506),(930,1787978535861379090),(931,14610298737421724516418),(932,136904097587350),(934,7382630445),(936,1837537925454880826),(937,3285359),(941,3318111),(942,1121523862712123545),(943,80273342496875),(944,756685010740740136),(948,995415378242207796),(949,1026900988382969956),(950,900800198816596040),(951,311994441502579288907440308268),(952,1143994578694602878),(953,963850593599782998),(954,1035908187637710950),(955,684627416702812184),(956,1008886589873487968),(957,810728206269186100),(959,6678482547142590365841),(969,65894242622850079749456006),(973,4990064567963310287404148496597126),(978,1013420427949801606),(985,52232104517700),(988,609136625549358436973267959942),(990,1153045214430617760),(992,138003609215111),(993,2150098844208105591415719610859524),(997,136904701649049),(999,1031445275041407124),(1002,74357498236005667703169159),(1004,1153058410315161801),(1006,70126220825214540153864254),(1008,15906668685),(1012,1117012568181407864),(1019,876585),(1030,250093509938992624270833991716),(1034,140754602918061),(1036,1153058958862942412),(1038,140752791019668),(1040,3911007003743967453205),(1042,3911146642273538162720),(1043,8560329692229227577479),(1044,9371927889075674161278),(1045,756688860038086696),(1046,222108462858272),(1048,1116972980930379896),(1050,8486403092793753395252),(1056,26391030702085),(1069,136904701190297),(1074,1031448572636536996),(1078,8523259945),(1082,119989355976491107170304004),(1084,1144041311025496151),(1087,125907571646627),(1089,32988100558865),(1090,1148536116574019782),(1091,463922444504735766),(1092,69825297104947),(1093,1035926878865449012),(1094,1071984270166614182),(1095,69827176489022),(1096,2213847997219260760069),(1097,1153061708313116883),(1098,40133852315665),(1099,8254898198),(1100,77379554481076265546940468),(1101,9371702647514003480616),(1102,140753327849620),(1103,4161183766),(1104,69825900912662),(1105,1148539965200285846),(1106,1031445274437263513),(1107,84122774044758),(1108,1013428127551529110),(1109,115462211281029),(1110,9261373541367915528358),(1111,140204444582108),(1112,121509860769844),(1113,1013411081497002120),(1114,60480052568134),(1115,120960373399705),(1116,12950091770787864870978),(1117,140204444451004),(1118,833250051756556328),(1119,1013394038865428616),(1121,1220661),(1122,17114800360),(1123,140204444541129),(1124,8264708864552471363656),(1125,17114521750),(1126,810730404755193908),(1127,1153058407294894249),(1128,8596867351469420511256),(1129,8707894651363880632489),(1130,1040449725517078678),(1131,1108009217821393049),(1132,391835709717291015),(1133,9408956488510449557624),(1134,123709152665801),(1136,8560329707622726180951),(1137,122060220735623),(1138,8523825246),(1139,1153058407294869673),(1140,463922444504735769),(1141,140202833838268),(1142,1112492474403037332),(1143,9224218766916404510752),(1144,136905774579798),(1145,756688860037414952),(1147,1116976830227611700),(1148,262470492037476332793191841836),(1149,140754200223928),(1150,103366442524819),(1151,896315842521899142),(1152,14765711508),(1153,55529364168745),(1155,12818186272),(1156,1044947826982305928),(1157,1108003719927636103),(1158,572010484829069337),(1159,1153046864033390745),(1160,140204444549304),(1161,15905398801),(1162,8560194574892745908377),(1163,3557179428),(1164,9408852891972372971662),(1165,123709488152726),(1166,69825498669118),(1167,999920078253867162),(1168,810742502202318997),(1169,17114603708),(1170,1153061707440586905),(1171,69825901346878),(1172,8523301086745796616327),(1173,1121531562716111001),(1174,1040445326731427912),(1175,12012797974),(1176,3557179412),(1177,434196),(1178,1008921229187940551),(1179,454896551270359060),(1180,4026966036),(1181,434201),(1182,47833453740057),(1183,8523218976),(1184,905307647808536721),(1185,4161085472),(1186,8523161632),(1187,139654017458350),(1188,17114800312),(1190,12818587708),(1191,311992929939422362203222278210),(1192,135254830145686),(1193,8523235366),(1194,1044961022799282309),(1195,454896551270432809),(1196,9482734463653950931092),(1197,6510051345),(1198,1044961022799585444),(1199,12818202662),(1201,53332622778400),(1202,572010484829069344),(1203,69825498636361),(1205,108307264643142),(1206,47833453846550),(1207,8523620400),(1208,8523595798),(1209,53330475089945),(1210,572013784035156009),(1211,8523620393),(1212,3557163040),(1213,4161183782),(1214,1153061708850118878),(1215,56631627259945),(1216,103915996954786),(1217,454892702644117542),(1218,15905456176),(1219,109406776270916),(1220,631416523462150734003139920014),(1221,11207589910),(1222,4026966052),(1223,7248412713),(1224,7674638247921714266145),(1225,8523317289),(1226,1044961022799618249),(1228,9371945884229978734734),(1229,436889300592959505),(1230,53332488560672),(1231,616568497283720817802066059390),(1232,77380661402821424854696098),(1233,6912548872),(1234,328785314934104086),(1235,436889300727308313),(1237,53330340872217),(1238,3557081110),(1239,572010484829044761),(1240,29139205824520),(1241,140754200363239),(1242,83015275585544),(1243,6510329873),(1244,114905475416096),(1245,1787965337157812228),(1246,69825498259481),(1247,122602056712224),(1248,436896995362414609),(1249,328801260268757017),(1250,83015275585556),(1251,11878776864),(1252,8523833382),(1253,9408911430521795690641),(1254,436899746289025041),(1255,53331213467716),(1256,16711950520),(1257,9408965512754617892927),(1258,1157562008733728868),(1259,55528894308390),(1261,53332622835737),(1262,756683907134595081),(1263,69521647243951083753234456),(1264,47834259308569),(1265,9408965512754617868478),(1267,17593863831559),(1268,81915763957782),(1269,1153061708850118846),(1270,9408960995951789809686),(1271,238708374114467845),(1272,328780366661976069),(1273,108308405493830),(1274,4026736657),(1276,499952891260706848),(1277,121502545084448),(1278,5838905369),(1279,572010485164728352),(1280,125908846542981),(1281,4026867744),(1282,328785314934104084),(1283,9371909852130196578344),(1284,1148553160883421371),(1285,53332488560665),(1286,557139515977918217855987490949),(1288,1121531562716209305),(1289,1013430876867526816),(1290,328789163828887577),(1292,990906826919321608),(1294,81918515552281),(1295,14430011540),(1296,10805035068),(1297,55528894382085),(1298,12684795957),(1299,495452589698629654),(1300,1040449724912705683),(1301,67707520676295786241982497),(1302,1121523316177813670),(1304,9076811512392852299974),(1305,1040455223679312073),(1306,1108003719121903763),(1307,135254360244374),(1308,14161494171),(1309,1148555360443572414),(1310,32946955232168386186657838),(1312,1121531562515046584),(1313,139654017376430),(1314,572013783833829449),(1315,136904701452472),(1316,60480052314153),(1317,69825901150249),(1318,828754151395762311),(1319,53330475032601),(1320,6789217058628868055173),(1321,69825901150270),(1322,828761849185206425),(1323,9187519006128850985095),(1324,9445858922277760311337),(1326,108308271325257),(1327,13154549853),(1328,120956212289669),(1329,136904701681848),(1330,846777897163571353),(1331,40136738152465),(1332,5838979091),(1333,140753327890620),(1334,990873288660639780),(1335,4161241129),(1336,9076843046387410083975),(1337,115461875736729),(1338,8560320675683117637768),(1339,108307264643080),(1340,1022418282630906004),(1341,8781690634858913120422),(1342,118210654806169),(1343,1013430327111630998),(1344,1143993478645424169),(1345,103907406004244),(1347,69825901232176),(1348,572013782424223761),(1349,17181581517),(1350,69826236964912),(1351,59378527240209),(1352,32038969464750270035574788),(1354,97318457376933),(1355,8781650092015966797969),(1357,15101214868),(1358,15101255828),(1359,136904768676024),(1360,8117382633035467374724),(1361,9445858995953563566290),(1362,140203035205842),(1363,22542404493329),(1364,14765744324),(1365,8523395679379461947524),(1366,6493974569610130817105),(1367,12683968544),(1368,495452588020719630),(1369,846777897163571333),(1370,53331213451272),(1371,130307430383781),(1372,671084178133295129),(1374,1153061708849987774),(1375,77379665161529163200766120),(1376,1787965337627713540),(1377,69825901404201),(1378,15053020599039849799746),(1379,129757137567923),(1381,60480052568105),(1382,56631426072617),(1383,9445881521099733065823),(1384,876592),(1385,9999654948),(1386,968371786755506323),(1387,98530332314965985013850118),(1388,4160954387),(1389,69825498669088),(1390,140754602877118),(1391,9445881510103007027406),(1392,8560221605838170685575),(1396,13221855373),(1397,1026932878649893029),(1399,75869171947291624485150782),(1400,56631627399209),(1401,140204444328124),(1402,64987400661665223802036359),(1403,7674777890300112208007),(1404,1148536116574019785),(1405,14094541001),(1406,120960373399685),(1407,1117015317564457080),(1408,1823994134646661126),(1409,127008023060630),(1410,69825901404230),(1411,8523227183),(1412,1794244),(1413,1144034165945630846),(1415,876624),(1416,59380003897423),(1417,609136020754357694537387278470),(1418,118211393142934),(1419,9408965508355497582782),(1420,1117010915222388856),(1421,69827176046639),(1422,74960337607122626161082516),(1423,127008492937417),(1425,999912927468396679),(1426,131404324577447),(1427,3288719382),(1428,8412697197792869286036),(1429,127008492937366),(1430,5030503101870477696266551345455112),(1431,56631425687559),(1432,56631627210784),(1433,59380540940324),(1434,463924644199129120),(1436,59380540940356),(1437,980486898419940586668629180448),(1438,2150158270771006118223683948429316),(1439,9445723861023552995476),(1441,8523595835),(1442,59380406452275),(1443,311992929939435873002104389698),(1444,3726683708984293662752),(1445,131398552559657),(1446,9224493560170953719986),(1447,56631627014151),(1449,120960709066900),(1450,12684083232),(1451,12819341344),(1453,15053034108739421585474),(1454,463918595274252313),(1455,17593863929875),(1456,22542136057863),(1457,1026940575633997924),(1460,29140078297108),(1461,90712930852872),(1462,5030503101870477696321527396769800),(1463,118207567093831),(1464,118210788319255),(1465,90716957876292),(1467,69826370846779),(1468,65894390187793823386845316),(1469,1819512527466668073),(1471,981902380337037398),(1472,9408843900169905340502),(1474,222108462686240),(1475,9408947493957323702462),(1476,1108007568553853078),(1477,8523309088),(1478,15089828501747556081668),(1479,140752253911228),(1480,56631627382820),(1481,136354274590840),(1482,56631627472937),(1483,8560329699926614810760),(1484,1026936177184374916),(1485,9150490359409638965264),(1486,8412697195593711812805),(1487,122602056654880),(1488,9445858986605231325346),(1489,9187519004480523280552),(1490,122408425186410819356295234),(1491,119688342092277903713206338),(1492,436900846203641888),(1493,1013429776953188487),(1494,12913288357382778961998),(1495,4161183776),(1496,140204444582076),(1497,88255311515560969450618884),(1498,6789217066326523396244),(1499,1130504673687797908),(1500,9076798001593969074199),(1501,70126220933327874010955926),(1502,9371914346387263750270),(1503,118210990350469),(1504,1108003719927685318),(1505,1108003719927685321),(1506,108308808376356),(1507,8560226109437932347527),(1508,74357498236005667501834374),(1509,74356870952116169260793888),(1510,15436906723),(1511,115461875736723),(1512,56628070391844),(1513,584376917884796147473245946020),(1514,131407076245695),(1516,10133946406),(1518,1067478469435760772),(1519,1819524075560099884),(1520,463914747386470468),(1521,12027664488512367419431),(1522,6912622639),(1523,56628204453895),(1524,17614360195764927892965315670062546948),(1526,9482509260580891861140),(1527,140202431144134),(1528,4161232934),(1529,1076488417469587590),(1530,8117472710526579810452),(1531,88859811269304740122779671),(1532,8744788136213368578196),(1533,905324690909896837),(1534,9408960999808067608738),(1535,136905708282040),(1536,140204444491960),(1537,828750302635278483),(1538,8449455562006065258644),(1539,15101100180),(1540,77380476894854341514068165),(1541,846777897163423897),(1542,5192928283521803745930055792517254),(1543,74960817064825511073480744),(1545,130298906689604),(1546,6789217058628868120709),(1547,7248551953),(1548,63778253305456582278062212),(1549,6510313489),(1550,74357424376962982666748038),(1551,9187514494832574906515),(1552,828750302635163783),(1553,101165338599559),(1554,56631426146377),(1556,1049447026616762533),(1557,828750302635262087),(1558,8560194581487600410695),(1559,1126025815689494701),(1560,1121526065091354820),(1561,815243901531111464),(1562,1121527164602982497),(1563,51682885648409),(1564,40134926082068),(1565,140204444467390),(1566,1153058405952585881),(1567,125908847050953),(1568,55528894308372),(1570,15101214916),(1571,9224480049372071608498),(1572,14765670533),(1573,53332488618009),(1574,7268863942938726662278),(1575,53329870921750),(1576,53327991848980),(1577,140203572076764),(1578,1040449725517054102),(1579,17114693857),(1581,53332152852505),(1582,14430085268),(1583,15101255813),(1584,572013783363952665),(1585,6510157891),(1586,53332152623124),(1587,887310291930628229),(1588,1153045214430625945),(1589,1013431976714698897),(1591,5903647236803349586053),(1594,1639370194458124332),(1596,51682885287958),(1597,11275468849),(1598,1153061707440586897),(1599,70125593482758460514418760),(1600,125908175888532),(1601,4161142809),(1602,8560329699926145007752),(1604,1013430876330598560),(1605,8523235350),(1606,1040457421158785193),(1607,1062977070777835684),(1608,9187325324955051303060),(1609,135254830145734),(1610,2150190453584290749503065928286212),(1611,1108007568553951367),(1612,130307430326444),(1613,999917328668999815),(1614,122060220784775),(1615,8523259926),(1616,136904097587335),(1618,628947897455209185317934907527),(1619,981897982156111924),(1620,9076838537839242788999),(1621,8523726942),(1622,76775608134141813517041800),(1624,1153045214430625887),(1626,1153045214430617801),(1627,1153058409174278292),(1628,123709756727450),(1629,77380661420849021262217422),(1630,77380661420850670529659086),(1631,81920126541849),(1632,222108462866476),(1633,69825901010985),(1634,53332152623112),(1636,69824827269145),(1638,14430085321),(1639,74357129229057803783684231),(1640,141303889002623),(1642,1108007568822427783),(1643,136904701313193),(1644,1153058408234393753),(1645,7382630441),(1646,1148536114896076968),(1647,945863680397541408),(1648,1148553160883445982),(1649,9999712309),(1650,139654017433777),(1651,1013411082570768519),(1652,2150173131189928839054456693186604),(1654,56628204609558),(1655,71335183677961894102401192),(1656,981897982155882520),(1657,8191336241416805433486),(1659,77077433729162198157697205),(1660,21103969139623249424537305625332432900),(1661,9371959419221405409406),(1663,125909182636233),(1664,16040902799),(1665,47834259169287),(1666,1044961022799421613),(1668,572010484829143062),(1670,828761849185247365),(1671,140751247286460),(1673,631424986976139899957829845014),(1675,123709488013465),(1676,125908511432852),(1677,47830433603591),(1678,950360688592978068),(1679,463926292795433001),(1680,463922444504473622),(1681,140754602876991),(1683,16778010641),(1684,47833453633555),(1686,1049450876786745509),(1687,495452590436966473),(1690,8560329651540653170713),(1691,139654017458353),(1692,9371914347487110922366),(1694,463918595878494230),(1695,55530907869257),(1696,8117513257767505510534),(1697,5838782483),(1698,427885400209014792),(1699,1148555359436914863),(1700,6789163015433339699335),(1701,1008890439305035872),(1703,5369094183),(1704,33249149793584996378312770),(1705,122060220457095),(1706,122060220211335),(1707,127008694263955),(1708,136904701649097),(1711,69826370846742),(1713,2576128491667288936085707345477676),(1714,981897982156013608),(1715,124809335308436),(1716,147019596829555599771721415410340885545004),(1717,252559716987521837668862312452),(1718,262463237744553761983627837444),(1720,77078208519396400560676888),(1721,122060220711065),(1722,178283314408939000453610389508),(1725,140204444598494),(1726,60479649685552),(1727,136905774579814),(1728,1008926177124515936),(1730,1819512527600820256),(1731,60480052051990),(1732,8191322730618124664967),(1733,549710364806472495737670254724),(1734,12685050031),(1735,8523669598),(1736,119687567288493311217205314),(1737,120959769190533),(1738,990907379897245829),(1739,77380661416335524486512793),(1740,8560329651539981877273),(1741,6510313552),(1742,963883583378350217),(1743,391853302507315220),(1744,10805035056),(1745,56629010014249),(1746,828750302635253896),(1747,56628070391816),(1748,1121522215726686392),(1749,9187514498681872695496),(1750,11879309344),(1751,56628405936150),(1753,1112492474403037348),(1754,109409930633317),(1755,463926290513526825),(1756,216195324652494865),(1757,140200551743650),(1758,60479649480721),(1759,1148544913673781410),(1760,140203236532386),(1761,11073396786),(1763,1076487318427402390),(1765,1062975421308764293),(1766,6308945939),(1767,1819512527668027438),(1768,136904701649044),(1769,101167217795220),(1771,11073454133),(1772,572013784303591497),(1773,633902377325933420680353144854),(1774,6510051376),(1775,7342691439533838475398),(1776,69825498636313),(1777,40134926172185),(1778,122407539720160235898421252),(1780,6494042131851214160008),(1781,140203236532431),(1782,47833453936665),(1783,6510190624),(1785,8523317280),(1786,14315123785353289572356),(1788,69826371133527),(1789,69825901371479),(1790,262470492037476332793191866414),(1791,1126035160598937763),(1793,105009870405657),(1794,59378795880496),(1795,12684083248),(1797,12684615712),(1798,8523726907),(1803,90716957876322),(1804,114903864606728),(1805,1148541065248735328),(1806,385056),(1807,10847144917140509089798),(1808,130298906443812),(1810,69827176153135),(1813,8523710511),(1815,616563963369094323334083297414),(1816,628947897455209185316324098214),(1817,1824030971037630470),(1818,1116976830361927800),(1819,9150598490336890331256),(1820,53332488560657),(1821,47830903496724),(1822,1148543264406339744),(1823,1148554259388268664),(1824,515044718053547153251739172996),(1825,8117414170329366167661),(1826,9408960999256231411884),(1827,9261310487120478986302),(1828,9445854489051373568040),(1829,1677901844),(1830,1153058409375244441),(1831,6913015855),(1832,252563948965760251819355848708),(1833,1148555360443424943),(1834,125908243038405),(1835,9408956494009484279928),(1836,328776518169952263),(1837,2069021201088279343672041855401988),(1838,74357461319995124302078087),(1839,70126184003803232857030790),(1840,9445854489055131861064),(1841,1112516666678870180),(1842,1143998428126150782),(1843,77078097870495643770126498),(1844,70126183868677649702387846),(1845,14027202670),(1846,1121531562514907305),(1847,4685936918815998361673),(1848,53332488167441),(1849,77379554490089513927573649),(1850,2150190453584585906418744278794244),(1851,6510067729),(1852,32038969473756369778688004),(1853,136904298913976),(1855,1153061707708858541),(1857,76775977064535081310601313),(1858,69825901174801),(1859,74357498236005668106084518),(1860,507587455961990950708201242668),(1861,68917036431392669073858601),(1862,1153061708849864894),(1863,436871705521192977),(1865,70125335395027397794472072),(1866,391830761445179399),(1867,851279296895164548),(1868,74357498236005667501695111),(1869,631419546256495266526410383522),(1870,76775866388575340004229286),(1871,8781695141206782714022),(1872,69825901387870),(1873,981897982156275784),(1874,653661659850286218500846436356),(1875,9445881518899636715694),(1877,55528894357545),(1878,1148540514217820232),(1879,9408843893572164190248),(1882,2576128482901617409591274922622980),(1883,8523206493555462152217),(1885,436889298781020180),(1886,1153058958862942417),(1887,42336097189956),(1888,9187491972984805204020),(1889,74357498236005668105797767),(1891,40133852299281),(1892,9372067513853228646472),(1893,105010273099817),(1896,74959599462587864847687700),(1897,9408879922918737887377),(1898,9187523493784418500680),(1899,8560329651540451713086),(1905,10134478901),(1906,391830761445163027),(1907,137997233012798),(1908,136905708339425),(1909,9076843011745679933480),(1910,1153046863698157772),(1911,616568497062346375368212381864),(1912,8523427210077029171368),(1913,121509860671528),(1914,121502545027104),(1915,120959433744517),(1916,1044961022799741061),(1918,7379382237106830442520),(1919,8523825199),(1920,127008962584740),(1921,125909249663140),(1922,1153058410315178153),(1924,1148522920420991122),(1925,1819524075560075296),(1926,1044962122512277637),(1927,1000287592003346619396503273478),(1928,222108462850094),(1929,1026935627428962436),(1931,14942159966418610733060),(1932,68917073734766663411753157),(1934,5091456808033839826307998886994068),(1935,40134926172177),(1936,125908712800453),(1937,68916889267324277317238932),(1938,53330475188249),(1939,140202833682580),(1941,65894242622850078675615876),(1942,140204444541135),(1943,1153061707104903330),(1944,1153058410314670233),(1945,9445858991005224288456),(1946,1153057309595500744),(1947,463918595274252310),(1948,1067478469435760775),(1949,1153061707642011796),(1952,5838675988),(1953,123160135057504),(1958,463918595274424345),(1959,68917073671711319550927001),(1963,463918595072925721),(1965,9076838540037728886919),(1970,810731505945059460),(1971,74960780054225078624526361),(1973,77380661335266331402272930),(1974,391853302507372569),(1975,8264898002541674569753),(1976,77078208487840416172417049),(1977,1130528865896726728),(1978,1153049613081256124),(1979,633894217187858469662208991381),(1980,77379665184053758474494101),(1981,1153046864033620168),(1982,1153058409174278332),(1984,55528894382121),(1987,1035911484024823841),(1990,53331481927712),(1994,8117472705028484702356),(1995,810731502320386081),(1996,103906600550417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739529 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4640b8ce950391 0x20244c0819b0526 0x208c43888eb020a 0x215c28d87d710d6) (w 0x80e06380810166 0xdac0e488971c49 0x208c0cd813f00de 0x464181883d10d6)) (q (w 0x80c082880903ce 0x146c00080c7022e 0x6059808110ae 0x2060e782df122d) (w 0x312063c0b310aa 0x13842588a6d0772 0x72c73c40c59a26 0x47418c822103a2))) (q (q (w 0x3734791842d018a 0x394c1b285210a9a 0xa4c6a3862b06ea 0xd44353898106fe) (w 0x21543e888591036 0xb3c00086730d26 0x2cc41c87ef0186 0x172c03283e2818b)) (q (w 0x3c8c2238d670b92 0x19633985550a9a 0x11743338d9d0b91 0x18541c2831301aa) (w 0xd8c14582850522 0x351c50486d304da 0x18643c781ab00ca 0x263c3208a8f08fa)))) (q (q (q (w 0x1f4426986b10c0a 0xb3c00086730d26 0x17c408487ef10be 0x19605988390cf2) (w 0x24d41448a951455 0x84444684ad0626 0xd8c1c281971646 0x18a42aa8e530da6)) (q (w 0x19cc032851f1e86 0x31433c85f10002 0x31c4028109059e 0x2cc42f87ef0d26) (w 0xe1c0cb8f9480cb 0xc4a062c3510d4e 0x1814334839b16e6 0x42435888b709a2))) (q (q (w 0xd8c282878e820b 0xf3c2aa86d3152e 0x3140828f430c52 0x433987d100ca) (w 0x31c4028109059e 0x2154061885f0d26 0x2cc3d580b30fde 0x66c4108e4a80cb)) (q (w 0x1fbc42c881b0232 0x30a032c0650166 0x196032867919a2 0x340c12384b119d1) (w 0x1bac1ce822f10ea 0x33040b581670e4a 0xdfc1c3836506d2 0x3cc16f841f04ce))))) (q (q (q (q (w 0x23e2062c3591272 0x12c469f804d1a8a 0x340c1df8875063e 0xd943758725023a) (w 0xb7c20f83810502 0x25ec72d831c818f 0x31416180c706f6 0x216440d80010b5e)) (q (w 0xb7c42a80650432 0xd6449c80f304ce 0x3d0a062c0b3100a 0x67c7ca878f0716) (w 0x262a063c7d1032e 0xaf4375824f023a 0x29406389790502 0x216440d88390bbe))) (q (q (w 0x404188c300ca 0x71c49c80f304ce 0x20141ac82df05ea 0xaea062c0c50166) (w 0x199c44682b1047a 0xd441b18315061e 0x31e1058387070a 0x45e0cf89cb0f1d)) (q (w 0xb4c15d80b90f1d 0x177c2c64167857a 0x45c1ba8167018e 0xc8c5da820b0c56) (w 0x2cc3e884d30212 0x722063c0010ce6 0x46409f8e1d1a36 0x206c06387ab0336)))) (q (q (q (w 0x217c062806510b2 0x2fdc18e40c78166 0xb7438e811792a6 0xd44139830f0e4a) (w 0xdac5c58381070a 0x4840f2877882cf 0x27c3bf82d50496 0x65c0cf8d490f1e)) (q (w 0x2ed4149820b02ce 0x42d781090646 0x86405987d110b2 0x3d45838cf882cf) (w 0x46471d8385112e 0x29a40b387ab0336 0x42d780b306d6 0x31403280c70432))) (q (q (w 0x3161b58d9880cb 0x2cc33c80af0375 0x2be03280010106 0x199432d85df0fa9) (w 0x59e538814e818f 0x2a840c584e31949 0xac450683630322 0x26043cc837f1472)) (q (w 0x414533835106ba 0x1f8c42282cf035a 0x426987fb10d2 0x22dc33286610cb6) (w 0x424603839b0a36 0x243c36b86790be2 0x15c2082c065015e 0x3c6423783511442)))))) (q (q (q (q (q (w 0x11c5e48f230626 0x196c084800f0762 0x22dc25c86650cd2 0x5ae1b586790be2) (w 0x15c42908ed709b5 0xd441b58381032e 0x2f741da86b1087a 0x301c000810502d6)) (q (w 0x22dc25786610212 0x17c403280af0a36 0xf5c0ee41058cf2 0x2f241e78dfe82d7) (w 0x198432d816b1542 0x364c45b84b90cca 0x1ac455b831282d7 0x1e9472e89808323))) (q (q (w 0xe1c0cb85708377 0x37fc2e982cf08ea 0xd440dd81c10f76 0x5ac1fc83ff0322) (w 0x199425c8105074e 0x301c32d86610cd2 0x146c0008109116e 0x1fea082c065015e)) (q (w 0x1bac6c2416b9b82 0x392c07780f516c2 0x5ae0b587f70336 0x21143fd81c71bc5) (w 0x5ac1a888eb062a 0x7ea0b5cdd30a36 0x2afa0eec7b70dae 0x7ee0cd82cf155e)))) (q (q (q (w 0xb3c03f836716d9 0x2c044f886ea8407 0x7760ee879e8423 0x744019422f9e82) (w 0x26ec0fc822300ee 0xe7416388f9082e 0x5bc0b2816d0876 0x29a41c2835b06aa)) (q (w 0xce167836b0a12 0x1e9c3bb845f0092 0x7463cf87ad0f62 0xca111c0ed1e81) (w 0x117c167836b02d2 0x1e7c603839b00e2 0x7743d387b10f5a 0xce03280af020a))) (q (q (w 0xcc076810b03a1 0x1744032810503ba 0x80c3fd4033815e 0x1c640e86d7108a) (w 0x19e403880ed045d 0x3140328105015e 0x19e42f880010066 0xa0c5744033800a)) (q (w 0x1c606980cd080e 0x12e41d381bb0321 0x196c33086690cca 0x6ee28d8a9b180e) (w 0x128c05a808b00e1 0x24fc0cb819f0efa 0x40c085877707ae 0x1e7416781dd0376))))) (q (q (q (q (w 0xb3c1b340718f3e 0xe9c3dd819103a3 0x301c0dd86610cd2 0x1c4111851b1536) (w 0xcc08280af0002 0x6b4615403380ca 0x301c6e983b10836 0x1e9a038cf4f0ba2)) (q (w 0x1c2082c2f1057e 0x19408281090646 0x1df2038c033015e 0xaf4169824b0112) (w 0xd4418583070a12 0x30ac1a88a20820b 0x19a41d88393061e 0x3d3c2e88c071ba6))) (q (q (w 0x6ee28d8323116e 0x34425d8ae9099d 0x1a404a8a190eee 0x93c182825283bb) (w 0x77604481dc8407 0x7740658ae9180d 0xb4c0cb877d0172 0x26042848381057a)) (q (w 0xdac28d835106be 0x113c06a41dd8f3a 0x644358823f0882 0x45a0c8ce47111a) (w 0x385c189411786d6 0x18e408b82dd0ca2 0x1c84395871b09f6 0x38741c282731716)))) (q (q (q (w 0x86400085af0702 0x117c3d687b1000a 0xdac0dd87a703ba 0x194057803300e2) (w 0x19045bb863c846f 0x8e211fce2b09f6 0x8fc30c8191111a 0x64672386b10c0a)) (q (w 0xd54243843b11f1 0x191c0b7816506b6 0x1c7a11cce2b0a12 0x174c1ca811d1c66) (w 0x199c175831d022e 0x29a42d7865d05ba 0x8fc30c8f3906d6 0x2b1c1b586051c56))) (q (q (w 0x146c0008669099e 0xcc10c80af00ca 0x1df211fc071000a 0x391c0c886b11226) (w 0x146c000823f0482 0x1eb43d8879d000a 0x6ec3d381dd08be 0x2bc019807106d6)) (q (w 0x64611b819700ca 0x2ed416e822b0625 0x6440fb820b12a6 0x6ec3ce87a703ba) (w 0xcc05780650002 0x2d120c8c07106d6 0x13ec1d081170c72 0x1c8439586eb0e36))))))) (q (q (q (q (q (q (w 0xe145c582731e22 0xdac53483811c3a 0x1a2c71241bb88be 0x181421d86b1147a) (w 0x8e40b7816506aa 0x15fa0b2c36b0a12 0x128424d801b0972 0x2d40b282bd1322)) (q (w 0x6ec0cf877d0112 0x117c024820d020a 0x1eb43d887a70eee 0x64408481030216) (w 0x19428d80010b5e 0x140198219015e 0x66c0b8407180e2 0x416002811910ee))) (q (q (w 0x41434986731475 0x38c0b2c36306d2 0xb0c0b4417186a2 0x23ac08281651c96) (w 0x19428d800102e2 0x1c820b2c0710232 0xd4438d85090596 0x17dc14f8241040e)) (q (w 0x357c02a82dd05ca 0xdac6f68321063a 0x16bc08c8165018a 0xcc10c80af0002) (w 0x156038822300e2 0x1e943bb83231ba5 0x301c25d80c7075a 0xc2412740719536)))) (q (q (q (w 0x125c5528ce51252 0x244063840d095a 0x42c3bb83d7041a 0x177c03881090206) (w 0x7047438dfe80e3 0x199406383a70f4a 0x2a6c603865b0cc2 0x15403882230bbe)) (q (w 0x19400080af0066 0xbd41b286028067 0xb7c1ac816901e6 0x2cc49988591082) (w 0x2cc3f78805059e 0x19a45fc86b080ab 0x168c18940658cc6 0x2a42057c6b100e3))) (q (q (w 0x62a063c1f900ee 0x12ec51c8397024a 0x3c8478184cf03da 0xac40cb854d1b02) (w 0xe1c1ba8e531a8e 0x134c1a8835d1302 0x1543e880330b02 0x433986930166)) (q (w 0x386c6a38e6682cb 0x183c30886410c32 0x19cc0b286b10c0a 0x19e436e82cf0d26) (w 0x30c3e880330002 0x89a0b2c0b30fde 0x31e2848221018e 0x16ac59182eb0401))))) (q (q (q (q (w 0xe140f5819717a6 0x1b4c504836304da 0x19cc3148e1b1ca6 0x1a9c34f86dd059e) (w 0x59428f8f430d46 0x401985810cf2 0x1fbc02a80c30fa2 0x66c09f41658166)) (q (w 0x2cc3d581698232 0x1fbc0b287ab00fe 0x1eaa0b2c0b31072 0x1540b28109143a) (w 0x15605988390fde 0x1a8c31482e31b01 0x169c70d89a10da6 0x1a4c3e885811e06))) (q (q (w 0x370c1b982650ce6 0x2cc019800105be 0x1f4440288791d36 0x16042ec81e30166) (w 0x1de20b2c0010066 0xc8c2e68a75011a 0x16c4062885e82e3 0x32342d381710f56)) (q (w 0x3c340f1816503ce 0x2cc3e880550bb2 0x15600080330b02 0x19658e8065061d) (w 0x2cc041827910f1 0x26020b2c0330002 0x1f8a0b8c3931eb6 0xd440b887bb1326)))) (q (q (q (w 0x12e41d98f21015e 0x196c33086690976 0x42445b8279180e 0x5aa0b8c51b0b02) (w 0x66c08c80051be6 0x5c433c83310f3e 0x1540b280010066 0x6464c982be8317)) (q (w 0x64408c899302d5 0xcc400282f10316 0x401981710cf2 0x1941a8805502ca) (w 0x5c428d86790662 0x4019805502ca 0x5ae0f68dca80cb 0x6420c5cf410f3d))) (q (q (w 0xbc41a8818b1e82 0x3b4000803302e2 0x62e02a816500ca 0x8e20c8c2230f3d) (w 0x31c1c281c71c86 0x1ddc02482cf08be 0x29a40c88f410fee 0xcc40c5822f06d6)) (q (w 0x5c428d8679000a 0x40c07680010066 0x1540b280650216 0x31e0e887ea80cb) (w 0x23ac0c5c9451089 0x1fac28d819b018e 0x59403281710f4e 0x19602a80330002)))))) (q (q (q (q (q (w 0x3b0a063c16500a9 0x12e41cb8f21041a 0x2a6c603865b0976 0x374c2ec8f0d0b02) (w 0x38620b2c3230212 0xab4127417180d2 0x2a41368a71111a 0x80c0b880348323)) (q (w 0xdfc3be82bd0172 0xdac1c08197033e 0x41201ac3510f6e 0x32341cd8035018a) (w 0x17640f1835d0152 0xd64c082930b02 0xbac17481910725 0xd405740a98cba))) (q (q (w 0x3c0c28d84d31e3a 0x1542d385b102ca 0x31c0f38c8d0152 0x1942ec8f0d03c6) (w 0xd600080330b02 0xaf43be8089049d 0x2a61c0837f033e 0xc8426c8ebf1ac5)) (q (w 0x1c6c08b82071112 0x2a41ad83550e42 0x1ec40ea836b1c56 0x1240f382f10432) (w 0xe6c2ec85af1e82 0x1410680ed191a 0x16c401a81030726 0x181464681e31e1a)))) (q (q (q (w 0x17642c081e70b4e 0x15403280c702ca 0x37fa01ac0010066 0x1f8c34986731bd6) (w 0x176401a879d018a 0x5942c081e71e06 0xcc02a8065018e 0x3143d340358002)) (q (w 0x1f242d8884502ca 0x78c02a81e70b4e 0x1940638c8d0bb2 0xd400080330b02) (w 0x1bfc35180c2806b 0x16940418ef100ab 0x175c47085810756 0x19601a80330002))) (q (q (w 0xeac2d2821500a9 0x42eb88e10b02 0x19417880350066 0x36041eb8e9280ab) (w 0x12ec25c839714e2 0x88c3e740a98cb6 0x1a8c553878f0152 0x2cc06187ef0f56)) (q (w 0x265447081c7037e 0x16042eb83ab0b4a 0xd4780806503da 0x15602a80330002) (w 0xe5c5d583d70809 0x2fd461f8b090206 0x1940f680550a36 0x6fc2d288e10c22))))) (q (q (q (q (w 0xd478083ab0bae 0x600080330b02 0x219c43785c7101d 0x347c43740338ff2) (w 0x8ca01ac8670ff2 0x21a202ac7ef140e 0x3a2a032c8710b8e 0x3e0443040a98b8e)) (q (w 0xb7c02a80650152 0x25d4408406589a6 0x202440287e50153 0x3cd42868065015f) (w 0x401988c50d02 0xd601a88428067 0x25d443440658002 0x2182059cd1f10aa))) (q (q (w 0xb7c02a80b312ae 0x200202ac0af09a6 0x20f441d87eb14b2 0x1ab4286835100aa) (w 0x231434086571e6a 0xce019860500ca 0x1fcc5038a450ff5 0x215202ac4d30fde)) (q (w 0x7fc18d897513ae 0x89c03b8eb480cb 0xb3c08e811b1272 0x21c40e78c9f0706) (w 0x19442b886b10c2 0x2a44024065800a 0x19602a80651012 0x1fac4008cc31089)))) (q (q (q (w 0xd436a8065107a 0xce2f680010066 0x291201acc5b0f4d 0x1b543db80658a52) (w 0x3dec63440778f6a 0x376443d40a98a36 0x1b6c059c867015f 0x1f6000807d0152)) (q (w 0x1ed436d8f350d01 0x146c00085ed00fa 0x3cd4775407d8066 0x45ae851b0ab2) (w 0x1b6c36b80b28187 0x403e85ed0186 0x17b4774407d8066 0x21bc059c6db1e6a))) (q (q (w 0xcc28d800100fa 0x1f4059884280fb 0xce019851b0002 0x43fc8d1f10cd) (w 0xcc61e89de80fb 0x34f430c81b68187 0x46427085211af6 0x30c7ab83bd00aa)) (q (w 0x132a061c3bd00fa 0x284432d88ed0d4e 0x1eaa062c109064e 0x1540628b5d00ee) (w 0x30c2f6807d0daa 0x1eba02ac0330002 0xcc61e8f871eda 0x1fcc42b800110de)))))))) (q (q (q (q (q (q (q (w 0x37843d7407780aa 0x1b5443885ed018a 0x154437885700ee 0x31e202ac0330002) (w 0x378442289ed0a42 0x30f43d381ff0232 0x20e400088430066 0x1de02a87eb107a)) (q (w 0x17b40628de10f4d 0x20e403b86d5108a 0xcc00080551086 0x243c7b387b480ab) (w 0x15400087f910de 0x3de440e40778066 0xcc03b89d100fb 0x2bc437403380aa))) (q (q (w 0x1b6c36b884310ce 0xce00080550066 0x15633989bf1579 0x21ea03bc1a1120e) (w 0x1234167807712ce 0x210c42e80330002 0x23ba03bc0010ff2 0x158c2908d471302)) (q (w 0xb3c24687df0342 0x2174000887b0d26 0x2be66880010ff2 0x203a061c3591405) (w 0x217401980af0302 0x1dc00088430ff2 0x2be1b5887a80ef 0x3312063c07f02d1)))) (q (q (q (w 0x162c55a410580fe 0x21a408bc48d059e 0x4146b887b68237 0x5967968ef2823b) (w 0x5940b8c8151ed5 0x20c08e87bb0ff6 0x3a8c7018e8c823b 0xb3c0b885170a3e)) (q (w 0x1f243f587a7108a 0x20c03b866f023a 0x3dc442f411d8066 0x1dc08e8e610f56) (w 0x365c7a1411d8066 0x1dc0198e6104ee 0x156246805482cb 0x20ec3f589371001))) (q (q (w 0x3b472281a100aa 0x20543578f3b06a2 0x1a4c0198077187a 0x604653405582ca) (w 0x145c28f8d971de6 0x1dc0b28055187a 0x20440c087fa80ab 0x47461e805510be)) (q (w 0x259c400405580ee 0xcf4724411d8302 0x14a40198077023a 0x259c3d3411d80aa) (w 0x47461e81659bc2 0x1eaa02ac07700aa 0x4763f78e61018e 0x30f40b8c0811009))))) (q (q (q (q (w 0x1543f78855023a 0x2baa02ac03300ee 0x32443348a730d22 0x295208ec109062a) (w 0x22dc26886691852 0x42408e835f0d4e 0x19bc34388790323 0x1dc02a86d50066)) (q (w 0x6dc1938170836f 0x5c603b87ef10aa 0x20e40b88f6f0f55 0x46e0b2811a82e3) (w 0x46a0dbc36b0ff5 0x59442287b700fe 0x250c3f5411b836e 0x6844a141658342))) (q (q (w 0x6ec50389628377 0x46c0d084d302ca 0x644062411b8daa 0x30c4084165864e) (w 0x1b544b380c38342 0x46c0b286d51136 0x64603b805502e2 0x6443f581811001)) (q (w 0x1540b8811b02ca 0x1f2c041405580ee 0x1b6c4e88dd11ef2 0x185a03bc0550066) (w 0x1dc198411b9a1e 0xcc04187b503f6 0x43fc80550a36 0x2a602a80a900ee)))) (q (q (q (w 0x1fc5578b2d1da1 0x1fe416788430f6a 0xcc03b80830002 0x403b87b50336) (w 0x2a8471a816682e3 0x65c0cf8797141a 0x199432d81090fbe 0x2bc1c2851b116e)) (q (w 0xb3c36b85f10066 0x403b87f90152 0x1b5c43c805502e2 0xcc02a85590152) (w 0x15622a883e8067 0x132a054c5210d85 0x1b5c56f40af8a26 0x107421184a682cf))) (q (q (w 0x5c461f8ebc82e3 0x15bc25c85150d2a 0x5c628a8573035e 0x64609f8bb907e9) (w 0x19aa0e8c10f0279 0x5c20eec1c3038a 0x43454d41e38a76 0x2f320fdc4b718be)) (q (w 0x806272866b0b76 0x174a101c5570d7d 0x81e33b84e50cca 0xf9210ac67519c1) (w 0x8a2111c4670036 0x14dc0b8422b8726 0x14ac31086c2845f 0x4fc013813a8467)))))) (q (q (q (q (q (w 0x8141e2893c846f 0x19d429f826a8473 0x1ac434986dc847f 0x1d455a42418d66) (w 0x3544305843717d2 0x95e292848d0c7e 0x19bc2c085d50b91 0x1e14050880084cf)) (q (w 0x195c3308aee84d7 0x13402785b684ef 0xe1213ccb4f027e 0x1346b6427d964e) (w 0xc8411b813f05ca 0xa2656c827d063a 0xa4632e866909c9 0xaae1ca839709c9))) (q (q (w 0xd8c1b5823f0ee1 0x10ac2a8818e8563 0x1c2c28b837702c2 0x11141c9826904c6) (w 0x220c0104161824e 0xd440b081970356 0x5863b0877302b2 0x63e39587670c19)) (q (w 0x1382134c5d50b51 0x1fb215fca27159e 0x7142e742c789da 0x19dc1e982e38382) (w 0x152465343038f9a 0x4401430b8a9e 0x2ccc13a82208637 0x186c3ba41cb8396)))) (q (q (q (w 0x7140e08a7a8673 0x17844c1876a868b 0x1dd40ff82cf118a 0xc9c3b08ba30ef6) (w 0x4c00e81c50652 0xce21a4c9490032 0x4c00e83291746 0xce21b3c1c50032)) (q (w 0x64009801d148e 0xce61a487e306ce 0x1dd21a4c36b0d7d 0xd9e5d1877b1986) (w 0xd9a1b9cda30ee9 0xd343b081c5064e 0x7400c80130ce2 0x1dac565877486cf))) (q (q (w 0x1d841b38da9148e 0x4c00e87e3069a 0xce619c86710032 0x1dec3b58a590ee9) (w 0xc9c2f085db0ec2 0x1a4c46286d50652 0x64009801d1292 0x27c16d43398672)) (q (w 0x6412e824d1cd2 0x93613181c1037e 0xb6e15e82d30d2d 0x29521a6c4b703b9) (w 0xd9e0df81c3064e 0x178c53183730ec1 0xdac00c8013003a 0x17b416d8d7c86ef))))) (q (q (q (q (w 0x743b685af0c36 0x1d8216dc0190026 0xb6c3eb85dd0302 0x39ec34387d106ee) (w 0xd9c3bd87e30ce2 0xb6e00e80130032 0x1d841b380810ef5 0x7400c80130652)) (q (w 0x7047418a2c86ef 0x4c00e837304c6 0xde63f1836b0032 0x1f4436d859906e5) (w 0xdac1bb87d306f2 0x1d841b3877b0fc6 0x7400c80130652 0xb6e19c870b05b6))) (q (q (w 0x1db219ccda30ec1 0x27442f387d100ca 0x1f342d78329049a 0x4c00c87df05b6) (w 0x1dec1b58339003a 0x74009801906ce 0x368c3bd424d8fbe 0x4c00e87df06ce)) (q (w 0x1b5475343398032 0xce41b183678cda 0x9343b885af04c6 0x4c00e879d0fbe) (w 0x1b5479843398032 0x1dc433683390f76 0x6400e879d049a 0x1d82126c7df0026)))) (q (q (q (w 0x177448a4339859e 0x70400c8e2f0652 0x1b5474e4373838a 0x7140e081830bb6) (w 0x38c21bbc66f04c6 0x1dc2ea8a2d118a 0x1f5c337837306ee 0x1f7c16d87cd049a)) (q (w 0x1e7413181c50382 0x936349834c80ef 0x7140e080190f71 0xd3645c853085b7) (w 0x357a10ac53f0429 0xf4c1a2437386d6 0xdde49c877a868b 0x295203bc00100ed))) (q (q (w 0xde60df81c30646 0xed21bdc45917c1 0x1544215437d8d22 0x93633a824c8707) (w 0x1f8c1c5c1a11be5 0x3b454d870b0fa2 0x1dcc25b893306b2 0xe3600c8013003a)) (q (w 0x29cc1bc81610625 0x12dc1c687bf0212 0x743b981bf0386 0x1e7403b80190026) (w 0x8141e085b880ef 0xde62a5838282c3 0x25721c1c46707c9 0x2d5c5d8438d8bc2))))))) (q (q (q (q (q (q (w 0x1dc0d3826306ce 0x18cc31884190c2e 0x98c12e85e30bba 0x18642468cdb0f76) (w 0x1cac5ad85648723 0x1f6c3e2892716ee 0xb2c30d8077034e 0x186c1b58d7d0c7e)) (q (w 0x3a84612439f891a 0x35f4161839f0a56 0x2c5c3b9439f8c36 0x1aec3f180010d26) (w 0x7400988310c32 0xe961b185210032 0x1dcc1dcc24d0fc5 0x740098001077f))) (q (q (w 0x2e945ef43c18032 0x10e41e087db0f8a 0xe946be863f0596 0x282c0d38963091a) (w 0x74009883100ee 0x170c0a043a58032 0x1efc18980ed0276 0x70c3a187471b9e)) (q (w 0x1dc3ed87c5037e 0x14ac1dc43c186a2 0xee428883c08773 0x25cc16180010ee6) (w 0xe044b18a0b09e6 0x69c00c8013003a 0xce46be43b980ee 0xb6c69e87748673)))) (q (q (q (w 0x77425783910232 0x1f8c33686931af6 0x4c00e84d30a52 0x148403b83e90032) (w 0xee43ef83bf03bb 0xe7c00c8013003a 0x6400e80130eea 0xedc4d387608723)) (q (w 0x742e585d30bba 0x7140e080190026 0x177419c439f80ee 0xce600c8013003a) (w 0xce417188c51485 0x19c41c8839f0c32 0x4c00e81dd0ee6 0xee43ef82630032))) (q (q (w 0x1dc0d3848d0ac6 0x9341b587e283bb 0x1fc08b42e383ba 0x38bc2ea87610ed6) (w 0x1f5c33782e305b6 0x70400c8013003a 0xe9403b83e9038a 0xd9c3f1411783ba)) (q (w 0xd8c1d282db86d6 0x98c08b85af03ba 0x4d453b8b52822f 0x11d458f413581da) (w 0x181c59e41dd868a 0x158c31f876b0a4a 0x69443f813b046e 0x8410287bb0926))))) (q (q (q (q (w 0x43c54b8d871142 0x1dc30d837909ce 0xf340ee87750c62 0x1f6c3e2826308a6) (w 0x1f8c08b87c9199a 0x4c0008773049a 0x20620d2c019003a 0x145c34a80090dba)) (q (w 0x333412681a50856 0x1dcc08b87c90ab2 0x7400988310002 0x2f8c2d941a58032) (w 0x319427641dd8b6a 0x7140df838c85c7 0x23146f087e28673 0x28c0104345834a))) (q (q (w 0x7415e82d3049e 0x7040df80190026 0x98c1b182da86f3 0x1eec2f3837884c7) (w 0x69408b87c9059e 0x176c1a2830285b7 0x45e0d281170f92 0xb6c0d2826312e5)) (q (w 0x3df208bc077022e 0x1b6c03e8cb7060e 0x4bc0868cb680fb 0x1b6c009801d00ee) (w 0x1f444e883e900fa 0x43440e41a5822e 0xfa403e81a504c7 0x1dc0978013003a)))) (q (q (q (w 0x45c3e886db13a2 0x29ac08d8b8e80fb 0xc1c1bb411b8a36 0x2074076811b06a2) (w 0x97403e87c90672 0x274400c8013003a 0x1f608b87d10db6 0x146c126827b0fc5)) (q (w 0x43b981170fa2 0x74009807d1062 0x126c2b741a58032 0x46c1178f210a82) (w 0x9ee12e851b0452 0xb6e1268df30fc5 0x4c41880010ee6 0x9ec1a88019003a))) (q (q (w 0x1f440d282d30042 0x20c40008773022e 0x6403b819b00fa 0xb6a010c013003a) (w 0x43b980770336 0x74009807d1062 0xf642e741a58032 0x46c1178f751e42)) (q (w 0x19dc0d283510452 0x70412e80210fae 0x1dcc08b87d1038a 0x4c03e88310002) (w 0x20b2010c019003a 0xac4088811b8dd6 0x4ec0a0804b00ea 0x1f6c3e280090eda)))))) (q (q (q (q (q (w 0x1f441880010ee6 0x66c00c801d0026 0x69608b87d10a36 0x1ac44e2836b04ed) (w 0x146c11481a51932 0x70c12e831301da 0x1f8c0008773037e 0x66c03e88310dae)) (q (w 0x45c3e8802100ee 0x86009801d0032 0x43b982b10701 0xd4400c801d0026) (w 0x1f4403b819b0042 0x6403e8831022e 0x15ca010c013003a 0x441841178a26))) (q (q (w 0x74009807d034b 0x9343b9407d8032 0x74009801900fa 0x6fe33b859680fb) (w 0x1f43f1836b02b9 0x7400980210ef6 0x284a009c0770032 0x49c48d40218946)) (q (w 0x576009822a80fb 0x109c0ae81a11b01 0x576009841b0842 0x70633a836b0ee1) (w 0x1dea0e1c5e71189 0x1b420e2ca7d06b2 0x154c155422b8daa 0x3602126c0130cea)))) (q (q (q (w 0x14842a086c313f2 0x23e45a4825684bb 0x1d6c22d83c70a62 0x13dc39485b30e7e) (w 0x223c5bb864d0c92 0x19dc3ba861b124e 0x43c08a825d09de 0x2b6416582c30512)) (q (w 0xe243af836b070a 0x106c2108395084e 0x5742698013072e 0xe02126c24d0ee2) (w 0x33c40ae8393038a 0x109c210841b049a 0x229c275415d8026 0x934678815d0382))) (q (q (w 0x106c2108395084e 0x5762698013072e 0x70624384810699 0x173c2e482b30c69) (w 0x9363a98758838b 0x297a12bc5db1791 0xb44323425d81da 0x17840ca427b8926)) (q (w 0x13340768c4116c6 0xbc41cb83930732 0x109c20d84210432 0x5745bf81a50026) (w 0x4c213841b0842 0x106c21084271d46 0x28c25442b18026 0x69216dc4050816))))) (q (q (q (q (w 0xe541c982db0bce 0x109c751815d16fe 0x1d84009841b0842 0xe5c1c98c450562) (w 0x19bc12b42b18026 0x1ddc6328d8084af 0x13345398c4501da 0x5745bf83970726)) (q (w 0x4c20d8421084e 0x335a158c2b10ef6 0x148465e42db864a 0x1dc444386930daa) (w 0x4644e88d8100ca 0x1ddc16d8775064a 0xac41c9839714e6 0x106c210815d16fe))) (q (q (w 0x1332181c013084e 0x1ddc18187611572 0xac41c9839714e6 0x106c210815d16fe) (w 0x24aa181c013084e 0xce633780830bba 0x25246c08e6f0ee1 0xce43ba832917fe)) (q (w 0x10840ae8b7f0606 0xac400984270836 0xd144f08776868b 0xc0c19c8775077a) (w 0x10840ae8b7f0562 0xd1600984270836 0x1941bbcc451b01 0x1dd41a2866d0ee2)))) (q (q (q (w 0x2dfc1cb83930672 0x109c20d842102ba 0xd1618182b10026 0x67444384d70ac5) (w 0x3cc465e87770a42 0x1dc433686930daa 0x1dd41a2848d00ca 0x5745bf83030672)) (q (w 0x4c213841b0842 0xe4c21383770562 0x4c1cb841b0842 0xe5c1c98c44868b) (w 0x175401943778026 0x1dd433781c506f3 0xe541cc877100ca 0x5745bf834507d2))) (q (q (w 0x106c21083771b02 0xdde1588013084e 0x3c241b3826505dd 0x1a4c0ca866b0baa) (w 0xd141bb866d0066 0xe5c1c983990606 0x106c210815d16fe 0xac41f48013084e)) (q (w 0xac630d8d2e832b 0x5745bf81950349 0x4c21384210836 0x15140d68b22832b) (w 0xd1629e8c96834b 0x5c21bbc537192d 0x33041c243898dae 0xe4608384cc871b))))))))) (q (q (q (q (q (q (q (q (w 0x24e04980870ee5 0xe7e04680990ee5 0xc0ec82f90109 0x34b426642f9800e) (w 0xee618a83a58d22 0x2c2a0d4c1a91105 0x1d221dfc49b0942 0x3bc77243c1824e)) (q (w 0xf1665b881c8787 0x19842238c090d01 0x132c268889d0cb6 0xfe6732815287b7) (w 0x443d80c50486 0xc8c353815910a6 0x179c06243ff83ca 0xed4539441191ce))) (q (q (w 0x16f41ed865b0a3e 0x794208811d07fe 0xfe208ec32703ce 0x11c2d081650806) (w 0x47461e80c517da 0xdf453940c5864e 0x204438780c4823b 0x13442468732818b)) (q (w 0x214c4e886a710be 0x1a1433484b7061e 0x179c4228b990cb6 0x5961928cd710e2) (w 0x1a1c32d8bc50999 0xc9466b887102ca 0x3d04478416590d2 0xfe6108844a86fb)))) (q (q (q (w 0x319442943ff8222 0x66c2b185211942 0x21144e8885f091a 0x1dc41be86870bce) (w 0x71c0b280ed0206 0x5960f381e5064a 0x204209cc0ed0271 0x21ec06287b702ca)) (q (w 0xdf61a88a0282cb 0x10463db819b0ff6 0x269220bcb5d1089 0x2564340441b821e) (w 0x7ac2668c290b36 0x214c47884ed096e 0x269442244258ff6 0x10ae05a80ce884f))) (q (q (w 0x21c221bcb9110e1 0xb3c6be4417882e 0x11165808b848877 0xb3c113806d1c96) (w 0x1fec0e3883310ee 0xbfc18484250232 0x1b640880c50f6e 0xc3a212c11913d1)) (q (w 0x4640ff8425125e 0x291c21344259022 0x21ec08c842510e2 0x3b450244258ff6) (w 0x16146d483b91d92 0x214c2768a9f096e 0x1b43fd87b7084a 0x204406281650822))))) (q (q (q (q (w 0x3143db819d10f6 0x19fc1e2406d90f6 0x21a2208c9d10612 0x1334640839b1722) (w 0xc24774865b1afe 0x8ec6bf4425838e 0x1fec0e384250d0e 0x378c42244118822)) (q (w 0x1fec036885f0822 0x204406287b702ca 0x3bda036c87b038e 0xeac1c740c5808e) (w 0xd646eb41659902 0x10962a5800a8823 0x2ef2213c3590351 0x10c26644518256))) (q (q (w 0x12dc22cc04708af 0x1b6208806c88bb 0x144c58584511151 0x4ea208c4b711ba) (w 0xb260ce82c916e2 0x3b40e382a103a9 0xb22249cd1908bf 0x2044081877107aa)) (q (w 0x124c208885f15a6 0x3b400483ab038e 0x2112208cd190086 0x79c3fd84111872) (w 0xa84408449381da 0x3b40e387b70926 0x124c150870e8927 0x1392249c1c701da)))) (q (q (q (w 0x125633b85c908ea 0x12dc266804708a1 0x2dbc2af44b18926 0xe6c422848d07e2) (w 0x132c25884110a1a 0x104624984b7099a 0x12dc2088a9b10bd 0x14409f44118926)) (q (w 0x1fc0c8449380de 0x135e74c8bc88963 0x136633b83d91461 0x116625b845908a1) (w 0xe6c26dc8d5086d 0x7543db8a7d1732 0x71c0f982f109da 0x1fec43484b709a6))) (q (q (w 0x117622e841108b2 0x326a22bc4b708ad 0x40c58587710a7a 0x132426685190a26) (w 0x7ce25b845703e6 0x15043f18aab086d 0x11c1cd8869038e 0x116422e885f03e6)) (q (w 0x12dc05741f38822 0x12dc0e384da815f 0x12dc5cc839b10d2 0x11660238451008e) (w 0x35222ec3b7139d 0x7120c3c0cf030e 0x8b42e7423d847a 0x13bc11e81870486)))))) (q (q (q (q (q (w 0x1e64438867708ba 0x164c4cd857b0afa 0x1edc1cd84b7038e 0x117c22c418790be) (w 0x10dc434422d8822 0x112421e8186847b 0x21141da85410aa2 0x4bc11e8b031556)) (q (w 0x21a40e387e3045a 0x10440f980470736 0x752023c04708a2 0x217c5bc8ad30592) (w 0x3b41148b0915f6 0x71c3f18457099a 0x366a0c3c047096e 0x217c28681f3891a))) (q (q (w 0x211425b82290992 0x279a023c047030e 0x12ec5e7418780de 0x8f60008852845b) (w 0x3d92023c06d008e 0x1b625b8a9b18be 0x1b442ee8c1f04c5 0x317c197832b0db6)) (q (w 0xb2629b800a84c7 0xe42134c58104d1 0x40c265432f875a 0x195c28543918976) (w 0x2bc164853701ba 0x267c13340af896e 0xe52208c5811afe 0x362a021c04301be)))) (q (q (q (w 0x6b40ab44378a82 0x3d94057810c88af 0x12f428984cb1892 0x2ba422785ac815f) (w 0x48c275444f8162 0x39e2f080e688b3 0x11765bc83cd0029 0x13f4234843f194d)) (q (w 0x146c44c8ec088bf 0x329a26dc1ad0db6 0x50a270c4a10936 0x2b2c40341438bc6) (w 0x13ee3388c9289c7 0x141629e8519194d 0x14be09481230ef5 0x22f2299cb051011))) (q (q (w 0x2bca2afc6791586 0x329c12d826506c2 0x30ec74683670a9a 0x19b42d783630daa) (w 0x157e193855f1022 0x22f426d81bb1009 0x1a022afc55f0cf2 0x20d415f45758bce)) (q (w 0xcac08c8575057f 0x1a4c336855f0f42 0x157e4a485af0daa 0xce42bfc1830065) (w 0x1b542c2855f1012 0x15543b48f2e8abf 0x18646bd89eb0a9a 0x22f440082cf1afa))))) (q (q (q (q (w 0x231434288050bc2 0x19b43df867909b6 0x162e36a855f100e 0x464404866d057d) (w 0x16642c587a10fb2 0x1a4c336855f100e 0x178c66e42bf8daa 0x157e36a88fb0da2)) (q (w 0xd1c1a5812b05dd 0x147c28b866b194e 0x70c2ee8f33179a 0x1b44349866d0656) (w 0x157c25b86d511f6 0x147c79941c38e16 0x3a342a48ca7199a 0x12dc2af81c31876))) (q (q (w 0x70e36a86930cda 0x70e0e182bf1005 0x25442a5845d09d5 0x201215fc4b7199a) (w 0x70c40884db12de 0xd1e3f2832b059e 0x4ac0ae88b11891 0x12dc15f890b1786)) (q (w 0x57640087bf0ce2 0x20045238d8f1011 0x20140e188110a52 0x138a15fc34713a2) (w 0x222c15f88031b52 0x1f941a38a471012 0xafe40081c31022 0x196c57d8c3f1031)))) (q (q (q (w 0x146c1a3c6810cae 0xafc2f386db09c7 0x37843d0455f9002 0x162e10c8679117a) (w 0x157c402888b1bf1 0xafc0ae88030672 0x20220aec1c31022 0x70c408833900ca)) (q (w 0x298c40442bf82ba 0xafc3f2803312ea 0x5741f481c31022 0x143437087a0857f) (w 0x70c03288108673 0x1864655455f82ba 0xcc2af8809186a 0x2044294815d07d2))) (q (q (w 0x204415f858b0386 0x3bd462442bf8386 0x1d24272812b072a 0x69c3618521192e) (w 0x19c40e188110f7e 0x57415f8803096e 0x249c29083c08abf 0x2044445855f0f42)) (q (w 0xafc40185af0386 0xf060e1881106d6 0x132445883d91781 0x2f2a2afc4b70ce2) (w 0x12dc2af839b130e 0xf0440481a10ce2 0x57424682bf1006 0x4b409582aa857f))))))) (q (q (q (q (q (q (w 0x35ac19b43c19556 0x157e007810c866f 0xf122c5c2cd0449 0x1b6c62f82631eca) (w 0x136c1f482639cf6 0x5742c282bf100a 0x3dec6588a448b1b 0x16142c688030a36)) (q (w 0x5741f481c31022 0x163615f88050db6 0x15bc2708e850f09 0x146c522852102e2) (w 0x5740e188111006 0x70e15f88050db6 0x12dc15a806d0695 0x201c0e18671045e))) (q (q (w 0x201426d86db0b1a 0x1664131406d857e 0x1b440480831006 0xafc40284db0db6) (w 0x2cca036c15d07d2 0x5763048a8d04e2 0x70e1db83d30a65 0x18fa117c2d11b71)) (q (w 0xe6c50f42b5891a 0x13a4281866a857f 0x14ba06fc0db01be 0xc2c45144db9b26) (w 0x2fbc66a83e48617 0x140e095877a87cb 0xc6c22f84671ae5 0x146c4028c4b0f42)))) (q (q (q (w 0x117e458850d08fa 0x2212299c1270015 0x1b4407458d9126 0x14ca22fc45f0b37) (w 0xdac52945338ce2 0x14bc27383b70b47 0x59c06e881103f6 0x16bc21185371972)) (q (w 0x2475e40dd8636 0x107421184a50dba 0x37454d41678d2a 0x12e422f816718be) (w 0x35ca06ec80f0636 0x152c65341678a42 0x139c23484c9074e 0x117e25b845f09b6))) (q (q (w 0x329a26dcb2f17cd 0x222a297c54b0aa2 0x220dec619037a 0x1b4407831b1162) (w 0x2457c88b08b63 0x1b4407831b096e 0xc6c0de88110b6f 0x101a0dec06d101e)) (q (w 0x59c4db826b0756 0xfa4036880f0636 0xc6c1e685b084d7 0x9aa2d8c06d101e) (w 0x1b4407831b08be 0x3542135c8050b62 0x18fc292852b0872 0x14963fe8c4b0ac6))))) (q (q (q (q (w 0x1484273810f06e5 0x16ee036880f0636 0x1abc3a183511e15 0x1af4286868b0d1a) (w 0x122424185bb0ac2 0x9ac3d081a70a4a 0x1ff440286dd0b62 0x20440de85851016)) (q (w 0xc6c67f806d0b6e 0x16ea0dec06d101e 0x6f4403831b0386 0x70e655806d101e) (w 0x222c4b8810f1605 0x1b4407831b0386 0x222c1e984e684d7 0x1b4407831b0386))) (q (q (w 0x81a292c26b0a42 0x1494087832103ee 0x18641b5826b0a42 0xc6c0e1888b07a6) (w 0x2c7a0e1c06d101e 0xc6c0e188110aa6 0x31f2103c06d101e 0xc6a135c6d70946)) (q (w 0x1496036880f024e 0x164c39886070745 0x21417c86f51666 0x4fc11b82791aea) (w 0x43c1f487fd0afa 0x1e841038809100e 0xb4c16581bd0a4a 0x9ac4024085859e)))) (q (q (q (w 0xb4c3c28085034e 0x14943d081c31022 0x20141358784810b 0x1ca2135c1a70346) (w 0x9e419a82451602 0xe141c38b310276 0x14943d0808504d6 0x43c10388090afa)) (q (w 0x6f4403880b0ffa 0xc2a042c1c31022 0x203c18d84b7199a 0x70c408808500da) (w 0x6f604d8c18810b 0x70e27388e30a05 0xfc41fb804f0795 0x9ae1ef8c54840f))) (q (q (w 0x139c297810d0d21 0x12dc1ea800f002e 0x14ba17cc801025a 0x117c2738407074e) (w 0xf5417c808f0252 0x41c53042f99002 0xe8e4df84e88617 0x49c26986b51199)) (q (w 0xedc4b584c88797 0x258c2b281670a1a 0x200425b81a1091a 0x3741114167810a) (w 0x19dc2b88809087a 0x1f446b8541035a 0x8a428d8085096e 0x19e41e58167100a)))))) (q (q (q (q (q (w 0x36c1ca40dd8b36 0x59e27d8ca10e92 0x88e25b812d04d5 0xce629080dd0671) (w 0x13f419c85051009 0xf2e09685028673 0x24020adc15b15a9 0x140407543398672)) (q (w 0x70c1e5845d09d2 0x200417c83ad0ef6 0x282c19c84b70f7e 0x3743d088050a1a) (w 0x12dc26684b70996 0x3ae25b8691153a 0x67400b8b9f1b15 0x2144008c49021a))) (q (q (w 0x1e8425b87bf100a 0x147c20c80eb01ba 0x43400b84368387 0xfa420c87bf008a) (w 0x147c07580dd0992 0x70a022c4b70386 0x20020e1c4b711ba 0x7ea022c1c3008a)) (q (w 0x3ac02280db01ba 0x4ec06e8f968387 0x11408781c3100a 0x3ac07680dd0f42) (w 0x70e00b855e808b 0x3e3403a8ac10e8d 0x329c22e84531002 0x6743df880b0ffa)))) (q (q (q (w 0x7ec21188b083f7 0x4ec0a0810f09ce 0x67456d80eb01da 0xbe606e87a1008a) (w 0xce62648ddf0a15 0x13a432b81fb05f2 0x11425b87bf09ce 0x4ec087814115b6)) (q (w 0x70c07687a1033a 0x11429780dd01d6 0x14dc29e8ca683f7 0x2ec01e8a1285f3) (w 0x664034878509c2 0x1e8409d813d032e 0x1c1a0ccc0ed01ba 0x1ec3c281af007a))) (q (q (w 0xf6239846700d2 0x5040cb82af19e5 0x22a42398801007a 0x1e840cc810f09ce) (w 0x3ac65380ed01ba 0x1140fd880505f2 0x11606e80ae807b 0xf60fd8805007a)) (q (w 0x2cea03dc2730709 0x2d406840af974e 0x3ae34c8cba81a3 0x66601e85531021) (w 0x1b345d082b712f9 0x118441241fb8d26 0xd4435886050c7e 0x202c3fe83631e4a))))) (q (q (q (q (w 0x13cc24686930a1a 0x9ce042880112c6 0x17042e28043049d 0x36340e1863317e6) (w 0x3b409d810f09de 0x2d1c3d9839b16a6 0x191430282bd0482 0x9cc36986190c7e)) (q (w 0x644034807f0fca 0x1ff42ac848d12c6 0x12dc26987bf1016 0x10640cc850d0cea) (w 0xf44088693085a 0x3743d080851002 0x1b5c40281a700da 0x3743d087bf03f6))) (q (q (w 0x143401e88110cea 0x59c48040438332 0x333a139c4b71892 0x134c4a742af825a) (w 0x33c0bf80d4856f 0x57c1208361051a 0x18fc15e850b0c0a 0x11841238ca7094a)) (q (w 0x1e1403482b708a6 0x12344b18d270322 0x144404286931002 0x202c3fe88050a1e) (w 0xf44088675096e 0x1efc286819904e6 0x3743d0819b0086 0x852022c04502bf)))) (q (q (q (w 0x10c0228ca708e2 0x204433a81991926 0x17f2021c15f007a 0x186c101404586d6) (w 0xa820ccc36b02bf 0x3e64f780f90052 0x162a10ac0f70f51 0x3dc620428d83fe)) (q (w 0xbe60818312856f 0x7ac2d3828f0625 0x16a44aa83928797 0x10b60768e4a87ef) (w 0xfde1fb81ed0329 0x219221bc51f0d61 0x3c842d241eb83d6 0x117c309826888bf))) (q (q (w 0x13862ea85811e42 0x140e08081070841 0x20c205fc103017d 0x13fa282c101020e) (w 0x26ea026c04f009a 0x104227fc07311b2 0x49419d44118baa 0x4c609883808677)) (q (w 0x149618e8e1f063d 0xe22208c5af0821 0x152c29943898a72 0x56e176815a8a5f) (w 0x32da05fc109017d 0x1b6c7be42ed8db6 0x13562f284d48a67 0x821bbc4bd06ed)))))))) (q (q (q (q (q (q (w 0x1b6c1e24021835e 0x116625f8458878b 0x12520c7c5f5031d 0x19dc1e0449587b2) (w 0x12f62a7858c8783 0x47225fc4d50e45 0xda413e411d8212 0x1356284885284fb)) (q (w 0x1012284c0150329 0x3941e7862d128e 0x9c42c7455f8bb6 0x48c09487788b17) (w 0x50c686811c8b1b 0xc9c342865d0cb6 0x200436d8c3d1002 0x19d429f8c968287))) (q (q (w 0xc5e0cf83168b27 0xfd22cdc1a71d49 0x16f403641d383a6 0x45e29d81168b4b) (w 0x15da2d8c54104e5 0x24fa2bbc573087e 0x15e22dbc1a305a6 0x7fc0cc45bb8292)) (q (w 0xb3c1b58c828b7b 0x170e1d98a1e8b83 0x171625c8513187d 0x2f222e3c33f0ea1) (w 0x14a469045cb87c6 0x153436645cf8232 0x144421a454d8d32 0x258c2b285270a46)))) (q (q (q (w 0x17be0d085d3891a 0x2482026c04b0099 0x7822f8c7cf1a82 0x26ec37785f39b22) (w 0xcee0d5833a8beb 0x1bac2fccb0116bd 0x18060cd8073170a 0xdac48e823305c1)) (q (w 0x3743d042e1800a 0x181e1eb8bc68c07 0x3032304c96d0639 0x59c5cc460b8cfe) (w 0xf418d460d896e 0xa5414c85b8807b 0x184e1b486e88533 0x1b440784d30635))) (q (q (w 0x21450588008c2f 0x200c02187a1100a 0x185c40180dd0c2e 0x21608a8e588087) (w 0x376036831b101d 0xa22075c42301d5 0x202c0cd838106b6 0x8fc1b186030ffa)) (q (w 0x10e408804301ba 0x374021810f1195 0xb9c29240439022 0x203c01e804281bb) (w 0x11cc364403d80da 0x12942348b228087 0x21c06980cb0886 0x14745bf406d816a))))) (q (q (q (q (w 0x150c5bf40878a2a 0x39ac206423f8a72 0x2c140fb83b704a6 0x1fb405285e70b6a) (w 0xb9e2be861b1596 0x7f4015848d0b35 0xe141108227131e 0x255c6e786f7039e)) (q (w 0x21341b582cf05be 0x247451e431b9d56 0xd4c2cd8d7d0c42 0xb7c4ab8dcf0dee) (w 0x7f41138eab06d6 0x73e0e782cf0442 0x205c0e78003023d 0xb7c4ab8dcf0dda))) (q (q (w 0xc6c755884d06d6 0xe1b582cf070a 0x6a08fc11117d1 0xd020e7c377068a) (w 0x88634782e506de 0xcfc35c872b0b8d 0x54404f832c844f 0x441b42e5829e)) (q (w 0xcfe094826a8637 0xf20a2c14514a1 0x23c6104341987a 0x4860908194868b) (w 0x464676436f868a 0x110e4e0879086ef 0xdc414e86251561 0xa9658382a488e7)))) (q (q (q (w 0x39d2292c8ad0da5 0xb7c44f831f0536 0x150e09588a88537 0x10822dacc4d143d) (w 0x442545c7806e 0x185e00088468c07 0x9aa312c0011091 0x33ba317c3df09ae)) (q (w 0x9ca318c63504b6 0x14345054633937e 0x18a41ec84bc8c73 0xe8e20d83a2897b) (w 0x235220dc4ed0079 0x52c195463b8cca 0x1dc20a5c05d11fe 0x16c656463d94e2))) (q (q (w 0x160451682570566 0x32141d684508567 0x2c2a327cb030bb6 0x11d4265869109fa) (w 0x8d43b884ad146a 0xf4c3278091013a 0x176c3438b1f096e 0x20c42942358cde)) (q (w 0x176c16d892b046a 0xccc01e42358cde 0xcce25d83910996 0x11d63fd80810079) (w 0xbac08186a70625 0x8d43fd833308ea 0x60c0238f0110d2 0xbe617582f88667)))))) (q (q (q (w 0x11d604b808b0ee1 0x310401e82e303a9 0x217c28b84cb01da 0x181c41484a30972) (w 0x11c78088690bb6 0x20a2171c2350ff6 0x6541d6840f1612 0xb8e19985db05c6)) (q (w 0x364c268810b0655 0x10fc5848b0a8c9f 0xf5c1e781950c9e 0xf2331c40f0816) (w 0x199c18986978302 0x145c353824901ca 0x11c2b684c710be 0x6541eb840d0ff6))) (w 0x1a1c11a8663075a 0x176c19981830cde 0xd33 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991319),(1,529876723935594721468863553560),(2,67),(4,125908847091913),(5,1108007568822427798),(6,212945636320730506980732485636),(9,163),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,1013430876867469457),(21,59380405968901),(25,125357748715607),(26,7379382229959333969973),(28,564561413225786108994502443156),(30,1474612),(33,126457260597391),(34,69825498259473),(35,17047003262),(38,5838544903),(42,13422649441),(50,572013784035156041),(54,67707225388770223220465799),(56,71637304308265030409142420),(57,22542136057861),(59,1335320),(61,34088954470432),(62,123709488152729),(64,6778429481),(65,127005673848919),(66,40133852299271),(67,1013431426556215382),(73,7895895594564756512854),(84,122604070223934),(87,980486898419940576773024530464),(89,75264118800228997383389352),(91,1148541614803280034),(95,99515802632216),(96,572013781082062893),(97,1144013269855117353),(98,14765301893),(99,47833655091225),(100,67103094448295342832271508),(104,7674638256168252833927),(110,10847144904494917246982),(111,74357276821027540949966995),(113,4161241113),(114,9187550532977523703905),(115,1121522215256924358),(117,9445881518899636977883),(124,29139205824517),(126,123709488177287),(130,436896997510029337),(139,140752589643936),(141,32038969469246173081550852),(142,8412661163496614076548),(143,17614360195764927892965315670062587908),(144,84122774061188),(152,279256163923714069),(154,66498852539084404294885397),(156,671053938342150152),(161,9187491968584946090036),(162,6789217054780443140229),(165,7342637399637314674825),(172,120960708944025),(173,118210050556051),(174,69825901404205),(175,69825901084710),(176,60480052338695),(178,70126147051756743531069572),(179,9187478466033005797508),(180,5838675976),(181,1062975421308903557),(184,140752589668571),(186,270233571573309445),(188,5435913577717680563731221784502288),(190,262474118076930293647676858374),(192,6509994025),(193,140754200355017),(195,40134322102279),(197,1144024261347057696),(199,4021840609816753848364),(200,4990022472863264430258459691393032),(202,9798992004),(204,8523669542),(210,123708950913159),(212,53330340814865),(218,8449514110451293954184),(219,139649251532840),(220,42706601713198246966761859185775157416),(221,6510067753),(222,7785431311701242953865),(223,127008694263961),(224,262472306053458114634521845826),(225,98966248267911),(226,76775866388575340004491462),(228,3911007006492276736006),(229,463926289976598566),(230,32038969464750270505459718),(231,9076811512392852275335),(232,83014805782536),(233,11953940559863398596612),(234,1143996227424518168),(236,10773132750418941878276),(237,88255274419400942389723140),(238,98531513046213137300832328),(240,15053020599040118112288),(241,17181712603),(245,1031448572636602541),(247,32040334546333572513562630),(248,68915560935102388437680260),(249,6510313545),(250,1026919682631049348),(253,9445881518899100090530),(256,619044377177806118267718877362),(257,572017632728301606),(259,98531217821736868141146180),(264,122406432757871134803902470),(265,126455515512999),(266,963853888912793621),(267,126455515504774),(270,69822142816288),(272,69823015378970),(273,15503908999),(275,4538376475924081524780),(276,15101255876),(277,140204444549335),(278,13154820243),(279,22542538711057),(280,1108003719927357575),(281,69825498570814),(282,9372067512758750748798),(283,17593863946245),(284,56630687506439),(285,6912548900),(286,139652339056761),(287,9408852910117939150934),(288,1117022464994148540),(290,55531914371117),(291,6375989296),(292,1076480171736342663),(294,3006815),(299,75264155684696749931561094),(300,1806001728584532012),(302,13154099221),(303,1148544913002610895),(304,4160954385),(305,75264044999736404762591384),(307,1121527164602982598),(308,1121523316177797284),(309,1040449725516660871),(310,102266259734690),(313,1121518367771648162),(315,1130521714037350462),(316,3800484196624749502471),(317,59380137795601),(318,3154378774),(320,222108462841888),(323,572013783363952702),(324,32038969469252771090997270),(326,56627600433160),(328,122060220711091),(332,56629546852399),(333,2150190453584585937943940529537028),(334,3355828239),(336,3557064724),(338,4685968424769251753998),(339,126455716831366),(340,990907379897245849),(341,74357129229031411410845828),(343,9076798001593970188423),(344,572013784102264905),(345,5152348605708966458741217505624232),(346,60480388079689),(347,55528894308377),(348,6912614447),(351,14429618245),(355,68916667739741308687400985),(356,1108009218089869462),(365,136904701288617),(368,8523694177),(369,76775977064519684523622526),(370,74960042364633607356711057),(371,5050849890401391604895332428456022),(374,136904567431316),(375,102266662445202),(380,103366241058963),(381,27112849440),(385,1121495822816559236),(389,120956547833989),(395,4161085457),(397,117661166936136),(407,115462211051653),(409,9372067512758750568574),(411,2068969206095951725550273256538116),(412,5071152112789361013403091452731526),(413,828746454008995975),(414,6510329929),(415,1040449725516685447),(416,1153058405080047668),(417,105016045502636),(418,905324690909896839),(419,1153058409375563977),(420,8523825262),(421,1108003719927685270),(422,262472306053458114634320543810),(435,1148554809613729966),(439,7416419867933875036292),(441,8523726870),(443,463918593730748441),(444,9187528014427550187607),(445,463924642991120452),(446,12683911200),(449,1035942826683719814),(452,17114603739),(453,8523620412),(454,1819512526795538464),(455,70126147096801536703266948),(456,14765432979),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(462,454914145067278348),(463,7895967656007152246870),(465,4990005140187388196255666880643097),(466,1049454175321366676),(474,1026932878649892996),(476,70427677525886399354937492),(479,9371959419221404950654),(480,1040453574143000708),(481,47830903496723),(482,16711950484),(483,12027664488512367419398),(484,12027736546106405347334),(485,70126147164347284642439316),(493,140754200264852),(496,4665484109443757495728421985124487),(497,963883583378350214),(498,631423777459952433327421112520),(499,1035945575865442438),(507,70126147164347283568476294),(508,262465353659885986167436492806),(509,9187519001181518635156),(511,262465353659885986167436533766),(520,1121527164602982526),(522,9408884439714182586569),(523,76775275948592059533041689),(525,8412152194057900466201),(527,55528894382125),(528,932334193106534532),(530,135254628819094),(531,53329871052817),(532,1144038011215790096),(533,7674638247921580048519),(534,9999425558),(535,3020234784),(536,1031448572972048548),(538,3911115110478942584864),(539,137454792843452),(541,60479649685545),(545,69518547749554900041015321),(546,32038969374670581376655366),(549,222108462727200),(550,7416419879479216906373),(551,8560320669084906791044),(552,1144032512986611838),(554,7181443145),(555,1013411081496985736),(556,1108003719121936531),(558,8043748802220925706402),(559,8707908163813708087502),(561,1121531560635859113),(562,14765711556),(569,69825900986415),(570,9371851293243634425982),(575,436892599463739424),(581,810731502656217112),(583,1112516666678911140),(585,328784215422476295),(586,8560329705974398599375),(597,123159329702032),(598,1071984270166769830),(600,4990022472863264430258460295430169),(602,1801492083522560018),(606,1153061707843297487),(607,8560320692177134231705),(618,1144031958868131888),(619,74357498236005667501834391),(620,1040455223410835663),(621,56631425908743),(624,5050891988826462662457761843183748),(625,1153058409375604937),(627,122060220711062),(630,8412530502476195242009),(637,136904097587398),(639,119989097627480888594079762),(641,932334193576419462),(642,1116976830227726456),(643,125908846977172),(644,981897982155833478),(658,631423777755140872551546732710),(663,136903896260761),(665,136904567431356),(673,1013428127551529107),(678,1153061708849963198),(683,67627347927078),(685,1031438677367398553),(686,14831853662),(687,628948804112657879697423106145),(692,1126023616867565729),(698,1153058410314932393),(699,1153045214564819104),(703,9445854489055400886359),(705,9187325324955051303045),(708,4501460462632102674469),(709,486444291670286381),(710,8265109703064537825376),(712,7674732831760427630725),(713,1148541614467727495),(715,135255031472281),(716,140754200355045),(717,79792683087193140900184068),(721,8523669574),(722,1153058410314539060),(728,1121520017039089826),(730,7932946729592270520454),(731,8523030545),(733,77379554481075716126613653),(734,8523669545),(735,628929156448322688293152292880),(736,8523161625),(737,125908510998661),(738,125909182669001),(739,7637681711578803675270),(741,4990047236500344315688311944708230),(742,1031423831812808851),(743,4685936918815998025753),(744,125357748822163),(745,3911146640623935176736),(759,477434892654288962),(760,38053614029451592594238948911829237894),(761,1010278759624158793230117781536),(762,2150175604651639207684296268627972),(764,14942159954874007183366),(766,53330475032593),(767,8523317273),(768,477417847136657414),(769,126458199482470),(771,8560329696077853892743),(772,47833453936662),(773,42374213584613603465623160883712041094),(774,75264044986225605880332420),(777,1751958533391728684),(779,123159664599136),(786,125358687854692),(787,13503584176538181550126),(791,609136625549358437523694878855),(792,5152323846001486377415899455324328),(793,75263749806766085164892192),(794,139654017433774),(796,121502545027097),(797,1040456322922389654),(798,5152341175953073646082187471126654),(801,125907571515539),(805,4161241133),(807,8117472723721860219013),(817,42207694957188180056472487239607189630),(829,11073806377),(830,144296838723706290206013813650359027146756),(840,14094540948),(843,12080390185),(844,76775977064530683397996670),(859,1148544913673797807),(872,140754200363223),(880,53332622934041),(881,1769950938648330244),(883,1044961022799356068),(885,1823994134176776196),(888,8523259942),(889,2150175606465544500002193808932908),(892,3350793),(893,262474117892480867309090684934),(894,3318029),(896,11953940563712092479558),(897,6510067772),(898,507921),(900,25994340200031293565616132),(901,17114521753),(902,7248412689),(905,9408956458268443279432),(906,3252517),(910,3252519),(914,1783483730447679532),(916,1819512527466643500),(917,1842030525603495980),(922,3318085),(924,53332421566496),(926,3252551),(927,3318087),(929,14942340130748496445506),(930,1787978535861379090),(932,136904097587350),(934,7382630445),(941,3318111),(942,1121523862712123545),(944,756685010740740136),(951,311994441502579288907440308268),(952,1143994578694602878),(953,963850593599782998),(956,1008886589873487968),(969,65894242622850079749456006),(973,4990064567963310287404148496597126),(978,1013420427949801606),(985,52232104517700),(990,1153045214430617760),(992,138003609215111),(993,2150098844208105591415719610859524),(997,136904701649049),(1004,1153058410315161801),(1006,70126220825214540153864254),(1008,15906668685),(1012,1117012568181407864),(1030,250093509938992624270833991716),(1034,140754602918061),(1038,140752791019668),(1042,3911146642273538162720),(1043,8560329692229227577479),(1044,9371927889075674161278),(1045,756688860038086696),(1048,1116972980930379896),(1069,136904701190297),(1078,8523259945),(1084,1144041311025496151),(1090,1148536116574019782),(1094,1071984270166614182),(1095,69827176489022),(1096,2213847997219260760069),(1098,40133852315665),(1103,4161183766),(1105,1148539965200285846),(1106,1031445274437263513),(1107,84122774044758),(1108,1013428127551529110),(1109,115462211281029),(1111,140204444582108),(1113,1013411081497002120),(1114,60480052568134),(1115,120960373399705),(1117,140204444451004),(1118,833250051756556328),(1119,1013394038865428616),(1121,1220661),(1122,17114800360),(1123,140204444541129),(1124,8264708864552471363656),(1125,17114521750),(1127,1153058407294894249),(1128,8596867351469420511256),(1129,8707894651363880632489),(1132,391835709717291015),(1133,9408956488510449557624),(1134,123709152665801),(1137,122060220735623),(1138,8523825246),(1140,463922444504735769),(1141,140202833838268),(1142,1112492474403037332),(1143,9224218766916404510752),(1144,136905774579798),(1145,756688860037414952),(1147,1116976830227611700),(1148,262470492037476332793191841836),(1149,140754200223928),(1150,103366442524819),(1151,896315842521899142),(1152,14765711508),(1153,55529364168745),(1156,1044947826982305928),(1157,1108003719927636103),(1158,572010484829069337),(1160,140204444549304),(1164,9408852891972372971662),(1166,69825498669118),(1167,999920078253867162),(1169,17114603708),(1170,1153061707440586905),(1171,69825901346878),(1173,1121531562716111001),(1174,1040445326731427912),(1176,3557179412),(1177,434196),(1180,4026966036),(1181,434201),(1182,47833453740057),(1183,8523218976),(1184,905307647808536721),(1185,4161085472),(1186,8523161632),(1188,17114800312),(1190,12818587708),(1191,311992929939422362203222278210),(1193,8523235366),(1194,1044961022799282309),(1197,6510051345),(1198,1044961022799585444),(1199,12818202662),(1201,53332622778400),(1202,572010484829069344),(1207,8523620400),(1209,53330475089945),(1210,572013784035156009),(1211,8523620393),(1212,3557163040),(1213,4161183782),(1214,1153061708850118878),(1215,56631627259945),(1216,103915996954786),(1218,15905456176),(1220,631416523462150734003139920014),(1222,4026966052),(1226,1044961022799618249),(1228,9371945884229978734734),(1230,53332488560672),(1233,6912548872),(1234,328785314934104086),(1235,436889300727308313),(1237,53330340872217),(1238,3557081110),(1239,572010484829044761),(1240,29139205824520),(1241,140754200363239),(1242,83015275585544),(1244,114905475416096),(1245,1787965337157812228),(1246,69825498259481),(1247,122602056712224),(1249,328801260268757017),(1251,11878776864),(1252,8523833382),(1254,436899746289025041),(1255,53331213467716),(1256,16711950520),(1257,9408965512754617892927),(1258,1157562008733728868),(1261,53332622835737),(1262,756683907134595081),(1264,47834259308569),(1265,9408965512754617868478),(1269,1153061708850118846),(1270,9408960995951789809686),(1273,108308405493830),(1274,4026736657),(1277,121502545084448),(1278,5838905369),(1279,572010485164728352),(1280,125908846542981),(1281,4026867744),(1282,328785314934104084),(1283,9371909852130196578344),(1285,53332488560665),(1288,1121531562716209305),(1289,1013430876867526816),(1290,328789163828887577),(1295,14430011540),(1297,55528894382085),(1298,12684795957),(1300,1040449724912705683),(1302,1121523316177813670),(1305,1040455223679312073),(1307,135254360244374),(1310,32946955232168386186657838),(1312,1121531562515046584),(1314,572013783833829449),(1316,60480052314153),(1317,69825901150249),(1318,828754151395762311),(1319,53330475032601),(1321,69825901150270),(1323,9187519006128850985095),(1324,9445858922277760311337),(1326,108308271325257),(1329,136904701681848),(1330,846777897163571353),(1331,40136738152465),(1333,140753327890620),(1335,4161241129),(1336,9076843046387410083975),(1337,115461875736729),(1340,1022418282630906004),(1342,118210654806169),(1343,1013430327111630998),(1344,1143993478645424169),(1345,103907406004244),(1347,69825901232176),(1348,572013782424223761),(1349,17181581517),(1350,69826236964912),(1357,15101214868),(1358,15101255828),(1360,8117382633035467374724),(1361,9445858995953563566290),(1362,140203035205842),(1364,14765744324),(1365,8523395679379461947524),(1366,6493974569610130817105),(1367,12683968544),(1369,846777897163571333),(1370,53331213451272),(1374,1153061708849987774),(1376,1787965337627713540),(1377,69825901404201),(1378,15053020599039849799746),(1382,56631426072617),(1384,876592),(1387,98530332314965985013850118),(1388,4160954387),(1389,69825498669088),(1390,140754602877118),(1392,8560221605838170685575),(1400,56631627399209),(1401,140204444328124),(1402,64987400661665223802036359),(1403,7674777890300112208007),(1404,1148536116574019785),(1405,14094541001),(1406,120960373399685),(1407,1117015317564457080),(1408,1823994134646661126),(1409,127008023060630),(1410,69825901404230),(1411,8523227183),(1412,1794244),(1413,1144034165945630846),(1415,876624),(1416,59380003897423),(1417,609136020754357694537387278470),(1418,118211393142934),(1419,9408965508355497582782),(1420,1117010915222388856),(1421,69827176046639),(1423,127008492937417),(1426,131404324577447),(1428,8412697197792869286036),(1429,127008492937366),(1432,56631627210784),(1434,463924644199129120),(1436,59380540940356),(1438,2150158270771006118223683948429316),(1439,9445723861023552995476),(1441,8523595835),(1443,311992929939435873002104389698),(1444,3726683708984293662752),(1445,131398552559657),(1446,9224493560170953719986),(1449,120960709066900),(1450,12684083232),(1454,463918595274252313),(1456,22542136057863),(1457,1026940575633997924),(1460,29140078297108),(1461,90712930852872),(1463,118207567093831),(1467,69826370846779),(1469,1819512527466668073),(1471,981902380337037398),(1472,9408843900169905340502),(1474,222108462686240),(1475,9408947493957323702462),(1476,1108007568553853078),(1478,15089828501747556081668),(1479,140752253911228),(1480,56631627382820),(1481,136354274590840),(1482,56631627472937),(1483,8560329699926614810760),(1484,1026936177184374916),(1485,9150490359409638965264),(1486,8412697195593711812805),(1488,9445858986605231325346),(1489,9187519004480523280552),(1490,122408425186410819356295234),(1492,436900846203641888),(1493,1013429776953188487),(1494,12913288357382778961998),(1495,4161183776),(1496,140204444582076),(1497,88255311515560969450618884),(1499,1130504673687797908),(1500,9076798001593969074199),(1501,70126220933327874010955926),(1503,118210990350469),(1505,1108003719927685321),(1508,74357498236005667501834374),(1510,15436906723),(1512,56628070391844),(1514,131407076245695),(1516,10133946406),(1518,1067478469435760772),(1519,1819524075560099884),(1522,6912622639),(1524,17614360195764927892965315670062546948),(1527,140202431144134),(1528,4161232934),(1533,905324690909896837),(1534,9408960999808067608738),(1536,140204444491960),(1537,828750302635278483),(1538,8449455562006065258644),(1539,15101100180),(1541,846777897163423897),(1543,74960817064825511073480744),(1545,130298906689604),(1546,6789217058628868120709),(1547,7248551953),(1549,6510313489),(1550,74357424376962982666748038),(1553,101165338599559),(1554,56631426146377),(1557,828750302635262087),(1558,8560194581487600410695),(1559,1126025815689494701),(1560,1121526065091354820),(1561,815243901531111464),(1562,1121527164602982497),(1563,51682885648409),(1565,140204444467390),(1567,125908847050953),(1568,55528894308372),(1570,15101214916),(1571,9224480049372071608498),(1572,14765670533),(1573,53332488618009),(1575,53329870921750),(1576,53327991848980),(1577,140203572076764),(1579,17114693857),(1581,53332152852505),(1582,14430085268),(1583,15101255813),(1584,572013783363952665),(1585,6510157891),(1586,53332152623124),(1587,887310291930628229),(1589,1013431976714698897),(1591,5903647236803349586053),(1594,1639370194458124332),(1597,11275468849),(1599,70125593482758460514418760),(1600,125908175888532),(1602,8560329699926145007752),(1604,1013430876330598560),(1605,8523235350),(1607,1062977070777835684),(1609,135254830145734),(1610,2150190453584290749503065928286212),(1611,1108007568553951367),(1612,130307430326444),(1614,122060220784775),(1615,8523259926),(1620,9076838537839242788999),(1626,1153045214430617801),(1631,81920126541849),(1632,222108462866476),(1633,69825901010985),(1636,69824827269145),(1638,14430085321),(1642,1108007568822427783),(1643,136904701313193),(1644,1153058408234393753),(1645,7382630441),(1647,945863680397541408),(1648,1148553160883445982),(1649,9999712309),(1650,139654017433777),(1651,1013411082570768519),(1656,981897982155882520),(1659,77077433729162198157697205),(1661,9371959419221405409406),(1664,16040902799),(1666,1044961022799421613),(1668,572010484829143062),(1671,140751247286460),(1675,123709488013465),(1676,125908511432852),(1678,950360688592978068),(1681,140754602876991),(1683,16778010641),(1684,47833453633555),(1690,8560329651540653170713),(1691,139654017458353),(1692,9371914347487110922366),(1697,5838782483),(1699,1148555359436914863),(1701,1008890439305035872),(1703,5369094183),(1705,122060220457095),(1706,122060220211335),(1707,127008694263955),(1708,136904701649097),(1714,981897982156013608),(1715,124809335308436),(1716,147019596829555599771721415410340885545004),(1717,252559716987521837668862312452),(1721,122060220711065),(1722,178283314408939000453610389508),(1725,140204444598494),(1726,60479649685552),(1727,136905774579814),(1728,1008926177124515936),(1732,8191322730618124664967),(1734,12685050031),(1735,8523669598),(1737,120959769190533),(1738,990907379897245829),(1743,391853302507315220),(1744,10805035056),(1746,828750302635253896),(1747,56628070391816),(1749,9187514498681872695496),(1750,11879309344),(1751,56628405936150),(1753,1112492474403037348),(1754,109409930633317),(1755,463926290513526825),(1756,216195324652494865),(1757,140200551743650),(1758,60479649480721),(1759,1148544913673781410),(1763,1076487318427402390),(1767,1819512527668027438),(1772,572013784303591497),(1773,633902377325933420680353144854),(1774,6510051376),(1776,69825498636313),(1778,122407539720160235898421252),(1780,6494042131851214160008),(1781,140203236532431),(1783,6510190624),(1785,8523317280),(1786,14315123785353289572356),(1788,69826371133527),(1789,69825901371479),(1790,262470492037476332793191866414),(1794,59378795880496),(1795,12684083248),(1797,12684615712),(1798,8523726907),(1806,385056),(1808,130298906443812),(1810,69827176153135),(1813,8523710511),(1818,1116976830361927800),(1819,9150598490336890331256),(1820,53332488560657),(1821,47830903496724),(1822,1148543264406339744),(1823,1148554259388268664),(1824,515044718053547153251739172996),(1829,1677901844),(1830,1153058409375244441),(1831,6913015855),(1832,252563948965760251819355848708),(1833,1148555360443424943),(1834,125908243038405),(1835,9408956494009484279928),(1839,70126184003803232857030790),(1841,1112516666678870180),(1846,1121531562514907305),(1848,53332488167441),(1849,77379554490089513927573649),(1851,6510067729),(1852,32038969473756369778688004),(1853,136904298913976),(1855,1153061707708858541),(1858,69825901174801),(1860,507587455961990950708201242668),(1862,1153061708849864894),(1863,436871705521192977),(1867,851279296895164548),(1870,76775866388575340004229286),(1871,8781695141206782714022),(1875,9445881518899636715694),(1878,1148540514217820232),(1879,9408843893572164190248),(1883,8523206493555462152217),(1885,436889298781020180),(1886,1153058958862942417),(1891,40133852299281),(1893,105010273099817),(1897,9408879922918737887377),(1898,9187523493784418500680),(1905,10134478901),(1907,137997233012798),(1908,136905708339425),(1910,1153046863698157772),(1911,616568497062346375368212381864),(1913,121509860671528),(1914,121502545027104),(1916,1044961022799741061),(1918,7379382237106830442520),(1919,8523825199),(1920,127008962584740),(1921,125909249663140),(1922,1153058410315178153),(1927,1000287592003346619396503273478),(1928,222108462850094),(1929,1026935627428962436),(1931,14942159966418610733060),(1935,40134926172177),(1936,125908712800453),(1938,53330475188249),(1939,140202833682580),(1941,65894242622850078675615876),(1947,463918595274252310),(1958,463918595274424345),(1963,463918595072925721),(1970,810731505945059460),(1976,77078208487840416172417049),(1977,1130528865896726728),(1979,633894217187858469662208991381),(1981,1153046864033620168),(1984,55528894382121),(1987,1035911484024823841),(1990,53331481927712),(1994,8117472705028484702356),(1996,103906600550417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739529 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b46208db903a9 0x12b433281f70996 0x21a4254846b01ca 0x1fec16680471e02) (w 0x6541eb840d074e 0x1a1c11a8663075a 0x1a642ed83330cde 0x3564171879910be)) (q (w 0x15b45548cfa85c7 0x199453883968adb 0x176c34384c90c9e 0xdc3b846638cde) (w 0x199425684cd00b6 0x10fc254855f08d6 0x10042b6885f0cc6 0x176c0c187e307fa))) (q (q (w 0x8d419982e308ea 0xff67cc8312806f 0x19a43db832b0346 0x52c3b884cd0136) (w 0x11c3f1840507ae 0x1fec33785db0d0e 0xb8c23a8799046a 0xff20a5c0370666)) (q (w 0xcac3fd8047098e 0x29c43338687046a 0x1e640d1866f0bb6 0x1dc404787b708ea) (w 0xb8c199814b075a 0x8d409c83fa846b 0x2c0c0d188530232 0x1dc404780590f6e)))) (q (q (q (w 0x1e6401b814b075a 0xccc171806908ea 0xbc475d81d4806f 0x3b442f8037108a) (w 0x214a061c85f0186 0x69c75b848d0c66 0xb6c495803d0f6e 0x19bc06187fb0bba)) (q (w 0x217c01b88450fc6 0x4e616d80828187 0x24ac061890110a6 0x18f20a5c66f0bba) (w 0x52c3fd41a38076 0x41608287b68297 0x299c16c8e410f31 0x1e6c124862d08f2))) (q (q (w 0xebc3738f210346 0xcc2ea841112aa 0x132c33284bb0972 0x214c1cd80470cde) (w 0xdc42280c31202 0x132a061c14b0432 0x15c20a5c3271a3a 0x65c1df85790372)) (q (w 0x27d41c383b70f32 0xc4c03f835107e6 0x199425c8d1d0f6e 0x19bc265814b0cd2) (w 0xb3c01b8845008e 0x21120a5c2db0ff6 0x68e3fd80371b3e 0x7540d185b110a5))))) (q (q (q (q (w 0xbc416d814b01da 0x52e061839b0fc6 0x274436d85bb04c5 0x14dc7908b9d087a) (w 0xdc3f1827309b2 0x52e262814b0186 0x3ba20d1c2190065 0x52c42981a30baa)) (q (w 0x52e06180370cde 0x52c3fd85dd1dd1 0x30c1e280c30cde 0x52e0d383a28187) (w 0x6e61ec855109f5 0xdc26385171652 0x4e211ac0c30982 0xcc33785dd1256))) (q (q (w 0x169a11ac23510a6 0xb662c085d50d46 0x1edc171c1810b49 0x214c24681a10746) (w 0xcce1e2803310be 0x11c16c80370469 0xccc42242358186 0x19bc26384c1006e)) (q (w 0x26cc2ee87fb0b32 0x1fea061c0c3046a 0xdc33781a31e0a 0x68e02380c304d2) (w 0x217c3b88519039d 0xcac276822d0216 0x1fec42984b7025e 0x34e41358770846b)))) (q (q (q (w 0x1edc135c101020e 0x23ec23285dd046a 0x214c25b8a1f0da2 0x30c134866f0346) (w 0x12dc13541a3808e 0x159c370885e846b 0x1f8c306826b8a42 0x68c0238269006e)) (q (w 0x8d43db84650a1a 0x1d2216cc0c3143e 0x313a135c50d04d6 0x42c01e826b021e) (w 0x287c11a87b705b2 0x8d60d180c308ca 0x136428985191615 0x12dc232823510be))) (q (q (w 0x1b6c0d142358186 0x214c09781388347 0x4143fd4139846a 0x214c0d1885f0272) (w 0x4bc01b8845046a 0x1edc42d8032820b 0x30c1348037020a 0xde11a8853008e)) (q (w 0x1032061c12102a1 0xd641c541058492 0x1ea411582350273 0xc942ee803d0106) (w 0x3ba43d540838652 0x177433783290106 0x2a4272408399ae 0x7dc5dd40a986d6)))))) (q (q (q (q (q (w 0x68e64f86f1021e 0xcaa11ac1290329 0xf144e885991eee 0x9ae36d8d590a36) (w 0xda16cc7ab0106 0x151c61d433386d6 0xcc42343a386c6 0x166456e8183077f)) (q (w 0x20c19983a306c6 0x2152199c3330daa 0xf416f87ef1f02 0x23121d1c949064e) (w 0xb641d183fd8baa 0xd6401e43a38106 0x104633784019422 0xde620885db06f1))) (q (q (w 0x91447c8a3d1c09 0x192434686230c42 0x145a186c10d86 0xf416e85828823) (w 0x43c2c68c9f063a 0x28f41228d6888eb 0x192434686230c42 0x14845a186c10d86)) (q (w 0x175441c88550e92 0x11d442c80050bb6 0xde4423840106a2 0xb3c1bf80370cde) (w 0xb6404183a30fde 0x3dec2bc42458666 0x8d455543338a36 0xb643e58244846b)))) (q (q (q (w 0x40419f8392848b 0x12dc48084651892 0xde62da803c85b3 0x8d611a81231555) (w 0xf641d1c1271629 0x3c8406f83928803 0x240477c862f092a 0x20c33784b708ca)) (q (w 0x3bf223ac5d50b02 0xf3c7694479859e 0x157e508803c892b 0x6ac6118c150185) (w 0x159e2868c1a8187 0x2e8a2b6c1090079 0x381c57945838c76 0x3354305458d859e))) (q (q (w 0x16322d8cbef0a92 0x16c425e8b631a46 0x252446286930306 0x20c33787f113aa) (w 0x15fa2c6c3fd0d6a 0x16341fe884913aa 0x117a1fec6b50106 0x160420c841d0c1e)) (q (w 0xeac23c457f8baa 0x30d430c80830f3e 0x12e42f8458d848a 0x71421d87a714ae) (w 0x1dc33784230c6a 0x20c3cf85d50b02 0x9a41228c350c32 0x30c430885990d46))))) (q (q (q (q (w 0x102423c41c58b1a 0x11ac74e8bc900b6 0x714678862d08e2 0x30d430c857f0b1a) (w 0x1e7c3d685810baa 0xff404182450cde 0x186421d8244838b 0x135c6d08dc688f3)) (q (w 0x11e441d85810baa 0xdac041866f059e 0x11e623883fd006e 0x6ac2bfcc7b0709) (w 0xdc1b58dc7032e 0x160426b81c507fa 0x1fc42ea84710cde 0x212223cc4790106))) (q (q (w 0x11e461a80330802 0x11e60e282450106 0xcc424851f05b1 0x71403b808316c6) (w 0x1a8c22f44d788f2 0x17542c0807708ea 0x117e26b84790b32 0x3c00d8a1109c1)) (q (w 0x20c337845f0b96 0x17542c08479038a 0x2844318445f89ae 0x11d62ea85810cde) (w 0x20c33785811ddd 0x25bc01b44798bb6 0x11e43f882cf048a 0x71433785db1422)))) (q (q (q (w 0x117e04183fd08be 0xdac04181bb0fe1 0x6ee12283fd006e 0x20c3378a111ddd) (w 0x6ec2ea8581038a 0x9941778b4c88f3 0x108c34a86350972 0x30d40e283fd1422)) (q (w 0x11e42e58017048a 0x108c0dd85810baa 0xbbe337808308be 0x1dc23a86a305b1) (w 0x30d422f842307fa 0xbbc2cc8083048a 0x7ea0ddc1bb038a 0x10045ce41c58daa))) (q (q (w 0x287c16c8c5d0a2e 0xb660dd858500ee 0xbbe080833f0329 0xb6616c84b7020e) (w 0xcc08486970fd9 0x6ec12280830b0a 0x19bc17143fd85b2 0xb8e04187ed048a)) (q (w 0xc9c1dc866914c9 0xdfc01e83511422 0x1b5401b836b0006 0xcc3f682cf05c6) (w 0x91433782d907fa 0xe0dd85850106 0x1a8400a85510401 0x31744808b990a2e))))))) (q (q (q (q (q (q (w 0x1a14195830705fa 0x1ea425b866f1366 0x20c0dd85850066 0xe2c01b42018006) (w 0x9141a882010daa 0x1e7c4bb82448403 0xdc00182d98106 0x12f42d88cf085c7)) (q (w 0x8ac34986d515e6 0x1ea410082e31292 0x20c33780030066 0xda001c1bb0b0a) (w 0xc0c186d505b2 0x9140d08bae8107 0x60c36a803706d6 0x176c0418a11007a))) (q (q (w 0x99a001c66f0006 0x15fa041c5db0566 0x2eac3c941bb86d6 0x52100c49d092e) (w 0xe5c12b83cf0a3e 0x12ec25c866505b6 0x29c420542458026 0x54795426787ae)) (q (w 0x130413382448567 0x91633785db0cca 0x99e266801311fd 0x7a16cc0130729) (w 0x99c1d382d90a2e 0x91445583cf07ae 0x66c4a288c884cf 0xfa400185af0cf2)))) (q (q (q (w 0x160a171c2db0fde 0xc27687ed0256 0xbf611683ab05b6 0x69c4ff86d5006d) (w 0xbf4001850d0306 0x26e420642fd85c6 0x18a4256805b06ff 0x6cc02b818c879f)) (q (w 0x159423e8607081a 0x1a4400d84fd0a02 0x34d401b83cf025e 0xff62ed850d0006) (w 0x102c21f808b0951 0x1641bf4401880a 0xf3c20084c707fa 0xc69a8037032a))) (q (q (w 0x99c12288ab0a1a 0xf46ac82fd0bb6 0x12b40828c8486ff 0x2c7c118805909fa) (w 0x13b43f687610b06 0xb6c00188c70106 0x20e2ed866f1156 0xc04181a706fd)) (q (w 0x356417e8267048a 0x274c01b4083807a 0x172432f81bb070a 0x11a424c846b059e) (w 0x176c337843f0036 0x6cc6e341058fde 0x16402d801b095a 0x1014303840d074e))))) (q (q (q (q (w 0x176c001812f020a 0x20c3bc819b0a2e 0x914455826705fa 0x356401e82db0006) (w 0x4161d6864e8107 0x17220ddccbf0005 0x134433284b90492 0x6ec27642318996)) (q (w 0x319400141bb8006 0x1fb425b890a848b 0xc2478081bb048a 0x1a1c16d823101da) (w 0x1fb20ddc5db0cde 0x1b1c0c94231848a 0x13b46fc80370d8a 0x186416d80030462))) (q (q (w 0x3b42c184ad0366 0xfec02c805700b6 0x6ec0738607081a 0x60c16d8003025e) (w 0x95a02bc2e30bb6 0x4141c880570732 0xb6c33785db0d0e 0x15c1eb82d880af)) (q (w 0x35640418391020a 0xb6c33785db0d0e 0x270c41c4057807a 0x26bc163405b8fde) (w 0x16c072860b006e 0xe6c1d9846f08e2 0x12dc2688d1d07c6 0x42c06286610cca)))) (q (q (q (w 0x19bc1db819515fa 0x20e1c882db0006 0x39627681191a11 0x34745e4867f07b5) (w 0x2bf408580c50cca 0x65404182db0cde 0x17541df40838722 0x1fb45038c3681cf)) (q (w 0x12bc25b80e701ca 0xdc2ea82db0006 0xc1c68783b4806f 0x3c01b8b990992) (w 0x19bc34285d50106 0xc1c57983b4806f 0x20c0078b990992 0xdc33786850baa))) (q (q (w 0x175416d83be806f 0xb1a072c037096e 0x12dc07280e78066 0x175416d8003006e) (w 0xb6c0738002806f 0x7c2073c5d501cb 0x211a082cb990cd2 0x60e3f788391b3e)) (q (w 0x414076800301ce 0x20c00785d50cfe 0x20c01b822305b6 0x20e40638846806f) (w 0x39416d80030fde 0x169a063c0830446 0xc041848b4d0d3a 0x19bc34389b30996)))))) (q (q (q (q (q (w 0x131403840e78b02 0xc2413440718cd2 0x1c4358410589a2 0x13141e5826d06ba) (w 0x39c3308669020a 0x31c2c08a2d041e 0x6433780370d0e 0x3c8408240198106)) (q (w 0x2784163403794c6 0xb6c001839b00b6 0xdc25783df076e 0x20c00c83dd0972) (w 0x3b4072818280b7 0x12e401b805b09a2 0xf7c1ee82db0006 0x39a00cc0830032))) (q (q (w 0x6600c80c70baa 0xb6c001812f04d5 0x6601e80570032 0x2bf408580c51a39) (w 0x33414180b0806f 0x6c284405b81a6 0x2c616388468107 0xee4085855102cd)) (q (w 0x147c35380b10106 0xc28d80330a2e 0x1a1453185d105b6 0x31e33786870026) (w 0x31c01984b70161 0x6428d82db0006 0x31e01e8a6300ae 0x147c05881b90105)))) (q (q (q (w 0x146c2e880330a2e 0x311a058c2db0006 0x30c42d384c105fe 0x1604337869f0d46) (w 0x31c05885990baa 0x6601e80570032 0xd3202bc01f0105 0x6c15940838d1a)) (q (w 0x14841b18c3a8163 0x1abc27e8056818f 0x33634986d515e6 0x39628b851f00ad) (w 0xe001893b0031 0xf200cc49d00ad 0xca44e840e7864a 0x5c636d8170820b))) (q (q (w 0x5920c1c3650c25 0x6f45088e5f001e 0x178400184cd0cb6 0x397a0b2c6430756) (w 0xce42654193875a 0x7220d9c6950a2e 0xe1419082c3040a 0x1fd43f381a7036e)) (q (w 0x1fcc36d87ef021e 0x1e7a0dcc6d50006 0x6e60dc81bb824e 0x1d82102c9dd027d) (w 0x3c84264420f9892 0x8c620e8eec8447 0xc336853901d5 0x916605803c81d7))))) (q (q (q (q (w 0x1192124c5170461 0x99e07282579e42 0x153c442847112f9 0x31943cf42698cea) (w 0x1fea135c0ed11e6 0x155475742838e16 0xb1e559803c8567 0x139a16cc3cd0745)) (q (w 0xf3457a42db8256 0xe1414c8f1085c7 0xfbc66f42998e06 0x43f681a7096e) (w 0x3b450f42fd8736 0x1fb41cd82fd0282 0x1fea17ec1a70002 0xbf44e742ff85c2))) (q (q (w 0x24ec3cf42fd876e 0xc06619882b007a 0x31ba192c82b1539 0x15241f2435d8356) (w 0x15446b2437f8846 0xbae175803c8733 0x347434385a103e1 0x19a432d84d1006e)) (q (w 0x2c6c32241f18996 0x3dc5b443b98c46 0xc4c19643bf8336 0x314537815706a2) (w 0x41c10c851b0616 0x41c54d866906d6 0x14b40d68679114e 0x53c01d8c06818b)))) (q (q (q (w 0x3a4064430b820e 0x69428184211536 0x3260d6851b0ae2 0x67c08489790079) (w 0x128421e878d180e 0x31418580c881d3 0x1f3427880e916fe 0xb3c290851b0ae2)) (q (w 0x2c0a062c52d035a 0x77c01e40c98252 0x426193803c81d3 0xf20cfc30d0079) (w 0xc3c01e41df8622 0xc36189803c8617 0x432187c3150079 0x3fc01e410d85e2))) (q (q (w 0x40e081803c81ff 0xf2183c3070079 0xc2401e410b8216 0xc46191803c8613) (w 0xd820f2c1e50079 0xba401e431385e2 0x79e0f3803c85d3 0xcaa0f6c1ed0079)) (q (w 0xbc4196431585e2 0x7d617881f48647 0xf2182c3050079 0x22dc01e432786be) (w 0xcb6539803c8657 0xf21afca7d0079 0x29e401e43619302 0xf36550803c8797)))))))) (q (q (q (q (q (q (q (w 0xf21e7c8db0079 0x2cfc01e43dd8ba2 0xf8e592803c87bf 0xf21f2c44d0079) (w 0x301401e43ef914a 0xff666c803c87f7 0xf2200cd170079 0xbc41c740398072)) (q (w 0x10765df803c871f 0xf20acc1590079 0x1d7401e443d8b9a 0x117e47f803c889b) (w 0xf223acd950079 0xbc46c644799b66 0x128667b803c893b 0xf225ec8ed0079))) (q (q (w 0x341401e44c197fa 0x1386726803c89af 0x21e21a1c2f10685 0x6d401e44ed85e2) (w 0x122e178848a836b 0x3d920b5c16b0079 0x299401e450985e2 0x47608e803c8a5b)) (q (w 0xf21c8c3910079 0xaa401e43038606 0x14e61788e968553 0xf2116c22d0079) (w 0xbc4131457f91fa 0xfde1fb803c84c7 0x70a05fc0bf0079 0x7ac01e41c385e2)))) (q (q (q (w 0x160e5db803c83d7 0xb922c6cd1d0079 0xbe401e42e585e2 0x5160a2803c85e3) (w 0xf2061c0c30079 0xdc01e407180e2 0xf60f8803c806f 0x24fc5838f1101c5)) (q (w 0xbda0f8c19b06d6 0x1a4c3694215842a 0xba433542f98ce6 0x125c00c45998d36) (w 0xfdc3328c808033 0x1014207805d08be 0x19d45c443f7845a 0x36c64b82aa880b))) (q (q (w 0x19d425b8c5f1536 0x210a24bc8cb0a7e 0x214457f8851199a 0x16c625b8af88b43) (w 0x199408385390b55 0x280229cc4c909a2 0x10bc5ef45b5820e 0x16ee0d087430e06)) (q (w 0x7a2e4c4b711b9 0x22a4273801d0672 0x195c6248509021a 0x6a00ec5c9096e) (w 0xce61ea88a914fe 0x7c29b801d0015 0x5c1c880db1152 0x31240ca400b8b92))))) (q (q (q (q (w 0x2e00580fd096e 0x13241c981290671 0x4bc6c9810100ee 0x132c00585c9096e) (w 0x150c00f400b896e 0x5e00585190a26 0x131c2038d550b8d 0xeb407e8194803b)) (q (w 0x117429e801d099a 0x12dc00980570032 0x5c00585190a26 0x145428e845c8017) (w 0x76166893e802f 0x54200fc2750b15 0x36e1f2836f0ada 0x13d43a287570a61))) (q (q (w 0x3c8207ec6550d82 0x12dc114834b0592 0xb2632e81de84eb 0xce62f281e70b59) (w 0xdbe08482c90b49 0x1a4001828d1095 0x264049878d0fda 0x41c22b40118022)) (q (w 0x43c45f40938652 0x115a146c2df063e 0x7fc14643938212 0x24c3f680031096) (w 0x4600881070726 0x41442480810fd9 0x4244e8409390a2 0x214a049c8510126)))) (q (q (q (w 0x212c0ff8c010332 0x29c0a741058006 0x2dfc0d2849b0a06 0x6b42a389250aee) (w 0x23c407587d9114e 0x254c00887cd10a6 0x7fc082810905be 0x1b6c3f680031096)) (q (w 0x1a22008c8510126 0x4419485e30db6 0xe92008c8510126 0x2e62049c36f0cb6) (w 0x60c6fa40a78976 0x55c083877281d7 0x27c0d58c231b4a 0x6661698d7c820b))) (q (q (w 0x211c0cc81050f19 0x2524429861b0022 0x2144001884b0652 0x12fc1738848820b) (w 0x214c08288370bce 0xca4001884b1292 0x118c41b410590a2 0x214421381088333)) (q (w 0x6ac3c68011108e 0x336a173c1050fda 0x114423436f8c36 0x1fb40d5878d0022) (w 0xb9c4a48853020a 0x12341b7404590a2 0x21443ec883685cf 0x211c6db88491afa)))))) (q (q (q (q (q (w 0x23c4001884b0022 0xb3c42888530daa 0x27aa008c1050fda 0x212c00886191d96) (w 0x23c408287ed0006 0x1bc442888530daa 0x2144001884b03fe 0xf2008c1050fda)) (q (w 0xd042b682450d4e 0x41442880110212 0xa8c4bd4011808a 0x3c7c3c6403d853e) (w 0x1dcc640833b106e 0x15fc0e381ed0cd2 0x1162b6830f0616 0x6ac42381a90f19))) (q (q (w 0xd442b68151035a 0x9160f688a7008a 0x6b428689cd108d 0x1e340a884cb032e) (w 0x20dc45387730676 0x5ac3548474853f 0xbac14f82a38766 0xf2c2c681df1902)) (q (w 0x1162b68045048a 0x79c1e5858d0545 0x9144538152848b 0x1fb41fd843d073e) (w 0x16a022c56d008a 0x54a02dc4190936 0xc8c0ab42458646 0xa7e3698245030a)))) (q (q (q (w 0x63a151c0010fd9 0x2a341b684330182 0x29bc66d8e0d0ca2 0x212c30d85b3059e) (w 0x8f41ac85850002 0x60442e40c18546 0xedc06087f90f4a 0xf442378503053e)) (q (w 0x103c2f085d708e2 0x6f42ad83ab080e 0x196c33084b70c86 0x1aa418640c18026) (w 0x141c06081ed02d6 0x19a41e88503072a 0x4c0de84070cca 0xfba060c3ab0c86))) (q (q (w 0x30425c80b10a3e 0x130c122416b8c86 0x12dc1f380630bc2 0xeac203840f0bae) (w 0x3040b58013037a 0x141a060c55b0c86 0x3060b580c11186 0x1bca00ac4670029)) (q (w 0x119c058416b8a1e 0x1794469840b0882 0x6f425c86650756 0x7b606086430026) (w 0x102c1c789950029 0x14e421b40158cca 0x198405880e50882 0x109c3c642458972))))) (q (q (q (q (w 0xa7e00086170fda 0x1fe442e84270f2d 0x2a1a14fc4b7053e 0x1fe4437879705a2) (w 0x91424c829e85a3 0x6f41d580150bc2 0x12e400980c10402 0x1b4a00ac1ed0c86)) (q (w 0x7ac168887b1b76 0x16f442941eb88fa 0x91600087ed1096 0x185c3f685fd0f19) (w 0x91436983630002 0x11a420585d703d6 0x2c4235849908ce 0xfbc2b6843f02ca))) (q (q (w 0x30410081ed002a 0x199425c84b7037a 0xeac009865b0cc2 0x7bc3f640158c86) (w 0x11f458780010c06 0x101c1e880e48183 0x30602480c102cb 0x14645d58af700ad)) (q (w 0x23c61f83ab0b8a 0x541978643032a 0x39424c8af6837b 0x3b400280c083d7) (w 0x175c41340c1811e 0x7be17180e483db 0x5240c640c18182 0x8062f284be831b)))) (q (q (q (w 0x7b4640832d0182 0x190c0ca81ef011e 0xeac00a8c3f065e 0x6540f782008183) (w 0x5461f832f0c86 0x63461141ef8756 0x12a402b84fd0a02 0x3204233806300be)) (q (w 0xcbc3218195037a 0x63600a8c3f087e 0x19c10982651311 0x11b4168887b1c6a) (w 0x394211849908d2 0x11f40c6840b0bc2 0x654060808f03da 0x5461f832f0c86))) (q (q (w 0x23c0b281ef0756 0xcbc1d58643032a 0x185a00ac015187e 0x12e405840678a36) (w 0x19645c340b18976 0x22c21540c18aaa 0x6360cd87b482cb 0x46409b41bd802a)) (q (w 0x1a40de89b0826f 0xbc20f6c0150f6a 0x79c1698c0f155e 0x6f43fc8b9b013a) (w 0x5040b98e7083df 0x2dac178417393ea 0x22c418837d059e 0x7bc0b98797012e))))))) (q (q (q (q (q (q (w 0x543da8069037a 0x3b409b408b83da 0x1a40de80150f6a 0x22c42e800b10a2) (w 0x22c42e83ab180e 0x5ce07785f48117 0x346420e81030329 0x21ec0d7891883db)) (q (w 0xe143cb836306d6 0x17c167813700f2 0xe5c07687f900c6 0x30fc28380370bca) (w 0x8b442883f7080e 0x171400580190a36 0x543da83ab0026 0x278202fc08b037a))) (q (q (w 0x21441d584c9095e 0xedc00a87b50012 0x1e62cf824080c7 0x1e40cf82dd06ed) (w 0x179443787f906fa 0x2442881bd0bae 0x1e600a87b500be 0xb3c55789850481)) (q (w 0x102423e81b50ff2 0x22c0de83ab00f2 0xc3a031c06300be 0x1e650183510cf6) (w 0x16042eb841501c9 0x1e46f0886f10f6 0x17c42e8063037a 0x1e5a03cc0150f6a)))) (q (q (q (w 0x40c747883103d6 0xeac03c80ed0216 0x18c02f885d0116 0x238a02fc0150f6a) (w 0x17c42881ed0b42 0x6d43fc405f87d2 0x20c202fc08b00be 0xc34178810b15c2)) (q (w 0x10c433386a91726 0xeac2f281e70672 0x5419840638116 0x1ed2031c06300be) (w 0x214400a80ed18ca 0x17ca03cc0630012 0x1cc0898b8d09fe 0x5cc72541139bde))) (q (q (w 0x1cc46c8def0226 0x21cc00a87b5105e 0x18c0048851037a 0x79c21841138ff2) (w 0xeac03c8d670226 0x183c058407980c6 0xc2422f83d10b56 0x30fc28384070cca)) (q (w 0x1e442e85c50032 0xeac009805f00c6 0x25c181405f8116 0xcc0b280cf05e2) (w 0x2ec426087e10516 0x1e0c1a88359057a 0x39dc1c0838508d6 0x34041b18bd51b76))))) (q (q (q (q (w 0xc3dd8d7b1876 0x18e00087f90342 0x1fac45e81ab01b5 0x25943c183590f3e) (w 0x1fec73b83811bc2 0x40d08063036e 0x22cc191856c80c7 0x49c1928d551b12)) (q (w 0x1e633c81ad0a82 0x392c25b80ed1535 0x22e03c879f021e 0xfc44ee847d18d5) (w 0x1fac264839b07e6 0x12dc27383b70a36 0x22c00580790f3e 0xe6203cc2a30a82))) (q (q (w 0xafc1f9408b8a96 0x25e0a783b700d2 0x3b459e8a5d099d 0x43c03a806f1c96) (w 0x143c29084050322 0x258c17e850d0a22 0x1fd433a848d1416 0x43f684b70fce)) (q (w 0x1e43f7819d0fd6 0x1e43f787f505fe 0x6dc14c87f281b7 0xe8c3a18677076e) (w 0xe6c779847f0696 0x3e3425b835f02b2 0x49c0d08adb0d6a 0x1e43f787eb0fea)))) (q (q (q (w 0x1fb406d879f0fce 0x6dc1c041138002 0x68435a811306b2 0x1fb414180790fde) (w 0x36e06d879f0002 0x1e43f787f505c1 0x36c77985b10ff6 0xc0203cc0010fda)) (q (w 0x1e4480808b11c6 0x1fb425b80db15f6 0x6cc27240798002 0x2f0c485808b00ae) (w 0x19c425b87bb15f6 0x83a045c0790ff2 0x1544096812b1de6 0x19c425b84fb09d6))) (q (q (w 0x1fca06dc0790ff2 0x3c843f88003160a 0x15443fd8ef30992 0xedc25b85530a96) (w 0x44e03c87f901b6 0xec1028dad019d 0x1fec0858a1f0082 0x1d8418a87ef0342)) (q (w 0x4ac28d88fb04d2 0x43c09381b90376 0x13a46d582730706 0x36c0218113192e) (w 0xc3dd808b0fd6 0x1e43fc8671096e 0x36e13482668117 0x2a242358d7b0ff5)))))) (q (q (q (q (q (w 0x31ec3c18d650fd6 0x15bc0d78a8b0032 0x1b6c28d81710ae6 0x1e43fc80030fe6) (w 0x22c03187ec8227 0x712031c1130fde 0x641fb41138cda 0x1fec6f08cc90fde)) (q (w 0x544628b090f3e 0x1fb43dd85e10756 0x4b603c87f90116 0x11dc63d8403019d) (w 0xa146b283851dd2 0x6dc32b8c990fc2 0x15a43598b8f1a1e 0x52418a83071176))) (q (q (w 0x92400c8579032e 0x274436d851b078a 0x4b403c87f900c6 0xc6c787f2825b) (w 0x1e43fc80630a42 0xf6c2b38d74826f 0xf0c135813f046e 0x1e7c0d081190472)) (q (w 0x22c3f687e70682 0x1fbc00187f307d2 0x4dc3fd86d5025a 0xaca096c0790ff2) (w 0xd9a0a7c0630a3e 0x22ec40a849d0686 0x1fec36a812d029e 0x1e43fc8003026e)))) (q (q (q (w 0x14cc5128108825b 0x1943f789d1078a 0x4b43f580330ff6 0xc3f9808b0fda) (w 0xaca09bc0790ff2 0x4dc0a788af0c1e 0xcc03180790ff2 0x4de04587ed025a)) (q (w 0x1fac09b88e90f3d 0x1fe400187f3025a 0x148404587ed00f2 0x120431f406380c6) (w 0x66c10881f080f3 0xee46a785568117 0x1ec1c0412d8c36 0x25ec028889e80f7))) (q (q (w 0x192460986b0826f 0x1514739414f8d16 0x5c607389d082cb 0x1ea40b9c0010f69) (w 0x146c35786610656 0x10b41ef419f82e2 0xc74328858f038e 0x464433887b06d6)) (q (w 0x2b6404541b58002 0xdac045c19b030e 0x6d44268853036f 0x146c53589230c0a) (w 0x67e0cf8171000a 0xc4429686690655 0xdac04587a8836b 0x22e002884d10a6))))) (q (q (q (q (w 0x1419084930391 0x46449f82c30336 0x21cc43d819b06d6 0x6d404580010f6a) (w 0x67c36d86d70a36 0x1ed42ff887a8117 0x6d60b887b4833f 0x27d43cb81af1c79)) (q (w 0x6d428d8171033e 0x5c604583510002 0xa040e481110421 0xd840cd8293030e) (w 0x5c442687cd0f52 0x22e0458351000a 0xdc1c88ce7072d 0x1dc188851b0656))) (q (q (w 0x1eda01bc08b025e 0x38ec2908a450a8e 0x1dc71d848a80ef 0xccc076856f032e) (w 0x2744194881d1ef6 0x1de28d83e90db6 0x21ec2768dd910dd 0x22c05b8aa48117)) (q (w 0x219c3ef851b0ab2 0x24ec3d4407780ee 0xdc03b81050117 0x3f43478be880ef) (w 0x315c429836b15b2 0x2e441bd860503ae 0x107c2ac80051672 0xb7c5f2857d109a)))) (q (q (q (w 0x3c3c6e7813081fb 0x1444f8ad90dd6 0x3c45414105909a 0xd944298be91246) (w 0x3f41d0810506d6 0x2f94426841f000a 0x3c616f857d09b6 0xe6c60380ed1261)) (q (w 0xe7c2f4824e81fb 0x2a6c26a84bb057a 0xbcc0fb867918ae 0x75c49880ed192a) (w 0x2ce45c88605038e 0x136c07887a901fa 0xfa400285af0afa 0x189401b82df083e))) (q (q (w 0x1ac2078c077109a 0x4161a882f31c42 0xa540b8c13702f9 0x214c26a836b0d1e) (w 0x18142c38c570caa 0x35aa0cfc84d05be 0xdac71581b5826e 0x6e60028c5710a6)) (q (w 0x13541b582950369 0x111c5bf8deb10a6 0x6d630180050372 0xb7c00380d70df5) (w 0x1c0eb81b4800f 0xa34082898d033e 0x12bc25d84b9073e 0x146c6038a9b0cc2))))))))) (q (q (q (q (q (q (q (q (w 0x213420f821901da 0x24c416f87a901fa 0x1dc312803705be 0xd6410a40f181e2) (w 0xdc16f80f1025e 0x3dca01bc0770002 0x146c5c786af1a1e 0x214400180b280ef)) (q (w 0xdc1f4851b0066 0x3c614989988167 0x5bc0b6839d0699 0x10441c280c5048e) (w 0x1b5c26a885306d6 0x213416781ad0666 0xfa42ac80050002 0x2cc01b80630c4a))) (q (q (w 0x28540fe86008167 0x1ea4167884d000a 0xcc01b80b300c6 0x1b201bc3e9006e) (w 0x1274357406d8356 0xca059c6931d4e 0x20c2019c09f0142 0x32c03180950112)) (q (w 0x1e9a044c2bd059e 0x60c38840c59482 0xc0af884a81fb 0xd441c5410586d6) (w 0x1d456080ae82bf 0x2be0a0813b1f1a 0x214c3e685470225 0xc42581ff020a)))) (q (q (q (w 0x106a0b6c51b00c6 0x443d4884914b2 0x214c36a86930cf2 0xc42581ff020a) (w 0x5be0b6884700c6 0x12344b980c713b5 0x1a0c2f08837018f 0x19e400887a9062a)) (q (w 0x214c36a88f1059e 0xc42581ff020a 0x5bc0b6884700c6 0x31e16780c6833f) (w 0x183c1d483050b59 0x30ec2a68057019a 0x1b542f086831d1a 0x36ec1b08e7e836b))) (q (q (w 0x20dc36a81b506ea 0x211c0b7819f018e 0x41442988f102da 0x212c3e6806303fe) (w 0x19e400887a90006 0x99418980cc818f 0xd9c7468c3b04b6 0x41636a866d0006)) (q (w 0x1b543368575018d 0xdd428d8ba082db 0x1a4c08286d50f9a 0x5bc505884682df) (w 0x4141ba8ba10a1a 0x19e400887a90f9a 0x5b441b86d50d26 0x5b4073868482db))))) (q (q (q (q (w 0x5b6063866d0daa 0x233c4238a0b106d 0x19e400887a913a2 0x5be28680c701ce) (w 0x35f429585111bf9 0x1b0c346868f1416 0xd84149834906d6 0x1f3430d8817109a)) (q (w 0xc425816d10a6 0x274442388cf106e 0x443d480c701ce 0x3b9c357419f8cf2) (w 0x5b4429861b02de 0xdac0cf80031096 0x20320b7c16d10a6 0x186c48e8b770466))) (q (q (w 0x11e4736419f8afa 0xad20dac0e703ce 0x71c23c8199147a 0x8cc3268473033e) (w 0x205c35f891d16ee 0x212c1b580e70c36 0x214c0da88490006 0x1b6c42380c702da)) (q (w 0x17fc3d440c782de 0x31c1a886790022 0x22a063c16d10a6 0x22e06386790022) (w 0x1b4a063c4910e19 0x18a0b6c9e31702 0x79c031416f84aa 0x67e334830a8333)))) (q (q (q (w 0x6d607f82eb03bd 0x48e09181291061 0x13aa0dcc2e9069d 0x4a40a9805d033e) (w 0x6ee7368062833f 0x18a0dec01510a9 0x2a8c355408d811a 0x75e1288062838b)) (q (w 0x36020f3ca290329 0x11720f5c5510a96 0xf5425b8ccd0366 0x44408a8d748367) (w 0x1f0a0f7c13b0282 0x12c1c083bf052e 0xd640a0813b070e 0x66c3d541f181ee))) (q (q (w 0x317c41c42018342 0x325c27282ab0366 0x2c4224205896e 0x153c02b420f90be) (w 0x14fc11f42138a92 0x8b62a88c9c842b 0x89a0f5c54103d5 0x51c0a242278bf6)) (q (w 0x51e33a837e828b 0x8d20b2c1af02c9 0x17dc3b742358026 0x37e07080de847f) (w 0x1c22070c00b04c5 0x15f413c4245800a 0x956194806284a3 0x18a131c2d700c5)))))) (q (q (q (q (q (w 0x178c03140e981d2 0x99e2f3806284cb 0x18a135c5d900c5 0x177c03142738bca) (w 0xa0e16a806284f3 0x18a04fc09f00c5 0x29403140a38146 0x26604c8062814b)) (q (w 0x18a04ac09500c5 0x79403140918122 0x826104806283cb 0x18a105c20b00c5) (w 0x7a4031420d841a 0x27604e806283d3 0x18a121c24300c5 0x39c031428b8622))) (q (q (w 0x92e125806281cf 0x18a129c25300c5 0x8641984063849e 0xa3610c85ec849f) (w 0xc52149c2190bd5 0x86419142958432 0xa660cc85a88433 0x102a14fc2550d0d)) (q (w 0x25406a42a3814a 0x7c206ac0ad04c6 0x7c607b83591122 0xaae1ba862b05f1) (w 0xace439800310d5 0x39e20c9c00f0325 0x14e18f897b00a6 0x15a03cc61d00f1)))) (q (q (q (w 0xd5c32542b58a26 0x4860928120857f 0x954168c2670d0d 0x215c765810485ab) (w 0x12dc06d41058006 0xb5e084894881b7 0x1864328895f162d 0xb8e0ff8a49159a)) (q (w 0xa7e132866d053d 0xbce1eb820d0959 0x9ac2c081e912a9 0xf5402c8a3683d3) (w 0x249c5b78a5280b3 0xbfe1d9835e85fb 0x16942b680930d11 0xaf412940938212))) (q (q (w 0x9940cc844c8603 0xc16353832a8607 0x77a185c4b71839 0xa2c1ee82eb0332) (w 0xc4e12a89488623 0x20e418982b110bd 0x215400188570afa 0x6ac742878e8563)) (q (w 0x13341d98d4b02a2 0x99442f86870cb6 0x24cc07682b1053e 0x20e412a800310ae) (w 0xa7c18182b0853f 0x5bc15381d6853f 0xc2698192854f 0xac614f8267014a))))) (q (q (q (q (w 0x3b413389330899 0x75c153806102a6 0x99c05282550006 0xc4e00a829e80c3) (w 0xc562b68d4b02a5 0x85c09288c302a5 0x7d412d827f04a6 0x9540018313062a)) (q (w 0xac40308267014a 0xc5c3c74061853e 0x2f641b581550356 0x19b442f81ff06d6) (w 0x18400188570d0e 0x2b0c4a4885e82ab 0x215c2f0885500c2 0xe20aac1550006))) (q (q (w 0x16146db80ff05d6 0x6541668d4b037a 0x23c050809b0f1e 0x184001885702aa) (w 0x7fc3788108811f 0xc42b8061011e 0x1a4c36a8a588137 0x26c42f801510aa)) (q (w 0xc42b808f0212 0x41416b408f80c2 0x743c7409b80c2 0x760a881970356) (w 0x15b400e810f1e6d 0x23c41c80610212 0x26c42f800310ae 0xc6618856803b)))) (q (q (q (w 0x18404d885f003a 0x21742698616803b 0xbc150401d803a 0x116c26e402f8062) (w 0x6d40ca403189be 0x18604680990486 0xb145bd8cc117e1 0x26e28e82b4811f)) (q (w 0x19d429f85931625 0x132c34882b481ff 0x151402b410588be 0x2640ca4155822e) (w 0x744234197811a 0x23e422d88b4836b 0x18fc3a68439031e 0xd941b486d30c32))) (q (q (w 0x13cc290800506c6 0x47e5b4811e831f 0xa6a00fc01f1981 0x3304075c0eb1bca) (w 0xa2c02241bd86ca 0x26e04d81fa808b 0x2ad401480270541 0xb4c6de4027805e)) (q (w 0xd94165867c805f 0xb7c79289ab1272 0x7d60d380f91c3a 0x24c45118f171981) (w 0x2aa0fdc3590e06 0x26ac0ba817b0596 0x5da055c1a11bde 0x960a081ef004a))))))) (q (q (q (q (q (q (w 0x3d418682dd17d1 0xd5401280ed01de 0x1bf4055835106b6 0x960d08e1d0896) (w 0x37ba055c1a10e71 0x6d43d540f5833a 0x5de00c857882eb 0x14013848d1ca1)) (q (w 0x7be106806282f7 0x26e29f86d70135 0x10d424185270ac5 0x2ae0d080ab1bde) (w 0x1184313824d1759 0x18fc15e8aac842f 0xa0c15d42438c82 0x18ac10583750172))) (q (q (w 0x1c9456081c88173 0x336c63a8640849b 0x314a12dc6190ec6 0x96c58b427f8c1e) (w 0xe1421783630306 0x49c1ae4183859e 0x12c099824484b7 0x23e047838c8097)) (q (w 0x15b4353819f06f1 0xd4421b413382b2 0x132407684471272 0x324a0cfc51f0d22) (w 0x19d466682130366 0x63c5d742138026 0x15944b186930f5e 0x80433a893b091a)))) (q (q (q (w 0x2f9408f8c50848b 0x91208fc1a705be 0x24ec3d5424580aa 0x47a122c2450537) (w 0xd5c1a980f90cfa 0x1e9c0fa8be5034e 0xb7c41c883d107e 0x47e3858005048a)) (q (w 0x90430280791049 0x13cc0c7838106a2 0x19e44b185650a1a 0x80403cc48d0d26) (w 0x3720fac6750f5e 0x1c94375871d1582 0x1b4c30c874d1982 0x3761b1836506d2))) (q (q (w 0x1bac16183370e51 0x2b64792897300f6 0x644037807501ba 0x12dc33a848d00f2) (w 0x101203cc1a70d26 0x3761db83ed136a 0x154002807903e9 0x63c2b240798e16)) (q (w 0x664012418f8ac6 0x15f42b0883b09f2 0x120c21a81dd0a1e 0x37bc225873f031e) (w 0xd8c1b486d30c32 0x349c0d3867509a6 0x228a012c0550d26 0x9403d8289021e))))) (q (q (q (q (w 0x1e441e87a7034e 0x15408f8005096e 0x932012c5530e16 0xda436986190e9a) (w 0x1a4c33a836306ca 0x46a03cc55310b2 0x1bc03a807915b2 0x216425b86750322)) (q (w 0xc640e4406f8aa6 0x1b4c30c81610b72 0x1a4c33a836306d2 0xfe203ac55310b2) (w 0xe1414482c3022a 0x37403a8ad900f6 0x80442c855300de 0x9442b88390f56))) (q (q (w 0x96109870b000a 0x3fc649847119c1 0x1be25b8675004a 0x96037800b0049) (w 0x8d412f80e51891 0x1cfc140406f896e 0x80423f820706b2 0x24cc0768b530736)) (q (w 0x1eac24687b109a6 0x1434100856480eb 0x1eac3d3848d00ea 0x2c7c037893b0b5e) (w 0x7dc2924079804a 0x43c44f89ad06c6 0x19d431483d909de 0x19d404d407b896e)))) (q (q (q (w 0x9425b84d90026 0x1ecc4a7407980f2 0x15946f7839b09e6 0x2fc1008b5312c6) (w 0x1e9c3d8848d1952 0x134c03780e50f56 0x2c7c25b86750d6a 0x26e0028079004a)) (q (w 0xd8405f80e90619 0xb7415582af1b76 0x13bc1b1810f063a 0x26c31483d905f2) (w 0x1e401284b70cea 0xb0c10b409b8026 0x258c24686470c7e 0x9b206ec1a71416))) (q (q (w 0x40c0ad82f101d2 0x5fc06740ff8026 0x3743c540d581aa 0x31c3c740dd9a4e) (w 0x142c06a80dd1072 0x326402b84a5050a 0x11d41d880410076 0x181407f819503d2)) (q (w 0xaac65483610482 0x19d435a84d30cf2 0x9458f85af096e 0x394349809b00f2) (w 0xffc0e440418026 0x2b413180ca8137 0x11ec0ca84ab012a 0x6140c48dbb0256)))))) (q (q (q (q (q (w 0xf642778629055e 0x18a417c80130cea 0x9458f84b70082 0x324c26c81048083) (w 0x4c25b86750b26 0x9601280790082 0x842020cac11359 0x2560c380798bf2)) (q (w 0x19d46d78bb905c5 0x2b421d883c815b 0x19d434986d30c32 0x1eba065c025096e) (w 0x32c0568363149e 0x9438584b70d26 0x215c34980ac8197 0x84c01284b70196))) (q (q (w 0x3942d78074815b 0x1d6056870b00f6 0xedc09a81d109dd 0x1d44d3807f0962) (w 0x39425b8675091a 0x1d6056802500f6 0x1c2c03a893b0f4d 0x1c2c14d80ad163e)) (q (w 0xd7c1db89f280eb 0x1d40fa86751926 0x12c203dc455000a 0x9425b8675091a) (w 0x23ba03dc07b034e 0x1234167820106fa 0x1ec012869300de 0x69c2c2818280df)))) (q (q (q (w 0x1a4c38587a70836 0x94269806f107e 0x6cc272406f80ea 0x4c25b867500de) (w 0x80403c8b8480df 0x21641678a1503fa 0x20e438587ab1036 0x9603780250426)) (q (w 0x94037c013092d 0x1d60838194804b 0x1a42012c5530049 0x1e9a03dc4b70ada) (w 0x35c0ed40ad999a 0x17dc1a440cb9376 0xf436140d78bf6 0xafc0be40dd86e2))) (q (q (w 0x223c06c817a81ff 0xdac34783530442 0xb7c64586f100a2 0x36625b82ee80a3) (w 0x37e02b8bcd01bd 0x41628688c31201 0x1a0a083c26b0b4d 0x152c02b411584ca)) (q (w 0x47e2a982aa8237 0x4ae1b58ee305f9 0x37a09ac60f00ad 0xc2c1a58009074e) (w 0x31240e18509021a 0xc25b84651202 0x24ec3da40df8ce2 0x56e095886e821b))))) (q (q (q (q (w 0x21c20c1c2831bd1 0x7a40ca418583fe 0x62625b86771952 0x95a0c7c6771951) (w 0x14c20c8c5370a7a 0x353c15241b38776 0x15a0e1c371053a 0x4c13641d1884a)) (q (w 0x7d6009836083b7 0x1082103c0130f49 0x4c22e42118026 0x9160098dbe842f) (w 0x2da12bc0131f29 0x4c1e040b78026 0x59e009816684bf 0xf32131c0131b75))) (q (q (w 0x4c00b426d8026 0xa0e00983f6802f 0x812089c0130225 0x39411140138026) (w 0x81625b834b084a 0x3945948c4901b1 0x12dc33b834b084a 0x9a407240d9824e)) (q (w 0x1c2c0864223838a 0x3620adc15b10f6 0x19dc0868127040a 0x2bfc6b940d982b6) (w 0x43405282791212 0x3640ad818107a6 0x165c08640d990ba 0x36606c815b0cee)))) (q (q (q (w 0xb7c07980fb0019 0x56e1328680801b 0x1eba082c1051415 0x1edc06c80030256) (w 0x12dc1114105820a 0x1b540ad82238d26 0x41406c82698ce2 0x36e36a80da820b)) (q (w 0x12dc0a54289828e 0x8120a5c48d0ce2 0x7fc18f829b821e 0x330c3d7429d85be) (w 0xa243db429f8006 0x1eda14fc003053e 0xa7c14688c505ce 0x4140a580030f5e))) (q (q (w 0x4ac41e410581b2 0x211408280d90006 0x52e06c8269020a 0x20f40a586710539) (w 0x9a608280d90006 0x1e9c13482b71075 0xa32082c1050296 0x52e0a388c501b6)) (q (w 0x3ba442f829b193d 0x2a2134c67104ca 0x186c25b86711b6a 0x38442a885710be) (w 0x88a054c00304d2 0x2a40a386d501b6 0x2a608280d90006 0xc42b8cc310bd)))))))) (q (q (q (q (q (q (w 0x146c0c8816681b7 0x36c54d80e198be 0x146402b40db896e 0x36a0a3c53d0322) (w 0x36e05480d9020a 0x36c14682950d0d 0x36400180a90ce2 0x36c001814a81b7)) (q (w 0xd2a054c0d90152 0x21c206dc2110252 0x1a42082c0030272 0x30741a5801b19c6) (w 0x19c41ac81270a5e 0x36405484b70006 0x2f0c07280de8037 0x36400d84b70ce2))) (q (q (w 0x37e13388c48153 0x1f62094c97f10d1 0x19c416a414b8daa 0x6c00a80a882cf) (w 0x218404081668423 0x330c09442238006 0x8440b382230253 0x84c06c801b0152)) (q (w 0x7e450a401b8036 0x160408340a98582 0x3af4262840681b3 0x14140a64107838a) (w 0x1d2036c09f00da 0x68421a40758202 0xa020a6c5270a46 0x37bc0a641678e86)))) (q (q (q (w 0x6c4288873105e 0x143c2418166829b 0xd642b08def0ac6 0x536439882f029a) (w 0x59e611807502ad 0x92a0a6c1a10299 0x40403a8197149a 0x103469b82528203)) (q (w 0x2a2c71b84a6832f 0x45c28d85790f7a 0x4340a6885d035a 0x13b4143886e822f) (w 0x53400d88511086 0x95a0e2c87b06d6 0x6b41ac851b19c6 0x7140a6885d021a))) (q (q (w 0x217436b8116838b 0x1c4a08bc1c5029a 0x21740d6811707d2 0x436086814d038a) (w 0x1e2a08bc6291d3d 0x1e443cc878f00ca 0x27f43db414d8f1a 0x318442b41c58272)) (q (w 0x5d441c885f0423 0xc00d808b038a 0x256c0a641c5821a 0x6c008801d0356) (w 0x71408683590006 0x5d44fe8846829b 0xb4c08085be8447 0x60412a8979057a))))) (q (q (q (q (w 0x6840868139008e 0x5340e28011003a 0x27ec08941018036 0x43424689bf091a) (w 0x22c01a81a10202 0x95201ac10d0036 0x25241ac81a11406 0xd60868101006a)) (q (w 0xd40ba8f711071 0x404086801b0116 0x27c12a8166806b 0x6c045409f8356) (w 0x4140864101821a 0x1edc04f8798820b 0x27e086895b0272 0x330c09480150f6d))) (q (q (w 0x44c1ac809e8227 0xd40808c5b020a 0x43450180de813f 0xd404f81a106b2) (w 0x1ea201ac01b0446 0x2a2c0aa409f8022 0x274206fc5730af2 0x40600187af04aa)) (q (w 0x56c33685a30f6d 0x1b6c4e88255006e 0x40608083bd0202 0xf1414a814901bd) (w 0x37e36d851b13a2 0x6c04f810d0202 0x95200dc93b006a 0x1e9c08689d101be)))) (q (q (q (w 0x6e49d80350036 0x43436d826709c5 0x524124817681bf 0xf141a382950bc2) (w 0x37c36d851b13a2 0x6e00d810d006a 0x65201ac49900ad 0x281204ec09d0122)) (q (w 0x376c30440df81ee 0x29c0ca40f7877a 0x5ec02589ac814f 0x3cc55a89cf009e) (w 0x1c940be80408097 0xf40e14041800a 0x61c020410185be 0xa5c1b5836510ee))) (q (q (w 0xe1c4c6838104e2 0x2c1c0b8410581f2 0xdac37880d7127e 0x3874020410d834e) (w 0xd4c0868877030e 0x69c07c810506ae 0x3e609882f68083 0x13dc12384870699)) (q (w 0x3bfc58380dd1a9e 0xafc07c835302fa 0x322c66486f1026e 0x10442f885906d6) (w 0x3fa020c00505be 0x1443788101026e 0x1eac3db848d06d6 0x35f2020c0410f62)))))) (q (q (q (q (q (w 0x32a01ec03d0572 0x322c48e8233147a 0x3834392871506d6 0xf43a6863f02c2) (w 0x1edc24680270c36 0x10449d87b10f56 0x7c2013c2df000a 0xf610088591036)) (q (w 0x106013820101bd 0x9c02081810f55 0x281412e899c804f 0x1fc55a839b034e) (w 0xfa402a81f08083 0xf601e819d18c6 0x9c01280010f51 0x702013c03d0036))) (q (q (w 0x3bfc08080dd0d1a 0x17dc1a48876807b 0xedc51b40518bf6 0xe6c09e89c3021e) (w 0x1fc54e822901da 0x20c49340558cee 0xdb477f8481090e 0x1a340d94083825a)) (q (w 0x186c1b5834914a6 0xe02065c7290eb6 0xd4c110893902c6 0xafc09b803d02fa) (w 0xf616f895306d6 0x1ec400280270ab2 0x24ec3d480250f6e 0x37649d848b0036)))) (q (q (q (w 0x1ea4012812b0f6d 0x37606e893b0036 0x37406fc0010035 0x9dc0cf83b481bb) (w 0x43c6228c5f04ea 0x12dc16f836b1916 0x943db87af0cee 0x24ec01383e90036)) (q (w 0x24ec245893b0f52 0x9466187b6804f 0x6c06e80270f52 0x9e00d80011276) (w 0x37643880251095 0x3e62a08d570311 0x3fe423802510bd 0x406426802510ed))) (q (q (w 0x2b6c5d28ba90e85 0x2182082c1a11f1a 0x43641e86031a32 0x44e43480251091) (w 0x4a641e800b0c05 0x645cb8d570139 0x1f72095c2791466 0x1bc40d181f70a42)) (q (w 0x18a4060412d86d6 0x127c01a40c1882a 0x4c61a580e4806b 0x83a09ec0011099) (w 0xd0c0594149804a 0x15bc10a88dd0cb6 0xe2436b828f0032 0x19c4298c5311d6))))) (q (q (q (w 0x52430b831b0002 0x154408d40198036 0x20dc01288448167 0x5361398c8e8237) (w 0x154411682db0329 0x145c07283ad042e 0x55625b8901099a 0x9c3d380ad19c6)) (q (w 0x41ac893b0f52 0x33340aa40278036 0x8d429b8146815b 0x6fc013414783d2) (w 0x14006893082ab 0x4dc16f8027025e 0x6c06e800d86d6 0x58600680fe826f))) (q (q (w 0x1b5c4918a251039 0x9c0da800d10a6 0x58c0aa813682c7 0xf4c13c812c82ab) (w 0x58c002803d1072 0x55407f885710b2 0xe2409a403d8036 0x344298c571bd6)) (w 0xf2096c03d1096 0x4dc013812d028e 0xf606f801b02c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,991319),(1,2040039),(2,67),(3,32040297594293682069217299),(4,125908847091913),(5,15101255881),(6,8523530293),(8,117658012811350),(9,9076798001589674311752),(10,15369576601),(11,1013431426623283399),(12,1035897189970804789),(13,983093),(14,123155570753623),(15,14905446648649733365809),(16,1013430876867469457),(18,17114521721),(19,1245237),(21,59380405968901),(23,7382769681),(24,47834259382294),(25,1026904837411905623),(26,119860794826897),(27,125359426814025),(28,564561413225772584451523641396),(30,56081535901736),(32,53331213230105),(33,126457260597391),(34,8449572640197643239464),(35,17047003262),(37,2069045965934690399639153315848196),(38,5838544903),(40,2080875),(41,2150111225421887192654812081700868),(42,8523409190172370477081),(43,14631420108),(44,1108003719323132039),(45,68009715026025071334457476),(47,1117018615159128116),(48,8597011484801921089576),(49,8560081975006121230376),(50,572013784035156041),(51,121510397157472),(54,337597330426390469263539732181101885456424),(55,17114603735),(56,8744788131264694026292),(57,22542136057861),(58,10268876934),(59,1153046864033546428),(60,14942191498763566260230),(61,118211258556468),(62,123709488152729),(64,6778429481),(65,314468810313168049529801949231),(66,40133852299271),(67,1013431426556215382),(68,614066621905435571060833452081),(69,16711860310),(70,84121834545192),(71,14905446617309826564128),(72,110510113611816),(73,1153058407227531316),(74,1823997985688911897),(75,64987105329087717628346441),(76,84121834528808),(77,32039227741685301045829638),(78,110510717607976),(79,117655797940248),(81,110510650499112),(82,110511187370024),(83,1026930676136460420),(84,40135328866329),(85,58280626544706),(86,14430052500),(87,314468810091703526855989731348),(88,14161658060),(89,14967038156),(91,140202833838291),(92,1148544910317723688),(95,81922609283096),(96,9408884439712907468990),(97,828746454008995892),(98,75264709100520411163590680),(99,7248355345),(100,1040449724912705671),(101,21103644623548192377140686928835100716),(102,1148554809144099004),(104,7674638256168252833927),(106,4219177004745136744132275436822568),(107,1040491),(108,1062976521021718568),(109,74356870952121120821756036),(110,1035897191648772182),(111,712757),(112,1121522216397889685),(113,4161241113),(114,1810638),(115,136901613223976),(116,95118829191208),(117,4516045199541174904832100624824719644232400900),(120,9371945876532726186031),(122,6510190617),(123,77380661294669607016669206),(124,1040457423105220648),(126,161085567524908),(127,1008875593884500054),(128,69277353599062),(129,10000425012),(130,14942434715138039291970),(131,633900866390546815115555152008),(132,136901614051380),(133,10000310324),(134,8486168873178543980616),(137,1026889992394014806),(138,9445854497301805334568),(139,9408884439712907468966),(141,900789202827526216),(142,8412661163494734856244),(143,140203236450479),(144,10268893316),(145,9150553418602596302968),(148,1035951617474347080),(149,1040455223410761768),(152,1108007018798137494),(153,9482734457604891942964),(156,8523620405),(158,14362288235),(161,9187491968584946090036),(162,689133765310586932),(164,968343197238165576),(165,1148554810687791305),(166,1062975419631042600),(167,990895280369737796),(172,120960708714548),(173,1153058410315161640),(174,69825901404205),(175,12684615777),(178,1153045214430617745),(180,5838675976),(181,262472608211071987804788867116),(182,631424986976139913159822000214),(183,8560118009300698333224),(185,136349643104280),(186,123159664394264),(188,5435913577717680563731221784502288),(193,6457081081462711713832),(194,1144040757645352999),(195,40134322102279),(197,1144024261347057696),(198,136349643374625),(199,1040453574143393927),(200,1031448024693047511),(201,8560325195776761331845),(202,9798992004),(203,5152323844791416720034019411034152),(204,125905154768936),(210,123708950913159),(212,53330340814865),(218,123159664861280),(219,572015431691812889),(220,9224227824150619832372),(221,1121531562514907176),(222,17614360195766439160911289001315549188),(228,3911007006492276736006),(229,463926289976598566),(230,32038969464750270505459718),(231,9076811512392852275335),(232,1108003719659225238),(233,11953940559863398596612),(234,1143996227424518168),(235,8560118003803140194344),(236,10773132750418941878276),(237,12483674284),(238,98531513046213137300832328),(239,828760198978109492),(240,15053020599040118112288),(241,17181712603),(242,90718635196456),(243,8523364146484884848772),(244,127008962027560),(245,122609976574048),(246,1031442525657808948),(247,70126220726134249444401192),(249,6510313545),(250,12685000756),(253,262473817284411504680749072390),(256,15033630753),(257,572017632728301606),(258,135255299907734),(259,123708548219014),(260,96218475716648),(261,127005338427432),(262,127004801294376),(264,69521499341196134497984537),(265,17114521801),(266,1148541615004549206),(268,136351857418281),(270,69822142816288),(275,553994985197125676),(276,15101255876),(277,140204444549335),(278,14430101639),(279,22542538711057),(280,140752790978779),(281,69825498570814),(283,17593863946245),(284,56630687506439),(285,6912548900),(286,139652339056761),(287,38085258954455229361668140),(288,1117022464994148540),(289,5903611202507966890092),(290,140203236532444),(291,6375989296),(292,17181737179),(293,6789194543930004275240),(294,262463237744553761984097599492),(295,136351858229289),(296,463926289104052231),(299,990902429678772372),(300,1806001728584532012),(301,968358042457481349),(303,127008492937348),(304,4160954385),(305,17114325164),(306,136904835899432),(307,136904835670056),(309,128108608659496),(310,990876039654703156),(313,128108474212392),(316,128108608430120),(317,59380137795601),(318,3154378774),(319,1148543814162153677),(321,8560320688878599569460),(324,9408961000358293463240),(325,101715093651496),(326,1049465172316979241),(328,122060220711091),(329,1117020816129425449),(332,8560320698773867495464),(337,8560194582591139160104),(339,70126183868674899044253736),(340,990907379897016372),(341,140203236507823),(345,8053940326),(355,846777896961876020),(356,1112490274037334068),(360,1121531560635858984),(364,118211393167513),(368,8523694177),(370,74959304463343812181368885),(371,572013784035041321),(372,12550823988),(373,12013690932),(374,136904567431316),(377,8781695141206379520040),(380,1148548762367148222),(381,27112849440),(382,968356391780409406),(383,1031442522436575284),(384,8560118003801260433448),(385,1121522211564716072),(386,1157540565639962676),(387,103916265185332),(388,101715899752500),(390,846774597487591476),(391,846777896022474804),(392,7379386761600534216744),(395,4161085457),(397,117661166936136),(403,12684992564),(405,120960373170228),(407,115462211051653),(413,828746454008995975),(414,6510329929),(415,1040449725516685447),(418,905324690909896839),(421,1108003719927685270),(431,118210654576692),(441,8523726870),(446,12683911200),(456,14765154356),(465,118211393142937),(474,1026932878649892996),(482,16711950484),(483,12027664488512367419398),(484,12027736546106405347334),(485,1022418281489924148),(487,9408956488510449057844),(493,140754200264852),(495,9445723861022412013620),(496,4665484109443757495728421985124487),(497,131404324462644),(510,1153058408234164276),(512,123709487783988),(523,76775275948592059533041689),(525,8412152194057900466201),(526,118210989957172),(527,55528894382125),(532,1144038011215790096),(535,3020234784),(538,3911115110478942584864),(539,137454792843452),(545,69518547749554900041015321),(546,32038969374670581376655366),(549,222108462727200),(550,1121523861571182644),(551,8560320669084906791044),(552,1144032512986611838),(556,1108003719121936531),(572,1112492474402897972),(583,1112516666678911140),(586,1148544912465666193),(592,77077433729162198157697076),(602,1801492083522560018),(606,1112492474402766900),(618,1144031958868131888),(619,1044961022799355956),(620,1040455223410835663),(621,56631425908743),(624,1153058409375014964),(627,122060220711062),(662,846777896962039860),(665,136904567431356),(678,1153061708849963198),(686,14831853662),(687,1121531562715979828),(694,10268876852),(703,103366442246196),(705,1130504672546816052),(708,4501460462632102674469),(710,950360687451996212),(712,7674732831760427630725),(716,9408947487359112798260),(717,79792683087193140900184068),(722,1153058410314539060),(730,125908846583941),(731,8523030545),(733,2576128492271862535370161540005929),(734,8523669545),(736,8523161625),(737,125908510998661),(743,4685936918815998025753),(745,3911146640623935176736),(759,477434892654288962),(779,123159664599136),(786,125358687854692),(796,121502545027097),(859,1148544913673797807),(880,53332622934041),(881,1769950938648330244),(885,1823994134176776196),(892,3350793),(894,3318029),(896,11953940563712092479558),(897,6510067772),(898,507921),(901,17114521753),(914,1783483730447679532),(916,1819512527466643500),(917,1842030525603495980),(922,3318085),(924,53332421566496),(926,3252551),(927,3318087),(941,3318111),(992,138003609215111),(1008,15906668685),(1012,1117012568181407864),(1034,140754602918061),(1038,140752791019668),(1044,9371927889075674161278),(1048,1116972980930379896),(1078,8523259945),(1094,1071984270166614182),(1098,40133852315665),(1107,84122774044758),(1111,140204444582108),(1113,1013411081497002120),(1122,17114800360),(1128,8596867351469420511256),(1132,391835709717291015),(1137,122060220735623),(1138,8523825246),(1144,136905774579798),(1147,1116976830227611700),(1152,14765711508),(1153,55529364168745),(1156,1044947826982305928),(1157,1108003719927636103),(1158,572010484829069337),(1160,140204444549304),(1166,69825498669118),(1167,999920078253867162),(1169,17114603708),(1171,69825901346878),(1174,1040445326731427912),(1176,3557179412),(1180,4026966036),(1182,47833453740057),(1183,8523218976),(1184,905307647808536721),(1185,4161085472),(1186,8523161632),(1188,17114800312),(1190,12818587708),(1198,1044961022799585444),(1201,53332622778400),(1207,8523620400),(1209,53330475089945),(1210,572013784035156009),(1211,8523620393),(1212,3557163040),(1222,4026966052),(1230,53332488560672),(1233,6912548872),(1234,328785314934104086),(1237,53330340872217),(1245,1787965337157812228),(1246,69825498259481),(1251,11878776864),(1252,8523833382),(1256,16711950520),(1264,47834259308569),(1270,9408960995951789809686),(1274,4026736657),(1277,121502545084448),(1281,4026867744),(1285,53332488560665),(1289,1013430876867526816),(1290,328789163828887577),(1317,69825901150249),(1335,4161241129),(1344,1143993478645424169),(1349,17181581517),(1357,15101214868),(1358,15101255828),(1362,140203035205842),(1374,1153061708849987774),(1377,69825901404201),(1378,15053020599039849799746),(1384,876592),(1387,98530332314965985013850118),(1389,69825498669088),(1400,56631627399209),(1408,1823994134646661126),(1412,1794244),(1416,59380003897423),(1420,1117010915222388856),(1428,8412697197792869286036),(1429,127008492937366),(1432,56631627210784),(1434,463924644199129120),(1443,311992929939435873002104389698),(1444,3726683708984293662752),(1445,131398552559657),(1450,12684083232),(1454,463918595274252313),(1456,22542136057863),(1461,90712930852872),(1474,222108462686240),(1479,140752253911228),(1481,136354274590840),(1482,56631627472937),(1484,1026936177184374916),(1494,12913288357382778961998),(1497,88255311515560969450618884),(1512,56628070391844),(1518,1067478469435760772),(1522,6912622639),(1533,905324690909896837),(1537,828750302635278483),(1539,15101100180),(1547,7248551953),(1554,56631426146377),(1557,828750302635262087),(1558,8560194581487600410695),(1559,1126025815689494701),(1565,140204444467390),(1570,15101214916),(1572,14765670533),(1573,53332488618009),(1579,17114693857),(1583,15101255813),(1584,572013783363952665),(1586,53332152623124),(1587,887310291930628229),(1599,70125593482758460514418760),(1604,1013430876330598560),(1611,1108007568553951367),(1612,130307430326444),(1626,1153045214430617801),(1631,81920126541849),(1638,14430085321),(1650,139654017433777),(1683,16778010641),(1684,47833453633555),(1697,5838782483),(1699,1148555359436914863),(1705,122060220457095),(1706,122060220211335),(1717,252559716987521837668862312452),(1725,140204444598494),(1726,60479649685552),(1727,136905774579814),(1737,120959769190533),(1747,56628070391816),(1750,11879309344),(1756,216195324652494865),(1774,6510051376),(1776,69825498636313),(1783,6510190624),(1785,8523317280),(1789,69825901371479),(1797,12684615712),(1798,8523726907),(1806,385056),(1810,69827176153135),(1818,1116976830361927800),(1820,53332488560657),(1821,47830903496724),(1823,1148554259388268664),(1829,1677901844),(1831,6913015855),(1833,1148555360443424943),(1834,125908243038405),(1835,9408956494009484279928),(1841,1112516666678870180),(1851,6510067729),(1853,136904298913976),(1860,507587455961990950708201242668),(1862,1153061708849864894),(1878,1148540514217820232),(1885,436889298781020180),(1891,40133852299281),(1898,9187523493784418500680),(1908,136905708339425),(1914,121502545027104),(1921,125909249663140),(1928,222108462850094),(1929,1026935627428962436),(1938,53330475188249),(1939,140202833682580),(1958,463918595274424345),(1963,463918595072925721),(1987,1035911484024823841),(1990,53331481927712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739529 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x32415183ad03cd 0xb92064c27907a6 0xe6c025412d8356 0xbdc0e3802d0b52) (w 0x16bc01e82df05ea 0x46c1ac826b0b02 0x162209ac01b01be 0x258c0258227096a)) (q (w 0x964016803d05be 0x25e4381829706ca 0xbd417b80070342 0x40401e82df083e) (w 0x44c1ac801b0b5e 0x6c06f811b026a 0x16bc09c803c800f 0x1e32003c0070097))) (q (q (w 0x24e416980ed1282 0x3946c988a712f2 0xd6401388530182 0xf41ac81a1129a) (w 0x1c06482790b5e 0x12c00d8001004e 0x49c16c81d0800f 0x12e5d68564807b)) (q (w 0xb438180f30379 0x141ac82f7131a 0x1c06e884d05be 0x3772060c0df0036) (w 0x3041ab898d04e2 0x15cc0d8878c8183 0x9fc3028215018e 0x19c01b86d718ae)))) (q (q (q (w 0x9c42388530036 0x37c08d80c1018f 0x140fd40c18036 0xfa400c82df083e) (w 0x44c2be84db109a 0xb7c01380c1002a 0x6c00380df01ba 0x1ca200cc0df001a)) (q (w 0xe1c1b2827101d6 0x140d0870301e6 0x21c416f8be510ee 0xd644c68939005a) (w 0x6c00c8007004a 0x49c0d68096800f 0x1c07f814900fa 0x9c1ac893901da))) (q (q (w 0x3400d801909a6 0x32003c01909a6 0x49c096400d89a6 0x24e40d480ed0f32) (w 0x19e4013800d06b2 0x3600d8007004a 0x1c269886d01fd 0x1d2006c00d0036)) (q (w 0x864459815100ba 0x6b4093807d0cf2 0x6c0038027001a 0x1c0408848801b) (w 0x40138015001a 0x14c0e940198036 0x3ec39a821f0436 0x10bc481898d01e6))))) (q (q (q (q (w 0xd644988b8512f2 0x4f4002831b0342 0x1c006801905be 0x21b400340278036) (w 0x4063831a800f 0x3400c8027000e 0x5443440078036 0x395454d400d908a)) (q (w 0xedc1d14019980e 0x3942b6810d1496 0x16ea00dc00702b2 0x35c56d81051e22) (w 0x6c2b28485043a 0x114c28680050342 0x6e003815901ca 0xa2c18882c901b5))) (q (q (w 0x12dc00a856d0332 0x652013c00705fe 0x19dc19f83d908b2 0x6c0f9800c805b) (w 0x1c01281590a1a 0x217c2de8856801b 0x9c2008585001a 0xbfc0ac80e5005a)) (q (w 0x360038025096e 0xff408486710265 0x25dc42e401b800e 0x19d443d80270802) (w 0x39417f81230696 0x1c00d84b702b2 0x91c29a400d801a 0x258c2b2875b09e6)))) (q (q (q (w 0x12344b781a1170a 0x6e00082cf0636 0x16d413681a50031 0x6c0da80670033) (w 0x15b4000813d008a 0x9e003800d002a 0x1c14581bb1085 0x1160038302805b)) (q (w 0x1864135820b1119 0x1941b586c310de 0x18412540538a52 0x1a941f182ad0b4e) (w 0x98c71f8abd0da6 0x7d4193828b0332 0x7d4029887b000e 0x146c1954053800e))) (q (q (w 0xb4022805310ba 0xb241e585831e06 0xa2c2c681df061e 0x1c00a856d0332) (w 0x5419e8842805b 0x30c3c840458a52 0x1c1b589751cee 0x15b402280030212)) (q (w 0x5aa022c007005a 0xe1c2b2835b06aa 0x35f430e861f0342 0x12341678873000a) (w 0xb600a8843005a 0xbe42cc86290161 0x30bc307826303b6 0x148415581f50482)))))) (q (q (q (q (q (w 0x1604349855912c6 0x6844fd80070ce6 0x21ec246802d10de 0x4402280151086) (w 0x1634182830e805b 0x4240498949008e 0x542b68045005a 0x62008c0070022)) (q (w 0x15b400881b50a36 0x360068027000e 0x7b41398e631215 0x1c0cc84b70756) (w 0xdcc08782fc8023 0x10d200ac61b06d6 0x8cc48e82011f1a 0xdac3d880050f56))) (q (q (w 0x43d480250f6e 0x325c33b87ae8033 0x146c05f8191002a 0x1edc25b8019153a) (w 0x1c00087a9004a 0x1ea400887a70033 0xc32013c00d0002 0xb8441c402d898e)) (q (w 0x4441f80010236 0x19dc00a883c808b 0x146c08181910026 0x46c0228559153a) (w 0x11600380110002 0xb6003802d0d61 0x6da029c0d705c1 0x112a02ec00501ae)))) (q (q (q (w 0x116c16187010e6a 0x13cc07a8435048e 0x69c505848d12c6 0x4080800500c3) (w 0x112c0d780f080eb 0x66c03c87990086 0x11440428ec709ce 0x317c07c854101da)) (q (w 0x40403a885f153a 0x94000858500ba 0x9c02280050022 0x16cc616863e8087) (w 0x98c051816d0c32 0x14c4298c170f1a 0x15ec62288470002 0x1844307865f0cca))) (q (q (w 0x398c63f895d0c0a 0xc6c1d58273029a 0x402181990b0a 0x205c0304045800e) (w 0x205c0db40618002 0x5943c640758002 0xd440f189f500ae 0x214c49186d704fe)) (q (w 0x184423806700ea 0x9c02280010b0a 0x392013c043027a 0x2600481ed045a) (w 0x22021c83f05c1 0x10c08d4009800e 0x4a021c0010012 0x40c0c881290cee))))) (q (q (q (q (w 0x20e454e851b002a 0x1c02181490012 0x4e00680190013 0x6601380090082) (w 0x940288005036d 0x2852020c0090026 0x3fc1678055030a 0x2400980190082)) (q (w 0x260138001004a 0xd6c1b480730499 0x280c5b08973066a 0x1ea440b81a7059e) (w 0x34013813d0002 0x170401340138012 0x3400080090f52 0x214c1be89228033))) (q (q (w 0x343d4819b0032 0x240008013108e 0x39c0dd4009804e 0x1642054013800e) (w 0xeac0f683d50bc2 0x4a00cc0070ce2 0x343da80138ce2 0x42c2e140278012)) (q (w 0x10600382051632 0x10e0038ef507bd 0x57c02180ed015d 0x1ad436e81a710e6) (w 0x4c00888430ab2 0x240cc8005004e 0x19d40204011800e 0x4c008887b0026)))) (q (q (q (w 0x36b403140118012 0x10600381990b3a 0x19740208b550059 0x73c3e0819b06d6) (w 0x35546a983af10f6 0x1bc08188310322 0x2a7462f851b0452 0x9c009801110ba)) (q (w 0x1c25b80090332 0x6400182888023 0xc17387ae8027 0xb60708a9c804f) (w 0x4c3db80270f56 0x343da80190f4e 0x268a013c0110012 0x17c421886f00fe))) (q (q (w 0x2dac1874041800e 0x47c0fa4043800e 0x93c75d80ed0086 0xb3c4de887b0082) (w 0x17c421807f001a 0x1c01380110012 0x6344a2887a8083 0x34020885d00de)) (q (w 0x62a020c0110012 0x240200cc0130032 0x2694076810f0262 0x69c00c807f0282) (w 0x251200cc4b70ce2 0x64016885f0402 0x3401380410026 0x318443740118022))))))) (q (q (q (q (q (q (w 0x4e003805f1086 0x382c00380711535 0x9ac14c819901b2 0x22200cc0070b02) (w 0xe142278831016a 0x7a40cc80190206 0x6bc2c0826b09ae 0x210c1b588950f2e)) (q (w 0x4640c6800700be 0x1ed46f0885d0026 0x240088851001a 0x6631c84ca8027) (w 0x3c0c3f48e5303e9 0x19a433284b9061a 0x17c42180190cb6 0x66465f80070d26))) (q (q (w 0x214400687b5000e 0x24009887b0022 0x46407b886e8033 0x9fc0fa8e570d6e) (w 0x217428d89230dae 0x210c009887b0032 0x214400687b500be 0x4e00380090022)) (q (w 0x7f472581cd070d 0x4640548a15031a 0x44428882f10e6 0x343da805f1086) (w 0x1c0048013059e 0x7dc03481d68027 0x1e9a00cc93d07ea 0x1edc03280c5091e)))) (q (q (q (w 0x9944e8891102ea 0xc3d7819901ce 0x37ec3d74027800e 0xc1c299402d8006) (w 0x10600382ed13a2 0x5d4006802d0115 0xb600880130082 0x98a021c8d11189)) (q (w 0x186428686cb102a 0x10c2468d7d0aca 0x1b5434981a1059e 0x5d401687b70cda) (w 0x240068585004e 0x4c02080110116 0xeac73182d08013 0x1c13280e70332))) (q (q (w 0xb66f08838804f 0x9c016890d0421 0x4404580090006 0x215a016c0130082) (w 0xd4221404396ba 0xeac2f082831612 0x1c00185cf107a 0x7fc117878e808b)) (q (w 0x17841418b09006a 0x11441c88570756 0x11600380410006 0x2d742468f870ac5) (w 0x11402180030a52 0x24001800d005a 0x4c02080110116 0x9940138ed4805b))))) (q (q (q (q (w 0x1e62013c00701ce 0x23144148a811b72 0xeac2f082831612 0x183c4574043800e) (w 0x30ec7468ead01ca 0x1b54336894306c6 0x7fc0218845033a 0x19b40a54027804e)) (q (w 0x10e020885f1072 0x20f44388d7f0295 0x9e0018043004e 0x39c132848d0031) (w 0x1c1de8b5d0332 0x22c004802d004e 0x45200cc0130022 0x19b436a8b5d01ce))) (q (q (w 0x9c020801910be 0x440458009005a 0x56a00cc0070026 0x1b547c38119134a) (w 0x644388d7f10ae 0x104004802d004e 0x4400980030116 0x40c0ef4009801a)) (q (w 0x2b5a006c00705d6 0x12cc6a18d290062 0x464002873d1376 0x153474680568023) (w 0xc32009c66d0daa 0x1c1874019800e 0xb60038102804f 0x42a020c007060d)))) (q (q (q (w 0x1c1844043800e 0x14600381d8808b 0xc9a02ac00705d1 0x1c1954059800e) (w 0x18600388f680bf 0xd7a031c0070abd 0x1c0fa4065800e 0x1ce00383ce80e3)) (q (w 0xb1a03ac0070835 0x1c01c4081800e 0x216003841c8073 0x1132044c00702b1) (w 0x1c23c408b800e 0x25e00384bc8127 0x752054c00709c1 0x1c29640af800e))) (q (q (w 0x306003811c817f 0xaa2061c0070721 0x1c2bf40c5800e 0x3260038bb2818f) (w 0x163206bc0070285 0x1c0a240d9800e 0x37e003840081b7 0x1282070c0070ad9)) (q (w 0x1c2d240eb800e 0x3ce003810881e3 0x39a07bc0070591 0x1c14540e7800e) (w 0x3ee00381b881f3 0x3a2081c00703c9 0x1c03d40e9800e 0x1ee0798e7a800f)))))) (q (q (q (q (q (w 0x2fec0908c030329 0x71c00c4105868a 0x4260738e7a8033 0x35e3d380d71085) (w 0xdac0fc89c91c49 0x43607f885c8217 0x7ba087c7ab003a 0x132c0ca809d008a)) (q (w 0x238c0ca40458186 0x197401c4085810a 0x49c6338b99007a 0x12dc0708065000e) (w 0x2cc04240398012 0xf60568ccd005a 0x2cac1db8a4b10ad 0xe40f584e701f2))) (q (q (w 0x652003c007024e 0x1eaa016c02d0086 0x6dc41c4007800e 0x211c42c8007007a) (w 0x9a003c00500a6 0x31c0ca80430206 0x3c4c22480d08087 0x14e004800f076a)) (q (w 0x243d68ac30f5d 0x25c353805e80cb 0xb4413380a90cb6 0x2a66f08006810b) (w 0x3142c786690031 0x53c358839b0c0a 0xdac5aa868b0c92 0x14a42ae88e50342)))) (q (q (q (w 0x1c000806110ce 0x1c00087b50012 0x249a00cc0071bc2 0x189443340ad8a52) (w 0x39c04240b38012 0xc3d7883d01c2 0xdac0568006810b 0x6844b18084815b)) (q (w 0x640038529015a 0xc0200cc9770152 0x99c0638385013a 0x37cc41c81f706a2) (w 0xdac7a6820301ce 0x186c26981751586 0x804001885710aa 0x1c000885d003a))) (q (q (w 0x42003c0090032 0x4608c8b61046e 0x48200cc00b000d 0x760a881570132) (w 0x252042c00b0519 0xb41034095800a 0x31242898b288133 0x63c12f84d9005a)) (q (w 0x2a600484b70a82 0x760d680e10039 0x4140a880db014d 0x3840d681571856) (w 0x2b607980a78012 0x30e0048037106d 0x1f2062c00701be 0x1c143c840c787a6))))) (q (q (q (q (w 0x1f406380170042 0x38412b4017800e 0x3a22010c1ad0a36 0x1b0c02b868d0c42) (w 0x3224290853b11ca 0x1f61b580070ae2 0x2ec203859100b5 0x128c03e8087125a)) (q (w 0xd6c1aa878d0142 0x212c08584d5062e 0xb3c2de8017109a 0x1ad40d6810501f2) (w 0x1c1f4836b000a 0xa441a88080802f 0xf4c12f8a6f049e 0x150400a87af0256))) (q (q (w 0xdac00380170f52 0x20c70680ca802f 0x156430d892702ba 0x1eba02dc36b000e) (w 0x1ec43d3805b0152 0x5c06180c50f5a 0x5e0048005000e 0x16e00485bd10c1)) (q (w 0x19e404f807b000d 0x194084407b802e 0x19e404f800300f6 0x4a200bc007002e) (w 0x5c003805d002a 0x540548006802b 0x15ac3e040158032 0x2f7403b80530d62)))) (q (q (q (w 0x146c62f8229005a 0xaf41a88009153a 0x1e5c0c680e3127e 0xdac003812f0b6e) (w 0x5600a80170032 0xc08480851dd1 0x5400480070ce2 0x66c4e380d2802b)) (q (w 0x6bc2518099016a 0x30c130878d0146 0xdac00a8017000e 0x400ac0170b82) (w 0x219c001805a802f 0x274200cc009002e 0x1c433801901ce 0x1ed200cc009002e))) (q (q (w 0x1ed2029c0e701f2 0x5c02989d1003a 0x73409d401d800e 0x64002857d1c9e) (w 0x4bc0c6811910e6 0xdc42180990092 0x1c00b801509a6 0x339402240198012)) (q (w 0x1034484846b0162 0x1ad413c83d705e6 0x37ca007c091001e 0x3c00cc86f0032) (w 0xdc4218099031a 0x5c00a84d301ce 0x7409780070a36 0x65c179400f8012)))))))) (q (q (q (q (q (q (q (w 0x1ad413c820d07ae 0x210c04c80190122 0x3c4e8818d006e 0x134c003801d025e) (w 0x3e0048017002a 0x1ed401b802101ad 0x1c00b801509a6 0x3cc03240158012)) (q (w 0x1c00a89d10006 0x32d402b4015801e 0x1dc00ccb8f074e 0xf1436d80410492) (w 0x24003851b049e 0x27440c6893e803b 0xb3c0038017003a 0x1e00a812f001e))) (q (q (w 0x219c43480250165 0x1eda007c0070012 0x14c00ac7a9004a 0x2a7200bc00701f2) (w 0x2c200ec853015e 0x2e4c02f84d1074e 0x1c00a402180c2 0x40c06c832e802b)) (q (w 0x2940a988a7008b 0x3094025404981c2 0x12408d848d12c6 0x43c0d082fb0eb6) (w 0x15f40808015014e 0x12e0038017001e 0x12c04f80390f69 0x11471a404b802e)))) (q (q (q (w 0x18407c80a502a6 0x82472983e0808b 0x15407481db017a 0x25c0138125011a) (w 0x15607c8043017e 0x60c0b7803f1c69 0x1e5c0d5803300da 0x3e405382bd05a6)) (q (w 0xe1c0048001008a 0x17a402a835100e2 0x1a4c08781a1008a 0x3e403080a710f6) (w 0x12c26981730002 0xce00380090b5e 0x3c444d5801f1e49 0x69c598825100f2))) (q (q (w 0xf408d81010afa 0x10a4509401f800e 0x8a40768f131d8e 0x3fc28d8a9d18be) (w 0x9401e811b003e 0xaa00fc009000e 0x15940ee81410c6e 0x143c39f8b010dd6)) (q (w 0x37bc21a82fb0222 0x2cc408083e90392 0x15f40d38b3504a2 0xae003801f0c2e) (w 0x2d244b18b471415 0x69c59a802b0236 0x7c080857d0c2e 0x30a015c007000a))))) (q (q (q (q (w 0xac2a3851b01d6 0x24002801f10a6 0xcc0078001000e 0x69c727809a803f) (w 0x210c015c1a7030e 0x140378073021a 0x21cc019800f0afa 0x1c00f887b10a2)) (q (w 0xbec5808c64801f 0x21cc0028239034e 0x3e0078033003e 0xce28d80b71549) (w 0x7c43d800f10ba 0x1ed2007c0070012 0x25417d401f808a 0x2a408681a7007f))) (q (q (w 0x21c4429803d0236 0x1160038877001e 0xe4429404b802e 0x11400380150096) (w 0x1243d440458002 0x10a024c017004a 0x1e346a380710676 0x6844b18d270a42)) (q (w 0x12408d80c3021e 0x5c00780dd0d26 0x11401287a901c2 0x2c4200bc001000e) (w 0x3ea021c435158a 0x76c13180cf02fe 0x90c3208615057a 0x13c411f803500ae)))) (q (q (q (w 0x1cac0f080430826 0x1c4349835b06aa 0x2400387e10c0a 0x143c27c8178806b) (w 0xb2c39581e10086 0xd479289ab06ca 0x39403882410c0a 0x1e3405184950172)) (q (w 0x387417d8d270dfa 0x15640d3869301ea 0x3c06e8101004a 0x19c1224035800e) (w 0x5c002803501fe 0x3c06e8045004a 0x66c01f4035800e 0x5c08080350236))) (q (q (w 0x218c04d4035800e 0xc41e483eb0192 0xc7c328865313c2 0x1b8c6b587170e76) (w 0x8dc077804d1602 0x66c725813f04fa 0xd4002800f0232 0xe200bc009002e)) (q (w 0x5c3da885100a6 0x2144109887a8063 0x39da01ac007002e 0x16543cb805101fa) (w 0x15c252891f01aa 0x9bc14280230076 0x32645ee844708a6 0x10d430287e10736)))))) (q (q (q (q (q (w 0x144428786b1099e 0x1c434988670a1a 0x12dc0c7802d023e 0xd4037810d0aa6) (w 0x21cc018812f031a 0x3c437887b000a 0x1c004801710a2 0xc4097818d133a)) (q (w 0x214443d806f021a 0x1c00b80351086 0x7e00b801e8047 0x14018c8730bdd) (w 0x5c011801f1086 0x158c2418434803f 0xd628881a70e72 0x144401a85270869))) (q (q (w 0x10d201ac1a70e72 0x69c39c8c4b0912 0xe601a86e10a4e 0x8c00f803b90e6) (w 0x210a00fc017000a 0x2c4552403f806e 0xf5c04881171212 0x9e4793802d041a)) (q (w 0x2174007886f10f6 0x1c0048017003e 0x217401184d3007e 0x3e0048017003e) (w 0x5e00380470115 0x99c06086a71891 0x36407b802701e2 0x39c02380af002e)))) (q (q (q (w 0x1c00487b7001e 0x7c0738948803f 0x824038401f801e 0x27415381d70126) (w 0x34001826705a2 0x14015400d81ce 0x21c4434857d10ee 0x39c4e8885f0006)) (q (w 0x24003801f001e 0x1c007800d108a 0x39c4a48007008e 0x1ac375400d801e) (w 0x4f42228e3a801f 0x1e6200fc00d000a 0x2e642868e3904b6 0x1c1f484b70112))) (q (q (w 0x2d7403a40238012 0xa32013c009001a 0x1a02015c0630006 0xc33686d9051a) (w 0x214a016c00d0012 0x1c43b803d0156 0xfe0008074807b 0x14422803d10bd)) (q (w 0x166c047403d800e 0xf1c3a0873f0df2 0x2bc45ca8029009e 0x7fc5e881cb1b4e) (w 0x1c00681130202 0x10dc0b640438012 0x9ec01786050c32 0x95a017c00d0d26))))) (q (q (q (q (w 0x1e3424a81ab01ca 0xe141a88363005e 0x38416781a1070e 0x3433980250f52) (w 0xb3c08d804301ba 0x482017c007001a 0x401740438326 0xf40038679021e)) (q (w 0x1e9c0158842805f 0x84c015c00d0012 0xa400740458cea 0xbec6a1823b044a) (w 0x3e00681ff059e 0x38405080431281 0xa400787968053 0x21cc43782930342))) (q (q (w 0x39da007c009001a 0x15543cb86d306c6 0x3c3398629092a 0x27c0ba86930042) (w 0x19b436a80f0801f 0x164066400f801e 0x35ec365855504c6 0x2d2c36a86930cda)) (q (w 0x1eb43da80030f5e 0x14004800d001e 0x19b4015400f808a 0xf4017800f1086) (w 0x69c46c801e801f 0x34004802500ea 0x7c00080fe803f 0x1401d401f800e)))) (q (q (q (w 0x86004800d00ea 0x3a34072810707b5 0xd8c03486930daa 0x24f41c28225076e) (w 0x1d40d382cf03fe 0xa600680090cda 0x8401482b30071 0x340048075000a)) (q (w 0x86007803d003e 0x27b429080350dc1 0x20f441f80750232 0x210c004800d0006) (w 0x7c00280210053 0x8f2010c00f007a 0x1c00785590292 0x207407080148057))) (q (q (w 0x3c00486d70002 0x2b443d40158056 0x5ca015c0070f6e 0x2074070804113a2) (w 0xac00486d71246 0x5406b800b013e 0xfc006400f801e 0x7c00740158012)) (q (w 0x84c423402b807a 0x3400480751072 0xe9c5458406805f 0x8941db801300d2) (w 0xe140ff8f5706c6 0xc36a88570402 0x4bc167802110ba 0x3c01e802f0056))))))) (q (q (q (q (w 0xa441c4013801a 0xf400780131026 0x248c42940138056 0xcd43928011000e) (w 0xe1c1c28e1d06a2 0x2c09e819b085e 0xcc43d400b801a 0xb3c00580070012)) (q (w 0x10400c400b801a 0x274436d83c50462 0x2e004800b0a36 0x210c03780010185) (w 0x1c0058845005a 0x6a005c013001e 0x1edc057887b0046 0x43c00583e910ee))) (q (q (w 0x6a007c007001a 0x460068025027a 0x443da870b10a1 0x4400080308023) (w 0x2c1f4810f001e 0x1eda000c007000a 0xa344628007002e 0x2c1f480010006)) (q (w 0x21ea000c00d0012 0x3e003885f002a 0x7c42e803100e9 0x240068005001e) (w 0x217c0138870801f 0x8ac4234011800e 0x4e006800900ea 0x2d7442b81a70ba5)))) (q (q (q (w 0x4c00682cf15a2 0x3c001828d0022 0x2c1f480050002 0x72000c009001a) (w 0x2401b400f800e 0x134c037800e8023 0x3e00580010022 0x7f40fc819b0135)) (q (w 0x141678877044a 0x16003800d00fe 0x460048025006d 0x14008806f10a1) (w 0x3c006807f02d2 0x3ba2002c0010016 0xc146800711e2 0x2c1f48009001a))) (w 0x105a004c0050002 0x340038003005a 0x4002800f0012 0xb07d2)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h14 h27 h28 h32 h44 h52 h56 h58 h59 h64 h78 h79 h96 h106 h108 h120 h122 h126 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739529 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4038,(R u1 Z3 1),(R u1 Z3 1)⟩,Z946,Z1857,(R u101 (R u85 Z2745 85) 101)⟩,⟨Z162,(R u85 Z1104 85),(R u56 Z2017 56),(R (R Z3099 u108 108) u122 122)⟩,⟨(R u106 Z489 106),Z1317,(R u101 Z2311 101),Z3384⟩,⟨(R u79 Z753 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u121 Z2516 121),Z3899⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4088,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1894 101),(R u56 Z2814 56)⟩,⟨Z185,(R u21 Z1143 21),Z2052,(R u126 Z3194 126)⟩,⟨(R u79 Z539 79),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2382,Z3517⟩,⟨(R u32 (R u14 Z793 14) 32),Z1728,Z2583,Z3923⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4109,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1030,(R u101 Z1934 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨Z345,(R u56 Z1189 56),(R u106 Z2148 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1470 u157 157),(R u79 Z2415 79),Z3651⟩,⟨(R u85 (R u65 Z868 65) 85),Z1775,Z2632,Z3989⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4141,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1064 85),(R u37 Z1972 37),(R u121 Z2940 121)⟩,⟨(R u65 Z441 65),(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3318⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z1547 u78 78) u96 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3774⟩,⟨Z921,Z1812,Z2687,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4043,(R u1 Z11 1),(R u1 Z11 1)⟩,Z968,Z1867,(R u56 Z2766 56)⟩,⟨Z173,(R u85 Z1108 85),(R u56 Z2025 56),(R (R Z3104 u108 108) u122 122)⟩,⟨(R u106 Z501 106),Z1328,(R u101 Z2322 101),Z3424⟩,⟨(R u79 Z767 79),Z1659,Z2551,Z3905⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4092,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1016,(R u101 Z1901 101),Z2849⟩,⟨(R u14 Z261 14),(R u85 Z1157 85),(R Z2061 u120 120),(R u126 Z3204 126)⟩,⟨Z547,Z1440,Z2388,Z3524⟩,⟨(R u32 Z797 32),Z1750,(R Z2591 u122 122),Z3930⟩⟩,⟨⟨⟨Z88,Z4125,Z88,Z88⟩,Z1035,(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨Z386,(R u32 Z1196 32),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3258⟩,⟨Z603,(R u85 Z1487 85),Z2420,Z3668⟩,⟨Z894,Z1788,Z2641,Z3994⟩⟩,⟨⟨⟨Z141,Z4147,Z141,Z141⟩,(R u85 Z1069 85),(R u101 Z1986 101),(R u121 Z2944 121)⟩,⟨(R u65 Z450 65),(R u121 Z1268 121),(R Z2219 u108 108),Z3323⟩,⟨(R u14 Z683 14),(R u32 (R u27 Z1558 27) 32),Z2465,Z3820⟩,⟨Z925,Z1818,(R Z2694 u120 120),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4049,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z983 u91 91),(R u37 Z1874 37),(R u126 Z2797 126)⟩,⟨Z177,(R u85 Z1112 85),(R u56 Z2030 56),(R Z3129 u62 62)⟩,⟨(R u27 Z515 27),(R Z1338 u122 122),(R u14 Z2344 14),Z3488⟩,⟨(R u79 Z774 79),(R u37 (R u1 Z1678 1) 37),(R (R Z2564 u52 52) u178 178),Z3911⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4098,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1021,(R u37 Z1907 37),(R Z2854 u120 120)⟩,⟨(R (R Z298 u69 69) u78 78),(R u85 Z1167 85),(R u57 Z2076 57),(R u126 (R Z3209 u122 122) 126)⟩,⟨Z566,(R (R Z1445 u91 91) u96 96),(R Z2404 u15 15),Z3633⟩,⟨Z821,(R u106 Z1756 106),Z2613,Z3934⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4130,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1039,Z1957,(R u57 Z2927 57)⟩,⟨Z403,(R u56 Z1201 56),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3262⟩,⟨(R Z614 u108 108),Z1500,(R u79 Z2426 79),Z3701⟩,⟨Z899,Z1798,Z2645,Z4000⟩⟩,⟨⟨⟨Z151,Z4153,Z151,Z151⟩,(R u21 Z1077 21),(R u101 Z1996 101),(R u121 Z3028 121)⟩,⟨Z462,Z1288,Z2276,Z3328⟩,⟨(R u14 Z688 14),(R u27 Z1571 27),(R Z2483 u108 108),Z3854⟩,⟨Z932,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2699 u120 120),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,(R u101 Z1889 101),Z2806⟩,⟨Z181,(R u21 Z1133 21),Z2044,(R u121 Z3143 121)⟩,⟨(R u27 Z522 27),(R u27 Z1358 27),(R u106 Z2366 106),Z3496⟩,⟨(R u14 Z788 14),(R u101 (R u65 Z1704 65) 101),Z2570,Z3917⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4105,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1026,(R u37 Z1913 37),(R u56 Z2863 56)⟩,⟨(R u79 Z334 79),(R u85 Z1171 85),(R u121 (R u106 Z2096 106) 121),Z3227⟩,⟨(R (R Z587 u44 44) u140 140),(R u21 Z1456 21),Z2411,Z3642⟩,⟨(R u21 (R u1 Z842 1) 21),Z1770,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3981⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4135,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),(R u121 Z2936 121)⟩,⟨(R u1 Z417 1),(R (R Z1230 u96 96) u120 120),Z2188,Z3296⟩,⟨Z618,(R u32 (R u14 Z1512 14) 32),Z2435,Z3754⟩,⟨Z904,Z1808,Z2677,Z4006⟩⟩,⟨⟨⟨Z158,Z4161,Z158,Z158⟩,(R u21 Z1083 21),(R u101 Z2000 101),Z3052⟩,⟨Z473,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3359⟩,⟨(R (R u14 Z694 14) u142 142),(R u32 Z1609 32),(R Z2487 u108 108),Z3870⟩,⟨(R u27 Z941 27),Z1847,(R u37 (R u21 Z2719 21) 37),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4040,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u27 Z954 27),Z1860,(R u101 (R u85 Z2746 85) 101)⟩,⟨Z163,(R u85 Z1105 85),(R u56 Z2019 56),(R Z3100 u122 122)⟩,⟨(R u106 Z495 106),Z1322,(R u101 Z2316 101),Z3412⟩,⟨(R u79 Z754 79),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2537,Z3900⟩⟩,⟨⟨⟨Z35,Z4089,Z35,Z35⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1895 101),(R u56 Z2815 56)⟩,⟨Z186,(R u21 Z1144 21),Z2055,(R u126 Z3198 126)⟩,⟨Z542,Z1434,Z2383,Z3519⟩,⟨(R u32 Z794 32),(R Z1734 u42 42),Z2586,Z3926⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4111,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1031,(R u101 Z1935 101),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R u79 Z346 79),(R u56 (R u32 Z1191 32) 56),(R u106 Z2150 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z594,(R u85 Z1475 85),Z2416,Z3661⟩,⟨(R u85 (R u65 Z873 65) 85),Z1782,Z2636,Z3990⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1065 85),(R u37 Z1974 37),(R u121 Z2941 121)⟩,⟨(R u65 Z443 65),(R u57 Z1245 57),Z2214,Z3319⟩,⟨(R u14 Z672 14),Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3810⟩,⟨Z922,Z1813,Z2688,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4044,(R u1 Z16 1),(R u1 Z16 1)⟩,Z969,(R Z1868 u108 108),(R u56 Z2769 56)⟩,⟨Z174,(R u85 Z1109 85),Z2026,Z3105⟩,⟨(R u106 Z505 106),Z1331,Z2325,Z3425⟩,⟨(R u79 Z771 79),(R u37 (R u1 Z1666 1) 37),Z2560,Z3906⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4093,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1017,(R u101 (R Z1904 u69 69) 101),Z2850⟩,⟨(R Z270 u5 5),(R u85 Z1158 85),(R Z2062 u120 120),(R u126 (R Z3205 u122 122) 126)⟩,⟨(R u79 Z551 79),(R (R Z1441 u91 91) u96 96),Z2390,Z3525⟩,⟨(R u79 Z808 79),(R u106 Z1752 106),(R Z2592 u122 122),Z3931⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4126,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1036,(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨Z400,(R u56 (R u32 Z1197 32) 56),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3259⟩,⟨Z605,(R u85 Z1490 85),(R u79 Z2421 79),Z3670⟩,⟨Z896,Z1791,Z2642,Z3997⟩⟩,⟨⟨⟨Z147,Z4148,Z147,Z147⟩,(R u85 Z1073 85),(R u101 Z1987 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z455,(R u121 Z1271 121),(R Z2220 u108 108),Z3325⟩,⟨(R u14 Z684 14),(R u32 (R u27 Z1560 27) 32),Z2471,Z3822⟩,⟨Z927,Z1822,(R Z2695 u120 120),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4079,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z984 u91 91),(R u37 Z1879 37),Z2798⟩,⟨Z178,Z1129,(R u56 Z2031 56),(R u126 (R u121 Z3132 121) 126)⟩,⟨Z516,(R Z1339 u122 122),(R u106 Z2356 106),Z3489⟩,⟨(R u79 Z775 79),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3912⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4101,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1022,(R u37 Z1908 37),(R Z2855 u120 120)⟩,⟨(R (R Z322 u5 5) u15 15),(R u85 Z1168 85),(R u57 Z2080 57),(R u126 (R Z3210 u122 122) 126)⟩,⟨Z567,Z1447,(R Z2406 u15 15),Z3635⟩,⟨(R (R Z829 u78 78) u96 96),(R u106 Z1758 106),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3935⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4132,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1040,Z1958,(R u57 Z2928 57)⟩,⟨Z404,(R u56 (R u32 Z1202 32) 56),Z2170,Z3263⟩,⟨(R Z615 u108 108),(R u32 Z1501 32),(R u79 Z2427 79),Z3703⟩,⟨Z900,Z1799,Z2646,Z4002⟩⟩,⟨⟨⟨Z155,Z4156,Z155,Z155⟩,(R u21 Z1078 21),(R u101 Z1997 101),(R u121 Z3036 121)⟩,⟨(R u14 Z465 14),Z1305,(R u37 Z2278 37),Z3351⟩,⟨(R u14 Z690 14),(R u79 Z1595 79),(R Z2484 u108 108),Z3865⟩,⟨Z933,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2700,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4085,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,(R u101 Z1890 101),(R u56 Z2811 56)⟩,⟨Z182,(R u21 Z1140 21),Z2046,(R u121 Z3144 121)⟩,⟨(R u27 Z528 27),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u126 (R u106 Z2367 106) 126),Z3500⟩,⟨(R u32 (R u14 Z789 14) 32),Z1712,Z2577,Z3920⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4106,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1027,(R Z1931 u166 166),(R u56 Z2869 56)⟩,⟨(R u79 Z335 79),Z1180,(R u121 (R u106 Z2100 106) 121),Z3231⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1458 21),(R u79 Z2412 79),Z3644⟩,⟨(R u21 (R u1 Z847 1) 21),Z1771,Z2623,Z3982⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4136,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R u121 Z2937 121)⟩,⟨(R u65 Z434 65),(R (R Z1232 u96 96) u120 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u126 Z3302 126)⟩,⟨(R u79 Z656 79),(R u32 (R u14 Z1514 14) 32),Z2437,Z3755⟩,⟨Z906,Z1809,Z2681,Z4007⟩⟩,⟨⟨⟨Z159,Z4166,Z159,Z159⟩,(R u21 Z1085 21),Z2009,Z3085⟩,⟨(R u14 Z476 14),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3372⟩,⟨(R (R u14 Z695 14) u142 142),(R u32 Z1614 32),Z2488,Z3872⟩,⟨Z943,Z1848,(R u37 (R u21 Z2720 21) 37),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4041,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u27 Z956 27),(R Z1865 u108 108),Z2753⟩,⟨Z164,(R u85 Z1106 85),Z2022,(R (R Z3101 u108 108) u122 122)⟩,⟨Z499,Z1325,(R u101 Z2317 101),Z3417⟩,⟨(R u79 Z756 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2541,Z3901⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4090,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1896 101),Z2824⟩,⟨Z187,(R Z1154 u151 151),(R Z2058 u120 120),(R u126 Z3199 126)⟩,⟨(R u79 Z543 79),Z1435,Z2385,Z3521⟩,⟨Z795,(R Z1737 u42 42),(R Z2588 u122 122),Z3927⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4113,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1032,(R u101 Z1936 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R Z349 u69 69),(R u32 Z1193 32),(R u106 Z2152 106),Z3245⟩,⟨Z596,(R u85 Z1481 85),(R u79 Z2417 79),Z3663⟩,⟨(R u85 (R u65 Z875 65) 85),Z1785,Z2639,Z3991⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R Z1983 u167 167),(R u121 Z2942 121)⟩,⟨(R u65 Z446 65),(R u57 (R u27 Z1248 27) 57),(R Z2217 u108 108),Z3321⟩,⟨(R u14 Z674 14),(R u32 (R u27 Z1554 27) 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3816⟩,⟨Z923,Z1814,Z2689,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4045,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,(R Z1869 u108 108),(R Z2778 u62 62)⟩,⟨Z175,(R u85 Z1110 85),(R u56 Z2028 56),(R u57 Z3117 57)⟩,⟨(R Z506 u78 78),(R Z1336 u122 122),Z2329,Z3427⟩,⟨(R u79 Z772 79),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3908⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4094,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1018,Z1905,Z2851⟩,⟨Z285,(R u85 Z1159 85),(R Z2063 u120 120),(R u126 (R Z3206 u122 122) 126)⟩,⟨(R u79 Z556 79),(R (R Z1442 u91 91) u96 96),Z2394,Z3613⟩,⟨(R u79 Z810 79),(R u106 Z1753 106),(R Z2593 u122 122),Z3932⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4127,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1037,(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨Z401,(R u32 Z1199 32),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3260⟩,⟨Z612,(R u85 Z1493 85),(R u79 Z2424 79),Z3689⟩,⟨Z897,Z1796,Z2643,Z3998⟩⟩,⟨⟨⟨Z149,Z4149,Z149,Z149⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),(R u121 Z3026 121)⟩,⟨Z459,(R u121 Z1280 121),(R Z2221 u108 108),Z3326⟩,⟨(R u14 Z685 14),(R u32 Z1562 32),Z2475,Z3823⟩,⟨Z929,Z1825,(R Z2696 u120 120),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4080,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,(R u37 Z1882 37),(R u126 Z2799 126)⟩,⟨Z179,(R u21 Z1130 21),Z2033,(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u27 Z520 27),(R Z1340 u122 122),(R u126 Z2358 126),Z3491⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3913⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4102,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1023,(R u37 Z1910 37),(R Z2856 u120 120)⟩,⟨(R u79 Z331 79),(R u85 Z1169 85),(R Z2086 u42 42),Z3211⟩,⟨Z576,(R u21 Z1449 21),(R Z2408 u15 15),Z3639⟩,⟨Z830,Z1761,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3937⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4133,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1041,(R u37 Z1959 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z405,Z1214,Z2181,(R u126 Z3291 126)⟩,⟨(R Z616 u108 108),(R u32 (R u14 Z1503 14) 32),(R u79 Z2428 79),Z3752⟩,⟨Z901,Z1800,Z2675,Z4003⟩⟩,⟨⟨⟨Z156,Z4157,Z156,Z156⟩,(R u21 Z1080 21),(R u101 Z1998 101),(R u121 Z3037 121)⟩,⟨(R u14 Z470 14),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3352⟩,⟨(R (R u14 Z692 14) u142 142),(R u79 Z1599 79),Z2485,Z3866⟩,⟨Z934,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u37 (R u21 Z2710 21) 37),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4086,(R u65 Z31 65),(R u65 Z31 65)⟩,Z992,(R u101 Z1891 101),(R u56 Z2812 56)⟩,⟨Z183,(R u21 Z1141 21),Z2048,(R u126 Z3186 126)⟩,⟨(R u27 Z532 27),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u126 Z2369 126),Z3501⟩,⟨(R u14 Z790 14),Z1724,Z2579,Z3921⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4107,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1028,(R u101 Z1932 101),(R u56 Z2875 56)⟩,⟨(R u79 Z343 79),Z1182,(R u121 Z2102 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1461 21),Z2413,Z3645⟩,⟨(R u21 (R u1 Z849 1) 21),Z1773,Z2626,Z3983⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4138,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1061 85),(R u37 Z1970 37),(R u121 Z2938 121)⟩,⟨(R u65 Z437 65),Z1235,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3315 u96 96) u120 120)⟩,⟨(R u79 Z657 79),(R u126 Z1533 126),Z2444,Z3756⟩,⟨Z908,Z1810,Z2682,Z4008⟩⟩,⟨⟨Z160,(R u21 Z1086 21),Z2011,Z3087⟩,⟨(R Z483 u42 42),Z1315,(R u101 Z2304 101),Z3378⟩,⟨(R (R u14 Z697 14) u142 142),(R u32 Z1620 32),(R u57 Z2490 57),Z3895⟩,⟨(R u27 Z944 27),Z1851,(R u101 (R u85 Z2736 85) 101),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4042,(R u1 Z9 1),(R u1 Z9 1)⟩,Z959,(R Z1866 u108 108),(R u56 Z2765 56)⟩,⟨Z172,(R u85 Z1107 85),(R u56 Z2023 56),(R (R Z3102 u108 108) u122 122)⟩,⟨(R u106 Z500 106),Z1326,(R u101 Z2320 101),Z3418⟩,⟨(R u79 Z759 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2548,Z3904⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4091,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1898 101),Z2832⟩,⟨Z190,(R u85 Z1156 85),(R Z2060 u120 120),(R u126 Z3200 126)⟩,⟨(R u79 Z545 79),Z1436,Z2387,Z3522⟩,⟨(R u32 Z796 32),(R u106 Z1749 106),(R Z2589 u122 122),Z3928⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4124,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1033,(R u101 Z1937 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨Z371,(R u56 Z1195 56),(R u106 Z2161 106),Z3246⟩,⟨Z599,(R u85 Z1484 85),(R u79 Z2418 79),Z3665⟩,⟨Z883,Z1787,Z2640,Z3992⟩⟩,⟨⟨⟨Z139,Z4145,Z139,Z139⟩,(R u85 Z1068 85),(R u101 Z1985 101),(R u121 Z2943 121)⟩,⟨(R u65 Z449 65),(R u57 (R u27 Z1251 27) 57),(R Z2218 u108 108),Z3322⟩,⟨(R u14 Z682 14),(R u32 Z1557 32),Z2464,Z3817⟩,⟨Z924,Z1817,Z2693,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4047,(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,(R Z1870 u108 108),(R u126 Z2796 126)⟩,⟨Z176,(R u85 Z1111 85),Z2029,(R u57 Z3118 57)⟩,⟨Z512,(R Z1337 u122 122),(R u14 Z2333 14),Z3428⟩,⟨(R u79 Z773 79),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3909⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4097,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1020,(R u37 Z1906 37),Z2852⟩,⟨Z289,(R u85 Z1166 85),Z2064,(R u126 (R Z3207 u122 122) 126)⟩,⟨Z565,(R (R Z1443 u91 91) u96 96),Z2399,Z3632⟩,⟨(R u79 Z812 79),(R u106 Z1755 106),Z2594,Z3933⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4128,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1038,(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨Z402,(R u56 (R u32 Z1200 32) 56),(R (R u106 Z2168 106) u122 122),Z3261⟩,⟨(R Z613 u108 108),Z1496,Z2425,Z3690⟩,⟨Z898,Z1797,Z2644,Z3999⟩⟩,⟨⟨⟨Z150,Z4151,Z150,Z150⟩,Z1076,(R u101 Z1995 101),(R u121 Z3027 121)⟩,⟨(R u14 Z460 14),(R Z1282 u91 91),Z2222,Z3327⟩,⟨(R u14 Z687 14),(R u27 Z1566 27),(R Z2482 u108 108),Z3825⟩,⟨Z930,Z1831,(R Z2698 u120 120),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z988 u91 91),(R u37 (R Z1888 u5 5) 37),(R Z2802 u120 120)⟩,⟨Z180,(R u21 Z1131 21),Z2042,(R u126 (R u121 Z3138 121) 126)⟩,⟨Z521,(R u27 Z1353 27),(R u126 (R u106 Z2361 106) 126),Z3495⟩,⟨Z777,(R u101 (R u65 Z1703 65) 101),Z2568,Z3915⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4104,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1024,(R u37 Z1911 37),(R u56 Z2862 56)⟩,⟨Z333,(R u85 Z1170 85),(R u121 (R u106 Z2093 106) 121),Z3225⟩,⟨(R (R Z586 u28 28) u140 140),(R u21 Z1452 21),Z2409,Z3641⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3939⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4134,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1044 21),(R u37 Z1960 37),(R u121 Z2935 121)⟩,⟨(R u1 Z408 1),Z1220,Z2183,(R u126 Z3293 126)⟩,⟨(R Z617 u108 108),(R u32 Z1511 32),Z2429,Z3753⟩,⟨Z903,Z1801,Z2676,Z4004⟩⟩,⟨⟨⟨Z157,Z4160,Z157,Z157⟩,(R u21 Z1081 21),(R u101 Z1999 101),(R u121 Z3039 121)⟩,⟨(R u14 Z471 14),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3357⟩,⟨(R (R u14 Z693 14) u142 142),(R (R Z1601 u91 91) u96 96),(R Z2486 u108 108),Z3868⟩,⟨Z936,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u37 (R u21 Z2716 21) 37),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4087,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1001,(R u101 Z1892 101),(R u56 Z2813 56)⟩,⟨Z184,(R u21 Z1142 21),Z2050,(R u126 Z3187 126)⟩,⟨(R Z534 u15 15),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u126 (R u106 Z2372 106) 126),Z3505⟩,⟨(R u32 (R u14 Z791 14) 32),Z1725,Z2580,Z3922⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4108,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1029,(R u101 Z1933 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨(R u79 Z344 79),(R u32 Z1187 32),(R u121 Z2106 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u21 Z1462 21),Z2414,Z3649⟩,⟨(R u85 (R u65 Z862 65) 85),Z1774,Z2630,Z3984⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1062 85),(R u37 Z1971 37),(R u121 Z2939 121)⟩,⟨(R u65 Z440 65),(R u57 (R u27 Z1239 27) 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3317⟩,⟨(R u79 Z660 79),(R u126 Z1544 126),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3773⟩,⟨Z920,Z1811,Z2683,Z4012⟩⟩,⟨⟨Z161,(R u85 Z1103 85),Z2016,Z3096⟩,⟨Z488,Z1316,(R u101 Z2310 101),Z3380⟩,⟨(R u79 Z752 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2511,Z3898⟩,⟨(R u27 Z945 27),Z1856,(R u101 (R u85 Z2742 85) 101),Z4037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
