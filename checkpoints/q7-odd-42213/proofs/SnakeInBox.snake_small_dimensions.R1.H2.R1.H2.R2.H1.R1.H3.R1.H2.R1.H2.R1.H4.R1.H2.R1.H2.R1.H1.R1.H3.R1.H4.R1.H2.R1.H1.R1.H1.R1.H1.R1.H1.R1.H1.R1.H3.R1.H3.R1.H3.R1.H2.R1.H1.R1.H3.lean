import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2651097 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 13429788191944442740780) (lf 141838207991812) (lf 141838207991812)) (node (lf 96218610196615) (lf 1139548160517701820) (lf 96218610196615) (lf 96218610196615)) (node (lf 1423205656064114732) (lf 3539285) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 117112082825364) (lf 138550545711156) (lf 117112082825364) (lf 117112082825364))) (node (node (lf 2751537159) (lf 62129856716849) (lf 2751537159) (lf 2751537159)) (node (lf 4094009381) (lf 3350935) (lf 4094009381) (lf 4094009381)) (node (lf 15369609413) (lf 3457381) (lf 15369609413) (lf 15369609413)) (lf 139103053717709)) (node (node (lf 117110136283269) (lf 2023651) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686383) (lf 3162411) (lf 16174686383) (lf 16174686383)) (node (lf 1695949) (lf 3539315) (lf 1695949) (lf 1695949)) (lf 1603340847750348836)) (node (node (lf 55528088969221) (lf 2056315) (lf 55528088969221) (lf 55528088969221)) (node (lf 846776247694688404) (lf 3350935) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728595) (lf 3473791) (lf 1728595) (lf 1728595)) (lf 16175145189))) (node (node (node (lf 2483200005) (lf 1135037413527748780) (lf 2483200005) (lf 2483200005)) (node (lf 1333088032240467976) (lf 210014908956734) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 2072765) (lf 3490135) (lf 2072765) (lf 2072765)) (node (lf 1540282755446358038) (lf 131955623329876) (lf 1540282755446358038) (lf 1540282755446358038))) (node (node (lf 1543675923) (lf 1657386792527724592) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 3375385) (lf 12684992677) (lf 12684992677)) (node (lf 1026937276964839556) (lf 3457383) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 778331)) (node (node (lf 712727) (lf 2056403) (lf 712727) (lf 712727)) (node (lf 434227) (lf 3375413) (lf 434227) (lf 434227)) (node (lf 15906513101) (lf 3219847) (lf 15906513101) (lf 15906513101)) (lf 1062977070778040484)) (node (node (lf 99517145063557) (lf 1007707) (lf 99517145063557) (lf 99517145063557)) (node (lf 170427658059798) (lf 3211591) (lf 170427658059798) (lf 170427658059798)) (node (lf 5839151123) (lf 1474612) (lf 5839151123) (lf 5839151123)) (lf 15638241449))) (node (node (node (lf 13221798021) (lf 7584211023) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034123400) (lf 17249050865) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 516143) (lf 3408225) (lf 516143) (lf 516143)) (node (lf 1108003719927611542) (lf 131955757547606) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 3556941829) (lf 1007715) (lf 3556941829) (lf 3556941829)) (node (lf 4228259887) (lf 3490073) (lf 4228259887) (lf 4228259887)) (node (lf 1468229558850871302) (lf 3309933) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 193520355475536)) (node (node (lf 153933104447496) (lf 1728691) (lf 153933104447496) (lf 153933104447496)) (node (lf 12148170899) (lf 3506485) (lf 12148170899) (lf 12148170899)) (node (lf 1695823) (lf 3441021) (lf 1695823) (lf 1695823)) (lf 1612345298024710182)) (node (node (lf 1026915284316102788) (lf 16980598971) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1515701) (lf 3195211) (lf 1515701) (lf 1515701)) (node (lf 1744981) (lf 1884262) (lf 1744981) (lf 1744981)) (lf 1941613))) (node (node (node (lf 4764917767) (lf 131957436039342) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 3227907) (lf 1417261) (lf 1417261)) (node (lf 55531042086981) (lf 3539297) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820749) (lf 138553766936676) (lf 6241820749) (lf 6241820749))) (node (node (lf 12147925139) (lf 811059) (lf 12147925139) (lf 12147925139)) (node (lf 62125695688745) (lf 3408169) (lf 62125695688745) (lf 62125695688745)) (node (lf 127557309087940) (lf 3457393) (lf 127557309087940) (lf 127557309087940)) (lf 6913040483)) (node (node (lf 29140078370853) (lf 140753999036600) (lf 29140078370853) (lf 29140078370853)) (node (lf 1387137825643986964) (lf 3473719) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14966972615) (lf 3359103) (lf 14966972615) (lf 14966972615)) (lf 16175145191)) (node (node (lf 6912548903) (lf 14020088513050138345532) (lf 6912548903) (lf 6912548903)) (node (lf 1548349) (lf 3375445) (lf 1548349) (lf 1548349)) (node (lf 1531274456545656852) (lf 116559507521576) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 68727060930605)))) (node (node (node (node (lf 9798992004) (lf 139104396091621) (lf 9798992004) (lf 9798992004)) (node (lf 127004935774343) (lf 1153060608667254972) (lf 127004935774343) (lf 127004935774343)) (node (lf 12685107381) (lf 3359063) (lf 12685107381) (lf 12685107381)) (node (lf 120960574849172) (lf 117661971955796) (lf 120960574849172) (lf 120960574849172))) (node (node (lf 2751537157) (lf 1657386792662171728) (lf 2751537157) (lf 2751537157)) (node (lf 7315365933) (lf 3514795) (lf 7315365933) (lf 7315365933)) (node (lf 15369674949) (lf 3539301) (lf 15369674949) (lf 15369674949)) (lf 16980353237)) (node (node (lf 1237015) (lf 2023635) (lf 1237015) (lf 1237015)) (node (lf 11879686313) (lf 3244331) (lf 11879686313) (lf 11879686313)) (node (lf 14631420108) (lf 3252619) (lf 14631420108) (lf 14631420108)) (lf 130307766132933)) (node (node (lf 55528894341157) (lf 1024123) (lf 55528894341157) (lf 55528894341157)) (node (lf 846777897163456660) (lf 3178821) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5839167571) (lf 3506559) (lf 5839167571) (lf 5839167571)) (lf 16175145189))) (node (node (node (lf 4630683653) (lf 1957999) (lf 4630683653) (lf 4630683653)) (node (lf 1333091880732508168) (lf 210014103650366) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12685058221) (lf 3539287) (lf 12685058221) (lf 12685058221)) (node (lf 1540282755446259734) (lf 138552693194836) (lf 1540282755446259734) (lf 1540282755446259734))) (node (node (lf 10134659219) (lf 9445818464107210014896) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 3408153) (lf 15906218149) (lf 15906218149)) (node (lf 1630279) (lf 3506535) (lf 1630279) (lf 1630279)) (lf 778327)) (node (node (lf 5838659603) (lf 2056371) (lf 5838659603) (lf 5838659603)) (node (lf 483379) (lf 3391797) (lf 483379) (lf 483379)) (node (lf 14832738501) (lf 3375485) (lf 14832738501) (lf 14832738501)) (lf 1044961022799544484)) (node (node (lf 125906229469349) (lf 1007675) (lf 125906229469349) (lf 125906229469349)) (node (lf 170428463366166) (lf 3227975) (lf 170428463366166) (lf 170428463366166)) (node (lf 6107586579) (lf 1736788) (lf 6107586579) (lf 6107586579)) (lf 1974505))) (node (node (node (lf 1105927) (lf 7584210991) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034107016) (lf 2105585) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1548473) (lf 3440993) (lf 1548473) (lf 1548473)) (node (lf 1810525) (lf 138552827412566) (lf 1810525) (lf 1810525))) (node (node (lf 5704425477) (lf 1007699) (lf 5704425477) (lf 5704425477)) (node (lf 7449485359) (lf 3522841) (lf 7449485359) (lf 7449485359)) (node (lf 14430036103) (lf 3375473) (lf 14430036103) (lf 14430036103)) (lf 23623090268)) (node (node (lf 18790662152) (lf 2023655) (lf 18790662152) (lf 18790662152)) (node (lf 1482805) (lf 3522869) (lf 1482805) (lf 1482805)) (node (lf 5436465223) (lf 3473789) (lf 5436465223) (lf 5436465223)) (lf 1612349146650951718)) (node (node (lf 1368103) (lf 1711436586065690716) (lf 1368103) (lf 1368103)) (node (lf 12416622761) (lf 3244363) (lf 12416622761) (lf 12416622761)) (node (lf 1531274456545771588) (lf 1966192) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 68727060930661))) (node (node (node (lf 4765048839) (lf 1974385) (lf 4765048839) (lf 4765048839)) (node (lf 3288703013) (lf 3252619) (lf 3288703013) (lf 3288703013)) (node (lf 55531042021381) (lf 3375461) (lf 55531042021381) (lf 55531042021381)) (node (lf 8389369941) (lf 131956831289446) (lf 8389369941) (lf 8389369941))) (node (node (lf 117110136283283) (lf 679987) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672361) (lf 3424553) (lf 62125695672361) (lf 62125695672361)) (node (lf 1044949476048404616) (lf 3482023) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1603340847750594628)) (node (node (lf 55528357437477) (lf 17181884600) (lf 55528357437477) (lf 55528357437477)) (node (lf 1387141674136010772) (lf 3506487) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 7583965263) (lf 3383707) (lf 7583965263) (lf 7583965263)) (lf 1908967)) (node (node (lf 6912598055) (lf 1153060609606910172) (lf 6912598055) (lf 6912598055)) (node (lf 68723570860085) (lf 3391829) (lf 68723570860085) (lf 68723570860085)) (node (lf 117112149942421) (lf 117659019165736) (lf 117112149942421) (lf 117112149942421)) (lf 68726792429645)))) (node (node (node (node (lf 1409359877) (lf 1080994217999302828) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 210014909087838) (lf 1384489) (lf 1384489)) (node (lf 1548469) (lf 3408215) (lf 1548469) (lf 1548469)) (node (lf 1761367) (lf 125358553464916) (lf 1761367) (lf 1761367))) (node (node (lf 335881) (lf 1657386792662171696) (lf 335881) (lf 335881)) (node (lf 12685025453) (lf 3547567) (lf 12685025453) (lf 12685025453)) (node (lf 14295801989) (lf 3359079) (lf 14295801989) (lf 14295801989)) (lf 16980353229)) (node (node (lf 188435) (lf 2023603) (lf 188435) (lf 188435)) (node (lf 16174686381) (lf 3309867) (lf 16174686381) (lf 16174686381)) (node (lf 5436448837) (lf 3449251) (lf 5436448837) (lf 5436448837)) (lf 130307497435301)) (node (node (lf 55528894275589) (lf 8389615707) (lf 55528894275589) (lf 55528894275589)) (node (lf 170428463464486) (lf 3227973) (lf 170428463464486) (lf 170428463464486)) (node (lf 6107603027) (lf 3539327) (lf 6107603027) (lf 6107603027)) (lf 1908965))) (node (node (node (lf 11074183301) (lf 7584211047) (lf 11074183301) (lf 11074183301)) (node (lf 1333091880732491784) (lf 17249050865) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16980091061) (lf 3318163) (lf 16980091061) (lf 16980091061)) (node (lf 1108007568553951430) (lf 125358687682646) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 1220629) (lf 9445818464106941382832) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 3424537) (lf 15906349229) (lf 15906349229)) (node (lf 56630687948871) (lf 3539303) (lf 56630687948871) (lf 56630687948871)) (lf 778319)) (node (node (lf 1543675913) (lf 1859795) (lf 1543675913) (lf 1543675913)) (node (lf 417811) (lf 3424565) (lf 417811) (lf 417811)) (node (lf 15906480325) (lf 3391869) (lf 15906480325) (lf 15906480325)) (lf 1612349146651181126)) (node (node (lf 125906229436549) (lf 8255135803) (lf 125906229436549) (lf 125906229436549)) (node (lf 1396149972701069334) (lf 3342663) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 14430150867) (lf 1753174) (lf 14430150867) (lf 14430150867)) (lf 16175145129))) (node (node (node (lf 4764803079) (lf 7449927759) (lf 4764803079) (lf 4764803079)) (node (lf 163831125229612) (lf 3162371) (lf 163831125229612) (lf 163831125229612)) (node (lf 2105529) (lf 3490145) (lf 2105529) (lf 2105529)) (node (lf 6241869909) (lf 126459138850916) (lf 6241869909) (lf 6241869909))) (node (node (lf 5704687637) (lf 1007667) (lf 5704687637) (lf 5704687637)) (node (lf 7449600047) (lf 3326247) (lf 7449600047) (lf 7449600047)) (node (lf 15503777927) (lf 3408241) (lf 15503777927) (lf 15503777927)) (lf 23623090256)) (node (node (lf 18790645768) (lf 2023639) (lf 18790645768) (lf 18790645768)) (node (lf 1387141674136125476) (lf 3359031) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 7449731143) (lf 3506557) (lf 7449731143) (lf 7449731143)) (lf 8781695141208057757862)) (node (node (lf 3154452519) (lf 1711436586065690684) (lf 3154452519) (lf 3154452519)) (node (lf 1515689) (lf 3293515) (lf 1515689) (lf 1515689)) (node (lf 1531274456545771540) (lf 2064508) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 62129722662957))) (node (node (node (lf 13355786375) (lf 62129856946257) (lf 13355786375) (lf 13355786375)) (node (lf 4094042157) (lf 3293443) (lf 4094042157) (lf 4094042157)) (node (lf 1459212463857246212) (lf 3391845) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8389369933) (lf 138553901154406) (lf 8389369933) (lf 8389369933))) (node (node (lf 12147925125) (lf 1666398938913718322) (lf 12147925125) (lf 12147925125)) (node (lf 7583703081) (lf 3457321) (lf 7583703081) (lf 7583703081)) (node (lf 127557309071496) (lf 3539313) (lf 127557309071496) (lf 127557309071496)) (lf 1603340847750594596)) (node (node (lf 29139809902597) (lf 16510681272) (lf 29139809902597) (lf 29139809902597)) (node (lf 846777897163571364) (lf 3522871) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 7583965261) (lf 3408255) (lf 7583965261) (lf 7583965261)) (lf 15638257833)) (node (node (lf 6912532487) (lf 1153060609606910140) (lf 6912532487) (lf 6912532487)) (node (lf 68723570810925) (lf 3424597) (lf 68723570810925) (lf 68723570810925)) (node (lf 120960574963908) (lf 126455917625396) (lf 120960574963908) (lf 120960574963908)) (lf 68726792429613)))) (node (node (node (node (lf 4630585349) (lf 1135039063399170220) (lf 4630585349) (lf 4630585349)) (node (lf 1333091880732508196) (lf 210014909087806) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16980091061) (lf 3473751) (lf 16980091061) (lf 16980091061)) (node (lf 1540282755446358086) (lf 126458065109076) (lf 1540282755446358086) (lf 1540282755446358086))) (node (node (lf 11342520455) (lf 1657386792661942320) (lf 11342520455) (lf 11342520455)) (node (lf 15906250925) (lf 3383707) (lf 15906250925) (lf 15906250925)) (node (lf 125908377182341) (lf 3424615) (lf 125908377182341) (lf 125908377182341)) (lf 1826911)) (node (node (lf 188423) (lf 2056419) (lf 188423) (lf 188423)) (node (lf 16174686377) (lf 3326251) (lf 16174686377) (lf 16174686377)) (node (lf 7315497029) (lf 3187075) (lf 7315497029) (lf 7315497029)) (lf 1062977070778040516)) (node (node (lf 99517413531813) (lf 8389615675) (lf 99517413531813) (lf 99517413531813)) (node (lf 170428463464470) (lf 3293509) (lf 170428463464470) (lf 170428463464470)) (node (lf 5704933395) (lf 1376296) (lf 5704933395) (lf 5704933395)) (lf 15638241449))) (node (node (node (lf 13221666949) (lf 62129856897071) (lf 13221666949) (lf 13221666949)) (node (lf 8560118005452542083208) (lf 2105597) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 516155) (lf 3375457) (lf 516155) (lf 516155)) (node (lf 1108007568553951382) (lf 126458199326806) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 5704425491) (lf 9445818463007429755056) (lf 5704425491) (lf 5704425491)) (node (lf 3288719399) (lf 3473689) (lf 3288719399) (lf 3288719399)) (node (lf 1468220762757849094) (lf 3178861) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 6376104017)) (node (node (lf 18790662164) (lf 1859763) (lf 18790662164) (lf 18790662164)) (node (lf 12550840499) (lf 3473717) (lf 12550840499) (lf 12550840499)) (node (lf 15906611405) (lf 3416479) (lf 15906611405) (lf 15906611405)) (lf 1612349146651181094)) (node (node (lf 810742502202318980) (lf 16980599003) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12416622761) (lf 3162443) (lf 12416622761) (lf 12416622761)) (node (lf 14295916691) (lf 1867876) (lf 14295916691) (lf 14295916691)) (lf 1908905))) (node (node (node (lf 2617434119) (lf 7449927727) (lf 2617434119) (lf 2617434119)) (node (lf 12483674284) (lf 3187075) (lf 12483674284) (lf 12483674284)) (node (lf 1613893) (lf 3514795) (lf 1613893) (lf 1613893)) (node (lf 68725718605909) (lf 131956697071716) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 46732801122309) (lf 811091) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040468655) (lf 3375401) (lf 16040468655) (lf 16040468655)) (node (lf 15637995717) (lf 3441009) (lf 15637995717) (lf 15637995717)) (lf 23623073872)) (node (node (lf 1351717) (lf 17181884648) (lf 1351717) (lf 1351717)) (node (lf 1387141674136125460) (lf 3424567) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 16040730831) (lf 3539325) (lf 16040730831) (lf 16040730831)) (lf 9076870068535266164902)) (node (node (lf 2751782919) (lf 1711436586065559612) (lf 2751782919) (lf 2751782919)) (node (lf 4228358203) (lf 3342667) (lf 4228358203) (lf 4228358203)) (node (lf 1531270608053633044) (lf 98967321215016) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 68727060930637))) (node (node (node (lf 13355901063) (lf 62129856946225) (lf 13355901063) (lf 13355901063)) (node (lf 7315267629) (lf 3326211) (lf 7315267629) (lf 7315267629)) (node (lf 14295867589) (lf 3424613) (lf 14295867589) (lf 14295867589)) (node (lf 16980353243) (lf 138554572243056) (lf 16980353243) (lf 16980353243))) (node (node (lf 14295670933) (lf 2056439) (lf 14295670933) (lf 14295670933)) (node (lf 11879702697) (lf 3522857) (lf 11879702697) (lf 11879702697)) (node (lf 181425459019852) (lf 3359091) (lf 181425459019852) (lf 181425459019852)) (lf 1603336999258325028)) (node (node (lf 55528894308389) (lf 17181769912) (lf 55528894308389) (lf 55528894308389)) (node (lf 846777897163571348) (lf 3178813) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 925777) (lf 3441023) (lf 925777) (lf 925777)) (lf 15638257833)) (node (node (lf 10847144907794660253702) (lf 1153060609606779068) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1423171021246464044) (lf 3490133) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 120960574963860) (lf 131953475846196) (lf 120960574963860) (lf 120960574963860)) (lf 13429788193594314162220)))))
set_option maxRecDepth 65536 in
private def p2651097 : Prog := (q (q (q (q (q (q (q (q (w 0xc4a140c1a30501 0xab61568313868a 0x1a601e806901c5 0x6221d0c2630511) (w 0x77c09d43a382c6 0xc761a7831c8277 0xb521d2c35b0605 0xd3c1a643a786b6)) (q (w 0x6cc1398311069b 0xeae1d282a88753 0x5fa1d6c23b0311 0xec613d83af8492) (w 0xd2c1d9c35b06b1 0x1040928180876b 0x9cc1a68334824b 0xd6c17c43358446))) (q (q (w 0xd6c18743038606 0xee60da83b786b2 0xcfe153833f0479 0xc1a166c3450599) (w 0x97a1ddc3290676 0xd3c17d43bd83de 0xc5618b831485f7 0x3621dfc2630509)) (q (w 0xd1417e43c1800a 0xa8c16880d885fb 0x47c0be42a385fe 0xf0e12280de823f) (w 0x3921e2c0c3012d 0x32406c42d585aa 0xf261ad8332878f 0xc3417a43cb864a)))) (q (q (q (w 0xf3604a813f058a 0x37a1e7c25504b5 0x41c13f43d181a2 0x25415082c687a7) (w 0xf560b6817e858f 0x5fa1ebc20d0515 0xd3c16543d98346 0x5de151817687b7)) (q (w 0x962151c31705fd 0x7c414140f381e6 0xf761ad832485ff 0xa221efc2690511) (w 0xb1404a43e1846a 0xd661e48358858b 0x77e0ef80830121 0x30e06180670125))) (q (q (w 0x7b60f680c70121 0xd42166c2cd06a1 0xb3413b43c9868a 0xf8e09181ca859b) (w 0xb5a0c3c1ab030d 0xa6216bc35f068a 0x416183e58686 0x72c055820687cf)) (q (w 0xd1415d4207838e 0xbca1f4c087066e 0xf9609f800107ca 0xb521f5c0c901a9) (w 0x8e407242a7854e 0x39606480e485ab 0xc2214fc2a1053d 0xc2616d82a1862e))))) (q (q (q (q (w 0x9ca1e8c03907a1 0x94c12b43ed84c6 0xfc6078825887df 0xaca184c30901d1) (w 0x57c0da42b3854a 0xfd6129825887e7 0x21fbc2fd06a1 0x5d214cc29b0532)) (q (w 0x524104423b8476 0x14a104c22b045a 0xc4c15d422d804a 0xaee15282be8537) (w 0xf1a15fc2a505b9 0xa9416942dd806a 0xb4e1f38094854b 0x5d2161c2c30129))) (q (q (w 0x4fa189c27307ee 0x40c04b42f385e6 0xcec19c410b8216 0xb2c1a782aa8673) (w 0xa5c14a80008597 0xa5e19d82bc852b 0x14a0c3c163030d 0x68c14142bd808e)) (q (w 0xf1e06480e8869f 0xada093c1270395 0x7cc139435b86b6 0x7e407e827487cf) (w 0x36411c81bc87ef 0xfee106828487f3 0xc7a1fec34506bd 0xc0c0ba431f8792)))) (q (q (q (w 0xd1419b43038746 0x7cc0e78327044a 0x73219bc1b9041a 0x83411243c9841a) (w 0xff61fe832687ff 0xc92194c33b0651 0x7cc13a432586b6 0xc8619d832086b7)) (q (w 0x37219dc20304f9 0xa7c000424f849e 0x10060dc81ce853f 0xc0a193c345064d) (w 0x95412b430382c6 0x77e01381de868b 0x2061c0ef0185 0xb0404a4001853a))) (q (q (w 0xa76177813e812b 0x4fa160c2f1027d 0xbdc09f42ef85ea 0x8f61a0823c827f) (w 0x252158c3170561 0xd1c14e4095868e 0xb061a482c0853b 0xbaa172c34305c9)) (q (w 0xc3417342eb8686 0x6186800085cf 0xad2177c30d05dd 0x17c1fc42b585c2) (w 0x814056827e85c3 0x27c0a383cc815b 0xdf2178c1bd037e 0x9ea17ac37f041a)))))) (q (q (q (q (q (w 0xb8c08e40ad815a 0x59c0b283e484f7 0x53c055820485c7 0x91413e827f01ba) (w 0x2ac038414f847e 0x92c06e80df001a 0xa62038c28304fe 0x1e40e7424b808a)) (q (w 0xf7a17bc1b9041a 0x57409f430d8352 0x9a4142415b82b6 0xc5e110815b0352) (w 0x56c143826b058d 0x1002110c30d0442 0xacc19e430d80f2 0xbbc19882008683))) (q (q (w 0xbc023829e8403 0xce02a80530066 0xbe022802f009d 0xcc60118021053d) (w 0x4fa017c02f0066 0x6dc0da8199035a 0x39a019c02f02b6 0xb1c14f80cb008a)) (q (w 0x18402d807700ea 0x39a02dc08d0116 0x16a065c045019a 0x6ca02dc0cb0662) (w 0x47a065c1950352 0x6e41e440cd8342 0x47e023824a81cf 0xc5c110810f058d)))) (q (q (q (w 0x6861d982a882b7 0xfb207fc2df01fd 0xcbc0ff422183e6 0x27c0ff424b853a) (w 0x2c405780ea83ff 0xc5e00c81d0853b 0x2be05980af0801 0x5d40bc811905c5)) (q (w 0x5e00b83168167 0x6ea08cc1450239 0x9ac14441798372 0xaf601082bc8513) (w 0x13a004c0090111 0x9ac14343178562 0x6f4118827884d7 0xc7404f809b013a))) (q (q (w 0x4441634279869a 0x9cc02d81fd021e 0xabc1a683a7052e 0x16e13182ab0552) (w 0x6ea0fec3250111 0x7ec0a28273063e 0x1840fe81d08377 0x114023829f025e)) (q (w 0xb12030c0790372 0x9e414e80eb021e 0xaac154805b074e 0xbbc175806100a6) (w 0x14e03c82f3027e 0x6e4186815503a1 0xbb4097405b80f2 0xf74017805b03a2))))) (q (q (q (q (w 0x6e418c830f0566 0xacc15e402f80f2 0x9f2017c319005e 0x6a4179406184e2) (w 0xa9c15b40eb835a 0x314060809683f7 0x31615681b48183 0x4920fec03b0005)) (q (w 0xc54019412582da 0xee01d818084e3 0x5b409981370006 0x82c2004125824a) (w 0x5b4092818c8267 0xe2c03c8336824b 0xedc1424137870e 0xefc1ba420b8366))) (q (q (w 0x83417b832906c2 0x4940d3837106de 0x96c147829306e6 0x954078825d03b6) (w 0x6ec0128052824b 0x6cc0db80cb035a 0x6e40cd8263005e 0xe5c1c4839b073e)) (q (w 0xd541598270805f 0xea413981a906ae 0xe1c0cd826303e6 0x56c1114053873a) (w 0x7cc05c80bb02b7 0xca09bc38b026e 0xccc1b081370196 0xf7419482b3062a)))) (q (q (q (w 0x83417b832d0656 0x494017836f00a6 0x974149828f03b6 0xbe12a80f104b6) (w 0xa4c0f580f104bd 0xfc121817e8067 0x64c0cd838304ba 0xe3c129825c80a7)) (q (w 0x9cc1a583dd05ee 0x14e13181f300a6 0x2ec199836102b5 0xcdc1ee83290172) (w 0x7cc03c820d05ee 0x3c40ed80528173 0xcc1c880b9071e 0x862029c02f071a))) (q (q (w 0x53c12d40b982ae 0x14c1c9828f020e 0xbe01780f10066 0x3a200dc01b025d) (w 0xb0c000811f00fa 0x70c0564053858a 0xc3c1d2818880fb 0xa3c12d40cb8366)) (q (w 0x4de146825a824b 0x7320adc1e504b9 0x88a0c5c18b0776 0x8341fd81b386b2) (w 0x96e0b6817c8377 0xa1a138c12302f9 0x6e40de427987fa 0xa7606480d684fb))))))) (q (q (q (q (q (q (w 0xa9e06b831705a1 0x3e0be800f02fd 0x602157c28f07a5 0x2ac03742bd8246) (w 0xbbe0848282858f 0x642187c2a50645 0x63a0acc18f02b2 0x3c406f419184aa)) (q (w 0xc7e0ed83ee862f 0x7e0c6801f031d 0x7a0c7c14d0409 0x95a00fc25502da) (w 0x76c12b4205851e 0x1861018060864b 0x8aa195c3b90515 0x96a0abc22f02ae))) (q (q (w 0xb1c0e3422b8246 0xa3412c41cb8396 0xeb407441d983b2 0x86605b8218845f) (w 0xb1e03580cf01b9 0xf32198c0bf0789 0x1ba199c10f0222 0x7240e380a90022)) (q (w 0x15601280548023 0x622037c329039d 0x5b415e40a98612 0xb5e16b82868613) (w 0xa1219bc1a707f5 0xb1a1a1c2630356 0x71a081c0ef0206 0x3e417f41498292)))) (q (q (q (w 0xb1e0d1827e81f3 0x95a17fc2a50659 0x7ac1a2434783d6 0x5b40c843498526) (w 0x75412081d68323 0x6540cc813e83ab 0xa400b82d2827f 0x36406a80b101ee)) (q (w 0xa9407280e9010e 0x1e406482bf0576 0x21c04e80d48163 0x32415d82a50162) (w 0x7ec043409d80f2 0xc3403c80af016a 0x5c0148000815f 0x3640df80e90016))) (q (q (w 0xadc1ed831d074e 0x17c0dc80c90572 0xf0404e401780f2 0x8f2014c0c9054a) (w 0x408e826502ce 0x1c0a3821f03fe 0xc8c0df81bd05e2 0x22404380150052)) (q (w 0x254173832f002e 0x1e40e8805b058a 0x17c06480af0372 0x5ac11e4001861a) (w 0xb8c11e401784da 0x92c1728267023a 0x9ea04ec14705e6 0x5c11e829502ca))))) (q (q (q (q (w 0x27c000809d04da 0x6fc0de8147043e 0xc3402d80290646 0x7440448015010e) (w 0x36200ac1b900f2 0x1e4074401780ca 0x16e02483028053 0xa0a043c28d04ad)) (q (w 0xe94117409d829a 0xc3c0df40af874e 0xeac1d140b181b2 0xb540e7411d809e) (w 0x10602081fc82cb 0x88c113809f0401 0x51c0fa83cc813f 0x4c20a3c1bf037a))) (q (q (w 0x954043413185da 0xe3402f837a810f 0x5ae024811c82cf 0xf740748239039d) (w 0xb5c07241bf857e 0x74603d82170222 0x36204ec14b0139 0x75e064814b80be)) (q (w 0x56a0fdc07901c9 0x7e41e6415b84aa 0x43c051800083f3 0xf6c06481fb01aa) (w 0x6f415b83dd074e 0x6e402f82b9063a 0x22e012808a8003 0x622098c29f0261)))) (q (q (q (w 0x65c139404b8096 0x47c161418984ca 0x6b410a8284832f 0x74e03c81d283fb) (w 0x1de16180770531 0x8aa0ffc1090501 0x3ec13a42018326 0x98c1fd421584ce)) (q (w 0x87e11881ce842f 0x402113c20d07f6 0x232080c09505be 0x84028408d804a) (w 0x2600280088043 0x54e0a981550445 0x3fa0aac10f0511 0x7cc0e04095812a))) (q (q (w 0x7a4198809281ff 0x1fa081c06b0206 0x28c04a407f856a 0x9dc13980f7016a) (w 0x98c0cd83a1077e 0xca41b18226812b 0xfd2051c3070542 0xd8c04a40b583ba)) (q (w 0xe8c18282a1069a 0x20404840958356 0x3b403f813e8103 0xf841eb82110426) (w 0x26c112407f8516 0x504094813a8123 0x75405b82190172 0x9c04181df026a)))))) (q (q (q (q (q (w 0x33c03380968107 0x19e08580df01c6 0x2fc00180270101 0x37c034806701a2) (w 0xe72033c02d020a 0x2d410480730266 0x7bc14980c703da 0x15c04740818732)) (q (w 0x89c0968073028e 0x43c0dc820d0316 0x20c03f839d0222 0x9c0618081073e) (w 0x1a41e880030026 0x19c1818195020a 0xca41b180950732 0xc1c15082bf063a))) (q (q (w 0x6ac1d1830b060a 0x7bc04281710092 0xf0c14780f28027 0x15e0f7802d021a) (w 0xa3c157823f04b1 0x12418181ef0326 0x4e00981ab00ae 0x15e107807b039d)) (q (w 0xa033c1f703f1 0x40c03483d1004e 0x252009c013020a 0x4e00983810092) (w 0x4c0f7828f04bd 0x9e4200401381ea 0x1ce0f3825c80d3 0x98c1a1821d0625)))) (q (q (q (w 0xc440d8819b02c6 0x5d417c82fb0766 0x16a03fc19b02c6 0x20601a819b0356) (w 0x6da03fc1ab00fd 0x6ac0b5408382be 0x4e0098085806a 0x402047c0f50779)) (q (w 0x5204ac0f70142 0xb2408d809b87ba 0x6e400080d90162 0x26a050c0c900be) (w 0x6f4191831b0576 0x26e06481b900be 0xfc205ac28f0649 0xaa411640b783d6))) (q (q (w 0x2e60248079015e 0x2de05b837d06ee 0xe8c11c806f060d 0xbd403c80490152) (w 0x32a037c16306fa 0x79403881930092 0x1bc078810707e2 0xa3c0d580b702c6)) (q (w 0x4c05a808506ce 0x6ac05c837c80df 0x64c016805a80e3 0x1c408383d3062e) (w 0x94c122823f051e 0x16e042806f0356 0xc5c024802d0239 0x21402d8377020e))))) (q (q (q (q (w 0x1bc12280130356 0x36c07c82e08027 0x1be0f2825680b7 0x50a028c2cb00a1) (w 0x9bc060812102ae 0xcec0308247038e 0xd9411340618406 0xf741d9822680e3)) (q (w 0x1860f18060810b 0xcea054c19f04fd 0x80c11f82410022 0x352008c1e1051a) (w 0x17c00a40b580b2 0x2de12981d8802b 0x2e61ee82970029 0x306108820d0261))) (q (q (w 0x16a061c05d01b1 0x16e02f83db063a 0xc7a063c1a305dd 0x5a402540cb851e) (w 0x44403a80e48097 0x3b6024822c81b7 0xaec15280090295 0x17c04d827d0646)) (q (w 0xb1a004c0790192 0x3ce11f809b8212 0x40e13f824902f9 0x232042c0790109) (w 0x714070408d817a 0x41e01a804e81c3 0x1a203ac07500ed 0x2d2034c11100f6)))) (q (q (q (w 0x7840e5407781fa 0xa3c084809c80f7 0x73c00d81cc813b 0xb2405c82ce8037) (w 0x19c13940b58192 0x1c205cc1a9035a 0x1c616c82bf0652 0x95a085c149040d)) (q (w 0x90c124814d00fa 0x1f60bf81830762 0xd6a086c079078d 0xa941a980d5046a) (w 0x7cc13e83230642 0x4760dc80b081ab 0x47201dc16f0075 0x7ac043411d80be))) (q (q (w 0x3ac13483fa810f 0x48617482eb0582 0x1e40518071045d 0xafc19381648147) (w 0x8b40af80c48253 0xd5c0df834a818b 0x22e05e808a825b 0x4c614981e104ad)) (q (w 0xa1c1b2812906bd 0x6e090801a8253 0x6ea090c3dd0766 0x4ac0e6413382be) (w 0x4ae0b08237031a 0xa09ac3cb0445 0xf5400f81910056 0x2c2007c16d001e)))))))) (q (q (q (q (q (q (q (w 0x49c001401f846e 0xac03680028057 0xe401e80028057 0xde4009837a8073) (w 0x37c0688002807b 0x182001c0e300da 0x32400a40618522 0x6ac106820a802b)) (q (w 0x1c00280b080db 0x41f58089016a 0x17c0dc80c900f2 0x8c1948014800b) (w 0x4074808905b2 0x6ac051400780be 0x62408c40158092 0x51416283cd05ce))) (q (q (w 0x2d608283688147 0xb7416882b100a9 0x4c01a806102ce 0x1e03c800681a3) (w 0x12416d82b10459 0xf8c006807a81c7 0x360f58123057a 0x12406480e30051)) (q (w 0x90c006831f072a 0x34c14983470482 0x401280888053 0xe3a012c07900be) (w 0x1ee18f825704aa 0xe3c05b811301a1 0x4c01e838d0142 0xf60438171006a)))) (q (q (q (w 0x32c0248007070d 0xde41c183850192 0x2dc0798346816f 0xf60438293007a) (w 0x440308113026d 0xdaa008c0d3007a 0x9541b6403d8102 0x90c0068375007a)) (q (w 0x3606981310482 0x3201ec03d06d9 0xf41ba400d8022 0xdc2008c3490022) (w 0xa4c18f8029004a 0x9403d402986ce 0xd14014837b071a 0x3400881eb0526))) (q (q (w 0xda2006c293011e 0xdcc006c00d0066 0x56c08a806e8023 0x324003402984aa) (w 0xce0d183d4800f 0x302017c02f06d1 0x61c1a183a30032 0xc3c07f40198356)) (q (w 0x6201ec05f0296 0xbf402581730016 0xd2c1a883a50766 0x6ac03f81630336) (w 0x382005c19b0442 0x50a00cc25102f6 0x5da030c19f034a 0x52a00fc065003e))))) (q (q (q (q (w 0x45412e405180a2 0x1ee18f81db04a6 0x8e018802300a1 0x28a028c2ad0105) (w 0x5e410a815300ca 0x39c13e80690376 0xc9c18e820d03e6 0xfdc1b0833906be)) (q (w 0x85c1ae834d04c6 0x9c406680ac80d3 0xd2c0ae812080ff 0x8340f983e7066a) (w 0x6a040c2630372 0x2040ce81af026a 0x98c0dc821703fa 0x66c036401b83e6))) (q (q (w 0x83400d406d84c6 0x20607883688037 0x6e00d83b50441 0x19608d80650161) (w 0x21e0fa80910379 0xda201fc03f06d1 0x37c1b4408f81ba 0x28e07783688123)) (q (w 0xda2056c0cf06d1 0x93c1b4406b80d6 0x2de0a783688163 0xda2020c04106d1) (w 0xac1b4403b8076 0xe601c83688057 0xda2001c00306d1 0x1ec1c340198032)))) (q (q (q (w 0x8602380208183 0x32407480db032d 0x5d411b81ce8197 0xc601880c2819b) (w 0x164072810f0195 0x4c1c7405d80ba 0x93415e40c38182 0x4f400e80410056)) (q (w 0x35200ec03b0272 0xdd2015c0fd00c6 0xca410f40138026 0x1e40fd82d90252) (w 0x1060d0804e8077 0x57c114834100a9 0xcdc095404f817a 0x23202ac20d0466))) (q (q (w 0x16e02f805b0572 0xa1a031c05d05b9 0xd4153408d8366 0x24e0498366817b) (w 0xd9a035c06b06cd 0x3dc135407380e6 0x2e00580128197 0xd9a01bc03700c9)) (q (w 0x79c1b34065817e 0x33e0f78366817f 0xd9a068c0f506cd 0x9c1b340a38146) (w 0x34e068825c804f 0x2a613781090151 0xcfa069c0cf01a5 0x1561ee83b300aa)))))) (q (q (q (q (q (w 0x29e05380ab0125 0xe05a80390005 0x40201cc0c900ed 0x25406c40778196) (w 0x46c00f409581ae 0x41c00b811e803f 0xd406482b3054a 0x1be12a806e802f)) (q (w 0xe52020c04107f5 0x440c9804100b6 0x70c0a181590086 0x3441a280a904c2) (w 0xa3c063809b013a 0xf540d3802d024a 0x64c0b6800f04b6 0x1ba007c25500f6))) (q (q (w 0x3e40024041851e 0x1606083850012 0xa0c0f8804f0021 0x2614780350212) (w 0x161478193000a 0xf3a021c20d0119 0xa3c020800501a2 0xfa41ff4005801e)) (q (w 0xec19980bb00b2 0xe5a007c20d00f2 0xdba012c39b004a 0xf2020c0c9023a) (w 0x1041ce83950192 0x45c03d8201004a 0x64c1ea802d04b6 0x954069800d000a)))) (q (q (q (w 0xe7c0cd8388804b 0xe740cd8386807b 0x674033800e8083 0x83401d8111021e) (w 0xe2c01a8094801f 0xe40188052809f 0xb240868045009e 0x1e4064808500e2)) (q (w 0x83401d8111021e 0xce4050809e8073 0x13c0cc8035059e 0x6bc0d6800f0716) (w 0xec08880390352 0x1ec020820d0192 0x4441528094801f 0x3240da832b0632))) (q (q (w 0x8341c5803502be 0xe1201cc07b0082 0xe40cd807300d2 0x34403d8041007a) (w 0x21c02b80768073 0xcb419e8365017a 0xdc00b811f0646 0x3ac03983990372)) (q (w 0x104106838b0332 0x10a00bc0c900f6 0xe1401581f30666 0x98c0cd819d02b6) (w 0x6a40d781ad002e 0x10400780d10072 0x9412a807b007a 0x97a002c00d000a))))) (q (q (q (q (w 0xa72007c0d1019e 0x3f41614017859a 0x8ec0a5402581f6 0x52a015c3db05f6) (w 0xe617b803785fe 0xa9415f807900c5 0xce0168032807b 0x1e4180832d0199)) (q (w 0x954069403d807a 0x6e00d83848083 0x6e411080550695 0x10e064836f04c6) (w 0xc32022c07b06e1 0xe41b74037806e 0xcc02281e50192 0xce12a82050022))) (q (q (w 0xa8c03081510165 0xaac16880090042 0xe54015814b003e 0x26064807b070e) (w 0x83401b803d0709 0x2600880090192 0x1c03c804d0111 0xe141c3805f0002)) (q (w 0x7940198009006a 0xdd412a807b040a 0x2e2000c041000a 0x17408f8071025a) (w 0x1e406480d90062 0x94106803b021e 0x1e13181d1002e 0x74c0fe8047025d)))) (q (q (q (w 0xe9c1ee83b3021a 0x9417580070592 0x98c00b81d1041a 0x1e0088045030a) (w 0x1ec184804306e1 0xa400d400984aa 0xb401a8009070e 0x1ec0028185000e)) (q (w 0x600080410022 0x2bc025815500e9 0x1fa002c3a50766 0xa3c12b823f0486) (w 0x1e03d839d0346 0x26007828f06e9 0x8c04c80050591 0xb40d580c903ae))) (q (q (w 0x1f40248395031e 0xa3c0f2834f0206 0xe7400381090346 0x54000836d00f6) (w 0x16000836d0012 0x1e03d80150185 0x4c00480050716 0x16008800106da)) (q (w 0xfca000c00106d9 0x6ac1a18363062a 0x40028045041a 0x25a000c00d0022) (w 0x640c1400580ca 0xfc08483d903fe 0xfc1d780010346 0x602004c0010346))))))) (q (q (q (q (w 0x74085824d007e 0x34000812303ca 0x2c40e440098012 0x1ac04980a5014e) (w 0x2b404980050002 0x2d4001808f004e 0x405180bf00d6 0x1602880ec8007)) (q (w 0x36041829b0115 0xe0a007c01306d9 0x24060815b002a 0x2600080030102) (w 0x56a009c0010169 0x4004800f0102 0x540cd800c802b 0x12006c00900f2))) (q (q (w 0x56c007838f0336 0x2403d800d0102 0xe00880030002 0x202002c0010121) (w 0x401f40098002 0x3e00080b6801b 0x12000c001005d 0x16122800d0026)) (q (w 0x2006c04106d9 0x34a000c00d0006 0x12406280d1000a 0x1600880010356) (w 0x3c1028007019d 0xdd40848009051e 0x4410d8001030a 0xe52003c003000a)))) (w 0xe001838500da 0x6ac0058133070d 0x1ec00181f304c6 0x40088005000e))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2651097 : (runProg 5 (evenMask 217) (s2651097,get4 s2651097 0) p2651097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h27 h28 h32 h44 h52 h58 h59 h63 h64 h78 h80 h91 h96 h100 h108 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u78 Z806 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 Z815 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z817 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z819 78) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u8 := (R (R (R Z3897 u15 15) u72 72) u79 79)
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u124 := (R (R (R Z3978 u15 15) u60 60) u79 79)
  have good : Claims4 f s2651097 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z2778 u53 53),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z968,(R Z3209 u122 122),Z968,Z968⟩,⟨(R (R Z1524 u14 14) u32 32),Z3715,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R (R Z2167 u108 108) u122 122),Z4048,(R (R Z2167 u108 108) u122 122),(R (R Z2167 u108 108) u122 122)⟩⟩,⟨⟨(R u12 Z149 12),Z2869,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u21 Z1081 21),Z3328,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u100 Z1750 100),Z3780,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2372⟩,⟨⟨Z505,(R u121 Z2936 121),Z505,Z505⟩,⟨(R u96 Z1217 96),Z3517,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u101 Z1889 101),Z3841,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z899,Z3105,Z899,Z899⟩,⟨(R Z1339 u122 122),Z3613,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2064,Z3884,Z2064,Z2064⟩,(R u124 Z2684 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2804 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z3722,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R (R Z2193 u44 44) u59 59),Z4120,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z2885 u52 52) u64 64),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1107 85),Z3432,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R Z1763 u97 97),Z3789,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨(R u27 (R u12 Z522 12) 27),(R u121 Z2940 121),(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3563,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u101 Z1934 101),Z3868,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R Z2589 u122 122)⟩,⟨⟨Z923,(R u63 (R u57 Z3117 57) 63),Z923,Z923⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z3644,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R u57 Z2080 57),(R (R Z3964 u15 15) u79 79),(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z2814 63),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1040,(R u96 Z3305 96),Z1040,Z1040⟩,⟨(R u63 (R u27 Z1571 27) 63),Z3759,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R Z2220 u108 108),Z4129,(R Z2220 u108 108),(R Z2220 u108 108)⟩⟩,⟨⟨(R u12 Z473 12),(R u57 Z2923 57),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u21 Z1131 21),Z3437,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R (R Z1788 u33 33) u36 36),Z3816,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u121 Z2944 121),(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u121 Z1271 121),Z3569,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1958,Z3876,Z1958,Z1958⟩,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z932 u81 81),(R u121 Z3138 121),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z3663,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2117,(R (R Z3974 u15 15) u79 79),Z2117,Z2117⟩,Z2753⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z2856 u117 117) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1076,Z3321,Z1076,Z1076⟩,⟨Z1729,Z3764,Z1729,Z1729⟩,⟨(R u48 Z2340 48),Z4146,(R u48 Z2340 48),(R u48 Z2340 48)⟩⟩,⟨⟨(R u78 Z491 78),(R u57 Z2927 57),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1189,Z3509,Z1189,Z1189⟩,⟨(R (R u100 Z1865 100) u108 108),Z3829,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,(R u57 Z2490 57)⟩,⟨⟨Z894,(R u124 (R Z3100 u122 122) 124),Z894,Z894⟩,⟨(R (R Z1312 u28 28) u58 58),Z3577,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u101 Z1995 101),Z3880,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u124 Z2678 124)⟩,⟨⟨(R u27 Z945 27),(R Z3183 u58 58),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1500,Z3707,Z1500,Z1500⟩,⟨(R (R Z2143 u44 44) u58 58),Z4023,(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩,Z2768⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2790,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z972,(R Z3210 u122 122),Z972,Z972⟩,⟨(R u96 Z1527 96),Z3716,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2169 u108 108) u122 122),Z4114,(R (R Z2169 u108 108) u122 122),(R (R Z2169 u108 108) u122 122)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z2880 u52 52) u64 64),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u21 Z1085 21),Z3337,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u100 Z1752 100),Z3783,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u78 Z2374 78)⟩,⟨⟨Z512,(R u121 Z2937 121),Z512,Z512⟩,⟨(R u96 Z1219 96),Z3521,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3854,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,Z2579⟩,⟨⟨Z901,(R u63 (R u57 Z3106 57) 63),Z901,Z901⟩,⟨(R Z1340 u122 122),Z3632,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u57 Z2067 57),Z3885,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2806,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨(R u78 Z1543 78),Z3724,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2195 u44 44) u59 59),Z4122,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),Z2907,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1109 85),Z3433,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1765,Z3791,Z1765,Z1765⟩,(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨(R u27 Z528 27),(R u121 Z2941 121),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3564,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u101 Z1936 101),Z3873,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z2591 u122 122)⟩,⟨⟨Z924,(R u63 (R u57 Z3118 57) 63),Z924,Z924⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z3645,(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨(R u57 Z2083 57),(R (R Z3970 u15 15) u79 79),(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u124 (R u100 Z2690 100) 124)⟩⟩,⟨⟨⟨Z88,(R u63 Z2815 63),Z88,Z88⟩,⟨Z1041,(R u124 (R u96 Z3308 96) 124),Z1041,Z1041⟩,⟨(R u96 (R u80 Z1644 80) 96),Z3760,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2329,Z4131,Z2329,Z2329⟩⟩,⟨⟨(R u12 Z474 12),(R u57 Z2924 57),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u21 Z1133 21),Z3439,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u100 Z1800 100),Z3826,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u124 (R u121 Z3027 121) 124),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1288,Z3570,Z1288,Z1288⟩,⟨(R u37 Z1959 37),Z3877,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z936,(R (R Z3179 u58 58) u64 64),Z936,Z936⟩,⟨(R u124 Z1435 124),Z3665,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2138 u44 44) u58 58),(R (R Z3977 u15 15) u79 79),(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩,Z2764⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2859,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1077 21),Z3322,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1732,Z3775,Z1732,Z1732⟩,⟨(R u48 Z2341 48),Z4150,(R u48 Z2341 48),(R u48 Z2341 48)⟩⟩,⟨⟨Z495,(R u57 Z2928 57),Z495,Z495⟩,⟨Z1195,Z3510,Z1195,Z1195⟩,⟨(R u100 Z1867 100),Z3830,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z896,(R u124 (R (R Z3101 u108 108) u122 122) 124),Z896,Z896⟩,⟨(R (R Z1314 u28 28) u58 58),Z3578,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u48 Z2019 48),Z3881,(R u48 Z2019 48),(R u48 Z2019 48)⟩,(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨(R u27 Z954 27),(R Z3205 u122 122),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1507,Z3708,Z1507,Z1507⟩,⟨Z2152,Z4024,Z2152,Z2152⟩,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z2802 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z989,Z989⟩,⟨(R u96 (R u78 Z1538 78) 96),Z3718,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2170,Z4116,Z2170,Z2170⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),(R (R Z2881 u52 52) u64 64),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u85 Z1104 85),Z3339,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u100 Z1753 100),Z3784,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u78 Z2375 78)⟩,⟨⟨(R u27 (R u12 Z515 12) 27),(R u121 Z2938 121),(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,⟨(R u96 Z1223 96),Z3524,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u37 Z1906 37),Z3861,(R u37 Z1906 37),(R u37 Z1906 37)⟩,Z2586⟩,⟨⟨Z903,(R u57 Z3111 57),Z903,Z903⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z3635,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u57 Z2070 57),Z3886,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u124 (R u100 Z2687 100) 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z2811 63),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u124 Z3301 124),(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨(R u78 Z1545 78),Z3756,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2217 u108 108),Z4125,(R Z2217 u108 108),(R Z2217 u108 108)⟩⟩,⟨⟨Z459,Z2910,Z459,Z459⟩,⟨(R u85 Z1111 85),Z3434,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1782,Z3792,Z1782,Z1782⟩,(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨(R u12 Z567 12),(R u121 Z2942 121),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z3566,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u101 Z1937 101),Z3874,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z929,(R u57 Z3124 57),Z929,Z929⟩,⟨(R (R u27 Z1367 27) u59 59),Z3651,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R u121 Z2093 121),(R (R Z3971 u15 15) u79 79),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z2823 63),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3317,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u96 (R u80 Z1651 80) 96),Z3762,(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨(R u48 Z2330 48),Z4141,(R u48 Z2330 48),(R u48 Z2330 48)⟩⟩,⟨⟨(R u12 Z475 12),(R u57 Z2925 57),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u21 Z1144 21),Z3506,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u100 Z1801 100),Z3827,(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u124 (R u121 Z3028 121) 124),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1310 u28 28) u58 58),Z3572,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R u37 Z1970 37),Z3878,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2643⟩,⟨⟨(R u27 Z941 27),(R (R Z3180 u58 58) u64 64),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z3668,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R (R Z2140 u44 44) u58 58),(R (R Z3979 u15 15) u79 79),(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩,Z2766⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2862,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1078 21),Z3325,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R (R Z1734 u33 33) u36 36),Z3776,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨(R u48 Z2343 48),Z4152,(R u48 Z2343 48),(R u48 Z2343 48)⟩⟩,⟨⟨(R u78 Z502 78),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u8 Z1201 8),Z3512,(R u8 Z1201 8),(R u8 Z1201 8)⟩,⟨(R (R u100 Z1870 100) u108 108),Z3832,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z897,(R u124 (R (R Z3102 u108 108) u122 122) 124),Z897,Z897⟩,⟨(R Z1336 u122 122),Z3579,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u48 Z2025 48),Z3882,(R u48 Z2025 48),(R u48 Z2025 48)⟩,(R u124 Z2682 124)⟩,⟨⟨(R u27 Z956 27),(R Z3206 u122 122),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1518,Z3710,Z1518,Z1518⟩,⟨(R (R Z2164 u108 108) u122 122),Z4043,(R (R Z2164 u108 108) u122 122),(R (R Z2164 u108 108) u122 122)⟩,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z2803 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨(R u96 Z1539 96),Z3721,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2191 u44 44) u59 59),Z4117,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z2884 u52 52) u64 64),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u85 Z1106 85),Z3341,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1758,Z3787,Z1758,Z1758⟩,Z2382⟩,⟨⟨(R u27 (R u12 Z520 12) 27),(R u121 Z2939 121),(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,⟨(R u96 Z1226 96),Z3525,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u37 Z1911 37),Z3866,(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R Z2588 u122 122)⟩,⟨⟨Z920,(R u57 Z3112 57),Z920,Z920⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z3639,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R u57 Z2074 57),(R (R Z3963 u15 15) u79 79),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u124 Z2688 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1039,(R u124 (R u96 Z3303 96) 124),Z1039,Z1039⟩,⟨(R u63 (R u27 Z1566 27) 63),Z3758,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R Z2219 u108 108),Z4126,(R Z2219 u108 108),(R Z2219 u108 108)⟩⟩,⟨⟨(R u12 Z463 12),Z2911,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u21 Z1130 21),Z3436,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R (R Z1787 u33 33) u36 36),Z3810,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u48 Z2437 48)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u121 Z2943 121),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u121 Z1268 121),Z3568,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u101 Z1939 101),Z3875,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z930 u81 81),(R u121 Z3137 121),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1431 96),Z3661,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u121 Z2100 121),(R (R Z3973 u15 15) u79 79),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u124 (R u100 Z2693 100) 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 Z2824 63),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3318,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1712,Z3763,Z1712,Z1712⟩,⟨Z2335,Z4144,Z2335,Z2335⟩⟩,⟨⟨Z479,(R u57 Z2926 57),Z479,Z479⟩,⟨(R u85 Z1159 85),Z3508,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u100 Z1847 100),Z3828,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64)⟩,⟨⟨Z883,(R u124 (R (R Z3099 u108 108) u122 122) 124),Z883,Z883⟩,⟨(R (R Z1311 u28 28) u58 58),Z3575,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R u101 Z1987 101),Z3879,(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2645⟩,⟨⟨(R u27 Z944 27),(R (R Z3181 u58 58) u64 64),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u21 Z1449 21),Z3670,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R Z2141 u44 44) u58 58),Z4017,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩,Z2767⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2863,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1080 21),Z3327,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u100 Z1749 100),Z3778,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u78 Z2365 78),Z4163,(R u78 Z2365 78),(R u78 Z2365 78)⟩⟩,⟨⟨(R u78 Z504 78),(R u121 Z2935 121),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u96 Z1213 96),Z3515,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3833,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z898,(R u124 (R (R Z3104 u108 108) u122 122) 124),Z898,Z898⟩,⟨(R Z1337 u122 122),Z3598,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u48 (R u8 Z2031 8) 48),Z3883,(R u48 (R u8 Z2031 8) 48),(R u48 (R u8 Z2031 8) 48)⟩,(R u100 Z2683 100)⟩,⟨⟨(R Z959 u17 17),(R Z3207 u122 122),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R (R Z1521 u14 14) u32 32),Z3713,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R Z2166 u108 108) u122 122),Z4046,(R (R Z2166 u108 108) u122 122),(R (R Z2166 u108 108) u122 122)⟩,(R Z2777 u53 53)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2651097 ok2651097)
