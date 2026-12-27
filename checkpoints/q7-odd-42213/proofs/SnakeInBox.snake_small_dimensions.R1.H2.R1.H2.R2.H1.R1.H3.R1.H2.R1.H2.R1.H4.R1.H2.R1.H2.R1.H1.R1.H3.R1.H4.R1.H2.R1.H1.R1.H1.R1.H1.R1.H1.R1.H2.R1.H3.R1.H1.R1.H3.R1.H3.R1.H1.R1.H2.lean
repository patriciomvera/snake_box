import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (lf 155653) (lf 12819308711) (lf 16846119067) (lf 1157563658807279808)) (node (lf 5838725139) (lf 4228341791) (lf 9445746397715736690848) (lf 3342687)) (node (lf 15503515783) (lf 15503843527) (lf 1925347) (lf 1335403)) (node (lf 11745419407) (lf 16040845519) (lf 1007667) (lf 14362173526))) (node (node (lf 4630814725) (lf 1116998273120764072) (lf 761933) (lf 3293453)) (node (lf 999903581552459918) (lf 4362584112) (lf 1062977070778040516) (lf 92368640737296)) (node (lf 8560118009301034123428) (lf 127557309087940) (lf 132507057823917) (lf 15771959336)) (node (lf 62126769446953) (lf 132506252353743) (lf 140754200363192) (lf 136354743648356))) (node (node (lf 95117487743109) (lf 1548349) (lf 6510338079) (lf 3244331)) (node (lf 1351717) (lf 141300197695649) (lf 1071984270166999206) (lf 98966650126366)) (node (lf 1433763) (lf 1794243) (lf 7449927759) (lf 12885450816)) (node (lf 106114751733905) (lf 981902380672499858) (lf 68727731888189) (lf 106114751733905))) (node (node (lf 936845490254913678) (lf 106115557187765) (lf 1843297) (lf 3293509)) (node (lf 125906229502117) (lf 1613893) (lf 132506789388457) (lf 12080930868)) (node (lf 12684992677) (lf 14832738445) (lf 62129789599792) (lf 15302418532)) (node (lf 12550824083) (lf 15101272279) (lf 8188182590) (lf 12550824083)))) (node (node (node (lf 1204357) (lf 12752191654) (lf 68725987057755) (lf 3195139)) (node (lf 120409073901723) (lf 106115691405471) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 2751782949) (lf 127008023109831) (lf 62129722662989) (lf 16644333688)) (node (lf 1450033) (lf 62128917192783) (lf 67076786634802) (lf 138552827412566))) (node (node (lf 13221798021) (lf 4228341811) (lf 139103322218701) (lf 3293463)) (node (lf 123708011454609) (lf 106115691389105) (lf 1062977070777794724) (lf 117657408552976)) (node (lf 1044936280432255140) (lf 647245) (lf 139104127590605) (lf 105565196386356)) (node (lf 91882494582086001678942224) (lf 132506252353741) (lf 2056315) (lf 131956831289446))) (node (node (lf 1215997190170869775) (lf 4094124085) (lf 6376054815) (lf 3211569)) (node (lf 55528894308389) (lf 9445602264933595480224) (lf 132506789404901) (lf 117658348077086)) (node (lf 1925307) (lf 5436448837) (lf 132507192058031) (lf 125357211287616)) (node (lf 7084346957107568115856) (lf 753732) (lf 68727664771132) (lf 7084346957107568115856))) (node (node (lf 417811) (lf 139101174472885) (lf 6510329936) (lf 3342663)) (node (lf 8412526040113757855906) (lf 11953940561512599404548) (lf 16712081641) (lf 1597475)) (node (lf 15906218125) (lf 5436465223) (lf 141303419363537) (lf 1925187)) (node (lf 3557179428) (lf 136354476007638) (lf 141304224751857) (lf 3557179428)))) (node (node (node (lf 1335431) (lf 16711622837) (lf 8389369947) (lf 3293443)) (node (lf 6174228492) (lf 12819325087) (lf 59930162520133) (lf 3285391)) (node (lf 97318121824421) (lf 15637995717) (lf 62129722466349) (lf 105564391079976)) (node (lf 62126769446959) (lf 53331750395921) (lf 1859795) (lf 15772418144))) (node (node (lf 139269) (lf 12685107379) (lf 1826911) (lf 3227941)) (node (lf 303139) (lf 141300197744801) (lf 60480052543526) (lf 9664552976)) (node (lf 385059) (lf 12175328519692063703106) (lf 9298240007368015970476) (lf 123157382692916)) (node (lf 106114751783057) (lf 132506252353681) (lf 1007707) (lf 16108052592))) (node (node (lf 113811198713999) (lf 68723839311925) (lf 123710025195679) (lf 3309875)) (node (lf 88255274378863047984037892) (lf 565315) (lf 136905372803303) (lf 10604077086)) (node (lf 4094042157) (lf 7315497029) (lf 1076488969238724782) (lf 131954281152576)) (node (lf 3959857203) (lf 119311441748167) (lf 1153060609606910172) (lf 3959857203))) (node (node (lf 14161240211) (lf 1135012671898730668) (lf 123710025179297) (lf 3293515)) (node (lf 56628003282983) (lf 125907840311429) (lf 9150666052579048063144) (lf 14362632278)) (node (lf 7449485359) (lf 7449731143) (lf 9445818464107210014928) (lf 16107724912)) (node (lf 101716973625493) (lf 6376087635) (lf 141304224686273) (lf 101716973625493)))) (node (node (node (lf 873787397950718084) (lf 106115288703145) (lf 68725987057741) (lf 3211529)) (node (lf 6375596059) (lf 35738356260913) (lf 59380406698020) (lf 3219847)) (node (lf 128105521160359) (lf 14564335813) (lf 110016824881924623630434348) (lf 123156577386536)) (node (lf 35737416605713) (lf 12396716473473078755344) (lf 2039929) (lf 126459138850916))) (node (node (lf 1155085) (lf 16845889723) (lf 53332690001999) (lf 3309863)) (node (lf 1351843) (lf 106115557105825) (lf 128108608413863) (lf 138548129792016)) (node (lf 1433773) (lf 1925325) (lf 62129856897103) (lf 15772057652)) (node (lf 132503030833321) (lf 679955) (lf 16846119099) (lf 16913358972))) (node (node (lf 1187857) (lf 4094074925) (lf 122610245099679) (lf 3326271)) (node (lf 125905692598437) (lf 1614019) (lf 136904835915945) (lf 138549069316126)) (node (lf 7315365933) (lf 15906513101) (lf 62129856716849) (lf 14362894422)) (node (lf 12550840499) (lf 122060287959250) (lf 1153060608667254972) (lf 12550840499))) (node (node (lf 12080816260) (lf 4362592315) (lf 9445746397716005191888) (lf 3244369)) (node (lf 11342766215) (lf 1468220762757849154) (lf 876643) (lf 15302156388)) (node (lf 11879702695) (lf 14966989007) (lf 9445818464106941382832) (lf 16913031292)) (node (lf 828761849185206420) (lf 14967087323) (lf 141303956119745) (lf 828761849185206420))))) (node (node (node (node (lf 548883) (lf 104465954128038) (lf 9224371956933029675162) (lf 1157561459784024256)) (node (lf 152837887868946) (lf 4228243487) (lf 9445746396616225063072) (lf 3309923)) (node (lf 8486285992611741450374) (lf 15503909063) (lf 2056427) (lf 1925283)) (node (lf 16040452263) (lf 16040714383) (lf 811091) (lf 15772336214))) (node (node (lf 11074117765) (lf 1531963) (lf 1024093) (lf 3293455)) (node (lf 106113677910161) (lf 4362567728) (lf 1062977070778040484) (lf 98965710602256)) (node (lf 1044931881915957412) (lf 127557845958852) (lf 139104396091597) (lf 131952670539816)) (node (lf 62125695639569) (lf 15101206733) (lf 140754200232120) (lf 138553766936676))) (node (node (lf 112709673787525) (lf 35738222026805) (lf 6376087639) (lf 3309867)) (node (lf 29140078370853) (lf 7121298999747529801888) (lf 1044962122311188646) (lf 105563719991326)) (node (lf 1532079) (lf 1925339) (lf 7449927727) (lf 13087801408)) (node (lf 132504104607913) (lf 6174687300) (lf 68726792364093) (lf 132504104607913))) (node (node (lf 936845490254913676) (lf 139101174472891) (lf 53332690051153) (lf 3211591)) (node (lf 125905692565637) (lf 6778626117) (lf 16712016101) (lf 12885426211)) (node (lf 11611185293) (lf 15906480269) (lf 62129655382064) (lf 15435874371)) (node (lf 1482805) (lf 136904298930391) (lf 8188051518) (lf 1482805)))) (node (node (node (lf 1335429) (lf 12752142502) (lf 6510321755) (lf 3227907)) (node (lf 119857371898002) (lf 12953575599) (lf 15504023779) (lf 3309933)) (node (lf 3288670247) (lf 127008023044231) (lf 62129722662957) (lf 16912449571)) (node (lf 35737416622121) (lf 53331750412305) (lf 2056419) (lf 125359358771296))) (node (node (lf 882795696851353733) (lf 4228341787) (lf 1135030266232520908) (lf 3326231)) (node (lf 105563922088080) (lf 106115691389089) (lf 1892455) (lf 123154966773776)) (node (lf 385069) (lf 745549) (lf 139104127590573) (lf 12080144436)) (node (lf 91882494649641645491191824) (lf 16175079633) (lf 1024123) (lf 136354877866086))) (node (node (lf 87420906365063) (lf 8389107771) (lf 6375989279) (lf 3326257)) (node (lf 55528088969221) (lf 9445602264933327044768) (lf 136904835916005) (lf 123155906297886)) (node (lf 1053944579064430754) (lf 6241787981) (lf 132507191861423) (lf 126456722931776)) (node (lf 8855301943827497320616) (lf 1761367) (lf 563017030879117372) (lf 8855301943827497320616))) (node (node (lf 679955) (lf 139101174472877) (lf 6510313552) (lf 3162443)) (node (lf 8412490009117514285188) (lf 15369609413) (lf 136905372803241) (lf 1335363)) (node (lf 1433647) (lf 6376005711) (lf 141303419363505) (lf 1597547)) (node (lf 4026966052) (lf 1794139) (lf 141304224751841) (lf 4026966052)))) (node (node (node (lf 1597575) (lf 12953526441) (lf 6510321741) (lf 3318163)) (node (lf 6174507034) (lf 12819226783) (lf 55531981545509) (lf 3309935)) (node (lf 101716168335525) (lf 14564335815) (lf 68726792429645) (lf 11274838056)) (node (lf 62125695688721) (lf 62128917192721) (lf 1859763) (lf 131956428636256))) (node (node (lf 335877) (lf 12685107355) (lf 53332690034775) (lf 3309861)) (node (lf 319523) (lf 106115557171377) (lf 56631426072614) (lf 15771762704)) (node (lf 876591) (lf 1695949) (lf 9298226494919463764140) (lf 125356405981236)) (node (lf 132504104607919) (lf 1728595) (lf 1007675) (lf 16643981419))) (node (node (lf 783713206245908614) (lf 4362575917) (lf 123710025162959) (lf 3162431)) (node (lf 88255274414894044026257412) (lf 581699) (lf 16175145191) (lf 15771877406)) (node (lf 7315267629) (lf 5167947789) (lf 1974385) (lf 136352327729216)) (node (lf 3557187603) (lf 122610110881991) (lf 1153060609606910140) (lf 3557187603))) (node (node (lf 945853788618653843) (lf 1135011022429913260) (lf 141302345490593) (lf 3342667)) (node (lf 1324083581899038754) (lf 1026932878448541828) (lf 1925227) (lf 15033172003)) (node (lf 4228243495) (lf 7449862223) (lf 9445818464107210014896) (lf 16643981379)) (node (lf 103915996881045) (lf 8255168603) (lf 141304224555201) (lf 103915996881045)))) (node (node (node (lf 106501) (lf 136902151184565) (lf 6510321741) (lf 3227913)) (node (lf 6375858207) (lf 35738289143856) (lf 55531914428452) (lf 86871082516496)) (node (lf 128104984289445) (lf 15638143185) (lf 110016824868412175078228012) (lf 125355600674856)) (node (lf 62126769446957) (lf 15101206735) (lf 141303956185273) (lf 15301697636))) (node (node (lf 1140957189) (lf 12550824091) (lf 6510338135) (lf 3326247)) (node (lf 1368227) (lf 141300197728433) (lf 127008828350631) (lf 10603487262)) (node (lf 1417379) (lf 1695939) (lf 62129856897071) (lf 131953475846196)) (node (lf 106114751766673) (lf 14698602707) (lf 1135045110511911098) (lf 136355548954736))) (node (node (lf 5436219409) (lf 68723570810925) (lf 122609976598687) (lf 3350935)) (node (lf 99517145063557) (lf 1630403) (lf 15638257833) (lf 11274616867)) (node (lf 11879686309) (lf 14832738501) (lf 62129722499121) (lf 15033172035)) (node (lf 12148170899) (lf 118761685926086) (lf 8255299647) (lf 12148170899))) (node (node (lf 253971) (lf 35738356146207) (lf 8302034753247350751392) (lf 3293521)) (node (lf 15503532199) (lf 1468229558850871362) (lf 1007723) (lf 15435874339)) (node (lf 12819243183) (lf 16040730831) (lf 9445818463007429755056) (lf 123159664394326)) (node (lf 846776247694688404) (lf 14832853203) (lf 141303419248833) (lf 846776247694688404))))) (node (node (node (node (lf 1161964990027153412) (lf 12752191666) (lf 1810525) (lf 3162371)) (node (lf 6107160603) (lf 11732417495893935505438) (lf 1859683) (lf 3178861)) (node (lf 1384489) (lf 14430036103) (lf 1941613) (lf 16107044899)) (node (lf 16040583343) (lf 8781650092566125265038) (lf 811059) (lf 131955757547606))) (node (node (lf 11074183301) (lf 4228358203) (lf 8389369933) (lf 3227927)) (node (lf 123705863954577) (lf 106115691421873) (lf 1044961022799544484) (lf 105562780467216)) (node (lf 1044936279962468516) (lf 127557846040774) (lf 139104396091565) (lf 136350717116456)) (node (lf 62126769446929) (lf 16174948557) (lf 136904768684216) (lf 15435915366))) (node (node (lf 94567664820356) (lf 4362575931) (lf 6376087583) (lf 3326251)) (node (lf 55528357437477) (lf 9445602264933595545776) (lf 1071984270166769830) (lf 10603749406)) (node (lf 1925295) (lf 1053962173398220994) (lf 110620845065368920025317422) (lf 117660629778496)) (node (lf 132503030800529) (lf 753746) (lf 68727664902236) (lf 132503030800529))) (node (node (lf 1204243) (lf 139100906021045) (lf 53332622934096) (lf 3227975)) (node (lf 125906229436549) (lf 5167947781) (lf 136904835899561) (lf 12886237248)) (node (lf 15906218149) (lf 8707854109071898083468) (lf 132507192107241) (lf 15436636262)) (node (lf 32988906012708) (lf 16711885015) (lf 7382745150) (lf 32988906012708)))) (node (node (node (lf 1597573) (lf 12953526453) (lf 8389369947) (lf 3252619)) (node (lf 119859250970779) (lf 12953575583) (lf 8634112179769926238370) (lf 3342701)) (node (lf 3288670245) (lf 8486466157489704943750) (lf 68727060930637) (lf 16912769148)) (node (lf 62125695688745) (lf 62127843434513) (lf 2056403) (lf 126458870415456))) (node (node (lf 11208351879) (lf 8254906427) (lf 123160135155916) (lf 3178789)) (node (lf 123158188531856) (lf 106115691323553) (lf 61029808365639) (lf 125353990062096)) (node (lf 368675) (lf 876623) (lf 139104127393965) (lf 13087703092)) (node (lf 106114751783081) (lf 15101206673) (lf 8389615707) (lf 138553901154406))) (node (node (lf 96217938927759) (lf 35738221977645) (lf 105784551419033653416149022) (lf 3227955)) (node (lf 55528894341157) (lf 9445602263833815416992) (lf 15638257893) (lf 125354929586206)) (node (lf 1417261) (lf 7315529805) (lf 1080995317913796814) (lf 12885778496)) (node (lf 8855234388183685070992) (lf 6376054855) (lf 68726725247036) (lf 8855234388183685070992))) (node (node (lf 10403094675) (lf 139100905971885) (lf 123710025212121) (lf 3195211)) (node (lf 8412526040113556504708) (lf 13758931077) (lf 16175145129) (lf 1597603)) (node (lf 3288719399) (lf 7449747535) (lf 132507057856689) (lf 1925315)) (node (lf 103916265447589) (lf 6376104027) (lf 141304224751809) (lf 103916265447589)))) (node (node (node (lf 1335443) (lf 16711688377) (lf 8389402717) (lf 3326211)) (node (lf 6174507020) (lf 864796144299262110) (lf 59930162274341) (lf 3252619)) (node (lf 101716705222823) (lf 15638077639) (lf 68726792429613) (lf 13087604776)) (node (lf 35737416605737) (lf 12396644407632502292496) (lf 1728691) (lf 136354475212896))) (node (node (lf 335889) (lf 16845873339) (lf 6510338139) (lf 3211559)) (node (lf 417827) (lf 106115557171361) (lf 60480052314150) (lf 131951059927056)) (node (lf 876603) (lf 1679555) (lf 1957999) (lf 126455917625396)) (node (lf 132503030849681) (lf 712787) (lf 16980599003) (lf 16644923512))) (node (node (lf 927837190414786694) (lf 68723839311917) (lf 123710025162911) (lf 3211583)) (node (lf 99517413531813) (lf 680003) (lf 132506789404841) (lf 131951999451166)) (node (lf 4094009381) (lf 7315628109) (lf 62129856946257) (lf 138551351017536)) (node (lf 11289668610479358230546) (lf 122609976631495) (lf 1153060609606779068) (lf 11289668610479358230546))) (node (node (lf 10000416900) (lf 1564735) (lf 123709890961617) (lf 3178833)) (node (lf 1324114368627269666) (lf 1630279) (lf 893035) (lf 15033720928)) (node (lf 7449468967) (lf 4058707078566841466894) (lf 8892402629997261095088) (lf 16644595832)) (node (lf 846777897163571364) (lf 6376087579) (lf 141303956250849) (lf 846777897163571364)))) (node (node (node (lf 303109) (lf 136901614280873) (lf 8389402717) (lf 3326217)) (node (lf 122608365592719) (lf 35738289143856) (lf 59380406452260) (lf 9663963152)) (node (lf 128105521225897) (lf 1044953874766020804) (lf 139104396091621) (lf 126455112319016)) (node (lf 62125695672337) (lf 16174948559) (lf 141303956054201) (lf 15772450916))) (node (node (lf 5167521805) (lf 16845856923) (lf 6510338127) (lf 3162411)) (node (lf 1466531) (lf 106115288670369) (lf 131407143297191) (lf 10940039198)) (node (lf 1532077) (lf 1794255) (lf 7584211023) (lf 136351522422836)) (node (lf 132504104607917) (lf 14430134419) (lf 2072701) (lf 138554572243056))) (node (node (lf 936836693155233932) (lf 8389107765) (lf 1008928926708908190) (lf 3178821)) (node (lf 125906229469349) (lf 1728707) (lf 136905372803301) (lf 11275624488)) (node (lf 12685025453) (lf 15906480325) (lf 62129789829200) (lf 15033983072)) (node (lf 1532083) (lf 122060287959238) (lf 7449862207) (lf 1532083))) (node (node (lf 712723) (lf 4362592303) (lf 9445746397716005191840) (lf 3211615)) (node (lf 11745419399) (lf 1468229559387742274) (lf 1941739) (lf 15436374118)) (node (lf 16040468655) (lf 16040714439) (lf 1007715) (lf 125358687682646)) (node (lf 846777897163456660) (lf 14832853147) (lf 1157563659344281824) (lf 846777897163456660))))) (node (node (node (node (lf 1106053) (lf 12349489318) (lf 6510321755) (lf 3187075)) (node (lf 102815008776339) (lf 12953575611) (lf 6913040483) (lf 3195245)) (node (lf 26940786663461) (lf 15503777927) (lf 68727060930661) (lf 16107462768)) (node (lf 16040452239) (lf 1712209) (lf 679987) (lf 136353804124246))) (node (node (lf 13221666949) (lf 4094124083) (lf 139103322218715) (lf 3277079)) (node (lf 123708011454623) (lf 106115691421857) (lf 1062975421309026468) (lf 13087408144)) (node (lf 1044936280432255142) (lf 127557846040772) (lf 132507057627309) (lf 138549740404776)) (node (lf 91880723694654925561987088) (lf 14027432081) (lf 1153058409375531192) (lf 15772467302))) (node (node (lf 112161729912964) (lf 68723839311931) (lf 6376054863) (lf 3178801)) (node (lf 29139809902597) (lf 9445602264933595545760) (lf 1071983720075411622) (lf 13087522846)) (node (lf 1532067) (lf 1679437) (lf 132507192058063) (lf 123158187999296)) (node (lf 132504104607889) (lf 671812) (lf 68727664902204) (lf 132504104607889))) (node (node (lf 221203) (lf 106115557138605) (lf 6510329948) (lf 3293511)) (node (lf 6641602578041397330052) (lf 6778560517) (lf 15638241449) (lf 548899)) (node (lf 15906349229) (lf 1695823) (lf 141303419363565) (lf 876611)) (node (lf 4026966066) (lf 16711950553) (lf 67077592039486) (lf 4026966066)))) (node (node (node (lf 1204359) (lf 12416622761) (lf 761947) (lf 3260675)) (node (lf 4026744844) (lf 106115691307167) (lf 1876069) (lf 3244399)) (node (lf 26391030841380) (lf 14564253893) (lf 68727060930605) (lf 98967321215016)) (node (lf 35737416622097) (lf 62128917192781) (lf 2056371) (lf 15033262176))) (node (node (lf 13356032135) (lf 12819341499) (lf 138553297944780) (lf 3195173)) (node (lf 1335331) (lf 141300197744817) (lf 60480052543558) (lf 126453501706256)) (node (lf 876589) (lf 876635) (lf 8855504637150434525356) (lf 117659824472116)) (node (lf 132503030849705) (lf 16174948497) (lf 8389615675) (lf 16107044971))) (node (node (lf 113810124972175) (lf 4362575925) (lf 123710025195735) (lf 3277107)) (node (lf 55528894275589) (lf 1597507) (lf 128108608659625) (lf 126454441230366)) (node (lf 3288703013) (lf 6241755205) (lf 1080995317913600174) (lf 15772155968)) (node (lf 1466419) (lf 51682885648454) (lf 139105067180253) (lf 1466419))) (node (node (lf 14161191059) (lf 864795044787683500) (lf 123710025212065) (lf 3244363)) (node (lf 1368103) (lf 15369543813) (lf 16712016041) (lf 14362001443)) (node (lf 4228259887) (lf 6375989319) (lf 141303419314353) (lf 16107044931)) (node (lf 103916265447573) (lf 8255152219) (lf 141304224686305) (lf 103916265447573)))) (node (node (node (lf 1597587) (lf 16711622825) (lf 794717) (lf 3350935)) (node (lf 1302559) (lf 1581121) (lf 59380406698052) (lf 3187075)) (node (lf 128104984289447) (lf 15638143175) (lf 110016382146554406048989228) (lf 117659019165736)) (node (lf 62125695672361) (lf 12396716465226540220432) (lf 137454121795762) (lf 138553498501216))) (node (node (lf 145138219352068) (lf 12819325083) (lf 53332690034719) (lf 3227943)) (node (lf 811043) (lf 141300197728441) (lf 131407277777063) (lf 136349106503696)) (node (lf 10994736881380318609442) (lf 1794253) (lf 7584211047) (lf 12080472116)) (node (lf 106114751766697) (lf 745555) (lf 16980598971) (lf 16912449643))) (node (node (lf 927837191354310790) (lf 8389140541) (lf 123710025097375) (lf 3309887)) (node (lf 95119098552453) (lf 811075) (lf 16712016103) (lf 136350046027806)) (node (lf 7315234853) (lf 14832771277) (lf 62129856946225) (lf 14362001475)) (node (lf 1482931) (lf 999917878962176198) (lf 1139548160517701820) (lf 1482931))) (node (node (lf 12080816274) (lf 35738356244511) (lf 123709890961569) (lf 3211601)) (node (lf 11745435815) (lf 56630687948871) (lf 909419) (lf 15301640227)) (node (lf 7449600047) (lf 14027448519) (lf 9445818464107209818288) (lf 16912449603)) (node (lf 846777897163571348) (lf 4501428942933745877018) (lf 141303956250817) (lf 846777897163571348)))) (node (node (node (lf 565253) (lf 136902151184553) (lf 8389369933) (lf 3178765)) (node (lf 999903581619609742) (lf 4362584124) (lf 130307497435301) (lf 10939924496)) (node (lf 828759099802173604) (lf 118761216065732) (lf 132507057823949) (lf 11275165736)) (node (lf 35737416572945) (lf 14027448465) (lf 140754200363224) (lf 131956697071716))) (node (node (lf 9887797121270329483268) (lf 9224227824150620029082) (lf 53332689936415) (lf 3195179)) (node (lf 1859747) (lf 141300197695665) (lf 1071984270166999238) (lf 92369580261406)) (node (lf 1925293) (lf 1925327) (lf 7584210991) (lf 138550545711156)) (node (lf 132503030833297) (lf 14698569875) (lf 68727732019293) (lf 138555109113976))) (node (node (lf 936845489248256140) (lf 8389107757) (lf 1004422578034032798) (lf 3227973)) (node (lf 125905424130181) (lf 1859779) (lf 16175145189) (lf 12080021539)) (node (lf 15906250925) (lf 15906611405) (lf 62129789829168) (lf 15301640259)) (node (lf 1466515) (lf 122060220809414) (lf 8188182622) (lf 1466515))) (node (node (lf 712735) (lf 4362592287) (lf 9445746397716005126304) (lf 3318163)) (node (lf 15503581351) (lf 14430101703) (lf 1958123) (lf 1925155)) (node (lf 12819226791) (lf 13893165199) (lf 1007699) (lf 126458199326806)) (node (lf 12416606375) (lf 14698569883) (lf 1157563659344150720) (lf 12416606375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0617b8439079d 0x178a3e1c1d70409 0x15fc1e147c58b56 0x15fc2f147c78b8a) (w 0x1f2e2c984c08f93 0xf123e6c5370bc1 0x16ac2e447cf876a 0x114c17f83dc8fa3)) (q (w 0x1f5612781e68fa7 0x147439947d78b0e 0x1d1a3ecc73b0e7e 0x1d523edc5ed0bd6) (w 0x1f763ed87970bf2 0x1e5c3aa80a70db1 0xa24147814a8fbf 0xa3e24384ae8513))) (q (q (w 0x1e5436b80a70ea5 0x1f8e34c866c8fc3 0x1d223f2c4ef0b4d 0x12823f3c71109ce) (w 0x3ec26147e98a3a 0x1d2c3f6c3030fd7 0x130a3f7c7450e22 0x136c3a547f18606)) (q (w 0xf6a3f7c7110fde 0x16ac2ef47f38606 0x1fde22a83d88feb 0x17823fcc3b5078d) (w 0x1e740a547fb8b56 0x1ff605c80d501ba 0x8fa3ffc30507b9 0x13a42d348018b6e)))) (q (q (q (w 0x20160db814a9007 0xa82403c1c30599 0x14142eb480984ea 0x16042ef480b880a) (w 0x203e27785a4901b 0x18a2408c51d0bb1 0x19fc33846138c26 0x18a609b83310c86)) (q (w 0xb12409c0f9040d 0xc1400c48158386 0x206613485d4902f 0x191609b86170c89) (w 0xa3440dc0f90411 0x207e0ef8204903b 0x1892410c5b70295 0x14dc2f246258d2a))) (q (q (w 0x18ae30b862a9047 0x62412c15b0295 0x17623bac7090eea 0x77c00c48278a46) (w 0x20ae07d84c49053 0x205a416c0f70411 0x16541ed481785b6 0x11ce23985d4905f)) (q (w 0x20c605c80bb0249 0x178a419c5050bb1 0x14742b848358b62 0x20e62ca8206906f) (w 0x100a41dc5810bc5 0x10a423c44038b6a 0x20fe2c383c6907b 0x15e2321c643026d))))) (q (q (q (q (w 0xd742b848418bf6 0xc1c41482069087 0x6e42bd482981f6 0x1b1c00c48458a4a) (w 0x2f410346c78d7a 0x9742e448478176 0x212e06481ea9093 0x171a426c1890545)) (q (w 0x16e42cb484f8b56 0x214e21d83ce90a3 0x79a42ac2110b49 0x30408748578b0e) (w 0x216e13f82a090b3 0x190442ec6950c15 0x594298485f800a 0x4a2430c4a1094a))) (q (q (w 0x218e298815f02ca 0x2196132826d0295 0xcc4002885d0cdd 0x219e34a866e90bb) (w 0x7e2434c57d0931 0x105c235486b83ae 0x21be29484a090db 0x7860f085b70b2d)) (q (w 0x1852438c0c90935 0x76c03946158c2e 0xf0c2c1849683b7 0xa440b0814a8c2f) (w 0x75c3e181f903ee 0x21d60ee859690e7 0xf0c43bc2e10941 0x21ee21d846690f3)))) (q (q (q (w 0x52a43ec0c9021d 0x16ac2e2487f83ba 0x220e2c183c69103 0xf12442c5b50b2d) (w 0x57c2b84887882e 0x15c429988898af2 0x223612882a29117 0x119a447c50f0b8d)) (q (w 0x6844464891883a 0x22561c984689127 0x128c44bc5050b89 0x183430580049133) (w 0x141c250877c8c17 0x5e4162460d8a0a 0x161c1e2489b82fe 0xb2244fc1e9113b))) (q (q (w 0x2122450c17f02f2 0x214a424c4150b56 0x229639788a3876a 0x1e12453c2f50606) (w 0x844453460d8c1a 0x229e25c88490b42 0x22a621d84410d91 0x1722428c3bb10a1)) (q (w 0xd442e248ab84a2 0x22be0c482a0915b 0x812458c257053d 0x22ce05d80ff10fe) (w 0x165a45ac1d703e9 0x9d42f048b78472 0x217e42f81369173 0x21aa44bc8970941)))))) (q (q (q (q (q (w 0xb84252486b8422 0x22ee44f83c90182 0x22ac128858103cd 0x22f6388870f1157) (w 0x125a320c641026d 0x19bc19848bf8afa 0x2306130814a8cdf 0x7da461c83f03d1)) (q (w 0x5840fb48c5804a 0x232610888b4918f 0x128a465c2110f85 0x93c42548cd8a56) (w 0x234617083c6919f 0x12469c41708cd 0xf22302c6070c0a 0x105c3e74607882e))) (q (q (w 0x235e181878911ab 0x1d1246cc2f51145 0x172430682570bee 0xc3c1e2857f0b8a) (w 0x12ec25c82110b4a 0x2364424872f082a 0x183618188d7114e 0xc0c17a88a30e89)) (q (w 0x1df2453c60d0bda 0x22ee45d889f0192 0x12ec25c80fb0e2e 0x77411f48d78f9e) (w 0x235e20b88d691b7 0xa82452c2f51149 0x1c5c13a88dd8342 0x235c45280fb1196)))) (q (q (q (w 0xc0c46a8785114e 0x22ea306c60d0bd2 0x22944518717082e 0x12ee25d84b905ea) (w 0x12ea451c2410545 0x18342d080fb0422 0x221a25cc3030972 0x8543a244bb8fae)) (q (w 0x18b634b862c8c1b 0x17123ebc41d10f5 0x16042e448a5883a 0x73c10248a783ce) (w 0x235e0d082a29177 0x1c4246fc43b0e2d 0x16ac2e548e181f6 0x238e22088908b97))) (q (q (w 0x165a472c5070b89 0x19f211dc23d0476 0x15211ec3310fc6 0x99c46040558302) (w 0x230629f85de8fc7 0x11ea473c2110b41 0xd7425148e988aa 0x14142af48eb894a)) (q (w 0x23be12b82a291db 0x21e14880870141 0x23c612e84230b91 0x23ce0f485850931) (w 0x168a47ac4230f9d 0x56c0fa48f787c6 0x23e60af85d30b1e 0x18247dc4230789))))) (q (q (q (q (w 0x14dc2ef48fd809a 0xc8c1d584f091ff 0x1682480c3e1063e 0x130a481c4d10bea) (w 0x2322482c4cb0916 0x18f2462c1d7118a 0x18b609b80d30c5a 0x241e1dd844f07ad)) (q (w 0xf6a484c3bd07b5 0x1712238c3df08e2 0x1ee43f1490b8afa 0x121c258490d84d2) (w 0xf9c27185a4921f 0x76407581f49223 0xbc1034913827a 0x245e2178478922b))) (q (q (w 0x18a248cc37d0a9d 0x1f4248dc5410a86 0x122c260491d8846 0x248626b85a4923f) (w 0x5fc081492387ce 0x24962ca8839040a 0x12c2493c537121d 0x14dc25749298a6e)) (q (w 0x24b629b855e9257 0x120a497c57d095d 0x1ec2498c4290746 0x1154240493389d2) (w 0xe842298480926b 0x24e612e891c926f 0x178a49dc5070b8d 0x132c2d2493d8afa)))) (q (q (q (w 0xb340dd8288927f 0x6f40a54941858e 0xb1c16682870516 0x251607f82029287) (w 0xf624a3c2870295 0x14742e9447788ee 0x252e2e987b89293 0x20924a6c4490f89)) (q (w 0x164c0fa482582f6 0xeac2bc494f8946 0x1854002495189be 0x122c26484c28c2b) (w 0x25560d987e292a7 0xb34165828b0fc5 0x2566117829492af 0x75c3e1817f040d))) (q (q (w 0x256e2db814b02ff 0x25663e1817f12b1 0x7e24aec3070649 0x9d410448c7918e) (w 0x17944b0c0ef12bf 0x6840cf86b492c7 0x259e12b891c92cb 0x174a4b4c4870965)) (q (w 0x16a42eb496b8b52 0x5fc439895892db 0x24724acc1d703ee 0x13c1c2496f8482) (w 0x25ce2fc85a292e3 0x1d24bac06f0b2d 0x12824bbc00f000e 0x52a4bcc51f05d6))))))) (q (q (q (q (q (q (w 0x9ca4bdc26b04c6 0x12fa4bec1390286 0xa34104497f8916 0x1a940d187509303) (w 0x200e1f388029307 0xba419888670cbd 0x255c4aa894290cf 0x17442c584a692ab)) (q (w 0x156016805492af 0x15422ddc5030b75 0x13fc2a6455189fe 0xc3616d830c8a9b) (w 0xf02246c2df0919 0xb6417943c185ba 0x1f4e1f087d285e7 0x153a081c0bb0205))) (q (q (w 0x13f4297454f89fe 0x14c627e85308a5f 0x3aa299c4fd0a65 0x2e407340eb8172) (w 0x3b605c80ec81cf 0x2092074c0b901d1 0x13fc48c48258172 0x200e2fa88029233)) (q (w 0x146228dc4f50a35 0x13d428b451989ea 0x3ce05980f28a2f 0x75207ac0b301e9) (w 0xb4417441d5816a 0xbe616982f885d3 0xbea17ec2d305f9 0x13dc2a242fb85a6)))) (q (q (q (w 0x122627c84888a8b 0x34a068c0b101a1 0x84446240d38162 0x25ce10d8972918b) (w 0x1692407c217101d 0x9b447c498587ca 0x218e27e886291f3 0x2502489c1471225)) (q (w 0xb6c41449418146 0x246e27b891a9053 0x12439c17f10e5 0x182400246118c22) (w 0x1630780048c13 0x4da307c63d026d 0x19340ea41378c7e 0x18fe32781d48c7b))) (q (q (w 0xcc20eac65103a9 0x19b4198464d8cd6 0x194633883308c9f 0x1222198c6730661) (w 0x1a5c32944898d06 0x183e34b860e8ca7 0x18ba326c6970c99 0x1a64343462f8d32)) (q (w 0x182634c86088cd7 0x193a09bc699026d 0x1a5430d464f8d32 0x18c634a86308c37) (w 0x197a31bc6950c6d 0x1a54332465f8d2a 0x18f634a863c8ccb 0x1882002c6910009))))) (q (q (q (q (w 0x19fc31146218cfe 0x198633f86608c47 0x19ea333c67f0ccd 0x19fc308466d8cfe) (w 0x194633f86508c23 0x18ea32cc65b0cb1 0x196c30e463b8cb6 0x192e32d864a8c3b)) (q (w 0x6232dc76d0031 0xb7400c433b8676 0xb6616c801885bb 0x62338c6e90031) (w 0xb3c00c46738ed6 0xb6e16d8018859f 0x6216fc2df0031 0xd0400c4335866a))) (q (q (w 0x19ee38a80188683 0x6233fc7610031 0x1de400c46838e86 0x1a463b880188d0f) (w 0x6234ac7590031 0x1d7400c46978eca 0x1ba639680188d33 0xd1200cc6a70031)) (q (w 0x1bb41a24017802e 0x3600683448d4f 0x1a9a009c0130689 0x1c0c32d43458e06) (w 0x123605f848c8cb7 0x19ca338c0af0ce1 0x1bac16746738e02 0xb7e05f82de859f)))) (q (q (q (w 0x1222353c2131039 0x1b7433d4489816e 0x19fe37c867e8cf7 0x1a1a341c6e50d05) (w 0x1c1c34846878e1a 0x1a5637886948d23 0x1a6234bc6fd0d2d 0x1b8437446998dea)) (q (w 0x6634f80188dd3 0x23ca34fc8b30411 0x74442f46eb8192 0x79c06386ed83a6) (w 0x5c3ba470383d6 0x1c563da800d0026 0xeac396c2ef064d 0x93c151474389be))) (q (q (w 0x14dc4b1890e8eb3 0x1d8613f829e8ebb 0x1d961d584ed0649 0x13d40a983510c51) (w 0x1cd23b5c4990936 0x7e23b6c73b0a6e 0xb723b8c1d701b6 0x11e23bcc83901f2)) (q (w 0x3ec26047b58742 0x22ce06481e4903b 0xb1c0d881bb128d 0xa2c16548f3859a) (w 0x23cc4bd81b112c7 0x261e202846691e7 0x262649d85811165 0x18a4c5c5350bc1)))))) (q (q (q (q (q (w 0x940fa498d870e 0x244e48981d9131f 0x2172485c90b0931 0x11aa4c8c3b9076e) (w 0x235c3a24993871e 0x17324cac24104d2 0x26543c48507082a 0x20fc0f349958482)) (q (w 0x17540af8820932f 0x3c442f48218bb2 0x266629a855e90bf 0x7dc012816501d5) (w 0x17642ea858f03ea 0x304077810e9337 0x26760eb88b50406 0x244e0ec891303ed))) (q (q (w 0x6ee0dd81b10295 0x20d24cfc8690bc1 0xe3c19849a1886a 0x14242ae49a38712) (w 0x269e2c683da934b 0x268c2f085b30c89 0x158a4d4c9a10ab2 0x119a405c46b1016)) (q (w 0x13dc2af4437886e 0x2c408749ab89ea 0xb441e349ad8166 0x20c0028626935f) (w 0xf1401989908c4f 0x8344ce49b1882e 0x1944345851a933b 0x104c21e83309367)))) (q (q (q (w 0x26d64d1846b08d2 0x2676366828d1339 0x8344dbc28d0409 0x26ee36b89b983ae) (w 0x81a248c4910b11 0x22d4060810f01de 0x119a4dec1d7041a 0x43a4dfc407086a)) (q (w 0x14dc24989c181ea 0x16a42af88c10b12 0xba42ec85d50a0a 0xf1c034840508c6) (w 0xcc4c8860b078a 0x26d4337863b0cbe 0x23064df838f0712 0x158c4dac4051065))) (q (q (w 0x124c2c449c388d6 0x10de2038436938b 0x17624e3c20d1169 0x3ac0b289c9930e) (w 0x273616a89ae9397 0x273e019807b0c15 0x180c4e688c11385 0x154c23089ad1356)) (q (w 0x16dc2ea48c1937a 0x264e20989929387 0x24aa4e8c9bf1345 0xe2423549d3890e) (w 0x27564c984171362 0x3400980170d05 0x26ac3a089d493af 0x9a412082a3135a))))) (q (q (q (q (w 0x16cc14248c19182 0xb0a4edc65913b3 0x83410249dd841a 0x278614689dc93bf) (w 0x15642f2827513b9 0x26c24eec18908d2 0x10f435d86d11326 0x6244f089dd0882)) (q (w 0x27344ea49dd939a 0x6844ee874d0dc6 0x278e14085e293bb 0x9d4158896b0bc1) (w 0x940758165040a 0x75c10688b503ee 0xac6082886d0ab2 0x6843a686e313a9))) (q (q (w 0xac64e689dd0562 0x2c405b84990ded 0xac615888c092d7 0x6c1a983891321) (w 0x25423583c50792 0x1d04371874d082e 0x684158824104d2 0x1104469401b9182)) (q (w 0x230620a88808563 0x1ddc4eec507092d 0x25ac27d89a893cb 0x21b42ac855b0bc2) (w 0x8341628275139a 0x27943af49a98312 0x26a24f2c2d105ae 0x154c2fe8197031a)))) (q (q (q (w 0x105423549a988c2 0x13ec2e387b693cf 0x25ac4d849e989ea 0x21b41c4838f0ab6) (w 0x16ac49d49b193ca 0x9044f489b093d7 0x141c46049a99352 0x27a63aa87491363)) (q (w 0x242a4d4c1a11352 0x26a2485c507082a 0x26ac4ea49a98036 0x6c4d489e5135a) (w 0x26a613a82c88037 0x17224eac4fb0b89 0x27b612589e58b5e 0x22024f7c50f1101))) (q (q (w 0x5c42f049f18a0e 0xb441e149f382de 0x5c42f249f585aa 0xedc1e249f782de) (w 0x1464342864d13f3 0x11ac233834d06d6 0x27ee0a984f513ea 0x4cc27c810d0ed5)) (q (w 0x1dae33b864f026a 0x27d43b58035072d 0x11ac233836b137e 0x27ec30b82e312d6) (w 0x26e436c476b8036 0x19dc4df864e93f7 0x19ac3244677872e 0x54c1a681ab0a32)))))))) (q (q (q (q (q (q (q (w 0x193434285188cd7 0x183c32349fd89ea 0x193433a49ff8356 0x1462500c3970ceb) (w 0x8340fb4a0382a6 0x13e424c4a0583ae 0x13fc0c18864940f 0x192c1984a098176)) (q (w 0x54427a85130356 0x10d421e85c513e6 0x16220d5c5ab0fa2 0x1d9c16b89ff044e) (w 0x27cc0a882d50dce 0x6ae2d587d10356 0x2804325c4f513a9 0x144c21a846b06d6))) (q (q (w 0x16224eac5ab0b8a 0xc16b86410c7a 0x275412382d50dce 0x16ac4f9864b0356) (w 0x78c01a87d102a2 0x5442e640038036 0x144c17186168357 0x1b9e12389e48c7b)) (q (w 0xe23380030ed5 0x1dae0b8816d121d 0x26424eac4870931 0x27d41e283c905c6) (w 0x27fe1b984ae93cb 0x9a45024a0b86de 0x9601280ea940b 0x22d2506c487092d)))) (q (q (q (w 0x1272507c20d04d2 0xa22508c34f06aa 0x163c2ea4a138a4a 0x280c322868c942b) (w 0x13dc2ef4a1789ea 0x15f42ef4a1989f6 0xe20b80029437 0x287613c85b30bc5)) (q (w 0x125a17ec2fd06e9 0xebc2ba437586aa 0x288618184be943f 0x134c18183af0641) (w 0x2896120829e9447 0x10f4234836d0bbd 0x281e27a8a06944f 0x1454514c1510b8d))) (q (q (w 0x28b613c829e9457 0xb624efc1d713bd 0x9dc14f4a2f8052 0x21a45154a31848e) (w 0x1ac1e248698a2a 0x28ac22086269457 0x119c019875f0dee 0x28d622084669467)) (q (w 0x3400b80130cfd 0xc20b8a32946f 0x6ae0a981aa8007 0x2436134870d1219) (w 0x178a519c4310f89 0x2e45174a3984ea 0x275e3a789d6945f 0xf624dec2691379))))) (q (q (q (q (w 0xd3430b4a3b8b2a 0x19e41cb46178692 0xf141dc80350c16 0x11ac233836b0c2e) (w 0x6c4d6803313ea 0x178a00dc4170006 0x9ec1504a3d887a 0x29062d985e0947f)) (q (w 0xb6a45cc5351171 0x5543164a43802e 0x82c01980ef021e 0x9d4112827d03ae) (w 0x78c3a482a30542 0x6c37b879b0006 0xd241a687c68c5b 0x1104120899c8f8f))) (q (q (w 0x267620e84670fa2 0x2916328868b0a2d 0x18b44ce89bd0f45 0x15ea001c0030036) (w 0x28b200dc2c91426 0x654321462d848e 0x3fc260499d8316 0x4c34a49bd8a92)) (q (w 0x284e3c18017001a 0x834516c28b0589 0x83414682c4948f 0x292447c80249493) (w 0x9a41068a05141e 0x292628985c4804b 0xf0a525c30507b5 0x28c1644a4d876e)))) (q (q (q (w 0x28c00d4a4f838e 0x6e2f881c7075e 0xbe2528c5350bbd 0xbd41ee4a538cd2) (w 0x12fc0c1814a94ab 0x14942c585b70986 0x1c5252bc5d90baa 0xc0c1924a598a8e)) (q (w 0x23144e54a5b89a6 0x244a4e5c211116a 0x174a11ac5bb046a 0x106c5004a5d8b6e) (w 0x110436c440b8816 0x22d446280ea94bf 0x14942e94a618422 0x29960a5886514c7))) (q (q (w 0x1722533c013145d 0x29ae20e8a6984ae 0x29b621e84350ca1 0x19ba535c5ab14d5) (w 0x81a537c43d086a 0x6cc0a54a718206 0x2e40fa4a73837a 0xbd41ef4a75817a)) (q (w 0xf7c2c884c294ef 0xbfc1828a4294f3 0x5c00986909487 0xd2424b4a7b8f62) (w 0x29fe108800294fb 0xe9c540c2ed064d 0x2a0e12a82a2874f 0x1232542c39f0649)))))) (q (q (q (q (q (w 0x11042f2448d8a02 0x2a2629b8a8784fe 0x21aa492c8471249 0x1d4463486b80ea) (w 0x3c003886b01d6 0x75c0bf82070206 0x29fc2d284d7020a 0x7da435c00307ca)) (q (w 0xecc443498f931e 0x2a2e2d587cc94ff 0x157a546c2110b45 0x2a3e24c890f020e) (w 0x24b2548c2f3063d 0x29ac3c44a938a0e 0x29ba535c86b0e8a 0x105c03284670c16))) (q (q (w 0x23140fb899300ea 0x239c2f48785132a 0x1df43c087570dde 0x29ac001821103ae) (w 0x17924cac86b0066 0x20244654a6b84fe 0x1d1427487850342 0x26564ca886b0006)) (q (w 0xa54ac3671425 0x26542fb84e911ce 0x14dc5474a978006 0x27c43c24a8f890e) (w 0x21ac20e877d152e 0x1b2422089ca952f 0x1e242f68269004a 0xc4ca8105152e)))) (q (q (q (w 0xdec2a7402590d6 0x272e0c78a3e90d7 0x11a251fc76b0541 0x19843454a0b9416) (w 0x12ba54bc51705d2 0x282e505836d06d2 0x11a254cc1990545 0x3dc1014a9b887e)) (q (w 0x2a7e23085fe953b 0x12c2550c2e70791 0x9442e34aa38a6a 0x13a42fb85a6954b) (w 0x2aa61cd8480954f 0x14dc3fa4aab88ae 0x2abe2f585a2955b 0x11ca558c3031211))) (q (q (w 0x17bc2e8447388de 0x2ad621883ce9567 0x15ea55bc51d0ba1 0x110435f4ab98a3e) (w 0x2af62f685a29577 0xba255fc3870641 0x1682560c6050cba 0x12e42604ac389a2)) (q (w 0x122c2514ac5897e 0x2b2626e85a0958f 0x2b2e265848b0941 0x2b22566c1011209) (w 0x132c2d04acf8bd2 0xf94181831c95a3 0x2b56271898495a7 0xb0a490c3e51241))))) (q (q (q (q (w 0x1afa56bc0a30376 0x2b6e2208ad99372 0x15ea56ec1790205 0x2a44794adf8756) (w 0x1024219846691e7 0x9540d582a295c3 0x11e4160847a8357 0x1202160c4530736)) (q (w 0xf12571c3e10756 0x251a1f8c3ed07e2 0x201a4a3c2c5148e 0x122c2cb48078432) (w 0x2b962d58588948f 0x11e2573c41d0fa1 0x125a574c3ab07c2 0x11fa575c2d705a2))) (q (q (w 0x12fa576c5ef0762 0x122c5104aef8602 0x2bce181832295e3 0xeac57ac3e10649) (w 0x1fde1f187f695ef 0x167a57cc19f0541 0x13442cf4afb87ce 0x2bfe265859e95fb)) (q (w 0x167a580c3e50b3d 0x128a581c3e30bea 0xb4c4954b058a3a 0x7b4251492b85ae) (w 0x2c261ae85d0960f 0x216a585c4550ffd 0x147452e4b0d8312 0x2c4624584a4961f)))) (q (q (q (w 0x1312589c5f31031 0x9544474b158606 0x2c5e1f285a2911f 0x168258cc1a10ac1) (w 0x152c2b9421b8436 0x2c761dd83d89637 0x11fa58fc3ab064d 0x2042590c431070e)) (q (w 0x17a42d04b238bde 0x2c9e2ca8204964b 0x126a594c0fb040d 0x13445924b2b8182) (w 0x2cbe20285d6965b 0x7da598c16301cd 0x5f42a74b33841e 0x3740ec81f4966b))) (q (q (w 0x20160d6880483b3 0x2cde1aa83ed0661 0x58459cc02901cd 0x17442c584a30942) (w 0x2cee2f4851d1022 0x12bc259817501e5 0x2cfe24587ea967b 0x4a1cfc39f12e1)) (q (w 0x52a4b8c39b0746 0x17542e88167045e 0x1ec40068a7a9683 0x1bb637681e694f7) (w 0xbea59fc4cf167d 0x23540124b4386d2 0x2d1e1f38aae968b 0x2d165a38b450de5))))))) (q (q (q (q (q (q (w 0x25d25a4c21102fd 0x52c338848d0472 0x2bc06a80f901f6 0x2d124bac1d70dfe) (w 0x81c4ba86db0422 0x21940fa88c503ee 0x75c05786ff1692 0x237437149758422)) (q (w 0x1c140a586db050e 0x25d456780e101ba 0x9d45a4886503ea 0x8440eb86ff015e) (w 0x22c438549759196 0x168a5a2c27512ea 0xf8c4b94b4987ce 0x2d3648e870a9697))) (q (q (w 0x232a5a7c9750482 0x141c4b54b45968a 0x38437b85f70e0a 0x2d1437182870296) (w 0x1bfc0bf80af1196 0x8440eb8b4f03ea 0x25aa5a8c9750e16 0x1b8c143814b01c2)) (q (w 0x5fc05788cb168a 0x75c5a781f50dfe 0x13a43824b538422 0x38437b8b530a0e) (w 0x5fc05782870296 0x25d438581d703ea 0x2d3c4658b5111ce 0x8445a286e30dfe)))) (q (q (q (w 0x2d16283849892eb 0x1c14494c9290df5 0x2dc05984df099a 0x2d4620287d0969f) (w 0x1bcc5a9c2e11201 0x1bec259802505ea 0x1c1427684d30db6 0x1bdc4b5849b0a0e)) (q (w 0x16241da86ef169e 0x2dc05880b50166 0x24a25aac9750b56 0x1c1405b80b309b6) (w 0x282c1cb492989da 0x134c34586fb0cda 0x68423487050a32 0xd44d6812d016e))) (q (q (w 0x154c3358468825b 0x10144b641318262 0x155c23285df0cd7 0x9a409887050ab6) (w 0x14141a8812d0dc6 0x126c24c843b006a 0x2d3c37b8003135a 0x2dc05889290db6)) (q (w 0xe5aa870b12ea 0x2bc06a811b128d 0x17cc134820d0dfe 0x1c2c50780030de6) (w 0xd434e411b96aa 0x1bfc05785f311e6 0x83408d86db025b 0xc3798b550e16))))) (q (q (q (q (w 0x1bec55185768237 0x1bdc24c84d30a0a 0x2dc05880b3169e 0x6240cf869d0762) (w 0x2d5438585ef135a 0x46c37180030de6 0x4c60d089ac8007 0x46c37180030e0a)) (q (w 0xc49486da8007 0x52c24688b68007 0x1bfc05780d501ba 0x75c11781f48237) (w 0x57409448b7841e 0x46c45b814b03ea 0xc37f80af00de 0x81c07d87c302fe))) (q (q (w 0x263a08dc20f03ae 0x4a445b814b02ba 0x3e408d867101b6 0x2bc103817f0f86) (w 0x83c00181d70dfe 0x1c2c1da8ae48237 0x2bc4328b4c916f 0x822494c2410dfe)) (q (w 0x25b607b89478526 0x83c0eb81f71252 0x1fc35d49298236 0x83c0bf46bb9252) (w 0x83c08d87709253 0x8dc463814a9547 0x2a8c33883bd00e6 0x1bbc40989290f86)))) (q (q (q (w 0x75c37f80af0d76 0xc9a08dc11b041e 0xeac2ba4237875e 0x1aee07f891e8ce3) (w 0x1a7248fc2410ec1 0x141424c4929943e 0xebc35d85750dee 0x67c382869d0a92)) (q (w 0x2c44d681890342 0x2a8e37d8a1f816e 0x46c36d8003143d 0x287e0bf820d0dc6) (w 0x1b6c10681310dc5 0xf842ff41318236 0x1a741d78579064a 0x6240cf82f50a6a))) (q (q (w 0x2cc4d684b30962 0x24a25a6c6e3016e 0x14744d68189033e 0x46c36d8003132a) (w 0x1bda494c20d0dc6 0x15c4282851d13aa 0x24a437985ef0162 0x1bec0988705169a)) (q (w 0x5fc10686ef143e 0x25d4001811b0db6 0x67c29a869d075e 0x2dc05989ad0962) (w 0x83437181310e0a 0x1b6c0bf8a1f0df6 0x147445b41318236 0x14144ea86f7116f)))))) (q (q (q (q (q (w 0x1c1434e83af0aea 0x6240d0819f0a6a 0x2d405989ad0962 0x1b6c00180b70162) (w 0x83437181310236 0x8343718aa302fe 0x46c36d800302fe 0xef444280168263)) (q (w 0x128c2508a2f05d6 0x19ac23349298a3a 0x17fc21d88650bbe 0x4c437f80af0de6) (w 0xebc2ba85350af6 0x1c140c480350d3a 0x1b6c37189ad0342 0x19ae4ba80030236))) (q (q (w 0x17bc4cacae50e15 0xebc2bd866b076a 0x2d437181a10e0a 0x26b40c48003016e) (w 0x46c36d80350d3a 0xed409689948cd7 0x1f0a096c0b7016a 0x265610685e304ea)) (q (w 0x16ac38589870bad 0x1bcc21d89950b52 0x19ac10687e3025a 0x1b6c09886ff015e) (w 0x2afc234466b8236 0x214c4e382f5093e 0x10ec4ca857f12d6 0x8343f1812d0de6)))) (q (q (q (w 0x4c400186ff015e 0x19ac282811b0db6 0x25ac28e870a825b 0x1a4a24fc5050b56) (w 0x289c2a283970cda 0x11a4233834b0bbe 0x22dc4b546938876 0x4b437181a10e0a)) (q (w 0x2dc05a866b0a0a 0x4b608d86db135a 0x19ae0a5828713bd 0x22de3f189c702ca) (w 0x127c38281a10dc6 0x26b409886ff015e 0x22da24fc11b0db6 0x22de05781310dfe))) (q (q (w 0x147438582570b8d 0x1b8c0d0870512d6 0x26b4282849f116e 0x17fa24fc11b0db6) (w 0x254c1f081011252 0xc0c2458a5b0a8e 0x1c2c25886fa8e17 0xebc2bd85750a6a)) (q (w 0x2cc37181a10e0a 0x2ce0c480b70dfe 0x1f8c4e380e10cd5 0x75c37f80af0166) (w 0x46c36d800312ea 0xf8419340af8262 0x1bcc17083ad0167 0x2bc37b80250936))))) (q (q (q (q (w 0x1a7409686ef093e 0x2dc05889ad006a 0xe08d86db0006 0x2be214852f0ba5) (w 0x253a05bc0e11199 0x8fa08dc0dd09ce 0x354090412d80da 0x127e21888fe8263)) (q (w 0x19ae2d5843b0bbd 0x76610c826103b1 0x2d400181e90dbd 0x35c09440038162) (w 0x2d61ac83268163 0x1692130c1dd0405 0x904419469d842e 0xd8c0b4852e8db7))) (q (q (w 0x85c27785a08a5f 0x1b8e1c384688dbf 0x2af2377c4e90b3d 0x93c0f546f3842a) (w 0x1bee20a88a68def 0x15ea37fc48b0fd9 0x1222382c5230752 0xf84585448985ae)) (q (w 0x1dc610787708e17 0x1bfa3f6c4f5166d 0x107c31e46ff899e 0xb061f082c08c7b) (w 0x26ca419c20d12a9 0xd2c52448a789ea 0x23ce2f988f2916f 0x1e2434c14f10d1)))) (q (q (q (w 0x185a03bc0770012 0x137459d40798696 0x1f1e20f87c68c2f 0x24241ed88470ef1) (w 0x253e06a8a0e9253 0x254e20384130661 0x299a438c48710e1 0x33c0f44955802e)) (q (w 0x25d60018ac092d7 0x15ea4cac2170b41 0x10141e249ad837e 0x239a50fc5d11367) (w 0x12342cb4a4989d2 0x2a8e336868a94cf 0x292255ec35d0bb1 0x13ac4ca4a498bd2))) (q (q (w 0x2b961d5847e9583 0x177c308853f0c85 0x7a42c081d303a2 0x2c2e001850b092a) (w 0x176251bc79d146d 0x217259bc52504da 0xc1e7807d05ee 0x2cee454846690bb)) (q (w 0x126c24b81570a31 0x5c00c4b4d8b06 0x2d3e3598013001a 0x2d5614682130411) (w 0x5d60b681750ac1 0x15742b08153114d 0x182e001860a96af 0x1722599c1d71665))))))))) (q (q (q (q (q (q (q (q (w 0x142c3144b5984aa 0xc24d849906a2 0x2d76181890696b7 0xbea548c0071521) (w 0x26cc23d4b5f8cd2 0x2d860e881e688f7 0x2d8e234834b08cd 0x246a5b2c5e90b3d)) (q (w 0xc381491b8006 0x217e001885e8e07 0x12302c0030c09 0xc30440058006) (w 0x264600189908c13 0x184230ac0030c29 0xc32146118006 0x191600186448c87))) (q (q (w 0x183a320c0030c81 0xc09b460f8006 0x279600189e4826f 0x18a2313c0030c4d) (w 0xc4ce46298006 0x273e00189ce933b 0x1bb250bc003142d 0x15043d440038006)) (q (w 0x17a456046ed8a7a 0x2d9e2668af09583 0x18a25b4c6110c85 0x81a0ccca010332) (w 0x133c2604b6b8f96 0x1c5a5b6c48b01f6 0x52a5b7c77d0192 0x163c2db820701ee)))) (q (q (q (w 0x344308863296e3 0x3ca5bac01d16e7 0x1a725bbc6410c6e 0x2aba34ec4ef07ca) (w 0x101c2334b7987c6 0x4c34c4b7b8866 0x2df63c88017001a 0x2dfe29183a50ae1)) (q (w 0xf625c0c6150661 0xd6c55e4b83877a 0x17642da842c957b 0x3240f44b858ba6) (w 0x2e262c785d0970f 0x2e2e2c984db0981 0x57e0b3815f0591 0x14f42ef836b0ab9))) (q (q (w 0x4e40a1826e971b 0x2e4610788b4971f 0x10ce21c84330cdd 0x82410280f710fd) (w 0xf9c3c84439842e 0x2e4e07d84c690ff 0x2e5651087cf0f05 0x2e5e28084ff09b6)) (q (w 0x1c845ccc0c9113d 0x28cc3dc4b97972e 0x2e5c20285d908fa 0xa94157827509fa) (w 0xeac2b84b9b855a 0xf1a5cec4fd09fe 0x1e0c1da887790ee 0x13f427f84cd1442))))) (q (q (q (q (w 0x2e6e5cd879d0a02 0x2e7e27e85030ba5 0x101420a85d90f71 0x13345ca4ba189fa) (w 0x2df45d08b970f3a 0xcfc19c84ff1736 0xa9415785010686 0x9d421d87c4972b)) (q (w 0x1acc0e387b0972f 0x44418784c49737 0x13f427f84a30942 0x12a43ce4ba38a02) (w 0xc3c08780c10192 0x13fc26084bf01de 0x1baa187c50109fa 0x1ec44a58ba58a0e))) (q (q (w 0xc3c26684d3146e 0xcfc19c85030e42 0x11fa5d3c4fd0686 0x1f3c202828d08be) (w 0x2e5c3c88563070e 0x1e0c5cf87b90a0e 0x2e8c3d88a21146e 0x6245d381c309b6)) (q (w 0xd0c19f833909fe 0x2e5415282ad0a02 0x2454263445f855e 0x2e5628084ff0202) (w 0x7dc2cb806f0cb5 0x196e2808503131e 0x196a5cbc3e11425 0x1ce415282a9172a)))) (q (q (q (w 0x199417d4b9588be 0x75c5ca4ba38cde 0x11aa22fc45f0e72 0xd45cd4b958726) (w 0xa941578b9e9737 0x284c5718790974f 0xa34369894d0882 0x1f142188a8b0f62)) (q (w 0xd0c15782ad04ea 0x117c3d38339067e 0x2df2157cba70f72 0xd0c19c833f10da) (w 0x13fc2b88387173a 0xf2222fc4df09fa 0x1ee425082e1082a 0x17ec2f8856f16fa))) (q (q (w 0xcfc28084fd08be 0x80a22fc3390686 0x14e4529456f81de 0xee425884b30c2a) (w 0x1da43fc83c70b06 0x7425382e10f62 0x140427e810f0182 0x19d41ca494d8e42)) (q (w 0x294e07782088ceb 0x117c1578189129a 0x12d24a6c2bf0f3a 0x28c3694a5594aa) (w 0x177c1208441058e 0x105429b85ab0fa2 0x1ee421685d0974f 0xce42818461174e)))))) (q (q (q (q (q (w 0x12c25d3c4fd0686 0x79c0e785850ade 0x90413487390a6e 0xb1c1208b509753) (w 0x2c842ef4b518f72 0x2d4429b85ab0ac2 0x2a41638ba90f72 0x2e5a590cba70f22)) (q (w 0x120423f84050f9e 0x15842ef83870862 0xcfc19c85370b56 0x12d25cbc7b10686) (w 0x18a433280f105f2 0x8941c4843514de 0x15842ef850d0a1e 0x2a2c49687d10cd6))) (q (q (w 0x1da427985370b56 0x1ee45cb8b7d1742 0x2c8415e82b3173e 0xd0c19f83390312) (w 0x51409f81cd055e 0x1c843ce845f0f62 0x143c314445f929a 0x2c861068738929b)) (q (w 0x5143dc890d173d 0x27542838b9a972f 0x277a5cdc72108be 0x294c0874ba7855e) (w 0x117c06482af0312 0x294e5d387390e42 0x3245cd8b9f0f71 0x294c15982bf0e42)))) (q (q (q (w 0x117e5298b2108be 0x20340f34a538426 0x174c120890d0e72 0x1ee427e81450a06) (w 0x2df42028b949643 0x2c8415d85f30bae 0x7045a784fd0a06 0x14dc19c8343067e)) (q (w 0x117c0e187b10f72 0x2e561c985609643 0x6242f98b9b96fa 0xd0c19f81c1169e) (w 0x70c3d885370672 0xe345c04ba788be 0x74c01e803b07ea 0x79c04a80930ac2))) (q (q (w 0x90448684050e72 0x51428185d30ba2 0x1ee43b484fd09e6 0x2d3c0c48b21174e) (w 0xce41a1833f0382 0x70c3d887b90a6e 0xf9c216403b88be 0x11fa049c3430672)) (q (w 0x1fc36980a716a2 0xe4c3c883e10f06 0x23fc2b08431070e 0xfd62d585bd0a6e) (w 0xe1c1c989170f21 0xce447f85610862 0x16ac2de85370686 0x70c3d88a5307ea))))) (q (q (q (q (w 0xd0c19f81c1169e 0x624157845f0672 0x17e45cd43f58076 0x14dc1a1833f0672) (w 0x219c01081ea922f 0x11343e787f90b86 0xfc4327867d0136 0xe343ce811b0e72)) (q (w 0x24b42b085070a1a 0x17f423088ff0bc2 0x1da427e84f3122e 0x1ec42d585bd0a6e) (w 0x294c01d83f50576 0x117c0e081c3169e 0xd0c19f83390312 0x46e05484828077))) (q (q (w 0x120421883b5079d 0xbd40e683ad0152 0x2e7426084bf01f6 0x28843c18145027e) (w 0xec3d384ff0a02 0x1e0c46c84be8383 0x1e9c27f85011442 0xd0c0e08b7d0076)) (q (w 0x1720e0c339067e 0x277c39c405d808e 0x130407d8721061e 0x13fc15785010312) (w 0x7060e0803b0f4e 0x2d7a187c0a7013d 0x9044f5438d8c2a 0x283c10688b50f72)))) (q (q (q (w 0x43c43e80c10e72 0x1ce45d287b887eb 0x824159820d0ba6 0x13f40c483f501de) (w 0x1ec451b8503055e 0x136c26984cd0e42 0x1e9c1a1833f0672 0x8220e0c1c10076)) (q (w 0xfd60e082af057e 0x21f422fc8b50e71 0x43c06084cd146e 0xfd407781170e42) (w 0x1e9c15f82bb0312 0xcfc1a181c10076 0x105433a48d98672 0x19d63b484f3081a))) (q (q (w 0x73c0f480c10945 0x13f44ef82050e72 0x32422f49178a02 0x245c51b810f0182) (w 0x62439083f501de 0xabc0e082bf0576 0xce419f834311b2 0x13fc280881c8383)) (q (w 0x1e9c46c81c1055f 0x2ce4250403b8076 0x13f409f81c18946 0x101423542bb8a02) (w 0x134c26d81ca857f 0xcfe01d8145027e 0x1e442fa83b10ae1 0xec426874e8687))))))) (q (q (q (q (q (q (w 0x15c42f787b904ae 0x72c27f84fd0762 0x4fc01d81c90e9e 0x140425f43f5828a) (w 0x26441e1445f89fe 0x1da4279843d08c6 0x1f2413e8692903b 0x1e0c21d88530afe)) (q (w 0x164255830305ea 0x72c1fa87910aa6 0xec3a7813f0392 0xfd619f845f028a) (w 0x117e27e85030ba1 0x5143ce87fd0945 0x1a4e28084fd0292 0x16923fec24f0e71))) (q (q (w 0x20e41ec484d87ce 0xfd419f82ae90a7 0xec457874e867f 0x22be20283c287eb) (w 0xa8c01d824f0e9d 0x236601d874f0312 0x245e10781d70405 0x83c529c1d7040d)) (q (w 0x126246cc8d90e72 0x217a590c15502b2 0x1ee25a8c1d103a6 0x1d3c0c485e9111a) (w 0x51401d813f0396 0x10544554b5f8e72 0x8445af859e9737 0x15c25afc8d90b4a)))) (q (q (q (w 0x13f427f859d075e 0xec09f81cb0392 0x22ac39c459d828a 0x17a43dc8a53082a) (w 0x13f427f83af0ae2 0x4fc0e581c90e9e 0x2d7c2ce81450076 0x13f427f834311b2)) (q (w 0x4fc46c81cb0392 0x8821a1c1450076 0x1676105820903ae 0x62415088ab84ea) (w 0xec3a7834311b2 0x1d3c0eb87fc8687 0x9d410548d98076 0x2e76318864096bf))) (q (q (w 0x2e9e2d6840d0b89 0x4fc0e585531265 0x13bc1a1803b028a 0x9444a54ba98686) (w 0x252e27e85030482 0xec5d488ab07e9 0xa7446c820687eb 0x6241fa811d12be)) (q (w 0x47601d874f0686 0x13f408b81110945 0x1721a1c11d0a02 0x2e4439c405d814a) (w 0x6241518241049e 0x2a4408141118222 0x123c4b482f50eca 0x47407787a70672))))) (q (q (q (q (w 0xfd61d58145067e 0xb8417a88830965 0x1e7426f8b1f064a 0x47407783ab07ea) (w 0x1e721fac33f0f4e 0x72c29b890f0686 0x51409f83f50f62 0xcfc3d3811d01de)) (q (w 0x44408e43f58076 0x1b4a088c03b0e9e 0xf843c1807f00ba 0x7240e583b107ea) (w 0x4fc19c802d0076 0x5140888103000e 0x72a02ec33f023a 0x51409f811709be))) (q (q (w 0x1e4208bc11d0076 0x2164251405d80ba 0x140427e86930e42 0x123c08e80ef0312) (w 0x72c1a182ba8397 0x14ec3144117822e 0x254c2ee84668397 0xa840bb82250c8a)) (q (w 0x1c8408780c50546 0x6243b484f30222 0x1744b4890f06e2 0x45c3ce803b0e9e) (w 0x474077833f0f4e 0x17645185d68077 0x8543a7894b1095 0x85c39088e70e72)))) (q (q (q (w 0x44415d879c8223 0x4462d088e7042e 0x1e442f687d70f71 0x1e0a08bc1110bf2) (w 0x85408b811d930a 0xce621d875c822f 0xed419c88770f39 0x13fc56287a709fa)) (q (w 0x1e442f487b10a02 0x47608e81110bd6 0x1c8419cc24f11ad 0x1ec410882170e72) (w 0x44408b874f0bd2 0x184431c411d823a 0xd0e1c3846a867f 0x118420a86010aea))) (q (q (w 0x44401d84fd09fe 0xfd608e87b9022e 0x84429dc5a510fe 0x1a4c10b82ba8d27) (w 0x85c39042bb8f3a 0x1a4c39c82511312 0x1ee429d81170e9e 0x1e442fa87b1023a)) (q (w 0x14ec15d811107ea 0x7aa08bc4d70223 0x24c2d1411d8182 0x17b428184fd0ba2) (w 0xaee49981108127 0xfd62d5843b11fe 0x1ee41fa8b170f05 0x45e08b87a70126)))))) (q (q (q (q (q (w 0xfd62fb89b10f61 0x45a29dc2751515 0x24e04987b907ea 0x24c3c885f91691) (w 0x45e47887388127 0x44404984e30f39 0xfd611286288127 0x1a4e08884ef0e41)) (q (w 0x7923aec8a3173d 0x73c39c80c9049e 0x179413a82051196 0x1e74049874f0d26) (w 0x1e9c15d853709c6 0x1e0c21d811109ae 0x216621885e48ecb 0x3bc429c95f10a6))) (q (q (w 0x1e74012873910fa 0x1d941f285370796 0x24c3a786930342 0x135c3d384e30576) (w 0x142431447658222 0x2abc3c848778a16 0x2a4c3dc487f8eca 0xaec0d087a710fe)) (q (w 0x135c34980930e9e 0x1e441f3879d0222 0x24e08884e30eca 0x8741374693842a) (w 0x2e7c3498149027e 0x4fe08880930b36 0x444049859b0eb9 0x1d3c09f87210342)))) (q (q (q (w 0x24a088c2bb0d26 0x84439c413f842e 0x1d3c15d80931126 0x1c8408887b90d26) (w 0x3245a24093827e 0x9040f34111890e 0x52601a86b2827f 0x15cc27683af0e42)) (q (w 0xec27e84ff0aee 0x28ca2cdc7b10577 0xe1c4f3469384ea 0x13fc01d85750ebb) (w 0x1ee42fd879109fa 0x1d963d8874f0be2 0x21fe21e85410bbd 0x74c455c0330c15))) (q (q (w 0x2366064876903d2 0x29bc337840908cd 0x3244ea851311b2 0x16ac43f876909e6) (w 0x1f1413a89de8813 0x102439c80250876 0x134c3ce87210f4e 0x1ee43b284df09da)) (q (w 0x166c2fd85f10f22 0x2a7a204c7b10e9e 0x2932289c5bd052e 0x183c3424765881a) (w 0x23c6308899c91b3 0xf3624383cd1679 0x13b42ba83ab0bfd 0xa5c01d84fd09fe))))) (q (q (q (q (w 0x144a499c0930b7a 0x94442545138126 0x28ce081820a9297 0x9d413f86d30e16) (w 0x1ce40eb88b1028a 0xf120a2c7211296 0x1da4279885d081a 0x1f40ea4a4d876a)) (q (w 0x293422184470ca2 0x18f41da894b0b12 0x18b401981450f06 0x16ac390876909e6) (w 0x126a0a2c7a7090e 0x32e065894b85ce 0xfc4526c4470661 0x1e740a287909523))) (q (q (w 0xeac2ba84df09a6 0x13fc49985130f22 0x10243d8803b09fa 0xd420541458b36) (w 0x13cc21d887b08d2 0x1e742438a0b0ed2 0x15d426987a709be 0x1ec427e84ff0076)) (q (w 0x19bc034860a8813 0x13cc01989bf03d2 0x27541a8840b8ed2 0x9439c80c910e2) (w 0x1e9c2438a0b0812 0x15d426f84d30f3a 0x1c8401d84fd09fe 0x5143dc85ef0f22)))) (q (q (q (w 0xebc0a444098f62 0xaec3d887210812 0xba41e341498f62 0x1ac59e84870577) (w 0x197c332860b05f2 0x1da42798a6f0c6e 0xc4209843b087a 0x10ec3c18a210f4e)) (q (w 0xebc23584690d66 0x13fc2768575070e 0x41401d850109fa 0x1ec43dc85ef0f22) (w 0x102427685728813 0x13fc3d881450292 0x29020a2c03b09fa 0x1e42b1414984f2))) (q (q (w 0xf8447444098a12 0x166e51586268a27 0x175c20280330f9e 0x9fc3b484fd0a06) (w 0x68415182a10482 0x1ee23d8c1450e42 0x1c840d087b111de 0x161c50f47b1828a)) (q (w 0x2e5c39c8b9f027e 0x13f428185bd0be6 0x18a411287fa91d3 0xd2c01a86749267) (w 0x23a448e87b88ceb 0x103420f83f4943f 0x14f42ab85c50b8e 0x1da427987c50bbe)))))))) (q (q (q (q (q (q (q (w 0xfc431443f58b56 0x2a4e3b484f3044a 0x13fc2238b670f05 0x143420f85c4953f) (w 0x2a4e549891c955f 0x18a25a2c9b90e71 0x287c2e1822513f2 0x1f143b484f30a1e)) (q (w 0x16ac2ef853d0a7e 0x27e60a288e90f72 0x5142e286750ac5 0x19d428689f88ceb) (w 0x1ee42d585df0a7a 0x1e4233ac14511d2 0x26441e249f9943e 0x1da427989f90b86))) (q (q (w 0x1e443a788e90f72 0x287e21185c493f3 0x23a43dc85ab13f2 0x27e63c8874f0066) (w 0x2e7e1b5853d0ac1 0x19d45cf8aaf13f1 0x1d3c47487b90b56 0xa1233ac1450f22)) (q (w 0x1ec433a49f98caa 0x160c23d46758e42 0x1e9c25783ad07c2 0x111c1b78a9f0f06) (w 0x14343ce87fb1526 0x1acc05485070aae 0x6341fa84310346 0x1d3c47487b9032e)))) (q (q (q (w 0x1ee42d58a1f028a 0x19d43c8874f11d2 0x268a1fac7210f62 0x9e413e846b0c8a) (w 0x26fc12081591742 0xa5c15186030542 0x11842a9876909e6 0xf1223dc093028a)) (q (w 0x11942aa85df0afe 0x212c39c4675828a 0x123c469843b004a 0xe3c433881c8f63) (w 0x1ec4469843d10da 0x1da427989bf0066 0x32420547b1828a 0x10f421d80250e72))) (q (q (w 0x514247850911a6 0x229c1c7880a8817 0x101433a8435087a 0x9040ac840b0bae) (w 0x1da427e85030f62 0x2d82205c7b9028a 0x945208739044a 0x10d421e843b0c52)) (q (w 0xfd23d8c76909e6 0x14243d8480b88d2 0x11aa3d8c145091e 0x10f43d88b5706aa) (w 0x155c2ad880b086a 0x1da4205818d032e 0x102e0a2872107ea 0x156e01286eb0e71))))) (q (q (q (q (w 0x10ec3c18b670f3a 0x13fc49687a711a6 0x16cc31447b1828a 0xe242ac85df0b62) (w 0x11a43b484f3071e 0x5143d88197031a 0x156e247855a9017 0x157429b8b670f4d)) (q (w 0x2d1227fc14509fe 0x18a4520822516c2 0x1e7427f838f0ab2 0x11043c186d30ab6) (w 0x202c21a843d0876 0x6840c681970e9e 0x5143b484f30f62 0x102e39083f50816))) (q (q (w 0x1acc3fd80a31351 0x1d3c23583930aaa 0x16f42fe803b08f6 0x1f44120855308c2) (w 0x105433a84410da6 0x24ca23dc093028a 0x10f423d818d0aae 0x10543e88675086a)) (q (w 0x1434287876909e6 0x102c2d588a5028a 0x17121fac72107ea 0x1852205c5ad07da) (w 0x136c157447b80fa 0x13fe29b87a7055f 0x143e1fa81450ac2 0x15564af820f0ff9)))) (q (q (q (w 0x24b4487834d0a35 0x3bc07d87a70a6e 0x1914346850f0aaa 0x51427982a304a6) (w 0x143e13c827d07ea 0x84c16288bb027d 0x1ce401dc3f50076 0x143c3a785f3172e)) (q (w 0x176209fc7b904ea 0xf140f384050482 0x2e5c39c87c91076 0x4fc150874f0be6) (w 0x143e3dc879109fa 0x1f0a2aacb770961 0x74c3054557841e 0x1da44cb81e7003e))) (q (q (w 0x9e432085570e72 0xfd427982750532 0x156e0a281910336 0x13fe1fa84ff0bc9) (w 0xea2adc55b028a 0x18a233ac5f304ea 0x14f41a786b382a2 0xf142d885b303ce)) (q (w 0x178c41d85e5078e 0x1ce44fb86750f92 0x156c3a785f3172e 0x5143b484f30a1e) (w 0x1e9a287c7b90f22 0x143c1fa82af155a 0xabc1fa450f828a 0x156e0a9855c855f)))))) (q (q (q (q (q (w 0x3cc31d89a30ac2 0x16cc258817316ee 0x23fc29b857d0b62 0x1da427982af0f4e) (w 0x51428783f5020a 0x140c0cd805c8a1f 0x104c31444fd89fa 0x51428784fe8c77)) (q (w 0x143e10982ca89ff 0x19d603e801f0c29 0x8400147218662 0x66c39c899703d6) (w 0x4fc13e85570532 0x5143b484f304ea 0x204c32d413f87ea 0x9043fe820f03ae))) (q (q (w 0x4fe1fa813f053e 0x264222fc5f308bd 0x227c010809106a6 0x117c20283c50792) (w 0xa34369844b0132 0x17cc5cb87390076 0x1da4279813f0e9e 0xee3c887b909fe)) (q (w 0x140c0eb8a7f0b2d 0x2d8432140998a02 0x158453682410322 0x118c2098ba109fa) (w 0x13fc3b484f3080a 0x5142a980930c06 0x2642049c461052e 0xf2444f838f0042)))) (q (q (q (w 0x14dc049846b078a 0x1e9c3b484f3087a 0x26439c84ff055e 0x29dc25a4093828a) (w 0x14dc10280ef0b2a 0x1b4c3d3828d16aa 0x84c3c18441055e 0x13fc21883f50876)) (q (w 0x1ee4049874f028a 0xeb423f403b8076 0x26613a829e8127 0x157209fca99006d) (w 0xabe28685c50696 0x2ca42ab853b0f4d 0xfd40a2820f03ae 0xec2d581170076))) (q (q (w 0x9f413c86428077 0x516146850e822f 0x1c0a1fac92f0f99 0xcc222fc1eb0186) (w 0x3bc25a44f386e2 0x13fe1d8857689fb 0x23fc280c57d0961 0xdb431445038a6e)) (q (w 0x155e4e884688a1f 0x196e0b981770961 0x1582369c1590ac5 0x2d0c17d870386e2) (w 0xf3c03e86090cc6 0x11ec1984739876a 0x193a3b4c4470e9f 0xf3c17d8663081e))))) (q (q (q (q (w 0x1c0a17dc9ab076a 0xed41e782fb06d2 0xfc45cf874e85f7 0xa8c12981168e07) (w 0xf3c16987388f07 0x1c0e3818791876a 0xf141e3834f05a2 0x1e423cec9ab076a)) (q (w 0x186401b81a5173e 0x108430a86090662 0xf1c03e801f081e 0xed4389871f078a) (w 0x1e9e30881168f23 0xa84151807d04a6 0xa723d8c7af0ede 0x1ee60ea8229044e))) (q (q (w 0xdd617183750785 0x13ec09a863f0b11 0xcc42218a1c8c7f 0x243c27b85410c86) (w 0x1a3450189d5020e 0x62c0ca847b0c22 0x281c084890e8ffb 0xbdc4ff480b89ee)) (q (w 0x1431f833110ba 0x103c03e800588f6 0xd3c16881e3090e 0xed41e382e7078a) (w 0x20761b887f48c7f 0x134025809d1465 0x1abc052806115da 0xeac47d87ad006a)))) (q (q (q (w 0x18fc3c686cf03ae 0xed41e2840500fe 0x182431a83cc813b 0x1c74207807d10ba) (w 0xd3c168809d0e3e 0xed41e382e7078a 0xb4403e87fc813b 0xf1c17383c5069e)) (q (w 0xed400243cd876a 0x10343fec07d000b 0xd3c1688487079a 0xed41e382e7078a) (w 0x15b445185d8879b 0x23ec3d685ef013a 0x1014247859909e2 0x18fc3c683b5078a))) (q (q (w 0x29455a8aec813b 0xd419086af05ea 0x10141d588fb0f5a 0xed41e283c705c2) (w 0x1ea22b6c07f0d9e 0x1e3404e856d0f3a 0xed41e382e70c7e 0x1f450e88f0813b)) (q (w 0xc322b6c7a50862 0xc84030837f0096 0x2bb447a87ac86ff 0x1e3436780a50ada) (w 0x67c1e687a90d5e 0x1fc0f1809d0342 0xb9c1e282d1080a 0xfa204ec3b5078e))))))) (q (q (q (q (q (q (w 0xf3619183210756 0x15b62f787b7022d 0x45a452c6b1022d 0x2b9445280a50da2) (w 0xa8415182530ada 0xfa411b86aa8adb 0x10c430880350ada 0xf3417a83cf00fa)) (q (w 0x101403f83cb0b32 0xf1c16882e1078a 0x43a1f4c4d3076a 0x13e4249864302e6) (w 0x8942e082550b12 0x184415082a30f72 0xb441e283e900fa 0xfa61da83c705ce))) (q (q (w 0x1ec22b6c7830541 0xdbc40e45c18f3a 0x78c1f485c08f07 0x12ac1da83c705ce) (w 0xf2c17a83cc87d3 0xa7c115808e8b83 0xfc5038643048a 0x1844302861f021a)) (q (w 0xf141a782d100fa 0x67c1da83c705ce 0x2741f4818b032a 0x11a45a183ce813b) (w 0x27646a809c8457 0xd3c168840f0ff9 0x121c1da83c5078e 0xf3c23d8a9087d3)))) (q (q (q (w 0xd3c16882e10b82 0x1c7c1da83c5078e 0x17062cc871d09a6 0x18fc2e087030e45) (w 0xb9c1e2834f05a2 0x27438f83b5078e 0x78c1f485c08c3f 0x2741da83c705ce)) (q (w 0x12ac278837e87d3 0xb8424783cb0b32 0xed41e383ad0312 0x1c8c0d286a1014a) (w 0x1c8c3c8807f0d7e 0x27438c861f07d2 0x10cc3e0822a86ff 0x11ec30586690662))) (q (q (w 0x1c7c1bf840700fa 0xb441a782e7013a 0x2761da83c5078e 0x16240ea82291075) (w 0x1f40f183c507de 0x184400283b5090e 0xed424380cb06ea 0x752115c07d03c6)) (q (w 0x17bc3a841d58452 0x27dc43287390baa 0x1d1c2f2828502d6 0x1b2a1bfc03b0dca) (w 0x16cc1bf8b131372 0x27420b85df0b52 0x19541e2840500fe 0xb9c1c683710c12))))) (q (q (q (q (w 0xf3c115807d078e 0x27ec3aa437f876a 0xdc41bf87f507d3 0x2741e382e7071a) (w 0x1fc03e83b5079e 0x11ec4a9422b8456 0xfc43a6876886ff 0xed41e283c7069e)) (q (w 0x281c0608a0e8867 0xd3c1f884330ed2 0xed41e382e7078a 0x1da447a87b68867) (w 0xfc41a782e70866 0x2741da83c5078e 0x8ae1da89af0456 0x274388807f15b1))) (q (q (w 0x17cc4cd409d8456 0x1f44ba422b84d2 0x16a42ef443385a6 0x16bc2e345c18bae) (w 0xb342f986ca8b5f 0x187e134820d13c2 0x18fe36c820d1301 0x1f4381c2d112e9)) (q (w 0xd3c04e80330e73 0x1e461da83c5078e 0x1f43cec01f12e9 0xd3c389809d0f63) (w 0x1e441da83c5078e 0x3242e181ea813b 0x207419847918dd6 0x179a3c8c7910e6e)))) (q (q (q (w 0x73c2c0820504ea 0xcc4064837103d2 0xf3c169874d0e52 0x202c19847b9876a) (w 0x15b23e0c2d3071a 0x1f041968a1d133a 0xf141a7840f0f72 0xf3c169847b0c22)) (q (w 0x1e741da83c700fa 0xd3c1e782d300fa 0xcc1da83c5078e 0x15b62cc809d0442) (w 0x17942ef89f713b1 0xc84269873b0ac2 0xdc401a86a3075a 0x21741988b430e6a))) (q (q (w 0x1fc39b8731081e 0x11ec334829705ea 0xb4c03e86090caa 0xf141a782e1079e) (w 0xbea3dcc3b5078e 0x190c207818d10ba 0x13d40ac81d10a32 0x1bac06481e903d6)) (q (w 0x184423d868d0f72 0xd3c1e782d300fa 0x1e741da83c5078e 0xd3c1e782d300fa) (w 0xbee1da83c5078e 0x10341a782d30f21 0xf1c1a782fb12ea 0xb4c23d807d078a)))))) (q (q (q (q (w 0x18a217dc3b5079e 0xb4c3fa8a1906e2 0x15b401982fa8a33 0x1cdc3b442fb813a) (w 0xf141a782d107e2 0x1da22b6c3b5078e 0xb441f886eb09ea 0xed41e283c7069e)) (q (w 0xf1c1a787390ada 0x27417d83b5078a 0x7aa17dc8d50066 0x13ca2b6c24d019a) (w 0x45c2f185e507de 0x15b423d83ef8c22 0x13ce03e834f05ce 0x1c7c38987110f3a))) (q (q (w 0x1c3c1e283c7069e 0x27403e83b5079e 0x103c1e2473985f6 0x134c1e64769876a) (w 0x1c8c585855c8f23 0x1c745a183710f22 0xf2c3b4885d0662 0xf141a782e10e3e)) (q (w 0x11ec33483cf05ea 0xed438783c705ce 0xbec3898599013a 0x10ce1a784328ed3) (w 0xb2441088a10415 0x14623c8c03b0be6 0x96c3fa87c502ee 0x9043c88727081a)))) (q (q (w 0x7a40f581cf03a2 0xa343b484330042 0x1fc35f8739014e 0xd3c20286dd079e) (w 0xed438783c5078e 0x27617d8719013a 0xfc452687130ce9 0xd3c38f8713013a)) (q (w 0xed417d83c5078e 0xeac18e409d91aa 0x137c2bd443389a6 0x17cc16645198a3a) (w 0x6844d5467584d2 0xfbe30a83ee8e73 0x208a3b4c0f10509 0x3dcc50312c2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,32038969460250520578260996),(2,2089330852627863005308288057360388),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(13,5132046387553528776555256953954449),(18,1026920227353051177),(29,235),(42,113260906021007),(46,9335178530961012301872),(59,1474709),(60,6778658893),(67,999901932284960910),(73,9445746397716004733073),(76,12818325564),(78,11275280471),(87,5192923331761425220963724221186220),(88,8560118009301302583429),(89,1044958823038189764),(90,1067480669532823748),(91,9335097462319832539309),(101,55531914207237),(104,10773348923201055662084),(105,10773348927599370608644),(115,810742502202318980),(116,1026919682631073957),(117,1026915284316102788),(118,1026919682631049348),(121,161631296618535),(122,161635054764071),(129,1035923583082487942),(136,4612194981816908029993),(139,1819512527936544812),(141,77379554481080115716956305),(142,11073454133),(150,75564874335441879278198931),(152,70124486754715918436475046),(155,1769972931565568044),(159,9740173637882791395332),(162,9445602257235738886303),(164,7382507579),(175,9445800424966601416864),(186,62127776063527),(191,12349513903),(204,152464114477142015958780054190553332850734),(213,68725651284013),(221,8633945523490613641361),(224,71335183677961894102401192),(229,18777597050402363529304283675741339692),(234,1819488887564034066),(236,1031430430090764457),(237,945855437886095507),(240,1139534964633067667),(269,1153058409375342773),(277,626466576952146184164456439976),(282,76171587928187214358814888),(283,1085495068042231953),(285,124258908332187),(286,12950091770787864870978),(304,104466155503782),(324,8633945526239057166495),(327,60480052568134),(343,563017031214809165),(344,794655),(349,1459221260352978948),(351,14831853648),(352,8302025743298712838329),(359,80273342496835),(364,887298196832829572),(365,896305396087570564),(366,950348591616016516),(367,124804368744580),(372,1459221259950268420),(377,125358017388676),(380,179226167328839),(381,92367097618473),(382,807170154837666518222624120846),(390,1035945575865442438),(391,8302034738402198544526),(408,15053020595190753755202),(410,923326993851793540),(412,62126769479721),(413,932334193106534532),(415,162182394429444),(416,986377388634980484),(417,14026547292),(418,119860593524899),(442,55531914543181),(447,32040113307020572119023620),(454,3763487110844775546884),(463,8781650092015765151889),(467,1044953874564259973),(480,119861130453138),(486,9150670555627845632196),(500,1135006620221702174),(503,17614177720932698090383635455135596548),(504,778331),(506,508967237945180222),(513,9335052421375286984858),(516,62129185595440),(517,68726725271643),(537,8892371098751481725124),(539,6510305311),(540,9187532495485310148770),(559,3911007014190737375273),(568,1013428127752831137),(569,9335178524913900683425),(571,8302034753797039472801),(573,224855966892036),(580,222108194734179),(582,15436906723),(584,4501496501875354673202),(591,122603734704231),(604,1121523314164293729),(605,6510092341),(633,17614319700280942255699056367027888181),(638,91816603738182),(639,77380144857966263972266129),(640,67627347927078),(641,62129319952422),(647,2251609936497483573855380341899308),(649,8302025743298779676831),(651,13429734148748914294828),(652,9445872508951535943856),(653,13429788191944442740780),(663,131957302001805),(664,1135039063399170220),(665,1135037413527748780),(669,105011749986407),(674,13503521126143398363182),(678,131957436235982),(679,131957436039342),(680,131407076245678),(682,272378848977474111987511558184),(683,15053052129185513586754),(685,508967236401504301),(694,55529699713069),(695,104465954127911),(717,414378449147510788),(718,1116998273456210086),(727,68726724984891),(733,138555311210682),(736,9335115471767988977758),(741,68726725247036),(770,213859440934916),(771,794692),(772,216058464190468),(773,218257487446020),(774,1121513967375269952),(775,1751958533056086060),(776,222655533957124),(777,3318039),(778,224854557212676),(779,76473745654667421699965096),(781,3252489),(782,3350793),(783,76471679349086047502598174),(784,3318029),(785,3318031),(786,3252503),(787,387345853850992644),(788,262470492037476332793191841836),(789,3350807),(790,8389140539),(791,3219749),(792,3252517),(795,3252519),(797,2150175606465544500002193808932908),(798,8389435469),(799,9298028307394639921182),(800,1783483730447679532),(801,1819512527466643500),(802,1842030525603495980),(805,8389484636),(806,14352044320389790793794),(807,14499618272979467206722),(808,14942340130748496445506),(809,3187007),(812,3350847),(813,56631426015279),(815,3252549),(816,3318085),(818,3252551),(819,3318087),(821,68726859505751),(822,3318097),(823,14610298737421724516418),(824,8892402629997261234352),(825,80273342496875),(826,76472859994754359898800288),(827,277330608913178154006057861136),(829,756685010740740136),(831,1026900988382969956),(833,864771401797632064),(835,1134987379439861884),(840,1080944183911415920),(841,14966841469),(842,963850593599782998),(843,1035908187637710950),(844,1008886589873487968),(846,16711868585),(847,1053969319149895852),(851,106114214781063),(857,2150158270771006118243477641109550),(861,1071984270167023791),(867,711649014467035166),(873,508950742452011053),(877,1153060607592603709),(879,17181909161),(881,14026547294),(883,68725651284027),(884,810728206269186100),(885,59380406329385),(886,131956831281231),(887,140754200436952),(889,139104932790465),(891,4362510372),(893,68725986787381),(895,127008962699433),(897,450401748809564164),(898,77380587593332632860598448),(901,123709487833223),(906,1117012568181407864),(912,32039855025576994484559938),(918,1044961022128554117),(924,62129588150313),(929,1085493419378933893),(935,32039855025576994484535300),(940,4362510384),(942,14026776673),(944,4362567711),(946,8389353540),(948,787360997186823931637027627038),(949,56631627227183),(950,1080990366486618164),(952,99517144924293),(954,1116972980930379896),(956,7785354754356472332420),(961,8389255239),(968,5132006769239592416186710917136544),(974,450401748809957394),(979,32038969482774016138821636),(984,450407796593696834),(986,77380144799411771899838671),(988,101162653900894),(993,12752191669),(994,8389378110),(995,8389271629),(996,6308913214),(997,1071984270166614182),(998,67077793439806),(999,753751),(1000,8389361724),(1001,15101255887),(1002,4362510386),(1003,8389402711),(1004,8744567407048492089396),(1005,1157564209166024768),(1006,1157562001754161216),(1007,9297884160865784561694),(1008,9150310206077084893214),(1009,8633945525140149616802),(1010,1153058408301527209),(1011,1049444273005002792),(1012,9335137996365948010692),(1013,1044962122311188649),(1014,15053034108739421585474),(1015,8338793068526037368872),(1016,1044962122311327910),(1017,127008090284242),(1018,8389509214),(1019,1121520016703504543),(1020,712772),(1021,8389509182),(1023,122060287959175),(1024,9334908288592877338778),(1025,136905372737720),(1026,8633945523490613698722),(1027,77380144655277889508679840),(1028,12818325552),(1030,7382745139),(1031,16711876777),(1032,9445872508951536042172),(1033,101167016517767),(1034,77380144655278989490192553),(1035,968383332164452484),(1036,9445872513898734166197),(1037,104465954054279),(1039,12752191635),(1040,633901773306272447823716139170),(1041,62129319952446),(1042,1053947328648847525),(1043,9445872508950931939516),(1044,8523292079546072055940),(1045,1071984270166769833),(1046,104465954103465),(1047,118761685827763),(1048,127555698237603),(1049,77380144839928223009882272),(1050,6308978750),(1051,77380587593335931865440464),(1052,14161477798),(1053,6308741171),(1054,77380587521269540660576461),(1055,557107),(1056,72846562326919316090921136),(1057,77380144857964063808397509),(1058,77380587593332631719485609),(1059,1507491),(1060,8389402677),(1061,55529364168745),(1062,136904768757944),(1063,8389492796),(1064,1017933926738911410),(1065,972895729361404014),(1066,136904768684213),(1067,5570527285),(1068,14966177854),(1069,4362469407),(1070,2150190462048247420010343839580164),(1071,2150190453584585897409895756611588),(1072,623994323983129723818510745796),(1073,76171182140357687318610089),(1074,9335106447525834768546),(1075,262473514794756239832709087236),(1076,68726255132717),(1077,131957436063918),(1078,794704),(1079,9335097462319832735940),(1080,463926291520200745),(1081,8633904988344181579924),(1082,137454121795771),(1083,2292182188181463838263381710028846),(1084,8707908163813707055186),(1085,6510313559),(1086,454892702644117542),(1087,67077122302031),(1088,8389492828),(1089,811076),(1090,1139534965237235890),(1091,794706),(1092,9445818464106941382829),(1093,5192920853161189796119410466488524),(1094,68723839246384),(1095,563017031214440493),(1096,8389402718),(1097,563012080190791721),(1098,62128917299217),(1099,70126147164355527422459996),(1100,70126147164337935236415580),(1101,9445602263833815408807),(1102,753715),(1103,6174449700),(1105,12684107824),(1107,307042076661112988414421516332),(1108,117658348167263),(1109,218257487634450),(1110,563017029805252677),(1111,14831730756),(1112,8389140542),(1113,454896551270432809),(1114,103366442524836),(1115,563017030409265229),(1116,16040583290),(1117,12752191539),(1118,7084360464604760604712),(1119,67627213692996),(1120,8389492833),(1121,4563836964),(1122,136901815607429),(1123,828761849185280148),(1124,136901815607460),(1125,16711663797),(1126,9335097462319832473764),(1127,55529699713065),(1128,1613906),(1129,794718),(1130,794711),(1131,62126769537065),(1132,1643872141999194156),(1133,1126004373065261210),(1134,62126769553449),(1135,963862685744357416),(1136,1040437078246555688),(1137,8389402655),(1138,563017031214735452),(1139,140754200363189),(1141,1044961022799618212),(1142,130299712094256),(1143,8389140528),(1145,76473192180267822750122129),(1146,1024087),(1147,1153058408905760952),(1148,9445872477612233072813),(1149,1024082),(1150,7674638264415596830865),(1151,67077793439838),(1152,614087781132905183266014265512),(1153,1121528813870391480),(1154,1121523316177813670),(1155,1013430327178879174),(1156,118761685827731),(1157,563012082607071268),(1158,869298644079460476),(1159,60480052568102),(1160,136904567431352),(1161,8412562077158187901096),(1162,109413756452999),(1163,104465752727718),(1164,131957435981998),(1165,33551491928950896100589612),(1166,1024060),(1167,12684107807),(1168,136904701567160),(1169,136904701649080),(1170,1035943925121351814),(1171,62129320009766),(1172,7969961822626411520132),(1173,7584145475),(1174,62129655570480),(1176,9445872500154570481824),(1178,77379554463065167451390111),(1179,77380144799408473029337248),(1180,1024053),(1181,563017031214735420),(1182,6644547646),(1183,1121523316177961144),(1184,633896029395852146902847185041),(1185,633898146528692006746722680992),(1186,1040435979876712623),(1187,101166815166623),(1188,9445872513900143747260),(1189,55531914166277),(1190,20771479616327491572077834781940203566),(1191,1139516820744937641),(1192,9445818464106740195504),(1193,15053020599040051101762),(1194,8634058124478226407589),(1195,77380587570812985120686244),(1196,8633941018791743078548),(1197,76473819410093777517641890),(1198,1044962121640181895),(1199,12349390911),(1201,9445602261634255282336),(1202,1080943079768596521),(1203,1024065),(1204,56631627399206),(1205,55528894382085),(1206,101166815191199),(1207,1548413),(1208,1053966022494265479),(1209,1121520016770474165),(1210,3689691126251170971652),(1211,1220743),(1212,1085495068914893005),(1213,9335106449725394895010),(1214,138551150149807),(1215,1071984270167023814),(1217,8855301925678172479529),(1218,136904768676024),(1219,14831853662),(1220,4612194980714644938793),(1221,16040017982),(1222,792721505079361617),(1223,846777897163571333),(1224,3911083585281550991364),(1225,7584096333),(1226,140754200363177),(1227,4563894325),(1228,131399223705648),(1230,14905446628855839596585),(1231,495455339417157668),(1232,6510305342),(1233,123314603042287727034376258),(1234,508967237811044429),(1235,138003206561990),(1238,77380144848956864553394321),(1240,68727060865121),(1241,1810514),(1242,1153060605445120093),(1243,106115221569695),(1244,12953493663),(1245,1116998822607650846),(1246,1085495069049110703),(1247,794715),(1248,10847144908894574551076),(1249,1153060607593251003),(1250,4501460462632102674469),(1251,106115490029732),(1252,9445872506200004501598),(1253,35737282273297),(1254,67),(1255,218257487634463),(1256,15053052129185513480258),(1257,62129320009798),(1258,59380540940324),(1259,981897982156210240),(1260,11732683208822041722910),(1261,15089990630237180117022),(1262,563012082607079492),(1263,12953567413),(1264,7121289988699447361695),(1265,67076518010911),(1266,477437092013129732),(1267,8389402704),(1268,9298185939425354850368),(1269,68727060865084),(1270,8389361723),(1271,68727060791341),(1272,68727060865116),(1273,8187682863),(1274,753731),(1275,6308634671),(1276,14462535618802949144606),(1278,307042983687519092713074475052),(1280,277330608654923736974124138512),(1282,139101174407316),(1283,7181475876),(1284,1139542110049312935),(1285,56631426293839),(1286,59380540940356),(1287,139101174407332),(1288,55531578957860),(1289,981902380337037398),(1290,1153060607593250995),(1291,307042983687456031321362907180),(1292,876638),(1293,7382786142),(1294,6308765755),(1295,8389607532),(1296,1071984270166999255),(1297,1085494518219309201),(1298,12684107838),(1299,8188076111),(1300,563017030878765101),(1301,753683),(1302,9445602263833815417007),(1303,108312969494662),(1304,68723839295519),(1306,6510313503),(1307,1026940575633997924),(1308,12818792542),(1309,122060287959219),(1310,67076719501374),(1311,463926291318947887),(1312,7382483003),(1313,70730204196258027511496836),(1314,2271899778577775274351287710793772),(1315,1126026915805282482),(1316,139104932995253),(1317,118761685926023),(1319,77380144655278989489987729),(1320,16040018014),(1321,12349513894),(1322,8191327264451435749414),(1323,42540427911504861461869535566367260834),(1324,74962293223237856001622136),(1325,1085494518286573776),(1326,1153060608666992827),(1327,1134993975838253151),(1328,9187505472788638302376),(1329,9445872513900143411373),(1330,5192923331761462141452026243301538),(1331,1126026365982359730),(1332,68727664771137),(1333,60479448293407),(1334,14942340134597927993410),(1335,14610298741271156064322),(1336,8486331034106043105414),(1337,8892384591956164354210),(1338,103366442524835),(1340,8560329703775375245478),(1341,1080983771162443888),(1342,486444291670548557),(1343,1728609),(1344,1044953874766078085),(1345,68723839205421),(1346,1044953874698911889),(1347,60479649619999),(1348,508963389251788831),(1349,68727060881470),(1350,140754200232117),(1351,508966138433806377),(1352,15053020597940136804418),(1354,981902380201853007),(1355,33853944789819434383802372),(1356,35738154803217),(1357,53331683303455),(1358,855785096216961193),(1360,6778748933),(1361,2990417),(1362,563017030878896181),(1363,1121528812863496376),(1364,9445746397715736682656),(1365,9445746394416597434527),(1366,68727060881502),(1368,127008090284179),(1369,9335178533710866424028),(1371,9445872513900143747292),(1372,77380144830940816776732848),(1373,756691605327175720),(1374,1153060606586691772),(1375,127556637982801),(1376,139104932995241),(1377,1153058409979633848),(1378,9187550532977523703905),(1379,1062977070912282788),(1380,1153058409979617464),(1381,1121526065091354820),(1382,1121523316177813639),(1383,1139547611097505976),(1384,1153058409308528824),(1385,9187523510828929777860),(1386,136904567349432),(1387,4746561749540568281227065086435473),(1389,7121258456349928054824),(1390,1035925232349929606),(1391,9445818463007429894320),(1392,68725987041367),(1393,9445818456959444770976),(1394,9445818456959444811936),(1395,8389402684),(1396,9445818456959444811991),(1397,7248584771),(1398,76473450434700800018350225),(1399,1071984270166999247),(1400,1071984270167023831),(1401,1044962121640239300),(1402,1044958823038189766),(1403,1085495068646367430),(1404,35738288988177),(1405,140754200363233),(1406,1153058409979633880),(1407,1153058409308528856),(1408,140754200363223),(1409,1121528813937500375),(1410,9335137996365948010660),(1411,71335183677961894706487477),(1412,9445872513898734264517),(1413,2292182188181463856272832417144836),(1414,11878801439),(1415,9445872508951535780027),(1416,1044962122512498852),(1418,1071984270166909094),(1419,140754200223928),(1420,508967236401635369),(1421,77380144848956864486310063),(1422,122060489294039),(1423,1085495068646375620),(1424,55531914371117),(1425,9335137994716412084412),(1426,1139547611097530552),(1427,14161526968),(1428,127005942497449),(1429,90716488089668),(1430,1139547611097522360),(1431,1139548160517439581),(1432,810740302977540228),(1433,103366241099924),(1434,131957436039345),(1435,9445872508950931742893),(1436,887308094182588581),(1437,117658348167260),(1438,1324114921872998440),(1439,127008962560169),(1440,633901773896631326170330546338),(1443,139104932864184),(1444,140754200305848),(1445,1121520016703365301),(1446,110016824881920224040419396),(1447,981897982155816976),(1448,2150190453584401461496005454520324),(1449,614087781132905183266014036037),(1450,106114214838431),(1451,2515298598550835422096582739853378),(1452,563017029805154349),(1453,18777495625973433720823837405930176548),(1454,1040455223679320279),(1455,11946737727),(1456,4027015221),(1457,6510329933),(1458,1139547611097530584),(1459,130857387729111),(1460,32038969451239472898392068),(1461,1071984270166655142),(1462,130857387729065),(1463,8412679160296561352741),(1464,76473819410093776913637538),(1465,30225580658763835348500484),(1466,3689646076509257244690),(1467,3910970977696532987943),(1468,1139547610023649464),(1469,6510305367),(1470,1008926177124515936),(1471,9445872508952140120269),(1472,32039854985043497655091204),(1473,122060287959187),(1474,9445872506202421297340),(1475,55528894382121),(1476,1153060608667254963),(1477,1071983716921057446),(1478,67077793480783),(1479,105565801316527),(1480,103366241099940),(1481,1071983720075411625),(1482,508967237542346769),(1484,55531511652393),(1485,68725986828341),(1486,1319612968828518444),(1487,62128782958640),(1489,32040297760945562395926594),(1490,563012082606710825),(1491,8389492827)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130a3e0c03b12b5 0x28e410247fd8202 0x2ec0a5480b8b52 0x81410382870516) (w 0xdc42ae481d8076 0x22043db48a186d2 0x16cc4f148a589ea 0x1e4650a879091d3)) (q (w 0x1942478c53f0bc9 0x20ec2ef81d506e2 0x178a0eaca190b02 0x1902497c5b3044a) (w 0x19ba499c197031a 0x19024adc41f081a 0x25d213bc27704f6 0x9ee1e283c7069e))) (q (q (w 0x255a4b0c02d0205 0x14744088241023a 0x1a263058688823b 0x7aa4bac0231661) (w 0x1cc24c0c0c304b2 0x266e3cb8747141e 0x26a639885ef0e75 0x26ae17486610c65)) (q (w 0x12824d7c58b0941 0x14ac07349e38992 0x278e24589e293f7 0xa220a5c03b0295) (w 0xec34f42898076 0x21ce01d88728d3f 0x1f8a430c03b10c1 0xec44547e38076)))) (q (q (q (w 0x20ce01d88329117 0x250a412c03b1049 0xec4a049438076 0x25ee01d897a9283) (w 0x2562432c03b10c9 0xec00649598076 0x208601d8820801b 0x4a0ddc03b0375)) (q (w 0xec00b40138076 0x6e01d801a802f 0x29924ffc03b14ad 0xec5394a038076) (w 0x28ce01d8a42942b 0x23ca51cc03b15ad 0xec5a048f38076 0x201601d88049487))) (q (q (w 0x25524b8c03b12e1 0xec21c49558076 0xee01d8b708873 0x2702526c34908d5) (w 0x17ec4194a5782aa 0x29ce00686e894cb 0x2292248c5bf0921 0x5c34345bf8846)) (q (w 0xe8c1cd8971001a 0x5c009869692e3 0x41417d4a77801a 0x2a4e0e1814485f7) (w 0x29ca54fc0f70fc5 0x2012539c0170026 0x5c33d4aaf84c6 0x16dc0574ab5801a))))) (q (q (q (q (w 0x23e4402882103b2 0x9a433a8807035a 0xb1c1438804815f 0x20144b142c7859a) (w 0xb36163826312f6 0x27233ac3590ba1 0x133c5884807841e 0x90c126864291f3)) (q (w 0x3bc4b487ac92c7 0x2f405c81f895af 0x2b66243849a83f3 0x1b1a588c4ed15bd) (w 0x52a589c0150016 0x2e42598c1af0372 0xa440a54b4181ba 0x121c59e4b438526))) (q (q (w 0x5165578144968b 0x201e40382130e51 0x136c173885d0e95 0x17523f3c3b50fce) (w 0x16b41fb4aaf90ca 0x2e5e010827a96e3 0x2dca55ac0131569 0x52a5b9c021049a)) (q (w 0xb9c5c04ba1850e 0x2eae0eb8b289753 0x136c59485930fd5 0x2be2f980ae975b) (w 0x7f406a81d71039 0x243407b863e83fb 0x7f60fe82690c7f 0x75c486c94f1039)))) (q (q (q (w 0x1b44004baf8fbe 0x9a406d8699100a 0x1a9c14681d70c3e 0x1bd436587971336) (w 0x1d3e173874e8c3f 0x27840c483c70812 0x1ddc36c87a30f7a 0x11241da80af14ca)) (q (w 0x10265a084470886 0x200605c8a0f0e19 0x2004057863f0811 0x23d40fe8baf0c3e) (w 0x102604e88d50892 0x2ccc31fc96d10c9 0xb8c3a7496d8dca 0x2eac3a584870936))) (q (q (w 0x2d045c887490182 0x18fc3a084470886 0x1d5422486c30dca 0x102647a809d0812) (w 0x17cc0538145058d 0x1ca439f86c1028b 0x27420486e10e62 0x201c47a844911aa)) (q (w 0x12b424442c7813a 0x16bc11484910b12 0x8a62d585df125e 0x7542c484ad1745) (w 0x195c0bb82850102 0x177c1b882d10ca2 0x194411483b5079e 0xf3c2ef82d106e2)))))) (q (q (q (q (q (w 0x1f3c20f840d078e 0x2061da85ab0f8a 0x187c40080af07d1 0x86446a81fd175e) (w 0x1fc1638081013a 0x75611f814a815f 0x82434180f700da 0x3545a1803b1036)) (q (w 0x75c3728b91131e 0x2d0c41641fd92da 0x18fc0fe422990ca 0x2cc409341fd8dca) (w 0x7f403f86c287d3 0x2bc40380810eaa 0x1b02057c2c7013a 0x20439f814500fe))) (q (q (w 0x1b843988729100e 0x27446a82c7015e 0x2be1458ba08103 0xf1c168834f0e41) (w 0x111c22183b50f9e 0xb1e29f85e083fb 0x1026432817b023d 0xfbc30c8253027d)) (q (w 0xed41e782d30c12 0x7f43e7834f003e 0x1f43fc82fb0102 0x2cfc48c8b6c8103) (w 0x2ca40ee83e8827f 0x7921f4c4ed01f6 0xe8423f43ef82ae 0x17bc3aa44898bde)))) (q (q (q (w 0x27cc14e44918bf6 0x16be29f855e895b 0x186605e8b290df9 0xd3c16884f30f61) (w 0xed41e7808109e7 0x22841c6461f83fa 0x2cfc3a482e71616 0xb44040807d0e96)) (q (w 0xe361da83cf05ea 0xf2c3a887e70799 0xbd416882e10b32 0x2a4a390c3b5079e) (w 0x1ef436c87df0922 0x2d54589474f88c2 0xf323d8c0110176 0x1ec40a286d509da))) (q (q (w 0x1c84109807f0e9e 0xbd417085990796 0x276a1e6c3b5079e 0x140c47f833102e6) (w 0xe3403f882305ee 0xf3c3fc834f05a2 0xa1217bc1fd076a 0x16cc09b865500fe)) (q (w 0x177c2f289f702a6 0xda41b888a10ac2 0xbdc10987b91746 0xf3c30f840f079a) (w 0x23d40fe82fb076a 0xbde3fc834f05a2 0x20921c6c8291759 0x13cc1e743cd8522))))) (q (q (q (q (w 0x17c416244f3876a 0x1ee44bd87930386 0x2eb4146878d105a 0x1d1c03f82130d96) (w 0x13cc20b86f50f2e 0xed41e782f50ff2 0x7f447a82f70102 0x342040c09d0f9e)) (q (w 0xb2204ec1e702aa 0x12c43d241fd942a 0x13e427b80ef01f6 0xf3e5af85e085ef) (w 0x162417b81cf09ee 0xbec38f84f9076a 0x2132040c08109f6 0x246426042fb89de))) (q (q (w 0x187e1f387e489e7 0x2e2c10481851231 0x1c8607d8bad1652 0x1d3e1d182ed063d) (w 0x75c463881d12b1 0x7dc46382288f63 0x1c240eb88fb0f7e 0x1f9603f86d68453)) (q (w 0x8a604083b50452 0x2520f9c1f30811 0x75201ec421007a 0x1b45a187c1105a) (w 0x263c5c8807501aa 0x1efc38481d70c7e 0x1f9404083b511f6 0x1e5a036c0810452)))) (q (q (q (w 0x75647a88d505f6 0x123403787c10b2d 0x23245a0807501aa 0x1ec40ea8865118a) (w 0x2eac0bf82070176 0x2462036c06d03ae 0x1f2c3f5818507d2 0x81c2c9820909b2)) (q (w 0x235417d873083ab 0x1b6040806d0e7a 0x8a616288b90ae5 0x3dc06e84e70249) (w 0x1026186832087d3 0x1e845a083e910c9 0x23321f4c7090f7e 0x83c39e44d981b2))) (q (q (w 0x1b6040806d042e 0x1c523d8c5490981 0x115c24447cb88ae 0x1fae2a585768fcf) (w 0x201e28e84e10945 0x16ba24ec50b0939 0x14344a6481b93e6 0x20a62be8b5a904b)) (q (w 0x21362b1836d0abd 0x1c2403f863f0dad 0x10a453948a1841e 0x9f425648b9884e) (w 0x20447a87be895b 0x25360c885ae918f 0x7524acc2fb118d 0x85c4ac496d81f6))))))) (q (q (q (q (q (q (w 0xbbc25448c7918e 0x265a4acc4e701be 0x10e24cdcb810042 0x23543cb44399686) (w 0x278646884a893b7 0x18a2549c53d0c51 0xf1a585c41f081a 0x14ec10444938926)) (q (w 0x236646c85168a77 0xa8a13bc60b04ed 0xa4c1054b13834a 0x2cfe07d813f1653) (w 0x15ea5adc3a90905 0x13944ca4b81874a 0x231e46389da9717 0x2e4605c80bb0241))) (q (q (w 0x231a5d0c0fb024d 0x61410448c791ea 0x2e8e07d8b6d027e 0x2ea25d6c8d50f29) (w 0x1340a54ba985c6 0x17cc21d8794975f 0x2ea41e34bb18ea6 0x266a5d4c7d503a6)) (q (w 0xf140f581d30842 0xed43b9824f0faa 0x110c223806d1762 0x7a24cdc081118e) (w 0xdfa5b9c1e716e6 0xed41e383c505ce 0x20343ea806c86ff 0x1b41da8ba90a7a)))) (q (q (q (w 0x15b408b85e2901b 0xed41e382e70c22 0x23c22b6c5b100fa 0x20325d8c643022e) (w 0xf1a2b6c06d0ada 0x1b408283b516e6 0x1d4c2f787bb0ada 0x266c46387950be6)) (q (w 0x2036040807d0ee6 0x160459f88ff0f55 0x1fc36b880d039e 0x17bc3dd856d0f42) (w 0x231c3ca85f30ea6 0x203604087731336 0xdfe1bf838908d1 0x20361da88871019))) (q (q (w 0x266e21384290e29 0xf4198803108f5 0x110c223803d849e 0x2944d98092967f) (w 0xed42188b3f0d6e 0x3ec10540938ee6 0x21142a88b43167f 0x2e245c784ed16fe)) (q (w 0x1c541d485230bb2 0x1c2457287e708a2 0x82a572c3b51366 0x77411980a100aa) (w 0x2d0c2da85d504de 0x6bc59f855080ab 0x148c5bf87051712 0x114402a40a189da))))) (q (q (q (q (w 0x21145a180a10e2a 0x15638483ab09da 0x103c02a83670079 0x29435b83c5080a) (w 0x24c2b687bb15ca 0x1dcc46381e3076a 0x1b43ca8297101a 0xf604087e50102)) (q (w 0x52a02ac43b06fd 0x82c2c981dd0f62 0x235401e40939686 0x265c5cb81ea807b) (w 0x29458986b68143 0xbac4d785d08467 0x740f5437f8a52 0x1dcc1da80a08f63))) (q (q (w 0x1b401e807d049e 0x5143f2403d8102 0xf43a987090426 0x2043ca8081118e) (w 0x149405782c48fcb 0x1f92406c2130386 0x14ac4f047e591aa 0x2ea43c584e501b2)) (q (w 0x1d6c37a83b50872 0x11243658443088e 0x16f43f287dd0bd6 0x12c2036c06d118e) (w 0x1214103844381de 0x36429b88cd0b26 0x13944b684390f1a 0x15b403f878b0d96)))) (q (q (q (w 0x1bd42de87dd042e 0x17ac2f487930eb6 0x1b603687e5118e 0x1b221cc21712d9) (w 0x1b7c3f2406d91aa 0x1b436f444780da 0x2e4403870680db 0x15b62c088fe89cb)) (q (w 0x29844bb813914e1 0x85413481d7140a 0x231e1f38718900f 0x2ad24b6c4d715f5) (w 0x73c0f449af884e 0x1fc365828d040a 0xf9c271878b0192 0x17b410a85a10b46))) (q (q (w 0x17b410a85a3118e 0x25b410d8730918f 0x138c403421b89ae 0x8542d087310436) (w 0x8545a4421b8bda 0x231c10d88078bda 0x1da210dc06d11aa 0x162448785e703a2)) (q (w 0x1b6c37545e7890e 0x14dc2f346db83d6 0x179c2c081e88bcf 0x126c17386110cae) (w 0x2a441da80c9090e 0xb9c03e807f08f6 0x13a424d875105c6 0xf9c3a5859f090e)))))) (q (q (q (q (q (w 0x1d0438880c912da 0x23543a387db00da 0x138c57d406d8436 0x1f6c036874908f7) (w 0x1b610d88d50e8e 0x17642f3c4050f9d 0x2d0c43288b502ca 0x1b0c10888cb02fe)) (q (w 0x1b439486e500fe 0x23543ed406d8436 0x201c3c7406d80da 0x1b6036874d11aa) (w 0x1afa10dc0a708f9 0x5840734769814e 0x1f6e524872882c3 0x20a2403c5470af1))) (q (q (w 0x17942f1853f0a7a 0x27ec252482991d2 0x39425248c78942 0xe742bd49e185de) (w 0x16d450a82eb12aa 0x49a4aac4a30942 0x2552418c831100a 0x14744a48b0f0b16)) (q (w 0xbbc06f88f892ab 0x1ade01a86b693f7 0x1baa524c5b711b5 0xed44dac3c5136a) (w 0x1fc46a87e09523 0x2b9627984c28fc3 0x1c9403687b30fc9 0x2d260578202967f)))) (q (q (q (w 0x2dce03685f31759 0x1b5c14689b30f21 0xed446a879500fe 0x1e4603687e10e12) (w 0x5123f0c4df12a9 0x253c05741458426 0x1e465b98790929f 0x2824aac3ab0a31)) (q (w 0x1cf41da807d1096 0x1e4413487730482 0x2860368b3f00da 0x1e464e681d304f5) (w 0x472050c0810141 0x5ac22f411d880a 0x2dce5878a14967f 0x201a437c2eb10dd))) (q (q (w 0x136401d4807873a 0x2043a9403b8b16 0x27fa036c06d0142 0x16d42e787150602) (w 0xd140a540a18e12 0x16dc56285490a8e 0x148c292858b0b6a 0x261e4c385d496ff)) (q (w 0x272621d89c916fe 0x27fc2da830116f9 0x1bd429189b30baa 0x27fc4d985d893ff) (w 0x27261da896d1392 0x148c05089b30ba9 0x10a42138a588143 0xeac05085d90ae2))))) (q (q (q (q (w 0xed44e488d50f2a 0x26ce292814a8143 0x162c2db89bd0bb2 0x134c05049c98baa) (w 0x235442587308143 0x23f24ffc96d0482 0x212c39e4a59836a 0x1e2a4ffc24113fe)) (q (w 0x1e844b68b7f91aa 0x2eb2050c0a113fe 0x2842f489ff8bde 0x2bbe2a38aee8143) (w 0x15e25cbc1790ae5 0x2d0c105818302f2 0x26d43c541798296 0x23541f385e9076a))) (q (q (w 0x26d627485e90b3e 0x1b024c3c43b130d 0x1b8403f86e302f2 0x10142ec85250876) (w 0x261c2c785b710f6 0x17a42cf83e70e62 0x2e5a0bcc9b509d2 0x90442546e38306)) (q (w 0x261c1f3878a930f 0x5e42f488d50dde 0x104c065800482f3 0x121c5bd846700fa) (w 0x167c1f387310876 0x1cd4274872b0bd2 0x1605081790e66 0x2a42050c40713f9)))) (q (q (q (w 0x1e844ff8179930e 0x15ea002c0050e7a 0x704251831902b6 0x185a18cc4dd0942) (w 0x128a4c3c0050bce 0x8124dac1c102b6 0x574137822f0442 0x26d42c585931292)) (q (w 0x137c28e879512aa 0x261c036829711aa 0x164c389ff000a 0x2bea4c3c931135d) (w 0x1c624d7c4e90bd2 0x1c944d789fd91aa 0x9e448d4005800a 0x52a4d7c5e30bbe))) (q (q (w 0x27fe2c585b7137a 0x1b2548c4c9158d 0xe52563cb7f119e 0x1e7a57dc6390cda) (w 0x1b400281790672 0x1c4c38f805482f3 0x82a02ac7230e36 0x290c13782310886)) (q (w 0x17542e88b8f02ce 0x1c6c24386dd052e 0xe6c22b847884df 0x11e4218856c8887) (w 0x16242218ab50746 0x179c13785a90b6a 0xf9c1da807f0d7e 0x1c6c29b806d090e)))))))) (q (q (q (q (q (q (q (w 0x1c644b6871d0e46 0x156002817900aa 0x27f402a85eb158d 0x1e4a02ac0550bd6) (w 0xcc3d3417988f6 0x1b2137c1a10542 0x6841518443849e 0x23540bc856d80da)) (q (w 0x1c620bcc00500aa 0x15446a817908f6 0x5e61a688a680ab 0x23543c9856d0e31) (w 0x15600280550bd6 0x1b4129807d04dd 0x68439587370546 0x1439d870f00da))) (q (q (w 0x105c398405580aa 0x3d619f80f48adb 0x258a19fc0ff1651 0x14e40e547a78322) (w 0x79606181e48397 0x1cf214dc24f0535 0x1eea221c0550886 0x14392806d11ae)) (q (w 0xf02002c44300aa 0x21d411f807107fe 0xf845ae407183ba 0xf061078baa847f) (w 0x13921ffc5ef0e09 0x17bc4aa4443817e 0x14e62698aee89cb 0x285a16ac2d51321)))) (q (q (q (w 0xb4c3ce470582a6 0xb3610982cc8f3b 0x22720fcc1f910e5 0xb4443348738846) (w 0xfa610783e890cf 0x209243ac4db1741 0x13d443b482589ea 0x20362f8880c90ef)) (q (w 0x202a0e5c4f70395 0x7bc0f9480b8b1e 0x21761da885c83e7 0x2c9244ec5eb12d9) (w 0x2d0c102495589d2 0x84445a80e112db 0x135c473499183ae 0x68440487c2942f))) (q (q (w 0x2cb450b85eb0f26 0x15446a806d0422 0x4e40078a709013 0x23140fb8a6100ea) (w 0x3e45181d70422 0x25545a387930342 0x231603688d50422 0x1b2c0d088a31321)) (q (w 0x84456786f50f26 0x1b403f88c5168e 0x15440488d50422 0x8445a389fc9013) (w 0x158202ac0551012 0x16dc4d9480982f2 0x2862462c5d50bb2 0x111a4aac4470876))))) (q (q (q (q (w 0x26524aac9550f1e 0x15427789550bd6 0x114622887ca80ab 0x1ecc036803d0009) (w 0x1545d6400580aa 0x1fa626f87e88f97 0x201c444839f0391 0x11b438a85470602)) (q (w 0x21944e48429084e 0x17bc0eb8709067e 0x1144240439f8756 0xb9c42e44519262) (w 0x1f3c210840f078e 0xed41cf846d8f56 0x1b5c14b87730f66 0x143e5806d00fe))) (q (q (w 0x134c236439f80aa 0x1dcc3d983b5073e 0x29435b439f80aa 0x1b5c1cf845108db) (w 0xeac2f7872500fe 0x1d21cfc0550f96 0x2ccc4c78a03025a 0x2284096c7c1105a)) (q (w 0x114610781d70e12 0x1fc2288b430dad 0x1c241cf84ed108a 0x1f2c1d585ef000a) (w 0x11b423f439f80aa 0xed41e28725080a 0x1b5c21883ab0bde 0x1543e5839f0892)))) (q (q (q (w 0x83c384863e88a3 0x13b44228b43025a 0x112436b8451041e 0x1540eb8709073e) (w 0x1f2c1d585ef000a 0x52c2c580b6825b 0x5f44328b0f1292 0x139428e84df0ae2)) (q (w 0x1c241d5812d0f42 0x1f2c2f7800500aa 0xa8c0958a56825b 0x27521cfc1a104de) (w 0xe7c151850b02aa 0x184431c81a104de 0x1ecc392803300fa 0x4b43dd806d0ee6))) (q (q (w 0x1b43d9803d00aa 0xcc13d403d80aa 0x4b60ac855e80db 0x1c941da807d00d9) (w 0x143b985bd07d2 0x32002c055007a 0x7a201ec3a30736 0x27ec1c64055818e)) (q (w 0xbbc271832280db 0x9be28087cc80fb 0x3213dc5e915f9 0x22bc2eb439f8a5a) (w 0x20400243e98a3a 0x21944ff83e8800b 0x147425082e1016e 0x1c0a1f4c48b137a)))))) (q (q (q (q (q (w 0x164c10244518692 0x21944e1814a88db 0x18fe00b86c688ff 0x4fa35bc58b0ba9) (w 0x233c3d0413f830a 0x1b6e06486da8f97 0x2ec2403c1d303d1 0xc62422c243049a)) (q (w 0x122c13d85e90a3a 0xc6610a85a084f7 0x208616481b11041 0x21761208b3f12f5) (w 0x45c14f87a70541 0x115c027809e8f4f 0x85c30c81d488af 0x82a0eac0fb0956))) (q (q (w 0x18660f381cf0132 0x18620bdc17b0295 0x66c08b4619849e 0x4fe09f8b6c9113) (w 0x228612282530c85 0x222614f88890545 0x22be12482590c85 0x25560f580cd0005)) (q (w 0x1e9c444812b12c5 0x258e0ee820a8f4f 0xa8a279c4f31209 0x241612681eb029e) (w 0x157a4c8c0a515d9 0x23743874995869a 0x6840d286a091bb 0x26ce06489d4834b)))) (q (q (q (w 0x270e0e182190589 0x272610c80d503e9 0x27f6292815d0aed 0x1c643c589b30f19) (w 0x12241c085769367 0x28543f544898742 0x23123f5c26312f6 0xe7419248c592f6)) (q (w 0x2cc458d814a873b 0x14742c585b709b2 0x13b45c844d989c2 0x7d2501c1c30426) (w 0x2e405e82690432 0x8ae106822a83eb 0x2c1a50bc39b08f1 0x2b3c40886170b16))) (q (q (w 0x185e26e851d156e 0x15da2d1c2150b45 0xd1416e4a438aa2 0x298659b847e94af) (w 0xa8220dc41b08d5 0x7020c5c27d0316 0x20442c5826b04d2 0x52a408c51d156e)) (q (w 0x1440304a71836a 0x146131897b0376 0x276641189d911fd 0x1eba563ca750dc1) (w 0x65415147398e72 0xa0c2f2425384a6 0xe461c8841a95db 0x270a067c0cf1295))))) (q (q (q (q (w 0x106e134894f0be2 0x986418828704c1 0x39a3b4c7690e21 0xa9c54e494b8046) (w 0x24b24a7c59512f6 0xfbc49649c38336 0x25321f7c19b049a 0x202609581911012)) (q (w 0x1a9246dc28711b5 0x50c5304a9d806a 0x3ec48b4aef828e 0x191e3078646922f) (w 0x20d441441a98352 0x1edc20a88a49053 0xc0c26d84c2906b 0x3400b8672914b))) (q (q (w 0x2c9c1ec4b078026 0x216613a88589637 0x12c2592c25d1275 0x1e02593c4f909ee) (w 0x151c4bf4b298fa6 0x16fe2df87b692ff 0x1a02599c5f90b45 0xcb422682850cb2)) (q (w 0x4d61978133026a 0x80a196c3e11705 0x1dc443280f703e6 0x204c1968673131e) (w 0x7ce0eb8701041e 0xcb62138429160d 0x3fc39c85ef14c1 0x9d44ef820b0e9a)))) (q (q (q (w 0x13dc27d87010bc2 0x3bc1e7432f83ae 0x13ec19787a5164e 0x7cc38f81d709ee) (w 0x2e2410241f3865a 0x1ce411085ef0a3a 0x13d408286eb0f36 0xcbe14b87370b32)) (q (w 0x26c09a81cf0fa9 0x286427b84fb0bc2 0x2ca42df81f30e6e 0x82a1e7c4610f02) (w 0xcbc38f83cf05ee 0x286413a809b026a 0x13dc27d81f30bc2 0x16fc196878108c2))) (q (q (w 0x19d458341359652 0xf5a0f9c58d0776 0x11e42cf81f3062a 0x4d43d983e30bd6) (w 0x1e0459485bf065a 0x7ce2188a18826b 0x9d41024135826a 0xcb627b84fb0bc2)) (q (w 0xfa4197c3b307bd 0x3bc59387a50606 0x1ce441a84df0416 0x10c438f874d004a) (w 0x2864107820d04ea 0x13ec380832d0bc2 0x1e3c0eb878109ee 0x2c9c18187a4879f))))))) (q (q (q (q (q (q (w 0x8242ca80ef07be 0x13ec2f08275065a 0xcb650c843109ee 0x52c189804100c5) (w 0xf7c1ec86730376 0x1c042ca81df03ba 0x2d9c00d854e8083 0x1041058103099a)) (q (w 0x13c025804d12f6 0xcb411080a3013e 0x1bac358879b106a 0x1c0427a871f006a) (w 0x13ec2f082750b32 0x1104368843109ee 0x189a00dc7371432 0x162400e80418772))) (q (q (w 0xbdc10581cf03d2 0x178413a876709f2 0x286422084f709f6 0x1e3c1e7801b0e6e) (w 0x26da00dc781026a 0x215c1e2404b842a 0xbde27b828e809b 0x1e9417a8ad50f36)) (q (w 0x6842af43138606 0x67c11b86b0865b 0x1ebc2f487b7111a 0x138c177832d0b3e) (w 0x1c7c3a682f70f36 0x13d41898217042a 0x1e9417a83e509ee 0x7cc5c142378606)))) (q (q (q (w 0xf9418282370ce6 0x8de21883dc83e7 0x1ecc1f281f31432 0x4d41e787370036) (w 0x135c25f401b8f02 0xbde181873483e7 0xc4e3cb85f50f79 0x12c406084850945)) (q (w 0xd4428b432d821e 0x1aa45898784879f 0x141d58b1d0e8a 0x29c1208479014a) (w 0x16d421385d508fa 0x11e41d680aa87d3 0xfa4213847d052e 0xad445d81e687d3))) (q (q (w 0xa27bc241054e 0xc40c98611115e 0x16d42ea44f98ac6 0x1d1440c872f09ee) (w 0x14213847d0b6a 0x18521f4c3e9163a 0x20b227bc33100f6 0xc3c11044fb8426)) (q (w 0x82c10280f70302 0xd435442938526 0xfa22dfc717061f 0x17cc33ac44f07c2) (w 0x1ce64a785d48d63 0x25ea3a6c0050e5d 0x17543b3c2a7105a 0x1dc405485be8ee3))))) (q (q (q (q (w 0x16d421385f30d62 0x143784771800a 0x1dc635887710f4b 0x109c3b882b50ba9) (w 0x175215ac5f30b6a 0x1cbc3ab86f110ba 0x109c38b87719032 0xb3409a85f30b6a)) (q (w 0xad435886f10be6 0x83448642b5800a 0x226c101481983ae 0x2bc1628b73039a) (w 0x75c13485f301c2 0x200410688f3141e 0xbfc1eb41cd8b7a 0x255c135894a9003))) (q (q (w 0xbac29483650bb2 0x285a416c5f30746 0x85447b483588a6 0x1d9e109876690af) (w 0x81403982870119 0x1762446c1df077a 0xf6c23782db073e 0xad41f087d307b2)) (q (w 0x321cfc5f3059a 0x1de439c84290fa6 0x2074153839f0b1a 0x22341668813040a) (w 0xad410985f3028a 0x11cc23b85d4854f 0xa9c2c785950ece 0x206403b85f3059a)))) (q (q (q (w 0x2922153c213108e 0xe7e15688050572 0x2ba237c5010bc1 0x3bc2ec82090a5a) (w 0xdc4509890f0852 0x121c59e82f906ce 0xe3431c86630efe 0x2403286110c12)) (q (w 0x84c08282b50be6 0x24b2004c7570de2 0x1c8427c877f00b6 0x84c282880d0f0a) (w 0xe3603d87570de2 0x10142148a9513c9 0x2bc0a6838d0bb2 0x24045839f058a))) (q (q (w 0x1b2409a82b50062 0x23cc35482cd028a 0x142f986f10426 0xe340ce855e8013) (w 0x1dfc2e985370a0a 0x1f843c2806d0076 0x4d4004877d09ce 0x23cc35481450d92)) (q (w 0x1bc440c872f0426 0x1d9c15380050be6 0x17cc15386f1059a 0x23cc1874009800a) (w 0x2438b86f1041a 0x71c28c403b800a 0x128c0b181c080db 0x1dc420280948117)))))) (q (q (q (q (q (w 0x22c2c585d30482 0x6ea045c7170072 0x1f3204ac2b314ba 0x174c16485a904ea) (w 0x22c266877f10ba 0x1d5c378809500c6 0x1e1438b80a90e5e 0x22e2f983ad00da)) (q (w 0x158c1e483490729 0xb244108189080a 0x1b244e7867900a2 0x2bc509836708ae) (w 0x22c282852b0a52 0xad4230806d0f0a 0x23cc0548757026a 0xd435483ad0de2))) (q (q (w 0x1400487170076 0x101444f406d8be6 0x1cbc004806d16de 0x1df436d80050076) (w 0x2438b85f300da 0xee002803b0e5e 0x1b622983e11001 0xf841cd82ff0649)) (q (w 0x256214882c8117 0xf1209ac035169d 0x20d403684050766 0x4d455a414587c2) (w 0x73404a8135828a 0xec00482b50be6 0x1b6c35140958152 0x1c720a2c0350d5a)))) (q (q (q (w 0x58e17a8303168a 0x11c418f858d1611 0x1ec308863902c6 0x1c6c3b486a10062) (w 0xe8c11581450e26 0x2a404a81350852 0x2415a85f3052e 0x2aa2004c03b07c2)) (q (w 0xf6a04ac3e108a6 0x5c0068a3305ba 0x24c404a83450026 0xf8415a85f30012) (w 0x28cc21940098076 0x3453d8a7705b2 0xee1f08013002e 0xfa209ac0051425))) (q (q (w 0x269c2e84145889e 0x10f429e85e482c7 0x82c08a8204833b 0x2a844f241159686) (w 0x8ae30185d8839b 0x792153c0a900c1 0x55431441e584b6 0x96e2b1810f0696)) (q (w 0x96c0cb84250c51 0xf1400f82d484b7 0x64450042b38792 0x1a3428d418f831e) (w 0xe3c4d241918c8a 0x1a7c0c28b6a856b 0x28521a5c13901fe 0x814165838d83ba))))) (q (q (q (q (w 0xe7e06b811e872b 0x1fd21f4c5f70b45 0x2fc26144578862 0x1bc418184718176) (w 0x11de5bc87a488e7 0x13ca27cc1c31721 0x147454844f38996 0x8f611e844c8a33)) (q (w 0x2fc05c851d094d 0x163e1b786288a5b 0x19e63708269158d 0x1a36258836f1435) (w 0x14c405f80b911d5 0x29b408b47218946 0x2ec05e820a8e73 0x1c823bcc2750ee3))) (q (q (w 0x1c8605f80b90276 0x1dd2323c647034d 0xdac15947a58102 0x105c4c988d308d6) (w 0xbe425747018e02 0x133404084728f9b 0x83c29d86969003 0x4400580150782)) (q (w 0x138c390453b8176 0x1458086948e43 0x138c008800b002a 0x187a406c7210bda) (w 0x19ea10fc5f9043e 0x11dc386821f0222 0x8542d384d70d2e 0x1c0437a83e70bf2)))) (q (q (q (w 0x446008800b002a 0xf9c08889730dc1 0x2ab2088c7010dea 0x44433f421f8862) (w 0x446008800b002a 0x44230fc0a71269 0x2b1a088c553101a 0x8440a3813b04e2)) (q (w 0x27aa09dc1e30222 0x54088868304a2 0x4ec37480110016 0x4400580150e1a) (w 0x4ec39086f88277 0x1de414d413b8aa6 0x1ba408886830342 0x446008800b002a))) (q (q (w 0x11dc08882170db9 0x2a3409d87010dea 0x17ac002869507c6 0x4400580150276) (w 0x7ea088c7010dea 0xa7a09dc24100ea 0x2e405e813b0ef2 0x1b9209dc0150016)) (q (w 0x1c0437a813b0012 0x4ec4b7870c8277 0x68429d86dc84e3 0x29d214dc2570546) (w 0x1a0a138c271041a 0x4ec38682710536 0x4ee00880150016 0x2ab2138c28d0415))))))))) (q (q (q (q (q (q (q (q (w 0x200434b8a8b0136 0x2438681110eea 0x9c436387010dea 0x5400880bd0176) (w 0x2c9433f41118016 0x2438685ab0222 0x4ec37487010dea 0x44600880150016)) (q (w 0x1ba434180bb0c31 0x5400581110276 0xeb428941118022 0xa6e16d83de8277) (w 0xf6a23bc11105ba 0x44416e82db07ca 0x18661b782f88a77 0x179434b85351725))) (q (q (w 0x44416d82df1046 0x1c0615081a10cf6 0xb7416d843107bd 0xcfc34b47218222) (w 0x5640eb847f125a 0x66c3d388890dd2 0x10143148651029a 0x119c4df86870712)) (q (w 0x180c448899308d2 0x1b1c1ef845516fa 0x1c0413e827904fe 0xb3c33985530e42) (w 0xcd419d82db0682 0x14ec14b811105ba 0x1f342c183c288ff 0x60c2a7453b86a2)))) (q (q (q (w 0x24ca380c4c3097e 0x21f40e981d11156 0x104412d4779970e 0x141c472893b171a) (w 0xa0c00486870b56 0x943638b7d0502 0xb3c33986e91372 0xd0423f89d70796)) (q (w 0x3ec33d80ef066a 0xcec38084cd0cfe 0x154c16f811105b6 0x19fc16786730ef2) (w 0xb6c19d8701099a 0x3bc2a982df0222 0x17a12dc0fb0cf6 0x641ed831b008e))) (q (q (w 0xcd416e867b006a 0x153c0c38139166a 0xcec380825b098e 0x154c16f811105b6) (w 0xd0423f89d709f6 0x131c2a78275066a 0xcec16f82db04b6 0xf5a023c5530222)) (q (w 0x241f0868708ae 0x11fc4eb82dd05b6 0x44419a83410676 0x96e02386970a6e) (w 0x19bc3bcc6650f99 0x268c0cb85609003 0x195432c867b026e 0xb3c33989d916aa))))) (q (q (q (q (w 0xd0419d847f13ae 0x25c29b8111066a 0x5cc11688ff0b62 0x117428188ff01de) (w 0x96c5be84770862 0x44419a833b0682 0x178a023c0470d2e 0x165a116c0470e42)) (q (w 0xb7c11685a903ae 0x18ea116c11105ba 0xf841eb425b82aa 0x2434387c50862) (w 0x11fc4eb82dd05b6 0x44419a83410676 0x96c0f3445d808e 0x16cc1e2853f03d2))) (q (q (w 0x178c3e485e51076 0xb3c33984770862 0x26840ce822d0dd2 0xcd419d845d16fa) (w 0x11e02381110682 0x1e94116c4e310c1 0x284c16c82df0aa6 0xd0419a833b008e)) (q (w 0x2e9433f425b8222 0x1a1a12dc5bd04b6 0x11c12d845d826a 0x4441a083350676) (w 0x28dc11687e484b7 0xb6433982df0aa6 0x4d4509825b0cf6 0xcec19a8341008e)))) (q (q (q (w 0x19cc3f244778222 0xcd41a080471426 0x2df223fc1110676 0x141c23f83e71182) (w 0x1a1c12d867b08ee 0xcd41a08047026a 0x284a23bc1110676 0xcec1a080470102)) (q (w 0xc8a23fc111066a 0x11dc23f871509de 0xb6c16c825b0cf6 0x44419a833b0682) (w 0x284c339844684b7 0xcd419d8341008e 0x8d42cb43238222 0x1c54116821103ae))) (q (q (w 0xb6416f855308fe 0xcd419d834105ba 0xc8c12d86e90222 0xd04023845d0b7a) (w 0x8b608883350676 0x92c12f881b0c51 0x8d649d84250822 0x96e5cf853d0fe9)) (q (w 0x46e2fd83b10235 0x16ac4408b8d0469 0x196c51f42358a0e 0x95c2e54323890e) (w 0x135c18083248823 0x11762438a0a888f 0x25fa23bc3230c51 0x17dc56443098612)))))) (q (q (q (q (q (w 0x116458e447f842a 0x20740ee814a8b67 0xdf41c083dc8b97 0x5640a982a28c77) (w 0x1c5612e81ea8cb3 0xf1c1e282e10239 0x1c862278b1c823b 0x1f261d085f508f1)) (q (w 0x218a219c3030865 0xbbc4ac83270746 0xf942748b648fcb 0x5440a781ea901b) (w 0x10543e3846a9033 0x20862938b809037 0x32411c3030e99 0x111a416ca3305fe))) (q (q (w 0x7ce0f9870106f6 0xfe41bc835714e5 0x15e0c3805686f3 0x1c3a0c3c2570fa1) (w 0x1a7438743f98342 0x7cc2c883da888f 0x217626b81f38606 0x23fa431c3e50de5)) (q (w 0x19943278a6f0b62 0x21bc416488d8cc6 0x10c427183dd163a 0x121424388ff0e66) (w 0x1cec1f286e10afa 0x82a455c73f101a 0x12bc07782f5105e 0x9d4455882f8962)))) (q (q (q (w 0x1cec0d083e50542 0x1db439f874d101a 0x1cfc3a6880d0e6a 0x1d3440683e510ba) (w 0x282c400485d8e7e 0x1de432048019326 0x1d3442e84468ef3 0x1bcc39444478e7e)) (q (w 0x1cfc3a683e5088e 0x21760d0885a888f 0x1b02455c5eb08f5 0x2d6c53948af90b6) (w 0x22ee0a289371172 0x23ae1d083a914e5 0x104628384230821 0x23aa479c1a111dd))) (q (q (w 0x23de23e8483089e 0x243639a8aad088d 0x1c3c0d088ef088d 0x215e2fc88569263) (w 0x2394202821b0d81 0x2ab41f384310892 0x1cec2d585f90e66 0x1cd442b872f09d2)) (q (w 0x17e418c84e3088e 0x24ce2838a8e8437 0x86c49ac0810e79 0x252e29a87f49277) (w 0x3bc1f08a3b04e1 0x2582138c2f5096a 0xf7c2ca820b0526 0x1b04053809f04e2))))) (q (q (q (q (w 0x1db43fd82750e5e 0x1cd410d8aad0862 0x28a449642718e76 0x111422588250c52) (w 0x2ab413882830502 0x1cac2d587fb055e 0x1db439a893b0e6e 0xf841ee42718e76)) (q (w 0x253e004873e8527 0x196c3fd427184e2 0xd44342891b0c1e 0x97c2c183b7079e) (w 0x23ec2e283c913da 0x1cdc39584230fa2 0x15421e7c5530b56 0xf3a307c5710366))) (q (q (w 0xf3e39a8271091e 0xe843f58b730af5 0x1cfc3ec88111172 0x9c42a985fb079e) (w 0x29ca138c6e1091e 0x25f42a843cf906a 0x14142bd85730742 0x1cfc2d582410b8e)) (q (w 0x2a401a86a28fb3 0x1f142188ae28fd7 0x17ec3f582c904ea 0x2439f85fb0fb2) (w 0x1f66387893b0e5e 0x71c35180350e1d 0x24cc4a747d98fb2 0x9c439987d90e76)))) (q (q (q (w 0x2752138c7350e1e 0x53e285892d029e 0xbd418189d30e69 0xe361c682c48fb3) (w 0x1cf2307c60f0af5 0xa3458d4811842a 0x24ce21884410d82 0x24cc39e8891088d)) (q (w 0x10ec48649339022 0x1cf440885a509ae 0x1cea486c9330e5e 0x204439e890d154e) (w 0x223644687cc9023 0x111a486c8e50e65 0xf94499c72f0fae 0x169a408c8110e7a))) (q (q (w 0x17e41f384d7042a 0x2044398821b1277 0x26c3fa421b8e7a 0xe9455c48118ff6) (w 0x255e1438962929f 0x25660d9897b16e5 0x1934536838b08c9 0xe2e28b86850d16)) (q (w 0x15a326c51f13c5 0x10141a140578706 0x1cc423a83dc92c3 0x1d341bb837912c2) (w 0x11d6235873086ef 0x10141c383771172 0xe6c11f8a7286ef 0x16ac245890c92ff))))))) (q (q (q (q (q (q (w 0xc6c39f84050e02 0xde418183fb07ae 0x25fc1bb842b067a 0xd5c39d80810e5e) (w 0x2584398431b8756 0x1e74257431b8636 0x1714472850d0396 0xf242bf85830772)) (q (w 0xfac4f689ef078a 0x2584398839b14e6 0xd5c202872b0e76 0xc6c39a83770e7e) (w 0x72c1d584748397 0x29a20e5c405070e 0x1cf422385ab080a 0x72e0e5821b0e52))) (q (q (w 0xaca18dc53707e9 0x13b405943578e6e 0x1a8c01a870f0756 0xf2445c82e11322) (w 0x1d3422a835706ce 0x28ac17286268167 0xf2c39580b30792 0x732059c0970e9a)) (q (w 0x105c172c8d3087a 0x116422d8a7286ef 0x1cc44d4867486f3 0xe7453943f58e9a) (w 0x22ba1cec6e1105a 0x256208ac1dd022a 0x15bc19643fb8be2 0xa8423382750bba)))) (q (q (q (w 0x1b445c432d8a3a 0x1d34202832d0e62 0x164c110870f0312 0x26d424587350b22) (w 0xfec394851d09be 0x1742de84470dc2 0x137c28e89b50b16 0x1b841fd87290312)) (q (w 0x1ca40c4811480bb 0x1b8459881b907f6 0x234c398405d80ba 0x45602e84e500db) (w 0x118c196c32f0789 0x10ae3a6886d0862 0x15b223ac5350f99 0x21e22b6c05d09ca))) (q (q (w 0x14d42578583090a 0x15b423583870aea 0x10ac17a88230e6a 0x1cc426f851d022a) (w 0x1cc202ec05d09ca 0x17442f9811590da 0x72c1c387290b6a 0x101c3b68b568857)) (q (w 0x2d9c398846b0826 0x29cc1b3837b0736 0x17439d848f0e56 0x15b62de874d070e) (w 0x10ac2b683a30229 0x2d9c3b64115870e 0x1ac4398442b8a6a 0x4541ac856d10da))))) (q (q (q (q (w 0x456394874d070e 0x17cc0a2837f079d 0x2d5a1acc74d07c2 0x1cac1c98993137e) (w 0x174215873b091e 0xf7a1e7c5bd0e9a 0x27a2b6c5d70b1a 0x1442b6852b0512)) (q (w 0x1b841bc80a3009e 0xac4360404f8e9a 0xf3c351804f00a3 0x1ca41ac873106ce) (w 0x1b84539882d022a 0x3bc418404f8e9a 0xadc13185370962 0x8c2eb873502c2))) (q (q (w 0x162c242848b0952 0x21bc175837f06ca 0x8e02e873b0a52 0x1440d880a311f9) (w 0x14639486e112f6 0x65c39a86ff0e1d 0x27dc2be86290f9a 0xf2c22085df11d2)) (q (w 0x1cac39b864f0cc6 0x1840448bae82c3 0x1b041bc80a30806 0xe3c1c4818902c2) (w 0x14ac215886d0abe 0x1b8402885d70a0a 0xfac394805d0e76 0x1462da874d0776)))) (q (q (q (w 0x144351839310d9 0xd643988023009e 0x454394805d0e76 0x1c02027c2bf0047) (w 0x1f3439a83030916 0x1743a683cb0856 0xfac3278663067a 0x221c2c1872b0e6e)) (q (w 0x1cec027838f0712 0x223439a404f80ba 0x10b443784850916 0x11841e587370e56) (w 0xe241c7874d0856 0x1014235805d0e76 0x1cc2011c023009e 0x1ca4011804f8012))) (q (q (w 0x14600487288047 0x177c4df857d1001 0x1d341e587370e56 0x160c23183c4822b) (w 0x5864c9880116ae 0x1cac08a8435087a 0x1cd424783cb0e6e 0x1443988023099a)) (q (w 0x1d3402e842b0e76 0x5842ef40238b7a 0x26fc400857d144e 0x19444508888822b) (w 0x133438083671012 0x45439a83030916 0xf2c39b872b137e 0x1cec0118993091e)))))) (q (q (q (q (q (w 0x1d341f0873100ba 0x16541ef41618b7a 0xade20b83568363 0x1743a6842b02c1) (w 0x174215874c82c3 0xd5e17a84ae857f 0xd661d9858307ae 0x122c26681830985)) (q (w 0x60e2a6854f0606 0x1cac18181150e69 0x123c3a683cb0e6e 0x16f415f805d0e76) (w 0x10f41aa8b56822b 0x11ac234855d086a 0x8dc3a643558e56 0x19441208888846f))) (q (q (w 0x10142d485b10baa 0xe2411b84670bbe 0x180c08a8355071e 0x123c39b872b0e62) (w 0x17439d8023052e 0x16f422382bf02c2 0x20bc17b83dc822b 0x9fc2be86c108aa)) (q (w 0x8de2f285df04ea 0x9d40778a3b0415 0x1cd417bc31b096a 0x10c41ee82f50606) (w 0x58415f8115046e 0x1d3402e873b0046 0x1761ee874c8047 0x1cc421e8993056d)))) (q (q (q (w 0x10c43a6805d07c2 0x8c399874d0fb2 0x1ccc3ec874c822b 0x46411041618046) (w 0x8141058701046f 0xf6c22d85950b22 0x1b0413a829700ba 0x154c0b085e504fe)) (q (w 0x16f4223874d022a 0x1944590888880bb 0x11a44d183890c8a 0xdd402e83e10e62) (w 0x287439987370e56 0x16c42bf857d04fa 0x45401185e50bbe 0x414110405d8e9a))) (q (q (w 0x53c077820916ee 0x9f402e8735121e 0x1cdc2f28a1d04ea 0x111c14b80230e66) (w 0x237202ec1150b7a 0x136c1fc411589b6 0x164408a8a2082c3 0x14d421885dd07be)) (q (w 0x154c02e876d0606 0x8dc26341158e9a 0x9d435b869f1442 0x22240a682a10482) (w 0x194431484050ab2 0x264c2338469137e 0x1cdc39587310c06 0x14f429f8535052e))))) (q (q (q (q (w 0x1db41818115143a 0x111c3a6855300ba 0x58442d41158b7a 0x11542c886c11442) (w 0x4541f083dd07b6 0x1743b683030a6a 0x13a02ec74d0aa6 0x13e02e872914fe)) (q (w 0x2002028c05d00a1 0x1db4243805d937e 0xf2c39b872b0e6a 0x1ccc02887310aa6) (w 0x234a08ac74d0046 0x14439881618862 0xc0c3a6804f07be 0x11e2027c74d022a))) (q (q (w 0x26a41d583e11172 0x13c39d874d0e62 0x1d3417f839100a3 0xbfc15b8050822b) (w 0x150421881150e9a 0xa3c3a683030e6a 0x1cd417a80230e66 0x14208ac74d0606)) (q (w 0x8de3a682ff11a6 0x45411b845500d9 0x1ca2036c6a30e9a 0x2408ac5d9123e) (w 0xfd445c882d0a46 0x1b840b087311352 0x1b0417f804f0e76 0x1420b0c74d00da)))) (q (q (q (w 0x1d3417f81610562 0x20b2036c06d0d82 0x15e42918317163a 0x1b842f881c70aee) (w 0x1cec29a806d075e 0x8c399828f009e 0x1d34181873505ea 0x1b04148896282c3)) (q (w 0x6d40df885b0296 0x21b211bc6e10312 0x20b41f582e31402 0x1cac2828523141a) (w 0x1b402c86e10e6e 0xbfc028828f0a82 0x1cd417a80230e66 0x1d34027873b0606))) (q (q (w 0xade58e874c8523 0xd94202867708d5 0xadc41683470086 0xc5c1888b830dd2) (w 0x1cac11b82910aea 0x16418286e10e6e 0x12cc077806d075e 0x1cec29a8541090e)) (q (w 0xbfc028828f009e 0x1cd417a80230e66 0x584394874d0606 0x13b4595812280b3) (w 0x3bc4b44161838a 0xc9c170848702c2 0xbd4011873309da 0x1b41d783030e6a)))))))) (q (q (q (q (q (q (q (w 0x1641e9804f0e76 0x40c11b41618e9a 0x1cec0e381b50e52 0x1d341818305009e) (w 0x21b211bc16100da 0xfac42d8b630332 0x1cac1bc882d0d82 0x10c450e86e10e6e)) (q (w 0x12bc2a0854300b2 0x121c17a85f10e52 0xc0c39a80230e66 0xa46027873b0e9a) (w 0xd1c06582d5110d 0x1cdc25785410522 0xc0c39a848705ea 0x1c3c3a680230e66))) (q (q (w 0x23a448d429182c2 0xb8c06286c107d6 0x283424c8379105a 0x14d42bb85050a46) (w 0xbd4370872b051e 0x1d341818735090e 0x1b41d780230e66 0x164218804f0e76)) (q (w 0xa4411b81610e1e 0x1b04291811482c3 0x22e422a882d0236 0x58439889a907ea) (w 0xbfc036805907a6 0x13c39d874d0dc2 0x9043b086c080b3 0x1442ec872908aa)))) (q (q (q (w 0xccc29180090852 0x1cc4027873b1352 0x11d42bb40518e9a 0x216c45081890cce) (w 0x2cc39d406d8ec2 0x2ce3988405009e 0x1b42828b531419 0x1ca40c580b30d82)) (q (w 0x1c3c39a87eb090e 0x20d419284ed09a6 0x1cdc0288a7306ce 0x16401187330796) (w 0x26a445d83ab07ea 0x1cc41f0804f0e76 0x13e2de84470e9a 0x13a028c8bf0bc5))) (q (q (w 0x105c0e6405991a6 0x1ccc39b8059087a 0xc22011c04f0046 0x72c23e404f8992) (w 0xc2c1ed40598902 0x2ce0ef820680db 0x4560e385fb09fd 0xa1208dcb830dd1)) (q (w 0x5dc497862904aa 0x195c2d585e30fea 0x8c39f41618ca2 0x113c2298a728397) (w 0xa460a882a0846f 0x153a15bc86908ed 0x1dac5b442bf830a 0x8bc0ae817a8613))))) (q (q (q (q (w 0x13f4105415d823e 0xf641ee859505ea 0x9de03d827682f7 0x1c0a1aac07b0c15) (w 0xdd61e383c5069e 0x2882183c3070ff9 0x6843fc87891332 0x2d043de87550e4e)) (q (w 0x14140b38521138e 0x38425284a305c2 0x13021bcc4cd0916 0x1c40fb8201057e) (w 0x614105437f83ae 0xdfa0c2c0ff0d76 0xdf4117801712f2 0x75c24584c30416))) (q (q (w 0xefc03783bd0b1a 0x8bc10081f686ff 0x14e400b41f783ae 0x1294251835d0a62) (w 0x1f0c13281ed0403 0x163409e848b00e2 0x1302038c3bf077a 0x1bc03881f706fe)) (q (w 0x7c410040718916 0x16e411c81db0f86 0x1c42cb823b0b6e 0x1c60eb848b027a) (w 0xde42cb85a9143d 0x14140b381fb00de 0x52c07080b70946 0x540eb848b01fe)))) (q (q (q (w 0x148415f406f80e2 0x81c0a581f10946 0x540eb81850416 0x1304261837d00e2) (w 0x7ea037c48b00de 0x2de07084a302ce 0x1bc05b81850295 0x75c245801500e2)) (q (w 0x1c6245830680df 0x2e408885190e0d 0xb6a0edc70d030b 0x12fc05d810113c2) (w 0x7b6037848b0982 0x1294013830705b1 0x75c24580e1016e 0x239c3d240b780de))) (q (q (w 0xb6438084a10ace 0x1c416d833b0d2a 0x27840f6806f0916 0x2d7c3fd40718916) (w 0x14d403880bb03b6 0x1a42038c1d703da 0xc2c3fe41ed845a 0x9942a3853083e3)) (q (w 0xbc40fd84a3001a 0x122c16c8027145e 0xec460869883ef 0xcec348851d0d0e) (w 0x3942828047066a 0x21440fb84a50942 0x11c407f80b70296 0x75c25584c3097e)))))) (q (q (q (q (q (w 0x122c03881f100de 0x1c1a023c0710606 0x1334023406f8222 0x1c62118880808f) (w 0xeec44240b78a0a 0x39417884a683ef 0x80650f872681cb 0x8be2dd833d0a9d)) (q (w 0x2bc3f180e1138d 0x131c15f820a8473 0x99600287168477 0x1e12178c9651305) (w 0x1cba185c7bd11ea 0x1e1a1bcc73d0102 0x10345b8437d800a 0xd34314437f876e))) (q (q (w 0xa8c14f85cd02de 0x1cfa1c8c1ab0dce 0xf3e399873b13ba 0x2e428e84df0945) (w 0x2fe0888707017e 0xf4e3e281770fe9 0x1ba088c1110885 0x13e403743eb8a5a)) (q (w 0xfe614584fa87eb 0x106a201c2671391 0xf8441a41f583ea 0x4ee052813a881b) (w 0x10ca20dc4df129d 0xa2c11c442b87c2 0x10ce2f887e08473 0x2312088c11109b1)))) (q (q (q (w 0x13d40c844438be2 0x11c61d1897e8323 0x13ca23ac5ef0911 0xd1401d44778916) (w 0x664099818e8077 0x58650c81608267 0xe420c7ca071051 0x201409841998c96)) (q (w 0x3ec48b8287015e 0x27ec0f6413187ea 0xbac326439183be 0x120600f870287eb) (w 0x222a244c2551531 0x340f644c79086 0x8fc175803a89b3 0x154c255842b009e))) (q (q (w 0x16b41f685c88077 0x13ce1068b4887db 0x13e626682ef0949 0x13ee24584cd0fe1) (w 0xdb61b6836b0fe9 0x1c9a27ec4e91605 0xbec39344ff842e 0x1f742d142fb89fe)) (q (w 0x245449244ff8eaa 0xf9c37787bc8a33 0xbea296c4610626 0x118427f852d0672) (w 0x414007454d87ce 0x244429689230342 0x13fc17d84470422 0x3e23083e70a9a))))) (q (q (q (q (w 0x48217dc2111245 0x86406e81d9100a 0x3c04087be81bb 0x76606f81288243) (w 0x28e227fc97d1135 0x4844ed452d8482 0xeec22c83de8243 0x8fc4b883248a9b)) (q (w 0x1de22acc79707c2 0x3ec130456d8292 0x2bc402839e84c3 0x654541439f850e) (w 0x5a41b185328adf 0x246c042837e82d3 0x1fd447483470a2a 0x101421882371102))) (q (q (w 0x1cac3f588f700b2 0xf8430f86c10bf6 0x134c39a80230e7e 0x17ec27683ab0e1e) (w 0x16610d859906f2 0x8de28a8b21109d 0x8d21b1c41d0e7d 0x2b4a1bfc72b0e6e)) (q (w 0xdfc0e5451589ae 0xd245d3862886ff 0x138c1bf87328b5b 0x23ec22345b98e76) (w 0x6fc53843b5876a 0xed427e872e837f 0x86c49887288b9b 0x86e2e6873b0b32)))) (q (q (q (w 0x1cbc10d83e3101d 0x10fc314421b876a 0x17364488730876b 0x174622384310436) (w 0x17562be84851131 0x1ba41768b1d0739 0xe7618285d11706 0xdfc39982ef0235)) (q (w 0x1744182839d0e76 0xc9a08dc5d107ba 0x1cc4223811b0eba 0x13a42dc411b8436) (w 0x180457f411b8236 0x46c43d872e873b 0x86c3988447083a 0x111e29089ac8237))) (q (q (w 0xf9410d89330e61 0x86e49a811b8236 0x8f414182810b59 0x1fd42f0855d082a) (w 0x2e3411b89f1174e 0x14d428383cf055e 0x20ac39984850b56 0x1bfc26d88a50e7e)) (q (w 0x1cac39b80230606 0x86c39d80fb0e5e 0x1354181882a879f 0x9fc3fd81ca890b) (w 0x1cfc22b8a788a43 0x121429a80230606 0x1cbc1e784d501f6 0x13ec39943cf8436))))))) (q (q (q (w 0x7040718a9088af 0x29cc1de851f0dd2 0x7c4027854d07be 0x1b02027c48b0992) (w 0x1fd4218804f0136 0x12f4011873f0ff6 0x13e29a873308ae 0xd40ad805f0d45)) (q (w 0x38e38789751672 0x534112818d1615 0x14c442785c50abe 0x16f41b383330a0a) (w 0x38c25144578b56 0x273c33740e390c2 0x1fec22b80e2890b 0x1c3c39587370b7a))) (q (q (w 0xe0c0e583330e76 0x3fc25b854f10d6 0x13ec1e785350916 0xf3c10d872f009e) (w 0x1cbc3998b670e66 0x10c4196404f8436 0x10ac398841508ce 0xcbc1e140e385c2)) (q (w 0x11c4192432d882a 0xcb4398832f87c2 0x10c419785cc865b 0x1cec26980e3065a) (w 0x72c397830306fe 0x27c21b009e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,32038969460250520578260996),(2,2072663),(4,16980385985),(6,119860593524869),(7,138555177050236),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(13,876630),(17,16980017204),(18,1026920227353051177),(29,1085494519159070935),(30,123709689569413),(32,387355202115846148),(35,15504023733),(37,136902151127199),(38,6174507061),(39,15503622196),(40,486444291402006590),(42,29140413915141),(43,131402243891334),(44,72846377827935787537965108),(46,279807698249709012700130623554),(54,1040450275608510599),(55,1966243),(56,1024108),(59,1474709),(60,6778658893),(62,1121522215793770629),(64,991319),(67,999901932284960910),(69,127558450077903),(73,72846340961457692071968927),(74,1153045214095073440),(76,12818325564),(78,88255274419400942389862404),(80,2515296122368414729477632626802732),(87,106115691282594),(88,8560118009301302583429),(89,12349390995),(90,1067480669532823748),(91,1941629),(95,16980418723),(101,55531914207237),(103,55531914305541),(104,10773348923201055662084),(105,10773348927599370608644),(110,70126147015728496335175842),(114,8707894651364148945029),(115,810742502202318980),(116,1026919682631073957),(117,1026915284316102788),(118,1026919682631049348),(121,161631296618535),(122,3763433053903539814404),(129,1035923583082487942),(136,77380587638373577205080233),(138,8892402629996791210129),(139,1819512527936544812),(141,16711581748),(142,9445872508951534911541),(144,16912449623),(150,508967235126427693),(152,8560329687830376128681),(153,18611342099260499994968268333807779889),(154,1139530566855147724),(155,1769972931565568044),(157,1013430876867125393),(159,1080990919531421865),(162,9445872500154771898583),(164,7382507579),(165,102266259734690),(167,62129320009773),(174,57733181584613656612864162),(175,9445800424966601416864),(176,309513422898871268334912380958),(177,77380587570808037050081478),(180,138554371768461),(186,62127776063527),(188,307042076661112990063823175724),(189,8191327264456804515943),(191,12349513903),(193,1080995317578129614),(194,139103724937379),(195,8389361729),(197,4362461225),(199,34155881069790816532463647),(200,37480722248663321169739820),(204,309512818435974972918718799932),(206,62128917176382),(210,756683909819277361),(212,277330607474187983474303238160),(213,68725651284013),(216,122060220711091),(221,869296994543485073),(223,1085469776657268881),(224,71335183677961894102401192),(229,12080611380),(230,58280895021134),(234,16711999657),(236,8560320675682782093445),(237,127008962273404),(240,1139534964633067667),(242,562979093835259945),(246,131951194325124),(248,1044962122311327879),(249,9187559540176778363095),(250,1139543209829376169),(251,1139534965237276850),(252,101167217762452),(254,633898145016045481903791554720),(256,1134999473262264360),(271,122603936030823),(276,5192893616968946697634414771699834),(277,626472622134718654160500687036),(278,80273342496881),(279,9298289548613519884462),(281,614086267503469669294551867452),(282,563012082942648386),(283,68726255534125),(284,1031430430359199906),(285,72544072590566583067623590),(286,2150173131189928875084353894891550),(287,127008694296791),(297,4362444841),(301,68727060684848),(304,1044962120096481449),(306,139102583586856),(311,508967237945114662),(312,70126184053338429638115380),(315,32038969482774016138928132),(317,76473745654668521815572648),(324,869299742987010207),(327,60480052568134),(328,35738289152045),(329,123709958054086),(333,67103316034408606292033668),(339,8301971688006475718798),(343,563017031214809165),(344,794655),(345,58280290926668),(346,508967237811183693),(347,170158797820751662134769955356044373213233),(349,1459221260352978948),(351,131957436039359),(352,8302025743298712838329),(355,67077793103919),(358,9445872482559229968544),(359,80273342496835),(362,477427195468939268),(364,887298196832829572),(365,896305396087570564),(366,950348591616016516),(367,124804368744580),(370,58280895062108),(372,1459221259950268420),(376,1080969473349263401),(377,125358017388676),(379,67103352950387811396935750),(380,179226167328839),(381,136904701649077),(382,807170154837666518222624120846),(387,127558852821127),(388,2150190464162982029997873553358852),(389,138554572980336),(390,1035945575865442438),(391,117657408553001),(393,9482761497890326970464),(396,140754200363201),(397,62129319755838),(401,56631627358255),(408,15053020595190753755202),(410,923326993851793540),(412,62126769479721),(413,932334193106534532),(415,127005539819679),(416,986377388634980484),(417,14026547292),(418,119860593524899),(421,127558852477103),(426,218257487552516),(427,109408789782626),(428,8191327264451435749459),(433,1135006068654186548),(438,8389271631),(442,54981084463108),(443,7114367073),(444,136353804615732),(446,139104865665144),(453,152464613262206036425140011424089318457361),(454,633898145016045481903657476258),(456,8855477612800602611846),(458,77380144655278989221576864),(462,623997044287580282018906964160),(463,58337718281397266038407301),(467,1044953874564259973),(474,17614238573117500627372516487536672799),(480,15503630505),(486,105015240073375),(489,8389378095),(500,136905372664001),(501,139103590449315),(502,68725852823612),(503,4169428067157662908461),(504,778331),(506,132506655170765),(508,12953444521),(509,9335137994714264248482),(511,9335137996365679403184),(513,869294245831614633),(516,70126184003807081819308166),(517,68726725271643),(518,1153045214430683343),(520,68727060865089),(525,1153054011127603376),(533,1085494518890553540),(537,9335137994714264338594),(539,6510305311),(540,136904701190306),(545,9335137989766461898914),(547,77380144830940816776470673),(552,450404497588633604),(558,56631627620431),(559,3911007014190737375273),(566,15235268792),(567,60480052248614),(569,127558852304982),(570,626470506366910834173971660960),(571,9187559539626887987366),(573,140754200338657),(575,136905372770497),(576,54980682227730),(578,32039854985043497655279647),(580,68723839180817),(582,15436906723),(584,1157557610485874752),(585,55531981652005),(590,508962287793840164),(591,122603734704231),(598,67074571862063),(604,1121523314164293729),(605,6510092341),(611,633901471333153050184327495877),(620,8855419053362740609158),(626,1139543212245655728),(633,7121258461852519940258),(635,32039854985043497655197700),(636,1040457423171911813),(638,136905372737751),(639,77380550483645312028500135),(640,67627347927078),(641,62129319952422),(647,2251609936497483573855380341899308),(649,8302025743298779676831),(650,1121523315238371524),(651,13429734148748914294828),(652,8486452642841525371048),(653,13429788191944442740780),(656,810708410428719135),(662,477902286003606027819363213373),(663,131957302001805),(664,1135039063399170220),(665,1135037413527748780),(668,132506655146191),(669,807170155095961470950141706317),(674,13503521126143398363182),(678,120410953269407),(679,131957436039342),(680,131407076245678),(682,272378848977474111987511558184),(683,15053052129185513586754),(684,76170886965421563949580384),(685,508967236401504301),(694,2231327530823468051520077846396972),(695,68723839180841),(711,2150170653798176453410861072367660),(717,414378449147510788),(718,1116998273456210086),(721,140754200232129),(727,62129655119919),(729,120411020517535),(733,138555311210682),(735,117659019640918),(736,9335115471767988977758),(741,869295894830612642),(746,8560320664684242690140),(755,1810519),(770,213859440934916),(771,794692),(772,216058464190468),(773,218257487446020),(774,1121513967375269952),(775,633898146602654646518383493313),(776,222655533957124),(777,3318039),(778,224854557212676),(779,77380587629366377950445736),(780,179226771374151),(781,3252489),(782,3350793),(783,77379554463065167451660447),(784,3318029),(785,3318031),(786,3252503),(787,387345853850992644),(788,262470492037476332793191841836),(789,3350807),(790,8389140539),(791,3219749),(792,3252517),(795,3252519),(797,131406136795343),(798,8389435469),(799,65894058146376852752597022),(800,1783483730447679532),(801,1819512527466643500),(802,1842030525603495980),(803,262462633281657466569179332624),(808,14942340130748496445506),(809,3187007),(812,7315398701),(813,56631426015279),(815,3252549),(816,3318085),(818,3252551),(819,3318087),(821,68726859505751),(822,3318097),(823,14610298737421724516418),(824,8892402629997261234352),(825,80273342496875),(828,1139516820946182196),(829,756685010740740136),(831,1026900988382969956),(833,864771401797632064),(835,1134987379439861884),(836,200665301401604),(838,495452589161766950),(841,14966841469),(842,963850593599782998),(843,1035908187637710950),(844,1008886589873487968),(846,16711868585),(851,106114214781063),(857,2150158270771006118243477641109550),(867,711649014467035166),(873,508950742452011053),(877,9445872497398072647721),(879,17181909161),(881,9445818463007429484711),(884,810728206269186100),(885,59380406329385),(886,131956831281231),(889,139104932790465),(891,4362510372),(893,68725986787381),(896,8855482117502896029894),(898,37480832969660160073408558),(901,123709487833223),(906,8389042212),(912,123709756735703),(918,1044961022128554117),(924,262472608284849956900842233900),(929,1085493419378933893),(935,1013428677173100677),(940,4362510384),(944,4362567711),(946,8389353540),(947,9334921799940307173537),(948,8301791526421677801502),(950,1080990366486618164),(952,1556643),(954,1116972980930379896),(961,8389255239),(968,450405046270976004),(979,1819516378978721845),(984,4026966021),(986,77380144799411771899838671),(988,101162653900894),(992,9335183005970720981154),(993,12752191669),(994,8389378110),(995,8389271629),(996,75264524615086170844102863),(997,9150611947250038251561),(998,12027772588649064611918),(999,753751),(1000,8389361724),(1001,15101255887),(1002,4362510386),(1003,8389402711),(1005,9335174030108284944436),(1006,1157562001754161216),(1007,9297884160865784561694),(1009,869298644079460514),(1010,5111761501465225089229585774878853),(1011,76473450434699699634307231),(1012,1139543212245663940),(1014,15053034108739421585474),(1015,8338793068526037368872),(1017,127008090284242),(1018,8389509214),(1019,1121520016703504543),(1021,8389509182),(1023,122060287959175),(1025,136905372737720),(1026,869296994543542434),(1027,3557064723),(1029,16845832286),(1030,139104932995287),(1031,16711876777),(1032,8389509151),(1033,101167016517767),(1034,77380144655278989490192553),(1035,968383332164452484),(1036,3557171245),(1037,8389402701),(1038,106115221569708),(1039,12752191635),(1040,9445818460806594298029),(1042,309519165997544756919495245870),(1043,9445872508950931939516),(1046,981902929958592674),(1049,9445818439364506828960),(1051,77380587593335931865440464),(1052,14161477798),(1053,6308741171),(1054,77380587521269540660576461),(1055,557107),(1056,72846562326919316090921136),(1058,122105677222671446914342965),(1059,1507491),(1060,8389402677),(1061,55529364168745),(1062,62129655373872),(1063,8389492796),(1065,972895729361404014),(1066,136904768684213),(1067,136904298913985),(1068,14966841454),(1069,4362469407),(1070,62126769381407),(1071,2150190453584585897409895756611588),(1072,76171182117838041390874820),(1073,139104932782273),(1074,1139514621721690274),(1075,32040223973969267557703684),(1077,131957436063918),(1078,794704),(1079,1139538264443338957),(1080,463926291520200745),(1081,1024051),(1082,127005942481065),(1083,279807395833728110513388732462),(1086,454892702644117542),(1087,67077122302031),(1088,8389492828),(1089,811076),(1091,794706),(1094,18777576767992760172867338799126511682),(1095,563017031214440493),(1096,8389402718),(1097,563012080190791721),(1098,62128917299217),(1099,70126147164355527422459996),(1102,139104932913377),(1103,6174449700),(1105,12684107824),(1107,307042076661112988414421516332),(1108,117658348167263),(1109,139104932896993),(1110,563017029805252677),(1112,8389140542),(1113,454896551270432809),(1114,103366442524836),(1115,563017030409265229),(1118,7084360464604760604712),(1121,4563836964),(1123,626467786025566774630070681732),(1124,136901815607460),(1125,16711663797),(1126,9335097462319832473764),(1127,55529699713065),(1128,1613906),(1129,794718),(1130,794711),(1131,62126769537065),(1132,277331515939669825596911108140),(1133,1126006022332702874),(1135,963862685744357416),(1136,1040437078246555688),(1137,8389402655),(1138,563017031214735452),(1139,140754200363189),(1140,6308716575),(1141,8892344073304956895284),(1142,130299712094256),(1143,8389140528),(1144,62128715710511),(1145,68727060570153),(1146,1024087),(1148,1040457421158686884),(1149,1024082),(1151,67077793439838),(1152,614087781132905183266014265512),(1153,1121528813870391480),(1154,4362510381),(1155,1013430327178879174),(1156,118761685827731),(1157,563012082607071268),(1159,60480052568102),(1160,136904567431352),(1161,8412562077158187901096),(1164,131957435981998),(1165,33551491928950896100589612),(1166,1024060),(1167,12684107807),(1168,136904701567160),(1171,62129320009766),(1172,7969961822626411520132),(1173,7584145475),(1174,62129655570480),(1175,6308732987),(1179,77380144799408473029337248),(1180,1024053),(1181,136904701649089),(1182,6644547646),(1183,1121523316177961144),(1184,77378373745326614956466321),(1185,77380144655277889709949088),(1186,1040435979876712623),(1187,101166815166623),(1188,9445872513900143747260),(1189,16040042590),(1190,62129655259183),(1192,9445818464106740195504),(1193,15053020599040051101762),(1194,32040260759361126771572740),(1195,12953542822),(1197,14610384314611744227394),(1198,1044962121640181895),(1199,12349390911),(1203,1024065),(1204,56631627399206),(1205,55528894382085),(1206,828760199515095199),(1207,1548413),(1209,1121520016770474165),(1210,98967322140813),(1211,1220743),(1213,1139516821281816738),(1214,138551150149807),(1216,3557138473),(1218,136904768676024),(1219,5192923324204937818043846470402088),(1220,4612194980714644938793),(1221,16040017982),(1222,792721505079361617),(1223,846777897163571333),(1225,7584096333),(1226,508967236468842544),(1227,4563894325),(1229,9335169517714511872120),(1230,14905446628855839596585),(1231,495455339417157668),(1232,6510305342),(1233,123314603042287727034376258),(1235,138003206561990),(1237,1319609671501783044),(1239,302088502893881115386365616172),(1240,68727060865121),(1241,69521647352037471857410101),(1243,106115221569695),(1244,12953493663),(1245,1116998822607650846),(1246,1085495069049110703),(1247,794715),(1248,10847144908894574551076),(1249,508966138433511469),(1250,4501460462632102674469),(1253,35737282273297),(1254,67),(1255,218257487634463),(1256,15053052129185513480258),(1257,62129320009798),(1258,59380540940324),(1259,981897982156210240),(1263,12953567413),(1266,477437092013129732),(1267,8389402704),(1268,9298185939425354850368),(1269,68727060865084),(1270,8389361723),(1272,68727060865116),(1273,8187682863),(1274,753731),(1275,6308634671),(1276,14462535618802949144606),(1278,77380587593335930254500013),(1279,76473819441645366543745186),(1280,277330608654923736974124138512),(1281,132504104542371),(1282,139101174407316),(1284,1139542110049312935),(1286,59380540940356),(1287,139101174407332),(1288,55531578957860),(1289,981902380337037398),(1290,1085473625552068770),(1294,6308765755),(1297,1085494518219309201),(1298,12684107838),(1301,753683),(1302,9445602263833815417007),(1303,108312969494662),(1304,68723839295519),(1306,6510313503),(1308,477902286077402023408285507729),(1310,67076719501374),(1312,7382483003),(1313,633898146602645627224366383278),(1314,2271899778577775274351287710793772),(1315,1126026915805282482),(1317,118761685926023),(1318,53332488593477),(1319,77380144655278989489987729),(1320,16040018014),(1321,12349513894),(1322,8191327264451435749414),(1323,65894242622850078675615876),(1324,8892267488468503093393),(1325,1085494518286573776),(1327,1134993975838253151),(1328,77380587593326032837787810),(1329,9445872513900143411373),(1330,8892344059559182352544),(1331,1126026365982359730),(1333,60479448293407),(1334,14942340134597927993410),(1335,14610298741271156064322),(1341,1080983771162443888),(1342,486444291670548557),(1344,1044953874766078085),(1346,1044953874698911889),(1347,60479649619999),(1348,508963389251788831),(1349,68727060881470),(1350,140754200232117),(1353,2292187139941215088357867306467372),(1355,33853944789819434383802372),(1357,53331683303455),(1358,105562780467241),(1359,7121294492298605027490),(1360,6778748933),(1361,2990417),(1362,563017030878896181),(1365,9445746394416597434527),(1366,68727060881502),(1367,77380587633858429484122274),(1368,127008090284179),(1369,9335178533710866424028),(1370,981897982156013608),(1371,9445872513900143747292),(1373,756691605327175720),(1374,1153060606586691772),(1375,127556637982801),(1376,139104932995241),(1377,1153058409979633848),(1378,9187550532977523703905),(1379,103366442377268),(1380,1153058409979617464),(1381,1121526065091354820),(1382,1121523316177813639),(1383,1139547611097505976),(1384,1153058409308528824),(1386,136904567349432),(1387,9298194932881452474438),(1388,56631627382820),(1389,7121258456349928054824),(1390,1035925232349929606),(1391,9445818463007429894320),(1392,68725987041367),(1393,9445818456959444770976),(1394,8855482117502895767718),(1395,8389402684),(1396,9445818456959444811991),(1397,7248584771),(1398,60479448145951),(1399,9445872508950931792053),(1400,1071984270167023831),(1401,1044962121640239300),(1402,1044958823038189766),(1403,1085495068646367430),(1404,35738288988177),(1405,10884011393588319059984),(1406,1153058409979633880),(1407,1153058409308528856),(1409,1121528813937500375),(1410,9335137996365948010660),(1413,309517049787010571166598676524),(1414,11878801439),(1415,9445872508951535780027),(1416,9445818463006959730857),(1418,1071984270166909094),(1419,140754200223928),(1420,508967236401635369),(1422,122060489294039),(1423,1085495068646375620),(1424,55531914371117),(1425,9335137994716412084412),(1430,1139547611097522360),(1431,1139548160517439581),(1432,1085469776657326242),(1433,136904298922177),(1437,117658348167260),(1438,1324114921872998440),(1440,125906699329705),(1441,105014904504479),(1445,1121520016703365301),(1446,110016824881920224040419396),(1448,2150190453584401461496005454520324),(1450,106114214838431),(1451,2515298598550835422096582739853378),(1452,563017029805154349),(1455,11946737727),(1456,4027015221),(1457,6510329933),(1459,130857387729111),(1460,32038969451239472898392068),(1462,130857387729065),(1463,8412679160296561352741),(1466,3689646076509257244690),(1467,3910970977696532987943),(1468,1139547610023649464),(1470,1008926177124515936),(1473,122060287959187),(1474,9445872506202421297340),(1475,55528894382121),(1477,140754200338601),(1478,67077793480783),(1479,105565801316527),(1482,508967237542346769),(1484,55531511652393),(1485,68725986828341),(1486,1319612968828518444),(1487,62128782958640),(1489,1080990919531364521),(1490,563012082606710825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c440d83b51121 0x170c50640e3886e 0x86e1848aa105ce 0x1c3c28284e10ce1) (w 0x2c2c39989cf1102 0x14d42a0821b0c82 0x16ac3fd8a3113e6 0x1ec0a880230e7e)) (q (w 0x9fc42d81890ec2 0x13c39a872b0e6e 0x10fc4e58a008437 0x10dc44880e313ce) (w 0x1cfc20a81ab1036 0x154c39587370046 0x1482071c21b0e62 0x38e02780e30eda))) (q (q (w 0x206c0d58a451101 0x16ac20a89bf10fe 0x86e1f083d88357 0xcb6398811b06f2) (w 0xcbe2ca82210a31 0x20b42768a810dd1 0x1b841e8832f0e16 0xeec47583bd009e)) (q (w 0xcb4149811b06f2 0xde414b873108aa 0x38e07186c10236 0x18f4316887f056d) (w 0x72c4df85ab0356 0x1cac39b82a10357 0x13c39a80e30aa6 0x1cac39b81aa856f)))) (q (q (q (w 0x38c2a9804f0e6a 0x224412a87388357 0x1cdc0d582a30396 0x6ae15b80e30e56) (w 0x38c0d5881b0395 0x1ccc58585d481c7 0x12d448784b10f06 0x3bc11081190226)) (q (w 0x9d413e820b040a 0x16ac5458149111e 0xa5c39587370eda 0x13c071873b0e6a) (w 0x44e2ca81cb0236 0xf6453683e10e61 0x10c444782af022e 0x1db455685ab1516))) (q (q (w 0x1cec1bc81cb0226 0x1cd4395873701c6 0x19aa071c11b009e 0x66423541138eda) (w 0x11941a685c48333 0x17c40fe41ab8832 0x7f601183628397 0x6ac2e48ae102c1)) (q (w 0xac4395836d0b56 0x10ec23280230e7e 0xb542c4416183fa 0x2a843e6891b044e) (w 0x29bc1c58665090e 0x22042e481591402 0x105421a843d0b56 0x58446989e70f8e))))) (q (q (q (q (w 0x13c39a872b0e6e 0x1720b0c0230e7e 0x105429b83c50b06 0x8c39f872b0e6e) (w 0x44c0b0804f0e6a 0x154c011873f009e 0x137c399402382c2 0x1414114405980b2)) (q (w 0x108c2e485c50482 0x13c13882130386 0x2439f85ab0bf6 0x38c39480230e62) (w 0x1cc4071872900b2 0x9d40bd40598046 0x1cfc39a876d1516 0x1cec07187290012))) (q (q (w 0x1cc41f0804f00b2 0x46c1bc84310046 0x2439f8735155a 0x16439d80e30e52) (w 0x8e0118731009e 0x15742b081530c8d 0xfec4898a14809f 0x20da02cc1c304d2)) (q (w 0x544287405d8bde 0x26844748b6308d2 0xa843b08a8713ee 0x1f8c01140e384fe) (w 0x109c2148a128227 0x5861a788ac8237 0xd920d5c5ef1079 0xf8418f41fd8a46)))) (q (q (q (w 0x80a110c303075a 0x7b209fc0fb027e 0x11042f1406d80da 0x277c02582750daa) (w 0x16ac4b9879303ae 0x89e1f486f30f7a 0x1e1403f804b0da9 0x9c609087888453)) (q (w 0x167a15bc3e71665 0x1418542d589c6 0xc2e2d183e50f0a 0x17b43de88490f25) (w 0x1c52185c2b70616 0x17dc18c432d8192 0xf94114431989d2 0x89e18c81d7044e))) (q (q (w 0x89c01183190615 0x8a60408784844f 0x277a185c351152d 0x372197c06f0472) (w 0x107459d40dd953e 0xdb6158879286c7 0x1ad21bcc1df03d9 0x1bc01a81e70a5a)) (q (w 0x7740e78723051a 0x26dc0eb8023136e 0xe2e4dc802286ff 0xed6313806b110d) (w 0xc442487bd000a 0x1b5405186b50ede 0x17f21e1c6d50716 0x6dc16182cb04d6)))))) (q (q (q (q (q (w 0xf0c1fc806f0b96 0x1b54146879306fe 0xdfe04087ba8587 0x24bc0bb86530509) (w 0x10f451e865d0bbe 0xf24526886705d2 0x79c06384170f5e 0x15fc1db81e9170e)) (q (w 0x1c8c14b88870b0e 0xb0c10682130046 0xb0e113879306da 0xc7a1b6c20d0045) (w 0x24e4011402f805e 0x243de832f0787 0xf3e1068a52865f 0xbd44b480ef0786))) (q (q (w 0x29ec1d182ed063a 0x1ea4278808b0e42 0xf8408280090f7a 0x29ea197c32f0f3e) (w 0xf841e8c7d30e9e 0xcbe197823f0606 0x160c0f28b0b0789 0x1fd425986ed0b0a)) (q (w 0x82c4ef80ef0046 0x1b5413a82810506 0x115417a87a90f8a 0x2e0c48487f30862) (w 0x1dbc3d781df077a 0x7961f080090f7a 0x9d410588d1005d 0xecc21885ab0bc6)))) (q (q (q (w 0x7b452587ff0b2a 0x1c8453d83a303ca 0x1e141f0832f0fa6 0x79600487bd06fe) (w 0x77c5c186930409 0xf84494830503da 0x8a410980090f7a 0x3040f443058e46)) (q (w 0x7740118805023e 0xe7c10181cf03ae 0x1bc17a896901de 0x241c1e8411f8426) (w 0x139c3f241cf87c2 0x1ea408f81ce865f 0x84c1f0832f0f3e 0x136c130411f8012))) (q (q (w 0x47c11441cf8426 0x7943918305039e 0x47e11382c30f76 0x76454080b10a65) (w 0x84c0e184ed15be 0x7961d585fb0012 0x277c10484ff0b95 0x8c41024229815e)) (q (w 0xe34102423184e6 0x17ec005822884c3 0xd7c29942738012 0x8140eb82308587) (w 0x15442bc42318012 0x1032182c3ab0116 0xcbe199833d085e 0x114c1c2433d8aa2))))) (q (q (q (q (w 0x1c84006437f85fe 0x149c1bfc37f070b 0xa2c029833d0aee 0x98405482ad015e) (w 0x17ec30f80071286 0xeac52d80090016 0xcf42bb42ad87c2 0xa2c1528167071b)) (q (w 0xeac2fd8009015e 0xae615c8394854b 0x15dc11881390679 0x8c62fd83ab0012) (w 0x8c20b3c16704e5 0x59c2fd82a50572 0xeac52d800b04c2 0xab20b3c5fb07c2))) (q (q (w 0x296c0058167054a 0x15da0b3c3ab07c2 0x120c2a8800d06be 0xaa415587d30e42) (w 0xf8452d85fb0516 0x14c1bf42318756 0xb0c1af815f0152 0xf8430f80070012)) (q (w 0x57e12e884e80a7 0x3429389570295 0x14c57482c1089e 0x8c42fd800b0aca) (w 0x794003810302ce 0xeac1f08a5b09be 0x17ec0048305071a 0x14e1d583e114b6)))) (q (q (q (w 0xd8407480770055 0x17ec1c2841b05da 0x15da015c3e103ca 0xeac57484311296) (w 0x57e282815e81d3 0xd435c40e981d2 0x79401580e90e4e 0xb2405481390046)) (q (w 0x2402983e112fa 0x59c11885fb041a 0x285456e89568057 0x794003800b0056) (w 0xeac1f0832f14b6 0x2082015c0090bf6 0x73c2044053837a 0xbb4199800709da))) (q (q (w 0xac49c827081d3 0x2042df41678012 0x29940f2c0a9039f 0x3a400581670046) (w 0x5a2074c02b0756 0x18402b811512a2 0x17ec05481c700c6 0x14ca02bc0070756)) (q (w 0x13b458880b103b2 0x17ec00482130386 0x2402b81ce80c3 0x29c41983c280af) (w 0x3a4138806100ae 0x17ec004800b0056 0x204378402b823e 0x70c05b8b1080af))))))) (q (q (q (q (q (q (w 0x17ec1e18a6503ca 0x15e004827100ae 0xb6418e4061823e 0x1c844168013002e) (w 0xd12031c3e10116 0x2de17f80b18e42 0xf841d5806315ea 0xf8405b890081d3)) (q (w 0xb6c48040b785e6 0x2424390882c822b 0x1f4c009416787c2 0x4520b4c3e10e42) (w 0xb6427684df09a6 0x5a41d5806302ce 0x13b426980b6822b 0x18408a80e909be))) (q (q (w 0x186015811f044e 0x5405480350031 0x150415940b78022 0x120c21884050fea) (w 0xf841a380b715c6 0x2de36e83ab0bf6 0x2da074c4d308e5 0x1c3407486fd1406)) (q (w 0x2de1e5801b0012 0xd7424182bd0aed 0x3f4017855106b6 0xeac2fd820b040a) (w 0xf8452585950666 0x28542938a42805f 0x3f614380af0516 0xccc1d585fb005e)))) (q (q (q (w 0x3f619980fc805f 0x50c20d85bb14cd 0xcdc004810315ba 0xeac1de80fd0416) (w 0xbc19a81df0bf6 0x81410980b70956 0xbc19a81df01fa 0x2dc1d585fb0956)) (q (w 0x13b40298228822b 0x5a62fd80090426 0x208429384d31485 0x241148139037a) (w 0x6f619983ab0bf6 0x60415380350d5d 0x3f4105810315ba 0xbc38e833503be))) (q (q (w 0x5a41d585fb09a6 0x57c307402f816e 0xccc1d580090f5a 0x8342fd802f0046) (w 0xeac52d80b7037a 0x18402b811507c2 0x1baa015c11f0056 0x84c40a402f8a0a)) (q (w 0x18606e8b4080af 0x92c13a891b0bc1 0x1f444ef88b704be 0x1b1436786cd08d6) (w 0x280c09880611372 0x11042d5820d09da 0x2a8c28b4061886a 0x11ac01a834d072e))))) (q (q (q (q (w 0x1724247825f1102 0x10f40308adb004a 0x8c08f84670876 0xa0c31440618b56) (w 0x107403040b78502 0x26e452f88d280c3 0x2072030c02300c2 0x3760eb820d0806)) (q (w 0xdcc222863d0909 0x37438c87fb0f8a 0xa3411c86cb0f16 0x1bd43ad89df04ea) (w 0xac03087970f1e 0x134c07e40618046 0x3765c283a51042 0x10cc16280eb0a4a))) (q (q (w 0x9a45078059131e 0x18433c85f103ea 0x47c011820d03ae 0x20b41ef40598056) (w 0x3ae4c5857680c3 0x14941438a1501b9 0x1e2a06ec5f1015e 0x1b3207ec7191732)) (q (w 0x227c51a86bf0192 0x47c01580dc822b 0x110441d8b8681bb 0x1bd450186dd0df2) (w 0xa3413a80bf0d7a 0x4c44bd80dc8263 0x164015811f0516 0x47c202844281bb)))) (q (q (q (w 0x37402b8059022a 0x4c608f84330be2 0x32444f84050db5 0x17c438c878b02bf) (w 0x37402b84330262 0x47c01580590be2 0x5a6002877e8263 0x16fa0dec0050ef5)) (q (w 0x57c35641c7800a 0x84020415f806a 0x101444f83c9078a 0xe942918abd06ca) (w 0x10b42214041939a 0x40c00380450082 0x4f446d89570112 0x1e1e580970be2))) (q (q (w 0x1c020ca630295 0x1e2f88057149e 0x173c19983a51485 0x16d42218a15085a) (w 0x71a022c5f10b6e 0x17c402b8a4f000e 0x1640158131008a 0xc82003c11f01ba)) (q (w 0xc0c21683a5157a 0x1161fe84d30be2 0x1c5c3be802f0ba5 0x10cc46d8443008a) (w 0x10400285f100ae 0xd0c5be402f8be2 0x149402984050af6 0x27fc2218539142a)))))) (q (q (q (q (q (w 0xbc2c585b70b6a 0x164015800709a6 0x1e08f85f101ba 0x3fc017c5930415) (w 0x1df2020c4d3137a 0x26ca022c7170dd6 0x45407e4053822a 0x15c02c802b0146)) (q (w 0x101408f85f101ba 0x57c172871a8113 0xf2c00d80fd022b 0xac2028089038e) (w 0x1c0a181cb00b2 0x10cc2f880dd00ae 0x293c08a4089823e 0x119c21d801b00a6))) (q (q (w 0x2242ec85050056 0x15c00384330082 0x16408f85f101ba 0x15c01589b3082e) (w 0x374003804100b2 0x2242ec85050866 0x1c6a003c11f0be2 0x1063af879b08be)) (q (w 0x1c7424380cf12a9 0x104425871f0e26 0x1064bd816b0482 0x131428283030089) (w 0x152407f80050ae6 0x6cc2f8804109a6 0x16408f800712f6 0x704371802e8083)))) (q (q (q (w 0x78c02084df0a3a 0x9ac06e85f100b2 0xbe08f800712f6 0x1c01787670599) (w 0x3743b8811f0be2 0xbe09b89f8800f 0x9c2020c5f70a9d 0x2ac2022caff07ca)) (q (w 0x9c416c805387ca 0x76c265848b060e 0x159c25084a30052 0x132c2458ac5008a) (w 0x2e2c2b58874808b 0x2e6c0114057842e 0xe72022c045008e 0x116022829708c2))) (q (q (w 0x1ef2044c5310381 0xf0c13840dd9736 0x116023804507ca 0x99207ec3e515e5) (w 0x132c17780fd0672 0x3fe0238023008a 0x25d40ad805f061d 0xe0c043814b119a)) (q (w 0xcfc2a7886b0702 0x122c1328a870d92 0x11c00281850a6a 0x3fc0f6805303be) (w 0x132c1838045158a 0x85c5d140538916 0x18ec0c1405380a6 0x14c3c283e500bf))))) (q (q (q (q (w 0x132c2458ac5000a 0x2b0413d4053808a 0x116023804500a6 0x28bc0ef83bd148d) (w 0x14e265848b03e2 0xf9418183bb07b5 0x21c3358744810f 0x9ec1fa875513ae)) (q (w 0x11c23f854700ae 0x132c2458ac50a6a 0x1f5c3aa4087808a 0xf943a240ff800a) (w 0x122c562805f01fe 0x132c04380ff0e8a 0x8541a54045808a 0x12c1b1405f8996))) (q (q (w 0x9c4177833b03be 0x2b5410a8ad10bda 0x24641998acd10c2 0x122c562805f0082) (w 0x17b4043806f0996 0x106022821515a2 0x8c14b89390fb9 0x11610a8ad1008e)) (q (w 0x51202fc4cb01f9 0x2bc2043c5eb07c6 0x24644d340fd8996 0x128c0e080530272) (w 0x14e02384cb0916 0x16cc2188a6b0d95 0x3fe3a38b7d163a 0x22438081391231)))) (q (q (q (w 0x14c1ae80ff0bd6 0x14d41f28aff0c76 0x132c245805f01fa 0x14e0208045008e) (w 0x165c02fc3b311f5 0x4f423b822f03fe 0x17ac00780890272 0x11c265893f0916)) (q (w 0x14300408995fe 0x22207fc77b01fb 0x21ac192408986ba 0x2240e081391232) (w 0x132c57f848b01fe 0x2182022c047008a 0x2b2c265848b016a 0x142f5877a8113))) (q (q (w 0x100403b807281ff 0xb6c00b83bf148e 0x1bc17582ef0602 0x130425f810103fe) (w 0x24fc07f8089008a 0x11c265848b15fe 0x1be02383c2808b 0x1bc03bc00f0f2d)) (q (w 0x1dea044c04100df 0x114044800507ce 0x9ea022c04100a6 0x104022806f008e) (w 0x4fc18383908083 0x10410b8b6d00ae 0x1e9a020c48b0996 0x1044090404594da)))))))) (q (q (q (q (q (q (q (w 0x9543224053800a 0x1c6c12e89ea80af 0x24ec479874880df 0x1bc011825d1312) (w 0xbec01181d50082 0x1bc44e800e80df 0x2274196800e80df 0xbec3cf80230e46)) (q (w 0x1be0ea804100de 0x1e4a044c28b1289 0x1e4a07fc723004a 0x10ec00287bd1122) (w 0x1e4a07fc79301fe 0x143de806f0fae 0x4544908784822b 0x135c1f281f2822b))) (q (q (w 0x37400287850263 0x45410a87510046 0x754020879301fe 0x2e6c39340dd80de) (w 0x7543888717000a 0x3fe1088023042a 0x1dda08ac00504e1 0x8c3ab8893000a)) (q (w 0x1446787a2827b 0x8c44982110046 0x201c313413f8422 0x6c0d082a104ee) (w 0x50e019884b049a 0x4f409f8b6f0efa 0x8c06e81d50082 0x1d5209ec0ff0422)))) (q (q (q (w 0x183400280dd174a 0x84401180410e92 0x4c409e821501fe 0x8b4080883881ff) (w 0x94011406d80da 0x4f607f89208263 0x4fe0e882431165 0x1df400287d70f45)) (q (w 0x454064890a82b7 0x10406e813d02b6 0x17b40a18744822b 0x56c06484d70b42) (w 0x3fc3ab804101ba 0x26c413840ff827a 0x4f40ad811501fe 0x1c9a07fc04101ba))) (q (q (w 0x45638b82650fae 0x3fe09e81d501fe 0x9426b80fd11cd 0x1f5c13840fd822a) (w 0x3f426b88e70bda 0x3fc0118115004a 0x1bc0ea8041027a 0x1c62838070804b)) (q (w 0x143cb40fd8f16 0x374490877b01fa 0x3760378041004a 0x1d1c127884b0045) (w 0x37410882150046 0x1bc012878b0e32 0x482012c04103aa 0x1e2a037c0051272))))) (q (q (q (q (w 0x1d1a06ec041119e 0x37601280dd0632 0x37438c86f50871 0xc4c4b3874681bb) (w 0x8444738b2d0bee 0x13442a980dd0046 0x9448180dd804a 0x94443981e681fb)) (q (w 0xcb438840ff8046 0x2274007802301fe 0x3fc47a877c81ff 0x239c44e800f0082) (w 0x9426880dd0bea 0x2c0c07e8217042a 0x37601284d101ba 0x3f606e84b907b5))) (q (q (w 0x1400d83770ef9 0x37402083e504e2 0x183207fc02515fa 0x3fc56180dd1736) (w 0x9426888e70046 0x1f5c0128afd07ca 0x145207fc0dd01fe 0x275c2b4868305da)) (q (w 0xeec56281f10a72 0x17dc06e84d10b22 0xc0c484802501fe 0x3f4262411587ca) (w 0xc0c08a83250ad2 0x9407f84d107ca 0x3f43eb874481fb 0x17dc2f4875501ba)))) (q (q (q (w 0x4c207ec02501fe 0x119c21d88df1736 0x10420e88470872 0x84413880fd01ba) (w 0x248401280ff0bd2 0x2e6c13840418422 0x3f45cd80dc822b 0x296c1d786b8827b)) (q (w 0x17a409e8727006a 0x1a741f2802501fe 0x37408a80410046 0x3f401280ff0bd2) (w 0xc92012c0410046 0xe6c4eb403d807a 0x3452b40418746 0x3f612b872681bb))) (q (q (w 0x95c3a240ff8e22 0x5c00984d8822b 0x50e0028744827b 0x56e00288f50241) (w 0x1c5a0afc53d1049 0xe8c09e418587ca 0x70610e80228367 0x1df20e3c3e7101d)) (q (w 0x167a0e5c6cd08aa 0x106444641cf8bd6 0x16ac243887f13e2 0x3344ea41d58a6e) (w 0xec435041d98a16 0x796125891a83b7 0x1c5a0f9cb4b0785 0x261c39381f30f9e)))))) (q (q (q (q (q (w 0xf9c555847d080a 0x1c9a053c5f9014e 0x10c422a8265155a 0x1c8c012871d014e) (w 0x2439340a78632 0x1c5c2248aac83e7 0x7cc05386bf10ae 0x9438e83190e46)) (q (w 0x1c643eb8184814f 0x140c241f3814e 0x1c6a0f9c1f30e4e 0x237c20a89f115aa) (w 0x105418c872308ce 0x29e10a80a70e32 0x1bca0fac2d50e35 0x29e053872703e6))) (q (q (w 0xaa0f9c98f0045 0x7fe05387250aa6 0x181c20b8a4d0565 0x1c393420d8e3e) (w 0x7fc4248718843b 0x154c053872500b2 0x154c0538725043a 0x1c94040871683ff)) (q (w 0x8a62698b14843b 0x181a117c8df1121 0x1c64190823185c2 0x1c0425f808b06f6) (w 0xf2121c30303fe 0xddc38c424d847e 0x1c6c38f83db07c2 0xc0c12185910916)))) (q (q (q (w 0x160c24981e88487 0x10f410642518b0a 0x38e22080e284bb 0x1f22130c0ff0fa1) (w 0xea40d5426988a6 0x29c5cd871084e7 0x13a442a42778e4e 0xf2c13b81850046)) (q (w 0x18040ea81f484ef 0x9438e871f0e26 0x1c8c1e58461014e 0x29e393827707ca) (w 0x8ba0fac91f0d7d 0x8a053c727014e 0x27cc2b0422f9196 0x55c49642778a7e))) (q (q (w 0x35606a802284f7 0x8a143c7c30045 0x99c01142118422 0x7ee0fd802284cf) (w 0x8a0f7c1ef0045 0x36c01142198432 0x83e107802281b7 0x8a0ebc1d70045)) (q (w 0x78c07340e181c2 0x3b60f180ec81cf 0x8a136c26d0045 0x232401142a5916a) (w 0xaa60f188bc854f 0x8a0fcc1f90045 0x219401142ab91ce 0x5fe0bf8022855b))))) (q (q (q (q (w 0x8a15cc9bb0045 0x281401142bd93be 0xb0e50780228583 0x2e3a162ca090045) (w 0x1f0401142c983c6 0xbee1e08022859b 0x8a17fcb410045 0x78c463430194ca)) (q (w 0xc16577802283c7 0x8a189ca610045 0x2a34011432d955e 0x8e611c8022865f) (w 0x8a072c0e50045 0x13cc0114047808e 0xce65298022866f 0x25aa011c3cf0045))) (q (q (w 0x230a19ec2e7107e 0x13e200ec01f003a 0x122c26681e30916 0x25bc138401f91f2) (w 0x141c01541e38012 0x2a42df82ff0efa 0x9c449c84231102 0x2da054c1e30012)) (q (w 0x8f205bc44b088a 0x16ac2f087c506e6 0xcfe1f8823c83c7 0x22041e4850d0901) (w 0x1e0421182351456 0xd0e00482710eae 0xd0c3c289390601 0x1bc400482710152)))) (q (q (q (w 0xc062c184b08153 0x102c11289f30d65 0x1fec4278b8d0abe 0xd0e2d582af0fea) (w 0xd2e009800d0c7d 0x6ca1adc0050d91 0x91c02b41b38736 0xd7e3b086d680af)) (q (w 0xd862fd81c31621 0x1d0a08fc11f0ea1 0x10a4416436387c2 0x14090437f884e) (w 0x26dc2ca821a8243 0x86a1c1c4550426 0x88210dc27108aa 0xd435c83c705c2))) (q (q (w 0xecc105802d0206 0xe0c393821b0b2a 0x1b643ef8455013e 0xb613887970eaa) (w 0xba41e383b90c09 0x146c342868b0cc2 0x157c2b080c7069a 0xaf4003887d021e)) (q (w 0x31e004875b0e32 0x4a4273890f0f15 0x6dc3c6869901ae 0x26dc2e580fb03be) (w 0x1b2c353821316aa 0xb406380090dea 0x40c08c8a80818f 0xc0c2ca820b040a))))))) (q (q (q (q (q (q (w 0xf6416e804101ba 0x1f4c5c18b1d07ba 0x1d1c22a83e10e16 0x31c37286c30286) (w 0x5bc0b98177005a 0x5ac095827d0506 0x1d3c16e402d84ea 0x275c1ed89090202)) (q (w 0x1063e986e50e42 0x2d9a063c0470261 0xf8452d40dd8306 0x114c22789d70752) (w 0x16542c8823a8203 0xc0c1f087f30082 0xa4a020c4530202 0x120a020c0410606))) (q (q (w 0x1282080c9371336 0x466175851f09be 0x1dea0bbc23d135d 0x2d440f4421b81c6) (w 0x221c38c42218212 0x8ee47f857f0012 0x82c5bb83ef03ad 0x3bc0b9858104ea)) (q (w 0x140c50e88ff0bca 0xa720b9c5370e3e 0x66e0cd855f02b2 0x1c9c11d81730e21) (w 0x17a430b423b955a 0xa4e2fa847a8507 0x141424481db0ae1 0xaac1548aa51616)))) (q (q (q (w 0x14d42a087190bea 0x1fd413c84dd014e 0xf4c3e287250b56 0x1c5c13280810242) (w 0x29e14b87130e3e 0x1c4c38f8b0b04c1 0x2d620edc727052e 0x1c9c2d581db0846)) (q (w 0x1fd42a0827904fa 0x2ba20edc7270f8a 0x9043b086bf08aa 0x234c38c85ef1646) (w 0x8ec39180a703b6 0x8ec0ff8722814f 0x1c62053c0a70e22 0x3fc48e41db91a6))) (q (q (w 0x9f4478423b8e4e 0x876012821c84c3 0xc7433d82eb02cd 0xec0d9803d12ba) (w 0x133436e823f07c2 0x8740ed803d8606 0x2aea053c0a70e3a 0xf438c83030a9a)) (q (w 0xd9c106871882cf 0x1334245886f156a 0x59e0538167007a 0x105412182a9008d) (w 0xf438c81670e4e 0x13dc11e4167899a 0x83629b82f683b7 0x14dc13b81750a01))))) (q (q (q (q (w 0x876148829e82eb 0x4763ea85870239 0x196c121c5830789 0x9d4218817a84cb) (w 0xcc213bc71907c2 0x9da148c4450896 0x894132864314da 0x1c7c29b82af1516)) (q (w 0x16ac2e481590e26 0x7fc07f42659102 0x108c2e482650e46 0x1c7405385bd0b56) (w 0x46403040ff82ce 0x175c2c5858d0b6a 0x29c21886dd0a3a 0x832030c0ff0e4e))) (q (q (w 0x16341f083d705ea 0xa5c39185d70456 0xc6c33182f8841b 0x270c14c836b026e) (w 0x1414496855d129a 0x10c438f8149041a 0x14dc12085990796 0x198c3e6420d8e46)) (q (w 0x29042f081370afa 0x8ac112802e8457 0x27cc0b6850084cb 0x5441b5826502db) (w 0xf2c38f892d0aba 0x264c45342658a6e 0x17cc38c8435087a 0x99428281590bb2)))) (q (q (q (w 0x184391820d0e22 0x29c24787130482 0x3fc39381670e3a 0x198c3f6853a82b3) (w 0x83609b86450322 0x144a132cb610715 0xe4c38c82778ed2 0x24b42ae81a7070e)) (q (w 0x99409b820d0c92 0x14dc35f87130e22 0x29b214ec71f0796 0x15741f08719071e) (w 0x52408b820d02f6 0x1c7c1158275053a 0x14dc1e584310e26 0x694132871082f7))) (q (q (w 0x1c642ae813b0322 0xca421e836b173e 0x5ee29b86bf02f6 0x6961b5855b173d) (w 0x2232106c2770d7d 0x90e29b84630486 0x90c38c82a30419 0x14440a98561070e)) (q (w 0x6941e587130e3e 0xe3c12141538a6e 0x270c1c3820d0e32 0x1c7c0d281530aba) (w 0x54e29b83cb0e26 0x90c1f9802d0bc1 0xdac496834d114e 0x54c0bd817502da)))))) (q (q (q (q (q (w 0xf2c389871f0a6e 0x5ee2f78ae882a7 0xd242ce89970589 0x9d413c85750266) (w 0xdac151829f0312 0x1664389871f070e 0x10d439181ff0e22 0x1840bd871910da)) (q (w 0x54c39184df0a3a 0x29c218848f02b2 0x3fc39381670e3a 0x5d40bc894c80c3) (w 0x14dc13f819b0456 0x4cc00487108267 0x112c38c817b0e46 0x1c9c0308441088a))) (q (q (w 0x123c389871f01fe 0x1c741e580a70862 0x16441ec406182ce 0xf2c0c280a70862) (w 0xf6207fc0610e4a 0xf2c0c280a70862 0x1ffa099c0610e4a 0x2d441641538862)) (q (w 0xb7417784a100fa 0x4cc1de83bb02a6 0x1c940c284e301fe 0xf2c05386dd00c2) (w 0xc541b2882c80c3 0x1840ad871680fb 0x29e1de83de80c3 0xaca05ac25d11a5)))) (q (q (q (w 0xd6207fc3c90692 0x4ce29b857f093e 0x2520a9c5e700c1 0x1c5c14b85f30ed2) (w 0x10a42138ab502a6 0x25603080b50e32 0x5662de80fd0fa1 0x8f4393850d0401)) (q (w 0x12bc04d836f012a 0x1c8c29b88ff0bc2 0x15fc389871f03fe 0x1c741e283b70b06) (w 0x1c640a98717007a 0xf60308405016a 0x10a421387d31569 0xf438881590e4e))) (q (q (w 0x54c38b8061080a 0xa4201ec0b50e32 0x18f414f85e300ae 0x16ac42d87fb02e2) (w 0x11540fa405784fe 0x10a429181ab0bb2 0x1f4c11d8145156a 0xeac0ad871707c2)) (q (w 0x1c62030c1ff0e22 0x1860308095816a 0x247204dc1ff0e21 0x1842f7872701fa) (w 0x15b2030c0950136 0xc8c4e9853706de 0x1c7c2438173029e 0x1c8c0ad803d0e36))))) (q (q (q (q (w 0x1fcc38e409580c2 0xf841e280950766 0x56c38b80b50e32 0x1c7418183dc8137) (w 0x2d438c83e1012a 0x179204ac15b0e2e 0x1afc13f821d1526 0x10c422a8a1d04c2)) (q (w 0x26c2078421012a 0x56c38b87130e3e 0x2d438c80610e46 0xddc0048718812b) (w 0x25438882350e4e 0xf438d80610e46 0x209a01ec71f0e26 0xdfc41340618852))) (q (q (w 0x2561f08145105a 0x9ba04dc15d0405 0x85448840b58a6e 0x54e17f803c81fb) (w 0x8440eb82390409 0x57627182aa82b3 0x6f4543896d06b5 0xa94070815d0bd6)) (q (w 0x1e14378853703ae 0x940b48211159e 0x5640a181a11146 0x1bc41088acf0f0a) (w 0xa0c202804c8287 0x41412786f716de 0x56627485e90556 0x5660ac8ac10079)))) (q (q (q (w 0x1d1208cc1191425 0x2e520acc1590632 0x234a0aec5370346 0x57435489411152) (w 0x1e14012877f0de2 0x57610a85ed02b2 0xc3c0dd80a30595 0x1bc446988a90512)) (q (w 0x9ac13182150bda 0x2401e877b02ba 0x29b44af85e48147 0x3bc07885090c86) (w 0x4fc0ec887d13aa 0x6843ab87810a6e 0x1dfc3be813116de 0x5643c2803d004a))) (q (q (w 0x7aa09fc0a30e8a 0x179408b88450186 0x2c641c484630ca2 0x57629b8413080e) (w 0x15841c7804508cd 0x14dc0a1815d008b 0x1dfc3ab8781027e 0x1e1401e81a1004a)) (q (w 0x4fe051874502b2 0x6843ab87810089 0x14dc0518745007a 0x943bf81590f0a) (w 0x1dfc0ae803c808b 0x1143c08757004a 0x5643c280a30e8a 0x1df2022c13f0422))))))))) (q (q (q (q (q (q (q (q (w 0x1d14127884b08f6 0x1dec2f5803d0146 0xf9c19740a3808a 0x28c022877b0bd6) (w 0x1b22051c6df008b 0x3541178b431512 0x1dfc3c286f1054e 0x1d140228159004a)) (q (w 0x28c2f5877b0bda 0xab40e0817e827f 0x4fe02286f1027e 0x1b7a0a1c4170099) (w 0xda0acc0450bda 0x1dea0aec0830002 0x11409f81c70286 0x4fc0ac8745049e))) (q (q (w 0x4742a582ac808b 0xe8415181890aee 0x243a286f10236 0x47612085ef0a3a) (w 0x1f9c0c4885b0d91 0x1474004874508ea 0x2adc2c585b50232 0x1d1208cc5ef023a)) (q (w 0x284a09fc009123e 0x4442708b3107fe 0x4fc36480a50b7e 0x47455b85b50b6e) (w 0x4662f786f10232 0x1bc42df81bf09c9 0x2c8c08d8111161e 0x44608c85ef1292)))) (q (q (q (w 0xaf208cc1290079 0x49401e411b8472 0x4961128a40823b 0x4a622d845916f9) (w 0x64209fc02d058d 0x24b42b08143869a 0x2d4487827d0532 0x6bc2a841598a6e)) (q (w 0xa0b3c5710af6 0xa8c14f890502de 0x943bf4003849e 0xab407b809a82e7) (w 0x36c10781d703e6 0x1d4013831e8137 0xf840fd830300ca 0x3043678611075a))) (q (q (w 0x3bc08781590066 0x45c34d82410416 0x9d401a82a304f2 0x1b440eb82a104a6) (w 0x83c01e81a10d8a 0x5d617d803c80cb 0x2d415086cf0342 0xce414380ef04ea)) (q (w 0x31c0ba406580ca 0x9d405a41758796 0x1b3c19c828701de 0x1a7401e40b582ea) (w 0x43c0aa815882eb 0x5660d082a1044a 0x9d40ac80ef0415 0x31c36788d70542))))) (q (q (q (q (w 0x2d4107803d0342 0x75c1e580650d96 0xed2032c6d906b6 0x1436280b58066) (w 0xa401381fa818f 0xc7c26f8abd05e6 0xeac1f08095064a 0x7f2013c5ef0d7a)) (q (w 0x10141a582e10072 0x28ac0a283c7011e 0xeac1f0806b00ce 0x9c3e986270482) (w 0x1436486c50066 0xf406386cb0bde 0x1b6403286d503ae 0x12340f0814a804f))) (q (q (w 0xab415282ff01aa 0x1b1c1de817f05f6 0x9c10788130136 0x1b6435e80050d92) (w 0x17bc030402783ae 0xa5404b81e28053 0x19cc31e820b04ea 0x50405d80bd059e)) (q (w 0xf2c3b28461028e 0x2c201cc2e105b2 0x19fc17583e10fa6 0x1a2201cc2d90072) (w 0xd1c1dc8b4d0196 0x19fc17983c7090e 0xf401c870d017e 0x1a5c17082cf045a)))) (q (q (q (w 0xb641e581ed01d2 0xccc2f781668073 0x246c3c1828e80c3 0x16ac02b862d02ee) (w 0x55c03086870eca 0xd843728ad9092e 0xb84167867309da 0x19fc24383ab08c2)) (q (w 0x1a5c179835d068e 0xb641e581ed01d2 0xe4438805880af 0xb841168057007a) (w 0xf2c0f680e90d2e 0x131a01cc67f05b2 0x17d440684e90aa2 0xbcc19980390e12))) (q (q (w 0xb641e580e90282 0x128a01cc1ed0756 0x1a1c21188810a0a 0x7b401c80bf09be) (w 0xe616c8a2f05be 0x204384829303d9 0x15e16c80390d2a 0x13a4199830d0649)) (q (w 0x15c17983ab07ce 0x1a540408709004a 0xe616c81ed0072 0x1a6202bc8710261) (w 0x1b1a01cc0390462 0x10a4014813b123e 0xf843e98145068a 0x1b9401a80190bde)))))) (q (q (q (q (q (w 0xd44050401983da 0xb9422e86eb120a 0x6434c813100ae 0x48434a80e90d2e) (w 0x19cc11681ed007a 0xe41f5867f059e 0xa8200cc6e50d0e 0x13b4091818916be)) (q (w 0x2ec05c80bd03da 0x1c2200cc0190dca 0x641168007044e 0xeac18f40198d0e) (w 0x7b401c82db085a 0x15e00c83350682 0x1fa433f867305c9 0x1a1c0f682df0072))) (q (q (w 0x4d402b83e10d32 0x6419d83350682 0x1a0a02bc4050d0e 0x1dd411680070976) (w 0xd0409a81ed101a 0x6419d83350d0e 0x196276803c80c3 0x17bc1d580630db6)) (q (w 0x1fa433f80610d32 0x4d40f682df0072 0xcd419d80570d0e 0x6ca02bc0190682) (w 0x5400c40618756 0x18e22a81288033 0xcda04ac0bf0865 0x13d446c409b83ae)))) (q (q (q (w 0x2c60b8816c8143 0x12b205dc53f02bd 0xc4403e40bd8b56 0x2fe275803c80fb) (w 0xf2063c1b70079 0x35c01e40e98372 0x35606a803c81af 0xf2091c1ad0079)) (q (w 0x13bc01e41298386 0x51e267803c8283 0xf20abc4e70079 0x136c01e415989aa) (w 0x59e10b803c82bf 0xf20b6c2130079 0x71401e41718432 0x5e60d7803c82ef))) (q (q (w 0xf206dc0db0079 0x3dc01e4185841e 0x3ee07d803c81ef 0xf206cc0d90079) (w 0x3e401e40df81be 0x66e0e0803c81f3 0x40a01ec1270079 0x4140734103820a)) (q (w 0x49e08281c881cf 0x4d2082c10509e1 0xcd419d83410536 0x68e343801905ba) (w 0x18c09881851015 0x10c42f1827f0d8e 0x165c2d480050346 0xcd419d8341026a))))) (q (q (q (q (w 0x6416e82df03ae 0xb0200cc68700ae 0x1a1c00c868300ea 0xe416f87e900ae) (w 0x7b200cc68703da 0x105444b405789be 0x18418e40638b56 0xb7c031407587c2)) (q (w 0x15c03a8b7d0032 0xcec1a0803905b6 0x5940734057866a 0xf2031c4a1094a) (w 0x3ec26140e78252 0x2df455f846a826b 0xcd419d834100ea 0xe416d81ed00ca))) (q (q (w 0x19403a8b7d082a 0xb6c00c81ed0072 0x1d619d8341066a 0x59634c87d70031) (w 0x1a5402b813100e9 0x68e34c80b902ca 0xc9a0d2c9390031 0xe427483ab07ce)) (q (w 0x5963ba816503da 0x7b405f819b1309 0x1dd40b28695034a 0x137405c84a48337) (w 0xb7c01c81ed00ae 0x15e0b286950eea 0x15c09884fd0d31 0x1dd40b286950336)))) (q (q (q (w 0x6a202bc1a503da 0x23bc34140b993e6 0x121c259810b0056 0xbd403284df0cfe) (w 0xf8418f8697064e 0x7b4116842b0756 0x42e00c80570072 0x4c40b88ac700e9)) (q (w 0x1f442828241094e 0xb7c01c81a31102 0x1a640d2841d0796 0x66201cc0190216) (w 0x95c235836b07da 0x6420e82cf08ce 0xe408586990d06 0x1a5404080568033))) (q (q (w 0x5b407340398032 0x1d62c3879080af 0x14d4105885907bd 0x130c2c882290b26) (w 0xafc073c2710606 0x64053820b0702 0xc0c2618593098a 0x116c15f401984e2)) (q (w 0x38c36c820b07be 0x131413887b70eee 0xc0c26185910b26 0x2ba071c27101ce) (w 0x5b408e820301ae 0x1d54071855881cf 0x130c2c9801901ce 0x66138870d0606))))))) (q (q (q (q (q (q (w 0xe12787b10005 0x1842071c7770f6e 0x20343a241659456 0x5c608f82270eaa) (w 0x52a0ccc541051d 0x9a20cdc0e902f2 0x5b410141a387c6 0x6ae07c82088353)) (q (w 0x13340c1837b0649 0x2da20c1c30316ce 0x74c0e88b21027e 0xcf45d281eb0b02) (w 0x1e3c3ad81e904a2 0x29520d6c7930192 0x1ee4429843101de 0x77407341af8a6e))) (q (q (w 0x31c09180ed0296 0x57c07d803d023a 0x3b610881ae81cf 0xa3c3fa865b0b1d) (w 0x16ac243891b0bc2 0x44c07b809a835f 0x5c085409b84ce 0x10a4213800d0026)) (q (w 0x6ce22987b48217 0x15444fe81270aed 0x4c0068038824f 0x149c2bb400d802e) (w 0x36425140138752 0x35415240178a56 0x61407c833881b3 0x61413680d881f3)))) (q (q (q (w 0x6de0a886d281b3 0x2a6a0dcc2e90ec9 0x18428941bb8712 0x121c17c8b3c8383) (w 0x12a417083c88387 0x71e202813a838b 0x157c2ae81891319 0x76608283268393)) (q (w 0x264c0dd84370909 0x7861b784ae8377 0x235a09cc1390205 0x107c05041e384aa) (w 0x19020f6c5c90b8e 0x4401c41f5939e 0x462005c0150016 0x692008c15701be))) (q (q (w 0xa340d54015903e 0x20b4542813c81bf 0x81209ec3a70016 0x2c5a1814b03ba) (w 0x7ee03084788357 0x93c40688d70f25 0x5c07b81aa83fb 0x5d200bc46d0412)) (q (w 0x7f6211807703fa 0x52c2a881bf0025 0x2acc16481270b6e 0x3429183a90052) (w 0x21c2f580250346 0x11540fd40138016 0x49e04385eb07c6 0x4c45588cf0f3d))))) (q (q (q (q (w 0x72a009c405052e 0x179413f88cf1156 0xf2c29b81fb0862 0xf8c04385eb080a) (w 0x21c42d86ce810f 0x49c00981a1004a 0x108c0fe8077080a 0x1dc0a081ce8027)) (q (w 0x4c0fe83e3010f 0x1da009c4170846 0x11541af41278846 0xf843ca41a3849e) (w 0x320dfc013082e 0x17bc13981450366 0x73e21187be8367 0x1e540d181bf0366))) (q (q (w 0x68e2028013082e 0x93c39082330381 0x1e54127835f037f 0x68c3dd8405082e) (w 0x105c3ca83e10026 0x105c3a340138026 0x49e20b81268347 0x68e00988630345)) (q (w 0x49a0c9c1930ac1 0x5042d341278346 0x5b4516414187ca 0x5b406f41a38246) (w 0x49c20b879481bf 0x1d4c00481ce824f 0x21a0e0c1270026 0x7041f184610846)))) (q (q (q (w 0x215c0e04087824e 0x1b6c3a441cf824e 0x118403b87dd1156 0x1cb41c3856083f7) (w 0x7ea0fec3e309c6 0x4c04381cf0846 0x4e20281270382 0x31c06b83170231)) (q (w 0x3dc0d883d90296 0x82400a859503ba 0x1b5c06f828d136e 0x4c23384310882) (w 0x56005879502da 0x21e12780130099 0x5600a80c78ea6 0x1eac29b885f0961))) (q (q (w 0x1543d080c1003e 0xee41708b8703d2 0xf141e485870b06 0x24e43df87730f66) (w 0x4c026824904b2 0x1e8202ac0150f76 0x13412080951732 0x24e43df87530026)) (q (w 0x31a00ac055002a 0x1efa00ac015052e 0x1d4c00480559272 0x1c840064095802a) (w 0x52a063c3e10fa6 0x2c08940d78016 0x44e00582ac81bf 0x28e2093c00b1059)))))) (q (q (q (q (q (w 0x2c166414b8016 0x2be00580ae8363 0x24a0e0c00b1685 0x2c18940938016) (w 0x7fe005832c839f 0x1f2100c00b06fd 0x2c40b407d8016 0x46e005811a8407)) (q (w 0x66a073c00b01cd 0x2c04d419b8016 0x4645178b1e8017 0x1f4c4cd409b80ca) (w 0xf843b086d7037e 0x1eec04a824f002a 0xffc0938af68233 0x49e1f085ef028a))) (q (q (w 0x5ec0dfc2010649 0x49c0bb80ab08aa 0x17bc1d580650202 0xf8404a82970232) (w 0x93202ac055002a 0x235c02a41198606 0x5de04a87bb049e 0x1740be808b0aa1)) (q (w 0xeac27284df0076 0x1f2c00a81770077 0x1f4200ac09500aa 0x1efc04a824f0026) (w 0x28d43664015802a 0x136127804c80ab 0xa3402581dd0295 0x1760b381408097)))) (q (q (q (w 0x1d5204ac1750029 0x1bcc3a44141842a 0x4f40d2414b8f46 0x119c21887ff1706) (w 0x2a7451a86c30b66 0x138c1f282d50bda 0x52a09ecad50282 0x4f609e83e51732)) (q (w 0x2b5416a82150c01 0x5062de846107ca 0x154120804b0d59 0x85437d88e5006a) (w 0x47c2d5814113d2 0x31a025c13d0b7a 0x1d1c0fd80558852 0xf9403b87dd0b46))) (q (q (w 0x23943cc413d8096 0x943c6874b01fa 0xbc41d6832681fb 0x138c1f282ef03fa) (w 0x164410f83d88283 0x50406382eb00c6 0x2b5427182150e8e 0x18e08f853707ca)) (q (w 0x4e640e8139040d 0x16ac47288570f15 0x50447287488283 0x16ac08f80fd00c6) (w 0x54009804b027a 0x5c2025c087012a 0xf2c02585531272 0x4e009804d002a))))) (q (q (q (q (w 0x4c00ac37d0f7d 0x441bc404b8846 0x2b941458123128a 0x3ec0af848b060e) (w 0x4c3e787868023 0x51c260404b8096 0x1e1a026c48b01f6 0x3ec049406382b6)) (q (w 0x45c2a185e4810f 0xc430586110c82 0x1efc00487528127 0x3f60228788812b) (w 0x1bc02580131272 0x12e0a8812c8027 0x1d2a037c1690f59 0x243a241238082))) (q (q (w 0x4f61b7833e825b 0x50640c827b03d5 0x502096c12d0f11 0x15520a0c5370096) (w 0x14dc2c08585027e 0x3ec0ac8056828f 0x52e4e6800280af 0x20720a8c1f10071)) (q (w 0x27442b1415983be 0x6445368895034e 0x4dc32486450c86 0x9245b041699326) (w 0x13a0b4c16902e3 0x243d1404f932a 0x16c0d341778f16 0x19240c8855d0abe)))) (q (q (q (w 0x11342f2405b826e 0x243c6417d850a 0x6460bb804d0f5a 0xd5401881a7009d) (w 0x16c194832b02fa 0x192432a81910a6a 0x191409b86410d02 0x4940f3403182d2)) (q (w 0xc40e881910a6a 0xa3400b403182d2 0x1eb43cc86cf02ae 0x134073401782da) (w 0x57200bc16d002e 0x2d5c30d86250726 0x5c2a783670cde 0x110457640178aa6))) (q (q (w 0x264c4df8016809b 0xc429f816b009a 0x3440008082802f 0x19f4340862f0c56) (w 0x1ec5ba4001889a 0x153c1b381e90002 0x16042d885e50322 0x14fc00b813f005a)) (q (w 0x4c2a9803102d6 0x190c53685568003 0x5e4c981710c8a 0xd4c04880670c15) (w 0x21dc2268051069e 0xd5432286810c52 0x178a018c1710c82 0xcf401885b107e2)))))))) (q (q (q (q (q (q (w 0xbc19e83548063 0xc60b886410062 0xc2027c12d0ef5 0x14600b80010a7a) (w 0x16e2ae8495078d 0x16042bf836b03d2 0x33a048c5e10bca 0x2dc1aa85df0afa)) (q (w 0xca43208091005e 0x5c028803102e2 0xe4c0c9402f8002 0x18744b580368063) (w 0x67416383310b02 0x1874315815c806f 0xdc0b785611346 0xad4018804d137e))) (q (q (w 0xdac02d40318a7e 0x142453e855c806f 0x7a401b81da80a3 0x1794028800112d6) (w 0x16042be857f0b62 0x14fc018813f005a 0x60098001005e 0x8fc017c0610649)) (q (w 0xde181815f07c2 0xc43a4848b0fdd 0x1d1401b8747002e 0x1702000c0010e96) (w 0x1794120829911da 0x600180008063 0x1463d680070e95 0x114202dc0070e89)))) (q (q (q (w 0x227c2358a2b0042 0x861bb84170c0e 0x14401b80570e8d 0x47c0098021009e) (w 0x600d80030002 0x105c00e8a350b35 0xf1c21089aa8043 0x201c0358a2b01a2)) (q (w 0x201bc01d0c4e 0x440734001939a 0x2008c16d0aa6 0x843c640018242) (w 0x2734028c74b0012 0x15e48283cb0f5a 0x7c048c1770e91 0x334010899705c2))) (q (q (w 0x7e12c81eb0182 0x6a205bc1c10415 0x273400f40af815e 0x4bc00180570796) (w 0x1d5200fc001139a 0x4d42c980af0006 0x7c0af830301f6 0x4bc0a689cd00ae)) (q (w 0x4402d401f8002 0xa008c0130e8a 0x27340028011025e 0x9c400f806f0002) (w 0xf2c0284001803e 0x6c3b180030ec6 0x2e1c45340118796 0x1584313838903a6))))) (q (q (q (q (w 0x63429f85af009a 0x5c4c989bf0066 0x6c00140178036 0x27341e58020803f) (w 0xe41778320809b 0xc1c1bd8381014e 0x122c5b384cd01ba 0x1c2a981ad0f16)) (q (w 0x14618180130012 0x13402880410e8d 0x1360c581f48083 0x4008814b0081) (w 0x3d2008c3cb0036 0x65c08788070066 0x82020c0c30256 0xc7a028c3cb0eee))) (q (q (w 0x1e8c06488c305c2 0xac03085530306 0x1443cb83e1047e 0x43d680130606) (w 0x1ddc00f80110eaa 0x5a008c3cb0022 0x16c020804f0eae 0x4400980050eae)) (q (w 0x1e043ab80030002 0x9c2000c011000a 0x1a000c0010022 0x82003c7411256) (w 0x6a008c121139a 0x4843c040178242 0xb409e85e4803f 0xdc487828f16ee)))) (q (q (q (w 0x103c21081551236 0x74c4038a2b03ce 0x4c00e81710c4e 0x1d404e81e88043) (w 0x179401680f2806f 0x70c2a0844b121e 0x18cc31c8663006e 0x8403d86110c12)) (q (w 0xf2c00ec013003a 0x13a010c3cb0036 0x273401040378102 0x12d2010c013006e) (w 0x108448d88670d1a 0x1ac51583c7081e 0x190c2a184b0806f 0xdc1ba86110b06))) (q (q (w 0x5c44c080330442 0x21f201bc021002e 0x2e1c4038b510612 0xdc06484870196) (w 0x8400b898102e2 0x3c4016846e8043 0x1c010402d8a86 0x177404940078026)) (q (w 0x51c05880b90aaa 0xa7c2c0858503a6 0x24143ea81710eb2 0x86009801b049e) (w 0x155459e854105f1 0x4dc31a86430cce 0x1c1e58020806f 0x1a010c0010022)))))) (q (q (q (q (q (w 0x44010801f0006 0x4443c240038002 0x5c127845e803f 0x1c00989cd005a) (w 0x400889cd0006 0x1edc3bb801c8007 0x273c36c40078242 0xd432086b90276)) (q (w 0x9c43db877702e2 0x4cc0a083c5080a 0x4c1f087550056 0x1c01680e304e2) (w 0x400980110f2e 0x2102000c9390006 0x2a43a240038252 0x460158748800f))) (q (q (w 0x82408e83cd0079 0x1f4c085813a8027 0x86000811a803b 0xb621286590141) (w 0x162c5128b2f0389 0xdb201ec51d160a 0x40f740418002 0x14600081d6809f)) (q (w 0x38202bc00101a5 0x4152405b8002 0x1ae000822e80c3 0x37a037c00103f1) (w 0x415540758002 0x27600081128127 0xae2050c00102fd 0x415e40a78002)))) (q (q (q (w 0x2be00082c28153 0x7ca058c0010261 0x43ed40b98002 0x32600081b08187) (w 0x73a066c0010609 0x40ff40cf8002 0x34e000832e81a3 0x11a06ec00101c9)) (q (w 0x419c40478002 0x166000805881bf 0xe2a011c0010045 0x410840e18002) (w 0x9e000802681c7 0x61206dc00101b5 0x406a40e58002 0x39e000815281ab))) (q (q (w 0x3b206cc00101b1 0x407c40ed8002 0x6000800a81e3 0x2de2005c30111f5) (w 0x1dc3df40f382ce 0xedc04283f680ef 0x2162d88445081e 0x81207ac1730f0d)) (q (w 0x39c12080510132 0x23543a3409981ca 0x44607280a081f3 0x44404e891d0ea9) (w 0x26407382410002 0x24b402581428133 0x235c0c581490ac2 0x14dc04c81a1091e))))) (q (q (q (w 0x39e0718ad48097 0x1d6c088c2450099 0x1d8442d81950562 0x44e04c83cb0036) (w 0x2dc2f080ef0a01 0xebc2bc84470a6a 0xa8457c81890d72 0x46e26f809900a2)) (q (w 0x594280887f12a5 0x1ae41d785790a6a 0x6540cf899d0c8a 0xf2c00d80990312) (w 0x15a08ec4df0eee 0xa8c0878155173a 0x82c077811d024b 0x123c08d827504f2))) (q (q (w 0x62c1e5801b00a2 0x1e5c2ff80990066 0x44c01382970f7a 0x27c1d780ac8237) (w 0x14d421881810aea 0x88c0a48a1d01ae 0x70402880b7052e 0x105c4fa8164813f)) (w 0x62402d809f133a 0xf2c00d82a1007a 0x137c28e80990066 0x7b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12953559080),(1,72846562326919316090921000),(2,2072663),(3,1013427572023410752),(4,16980385985),(5,68726859554854),(6,14631420108),(7,138555177050236),(8,8412728674055684390976),(9,1044936279761084456),(10,136353804157048),(11,1015915),(12,76170886965394621619732520),(13,876630),(14,1139534415212568721),(15,9335083949321121300566),(16,1876161),(17,1581222),(18,2040039),(19,86869740625950),(20,1139543211977056444),(21,123708011126896),(22,309518863766134897504745373742),(23,1044958823239581894),(24,76472675166984964844036157),(27,262474421784304874883813572648),(28,9798992004),(29,1139543212245655767),(30,5132046386042076453195035653447742),(32,1581241),(34,139104932773974),(35,1892581),(37,1031392491972911169),(38,32038969482771267359940639),(39,12685090965),(40,179),(41,62129185677377),(42,139103322218711),(43,1315106069726666756),(44,12953002096),(46,140754200223784),(47,1728637),(48,12617973924),(49,16644751480),(50,16175145000),(53,2039998),(54,594281042293027091713698594929),(55,12349333652),(56,8389533797),(58,12953559214),(59,138546787582048),(60,6778658893),(62,71335220530913249177690252),(64,991319),(66,745503),(67,8892375605646690869288),(68,1040437629144154287),(69,127558450077903),(72,1026888891473068096),(73,17181909224),(74,1117016410968490048),(76,1876008),(77,596755108982728814333239803944),(78,16980091054),(80,1507503),(81,1153060609539620950),(83,136352394838046),(84,1581246),(87,16980123812),(88,125350835830825),(89,12349390995),(90,436896447284453406),(91,97868078956703),(92,103366442500229),(93,37783101327077308130410554),(94,68723839303727),(95,136905372803112),(97,1139547611097202752),(99,15101255884),(100,139105066746028),(101,55531914207237),(102,1153060609002799291),(103,1153060609002799278),(104,1153060609606779054),(105,17181909208),(106,11611185192),(108,16979959848),(109,11074052136),(110,1062975421309100165),(111,1507494),(112,1581215),(113,2039993),(114,1515560),(115,16711983319),(116,132503030833192),(117,77380144848943668265959486),(118,1121515068900384871),(120,1105960),(121,1139547610023649320),(122,117655798071382),(123,11745419304),(124,123158187925568),(125,15503515688),(126,136903559970902),(127,58280290951246),(128,42540427928838137373727211241558245496),(129,1035923583015108649),(130,9150666052579048063017),(133,1139534415615680718),(136,32038969482772916627382303),(137,1031447474399092767),(138,963875881762865213),(139,1819512527936544812),(140,8560329705424709935237),(141,5111781307598974778075696543359041),(143,16107044928),(144,1015895),(145,1013428126544085056),(146,2150183025642118748241736491122692),(147,9335137996365679485104),(148,132504104607784),(150,1013427572224737344),(153,972895724596158547),(155,1769972931565568044),(156,8486371569801492480041),(162,9445872500154771898583),(164,7382507579),(167,62129320009773),(168,8560329705974398075012),(172,106115221520531),(173,87),(175,15638257704),(176,68727664648261),(177,77380587570808037050081478),(178,222657279180804),(179,16711622696),(182,12953526312),(186,16711868456),(187,1026926826234871904),(188,132503030849576),(189,9335137992517187502295),(195,8389361729),(197,4362461225),(199,34155881069790816532463647),(204,56631627472966),(205,132503634845736),(209,1153027620096827432),(213,101166748106911),(215,2535563674878353806357027938058284),(217,76473450434700800018809047),(219,62127776178221),(220,11954053164698899677188),(221,4169441595549603405855),(222,139103255052384),(223,76473118393306923222622416),(224,12819202207),(227,1013428124329844829),(228,5903611202506423386220),(229,8412728730129971986462),(230,58280895021134),(234,309519165886922851918858076226),(236,614090803521254707483098251305),(237,2150173131189928875084353894891524),(240,495452590437032015),(241,563012080190726185),(242,309518561313274019620881670188),(246,309521886191364380377527730220),(251,1139534965237276850),(257,118210855846020),(269,67707741582311625402621983),(270,4362584109),(275,16711688304),(277,272378848977420079788173148204),(282,563012082942648386),(283,68726255534125),(297,4362444841),(301,68727060684848),(312,16913186940),(313,9335137992517187469517),(344,794655),(347,16711950529),(349,1459221260352978948),(380,179226167328839),(382,807170154837666518222624120846),(389,4132561619850535206916),(401,56631627358255),(415,262472306053440095837630251038),(417,4612194985665668923458),(427,109408789782626),(433,1085493419378925701),(442,54981084463108),(443,7114367073),(474,436896447284363268),(520,68727060865089),(582,15436906723),(584,1157557610485874752),(590,508962287793840164),(638,136905372737751),(640,67627347927078),(663,131957302001805),(674,13503521126143398363182),(680,131407076245678),(682,272378848977474111987511558184),(695,68723839180841),(773,218257487446020),(776,222655533957124),(777,3318039),(778,224854557212676),(780,179226771374151),(784,3318029),(785,3318031),(787,387345853850992644),(790,8389140539),(792,3252517),(795,3252519),(798,8389435469),(800,1783483730447679532),(801,1819512527466643500),(808,14942340130748496445506),(815,3252549),(816,3318085),(819,3318087),(822,3318097),(823,14610298737421724516418),(898,37480832969660160073408558),(901,123709487833223),(944,4362567711),(994,8389378110),(998,12027772588649064611918),(1000,8389361724),(1001,15101255887),(1017,127008090284242),(1019,1121520016703504543),(1023,122060287959175),(1025,136905372737720),(1032,8389509151),(1038,106115221569708),(1042,309519165997544756919495245870),(1062,62129655373872),(1063,8389492796),(1067,136904298913985),(1069,4362469407),(1070,62126769381407),(1088,8389492828),(1089,811076),(1112,8389140542),(1129,794718),(1136,1040437078246555688),(1137,8389402655),(1149,1024082),(1156,118761685827731),(1159,60480052568102),(1160,136904567431352),(1165,33551491928950896100589612),(1166,1024060),(1167,12684107807),(1171,62129320009766),(1173,7584145475),(1182,6644547646),(1187,101166815166623),(1197,14610384314611744227394),(1203,1024065),(1204,56631627399206),(1211,1220743),(1218,136904768676024),(1230,14905446628855839596585),(1231,495455339417157668),(1248,10847144908894574551076),(1250,4501460462632102674469),(1255,218257487634463),(1266,477437092013129732),(1270,8389361723),(1272,68727060865116),(1288,55531578957860),(1294,6308765755),(1297,1085494518219309201),(1301,753683),(1306,6510313503),(1312,7382483003),(1320,16040018014),(1324,8892267488468503093393),(1331,1126026365982359730),(1349,68727060881470),(1369,9335178533710866424028),(1380,1153058409979617464),(1386,136904567349432),(1387,9298194932881452474438),(1391,9445818463007429894320),(1395,8389402684),(1396,9445818456959444811991),(1397,7248584771),(1404,35738288988177),(1405,10884011393588319059984),(1414,11878801439),(1419,140754200223928),(1420,508967236401635369),(1473,122060287959187),(1478,67077793480783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x184420983b90575 0x12ca02dc66102ca 0x267204fc2d305ae 0x6c04c848f00b6) (w 0x16c08b40ad8796 0xa8c087815500b7 0x3bc04f80d7815a 0x123c13a82790416)) (q (w 0xcc1e5801b00a2 0x914056409f8132 0xa8414f803d0ede 0x44c0138033013e) (w 0x78201ec11b0132 0x178411585e50afa 0x1aac1d785750a6a 0xa8410e8189033e))) (q (q (w 0x18642ef409f8316 0x15d429a8501096a 0x26743558667075e 0x6c04c8189033e) (w 0x82c077812509be 0x137c04f827504f2 0xf2c00d8051091e 0x147404c80330316)) (q (w 0xf608d803d0f26 0x15d429a81490159 0x2be40c486af075e 0x1d8c04c80330542) (w 0x27e26f851d008e 0x9e410580ef01ad 0x144247809f04ea 0x26401983cb0036)))) (q (q (q (w 0x16a04fc0470ec6 0xcc1e5801b091e 0x27c3c6405b8132 0xf43d480470f5a) (w 0x874088403d808e 0xf2c00d827f0ec2 0x2b604c8777013f 0x1c2c1b18b830071)) (q (w 0xf84056802708aa 0x35e2d480ea815b 0x27a056c03b0159 0x80a04fc0990ede) (w 0x2e0c294859101ba 0xf8406383d907ba 0x27c01380dd88aa 0xf601e80ad0f7a))) (q (q (w 0x55406e805b0f19 0x9d410580ef021e 0x1d8c3d686cf0542 0x14442d82a30096) (w 0xf404c81a1008e 0x123c12b81ec807b 0x62c316856f0b56 0x107c15d405b8132)) (q (w 0x123c30881650772 0x6844e0892b013f 0x18dc32f805700b6 0xcc32086430c62) (w 0x123c2b7862d0316 0xf404c83cb0036 0x2844bb8102807b 0xf6073803c80af))))) (q (q (q (q (w 0x1fc3ab801f0435 0x259c01e8271002e 0xcc1da809910ba 0x9c400f81bd0eae) (w 0x27a00bc03d0132 0x18b432086430cbe 0x62c01980170ade 0x26401e87570036)) (q (w 0x81c02b806e802f 0x5e0ad8016803f 0x143441280330371 0x45c1a1825b0cc2) (w 0x12c0f1824704fa 0x1dfc15182a10a6e 0x11c247801b0eae 0x26400b81a1007a))) (q (q (w 0xac43a3401782b6 0xf602c80170d86 0x1d0436181bb0e8d 0xf401080170132) (w 0x843a9403d8036 0xf600b803d0097 0x22041e4825f0615 0x1d5448e80330846)) (q (w 0x123c02c87510076 0x290201dc099002e 0xf8409940578502 0x1b0c019807b06ea) (w 0x11c00b848f0e96 0x1c01080990076 0x5c01e804b002e 0xf2c0408062800f)))) (q (q (q (w 0x25c05a4007800e 0x26400b8741000e 0x1d5201dc0170e8e 0xf600b800701ba) (w 0x5841ef891b06ad 0xf241d98583076e 0x108c47d824b04be 0x1d0401e85ab123a)) (q (w 0xec22a80470e96 0x38400380170e8a 0x1d12003c15b000e 0x5c00380e315aa) (w 0x2b242fa80f88077 0x5c01d800701c6 0x18042718092802f 0x5c01d8005000e))) (q (q (w 0x8400380e31222 0x11ac21e80fe800f 0x5e00d841708ce 0x8742438245006d) (w 0x9d43c6829f0646 0x39406f820501f6 0x1c3c5801b00a2 0x9fc10e804c8043)) (q (w 0x1a44e283c6806f 0xee087860b0772 0x41c33482f912d1 0xb8c243849b0c2a) (w 0x1a3c33780570a8a 0x273c01b844b088a 0xcc42e885b00f6 0x24f424c403d8316)))))) (q (q (q (q (q (w 0x684382810d0532 0xe6417e4047943a 0xec2ed8031121e 0xa8413a820b01de) (w 0x194401f808f008e 0x124202840f0842 0x199c336816500ce 0x190431386210c46)) (q (w 0x14450e80370c86 0x94c0c580330036 0x1e4a018c03512ce 0x66458c878d1446) (w 0xcfc1b7837306d6 0x28ac1e3842105c2 0xc401e86270772 0x259c01a87970d56))) (q (q (w 0x1e2c3ad80210066 0x5e003801b002e 0x1e448e81e50015 0x53406c846b0eaa) (w 0x3bc47081c10e96 0x10d436180df040a 0x39420b88d30882 0x1d243a087470162)) (q (w 0x2e0038051002e 0x1df43c083770ef5 0x2e003800b002f 0x5b402880d91039) (w 0x36c0ac80388043 0xc6078816d01aa 0x28d436689f10db1 0x8420b8059000e)))) (q (q (q (w 0x16201fc00b01c2 0xc40578797046a 0xfc3c5875b0f1e 0x2c2018c0070016) (w 0x220c065403f800e 0x14bc0e4404785ce 0x154c2d485d70a0a 0x273c4ad4049800e)) (q (w 0x16428389f1171a 0x1e3c3ad87970b56 0x76a025c0070f16 0x112c22289e51422) (w 0x1640548275031e 0x12c05780c1008e 0x1d6c3c780e10d96 0x2c018803f0f16))) (q (q (w 0x238c0534031800e 0x2c01887950f7e 0x1e54058800b0042 0x2612005c0070062) (w 0x2c010c0bf02ce 0x3f408a8ae68063 0x1e12018c00b0062 0x3d43be878103aa)) (q (w 0x180402e875701fa 0x1c00585990062 0x2c010877a8063 0x843008b168043) (w 0x2c0b380310ef6 0x840ba80448043 0x5d400540218016 0x2c11380208063))))) (q (q (q (q (w 0x1d5c0ea80fc8043 0x1e043be859901ea 0xc43bd8021000e 0x8600380b10016) (w 0x38c1f284e90b49 0xc600580210f26 0x1e3401883e501d9 0x5c00580250042)) (q (w 0x3dc4a3400b800e 0x56c005401781ca 0x1940df8ae88017 0x862f783e10756) (w 0xc6229810b0199 0xfe09380210336 0x1940e58b0d024d 0x1c3be800b0042))) (q (q (w 0xde50e8036808b 0x42c0d984310396 0x1d7c1f080450fa6 0x1c3be800b0f36) (w 0x2c23081770e92 0x14003879f0f46 0x213a002c0070f46 0x18b412b87d1005a)) (q (w 0x1412b80bd000a 0x16003800b0022 0x2c008c0e31005 0x1c3cf80050f42) (w 0x17bc06b85d2800b 0x194001402d8016 0x141401640038756 0x11613980c6805b)))) (q (q (q (w 0x2cc3f982f515ad 0x3c404d83bd1212 0x1941f0812701ca 0x1b6407281aa8097) (w 0x17bc0188020809b 0x3a40bc885b009a 0x2c02581890336 0xc601e80368043)) (q (w 0xb5c3bb802d092d 0x624120803105a2 0xb613f885b0ec2 0x6644f281c70d71) (w 0xbd418187ad006a 0x1b6422a803307ba 0x5ea01bc00b07c2 0x1154013403d80aa))) (q (q (w 0x840168037007a 0x8600d800b0756 0x2cc06480fb14cd 0x36405c8039077a) (w 0x1c02880e501e2 0x2dc07b809c806f 0x14406c8027006e 0x860108004807b)) (q (w 0x8201fc5ef007d 0x16440a8402192ce 0x46418187f31212 0x1d52026c3e109a6) (w 0x194025803f0252 0x16a42188a50807f 0x148c0da8ab30aee 0x42c006817b019e))))))) (q (q (q (q (q (q (w 0x51401a87d30d4a 0x1d5400583e10756 0x2c002803f0922 0x6ba006c02100b2) (w 0x108c47d89ed076e 0x1343a58487046e 0x1d0431e801b0016 0x164002800d0042)) (q (w 0x14d4060899e801b 0x2b7c2bc80610a0a 0x216c3b081890482 0x2c1d585ef04fe) (w 0x732010c0e500ca 0x25a4202890f06e2 0x5c07780d10efe 0x1b2400980c9010e))) (q (q (w 0x36403280e50042 0x4e00585ef0f02 0x2c1d587810059 0x296420280ce802f) (w 0x1aa431380a51456 0x5c3648035008e 0x1e242f787570026 0x34002800b0756)) (q (w 0xac006874512ce 0x247c01e400d8016 0x47c3c28013806e 0x1ad200bc00d0f7a) (w 0xc436a8035003a 0x1e1400287bd002e 0x3408f87af0ede 0x3408f89670016)))) (q (q (q (w 0x360618752800b 0x1cc03e80430405 0x2341ea804f024e 0x3340b180a1036a) (w 0xa41398523019e 0x5143e980c70216 0x2ac02885ef07c2 0x13f41f083ab0202)) (q (w 0x5e23080770bde 0xf8400b84550089 0x2c14b846100ee 0x5c004800c802f) (w 0x2c230800500ee 0x340518786801b 0x2c23080770bde 0x68c2a8400d800a))) (q (q (w 0x19404580010006 0x600585fb009a 0x1f1421887ff0271 0x10400583e100a2) (w 0xc13a80a88007 0x1d4c000800b009a 0x340028423030e 0x1e1a000c00b09fa)) (q (w 0x400580050022 0xe2f580d28003 0x463c2800d87c6 0x9fc00888b1001d) (w 0x2c42b87510daa 0x400287bb0f0a 0x3c02f87f68023 0x1eec3c2800b01e6))))) (q (q (q (q (w 0x5e0008011000a 0x5c02880e3003d 0x143dd80250022 0xf2c00a40018002) (w 0x60ad8000800b 0x62008c0c50939 0x155200ac0fb02be 0x121c191814f0292)) (q (w 0x1eb200bc0010a6e 0x4c3d18017002a 0x4e003801b01e2 0xe418182ed03b1) (w 0x1c2c5c183dd0746 0x42a983e1018e 0x9c003800b08aa 0x259c000801310ba))) (q (q (w 0xf8c001800e8027 0x3b43cc40038016 0x4c00583e3004a 0xc20880070002) (w 0x81a001c0010026 0x1df400b877f01f6 0x39402880030f02 0x199c3e6400f800e)) (q (w 0x15840a78369022e 0x1e0429b8487095e 0x684001877d0542 0x4e0038001001e) (w 0x101401d85db0091 0x20c5158109014a 0x18d401a89c10d52 0x45c09b86410c26)))) (q (q (q (w 0xcc0c587810eae 0x216c364801304f2 0x1e2415182410542 0x1df400580010342) (w 0x56003800f0006 0x2704426834915f5 0x142c00881b7006a 0x62c0098015018a)) (q (w 0x68400584610546 0xc3be8001001e 0x4541514011800e 0x3c0d08003052e) (w 0x242001c0110002 0x37a007c00708c2 0x249c000401181ca 0x48c00487ac8027))) (q (q (w 0x4407780fb0026 0xc005812d001e 0x2c1f0802e8023 0x4b4028875503ee) (w 0x16642558105091a 0xc17a80010aa6 0x3bc01180070016 0x14dc24384af0026)) (q (w 0xc00780010022 0x2e4036400f8016 0x2c1f083031212 0x1d402880010aa6) (w 0x2402087ad0112 0x4b4028800f0246 0x252004c0030016 0x4b40048077001a)))))) (q (q (q (w 0x26001800b08c2 0x27b444080bb1021 0x43af8423010a 0x1d2400380e10d9a) (w 0xe00380090006 0xc2838aeb0469 0xe00d80010012 0x20400140098242)) (q (w 0x1c40018005001b 0x1c00680010f42 0x2a2c13a806a800b 0x260048001000a) (w 0xc00480530f31 0x1c0008005004a 0x1415b800a8003 0xc004874a8007))) (w 0x280250002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h27 h28 h36 h42 h44 h52 h58 h59 h63 h64 h91 h100 h106 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u42 (R u14 (R u12 Z472 12) 14) 42)
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u11 := (R (R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44) u140 140)
  have u4 := (R (R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44) u140 140)
  have u3 := (R u11 (R u4 (R u1 Z90 1) 4) 11)
  have u68 := (R u4 Z141 4)
  have u75 := (R u11 Z512 11)
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u91 Z1372 91),(R u101 Z2322 101),(R Z3314 u127 127)⟩,⟨(R u11 Z525 11),(R u63 Z1569 63),Z2486,Z3757⟩,⟨(R u91 Z982 91),(R u100 Z1797 100),(R u101 (R u85 Z2745 85) 101),Z4007⟩,⟨(R u85 Z1167 85),(R u101 Z1998 101),(R u57 Z2925 57),Z4127⟩⟩,⟨⟨(R u1 Z45 1),(R Z1446 u76 76),(R u42 (R u14 Z2347 14) 42),Z3378⟩,⟨(R Z776 u75 75),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R Z2588 u122 122),Z3900⟩,⟨Z1037,(R u100 (R Z1867 u68 68) 100),Z2792,Z4029⟩,⟨Z1200,Z2045,(R (R Z3100 u122 122) u123 123),Z4145⟩⟩,⟨⟨Z285,Z1500,(R u63 Z2392 63),Z3521⟩,⟨Z883,Z1651,(R Z2642 u123 123),Z3964⟩,⟨(R u85 Z1065 85),(R u101 Z1898 101),(R u63 Z2823 63),Z4065⟩,⟨Z1225,(R Z2112 u106 106),Z3168,Z1225⟩⟩,⟨⟨(R Z404 u68 68),Z1527,Z2435,Z3639⟩,⟨Z927,Z1712,Z2686,Z3984⟩,⟨(R u85 Z1107 85),(R u101 Z1940 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4088⟩,⟨(R u121 Z1280 121),(R u100 Z2254 100),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R u91 (R Z1392 u75 75) 91) u123 123),Z2332,Z3319⟩,⟨Z660,Z1582,Z2511,Z3813⟩,⟨(R u4 Z992 4),Z1808,Z2765,Z4012⟩,⟨Z1182,Z2019,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4131⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1458 21),Z2369,Z3428⟩,⟨Z823,Z1637,(R Z2593 u122 122),Z3908⟩,⟨(R Z1041 u68 68),(R u37 Z1873 37),Z2796,Z4035⟩,⟨Z1205,Z2051,Z3105,Z4150⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R u14 Z1506 14),(R u63 Z2401 63),Z3546⟩,⟨Z898,Z1656,Z2674,Z3971⟩,⟨(R u85 Z1073 85),(R u37 Z1906 37),Z2839,Z4071⟩,⟨Z1229,(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190),Z1229⟩⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z1539,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3651⟩,⟨Z931,(R Z1735 u36 36),(R u100 Z2690 100),Z3990⟩,⟨(R u85 Z1112 85),(R u37 Z1959 37),Z2893,Z4092⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R Z2272 u76 76) u106 106),Z3301,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1424 91),(R u14 Z2339 14),Z3325⟩,⟨(R (R (R u14 (R Z693 u10 10) 14) u16 16) u142 142),(R u91 Z1591 91),Z2547,Z3823⟩,⟨Z1016,(R u100 Z1847 100),Z2769,Z4019⟩,⟨Z1191,Z2026,(R u121 Z2942 121),Z4136⟩⟩,⟨⟨(R u12 (R u4 Z152 4) 12),(R u85 Z1478 85),Z2382,Z3491⟩,⟨(R u21 (R u1 Z836 1) 21),Z1642,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3912⟩,⟨(R u21 Z1049 21),(R u37 (R Z1888 u5 5) 37),Z2803,Z4041⟩,⟨Z1216,Z2057,(R u63 (R u57 Z3117 57) 63),Z4155⟩⟩,⟨⟨Z336,Z1513,Z2412,Z3560⟩,⟨Z906,(R u37 (R u1 Z1666 1) 37),Z2678,Z3975⟩,⟨(R u21 Z1078 21),(R u37 Z1911 37),(R Z2858 u127 127),Z4075⟩,⟨(R u57 Z1242 57),Z2198,(R Z3205 u122 122),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z1550 u78 78),Z2468,Z3668⟩,⟨Z943,Z1757,Z2695,Z3998⟩,⟨(R u21 Z1133 21),(R u37 Z1970 37),Z2906,Z4096⟩,⟨Z1328,(R u37 Z2287 37),Z3305,Z1328⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1431,Z2343,Z3352⟩,⟨(R u11 Z737 11),Z1608,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3868⟩,⟨Z1024,(R u100 Z1855 100),Z2777,Z4025⟩,⟨Z1196,(R Z2037 u36 36),Z3052,Z4141⟩⟩,⟨⟨Z247,(R u85 Z1488 85),Z2387,Z3505⟩,⟨(R u85 (R u65 Z862 65) 85),Z1646,Z2630,Z3916⟩,⟨(R u85 Z1060 85),(R u101 Z1892 101),Z2812,Z4045⟩,⟨Z1221,(R u57 (R u42 Z2074 42) 57),(R u121 Z3150 121),Z4159⟩⟩,⟨⟨Z353,(R u14 Z1517 14),Z2421,Z3612⟩,⟨Z922,(R u101 (R u65 Z1692 65) 101),Z2682,Z3979⟩,⟨(R u21 Z1085 21),(R u101 Z1934 101),Z2869,Z4084⟩,⟨(R u121 Z1268 121),(R (R Z2219 u75 75) u123 123),(R Z3210 u122 122),(R u121 Z1268 121)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R u63 Z1557 63),Z2482,Z3691⟩,⟨(R u91 Z970 91),(R (R Z1787 u3 3) u36 36),(R u37 (R u21 Z2719 21) 37),Z4002⟩,⟨(R u85 Z1156 85),(R u101 Z1986 101),Z2910,Z4100⟩,⟨(R Z1338 u122 122),(R u101 Z2304 101),Z3309,(R Z1338 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u91 Z1389 91) u123 123),Z2325,(R Z3315 u127 127)⟩,⟨(R (R u11 (R Z538 u3 3) 11) u27 27),(R u63 Z1573 63),Z2487,Z3773⟩,⟨Z985,(R u100 Z1799 100),(R u101 (R u85 Z2746 85) 101),Z4008⟩,⟨(R u85 Z1168 85),(R u101 Z2000 101),(R u57 Z2926 57),Z4128⟩⟩,⟨⟨(R u65 Z67 65),Z1447,(R u42 (R u14 Z2348 14) 42),Z3388⟩,⟨Z811,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3901⟩,⟨(R Z1038 u68 68),(R u100 (R Z1868 u68 68) 100),Z2793,Z4030⟩,⟨Z1201,(R u100 Z2048 100),(R (R Z3101 u122 122) u123 123),Z4146⟩⟩,⟨⟨Z286,Z1501,(R u63 Z2394 63),Z3524⟩,⟨Z894,Z1653,(R Z2644 u123 123),Z3966⟩,⟨(R u85 Z1066 85),(R u101 Z1901 101),(R u63 Z2824 63),Z4066⟩,⟨Z1226,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3178,Z1226⟩⟩,⟨⟨(R Z405 u68 68),Z1530,Z2437,Z3644⟩,⟨Z928,(R u42 Z1729 42),(R u100 Z2687 100),Z3987⟩,⟨(R u85 Z1108 85),(R u101 Z1941 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4089⟩,⟨Z1288,Z2255,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u14 Z2333 14),Z3321⟩,⟨(R (R Z666 u69 69) u78 78),(R u91 Z1584 91),(R u121 Z2516 121),Z3816⟩,⟨(R u4 Z995 4),Z1811,Z2766,Z4013⟩,⟨Z1187,Z2020,(R u121 Z2939 121),Z4133⟩⟩,⟨⟨(R Z87 u68 68),(R u21 Z1461 21),(R Z2376 u106 106),Z3430⟩,⟨(R (R Z824 u76 76) u78 78),Z1638,Z2594,Z3909⟩,⟨(R u21 Z1044 21),(R u37 Z1875 37),Z2797,Z4036⟩,⟨Z1206,(R u100 Z2054 100),(R u63 (R u57 Z3106 57) 63),Z4151⟩⟩,⟨⟨Z331,(R u14 Z1510 14),(R u63 Z2402 63),Z3551⟩,⟨Z899,Z1657,Z2675,Z3972⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1907 37),Z2842,Z4072⟩,⟨Z1230,Z2170,(R (R Z3182 u64 64) u190 190),Z1230⟩⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z1541,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3661⟩,⟨Z932,(R u100 Z1750 100),Z2691,Z3991⟩,⟨Z1129,(R u37 Z1960 37),Z2894,Z4093⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2276,Z3302,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z1425 91),(R u42 Z2340 42),Z3326⟩,⟨(R (R (R u14 (R Z694 u10 10) 14) u16 16) u142 142),(R u91 Z1596 91),Z2551,Z3824⟩,⟨Z1017,(R u100 Z1849 100),Z2770,Z4020⟩,⟨Z1192,Z2031,(R u121 Z2943 121),Z4137⟩⟩,⟨⟨(R u12 (R u4 Z155 4) 12),(R u85 Z1481 85),Z2383,Z3495⟩,⟨(R u21 (R u1 Z842 1) 21),Z1643,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3913⟩,⟨(R u21 Z1052 21),(R u101 Z1889 101),Z2804,Z4042⟩,⟨Z1217,Z2064,(R u63 (R u57 Z3118 57) 63),Z4156⟩⟩,⟨⟨(R Z347 u69 69),(R u14 Z1514 14),Z2413,Z3606⟩,⟨Z908,(R u37 (R u1 Z1672 1) 37),(R u100 Z2679 100),Z3976⟩,⟨(R u21 Z1080 21),(R u37 Z1912 37),Z2859,Z4076⟩,⟨(R u57 Z1245 57),Z2201,(R Z3206 u122 122),(R u57 Z1245 57)⟩⟩,⟨⟨(R Z455 u75 75),(R Z1551 u78 78),Z2471,Z3670⟩,⟨(R (R Z957 u3 3) u27 27),(R Z1763 u106 106),Z2700,Z3999⟩,⟨(R u21 Z1140 21),(R u37 Z1972 37),Z2907,Z4097⟩,⟨Z1331,(R u37 Z2290 37),Z3306,Z1331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z1433,(R u14 Z2344 14),Z3353⟩,⟨(R u11 Z743 11),(R (R (R Z1627 u16 16) u28 28) u160 160),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3897⟩,⟨Z1028,(R u100 Z1861 100),Z2778,Z4026⟩,⟨Z1197,(R u100 Z2042 100),Z3096,Z4142⟩⟩,⟨⟨(R u14 Z258 14),(R u85 Z1490 85),(R u63 Z2388 63),Z3506⟩,⟨(R u85 (R u65 Z868 65) 85),Z1647,Z2636,Z3961⟩,⟨(R u85 Z1061 85),(R u101 Z1894 101),Z2813,Z4046⟩,⟨Z1222,(R u121 Z2102 121),(R Z3155 u127 127),Z4162⟩⟩,⟨⟨(R u4 Z372 4),Z1518,Z2426,Z3613⟩,⟨Z923,(R u101 (R u65 Z1698 65) 101),(R u100 Z2683 100),Z3981⟩,⟨(R u85 Z1103 85),(R u101 Z1936 101),Z2875,Z4085⟩,⟨(R u121 Z1271 121),(R (R Z2220 u75 75) u123 123),(R u63 Z3226 63),(R u121 Z1271 121)⟩⟩,⟨⟨(R u12 (R u11 Z513 11) 12),Z1561,Z2483,Z3694⟩,⟨(R u91 Z971 91),(R (R Z1788 u3 3) u36 36),(R u37 (R u21 Z2720 21) 37),Z4003⟩,⟨(R u85 Z1157 85),(R u101 Z1987 101),Z2911,Z4124⟩,⟨(R Z1339 u122 122),(R u101 Z2307 101),Z3310,(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R u91 (R Z1390 u75 75) 91) u123 123),Z2329,Z3317⟩,⟨(R u14 Z622 14),(R Z1574 u27 27),Z2488,Z3810⟩,⟨Z989,(R u100 Z1800 100),Z2753,Z4009⟩,⟨(R u85 Z1170 85),Z2009,(R u57 Z2927 57),Z4129⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1449 21),(R u14 Z2349 14),Z3425⟩,⟨Z812,Z1634,(R Z2591 u122 122),Z3903⟩,⟨(R Z1039 u68 68),(R u100 (R Z1869 u68 68) 100),Z2794,Z4031⟩,⟨Z1202,(R u100 Z2049 100),(R (R Z3102 u122 122) u123 123),Z4148⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R u14 Z1503 14),(R u63 Z2398 63),Z3525⟩,⟨Z896,Z1654,(R Z2645 u123 123),Z3967⟩,⟨(R u85 Z1068 85),(R u101 (R Z1904 u69 69) 101),Z2829,Z4069⟩,⟨Z1227,(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1227⟩⟩,⟨⟨Z406,Z1533,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645⟩,⟨Z929,(R u42 Z1730 42),Z2688,Z3988⟩,⟨(R u85 Z1109 85),Z1957,Z2886,Z4090⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2257 100),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1421 91),(R u42 Z2335 42),Z3322⟩,⟨(R (R Z668 u69 69) u78 78),(R u91 Z1585 91),Z2537,Z3817⟩,⟨(R u4 Z1001 4),Z1817,Z2767,Z4014⟩,⟨Z1189,Z2021,(R u121 Z2940 121),Z4134⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1462 21),(R (R Z2377 u78 78) u106 106),Z3488⟩,⟨(R (R Z829 u76 76) u78 78),Z1640,Z2606,Z3910⟩,⟨(R u21 Z1045 21),(R u37 Z1880 37),Z2799,Z4037⟩,⟨Z1213,(R u100 Z2055 100),(R u57 Z3111 57),Z4152⟩⟩,⟨⟨Z334,Z1511,Z2404,Z3557⟩,⟨Z901,Z1658,(R u100 Z2676 100),Z3973⟩,⟨Z1076,(R u37 Z1908 37),(R Z2853 u127 127),Z4073⟩,⟨Z1231,(R u11 Z2188 11),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1231⟩⟩,⟨⟨(R u65 Z437 65),Z1544,Z2462,Z3663⟩,⟨Z934,(R u100 Z1751 100),(R u100 Z2692 100),Z3992⟩,⟨(R u21 Z1130 21),(R u37 Z1961 37),Z2898,Z4094⟩,⟨Z1325,(R u37 Z2278 37),Z3303,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1427 91),(R u42 Z2341 42),Z3327⟩,⟨(R (R (R u14 (R Z697 u10 10) 14) u16 16) u142 142),(R Z1603 u127 127),Z2560,Z3854⟩,⟨Z1020,(R u100 Z1850 100),Z2771,Z4021⟩,⟨Z1193,(R Z2033 u36 36),(R u121 Z2944 121),Z4138⟩⟩,⟨⟨(R u12 (R u4 Z158 4) 12),(R u85 Z1482 85),(R u63 Z2385 63),Z3500⟩,⟨(R u21 (R u1 Z847 1) 21),Z1644,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3914⟩,⟨(R u21 Z1057 21),(R u101 Z1890 101),Z2806,Z4043⟩,⟨Z1218,(R u57 (R u42 Z2067 42) 57),(R u121 Z3137 121),Z4157⟩⟩,⟨⟨(R Z349 u69 69),Z1515,Z2415,Z3608⟩,⟨Z920,(R u37 (R u1 Z1677 1) 37),Z2680,Z3977⟩,⟨(R u21 Z1081 21),(R u37 Z1913 37),Z2862,Z4077⟩,⟨(R Z1256 u27 27),Z2207,(R Z3207 u122 122),(R Z1256 u27 27)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z1553,Z2472,Z3689⟩,⟨(R (R Z962 u3 3) u27 27),Z1765,(R u37 (R u21 Z2710 21) 37),Z4000⟩,⟨(R u21 Z1142 21),(R Z1983 u167 167),Z2908,Z4098⟩,⟨(R Z1336 u122 122),(R u37 Z2291 37),Z3307,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z1435,(R u14 Z2345 14),Z3359⟩,⟨Z770,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3898⟩,⟨Z1033,(R u100 Z1865 100),Z2790,Z4027⟩,⟨Z1198,(R u100 Z2043 100),Z3097,Z4143⟩⟩,⟨⟨(R u14 Z262 14),(R u85 Z1493 85),(R u63 Z2390 63),Z3517⟩,⟨(R u85 (R u65 Z873 65) 85),Z1649,Z2639,Z3962⟩,⟨(R u85 Z1062 85),(R u101 Z1895 101),(R u63 Z2814 63),Z4047⟩,⟨Z1223,(R u121 Z2106 121),Z3158,Z4163⟩⟩,⟨⟨(R Z401 u68 68),(R u14 Z1519 14),(R Z2432 u127 127),Z3632⟩,⟨Z924,(R u101 (R u65 Z1703 65) 101),Z2684,Z3982⟩,⟨(R u85 Z1104 85),(R u101 Z1937 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4086⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z2221 u75 75) u123 123),(R u63 Z3231 63),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u12 (R u11 Z516 11) 12),(R u63 Z1562 63),Z2484,Z3752⟩,⟨(R u91 Z979 91),(R (R Z1789 u3 3) u36 36),(R u101 (R u85 Z2736 85) 101),Z4004⟩,⟨(R u85 Z1159 85),(R u101 Z1996 101),(R u57 Z2923 57),Z4125⟩,⟨(R Z1340 u122 122),(R u101 Z2311 101),(R Z3311 u127 127),(R Z1340 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R u42 Z2330 42),Z3318⟩,⟨Z656,(R u91 Z1580 91),(R u57 Z2490 57),Z3811⟩,⟨Z990,(R u100 Z1801 100),Z2764,Z4010⟩,⟨(R u85 Z1171 85),Z2011,(R u57 Z2928 57),Z4130⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1452 21),Z2358,Z3427⟩,⟨Z813,Z1635,(R Z2592 u122 122),Z3905⟩,⟨(R Z1040 u68 68),(R u100 (R Z1870 u68 68) 100),Z2795,Z4032⟩,⟨Z1203,(R u100 Z2050 100),(R Z3104 u122 122),Z4149⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1504,(R u63 Z2399 63),Z3545⟩,⟨Z897,Z1655,(R Z2646 u123 123),Z3968⟩,⟨(R u85 Z1069 85),Z1905,Z2838,Z4070⟩,⟨Z1228,(R (R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1228⟩⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z1537,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3649⟩,⟨Z930,(R u42 Z1732 42),(R u100 Z2689 100),Z3989⟩,⟨(R u85 Z1111 85),Z1958,Z2887,Z4091⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u100 Z2266 100),(R (R u63 (R Z3237 u59 59) 63) u191 191),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1422 91),(R u42 (R u14 Z2336 14) 42),Z3323⟩,⟨(R (R (R u14 (R Z692 u10 10) 14) u16 16) u142 142),Z1587,Z2541,Z3821⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z1846 100),Z2768,Z4017⟩,⟨Z1190,Z2025,(R u121 Z2941 121),Z4135⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1475 85),(R (R Z2380 u78 78) u106 106),Z3489⟩,⟨Z830,Z1641,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3911⟩,⟨(R u21 Z1048 21),(R u37 Z1885 37),Z2802,Z4040⟩,⟨Z1215,(R u100 Z2056 100),(R u57 Z3112 57),Z4154⟩⟩,⟨⟨Z335,(R u14 Z1512 14),Z2409,Z3559⟩,⟨Z903,Z1659,Z2677,Z3974⟩,⟨(R u21 Z1077 21),(R u37 Z1910 37),(R Z2856 u127 127),Z4074⟩,⟨Z1235,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3192,Z1235⟩⟩,⟨⟨(R u65 Z441 65),(R Z1547 u78 78),Z2465,Z3665⟩,⟨Z936,(R u100 Z1754 100),(R u100 Z2693 100),Z3997⟩,⟨(R u21 Z1131 21),(R u37 Z1969 37),Z2903,Z4095⟩,⟨Z1326,(R u37 Z2284 37),Z3304,Z1326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 Z1429 91),(R u42 (R u14 Z2342 14) 42),Z3328⟩,⟨Z724,Z1606,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3866⟩,⟨Z1022,(R u100 Z1852 100),Z2776,Z4024⟩,⟨Z1195,(R Z2034 u36 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4139⟩⟩,⟨⟨(R (R u4 (R Z164 u3 3) 4) u36 36),(R u85 Z1487 85),Z2386,Z3501⟩,⟨(R u21 (R u1 Z849 1) 21),Z1645,Z2627,Z3915⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R u63 Z2811 63),Z4044⟩,⟨Z1219,(R u57 (R u42 Z2070 42) 57),(R u121 Z3138 121),Z4158⟩⟩,⟨⟨(R Z352 u69 69),(R u14 Z1516 14),Z2417,Z3611⟩,⟨Z921,(R u37 (R u1 Z1678 1) 37),(R u100 Z2681 100),Z3978⟩,⟨(R u21 Z1083 21),(R u101 Z1933 101),Z2863,Z4083⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z2217 u123 123),(R Z3209 u122 122),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z1556,Z2474,Z3690⟩,⟨(R u91 Z967 91),Z1782,(R u37 (R u21 Z2716 21) 37),Z4001⟩,⟨(R u21 Z1144 21),(R u101 Z1985 101),Z2909,Z4099⟩,⟨(R Z1337 u122 122),(R Z2299 u173 173),Z3308,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z1438,(R u42 Z2346 42),Z3372⟩,⟨(R Z775 u75 75),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2586,Z3899⟩,⟨(R Z1036 u68 68),(R u100 (R Z1866 u68 68) 100),Z2791,Z4028⟩,⟨Z1199,(R u100 Z2044 100),(R (R Z3099 u122 122) u123 123),Z4144⟩⟩,⟨⟨(R Z270 u5 5),Z1496,Z2391,Z3519⟩,⟨(R u85 (R u65 Z875 65) 85),Z1650,(R Z2641 u123 123),Z3963⟩,⟨(R u85 Z1064 85),(R u101 Z1896 101),(R u63 Z2815 63),Z4048⟩,⟨Z1224,(R u121 Z2109 121),Z3166,Z4165⟩⟩,⟨⟨(R Z402 u68 68),(R u14 Z1520 14),(R Z2434 u127 127),Z3635⟩,⟨Z925,(R u101 (R u65 Z1704 65) 101),(R u100 Z2685 100),Z3983⟩,⟨(R u85 Z1106 85),(R u101 Z1939 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4087⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z2222 u75 75) u123 123),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u12 (R u11 Z519 11) 12),(R u63 Z1563 63),Z2485,Z3756⟩,⟨(R u91 Z980 91),(R u100 Z1796 100),(R u101 (R u85 Z2742 85) 101),Z4006⟩,⟨(R u85 Z1166 85),(R u101 Z1997 101),(R u57 Z2924 57),Z4126⟩,⟨(R u91 Z1369 91),(R u101 Z2320 101),(R Z3313 u127 127),(R u91 Z1369 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
