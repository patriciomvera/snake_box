import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2752600 : Store4 := (node (node (node (node (node (lf 155655) (lf 12819243183) (lf 139103053652125) (lf 3408215)) (node (lf 112711552835717) (lf 4094124085) (lf 1044962122311188646) (lf 11275624488)) (node (lf 85835946946058649289785356) (lf 5839118407) (lf 811059) (lf 123159530176596)) (node (lf 30239321546759) (lf 1728595) (lf 3514795) (lf 30239321546759))) (node (node (lf 2483200005) (lf 11879702697) (lf 15101321423) (lf 3506533)) (node (lf 7674638256168252833928) (lf 103915996946589) (lf 876643) (lf 16912769148)) (node (lf 855771900466610318) (lf 5436399625) (lf 8389615707) (lf 138553498501216)) (node (lf 8486322024707362447522) (lf 1531270608053633044) (lf 3375401) (lf 8486322024707362447522))) (node (node (lf 4765048839) (lf 12282388627) (lf 123709890961617) (lf 3359091)) (node (lf 12282159251) (lf 12819292335) (lf 139104127590605) (lf 13087703092)) (node (lf 15100813457) (lf 12249124497688531337228) (lf 139104127525053) (lf 15100813457)) (node (lf 1044931881915957412) (lf 999917328870719638) (lf 3506485) (lf 1044931881915957412))) (node (node (lf 92918464454791) (lf 1396149973036711974) (lf 1603336999258325028) (lf 9664225296)) (node (lf 118757994446984) (lf 1630403) (lf 16040927409) (lf 16644489270)) (node (lf 88255274378863047984037892) (lf 16040730831) (lf 2105569) (lf 88255274378863047984037892)) (node (lf 11879686309) (lf 14967070931) (lf 3408201) (lf 11879686309)))) (node (node (node (lf 1335429) (lf 16040452263) (lf 9298167940976811278492) (lf 3211615)) (node (lf 9731956871) (lf 4094074925) (lf 136904835916005) (lf 1335363)) (node (lf 121508719730829) (lf 6912794631) (lf 2056403) (lf 15772319828)) (node (lf 56628540137479) (lf 6107619411) (lf 3457297) (lf 56628540137479))) (node (node (lf 11074084997) (lf 11879686289) (lf 14967070935) (lf 3457383)) (node (lf 46732801122323) (lf 851282596235411612) (lf 2056427) (lf 13087604776)) (node (lf 999903581619536014) (lf 180325276237832) (lf 16980598971) (lf 16644866148)) (node (lf 26940786663461) (lf 120960574963908) (lf 3506473) (lf 26940786663461))) (node (node (lf 11208351879) (lf 33538661720085) (lf 9445746397716005126304) (lf 3219847)) (node (lf 1761431) (lf 4228259873) (lf 1648378493627121710) (lf 125356405981236)) (node (lf 1351843) (lf 14832738501) (lf 1153060608667254972) (lf 1351843)) (node (lf 1044931881915941000) (lf 15101272279) (lf 3506487) (lf 1044931881915941000))) (node (node (lf 11342520453) (lf 104465887019174) (lf 1062977070778040484) (lf 126453501706256)) (node (lf 14496825480) (lf 5704884293) (lf 17248886993) (lf 14362001475)) (node (lf 125905692598437) (lf 16040714383) (lf 17249018081) (lf 125905692598437)) (node (lf 11611185293) (lf 123709890977949) (lf 3195211) (lf 11611185293)))) (node (node (node (lf 1597575) (lf 8781505959783715618958) (lf 53332690034775) (lf 3440993)) (node (lf 13892706439) (lf 8389107757) (lf 136904835915945) (lf 14362632278)) (node (lf 990895282853224588) (lf 127008023109831) (lf 1728691) (lf 125358687682646)) (node (lf 100617059377319) (lf 14295916691) (lf 3293461) (lf 100617059377319))) (node (node (lf 13221798021) (lf 3959857203) (lf 1827031) (lf 3244397)) (node (lf 46732801122309) (lf 1135011022027194524) (lf 13429720636300764741676) (lf 125355600674856)) (node (lf 6509830161) (lf 1695949) (lf 2072701) (lf 16644882534)) (node (lf 1333091880732508168) (lf 1540282755446358086) (lf 3260715) (lf 1333091880732508168))) (node (node (lf 13356032135) (lf 11363464594523139899412) (lf 6913040483) (lf 3441021)) (node (lf 12282159251) (lf 1441185969645944864) (lf 1958095) (lf 12214362166)) (node (lf 1351717) (lf 14832738445) (lf 140754267390142) (lf 1351717)) (node (lf 1925293) (lf 16711885013) (lf 3408193) (lf 1925293))) (node (node (lf 42333143965709) (lf 855784546461073558) (lf 1892455) (lf 98966515908636)) (node (lf 14698127515) (lf 55531042086981) (lf 1071986469257216176) (lf 15435874371)) (node (lf 99517413499013) (lf 6510223437) (lf 3227907) (lf 99517413499013)) (node (lf 8707709976289488437388) (lf 123709890928845) (lf 3391821) (lf 8707709976289488437388)))) (node (node (node (lf 1089541) (lf 3288703017) (lf 15101321435) (lf 3342691)) (node (lf 6493974569610265067656) (lf 68723570810909) (lf 16712016041) (lf 15436374118)) (node (lf 10403111055) (lf 963883583311200390) (lf 17181909208) (lf 138552827412566)) (node (lf 127005875314855) (lf 8043744303020015894674) (lf 3227941) (lf 127005875314855))) (node (node (lf 2617319431) (lf 12282405043) (lf 193520556818512) (lf 3244399)) (node (lf 47832446984211) (lf 1432179320012849198) (lf 15906676909) (lf 16644374568)) (node (lf 1319057) (lf 1053962173398220994) (lf 1711436586065690684) (lf 16912449643)) (node (lf 128104447402149) (lf 999917878962176198) (lf 3375413) (lf 128104447402149))) (node (node (lf 2751537157) (lf 12148162724) (lf 1876069) (lf 3383707)) (node (lf 14429905047) (lf 581699) (lf 16040911023) (lf 123157516910646)) (node (lf 55528894308389) (lf 7449731143) (lf 2105597) (lf 55528894308389)) (node (lf 3288703013) (lf 14967087323) (lf 3522881) (lf 3288703013))) (node (node (lf 95118293082253) (lf 16845873339) (lf 1612349146650951718) (lf 123155772080156)) (node (lf 14698111123) (lf 954875284410613892) (lf 1007715) (lf 2031811)) (node (lf 8412490009117514285188) (lf 14027448465) (lf 3326211) (lf 8412490009117514285188)) (node (lf 7449485359) (lf 139103322218653) (lf 3473749) (lf 7449485359))))) (node (node (node (node (lf 9518817198302440767492) (lf 16040468655) (lf 9298167940976811344076) (lf 3473751)) (node (lf 112711552966797) (lf 4094124061) (lf 1071984270166769830) (lf 12080930868)) (node (lf 10478020867438799962124) (lf 6912860231) (lf 679987) (lf 125358553464916)) (node (lf 56628540153895) (lf 5839167571) (lf 3547567) (lf 56628540153895))) (node (node (lf 4630683653) (lf 11879702673) (lf 15101321423) (lf 3539301)) (node (lf 1204243) (lf 139100905971885) (lf 1007723) (lf 98967321215016)) (node (lf 999887088542466190) (lf 180325276237892) (lf 8389615675) (lf 126459138850916)) (node (lf 8486285992611741450374) (lf 186922681532436) (lf 3408169) (lf 8486285992611741450374))) (node (node (lf 10134560903) (lf 12550824083) (lf 141302345474265) (lf 3252619)) (node (lf 14429642899) (lf 1564855) (lf 139104127393965) (lf 116560312827956)) (node (lf 303139) (lf 14027432133) (lf 1153060609606910172) (lf 303139)) (node (lf 8560081976655523119240) (lf 136903762043093) (lf 3522869) (lf 8560081976655523119240))) (node (node (lf 11342520455) (lf 1396149973036711958) (lf 1603340847750348836) (lf 116557896908816)) (node (lf 14496825494) (lf 1728707) (lf 17248936145) (lf 138550679928886)) (node (lf 88255274414894044026257412) (lf 14966972615) (lf 17249050873) (lf 88255274414894044026257412)) (node (lf 12685025453) (lf 9224371956933029675162) (lf 3424585) (lf 12685025453)))) (node (node (node (lf 1597573) (lf 12819226767) (lf 9298154428528259072156) (lf 3318163)) (node (lf 11745239183) (lf 4094074909) (lf 128108608659625) (lf 14227767331)) (node (lf 846764701413228684) (lf 56630687948871) (lf 2056371) (lf 16644735060)) (node (lf 88858040197222780681601030) (lf 5839151123) (lf 3522833) (lf 88858040197222780681601030))) (node (node (lf 13221568645) (lf 11879653521) (lf 1827035) (lf 3506535)) (node (lf 29139004465157) (lf 1135011022429913260) (lf 1941613) (lf 116559507521576)) (node (lf 1318945) (lf 180325276221448) (lf 2056411) (lf 138553766936676)) (node (lf 22542605918217) (lf 120960776315076) (lf 3522857) (lf 22542605918217))) (node (node (lf 13355835527) (lf 1387141674136125476) (lf 9445746397715736690848) (lf 3375485)) (node (lf 12282159239) (lf 1441185969645944864) (lf 1958119) (lf 126455917625396)) (node (lf 1368227) (lf 15906480325) (lf 17248805055) (lf 1368227)) (node (lf 10994736881380318609442) (lf 16711885015) (lf 3522871) (lf 10994736881380318609442))) (node (node (lf 11342585993) (lf 104465887019158) (lf 1044961022799544484) (lf 16644177936)) (node (lf 1269787) (lf 6778626117) (lf 17248886961) (lf 14362894422)) (node (lf 99517145063557) (lf 8781650092566125265038) (lf 3162371) (lf 99517145063557)) (node (lf 12684992653) (lf 139103053766869) (lf 3244363) (lf 12684992653)))) (node (node (node (lf 1335443) (lf 1450033) (lf 53332690001999) (lf 3490145)) (node (lf 927837190414786694) (lf 8389107741) (lf 16712016101) (lf 15301640227)) (node (lf 14966595735) (lf 118211393151111) (lf 137454121795762) (lf 126458199326806)) (node (lf 96218610196615) (lf 14698602707) (lf 3277079) (lf 96218610196615))) (node (node (lf 882795696314450053) (lf 3557187603) (lf 1827023) (lf 3309933)) (node (lf 10182836931262867980292) (lf 1564735) (lf 13429788191944845393964) (lf 126455112319016)) (node (lf 1319069) (lf 1794253) (lf 208915598884972) (lf 138553901154406)) (node (lf 1333091880732491784) (lf 1540282755446358038) (lf 3309867) (lf 1333091880732491784))) (node (node (lf 7305658333200028598407) (lf 1387141674136010772) (lf 106993846205060452603936802) (lf 3473789)) (node (lf 14429642899) (lf 175926021586976) (lf 1958063) (lf 13087719478)) (node (lf 29140078370853) (lf 1695823) (lf 140753462083774) (lf 29140078370853)) (node (lf 1532079) (lf 16711950553) (lf 3440961) (lf 1532079))) (node (node (lf 86321394720901) (lf 4228358203) (lf 1612349146651181126) (lf 100066027552796)) (node (lf 102814874558611) (lf 55531042021381) (lf 1153052362329948336) (lf 15436636262)) (node (lf 125906229502117) (lf 5436448785) (lf 3252619) (lf 125906229502117)) (node (lf 1433647) (lf 123709890928797) (lf 3375445) (lf 1433647)))) (node (node (node (lf 1409359877) (lf 3288702993) (lf 15101321435) (lf 3375461)) (node (lf 7674566190327676371080) (lf 103916399665309) (lf 1117020816129425576) (lf 1335403)) (node (lf 14966546583) (lf 1035941177349128326) (lf 16712007896) (lf 125359358771296)) (node (lf 127004935774343) (lf 1744981) (lf 3309861) (lf 127004935774343))) (node (node (lf 4764803079) (lf 12550840499) (lf 193520556818464) (lf 3285391)) (node (lf 47832446984199) (lf 12819325111) (lf 16980484301) (lf 138549740404776)) (node (lf 1843361) (lf 1679437) (lf 208915598770236) (lf 16913465468)) (node (lf 128104447402121) (lf 999917878962176150) (lf 3391797) (lf 128104447402121))) (node (node (lf 2751602697) (lf 12617949348) (lf 59930162274341) (lf 92368640737296)) (node (lf 10805764233) (lf 680003) (lf 16040714415) (lf 125356540198966)) (node (lf 55528894341157) (lf 7449862223) (lf 17249050849) (lf 55528894341157)) (node (lf 4094042157) (lf 14832853203) (lf 3547567) (lf 4094042157))) (node (node (lf 112710479126669) (lf 12819325083) (lf 128108608413863) (lf 125354795368476)) (node (lf 14698373275) (lf 1026932878448541828) (lf 1007699) (lf 16912449603)) (node (lf 1368103) (lf 15101206733) (lf 3350935) (lf 1368103)) (node (lf 4228243495) (lf 139103053717709) (lf 3490133) (lf 4228243495))))) (node (node (node (node (lf 1106053) (lf 12819226791) (lf 8265136760400524181660) (lf 3490135)) (node (lf 918828892453707908) (lf 8389107771) (lf 1071983720075411622) (lf 12215148598)) (node (lf 121508719730843) (lf 6912925767) (lf 1666398938913718322) (lf 126458065109076)) (node (lf 56627600613383) (lf 6107603027) (lf 3383707) (lf 56627600613383))) (node (node (lf 4630814725) (lf 97318390276241) (lf 1843423) (lf 3359079)) (node (lf 1543675923) (lf 139100905971869) (lf 1958123) (lf 100066832859176)) (node (lf 999903581619568790) (lf 1477224662940811272) (lf 2072827) (lf 15301697636)) (node (lf 8486322024707295297670) (lf 120960776315090) (lf 3424553) (lf 8486322024707295297670))) (node (node (lf 11208302727) (lf 1482805) (lf 9445746397716005191888) (lf 3449251)) (node (lf 1237127) (lf 1564847) (lf 9298226494919463764140) (lf 117659824472116)) (node (lf 319523) (lf 14832771277) (lf 1153060609606910140) (lf 319523)) (node (lf 1044928033423917192) (lf 14564384981) (lf 3359031) (lf 1044928033423917192))) (node (node (lf 9731907717) (lf 1396146124410372118) (lf 128108474179749) (lf 117657408552976)) (node (lf 14496743560) (lf 1859779) (lf 17248936113) (lf 14227767363)) (node (lf 99517413531813) (lf 16040714439) (lf 141304224751841) (lf 99517413531813)) (node (lf 15906250925) (lf 123709890978005) (lf 3457353) (lf 15906250925)))) (node (node (node (lf 1204359) (lf 16040583343) (lf 9298167940976408625308) (lf 3375457)) (node (lf 13892722831) (lf 8389107765) (lf 16712016103) (lf 14228414548)) (node (lf 990879889489084556) (lf 56630687883271) (lf 1859795) (lf 138552693194836)) (node (lf 88859811084653856798556166) (lf 14430150867) (lf 3178773) (lf 88859811084653856798556166))) (node (node (lf 11074117765) (lf 1466419) (lf 14967038159) (lf 3539303)) (node (lf 46731190509573) (lf 1135011022429913244) (lf 68726792429645) (lf 117659019165736)) (node (lf 2214830097) (lf 647245) (lf 2056379) (lf 15435915366)) (node (lf 1333091880732508196) (lf 1761367) (lf 3162411) (lf 1333091880732508196))) (node (node (lf 11208417415) (lf 1387141674136125460) (lf 9445746396616225063072) (lf 3391869)) (node (lf 14429642887) (lf 175926021685296) (lf 16040911055) (lf 12080472116)) (node (lf 1466531) (lf 13758931085) (lf 140754267521246) (lf 1466531)) (node (lf 1433773) (lf 136904298930389) (lf 3277119) (lf 1433773))) (node (node (lf 756683911430455428) (lf 100617260679318) (lf 1062975421309026468) (lf 138548129792016)) (node (lf 10537361555) (lf 6778691653) (lf 1153052362330144976) (lf 15301640259)) (node (lf 125906229469349) (lf 1712209) (lf 3187075) (lf 125906229469349)) (node (lf 15906349229) (lf 121510733455517) (lf 3293515) (lf 15906349229)))) (node (node (node (lf 1597587) (lf 3288719401) (lf 1576312652513886286) (lf 3514795)) (node (lf 82209907429036952849072136) (lf 33538661785629) (lf 15638241449) (lf 15302156388)) (node (lf 14966595727) (lf 127008023044231) (lf 140754200363224) (lf 15772336214)) (node (lf 127005338443943) (lf 14430134419) (lf 3391773) (lf 127005338443943))) (node (node (lf 1105927) (lf 3959873587) (lf 1843297) (lf 3342701)) (node (lf 10182981046450943836164) (lf 4228341815) (lf 16980484325) (lf 11275165736)) (node (lf 10805813393) (lf 1794255) (lf 1711436586065690684) (lf 2031723)) (node (lf 97318121824421) (lf 1540278906820018198) (lf 3178801) (lf 97318121824421))) (node (node (lf 1122313) (lf 103366241173668) (lf 15504023779) (lf 3506557)) (node (lf 118209782145171) (lf 175925887369248) (lf 16040714415) (lf 116560447045686)) (node (lf 55528357437477) (lf 5436465223) (lf 137454927200446) (lf 55528357437477)) (node (lf 1053944579064430754) (lf 1117015867454570708) (lf 3473729) (lf 1053944579064430754))) (node (node (lf 95117487743109) (lf 12819341499) (lf 1612349146651181094) (lf 116558702215196)) (node (lf 120407060603027) (lf 117111747289221) (lf 1153052362061512880) (lf 876611)) (node (lf 125906229436549) (lf 6510223377) (lf 3260675) (lf 125906229436549)) (node (lf 3288719399) (lf 139103322218701) (lf 3391829) (lf 3288719399)))) (node (node (node (lf 2483101701) (lf 3288670225) (lf 15101321431) (lf 3391845)) (node (lf 7674638256168252850316) (lf 139100906021045) (lf 893035) (lf 2031651)) (node (lf 14966546575) (lf 5436399685) (lf 140754200363224) (lf 126458870415456)) (node (lf 127005875364007) (lf 186922681647172) (lf 3211559) (lf 127005875364007))) (node (node (lf 2617434119) (lf 12148170899) (lf 1585320401457250336) (lf 3342703)) (node (lf 1252047976952643590) (lf 1564859) (lf 16980484269) (lf 100067638165556)) (node (lf 10805813393) (lf 7315529805) (lf 139105067049149) (lf 10805813393)) (node (lf 128104447385737) (lf 972895731106496662) (lf 3424565) (lf 128104447385737))) (node (node (lf 9740061023700435124228) (lf 1499191) (lf 1603340847750594628) (lf 98965710602256)) (node (lf 14563860617) (lf 811075) (lf 16040960233) (lf 126456051843126)) (node (lf 55528894275589) (lf 14027448519) (lf 2105593) (lf 55528894275589)) (node (lf 7315267629) (lf 16846135515) (lf 3342663) (lf 7315267629))) (node (node (lf 112711552868493) (lf 9224227824150620029082) (lf 1071984270166999238) (lf 126454307012636)) (node (lf 981886983818403986) (lf 1026937276495052932) (lf 1007667) (lf 16913031292)) (node (lf 30239724216359) (lf 14027432081) (lf 3416479) (lf 30239724216359)) (node (lf 7449468967) (lf 121510330736797) (lf 3539285) (lf 7449468967))))) (node (node (node (node (lf 1204357) (lf 11745419407) (lf 9298167940976811344028) (lf 3539287)) (node (lf 1171471) (lf 68723570860061) (lf 15638257893) (lf 548899)) (node (lf 121508719763613) (lf 5839052807) (lf 2056419) (lf 14227955796)) (node (lf 56628540203047) (lf 5704933395) (lf 3211529) (lf 56628540203047))) (node (node (lf 9463472261) (lf 11879686313) (lf 14967070935) (lf 3408231)) (node (lf 945853788618670227) (lf 139100905906333) (lf 1925347) (lf 11274838056)) (node (lf 999903581619568782) (lf 180324605132808) (lf 16980599003) (lf 15772450916)) (node (lf 1384489) (lf 118761551708356) (lf 3457321) (lf 1384489))) (node (node (lf 13355786375) (lf 29140480991253) (lf 9445746397716005191840) (lf 3187075)) (node (lf 1499287) (lf 4228358193) (lf 1957999) (lf 123157382692916)) (node (lf 811043) (lf 15906513101) (lf 1153060609606779068) (lf 811043)) (node (lf 1044931881915957384) (lf 136904298930391) (lf 3408183) (lf 1044931881915957384))) (node (node (lf 92918464454789) (lf 105015642841255) (lf 1062977070778040516) (lf 125353990062096)) (node (lf 118757994446984) (lf 1613893) (lf 17248919785) (lf 14228676692)) (node (lf 95119098552453) (lf 13893165199) (lf 17249050849) (lf 95119098552453)) (node (lf 12684992677) (lf 139103322218715) (lf 3490121) (lf 12684992677)))) (node (node (node (lf 1335431) (lf 16040452239) (lf 1826911) (lf 3408225)) (node (lf 11745222791) (lf 4094009373) (lf 15638257833) (lf 14362001443)) (node (lf 990895282853224602) (lf 98531217821735768159698950) (lf 1859763) (lf 123159664394326)) (node (lf 88859811120685952352403462) (lf 14698586323) (lf 3227925) (lf 88859811120685952352403462))) (node (node (lf 13221601413) (lf 3691421747) (lf 14967038159) (lf 3178861)) (node (lf 46732801187861) (lf 1135011022429847708) (lf 68726792429613) (lf 123156577386536)) (node (lf 6509830173) (lf 12175328519692063703106) (lf 16846119099) (lf 15772467302)) (node (lf 1333088032240467976) (lf 52232641372183) (lf 3244331) (lf 1333088032240467976))) (node (node (lf 13355901063) (lf 1387137825643986964) (lf 1859683) (lf 3416479)) (node (lf 14429905047) (lf 175926021685280) (lf 16040911023) (lf 16644472884)) (node (lf 1859747) (lf 15906611405) (lf 140754267521214) (lf 1859747)) (node (lf 1532077) (lf 15101272277) (lf 3375425) (lf 1532077))) (node (node (lf 1155085) (lf 104465886920854) (lf 1062977070777794724) (lf 92369446043676)) (node (lf 12550643867) (lf 5704818693) (lf 1153052362330144944) (lf 15302418532)) (node (lf 125905424130181) (lf 6510223439) (lf 3195139) (lf 125905424130181)) (node (lf 15906218125) (lf 139103053766813) (lf 3342667) (lf 15906218125)))) (node (node (node (lf 873787397950718084) (lf 3288719377) (lf 123710025195735) (lf 3539297)) (node (lf 114910844559501) (lf 68723570810925) (lf 136904835899561) (lf 15435874339)) (node (lf 14966841505) (lf 1035945575865442498) (lf 17181909224) (lf 16644751446)) (node (lf 100616656707719) (lf 14698569875) (lf 3178789) (lf 100616656707719))) (node (node (lf 1543577607) (lf 3691405331) (lf 53332689952801) (lf 3211631)) (node (lf 1237015) (lf 4228309039) (lf 15906676941) (lf 15771959336)) (node (lf 15100813469) (lf 1925327) (lf 208915598884924) (lf 2031851)) (node (lf 92919941079177) (lf 1540282755446259734) (lf 3244337) (lf 92919941079177))) (node (node (lf 2751537159) (lf 12617949362) (lf 8634112179769926238370) (lf 3539325)) (node (lf 14429642887) (lf 565315) (lf 16040911055) (lf 117659958689846)) (node (lf 29139809902597) (lf 6375989319) (lf 17249050873) (lf 29139809902597)) (node (lf 1417261) (lf 8255168603) (lf 3506497) (lf 1417261))) (node (node (lf 112709673787525) (lf 12685107355) (lf 1612345298024710182) (lf 117658213859356)) (node (lf 12550627475) (lf 125908377182341) (lf 1153051262549885104) (lf 2031683)) (node (lf 6641602578041397330052) (lf 15101206735) (lf 3293443) (lf 6641602578041397330052)) (node (lf 4228259887) (lf 123709890863261) (lf 3424597) (lf 4228259887)))) (node (node (node (lf 2483134469) (lf 11215841098488869093392) (lf 15101321431) (lf 3457381)) (node (lf 7674638256168252850312) (lf 139100906021021) (lf 909419) (lf 2031779)) (node (lf 14966841487) (lf 4765294601) (lf 2056315) (lf 16644833376)) (node (lf 6715398561535624495238) (lf 186922681647124) (lf 3227943) (lf 6715398561535624495238))) (node (node (lf 4764917767) (lf 12550856883) (lf 193520556703776) (lf 3482023)) (node (lf 1237139) (lf 12819292335) (lf 15906480301) (lf 12080144436)) (node (lf 15100813469) (lf 7315497029) (lf 141304224653533) (lf 15100813469)) (node (lf 792726454291169416) (lf 999917878962077846) (lf 3473717) (lf 792726454291169416))) (node (node (lf 9731907719) (lf 34638307581975) (lf 1603340847750594596) (lf 100065222246416)) (node (lf 10738647176) (lf 1614019) (lf 17248936169) (lf 15772074038)) (node (lf 88253503491431971867082756) (lf 14966989007) (lf 17249018081) (lf 88253503491431971867082756)) (node (lf 7315234853) (lf 14832853147) (lf 3375433) (lf 7315234853))) (node (node (lf 112710479093893) (lf 1548349) (lf 1071984270166999206) (lf 16644276252)) (node (lf 1286173) (lf 1630279) (lf 811091) (lf 117661971955796)) (node (lf 56628003282983) (lf 15101206673) (lf 3449251) (lf 56628003282983)) (node (lf 11879702695) (lf 139103053717661) (lf 3359063) (lf 11879702695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xec239ec3050761 0x184239fc30b0826 0xa8412d47418c8a 0x8e4135474382e2) (w 0x1d1e0b5825a8e8b 0x42a3a4c3830765 0x18723a5c1e703d2 0x19642ff474d8c9e)) (q (w 0x17123a8c5df0e9f 0x193c32647538cb2 0x24a3abc60f0eab 0x14242a64759841e) (w 0x1d761c783a48eb7 0xe7a3afc5250a85 0x3241dd47618706 0x1d96076810a8ec7))) (q (q (w 0x16523b3c45108e5 0x1dae30787698c9e 0x1db62ff86590be5 0x16543b7c64f0ba1) (w 0x1dc625a875e8b2b 0x151a3b9c6490bd1 0x196430647758a4a 0x1de63b683a08eef)) (q (w 0x14162c286410a09 0x16f2320c2c503a9 0x18fc301477b8c8a 0xb0c137477d8c52) (w 0x1e0627f84608eff 0x17d23c1c2c304d5 0x1e1e30787858c9e 0xec43bbc7770bfd)))) (q (q (q (w 0x1e2e30a86128f13 0x1dbc2dd478d8bae 0x17da3c8c2cb0f1f 0x14942a247938c8a) (w 0x1e5e3a985ce8f2b 0x48a3ccc1330241 0x1714130479b8266 0x1e7e25a85488f3b)) (q (w 0xcbc2d9860b0bd9 0x134c0ea47a18396 0x8f412b47a3894a 0x1e9e1c683a48f4b) (w 0x11823d4c19704dd 0x10c43b147ab8a02 0x1eb609980e08ec7 0x95a3d7c3ff0749))) (q (q (w 0x193c2dd47b18472 0x1a7c37c80168f67 0x1ed625d85488df3 0x18542e047b78802) (w 0x1eee12787b98bf6 0x1efe11787bd8742 0x1f0630f863f0bf1 0x10fa3e1c4610742)) (q (w 0xaec0ea47c58f0e 0x1f1e30a85fa8577 0xefa3e4c5570a2d 0x196431247cb883e) (w 0x1f36288826c8c4b 0x72a3e7c5030741 0x109422545b38b66 0x3d41f147d18276))))) (q (q (q (q (w 0x89c27b4397872e 0x9b434247d3897a 0xb3a3eac14b029a 0x1dec32847978f2e) (w 0xb3c3b7864c8ef7 0x169432285d28edf 0x1f5e281824c8ba7 0x1dce19787730c6d)) (q (w 0x191630886450bc5 0x1f6e21e87d98652 0x15c23eec5250a99 0xc2d787df8c86) (w 0xa7415181d48fc3 0xc3ef85ea8fc7 0x1d5c29b47df865e 0x92a3f3c43f0fcb))) (q (q (w 0x13e422f47e9845e 0x1fb611c82588fd7 0x1fbe2fa864f0bc1 0xf8a2c2c5850f39) (w 0x9823cec0f107de 0xa9c0ea47f1845e 0x56423047f3853e 0x15e62bd85788feb)) (q (w 0x11722bdc23d014d 0x17d430e839d09fe 0x1854302461d8afa 0x6b23fbc5c90c0b) (w 0x8fc0ea47f982b2 0x1ff6057839e8ff7 0xb3a3abc757087d 0x10ea3ffc43b0f1a)))) (q (q (q (w 0xa3412647898f12 0x200e1c183b09003 0xb3a3b7c76f0a6d 0x201e12688058f1e) (w 0x13bc1ae84bf0671 0x10ea25fc2e109ea 0x79427647e58fca 0x13b426281e589ea)) (q (w 0x202629681d4898b 0x179a3fbc7f704c9 0xca42d485e78c2a 0x10a41dd43298362) (w 0x203617683a29017 0x1942407c2ed0739 0x13ec1cf47938f26 0x160432885fb0a6e))) (q (q (w 0x16062de85c10afe 0x15c62b985710005 0x140c2bf85f7073d 0x160429b824d0ca2) (w 0x16f607781248ae7 0x14ca2fbc2ed0d91 0x178c1914651867e 0x15fe21f86110afe)) (q (w 0x16922f1c3750cb9 0x160c2d545a58e82 0x172a308c1b10b57 0x6540ea45cb8b06) (w 0x160e2c185c28e83 0xc8a2e1c7e10395 0x191421f47e18bc2 0x16062c0824c9023)))))) (q (q (q (q (q (w 0x16bc0e5481389fa 0x20563c9839e8b5f 0xcba40bc4f908b9 0xa6c0ea45eb8bd6) (w 0x13ec29b48198542 0x15f42fa864d073a 0x10ac07883e29037 0x1d342f043e38a56)) (q (w 0x207e0f38256903b 0xe822f2c63f0bc9 0x3bc13e48218fde 0x15b42b5800284fb) (w 0x15b607681248ad7 0x169a411c5a30359 0x1fdc1da45a78c7e 0x209e1618554904b))) (q (q (w 0x1552404c4a91011 0x153a414c52b0856 0xb8418c482b8a4a 0x13d41ae8318905b) (w 0xbdc235431985c2 0x20c61468534905f 0x1fc2419c159035d 0x3b408747978f2e)) (q (w 0x20de27e8536906b 0x16ec3268839849a 0xa343cb457d8afa 0xedc3bb843c8b77) (w 0x1e5e114809c8c9b 0x155241dc0ed014d 0x170441c483d857a 0xf4428d48398caa)))) (q (q (q (w 0xb4c3c6843e907f 0x210e2ae85169083 0x1884231484588f6 0xf2c28d48478c2a) (w 0x193c2fa839c9093 0x212e032809a8beb 0x1682426c5570e19 0x27a2e2c5c50cb2)) (q (w 0x158c27a484f80d6 0x214e09980e290a3 0x160614c80af0b01 0x10fa402c8050495) (w 0x175c30a83750c26 0x20e242ac21d05aa 0x1ff405785fb0c2a 0x212e039884a9073))) (q (q (w 0x20f242bc2770555 0xe0c41c483d8a5a 0x175c16a4839851a 0x184e21f86130c2a) (w 0x213a30ac21d05a9 0x73c158484f8456 0x31c13542ad855a 0x21661e885148563)) (q (w 0xe7242dc3d30a35 0x2176176853b0f26 0x186a42fc38d074d 0xd1c27746598cb2) (w 0x13fc239434789ea 0x22c04f4861876a 0xf361e6851890c7 0x15423f7c7ef0655))))) (q (q (q (q (w 0x205429b4865884a 0x11e43be83b4902b 0x13c028826c90cf 0x21ae40e832690d3) (w 0xc9a436c4ff08ed 0x8140d147518ea2 0x21be28887cd04d6 0xc143b0876d0769)) (q (w 0xa412c48718706 0x1f0422e487381d2 0x21d625585448f83 0x112a314c63f0c51) (w 0x107c225487786ee 0x1f5606787d490f3 0x17ea242c2ff0909 0x2dc13645fb908e))) (q (q (w 0x18fc30f484782f6 0x21ee244851a8c3f 0x118a43ec08b0421 0x95c0a8850b10ea) (w 0x12d42a2487f84b6 0x1c141c187129103 0x118432c85fe9107 0x114418282ed076a)) (q (w 0x196628782588bff 0xcaa2bcc5790005 0xb4050488580b6 0x22260458128910f) (w 0x96215dc2c10575 0x131c2a7488b82ea 0x824134488d8566 0x223e29282c10a9e)))) (q (q (q (w 0x962448c45108e9 0x2084193481f903e 0x17662ed85d89043 0xafc13782070251) (w 0x224e15d8744840f 0x11da44ac02d0221 0xc9a44bc30508a2 0x223c3f14899860a)) (q (w 0x9743ea488f8472 0x226e22a847c8fab 0x38a44ec02b074d 0x17ec1ce489f818e) (w 0x154426988088bf7 0x31c3c148a18aa6 0x2282452c2391147 0x1906265883d0c82))) (q (q (w 0x229e2a1850708d9 0x20240ea82bd0aa1 0x22ae176872a9153 0x22b601681e902f1) (w 0x22b21b4c3690eb1 0x52c0d047598292 0xc5e17083168343 0x115a170c2e10635)) (q (w 0xb8c1cc42e585ca 0xbe616f82f88637 0xbf217dc2df05f5 0x52c0cf42fd85be) (w 0x6960a581a4833f 0x5e20d1c14b0345 0x5240bb41798292 0xe661e2885e82ef))))))) (q (q (q (q (q (q (w 0x12c222bc49d0965 0x5140c544b1893a 0x63e0a2818e8317 0xc3a0c6c1450319) (w 0x50c0af430f85b2 0x12ce24f84c882bf 0x582229c4a108a5 0x50c0b141618286)) (q (w 0x128609e884a82c7 0xa0e8c1d1097d 0x15bc00144bf8aee 0xe2ba80028993) (w 0x72a2b7c5ad0395 0x17a419741cb8b62 0x15de2f6832e8aeb 0xd02197c5ef065d))) (q (q (w 0x186422943418be2 0xd06327834088a7 0x162a2c4c63f0b11 0x191c2b7458b8bb6) (w 0x132632484c88adf 0x163a2bac6490ae9 0x190c2cc458f8c86 0x167e321859e8b33)) (q (w 0x72a001c63b0005 0x182c2c841cb8c76 0x12fe30584be8b23 0x5a2bbc60b0aed) (w 0xb7c00b42e385c6 0x16b6354801685bf 0x5a2d8c6ef002d 0x1bf400b45db8dce)))) (q (q (q (w 0x17b637580168bd3 0x5a2f7c6d3002d 0x1b0400b45f18de6 0x5600a8338802f) (w 0xce2005c00b0671 0x53c17240118022 0xce60a3845285cb 0x16c2229c6810b59)) (q (w 0x1a342ed45ad8d2a 0x176e35085e88b63 0x17ba2f4c6910bd9 0x1a642f845ed8d0a) (w 0x5e34180168bdf 0x92a2f8c15908c5 0x170a305c1590f56 0x9340ab82330462))) (q (q (w 0xa40bc461984a6 0x182a31dc259103e 0x1be2305c7b30e9a 0x1cdc0058011002a) (w 0x32c06082de8c7f 0x32c06086f88c87 0x19260cc84808c8f 0xaba327c5cb04c5)) (q (w 0x964234823b0972 0x12540b6865904b6 0x12dc1bd84ec8d0b 0x207c15782568d53) (w 0x962296c50b0a5a 0x9aa360c16d047a 0xc1436546d38576 0x123c26584ee8dcf))))) (q (q (q (q (w 0x1c41b983408dd7 0xb7a038c4ad05d6 0x66423f43418722 0xdce24a84550996) (w 0x1bbe100820b0131 0x1bce1c383850fbd 0x118237ec8110655 0xe7427f825b02a2)) (q (w 0x9323d5c7850e9a 0x1f3e3d987850f9e 0x170a2b9c8130ae5 0x15420bfc17f030a) (w 0x8ec12b41858a4a 0x20460c188908fbf 0x1e72409c23b04f9 0x1e7629384290726))) (q (q (w 0x8f41ca80d3014d 0x98a456c0ed1097 0x109c31f48af846e 0x22ce0c184769163) (w 0x22c21a7c34f0a8d 0x60413248b1885e 0xd3401782fa916b 0x14ca45bc1110752)) (q (w 0x148c29b48b98946 0x18fa45ec2871177 0x35c37c48bf87fa 0xb5c1ce48c181a6) (w 0x15bc2da48c385b6 0xafe15f887c8b6b 0x61243ec5590fb9 0x140423b48c58586)))) (q (q (q (w 0x22e624e88b8918f 0x1872464c1db0a75 0x22ea465c4ad05e2 0xfc23b48bb850a) (w 0x7e40fa8890807f 0xd5c1ad847283f3 0xfe01e803e86b7 0x149416184310aa1)) (q (w 0x16de2b885b6919b 0x1172467c4cb09e9 0x205c29a48d188a2 0xb7e01882de8a6b) (w 0x2c00a80110b59 0x7760ee88c8902f 0xb7a464c4cb0aa9 0x13443ee42df8292))) (q (q (w 0x235625e879491a7 0xde404e48d78546 0x15643ba48d9811a 0x15dc31984b091b7) (w 0x85410c85b291bb 0x23862ac88d691bf 0x5400580110bd1 0x191419548e38e2a)) (q (w 0x173415c4645887a 0x173628385548573 0xe723ecc7d9087d 0xfbc31f48e5870a) (w 0xd2417d48e78802 0x26a474c3a5074e 0x2341bc8409026a 0x14a42a248eb866a)))))) (q (q (q (q (q (w 0x1f7410688a891db 0x151246bc8d7030a 0x23be0ea87e3097a 0x11fa478c7810739) (w 0x1574265854d0a0e 0x141c23e48f3891a 0x132c42288f58a9a 0x23ce2ae848d11e6)) (q (w 0x228247bc5cb0c59 0xa4c3b748f9858a 0x6c42e982ca8edf 0x174e28285f28597) (w 0x1e5247dc78d0875 0x12ac30e48fd8aae 0xd942aa461d91fa 0x24061ba864491ff))) (q (q (w 0x1eae3d5827f1035 0x240e2e7875304c5 0x6c2172c4a705c9 0x1e1c1cf44a78b4a) (w 0x9fc43a45a58876 0x21d61ca82e28f0f 0x1d7a482c4d10989 0x2723afc4bb07f6)) (q (w 0x153a483c2230116 0x1ec2484c4d3058a 0x22404c488f911e 0x223e2ab888e9217) (w 0x10f228ac55d0a29 0xd5e1b7832306ae 0x243617584ad08b9 0x752461c8c30dc9)))) (q (q (q (w 0x13c441e82270442 0x16d410f490f8996 0xadc0c382608b6b 0x244e0c482649223) (w 0x12ca487c48f121d 0x9c04e49158c6e 0x6441344917813e 0x246e21383b89233)) (q (w 0x211623e884508fd 0x14621b2c36505c1 0xccc203491d8796 0xdd421e4333881a) (w 0x27c0138084880f 0x82c0494027813a 0xcd420d81250246 0x24e2b28518810b))) (q (q (w 0x114a206c55f0a31 0x144a2b2c0bf018a 0xf4c049491f8636 0x248625a85428127) (w 0x1032491c04705c1 0x1ddc1d9492587a6 0x33c1dd47778876 0x24a627d87e4924f)) (q (w 0x1462495c06501d1 0xd8c170492d8ac6 0x24be1ca83bd0776 0x3a2498c06501c9) (w 0x1dda021c0e30086 0x38a499c7e509f6 0x1d5c29d49358192 0x96440f81788eaf))))) (q (q (q (q (w 0x24e603c80a0926f 0x11a2436c86d0e79 0x145a49dc4b902e6 0xbb42fd493d891a) (w 0x1cf43b6880e8bf7 0x250622a8468927f 0x15744a1c4930a2d 0x14dc27c8476928b)) (q (w 0x180430187550c52 0x251e18283830e7a 0x250a4a4c06501bd 0x1154422494b8ac6) (w 0x189443044898912 0x114422f48618e9e 0x44c08d810c929b 0xa440ee82d48227))) (q (q (w 0x77603480e88237 0x96c12b823d05bd 0x1bc445986a6929f 0xb7416c848d0932) (w 0x4ec22349518c52 0x2556097843a92a7 0x154a4abc7b90499 0x83c094495989a6)) (q (w 0xdfc224420f8aa6 0x96a4aec56712b7 0x132c2a6495f82da 0xe341e2876292c3) (w 0x11241b6832292c7 0x1344210855292cb 0x25a62b087d092cf 0x1bf24b5c0af0499)))) (q (q (q (w 0xb5c3fa496d86ea 0x10942a9496f85ba 0x1344219855292e3 0x193e327860692e7) (w 0x187c4b784930dd9 0xb5c16d839d0bf2 0x25de292890892eb 0xef24bcc5830c45)) (q (w 0xeea4bdc3bb06c6 0x1ac06f497d8786 0xd241d3497f8272 0x187c2304981874a) (w 0x10b44be49838b7e 0x240e48182ce92fb 0xeea4c2c5e5064d 0xefa4c3c3b9009e))) (q (q (w 0x24b206bc0d70626 0x1edc17c43138796 0x262e09f84469313 0x4a24c6c4930a39) (w 0x1eba4c7c2b3010e 0x261a3d7c38d078a 0x12d447649918a12 0x264e10084f291db)) (q (w 0x261a4abc9570741 0xa3429d49878726 0x265e2ae8518932b 0x254437685f9101d) (w 0x1b9416d88430926 0x1b46368899707a2 0x2824a8c4990a2d 0x13ba4ccc37d00f6)))))))) (q (q (q (q (q (q (q (w 0x25da1b0c4f706c2 0x1a1c2da49778ab2 0x156446b45b58dea 0x1bd60a8846e8d0f) (w 0x126a46bc4d509dd 0x4bc167449b834e 0x1e9e1e287a69337 0x202a368c6d10ded)) (q (w 0x45c073480b8726 0x26761c983ba822f 0x9ba4cfc13f01c5 0xd8c17080510a96) (w 0x1b4406783bd0776 0x9ac2a583be9343 0x2684437851110d2 0x103c1b684489343))) (q (q (w 0x12d42ac85429347 0x1e1440749a58a4a 0x2dc0bd877e934f 0x26ae1e885189353) (w 0x230e2f9855d1186 0x18941da89a908ed 0xb6c16c88c30e9e 0x210a461c6d105ba)) (q (w 0x230c37889a9891a 0xb82461c6f70de3 0xef41b1847b00a2 0x9ac288851b0776) (w 0xf2c36880cf04de 0x25d64ba86a688f7 0x146c4ba81bb01c9 0x1bdc1e586d1019e)))) (q (q (q (w 0x1fb20ddc8c30dd2 0xefa0dcc6d10372 0x68c4348045022e 0x81413383cb019e) (w 0x6ec35f81b9091a 0x11ec1e586d10a36 0x230c37486f70dca 0xeec2a58518822f)) (q (w 0x33c23d81170f9a 0x1ba437b83cb0da2 0xf2c42f41179186 0x45c46186e90dee) (w 0x6e610e81b2822f 0x3920ddc02b01c9 0x182c2f0832700aa 0xb5c16c86f707a2))) (q (q (w 0x152e24c883e88f7 0x1f3615982130599 0x1a9c2a5c54b0ded 0x152c0bc447b88f6) (w 0x8e412c881f0062 0x45c368847b0d7e 0x1ec435f447b88b2 0x11ec13f86d1051a)) (q (w 0x1ec6249883e88f7 0x11ee23d86ed0dee 0x11ec37d83d11259 0x16c330447b8dee) (w 0x18842f383270272 0x1afc2a586a712de 0x1bdc1e887ed01d2 0xb7c17b802b0dda))))) (q (q (q (q (w 0x11ec06580c10c86 0x1b4416b868905b2 0x124c28d40c1822e 0x146424b89a085b3) (w 0x6ec17e887b0a36 0x1bc437480cf0796 0x1b4406081170d12 0x4fc06f40c18dee)) (q (w 0x6ee21088d2822f 0xb3a07ac0f5014d 0xddc48242df851a 0x16c217ec5610662) (w 0x1c24008800b002a 0x146615e881288f7 0x88c0ea88091032 0xc5443a454b8452))) (q (q (w 0x71a18ac3bf0776 0xc9a321c1950442 0x198644b83050356 0x5da344c4cb0905) (w 0x7f40c546bf8062 0x19220c5c47308ee 0x2c42bc464988aa 0xe442bd46e98152)) (q (w 0x1bee15d882a8de3 0x7b4384c27503a9 0x246a409c5470a86 0x3143d6485f8726) (w 0x21d614b85368f5b 0x10e243dc3d501c5 0x122c32448c3863a 0x2ec45a81608c93)))) (q (q (q (w 0x16cc2d784bf0b32 0x92c0ef853a91a7 0x24163aa87b3052e 0x74e0e681d30555) (w 0x17fa155c2ed08c1 0xa4c3f245ff8706 0x51418284769237 0x50c1554145828e)) (q (w 0x3641364143828e 0xdfc0a0809e81b3 0x25be2888258828f 0x210a4bac4cb1055) (w 0x157448e49a18932 0xf1e1e3840c935b 0x50c2ae89ab0d15 0x1a5c0a286270e9a))) (q (q (w 0x1a3c2498693091a 0x50e34e8843135a 0x12ca0a2c375087d 0x59c0e4440d8ee6) (w 0x132c422468b80d2 0x1a4e163824a8d1f 0x1a3a1d4c5090751 0x16fc125468f891a)) (q (w 0xc417c46978b4e 0x12ec1bd84f68d3b 0x5041bf844a8ee7 0xb7616e8338908b) (w 0x25f219cc55912e9 0x123c3214975871a 0x1d761f5875c8c87 0x24ba296c5250a59)))))) (q (q (q (q (q (w 0xcdc17e492f801a 0xcde097876e85fb 0xe723b7c33111d5 0xdc41b780570de6) (w 0x50c0588323064e 0x25f622887f491d7 0x9cc052803f0b85 0x6b4127824b03ee)) (q (w 0x16ac2c187f104ca 0x50c0c1822f0b96 0x6b40ed824a84e7 0x8bc2d5858304e6) (w 0x6c12741db8306 0x1b44117858303b6 0xc7c230401b84ba 0x204424f801b0c46))) (q (q (w 0x11440c18477035e 0x76e3f7839c8037 0x256a139c55b0fb9 0x1ee4129431f8ac2) (w 0x170e2a2827f073e 0x1f223f7c18304c9 0x1984230495b8932 0x17e431285e50c3e)) (q (w 0x11441c1880f0be6 0x1a761a4869c8cc3 0x2052127c983049d 0x16da40ac4fd0a06) (w 0x87e0a1821f0b6a 0xbee018846505f5 0x16d6228830508e5 0x15222dbc727102d)))) (q (q (q (w 0x2112151c4bd0546 0x105240bc41d0792 0xed220ac5750c12 0xe4c1e04609860a) (w 0x2e411b82648727 0x1e14328839c846f 0x163405946518eaa 0x58a059c1430ad6)) (q (w 0x13642aa498383b2 0x26c62ab87dc935f 0x2ce05c80bb0165 0x26ce1bd83f70891) (w 0x43c10581eb0e11 0x82e092879b021a 0x98c130803d0179 0x18660a18618817b))) (q (q (w 0x15aa0bfc14302fd 0x50c001456b8286 0x13260a184c88007 0x15e2379c1430de5) (w 0x50c2b845798286 0x12fe0a184be8ae3 0x16ba2d9c1430b65 0x50c2b745af8286)) (q (w 0x72e0a181ca8adf 0x237a384c1430f41 0x50c37447a18286 0x50e0a188d28dd3) (w 0x234e1e883c50e2d 0x237e0318197038d 0x26d646983cb0dfd 0x26de38881590d59))))) (q (q (q (q (w 0xcba4dcc3750cd9 0x12fc2cd49bb8dd2 0x1ac07349bd82c2 0x26fe33f866b027a) (w 0x1e824e0c579065d 0x270e16782d5056a 0x27161b783010645 0x15142a485270809)) (q (w 0x71c01481c0880b 0x7bc0f68110938f 0x120c0a5874083df 0x2726435845c8e83) (w 0xc5618a82e1077d 0x92c12680211379 0x72e0e582b8937b 0xae620984110bd5))) (q (q (w 0x9bc13581910ff5 0x272e145896a8ff7 0x1fd24e6c2e91381 0x11c41649cf8a02) (w 0x274e243847e93a3 0xe9a4eac1590365 0x10c12b894f0a22 0x17162e281b0929f)) (q (w 0x1cf24ebc1830fe1 0xbb433049d98efa 0x8bc34b81b293b7 0x1afc233469782b2) (w 0x2e41d946bf88d2 0x277e063826e93bb 0x25f23c7c78f0599 0xc1443649e185da)))) (q (q (q (w 0x278e05f897e90db 0x9824f2c0c501bd 0x172c31288c7918e 0xef449180e093cf) (w 0x1d3c312886c9247 0x92612482d490db 0x27a628b855d0e6d 0xe0c1ce49eb8932)) (q (w 0x117440e832293db 0x1ade4f586b688bb 0x181413085030e79 0x225c316862b0b96) (w 0x103c16186df0306 0x12a42a7854d0566 0x124c39386b7094a 0x27a4246872f0e2a))) (q (q (w 0xb52252c55d123a 0x1e4c40744a991f6 0x1b7e09d89348d6f 0xb8238ac1590495) (w 0xbb41d0404b8096 0x1cbe11a82608e4f 0x11da317c56f0c5d 0x12fc3d0479382fe)) (q (w 0x904068883a903b 0x6042b840d18722 0xbac19148fb8b5e 0x247615982ce85d7) (w 0x1eb2252c4a50e6d 0x13e423a473780be 0x1eb603480de88eb 0x10fa49ac18310d9))))))) (q (q (q (q (q (q (w 0x2ec2b849e986e2 0x27be15a85ae93d7 0x6a616681a90fe1 0xe05e80030b25) (w 0x2f60bd8151037d 0x164e40782ed0f01 0xc7a3c0c0b10ae1 0x15842a949f1884a)) (q (w 0x27ce26584250586 0x63a393c7850e4d 0x7d60d781b303ea 0x6c24fac041035d) (w 0xb320d8c1af1306 0xb14415498383f6 0x52c449482b89b2 0x207c252823904da))) (q (q (w 0xc044e049f78472 0x4ec4f849c185de 0x7d62ce81f493e3 0x226a4fcc08900a5) (w 0x27f624389fb8996 0xa1e29182870a71 0x68a29cc33f0a75 0x134c26582710092)) (q (w 0x1262a885530a16 0x270617483071381 0x31c16180490251 0x27d601d89f48093) (w 0xed401e8037035d 0xa54129403793ea 0x132c4e9429582a6 0x60c23c49d388aa)))) (q (q (q (w 0x9ce26c827293eb 0x22ba26cc48708cd 0x115426c48af8172 0x75625281d489b3) (w 0x20623f9c4a50fe5 0x12942624819894a 0x19062528640898b 0x1f8a15dc4a50575)) (q (w 0x129445447e3894a 0x224e25288929153 0x2a369c4a50da5 0x1294008400b894a) (w 0x5625280148023 0x23ba343c4a50d0d 0x129448748ef894a 0x223e252888e921f))) (q (q (w 0x1bea409c4a51025 0x12942a546fb894a 0x82e252820a8a97 0x1d023fdc4a50ff5) (w 0x8d428244a5894a 0x3044e047418a46 0x27fe15b85b29383 0x67411184cf057d)) (q (w 0x5400885ee833b 0x1db430442bf8016 0x5340a482589403 0x5a425c846e9407) (w 0xb0c3fd4a05892a 0x1542504c0c7140f 0x31c16187830a16 0xf5c1ad84149417))))) (q (q (q (q (w 0x54229435b89f2 0x242445443d78016 0x25661628958882b 0x1552506c2c503a9) (w 0x1e8e285823b0f46 0x92a0c5c03f0315 0xa4c3374a0f89fa 0x283e50785369423)) (q (w 0x284e05d83070769 0x83a50ac45108c1 0xb144d7420f858a 0x285e2638552935f) (w 0x19e6099813b0cf1 0x21ea3bac7f30ee9 0x4cc3374a198266 0x7761ea81dc9437))) (q (q (w 0x1b9a50ec55b0ee9 0x204a50fc2ff0c92 0x156c29285510582 0x32e06587a88583) (w 0x1ea6110822703a9 0x43c03c80ef03a9 0x582510c7f30222 0x22c3cc4a238b2e)) (q (w 0x289e076820a944b 0x92a0fcc1f905a1 0x2872514c28902b6 0x2872515c3f9041e) (w 0x1094515427384e6 0xfe41394a2b8ab6 0xf5e00883d684e7 0x8dc45781fb0319)))) (q (q (q (w 0x7ee1598128831b 0x289a4f2c06313c9 0xbbc4e64a27817e 0x4c51342d785ae) (w 0x277e15d89de939b 0x28b60cd848b0389 0x37a50fca1f0bed 0x1122517c0af0cf2)) (q (w 0x28ce2b38a3186ee 0x28d615d85bd03a9 0x1a0a160c3f90581 0x24623f6c1490fda) (w 0x95c40f88190576 0x1df444b49198472 0x1b9c4334a378c12 0x124405b817b0d96))) (q (q (w 0x131c42d878304d2 0xb0c2a885530a16 0x1fb448c86cf0abe 0x12463be860884d3) (w 0x282a134c38304d1 0x103c45286cf0aba 0x1f6c50f86448dcf 0x37c32e80550262)) (q (w 0x224a322c13312fe 0x109413446478c8e 0x25fc2f1864484d3 0x229413486c7018e) (w 0x126428e42698dce 0x157e367855f07a6 0x135c41689d11459 0x1b2c244864902d2)))))) (q (q (q (q (q (w 0x1d3c1ce873d0bee 0x183c3068a070f0a 0x1b1c097843b018e 0x1b3c13486710abe) (w 0xe0c1d686e7114a 0x11444e442698fda 0x65451b87308913 0x206411081bf02f6)) (q (w 0x1be40b5874700d2 0x2dc34f80bf018a 0x2fc06286f88abf 0x1916267847e8bc7) (w 0x1144182886b08c1 0x6f40db86450e62 0x95c12c881902a2 0x8f407680a70a1a))) (q (q (w 0x37c02a80690df2 0x18fa0dbc69f13ca 0x26cc1bb850d87d2 0x6da324c44b088e) (w 0x19220dbc13705da 0xe0c2af46498ac2 0x75440485188abf 0x6de2af81b68a33)) (q (w 0x26fc0a2c1310289 0xbb43d5860f0abe 0x3fc1d6839b07aa 0x200a0dbc1b70e3e) (w 0x2584398830506b6 0x195429b85610a3e 0x1f1c25686010c4e 0xbb4407885d0f56)))) (q (q (q (w 0xa4c21284350706 0x6dc13486d10cfe 0xadc0fc873086b7 0x10441b68709121e) (w 0x255421f88bd081e 0x183c3138655138a 0x12bc25685d10bc2 0x21743d587c70956)) (q (w 0x1a7c1c182ed101e 0xd6c38f8293025e 0x1b840db86d10cfe 0x1f8c3da41b784d2) (w 0x108c20d808b0c7e 0x25742b3837f109e 0x108c31f41f98d3e 0x17fc05e8a3686b7))) (q (q (w 0x8841c186430e62 0x133c18c84a4817b 0x5440de85ff0e62 0x18c37c823d04b2) (w 0xa7411080bd00d2 0x2f634f83ad0fc6 0x18fc18cc4231465 0x151c2a485270976)) (q (w 0x4ec2b382a3017a 0x96c0b585e28547 0x21607c808486ff 0x96431f81bd0ee5) (w 0x18c37c823d010a 0x1f8c11080df00d2 0x1cec2b3813b0d3e 0x149c25d863e810b))))) (q (q (q (q (w 0xc6404285470a92 0x21609d873b0ace 0x2f411d81b504a9 0x1f4c25284f50906) (w 0xbfc398848f099a 0x17cc3a783b50c12 0xfd431f8377101e 0xe0c2b382a307ce)) (q (w 0x1cec0fc8084817b 0x135427940858276 0x21fc3f185410442 0xf9c1fa863f06ee) (w 0x1cec34f8567010a 0x17e430f80bd016e 0x1cec1c182ed101e 0xdfc50c40858e3e))) (q (q (w 0x1a7c34340bd854a 0x4bc1c18777081e 0xeb421a80bd0cfe 0xdd43e241b58736) (w 0x10ac31f41f9901e 0x4e40fc866a8547 0x19fc097838310f6 0xe6c1d68435017a)) (q (w 0x1cec04281b5016e 0x2f6500880e810b 0x6dc04241b58706 0x82410181be810b) (w 0xb1437c855500d2 0x142c21281b793ca 0x1cc20fcc2591032 0x4fc0fc4203860a)))) (q (q (q (w 0x1ca4360816d0d3e 0x72424581a483f3 0xabc03481e3037e 0x279411d86f9036e) (w 0x1b040b682590a5a 0x18220dbc13b084a 0xb9c398881b0c02 0x7b4234846d0916)) (q (w 0x96432c823b055e 0x9fc298816d0706 0x14c40fc81b68413 0x1c7c394895f0e52) (w 0x37c03486f8836f 0x7742f141f993ca 0x96a0eeca190266 0xe6c0ee816d0412))) (q (q (w 0x1a120eec435075a 0x77405b8a190a62 0xeb41cd81b7086a 0x6de042872904d2) (w 0x77625a849508d1 0x6dc39d816d0cb2 0x14da042c0850e52 0x268404241b78d6e)) (q (w 0x82640c8518810b 0x1c6a134c0bf0b59 0x206412d42a5928a 0x12962b882b886ff) (w 0x200c263840f1361 0x1f1c40744cf8b6a 0x1186230862109ab 0x21604289a10d9d))))))))) (q (q (q (q (q (q (q (q (w 0x14661f483f70029 0x18fa293c7c10739 0x1db4509454181e2 0x14ca2afc383101e) (w 0x149c3e384f90caa 0x190e25682f1073a 0x197650983070ea1 0x1cc2338c8f91151)) (q (w 0x1ade207868592c2 0xd6a286c3f70a19 0x1adc3a4435b8832 0x203c2f9874f036a) (w 0x10cc15146b78706 0x1b0617685268547 0x1052363c9770fe5 0x1efa373c683081e))) (q (q (w 0x178c073415d82ba 0x22ec15b81428e8f 0x1d5448282630496 0x181c30085cb0b06) (w 0xcba3a8c22f051a 0x148437485e1138a 0xbb40db855f1036 0x26522afc3830c86)) (q (w 0x1d5440d824b08b6 0x1db6117828d0f66 0xed43a480410949 0x1db42e3860104ca) (w 0x8bc2b980a90162 0xe0c05b80c70dc2 0x1cc2252c28d0dee 0x1db60bd8199112e)))) (q (q (q (w 0xbb440d86270efe 0x15ca3bec7290ee7 0x12943be86e10abe 0x1bdc1c187290c86) (w 0x1c7c042873b051a 0x27ec10144a58ac2 0x2c43a883b505fe 0x31c37085730152)) (q (w 0xa3437b8383016e 0x2262101c49508b2 0x72440d80550bc2 0x89c502816905ce) (w 0x1a7c1b98a070e62 0xe6c50c4373892a 0x1604321c67f075a 0x80c1b986e1045e))) (q (q (w 0x21439d828d094a 0x24fa101c55d0ac2 0xe441244a58706 0x272a01cc3070cba) (w 0x8bc32ec7fd0f72 0xbb43bc873c8efb 0x7fc0d247798706 0x1ee60e481c50f6b)) (q (w 0x1312317c62f0961 0xbe42208369140a 0x4fc4d98a270f36 0x109450544c581da) (w 0x1f0638f82030f7f 0xbf4283882d08f9 0x1cc424789610996 0xbf61d68459036a))))) (q (q (q (q (w 0x1ee40e482270c81 0xbf4394849502de 0x10942f180c500d2 0x1c7c10180b70d3e) (w 0xaf42de42fd8f82 0x17e418289848b7b 0x1314247880f0e62 0x7e44bf89e500aa)) (q (w 0x1ca41768957145e 0xe6c3d682f9140a 0x4fc4d9869f0706 0xddc31f41f98e3e) (w 0x7540fc8648898b 0x4fc212820f0b7a 0xa34101869f0e3e 0x1b843be867f045e))) (q (q (w 0xe0c042873b0f82 0x122c4fd41f985fa 0x18241da873105fe 0x2a42af87290ea2) (w 0x178c37080190ae6 0x1bdc1c180b7018e 0x1ca217ec085051a 0x190a1b9c77306e6)) (q (w 0xe0c1b986e10efa 0xbf421a8085051a 0x11320fcc73b03f2 0x25440fc42fd86f6) (w 0xbb44ab41f98406 0xdce227868e8407 0x4321dac4251315 0x103c505448b81e2)))) (q (q (q (w 0x190e2cf82b88abf 0x7e2324c1311201 0x192433547518ab2 0x572324c05500d6) (w 0x576374857905e6 0x1802179c64f0e91 0x193e1c187490e4e 0x1cc2393c7790e61)) (q (w 0x7e41c18273017a 0x19fc38f840f0d3e 0x1c7a05ec085015e 0x140412847738f7e) (w 0x1d443b942518f86 0x98c15981848ee7 0xbb41d085fd0b96 0x80a3dcc22f0706))) (q (q (w 0x1b82101c67f0516 0x21405e87730f72 0x2f6207875103f2 0x2bc33f813f1455) (w 0x277a3dcc0b70d3e 0xb44096866b044a 0x9440a881bf0426 0x11241fc867f0516)) (q (w 0x9bc1b680550566 0x17943b68323064e 0x17e42ec85830c4a 0xbb41d085fd0be6) (w 0x2dc207869f0706 0x6fe38f87b9075e 0x179433f83f912c9 0xe844ab85f90516)))))) (q (q (q (q (q (w 0x1b8411782ed0e3e 0xebc3dc813b037e 0x2141c1871f017a 0x2f6207875103f2) (w 0x1d440fc85250d6d 0x6241868824837f 0x1d9c48884b28313 0x172c31289610e62)) (q (w 0xbc41ce85fd0be6 0x8bc37b863d065e 0xebc05d80b902ba 0x149446286e1037e) (w 0x103c05e84130822 0x1bdc0fc80850706 0x56c4f740bd8ea2 0xe42ff82f30ae2))) (q (q (w 0x1b840f98731045e 0xbb41608a1d04e6 0x2f434f86f70706 0x7e41fc80b10152) (w 0x1c7c04280af0cfe 0x2f4327871f084a 0x2dc34f8a2a8073 0x1ee4042415b827e)) (q (w 0x57601c871f03f2 0x1b84117815b0405 0x7e404283830ee6 0xe60ae80390e3e) (w 0xf54176864901c1 0x27fa0adc4350736 0x2dc0ad415d856a 0x2bc33f8133075a)))) (q (q (q (w 0x1bac393415b810a 0x1b8450384bd044e 0x7ce3a8869f03f2 0x9fc4b087b70545) (w 0xbb43bc89570e62 0x1d440fc85250706 0x2143be867f045e 0x56c05b81f30706)) (q (w 0xe605e8039037e 0x19fa05ec3f90ee1 0x15420adc3f90cba 0x1a7c2a387f3058a) (w 0x143c0ee41bf8a4a 0x31c504878302d2 0x1ca434f81f90dc2 0x1ea446b41dd8072))) (q (q (w 0xd820f9c29f0fe6 0x12d40f988ed0f52 0x130415141f3892a 0x6fe29281bf0a86) (w 0x10041f781f30c7d 0x7743be867f037e 0x1a7c0fc80850706 0xe601c87290ea2)) (q (w 0xe20dfc40f1189 0x133a0eec1f912b6 0xbb42fa86010c4e 0x190a0f9c3050706) (w 0xc8c39e818b06e2 0x269c2f086010c4e 0x7e600282f88317 0xeca101c6250035))))) (q (q (q (q (w 0x2ec0c442518fee 0x9ce04986ae8313 0xa7e0ac82ed0f79 0x2092160c7bb073d) (w 0x2212168c181060e 0x124c39142f186ea 0x16ac10142f3891a 0x56422f86230c36)) (q (w 0x53448f420388a2 0x17dc330430d8026 0x27644fa43618d92 0x153c0c284c7081e) (w 0x1f0a1d0c3050a4a 0xbb414f83b38a02 0xa5430c429f82b2 0xc6618c8540852b))) (q (q (w 0x942047c08f03a9 0x13da0c0c0bb0302 0x12d43cf8405068a 0x117e15e81d4880b) (w 0x23f419c882b097a 0x12f40f184ee8983 0x15061118862899f 0x1fcc15384d30df5)) (q (w 0x17d626e86fa8a8f 0x244411b82b50285 0x54c0ab85cb13ae 0xe0c1cf82c10bfa) (w 0x11a2160c183045e 0x17d20f0c6bf03c2 0x8c43c945ff897a 0x189412685010466)))) (q (q (q (w 0x1d842fe85f30b06 0x170c13f815302ae 0xc1429285ff0f2a 0x1c9434a86ed05e6) (w 0x18662b18383053e 0x1a5434c840f0949 0x23f426e85ff1362 0x188e2b18517091a)) (q (w 0x53428983e10635 0x13742ff89b10026 0x19ea18dc5250ac6 0xc3226ec67d13b6) (w 0x150c26e854707de 0x2bc29286230636 0x145c24682e50c32 0xb961cd83ad0ac6))) (q (q (w 0x1b2a186c1590bf5 0x1234172831b86c2 0x1c8a172c5630a2e 0x24243f984c10582) (w 0x1b6c292877d0cf6 0xe0c14f87250d2a 0x1302160c6d10ac6 0xc321b0c5630d2a)) (q (w 0xe0c1b087950956 0xe0c18643618ac6 0x144e15e8a0c89bb 0x1a5436d87230742) (w 0xe0c25584bd09ba 0x158c1b087950ac6 0x1a54363867a86c3 0x1184280824a8743))))))) (q (q (q (q (q (q (w 0xbb440785fd0b06 0x9fc1d0838302b2 0xb061b082c1015e 0x1cf429383730d95) (w 0x12ac25e86010dce 0xe0c29288fd0c3a 0xd862fb86c90ac6 0xdb425582ff08b9)) (q (w 0x81442884ef0d12 0x133c13a81d50402 0x1a3c2658339089e 0xd8418d8563091a) (w 0xb0434186c90bee 0x62a160c94b05ca 0x1acc18281b508a2 0x158c1c18517091a))) (q (q (w 0x97417686a70d6a 0x158c260418b84e6 0x19bc34086c70d02 0x62c35283830efa) (w 0x62e35181f30d66 0xb040c5894b0d61 0x7ce1c184d48317 0xdc40bd84850645)) (q (w 0x18d43d084570ff2 0x133401b86e9097e 0x17e431f874f0bca 0x152440783ef0be6) (w 0x2a405885310f6e 0xe0c14f80af0cfe 0x2784398844f0b52 0x9fc51484630956)))) (q (q (q (w 0x1fd4280824b0502 0x7cc2e082ed0c42 0x15640ac87350dee 0x1a7c41587f2806f) (w 0xe0c14f80af0cfe 0x1edc18c810e83e7 0x4fc1fc856703e6 0x2bc33f80370e3e)) (q (w 0xc8a087c383053e 0x1d3c2f383b11346 0xc144f0861b0c42 0xfe409f810f0e62) (w 0x19fc01b871f0ace 0xe0c176829f015e 0xc44c48404806f 0x119c23481e103ce))) (q (q (w 0x12d424384550d7e 0x1ca425a8794821f 0x241c33541e1806e 0x1e2421c813106da) (w 0x3820f9c1070212 0x229c0bb8029018e 0x23ac3e74273896a 0x180c2f286010f0a)) (q (w 0xb9c0998272853f 0xa9c3f981f3053e 0x1e1430687fd0cfe 0x6fc39e86010e9e) (w 0x1a7c37b87350706 0xc141d683d50e3e 0x43c0f0827f0e62 0x1ae41cd80370e52))))) (q (q (q (q (w 0x214a0dfc18b0d9e 0x1df4412867f016e 0x6fc370822f0306 0xe0c0878731060a) (w 0x1b3c35c80370e52 0xeb40c5839b07aa 0x159c0f0410f8ab2 0xdc05e8728837f)) (q (w 0x1b3c35c810f0ace 0x121c4a040bd8316 0x1cc4182879283c3 0x54c0ab862503c2) (w 0x8c42e185f302a2 0x14f41cf85010466 0x1bdc39a838302b6 0x159c01b8729096a))) (q (q (w 0x1640bf415b837e 0x8cc11884771042 0x255c18286270a02 0x78417387310f9e) (w 0xaa40eb81e7114e 0xe0c0ad89210a52 0x1ca425a86f70e6a 0x6fc13f8567006e)) (q (w 0x2f4367867f015e 0xde0c586b9021e 0xafa05ec42b07ad 0x130c2a4410f8856) (w 0x272a0adc7f303aa 0x54c125418b845e 0x7ce02f86f8837f 0xe4a119c0bb05a1)))) (q (q (q (w 0x8e44454273884e 0x6ee2ad81ba853f 0x1bca153c561102d 0x10c434342a985b6) (w 0xb062ac8546857f 0x82a168c4e70bfd 0x40c6420b8266 0x6e0ac801a8003)) (q (w 0x1e8a0c6c3c90dbd 0xaf4477414d829a 0xb6e3668084857b 0x6e31285a70035) (w 0x1dd2138c50b04e1 0x222451a42e592b2 0x279c2f943198576 0x23dc23b43618bfa))) (q (q (w 0x20ac15e833886e7 0x1e5215ec5590a4a 0x3c4092434f869e 0xa7614e87de8727) (w 0x280c292897711dd 0xe8601b829d0aae 0x1a7c15e89db0e61 0xe8435c80370e52)) (q (w 0x22044bb87e2857b 0xec634f85250ab2 0x8e414f881f0c8d 0x194070429f8d3e) (w 0xe841d882bc87f3 0x2bc33e4037806e 0xe86057867a857b 0x1134223837b06b5)))))) (q (q (q (q (q (w 0x172c31488c68763 0xda202c6070c06 0xe401b444d92b6 0xbe201bc44d0e6a) (w 0xe4441d40398686 0x113e0468128889b 0xfec31f445d8846 0x8040ea446187d6)) (q (w 0xa0c14785b28403 0x7d626481f48507 0x50e0ac81530285 0x50a0d9c2490365) (w 0x50e12e86d1045e 0x6ca124c2c10f6d 0x26c20d9c5d90b56 0x163405a44638866))) (q (q (w 0x2772233c0c10ad6 0x4d451044c18716 0x133e044809a8987 0x12fa26ec0bb1169) (w 0x1e3c38a44e78156 0x145e117871489df 0x189c255874d1299 0xdc417545278a8a)) (q (w 0x14a643685b885d7 0x1c52231c4d108c5 0x80e11782030f0e 0x209413284ff06e5) (w 0x53c347869886e7 0x106620c89608a7b 0x25622a2c183112d 0x211c44b45478866)))) (q (q (q (w 0xc143a78625076e 0x156e1598a168a93 0x1dfc38a817b0a51 0x14a645180c7045a) (w 0xacc4fa88f713ad 0x151c22f456b898e 0x10cc087445f92e6 0x16361b88574821f)) (q (w 0xb4a141c2831385 0x85614182b7042a 0x9a0dcc05b0371 0x7ac0134283811a) (w 0xdc43844027813a 0x88e11181d483d7 0xb522d3c05f01bd 0x1a92147c28f0432))) (q (q (w 0x8423345a98586 0x170e05c89ea8b67 0x127e24f85b50e59 0x225c2ba81fd1229) (w 0xb920fec49f0b6a 0xe3c1f142e58ab2 0x12fc2e1891287c7 0x127e15a815d0b5e)) (q (w 0x1894430825f08f1 0x296052846688f3 0x100a0cec19d0985 0xd1422083df87be) (w 0x119e05081110216 0xbb412785030f85 0x133444d424f82b2 0x15d63eb839e8987))))) (q (q (q (q (w 0x92a2d7c17d11f5 0x8bc2e585830286 0x16d619f84b08287 0x51c13d822903a9) (w 0x150422e808d0246 0x14520a3c14106ee 0x1440cf445d8932 0x1ef228ac47f08fa)) (q (w 0x254a2fbc15705de 0xbb446845fb87ce 0xd7400882e08bff 0x105e20b85fa8c07) (w 0x11f21f1c3ed07c5 0x274a23ec4d70622 0x6fa028c9fd00a2 0x3dc15741bf852e))) (q (q (w 0x41413b82ae852f 0x160c34987f8820b 0x225c0ac862d0b56 0x1d14116817b0d86) (w 0x31c15982b104de 0x225c13f852689af 0x8b4285817b100a 0x56406382b104de)) (q (w 0x149e298884d0586 0x135c293888f0d85 0x23f226bc7030d1a 0x19d43e482c105a2) (w 0x252c34684d7025e 0x1aac4da89a90e0a 0x256c0498701125a 0xa3429440938e1a)))) (q (q (q (w 0x26a438288a50d86 0x135e2ae855e85a3 0x24c16889450e05 0x1a2c2d8409389ae) (w 0x9ac3fd8241044e 0x1264063868d0196 0x237c4e385b08197 0x90411f82670f52)) (q (w 0x4e405042678d1a 0x198c03581c903d2 0x1c0a168c36d06ea 0x1542a481c902d2) (w 0xc1421e87db0c1a 0xb4426b89a90e0a 0x1aac24c80cb04ce 0x278c33142d18126))) (q (q (w 0x1a3450344d78262 0x135c3d685b08a4f 0x89c16844d78256 0x9b40cb852709ae) (w 0x31c24c80cb04ce 0x249438080930d56 0x24c4d686fe8127 0x1a344bc82aa8127)) (q (w 0x26ac22881590e2a 0x157429e84530b5a 0x24009845d128a 0x5c117828d001e) (w 0x24b450185ed0d42 0x3c00483cb0faa 0x23dc2a240178026 0x276c22940cb93ae)))))))) (q (q (q (q (q (q (q (w 0x1a6c4d5868d03ba 0x15740098009001e 0x20b2133c0170d22 0x1234240847f099a) (w 0x53c0a582670d32 0x3e007869f002e 0xd2c004883f05f1 0x524249846b08d2)) (q (w 0x1a7c0078695029e 0x5e25a81e0801f 0x52629285591101 0x8bc05480b10005) (w 0x52e05487808007 0x16fa0a7c35d05c1 0xeaa00dc5b90036 0xd14223426787e6))) (q (q (w 0xd2e1f2844685a3 0xf961e480c90f95 0x42a234c4310781 0x81c0d1446b80f2) (w 0x9c61388826840f 0x1b02133c3cf04cd 0x17a2240c4fb09f2 0xe9a26bc06500be)) (q (w 0xbee12d898105f6 0x160c1d3c755141d 0x1c52293c6170c1e 0x14a63d98755106e) (w 0xe9a29ec1310c29 0x13e429b43a78f66 0x432184c08a93 0x1e143a688f08abf)))) (q (q (q (w 0x146c0de80e48bdb 0xbec28d41bd8796 0xc4618884c285f7 0x26a018c0310755) (w 0x2012261c08d06f2 0xc141b945fb851a 0x86c0ae43738306 0x104c1b7864c8c2b)) (q (w 0xbf61f882fc8c33 0x27321f8c0ed0219 0x215c088461b8266 0x4b416a461d821a) (w 0x15a44c646238526 0x18f61f683a48c53 0x190e117801b0e29 0xd020bbc74b02ed))) (q (q (w 0x10c07483a50056 0xae09f83f304ce 0x1b2a133c561119d 0x131c4b8434193b6) (w 0xd06246834087e7 0x203a323c05b0df9 0x1e2c31046498a06 0x19862e182b88c9f)) (q (w 0xc6e4a289a90635 0x1362331c243014d 0x261c1704689896e 0x144416468b90be) (w 0x3244ce468d93fa 0xb6e16d86a28d1f 0x244a347c3cb0d1d 0x10b443e403f807e))))) (q (q (q (q (w 0xba41ce442d89a2 0xc4624383108d27 0xc3a267c05f099d 0xee191832b0076) (w 0x9b2187c4e90141 0x122a06ac24101aa 0x15643af448b87da 0x204c10687dc89d3)) (q (w 0x1564106c5250aa2 0x1d343aa85348d33 0xbc1a682f88a6b 0x9d40f18200805f) (w 0x7f623881fc8403 0x23fa1a6c12f1235 0x20521b1c82d06c6 0x197234dc581015e))) (q (q (w 0x160433f465d8706 0x160638586cf0e76 0x1a8638580370e2d 0x1c2235bc21d0c45) (w 0xb3c29d81f7067a 0xcf608d88bb05aa 0x12d426c869d002d 0x169e06285a6802f)) (q (w 0x1a3a34ec0ef024d 0x156446a44298852 0x56e200815a8d1f 0xc6214cc2990d35) (w 0xc0430c4319826a 0x17b617685ec8c33 0x248a0a3c423028d 0x2c42fb469b92f6)))) (q (q (q (w 0x1afe09888548bef 0xcf2001c0c10005 0x12ac37a433d9172 0x1d541738995074e) (w 0x7fc28a46c1851a 0x106228ac4f108fe 0x228220cc5610a56 0x7fc23f46c78576)) (q (w 0x14da23fc5071012 0xddc2db46df8a42 0x5743ff46e786f6 0x12fc146822f120a) (w 0x1e141ce80230166 0x1ddc30780bb0172 0x2ce1c1843b0b4a 0x14521f4c3e91315))) (q (q (w 0x11540ba816d0072 0xe624384d903c2 0x78620f82d110f1 0x10ac168c1330725) (w 0xd2e20d834a8727 0x106e22383450895 0x1cf20eec73903b9 0xe0c0c18305080a)) (q (w 0xece1d987bc880b 0x6a62e585d90351 0xac220fc50b0a99 0x13542e042b18482) (w 0x127e488849e888f 0x24f439589db0e65 0x157439d86bb1286 0x10ac2a844d58e76)))))) (q (q (q (q (q (w 0x77426a44d98a56 0x2274288887283bb 0x33406185da89ab 0x14562ae89aa8187) (w 0xa44b745a58e76 0x4e42d345db913a 0x30e0b580c28dd7 0x1c641e5896f0ec5)) (q (w 0x1cec2d2870d03ba 0x1c6406181bc8de7 0x1cec2d2870d03ba 0xe1c16b40c38de6) (w 0x6f61d1839f070a 0x1c6439d83cb01c5 0x3242d2870d03ba 0x169438681dd0e32))) (q (q (w 0x1bf424988aa870f 0x4e433689b900b6 0xe1c09580c30d76 0x1c6442489250e42) (w 0x1cec2d2870d03ba 0xdd417686468187 0x14da1c3c1310e22 0x8d4481439f8a3e)) (q (w 0x8a41114235850a 0x1af4434886e8447 0x203c2f986251166 0xefc288838105fe) (w 0x258c36180c90776 0x123436486cb08a2 0x117435186830926 0x100a1dfc51b0862)))) (q (q (q (w 0x1b0a201c331066a 0xa4c309445d8a2a 0x1244459448d825e 0x12461b985010a06) (w 0x146c04283410d45 0xefc36286cd08ba 0x1b12042c9450d92 0xf4436183cb0636)) (q (w 0x1b1436182db010a 0x21604283cb07a2 0x194416dc60f13d1 0xb6e46582da8637) (w 0xd061b783030afd 0xe2620883890f11 0x101a1dfc0790f2d 0xcf421f44078262))) (q (q (w 0x5ec138433d8526 0xb0c2398477098e 0x117615b856e84e3 0x15e41c586090abd) (w 0x104419e44738b86 0xcf2249c12f12aa 0x214367433d825e 0x12e1b3804a810b)) (q (w 0x28c21b3c42110ed 0x1e4412644c78842 0x157e057822f0516 0x15e622a84871275) (w 0x2d445782b713dd 0x5842cd85990b22 0x31413441618042 0x3c421985b684d3))))) (q (q (q (q (w 0x9a409a87990252 0x1a54289457f80f6 0x84404b836a8b23 0x1cc2bf409789b6) (w 0x16b41f086628423 0x22408e85b703aa 0x1e434a808d0116 0x476039826900f6)) (q (w 0x1e408e85910421 0x90c084827c823b 0x7542d6852f072e 0x23404580890b6e) (w 0x1cc03d80790d2a 0x13404b4211823a 0x7542db85ad009e 0x1a7409480f101da))) (q (q (w 0x4d434a8211024e 0x474039807b00f2 0x1c8a026c0790b22 0x15c415c840511e6) (w 0x1bb439283830466 0xf2c18a4097845e 0x2c439480970e22 0x28403586b10ae6)) (q (w 0xcec1fe83450e06 0x1c6c051800d0d2a 0x10a4394400d8a32 0x160c0d487e8823b) (w 0x25c34985fd0353 0x1ac42b980b10706 0x474388872913c6 0x342db83e30e06)))) (q (q (q (w 0x1cac38d82c30db6 0x8043f98519010a 0x42c086827f1032 0x1a54046808b023e) (w 0x3b4051804d026a 0xd7c2db400d8566 0x8041ec809d068a 0x48c34a810b021a)) (q (w 0x3b40268135001a 0xad4131400d84d2 0x181c0be85cb0286 0xe0c117874904a2) (w 0x24140a98822812f 0x8bc164815d04be 0x25e2b980b1012e 0x185c1ce88c31005))) (q (q (w 0x6a41c185fd0c0e 0x1ac40c084bf012e 0x2cc2b989e30162 0x3fc37687250706) (w 0x25e117871b0146 0x103c04b84310e21 0x25c15886da812f 0x14642db83fd0e06)) (q (w 0x234092827f07b2 0x1fcc3958819010a 0x4d407681210116 0x4d4134810d0d2a) (w 0x42c00680ed009a 0x36026813501da 0x1352026c52d0109 0x1c3204bc0dd01b6))))))) (q (q (q (q (q (q (w 0x21d204ec71903ba 0x21206dc1bf0ef6 0x90407a411d91de 0x13e027812881eb) (w 0x164a08fc5270875 0x17043e385bf0c3e 0x93c27f83b28243 0x606452808482fb)) (q (w 0x5f6176815902f9 0x8461f7840108f5 0x42a121c22f1001 0x17c171424f87be) (w 0xe92128c0e107f2 0x240a134c3d112de 0xad411a427d82ba 0x2ec18383b6846b))) (q (q (w 0x201c01085c28563 0x97436885fb1206 0x12fa164c28d045e 0x28a40ae80bb0042) (w 0x99411b824b049a 0x1b442e585830fe2 0xae211bc22f04ba 0xf400142e38296)) (q (w 0xe117826304c2 0xe3c31e403d8b96 0xc5609c84ce860f 0x2121afc4e50141) (w 0x95c042425b84b6 0xe3e3f5883086d7 0x1aaa1cbc15d04c5 0xb1409343b385da)))) (q (q (q (w 0x206423543d98116 0xf7e07683d90412 0xf6408580790411 0xfbe50886ba87c3) (w 0xc61d2803112dd 0x2362200c2930ced 0x176448e44058446 0x6f63c281bc88d7)) (q (w 0x160c30f8657071d 0xe3e146824b0b7e 0x1114225813f0815 0xeea205c3350662) (w 0x1172069c39501a6 0x31c4a44445856a 0x88c48b444b826a 0xafe15f808488bb))) (q (q (w 0x2f223dc94f0109 0x10cc22740bd8866 0x134c4c9854e899f 0x136e218867089ab) (w 0xb3c159855d0aa1 0x1a92272c3ef0a5a 0x77c4de81890efe 0xe9c407853b048e)) (q (w 0x1a9c3d987850eaa 0xa342b980a90706 0x16a20efc9a90d66 0x103c15c81250b86) (w 0x77c300873d0c12 0x3b408581d30346 0xcec35a86a708a6 0x196c03d812b0706))))) (q (q (q (q (w 0x914097866f0262 0x1acc14685730162 0x1aec28a86ab1352 0x15942d389ad0d5a) (w 0x74e098865b0256 0x4c432d812b1291 0x6d44a286b083bf 0x1acc0e981df016e)) (q (w 0x1aac4d686ad1352 0x5d401941d38a2a 0x6d404d86b10686 0x252410480b70116) (w 0x1ec34080650e86 0x8f44a2863a83bf 0x77c2b2845301be 0x77e37589a90d66))) (q (q (w 0x19bc32d81d3010a 0x1ab4095812f0262 0x74e28a86ab135a 0xae411781890295) (w 0x2dc06387770d4a 0x91e1c186b50d4e 0x8bc059818905c5 0x81c3bf42e38706)) (q (w 0x91c0a586a5006a 0xa642b98a1b05c6 0x1acc35a86a7051a 0xbbc23940359352) (w 0x206c3a78189040f 0x183c30684fd0b96 0xdd40a287e70c2e 0x1e24209832f0572)))) (q (q (q (w 0x91e18283890706 0x1d3c40d8a13040d 0x13942e785d10ea6 0x91c32d813903be) (w 0x1a941c48413065e 0xae401a8085114a 0xcec20786b50d4e 0x26a435983050f12)) (q (w 0x1aac1c181d30d76 0x81e4d686ad0a2a 0x1724123c78b0289 0x8b40ef89110cb6) (w 0xa1412b81330e12 0x81c13f83ef0522 0xd404288a50d4a 0x1e2420784130572))) (q (q (w 0x1a9c0e983050712 0x26a4359833b0d6a 0x145435586bb0706 0x15ca0e9c9ad0d5a) (w 0xb6435841df851a 0x81e35d83cb05b6 0xf2c49782510d35 0x4ac098865b0192)) (q (w 0x2372128c9a90d02 0xfbc3f387570a42 0x203c08d80e30266 0x183c2ec87850eaa) (w 0x196c1ba81450c2e 0x35c1c084531262 0x24bc1a9842f12f6 0x1a9c21480c907ae)))))) (q (q (q (q (q (w 0x81c35d89a90d6a 0x1aac1e581d304a2 0x8e440f86c681af 0x109c34542078aba) (w 0x3244ba4251866a 0x74c4d4825107ae 0x21206bc0d70786 0x24a43c4423d847a)) (q (w 0x3b42b2857a84af 0x9fc1e882fa850b 0xc143c4838104ae 0xa4604289a90d66) (w 0x144428d8465126d 0x9a401883a50756 0x9a629087e48063 0xc1a05ec1d30179))) (q (q (w 0x24ac2b242e387a2 0x196c09583d101c6 0x1bac22942fb8262 0x1282197c1310cb6) (w 0x100c30d832f06f2 0x2f421a808d05f6 0x4c432d812f0cde 0x49c100809885f7)) (q (w 0x9d42ae84d8824f 0x1362100c68103aa 0x87a197c55509c6 0xb3435281891222) (w 0x13f419782b30586 0x171c32a88bb0a6e 0x27b440d87c70ba2 0x78c01980a105ce)))) (q (q (q (w 0x2a410081d703ce 0x22c40c808503be 0x42c1ee827f024e 0x640328073021a) (w 0x196c4d486b30d02 0x1ab41c1866f01e2 0x217425682b8824f 0xbe423686b1094a)) (q (w 0x52c03c810b03da 0x62414681df0a26 0x2140bb822d0a1e 0x3d414280a70d4a) (w 0x82c04483db08a6 0x49c2b282d10246 0x1ad435386ab0706 0x4ac4d486b30d02))) (q (q (w 0xf5c07881310cb6 0xb8c356812f0cde 0x4bc33782fb07ae 0x2f406b81d30d76) (w 0x18240118660814f 0x1d3c4f687610d26 0xe0c307860d0f0a 0x105415083e08047)) (q (w 0xae401a855d010a 0x1a9c0a289e90cb6 0x3fc50d86810d6a 0x1acc18283830f12) (w 0x31c16840f59352 0x3d401186a50586 0x1a9c18287890a56 0x3c44d486b30d6a))))) (q (q (q (q (w 0x1ab417186ab0706 0x152c27940f587ae 0xd41b6865b010a 0x8c15c843f028a) (w 0x147c0f780b30636 0x1242a685130d4a 0x1a9c268855d12e6 0x26a435986810d6a)) (q (w 0x100c07f8a1b0706 0x3d435684350736 0x74c06b80bd014e 0xa3412b40238d76) (w 0x26a43598291060a 0x176c2b240358d56 0x12604280e901c6 0x265408d84ad02c1))) (q (q (w 0x172c3aa857d074e 0x10fc30b860f0bb2 0x1a9435a83710167 0xf44024828d113e) (w 0x25ca085c6ab1436 0xae416482b30aba 0x1ad435380350216 0x12444f86a50d5a)) (q (w 0x3fc3558a1b07a2 0x2f40e980f50046 0x8e05386bb01ae 0x206c313838903f9) (w 0xc141d982db0682 0x25144d586b10d56 0x26a435986a70aba 0x29c01183ef0d5a)))) (q (q (q (w 0x201a011c6bb01ae 0xa2c19b812f09fa 0x12616184d8806b 0x212053c2a10109) (w 0x59404240bd82e2 0x3d612a808481af 0x212085c2590109 0x8e4042411b82d6)) (q (w 0x58611d8084824f 0x2120b2c29b0109 0x5cc042416b82da 0x5c60ba808482db) (w 0x2120b9c2450559 0x2064042417593ee 0x74e40f808482ef 0x2120f1c7e30109))) (q (q (w 0x196404241ef9116 0x87e45680848403 0x21211cc63b0109 0x257c042423b91c2) (w 0x95e425808484ab 0x21212cc6f10109 0x53404242858a96 0xa463438084829b)) (q (w 0x212104c2090109 0xdfc042429b8f4a 0xa7e14f80848543 0x187214ec29d0109) (w 0x9142c042ad848a 0xb2649d8084848b 0x21201cc0390109 0x176c04240c38186)))))))))) (q (q (q (q (q (w 0x25e04b8084859b 0x212168c5790109 0xf7c04242e38f56 0xbee1f0808485f3) (w 0x212103c2070109 0xdf405040318062 0x1c2c4d48704810b 0xcbe1e482508637)) (q (w 0x3d219ac22f12d5 0xaa1a0c16102ca 0xf640bb402b879e 0x263c16942fb85f6) (w 0x13ec1a642d3812a 0xdfe09b89b28687 0x189413085011165 0x14ac213854c874b))) (q (q (w 0xde01b81dc8757 0x15d20bac0cf02e9 0x240a0eec7b30f0a 0x1c5a1d9c22f0516) (w 0x1c5a1e1c7131352 0x268438b43d7924a 0xe461c888e887b7 0x175a1eec4451445)) (q (w 0x4cc33b8623048e 0x1ab409c8665043a 0x91e1eb870f07b6 0x24b438b83871369) (w 0x91c38c83d70e1e 0x1ab409c86650e2e 0x1c6438b894b07b6 0x1a3c2fa4247848e)))) (q (q (q (w 0x2bc33b82c111fa 0x1a444a5871102fa 0x24b44da87c90aae 0xf7e1ed86ad0e2e) (w 0x252c388801b0405 0x26a438985250aae 0x1b5c1ed86ad0e2e 0x1f1c324401b87be)) (q (w 0x80e09086210496 0x1c4c4d586ff13c2 0x15741ed86ad1352 0xa3438889b70e2e) (w 0x6e1ed801b0e32 0xf7e14686c11035 0x6e38b89450035 0xf862f681510215))) (q (q (w 0xa7429289090239 0x6c34887190ac6 0x1014471411d8e2e 0xff4084809700da) (w 0x38c074804302ca 0x26d423d83070062 0x91c1ed86910dfe 0x8f426b40318e2e)) (q (w 0x1fbc36b40438472 0x1b6356822d024e 0x187c2a78653073d 0x5dc50a84d30dde) (w 0xdac0a8875904fe 0x37c05b806d0216 0xb8c33285c70086 0x2514388838705da))))) (w 0x1ab412386910aba 0x1c5c4d4871307b6 0x47401883d70e1e 0x318036)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,93694924242954495960981525),(5,119860593524869),(6,8412422443576889213028),(7,163),(8,119860593524871),(10,119860593524883),(11,1139537714687484116),(13,14362001461),(17,1135044006570106920),(19,515044718533180521813973803150),(21,123709353640093),(23,14228693133),(24,14362583126),(26,4612122901679660310548),(27,8322211925),(28,71939794170730649035915316),(29,99143944944950097314693188),(30,130869393196104343083196437),(31,108210298300759652438523911),(36,17181663415),(37,15436669071),(38,16845602868),(39,8191250689517230866567),(40,15504023687),(56,15385147562957692182545),(66,7563957791725995524232),(71,837764099563708551),(73,136903426236500),(78,138552828133500),(82,3099179117818564100100),(83,103915459944500),(89,11419163613187216595191574319633449092657380065308),(94,95118829854772),(96,67),(97,16912449588),(101,31133566489226846711226409),(104,117110270566547),(105,122060287959187),(106,118209782268051),(107,95119098552372),(108,118209782366374),(109,4612235486722341052457),(122,103366039732276),(130,1135028614817218715),(133,11946721332),(135,126458804142182),(137,1004423673720004748),(139,123705595445384),(141,92919806599220),(142,14362312790),(143,37782510954678815241306144),(144,169881325183012),(147,12282388532),(161,589386673542727774707744133008072867201028),(162,23623114769),(163,8301967167362673287304),(164,16980418748),(165,14647097636781151133702),(166,999903582894784564),(167,126457864577158),(173,77380587431177754084917405),(174,1819512527802261548),(175,10773132750418941878276),(176,12550823988),(177,10773348927599370608644),(181,125905424130100),(182,125905692565556),(184,125905155432500),(185,138551149953077),(186,14429904948),(187,851275997957562420),(188,1026915284316102788),(190,454910295165706260),(191,2150190453584585897409895756611588),(192,1499188),(194,140754468716734),(196,3800421137435417001991),(197,1387155418165714973),(198,1843415),(199,10847144912193109417990),(206,76473081477279883321385105),(207,819750800968704134),(208,1035927981531660455),(209,1035923583082487942),(210,1035927981531652230),(212,15975159623998408925225),(216,732948758531360015135107252228),(217,130868175544350745624223752),(218,463926292795531286),(219,4612235513112969232444),(220,162730472669201),(221,16980385999),(222,15385061985768746156038),(223,11363757328498919055401),(229,3910993502292410744876),(232,77380034150470326601253037),(233,11946795060),(234,102266259734690),(237,382851053672497160),(238,1878047777884643348),(239,68725181423636),(240,9445746394417134674080),(241,1139514621251829812),(242,1153052362061512877),(245,2150175605558518093897895155974188),(247,125906027847732),(249,1116972981668618372),(250,49183504813245866964854251157456994308),(252,116561924366471),(253,999887088273965119),(254,886396201694835028218805321794),(256,15235055668),(257,13171430178924255420452),(259,1121518365288185908),(260,783720904035377204),(261,8191345249716041629846),(262,1153060607727730850),(263,1153043562142892182),(264,9335047913376740253780),(266,122113314174696520581120029),(271,118208037281844),(273,102266460979345),(281,3210102794234831904775),(282,562982392705581078),(283,1072088114281993254781722206246),(285,16979959860),(286,12013690932),(289,1387177408398270484),(290,9298276022415903858738),(292,9445872489157239259293),(295,5111721884058794669231065699426444),(296,126458535805143),(298,125906699231284),(299,118207835955252),(300,959351393092788276),(301,12617809972),(307,1044962122244161712),(308,4612122919274396745760),(312,108207052034119240271020102),(313,120410953269398),(318,1000287590490664064107017404438),(321,515045625780947561594479673489),(322,797226205023707188),(323,1711436585125765149),(327,1441176622521909277),(328,139103120408628),(330,51177427936563469212387985891740778502),(331,9298010288047657279635),(332,68725181423645),(333,12617670708),(335,136354811273268),(336,783716505988866100),(337,16644825292),(338,136904230862944),(339,15101255825),(340,32039670540121858879045636),(341,1603336999258464292),(342,76170443977821177584386101),(344,1540282755446136839),(348,119687567288493311217205314),(349,105015642783906),(350,8486204891529061244949),(351,139102650646580),(352,1139514621855809693),(356,1044961022799355956),(357,18740564029510922006691848),(358,972894626695389236),(360,127008962355252),(361,53174637196502568180384559759244795912),(363,32039855016569794759639046),(364,16711983320),(365,4612140935321771155488),(366,224307217989731),(367,1441220604396478496),(368,126457663250566),(369,15385147562958229372980),(370,1139532766280695965),(373,1477236209624916038),(376,1477234008655208465),(377,136904834859108),(380,67101360454354062999167028),(381,67101360454354063468929076),(382,9445746394417000456352),(390,3984951630218375110697),(391,77682080885699778205286536),(392,127008962699471),(393,16980582615),(394,114358941220999),(395,126458200178887),(396,67102135271651103778979985),(397,14227914836),(399,1013431976714305681),(404,2951794330158475034632),(407,126458938482903),(409,1135030266232471708),(410,11363577188362450542621),(411,563017030140674077),(412,16980435134),(414,7708187255893969360900892949757981),(416,102815344336948),(417,563003286044172317),(419,1153052362061488304),(421,9445746396066469290144),(422,563017030140936221),(423,1153060609606656188),(427,12987985061900917964832),(429,136354543165644),(431,77682302390743850795761800),(432,12581143367518601535526),(433,1126017567943016582),(434,131407076188294),(435,1153045214162182304),(436,131401304367238),(437,12617924660),(441,3800421122591674408982),(447,1153045214564819101),(452,436899197473046560),(455,4612172462716038299684),(456,1026939476591665284),(457,120409275211926),(459,122112945239815046994165782),(460,14430150852),(464,8412417914134711410709),(466,1022632168001088806074351689766),(467,1878069768117198884),(468,138003474981060),(469,140753462059223),(472,9445849982156702154912),(473,2287643992258695634966),(474,1153045214430691485),(479,7674624745370176069774),(481,14362132566),(483,16711950551),(486,140754200305877),(491,15101247574),(492,999895335282360465),(493,14362681430),(494,262473513798528459466831339524),(495,15385629518489786687541),(496,1878098907927060532),(497,14698586269),(498,15101255878),(500,9445746397715938082973),(504,990879889489027212),(505,140752589406319),(508,972865490509766789),(512,963856090553565245),(515,193520556818449),(517,633901470742785173434417152207),(518,33551602609416438540681262),(523,9445872500154771898583),(524,15503991003),(525,9445746397715736666272),(527,140753462083763),(534,16980304079),(547,169881325183058),(549,100615851221125),(550,959364587702108307),(551,8191286718314249896081),(555,1639378441399271468),(558,62871005538427247334113413),(559,140751381299362),(560,1139547059999383758),(561,16980582607),(563,41875083675052245073449619288335941768),(564,118211594469526),(565,238057085698080),(570,1612356293946564646),(572,124825649622825273462874167),(574,1044962122311327951),(575,75868876875959185482023074),(576,67627213693013),(578,1071983720075149383),(580,3984960646212917690376),(581,986405427121201292),(582,563003285104361501),(584,3800421130838347161622),(585,7708187255893969360899243682316317),(589,1117020816129425449),(591,421967749342211455522458759613479662010372),(592,936835043887792261),(595,1589797059492626440),(596,436900844928368672),(600,1639370194458083372),(601,201218077605934),(607,1823994134176776196),(608,1540282755446136851),(609,932333093527847048),(610,1117016417277452492),(611,1153045214430617760),(612,1769950938648330244),(615,932349587208978577),(618,1153058959399714991),(620,17181663422),(621,140751918170274),(622,11437373169107428777991),(627,122406174444905658178486278),(628,16980287693),(631,30527664611779644701933609),(642,1860053722890649650),(646,1117016417478754461),(649,12819202210),(650,2040021),(651,11363649245956488470569),(660,15385147562956551528489),(666,15385147566807593812028),(668,1711436583045472316),(670,1441205211099373585),(672,936844940499099784),(674,13208332683068834242601),(675,17181565103),(676,208915598696508),(685,140752387432511),(687,25691961310803129731907613),(693,72240364842119498454966313),(694,8191210140627708854419),(695,1751958533056086060),(696,1787965337157812228),(699,14942340130748496445506),(702,1878069768117198868),(705,3547445),(706,1860020734655873062),(708,3481873),(709,3547409),(710,118780872923779590154469442),(711,3252501),(714,2629917),(719,3252519),(725,3547433),(726,1026900988382969956),(727,2150098843603716459575852614696964),(728,954843394345042004),(729,3099219652963989602310),(730,1639370194458026028),(733,4611965271844411719712),(734,999901932352151702),(737,14647106643980540108804),(738,1400645875143065608),(741,3547447),(742,130857119236286),(745,1535794549719973938),(748,3547457),(753,16644235396),(754,3481929),(755,3514697),(756,963850593599782998),(757,14610298737421724516418),(758,229254953082916),(759,1035908187637710950),(760,13134568224770857803817),(763,3136315816840482070533),(765,4611965270744698748960),(767,1603340847884836949),(769,1035947775090065607),(770,3514711),(772,1540287703248683030),(773,15385039458423552778281),(776,1950085029682266120),(778,14905446627756126642193),(780,436896997912608790),(781,122060555919507),(783,3481957),(786,3383655),(788,136904567431384),(791,32947139744644019507281964),(799,136354073264332),(800,1153048513099432098),(801,3800484175735572308009),(802,1044962122311000230),(806,29319919505397767626555414),(807,2924897),(814,391859900382593053),(817,945858736420995219),(828,10805313564),(834,1153058960205135974),(836,127008962617540),(838,127008962691278),(839,16980082861),(841,186922681647181),(843,30527590802285351592599560),(844,139103120883874),(848,139104865665236),(852,9445804950009323200717),(859,1441220602986995729),(863,53330340814865),(867,1153043562679861410),(872,1491011),(873,824256599887724694),(879,208915598630972),(883,1026944424730042468),(884,15089819494550180372486),(885,1187975),(892,136349240836228),(900,262470492037476332793191841836),(919,1396149973305188390),(923,118757793079431),(926,1540287703718486098),(927,12618036870511105556559),(928,15237573608719084118071),(931,1117011465582215300),(934,3416421),(935,3383639),(937,3383607),(938,3416445),(939,4612172460518827065376),(941,140753462083795),(942,139102919524565),(944,186922815889428),(946,846764701413171340),(948,3416349),(949,2892061),(951,76170591772475986719899784),(954,9445872497402972487837),(958,382851051994652701),(959,12282282134),(961,12282380438),(962,3416405),(964,3579091736498885148704),(965,3514721),(966,2892097),(970,140754468831420),(973,999885439275024526),(974,139102919516317),(976,1819512527466668073),(979,14765711573),(983,139102651064477),(984,16711983317),(985,3416373),(986,1035927981732978822),(991,17181712567),(995,3514709),(998,175934679687228),(1000,140752589619408),(1004,436893149017931784),(1008,228703787860036),(1011,4612235510913610252320),(1012,1387141674270367780),(1020,10920927384338698674214),(1022,1531270608053510173),(1023,436900845062684704),(1025,1540282755446382662),(1028,138000387637410),(1029,120411020517526),(1030,186923755413524),(1031,186923755413586),(1032,13208364209366676987945),(1037,1878069769795043388),(1038,262463237744567271133242507268),(1043,137454927200439),(1044,15973703870),(1046,117661570228358),(1047,8560320698775009263749),(1049,10920927384338228887560),(1050,990895282853224595),(1052,562997787881807901),(1054,15973728443),(1056,436893148481191968),(1057,2040040),(1058,1153045214564909201),(1059,100617259638807),(1060,16712007895),(1068,140754200363221),(1069,16712007905),(1070,4612172462718186045500),(1074,140754267414718),(1080,463918596079403028),(1083,9445746397715736682656),(1084,9445746394417134698656),(1085,9150593984538441154710),(1086,16980492510),(1089,1035945576267300947),(1091,62870636617056572025143429),(1094,140754266480703),(1096,1612349146651205670),(1098,8117414159882596360325),(1099,1612345298226176038),(1104,1153043563149623458),(1112,136354408882380),(1113,13208332681418425950249),(1115,68916889244808477129572509),(1117,25502392379),(1119,9150580475938649784477),(1120,136353871487108),(1124,137454457438398),(1126,140754468659383),(1129,14564368470),(1132,932341890627543180),(1133,16980345020),(1138,186923084324932),(1139,1139547059999326365),(1140,1026939476592181380),(1146,9445804950009457393862),(1153,2287666511357552099350),(1154,1878069767647412269),(1155,936844940499099788),(1157,6493974569610130817159),(1158,1603350193599430733),(1160,1396172513025081391),(1163,7674638256168252850309),(1170,2040033),(1171,999917878962176183),(1173,118757994406021),(1174,16980582616),(1176,118757323317381),(1177,37782510954693659118010390),(1178,15237474527328594223145),(1180,62870636653085369849487496),(1186,2040037),(1187,37782732315622545310580774),(1188,87970997739653),(1194,193520556818461),(1196,17181687983),(1200,140754267463902),(1201,1761493),(1203,140752589545662),(1204,15101264080),(1206,436886549397905416),(1209,17181565118),(1211,2072751),(1213,972895731106570390),(1214,13134545706772720951337),(1216,118761551708365),(1217,1441184869329002535),(1224,1130525566757953671),(1226,208915598770229),(1227,2040024),(1228,7563957791726800871560),(1229,1441205211233746973),(1231,123709554925718),(1234,16980418780),(1236,2040039),(1237,17181909205),(1238,2040023),(1239,137454457438383),(1240,139104932970718),(1242,136903760986196),(1245,2150158272886700134584118252052486),(1246,51177306242105847302383458256748167174),(1248,32039855025580842439712786),(1249,122113314174699270299787296),(1250,1477234009930588228),(1255,13134536681430517702697),(1257,15504023718),(1258,10920927384338698674184),(1259,11437445230550093045801),(1261,463926292795531305),(1268,193520556679200),(1270,186922815889476),(1272,15101296785),(1273,15503990967),(1274,13208364209364596613161),(1276,7305658333200229924999),(1278,15504023750),(1285,17181687991),(1287,14020912673427993042980),(1289,1540278906819895303),(1298,7010550964266418225297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752600,get4 s2752600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189c4cd888d1121 0x1bfc176881b0ba2 0x15744a289ab0e22 0x142c09386d70306) (w 0x1c4c1ed86ad0036 0x47420087171352 0xf5c38780310cee 0x20442ad899a8087)) (q (w 0x1b410386d680db 0x183c3138955081e 0x1c4437f83e10ba2 0x1a442ae89451356) (w 0x1c4c1ed86ad0036 0x47420087171352 0xf5c38780310cee 0x8f4226401b8086))) (q (q (w 0x60c4e987308063 0x7c129404382f6 0x7e3b487b30202 0x259a036c0230d71) (w 0x5b407a40978ac2 0xa1403988d88203 0x47649286b88213 0x474357892d0045)) (q (w 0x8e35c83d10d72 0x249a093c3d30c51 0x33406f41658792 0xdc4191416d80be) (w 0x20e401b420785d2 0xbc1a4824e8473 0x14c403642478666 0x1ae2036c11d0d5e)))) (q (q (q (w 0xdc35686bb0626 0x8e01186ab00da 0x265440d845b074d 0x117a036c755051a) (w 0x47625e853f0d3e 0x47423084db0d41 0x47625e853f0d3e 0xc9a123c2470221)) (q (w 0x93e02b80418082 0x8a129c139089d 0x143c1b541c98392 0x5ae0b58022853b) (w 0x42a183c51106d5 0xc1c1de4333847a 0x11e06680e5008e 0x19ac33f82930d7d))) (q (q (w 0x1e52072c1390266 0x30c2ac88db023a 0x11e023801a823b 0x96c39481510bd9) (w 0x16c169425584aa 0x95401180e5043a 0x185c30785d90b16 0x19ac0988375028a)) (q (w 0x10c4066811d0dd6 0xf2438f83c50e16 0x822023c01b008e 0x3362a082851272) (w 0x17f2072c8b110f9 0x4763b0805b0c22 0xca2031c0630045 0x190c33d42558306))))) (q (q (q (q (w 0x12e427942d38ce6 0x7160e28022860f 0xd3a052c0210149 0x4f44a443298a4a) (w 0x8461ff8210869f 0xfe21b5c0c908d1 0x15842634387827a 0x36003800c873f)) (q (w 0x18ba1dec00908b9 0x4c17c43d7893a 0x7e055801e8027 0xbea17cc947006d) (w 0x2408442fb826a 0x42624c80228013 0x8a112c2250045 0x59c0114227844e))) (q (q (w 0x35e06b802282cf 0x8a1edc4970045 0x123c01143e1892a 0x8ae115802287df) (w 0x8a110c2210045 0x1a4011406b80d6 0x19e033802280d3 0x8a030c0610045)) (q (w 0x644011411b8236 0x64e0c980228323 0x8a0cac1950045 0x664011419b8336) (w 0x5a60b480228333 0x8a0b7c16f0045 0x7040114197832e 0x71e0e380228383)))) (q (q (q (w 0x682011c1c30045 0x69c0cf41a1834e 0x68e0d381a2833f 0x67a0bcc1a702f1) (w 0x15c40e41a7840a 0x816084885a8387 0x1be4084c1091085 0x276c4a285ac87f3)) (q (w 0xf2c1e885e90b62 0xfe437c89a90bde 0x199a1fcc6f9132e 0x8a006c67b001a) (w 0x282200c22702d2 0x19e03a822500ce 0x2120cbc19707f1 0x8840ea40858456))) (q (q (w 0x5642f64403844e 0x67634f819c880b 0x70e41981c30ff1 0x17ac1a988e70339) (w 0x6e433580af0cfe 0x1b84146873b02b2 0x70c0bf87310b5e 0x2a414082890b46)) (q (w 0x6760be80b10e6a 0x17e430f84570be1 0xa34176819d11ca 0x5f40a586310512) (w 0xcb41b8803a833b 0xbb437485dd033a 0x168c0e1817f0bc2 0x1cd405482810512)))))) (q (q (q (q (q (w 0x70c127817d0162 0x2a417687350502 0x17842d1817d0162 0x15c02081ae82ff) (w 0x92a020c5e10b46 0xd5411882a9088e 0xcac19387a106e2 0x12fc0ac82ed13aa)) (q (w 0x15e0be80a90162 0x56411881210495 0x4860ac8120833b 0x48428b8983031d) (w 0x13242ce85d10606 0x6740e184bf0f42 0x5fc17681590082 0x5f405480b10b46))) (q (q (w 0x25f2090c0c10e6a 0xc84090803b0406 0x15c0be86e90bba 0x5fc17681590082) (w 0x30439a85a30bc2 0x187c4e7824a8077 0xe742fe85f90b06 0xc8c103836f0552)) (q (w 0x17840bf80410076 0x56417687350182 0xee202817d0162 0x1f1c2c18655141d) (w 0x156412440578bfa 0x4400583f88243 0x2fc1fc400b802a 0x3cc3314011818a)))) (q (q (q (w 0x3ce1ed8848802b 0x189432b85491165 0x100a0bfc5b90b06 0x36606c81c7047e) (w 0x96a0c7c2f70731 0x1ed40e2419d8236 0x6440ea41c38392 0x1b4c15d823f04de)) (q (w 0x80e11381c88323 0x1e0c3bf8241032d 0x8c60b0810a832f 0x23c1fc423f83aa) (w 0x49409480ed01de 0x1fe2077c513011f 0x190c163862d0b56 0x32e0c180cb0a8a))) (q (q (w 0x42428a89db0e01 0x92615289a90e3a 0x1c7a0b7c16f0389 0x1ac06f41c58492) (w 0x1384275854e8493 0xacc2e684848497 0x1e840ae872e849f 0x184485426f8432)) (q (w 0x78c1a284d480c3 0x149425d83290a86 0x75406b81c88503 0x1912022c193008a) (w 0x2a0c9c3ef032a 0x100a144c3f507ce 0xa9627684f30936 0xf8425c822709ed))))) (q (q (q (q (w 0xb1e1bb840a8577 0x11fa17bc4870d51 0x796265826703ca 0x134427a83070935) (w 0x1140e0426786ee 0x7061bb800a808b 0xc1e1a584230015 0x18c190c06907f1)) (q (w 0x7160e2870e8653 0xee2195c0d70541 0x154c284899106ca 0x3c15f432d8aa2) (w 0xd164cc800a857f 0xbc40d827f048d 0xc840e4402f85ce 0xa841a08221008a))) (q (q (w 0x1160b5833307c2 0x6ee10681bb0511 0xb1c09f841b0015 0x10742b083c9065e) (w 0x25c26c800a848f 0x23400542898ac2 0x10742b081ba8543 0xc8619582088377)) (q (w 0xcae15983f308f1 0x4e41c984cf0015 0x80e06b8202865f 0x2692073c32901cd) (w 0xdec0054017802e 0x258428381e508fa 0xd5620c8561083a 0x2fe07480bf0651)))) (q (q (q (w 0x156414083ab0015 0x64c11f4281885a 0x3c22a82d102d6 0x1e411280a0847f) (w 0x141c4d74225826a 0x6540e343658326 0x7420cac3ef0442 0x20f432088f50806)) (q (w 0x10641f784cb084a 0x225407a41d18ac2 0x40605381008443 0xbea089c113135d) (w 0x233217dc42b01e2 0xcfc1eb436f8ab2 0x206c2da853a867f 0x1941fc43998eaa))) (q (q (w 0x274c02881a68757 0xee600784da834f 0xcfa0dfc22f037d 0x1d544ca881b1176) (w 0x134c0f1433f851a 0x23221ebc1490502 0x12dc005852b084e 0x132c18881a70072)) (q (w 0x6ee00781ba8073 0x22407683ab0141 0x494041837d0446 0xcbc2de81290632) (w 0xcba041c135018e 0x1941a24311818e 0xa340d440098012 0x106417b800a8353))))))) (q (q (q (q (q (q (w 0x2a17bc4cb0ac2 0x13c170431987d6 0x1ec042404f8096 0x17340c9880885c3) (w 0xeae00784cb1192 0xf6e00783ef06a9 0x26021f3c13d1331 0xca21f5c38d078a)) (q (w 0xfbc0cc80d901aa 0x33e06780de81ab 0x4d41f382a1013d 0x366035822b013f) (w 0x27c150c3790015 0xfce115809f9332 0x3c039807901dd 0x3be09a83f280f3))) (q (q (w 0x3521fac3e10e51 0x36433540d5801e 0x22c206cc36d06ea 0x102e007869909d2) (w 0x1c2a00fc01f0ba1 0xd3c1fc441592c6 0x24c36a441b8dd6 0xf2e1e582d88847)) (q (w 0xe7c2b0837f0015 0x1ac1704137826e 0xe7e109855e85c3 0x26e025814f0135) (w 0x53e1fe83ed0015 0x102a1f6c8d90c7d 0x752205c42d08c2 0x3c40441d5801e)))) (q (q (q (w 0x5de0078176884f 0x22820f1c00f03c5 0x3c1424429801e 0x82e007820a850b) (w 0x822148c00f0521 0x3c0ad4209801e 0x10be007877482b7 0x51a160c00f0581)) (q (w 0x3c2894147801e 0x111e0078698888b 0x1b1a106c00f0419 0x3c23f444d801e) (w 0x88e0078222889f 0xb92015c00f0055 0x3c06642e5801e 0x114e007845e819b))) (q (q (w 0x112047c00f011d 0x3c0904045801e 0xc8600783208243 0x792201c00f0805) (w 0x3c15241e5801e 0xd560078354854b 0xa020c8c00f0321 0x3c0e84281801e)) (q (w 0xbee00782fa83a3 0x20a1ebc00f07ad 0xc0c154400f801e 0xba427f803f08ee) (w 0x1f1c1d187fd05de 0xcd42e386270b82 0xfe057822f03ba 0xee2041c17d0e51))))) (q (q (q (q (w 0x156425a846f02d2 0x1ca41f083a305ce 0x62c2e087c7101a 0x19fc4b1870b015e) (w 0x91611782448317 0x9140c58183007d 0xa2c39a89630e16 0x1b8201fc7310cfe)) (q (w 0x1cea01fc03f06de 0x258c385803f0532 0xe7c1a3403f8cfe 0xce438580e50566) (w 0xfc2ac840b0996 0x39633f871f025e 0x39607289630489 0xfbc07280d50dc1))) (q (q (w 0x2bc04140e5807e 0x19fc205870b002e 0x1c2a041c0e5007e 0x20c39d89630532) (w 0xf6c01f40838cfe 0x1a5c37040e58106 0x59402d821d0e52 0xd543ad866b090e)) (q (w 0x132c2b0841d054e 0xa2c04180e5007e 0x12c3cd403f8cfe 0x3241ca80ed0782) (w 0xc0c0d981bc8097 0x1f6430b860f0612 0xdd410e8131028a 0x56c31f408380b6)))) (q (q (q (w 0x10b42ac879d12ee 0xe9c03683dc81cb 0x185c307803d120a 0x77c058822f051a) (w 0x9cc030809a807b 0x16f420183f300f2 0x33c370409b8862 0x26c3358145007a)) (q (w 0x12c19480e50e76 0x4cc06484310b7a 0x1c2c01f8735075a 0xd3c37c409b878a) (w 0x20c33580cf8dd6 0x1cd406484310096 0x1c2c025c731007e 0xe62041c09b078a))) (q (q (w 0x39a04dc3a702a6 0x34e064843101a6 0x20c072c03f0266 0x63438f84150096) (w 0xf601e81448097 0xbe173802f0fc1 0x77c03685c70005 0x11bc17f802e8007)) (q (w 0x9cc0f681e706da 0xfcc23382250e52 0xcbc159800300d6 0xf433582e100f2) (w 0x21f420181d50e76 0x132c21885bd06ca 0xfc39a83ad0266 0x354370871f07de)))))) (q (q (q (q (q (w 0xe1e2870b0096 0xbe03683df0e51 0xe064800301c9 0xe343d3897b117d) (w 0x5c394403d9016 0x5e01f87af0096 0x1c7c00183ad0075 0x1ebc38580170077)) (q (w 0xf1401e4017807e 0x69c2b6403d8192 0x12c12e80cf0862 0x12e064803f0266) (w 0x10c4007c2c3001d 0x1ca4335804b0dc2 0xf4385803b0d7e 0xfc00b873b051a))) (q (q (w 0xe0c680030e3e 0xf9443c81e10c05 0x26b400140178276 0x13a415182e48007) (w 0xf616088da8077 0x1584161837f0511 0xee1ff803a807f 0x23a025c32901bd)) (q (w 0x34402540838bc6 0x14f2047c0c70266 0x7ca06ac4070f1a 0x1dbc0a740e580ca) (w 0x8a44cc83ec81cf 0x10d4073848b055a 0x25cc235861681cf 0x15642238461028a)))) (q (q (q (w 0x103c145812f02a7 0xb7c05583dc82b7 0x17642be83a700e2 0x185c30785230e12) (w 0x5143f3821b042e 0x1bdc0ad873b091a 0x1b84145812f0e6a 0xc38b84130822)) (q (w 0x9c347407186ea 0x114c1bc808d004f 0x1564274844708c2 0x4e420780ff0456) (w 0x8e438580710cd6 0x2120adc0030e2e 0x12ac3ab416580ee 0x1d40b3836d03e2))) (q (q (w 0x3ec0ea406780ce 0x4a4092863f0116 0xa0a07dc13904a6 0x1dac081418b86f2) (w 0x2641b6806f087e 0x2660758119122e 0x137c27188870045 0xf640d284290aaa)) (q (w 0x18fc29588c90132 0x19c22280fb0316 0x4e407f800502ca 0x8e115873b00d6) (w 0x3ac0818595059d 0x4a4091806f0566 0x212030c08900c2 0x3e40ea863f00fa))))) (q (q (q (q (w 0x4a4092808b01ee 0x19e035813904a6 0x1d3415c890d1379 0x174405585710f66) (w 0xd40eb84f90176 0x111419b8903059e 0xfe405180670566 0x8ac01185e300c2)) (q (w 0x4e40ad873b02e6 0x1bdc20780710cd6 0xa2c09780ff0e6a 0x1b8411c870b045e) (w 0x25ca011c0030e2e 0x111c23087ff0566 0xd62ac84e90546 0x7642c182371379))) (q (q (w 0x185c05c80bb04be 0x24cc3ff84a9023e 0x8c01a873b12aa 0xa2c09787350dee) (w 0x1b8411c870b045e 0x9a011c0030e2e 0x114c1bc808d0452 0x111c33584610272)) (q (w 0x1c2c2ac84e902a6 0x1f9c06d81ea804f 0xacc15b88c90a3e 0xdcc1d982350e62) (w 0xc38b87350dee 0x1cec117828b025e 0x170c00f821480c3 0x18fc19d82b90aee)))) (q (q (q (w 0x3ac06f80e501f2 0x1cd437b8253024a 0x1044207828b025e 0x4e400187170826) (w 0x55c2d7401f816e 0x17ec2dd81d70a46 0x7c1598445066e 0x1afc33580610172)) (q (w 0x104420980270e76 0x3fc39a86f7081e 0x8e4117828b025e 0x8c00187170dc2) (w 0xadc0ab8142803f 0x47c29186170172 0xd344aa89330ffe 0x8c00f80350e76))) (q (q (w 0x1cd437082390e16 0xa2c09780030e2e 0x89c26f81c8803f 0x142c0c88a0b104e) (w 0x8e06382c304d6 0x20438582f50065 0x8c20782a305f2 0x66403481670e62)) (q (w 0x1dfc0cb819102f6 0xd7c4134023818e 0x3ec213807706fa 0x4e4094808b089a) (w 0x9e03282c3018e 0x28402484e31051 0x73c114807501fa 0x4940038065004e)))))))) (q (q (q (q (q (q (q (w 0x1e16180c70272 0x1c1fc82410f05 0x19ac09c81290112 0x31c16180ff0d7e) (w 0x1c5c145801f0046 0x8640e540078006 0x1ffc254852303ee 0x103c01a873b069a)) (q (w 0x8c11c870b000e 0x1c5c39a801f04ba 0x1e145812f0006 0x1e2200fc5590309) (w 0x178a013c12f0686 0x21ec074803580ca 0xec350404987aa 0xb7c30a82d480c3))) (q (q (w 0x18240004067851a 0x842e180b50716 0x1d3c3d982430fd2 0x19c2e785d10ea6) (w 0xae42bb858f0b3e 0x62098411051a 0x3ba010c28d0165 0xac42d9406780d6)) (q (w 0x1d3c12187e90982 0x10f430b860d0b06 0x84033866b0002 0x1bdc1cd83e301b2) (w 0xa34003867f0e6a 0xfd2000c0030e2e 0x10ea010c02f00da 0x284c4f4814b0572)))) (q (q (q (w 0x77c01086010c1e 0x1bdc000870b0706 0x600187170e6a 0x9f2010c28d0d7d) (w 0x6fc12187e9014a 0x17443a987b309ba 0xa3411789c30b9e 0xefc1598082805f)) (q (w 0xde404681a90942 0xcec4f4863f0c2e 0x104c010866b0aee 0x4cc37b840f0822) (w 0x41cd802f07c6 0x1b8433f80610e76 0x1cd40018717000e 0x1ec1f880ce8043))) (q (q (w 0x186431f814f016e 0x15f2037c13306a6 0x47c30780bb014a 0x1bc2bb89e91266) (w 0x8406a82690cd6 0x1bdc1cd83e3005e 0x1cec000828d0e6a 0x1c5c003867f00c2)) (q (w 0x38a010c6e10006 0x1afc33580e9006a 0x4cc000802107aa 0x10d4030873b051a) (w 0x1b8400180070cfe 0x88c46c814e8003 0x1e406785bd0c36 0x19403980e68043))))) (q (q (q (q (w 0xec098866b0256 0x432017c0070cfe 0x3b4151807b07fa 0xbc2f186f90042) (w 0x4ac003867f0dd6 0x4010c1310cd6 0x4ac098866b0092 0x621a80030002)) (q (w 0x2017c3ff0079 0xd6003867f011e 0x4a42c480870129 0x35429e840f0baa) (w 0xee02d8375043a 0xc44072807b01cd 0x31c068803b0cd6 0x1cec14681330586))) (q (q (w 0x1c33f8001005e 0x8c000402f806a 0xbc3858037051a 0xcfa011c0030e2e) (w 0x183c0fb821902b2 0x10ec3ff84a9023e 0x3a01ac037051a 0x1afc3358035081e)) (q (w 0x1c2c01b828d0046 0x19fc0018717005e 0x84007c001000e 0x203c0ac80568043) (w 0x68c34487290047 0x904086826d0692 0xe0c07080e501da 0xa34010870b07aa)))) (q (q (q (w 0xdf439d8315120e 0xc44033812100f6 0x19ac16180c70726 0x4007812b0262) (w 0x1c5c21a80070cfe 0x1a42f140018006 0xd2c262400781c6 0xf3c2b0896905fa)) (q (w 0x438f800f8276 0x6940fc846e8043 0xf8420081690972 0x4dc078820a805f) (w 0x12042824035884a 0x134415285f30956 0xd42868441101e 0x754017872908a2))) (q (q (w 0x1cc433c83830b7a 0x10941bf895903a2 0x19fc000871f0ac2 0x1c2c370822f0cba) (w 0xbe00187170042 0x69439483e102dd 0x2dc2f180c5036a 0x25640e88731005e)) (q (w 0x438f8561084a 0x8438580030e2e 0x12ac1768488805f 0xda415d82a50e52) (w 0x16f4091844103aa 0x1ac06e80ed0c36 0xbc02a832900c6 0x8bc32e867f0cf2)))))) (q (q (q (q (q (w 0xc142b0842512b2 0x1c2c37081d10e62 0x1c5c000871f0042 0xb1c286402f8006) (w 0x1584212802f076a 0x1c2c350865d0cfe 0x438f87170042 0xbe370822f0006)) (q (w 0x438f85610f7d 0xc1412a402f805e 0x121c1868728807b 0x133427984f50956) (w 0xc38b8383005e 0x14341ad82c68093 0x18609f83b107ee 0x16c10e803d0e61))) (q (q (w 0x1124335841906da 0x10942b089f1026e 0x69c202872880df 0xdcc13187310b8e) (w 0x1c5c370822f005e 0x275a038c2b30006 0x69c39881830b8a 0x1b8401786970e52)) (q (w 0x12413340738566 0x37c02a80730426 0x10944ac85bd03aa 0x1a842b080610882) (w 0xa34037850d012e 0xbc32e867f027e 0x1c2c01b86e1045e 0x1c7c00187170042)))) (q (q (q (w 0x2dc03840498002 0x1bc28680970092 0x1c2c32e867f027e 0x1c5c370822f0042) (w 0x438f802f0006 0x21c411688468093 0x1c2c057865d023a 0xc38b821d0042)) (q (w 0xbc398867f0092 0xbf41ad88448043 0xbe0a08561079e 0x189c05b842504e1) (w 0x19740ee88710a02 0x19ac017870b015e 0x1c5c39883050042 0x19fc14580010e3e))) (q (q (w 0x1244f980030092 0xfa010c0010e3e 0x1c7c0248021084a 0x26ac04940018002) (w 0xbe05f80e28043 0xb5c02e83710649 0x1cfc0a284110572 0x1784300860f0e7a)) (q (w 0xfe26485870706 0xfc03689050731 0x624374814b0c6a 0x2a41468383045e) (w 0x2dc0da403f8162 0x25dc108842e8093 0x134418c405d88c6 0x18627489b1041a))))) (q (q (q (q (w 0xd2c18388770015 0x1044134406f85fa 0x9342d987e880e3 0x139c0ae4073845e) (w 0x5fc15b81bf052a 0x60c146812f0b76 0x1f40bf807280fb 0x20e08480008103)) (q (w 0x1ccc274810f00c1 0x42ae89a90e0a 0x13bc45d87a080c3 0x1044209857702ba) (w 0xc00d872d0182 0x8bc1c784ad095e 0x145c2c1865702b2 0x8436e8061051a))) (q (q (w 0x1c1442c82f30106 0x216000855d1352 0xe5a043c39107f1 0x6449884bf016e) (w 0x255433e8737010e 0x137433480850982 0x171c300860f0a7a 0xe3c29484af0ba2)) (q (w 0x8bc0ac8061051a 0x216416c86dd05e6 0x1cb438283d10042 0xc00d80c11352) (w 0x6604180010aba 0x13a43ae84630015 0x206146808080c3 0x2e405d80610e56)))) (q (q (q (w 0x1b6c392822f06e6 0xc00d83050182 0xf4416c855d0042 0x21600080830032) (w 0x23e208841303f9 0x2dc1c0838711d1 0x9c1db873d0ce6 0x14f432f82eb011e)) (q (w 0x17442f086010c4e 0xc14060828d0a52 0x6c065800107a2 0x184371408f8006) (w 0xb6404280cb011e 0xc00d83d10042 0x6404180010aba 0x26c42b5801e8043))) (q (q (w 0x20404e401f8002 0xc14060840f003e 0xdcc05d80b90e0e 0x108c00c822f0106) (w 0xc00d80010042 0x1744aa8674803f 0x1f4039405d8aba 0x183402e809d051a)) (q (w 0x2ec00f89350b72 0x108c11783730172 0x6418280210e0e 0x6c06080010106) (w 0x15a41e640198006 0xc00c81c50002 0x32c16c8702803f 0x6c4d487050846))))))) (q (q (q (q (q (q (w 0x410283d30006 0xc00c81c5003e 0x1c94182803e8033 0x30400089a90e46) (w 0x7e001801b006e 0x12b44e28a131375 0x178430084a30a42 0xbb403681b710ba)) (q (w 0x251414681df003e 0xdc1c180c10002 0x7e00c80030036 0x76c13281ab00ad) (w 0x10dc1d789c10d26 0x171c0a584110572 0x12fc14685d11386 0x3042fb81df0152))) (q (q (w 0xe0c117801f0466 0xc00d8019006e 0x27b429085d28043 0x10e41b8831d0bd6) (w 0x77c0a583010042 0x7c11980c1006e 0x6c00c8383045e 0xae2010c60f0006)) (q (w 0x52c0108803040e 0x8cc060803703be 0x641c1822f003e 0x18042f080030036) (w 0x1ba4146809b05ba 0xdc0ef814b0c62 0x8bc00f82330182 0xc00d80190706)))) (q (q (q (w 0x8600089a90e5a 0x244439f84b313e9 0x171c3008627060a 0x18e4011809b0042) (w 0xa340ef814b0c62 0x304117801f0466 0xc00d80370706 0x2514000401f8032)) (q (w 0x112c37583f88043 0x1b6c1d0800d0cce 0xa6435f80230042 0x7c041828d03be) (w 0x6c00c8383006e 0xb64391400d8006 0x1b9a00fc0011352 0xb4c21287d107d2))) (q (q (w 0xa342b4801f0042 0xe0c01b877d04ba 0x6404183d30036 0xc00681c50002) (w 0xdfc1f4800a803f 0x4ec212802186ce 0x7c0be80cb057a 0x42b489a907a6)) (q (w 0x6400681c50106 0x7d200fc0030036 0x4fc2d180e900aa 0x2c415e860b0082) (w 0x5f417681590152 0x3044d4851d05e6 0xdc14680830ad2 0xf4c00f801b0032))))) (q (q (q (q (w 0xc00681c50002 0xb643df86da8047 0x41e9801f0ad2 0x276c001800d038a) (w 0x6c00c80830046 0xdec0e040018006 0xdc429c83228007 0x661fd8318801b)) (q (w 0x5a00fc1e512c1 0x108400f4017882e 0x7e2b082f706ee 0x8e15c83af05d5) (w 0x1ba01fc3e300cd 0x1062b083cf0276 0x26940f185470031 0x30c00085590292))) (q (q (w 0xb2415740558002 0x11600083e1008a 0x922018c0010061 0x58402240578272) (w 0x5ac085820104b6 0x11600080550a62 0x17c06683e70541 0x24008803107f2)) (q (w 0x41f18133050a 0x13c4255853280bb 0xd741b1851f089e 0x27f402881a70996) (w 0x424382d10d1a 0x22c446083ba80c3 0x234c1c683eb031e 0x87401e40678036)))) (q (q (q (w 0x1b61ba803d80b6 0x173c037c7530749 0x1f9a039c1831336 0x12cc27c86370b1a) (w 0x1b4431284791166 0x1f6182838904ba 0x177c147800d0e11 0xad403e85cf0c96)) (q (w 0xe242098073056e 0x19fc149812f004e 0xc14036866b00ba 0x3639a825d0da2) (w 0x1ce0008171105d 0x178c37c80310099 0x69c243836300e6 0x1cc422a89fd00a2))) (q (q (w 0x71412e8055001a 0x19c0078001075a 0x4199400f808a 0x3c14f86e0808b) (w 0x87c1fc400f8002 0x1561828490809b 0xc9a007c7b1001d 0x168402c81af004a)) (q (w 0x1a40e140258bbe 0x8c4201405987f2 0x8fc02c80630392 0x40b583e10666) (w 0x874253814480cf 0x23641a2407380b6 0x87c17d807901ca 0x4f411184310192)))))) (q (q (q (q (q (w 0x161203cc0010682 0xcdc16785cf09fa 0x132040c12f0526 0x1e409e817102da) (w 0x13600080730cd6 0x14441ca81ef07f1 0x13c094836b0112 0x10c40648139099e)) (q (w 0x13433f80810566 0x1cc40c180730cd6 0x19c37080c30072 0xf5a01cc001001e) (w 0xe638b80390002 0x40410484451449 0xfe42f1823d01da 0xa1417d87370012))) (q (q (w 0x182004c0010266 0x514398860f0eaa 0x1c2c370803700da 0x27b2026c3ad001e) (w 0x104c16b807d0be6 0x15417c80bb0172 0x62a027c03700e2 0x1440cf81ff0662)) (q (w 0x416889d30d1a 0x144027873080a3 0x4bc1498081056e 0x19ac09c80090cfe) (w 0x19c02183d5009a 0x1cd43708037086a 0xe41d6800f0e16 0xe601b801a8013)))) (q (q (q (w 0xbe4045840f0f35 0xa6c076827f02ee 0x13a021c0010836 0x4bc1498081056e) (w 0x264a28008809b 0x1c2a027c00104b5 0x240078701024e 0x18600080a680a3)) (q (w 0x3d2033c0010179 0x408540718002 0x1f6000823c80f3 0x582040c00102bd) (w 0x40b140838002 0x2260008170810b 0x602045c00102ed 0x40e9408f8002))) (q (q (w 0x256000821e8127 0xafa04bc0010475 0x412b40998002 0x27600082588137) (w 0x6c2051c0010509 0x40a640a58002 0x2a60008290814f 0xa6a055c0010411)) (q (w 0x406140af8002 0x2ce00082cc8163 0x4a05ac00105c5 0x40b540138002) (w 0x2fe000829c817b 0x11a060c0010235 0x406b40478002 0x316000819c8187))))) (q (q (q (q (w 0x80a063c0010641 0x414040cb8002 0x33e0008100819b 0xbea068c0010441) (w 0x40ba40d58002 0x159c1e480168003 0x6c18984710e3e 0x2c40048051006e)) (q (w 0x714079871e802f 0x35c2b0886481af 0x20c038827504f2 0x16403181c90806) (w 0x2f42388009008a 0xf2c38f405987c2 0xb2a05ec009038a 0x874096805b0526))) (q (q (w 0xcb4335867f0566 0x1584153841d048e 0x11c400783c70792 0xed2007c1830a62) (w 0x18a42b083670a1a 0x134420f40d7827e 0xd4055850d019e 0x15405b842512b2)) (q (w 0xd606b83d30ac2 0x21141b6803d0cd5 0x18a42b084250fa2 0x1d422280fa807b) (w 0xfe4044803306a2 0x3940a3831713f2 0x22609d8425063e 0xa1a037c18300dd)))) (q (q (q (w 0x18cc10c87a10962 0x4142228124819f 0x544042807103ae 0x22403e80cf035a) (w 0x29402d866b063e 0x166c037864b0b42 0x2b417382e9097e 0x11641b08761073a)) (q (w 0xe0c0c1853108e2 0x2ec05b83050e6a 0x154212813b0172 0x54413b807080df) (w 0x75c0d681d5014e 0x9425f815d0f42 0xad419581250b42 0x25640d0806f0566))) (q (q (w 0x2ec05c813b084a 0xc142b08055016e 0xf41e987350cfe 0x6c0c18471006a) (w 0x16405e800f0da2 0x1c7a007c051002e 0x3c004871d1352 0xd60a88070802f)) (q (w 0x3c3988487003d 0x1032007c017024e 0x13e423a847706b2 0x7e4ac80aa802f) (w 0x3c36c81270dc1 0x1f41fc40098012 0x260478008801f 0x2cc062810701d1))))))))) (q (q (q (q (q (q (w 0x1e9c1e2838d11d2 0x30403c403d8012 0x9ec06181d480a3 0x3141fc809b009e) (w 0x2bc06283f880b3 0x243432789e880df 0x2260048728810b 0xfbc0ca80cb0155)) (q (w 0x29604981788137 0x2ae1e4813b01a5 0xbe09d83cf005d 0xfe404982970139) (w 0x5e2037c05100de 0x444068807103d2 0x1c645b85110012 0x1e600480a500f1))) (q (q (w 0x202003c00701d1 0xa8a040c56f0b2e 0x24e05880a909d2 0x24c38580990071) (w 0x10ac22340938162 0x25c22980190016 0x102200cc4e90ab2 0xfac01e87a704a2)) (q (w 0x32402b409791a6 0x2d430781450cd6 0x10d404b870b05da 0x224049853108e2) (w 0x2ac38f40578e2e 0x1c7a02bc71700ae 0x124385402f805e 0x9a024c02b133e)))) (q (q (q (w 0x12a04bc4130616 0x29a025c1330062 0x19ac098864d081e 0xb140e6803f01b2) (w 0x178c02883e3018e 0x1c1ea804b016e 0xc141d684350266 0x110c30d400780ae)) (q (w 0x109406383f9041e 0x2dc08b806900c6 0x4fc024870b036a 0x224003871f0056) (w 0x1e2c19e400780ae 0x189c31585d90eaa 0x104404281fd0c5a 0x1144013812f012e))) (q (q (w 0x1c33f802f060a 0x1b44044809300ae 0x742578080800f 0xc9c15585ff030e) (w 0x1d042f2861f112e 0xe742f985f90c4a 0x1c385838305da 0x2240498451060a)) (q (w 0x23c370873500ae 0x21c06e804a800f 0x7604d806900c6 0x441fc807d00dd) (w 0x752015c06900c6 0x30c0c98395002a 0x13c05f88c107f2 0x5638b8047018a))))) (q (q (q (q (w 0x183c03581450cd5 0x9fc045881b032a 0xf418d82ed002a 0x132c066873b0e52) (w 0x1cc438b83db0e3e 0x1c5a00ac009000e 0x9d402c402f92c6 0x71c0ea83ab0336)) (q (w 0x1ac11581950196 0x51421d866b081e 0xc6c176881b0c1e 0x19fc149812f005e) (w 0x1c7c066873b002a 0x1ca41f783db0996 0x2438b80070e62 0x1c00e8730802b))) (q (q (w 0x66c029401d8012 0x37c03782ff022a 0x14420785e3004e 0x32c0ea8083107a) (w 0x6439d802b032a 0x1c39884cb07de 0x7600e867f002a 0x1ac09c892b0e8d)) (q (w 0x1e1430781450cd6 0xeb439483d5101e 0x7418d8383086a 0x560048015000e) (w 0x1c7c00381d10e61 0x5a003c109002a 0x1c27e81831222 0x4d4051809e802b)))) (q (q (q (w 0x17c02283f8802f 0x3c03c401d80ca 0x3e003806500be 0x74008c01101bd) (w 0xbd403b8032803b 0x1d41878482804f 0x25842228223033e 0x14ac414883d135e)) (q (w 0x132c416800b0856 0xef2015c007000a 0xde4219808d107a 0x7403280270056) (w 0x3c008401d8996 0x109c12584828023 0xdf42a080a1033e 0x14265882d0056))) (q (q (w 0x19c2618007088a 0x740088029005a 0x184222803a800b 0x46003813104fe) (w 0x76003800900e1 0x2104151809103f5 0x4400e83fd029e 0x4cc2f1803107f2)) (q (w 0x1c098821d06ea 0x441d48112804f 0x7417a807f0116 0x2e1f1814f0016) (w 0x1f64420817b049d 0x8741ba805b00e6 0x2c21980070262 0x1b439884cb004e)))))) (q (q (q (q (q (w 0x19ac38f86e10036 0x174099851512c6 0x4e4002400b800e 0x3435f87310cd6) (w 0x1b8433f801b0526 0x2c428a89630e3e 0x23c00580070032 0x55424f8260800b)) (q (w 0x9bc39e81ad0a06 0x942e184bf0046 0x172c2d585e70c0a 0x2ec316862b0c4a) (w 0x1542a283050172 0x1c1c3858997136a 0xc6c0c187030dca 0x1c042118009000e))) (q (q (w 0x1c2a002c0050e16 0x160028041124a 0xd4441a400b8736 0x16c4b6400d8eca) (w 0x39400b4011800e 0x4c4008401981aa 0xbb404a80190cd6 0x4600480050e52)) (q (w 0x15dc2908385036d 0x1784307821506ae 0xa4c16d881b0ba2 0x19fc09780990e76) (w 0x1b8437b87350022 0x1c002872905da 0x4638f87170012 0x1ec00689070115)))) (q (q (q (w 0x6400982a306fa 0x124c01b400d8272 0x3433f4013800a 0x2714178866b0026) (w 0x17642f2860f0caa 0x17f42fc87850f8e 0x1bdc176801113da 0x14003871f0e52)) (q (w 0x82008c08f0012 0x158420e83c9027e 0x6ec39d40198022 0x147c00a8684803b) (w 0x14d436f8537095a 0x17443a986250eaa 0x1ca437b87350b9e 0xa9c33540158012))) (q (q (w 0x19fc14980150d6e 0x1ca417686e10032 0x4400e8561083a 0x40048005000e) (w 0x142c01a81b88003 0x1cc42fe89610b56 0x18433589db101e 0x1ca4212801f001a)) (q (w 0x158400087170706 0x2400280070022 0x13cc3e6854e801b 0x106426585610006) (w 0x147c25587310ba2 0x6dc42e89db1036 0xe0c006867f0526 0xbb400087170072))))) (q (q (q (w 0x1c00280110e52 0xe4d680018012 0x2dc021804d0cf5 0x1c94036866700aa) (w 0xc01c801b0306 0x360048005000e 0x3e00780d5002d 0x6c0e289db0019)) (q (w 0x3600380050006 0x4c334800f0cf9 0x183c32a89c505e2 0x1e143e385d90bca) (w 0xbb440785fd0bf2 0x1c741e187231106 0x26a412e86d1001a 0x1400380010006))) (q (q (w 0x1b6a005c0090016 0x6c4ed8009011e 0x1c002800b0006 0xc04786dc8007) (w 0xe00089a90016 0x189250001 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h32 h36 h44 h46 h52 h58 h59 h64 h74 h76 h79 h92 h100 h120 h122 h123 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752600 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1157 85),Z2375,Z3718⟩,⟨Z292,(R u32 Z1501 32),(R Z2644 u123 123),Z3982⟩,⟨Z692,(R u36 Z1770 36),(R u57 Z2927 57),Z4115⟩,⟨Z944,Z2064,Z3337,Z944⟩⟩,⟨⟨(R u1 Z43 1),(R u120 Z1215 120),(R u127 Z2416 127),Z3782⟩,⟨Z405,Z1543,(R u37 (R u21 Z2719 21) 37),Z4014⟩,⟨(R u79 Z771 79),(R u36 Z1825 36),(R u57 Z3111 57),Z4139⟩,⟨Z984,(R (R Z2141 u44 44) u58 58),Z3508,Z984⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1277 121),Z2472,Z3833⟩,⟨(R u76 Z541 76),(R u127 Z1597 127),Z2796,Z4037⟩,⟨(R u76 Z821 76),(R Z1931 u46 46),Z3204,(R u76 Z821 76)⟩,⟨(R Z1037 u92 92),(R Z2222 u123 123),Z3569,(R Z1037 u92 92)⟩⟩,⟨⟨Z173,(R (R Z1363 u28 28) u59 59),(R (R Z2565 u52 52) u58 58),Z3904⟩,⟨(R u76 (R Z613 u74 74) 76),(R u101 (R u65 Z1698 65) 101),(R u120 Z2892 120),(R Z4062 u60 60)⟩,⟨Z906,(R u101 Z1987 101),(R u127 (R u120 Z3298 120) 127),Z906⟩,⟨(R u85 Z1103 85),(R u101 Z2313 101),Z3653,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1168 85),Z2379,Z3752⟩,⟨(R u79 Z331 79),(R u32 Z1511 32),Z2675,Z3991⟩,⟨Z717,(R u36 Z1775 36),(R u121 Z2940 121),Z4119⟩,⟨Z956,(R u57 Z2076 57),Z3395,Z956⟩⟩,⟨⟨(R u65 Z64 65),(R u120 Z1224 120),(R u79 Z2421 79),Z3789⟩,⟨Z469,(R Z1547 u96 96),(R u101 (R u85 Z2746 85) 101),Z4021⟩,⟨(R u79 Z775 79),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z3138 121),(R Z4145 u60 60)⟩,⟨Z990,(R (R Z2168 u74 74) u122 122),Z3514,Z990⟩⟩,⟨⟨(R u65 Z126 65),Z1305,Z2485,Z3868⟩,⟨(R u79 (R u76 Z545 76) 79),(R u32 Z1614 32),(R (R Z2830 u56 56) u63 63),Z4042⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),(R Z3210 u122 122),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1041 u92 92),(R u76 Z2256 76),Z3578,(R Z1041 u92 92)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z1389 u92 92) u123 123),(R Z2589 u122 122),Z3911⟩,⟨(R (R u76 (R Z617 u74 74) 76) u92 92),(R u36 Z1723 36),(R u120 Z2902 120),Z4083⟩,⟨Z922,(R u101 Z2000 101),(R u120 Z3307 120),Z922⟩,⟨(R u85 Z1108 85),Z2359,Z3663,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1180,Z2383,Z3760⟩,⟨(R u79 Z344 79),(R u32 Z1515 32),Z2682,Z3998⟩,⟨(R Z723 u74 74),Z1808,(R u121 Z2944 121),Z4125⟩,⟨Z967,(R u121 Z2100 121),Z3418,Z967⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1242 57),(R u127 (R u79 Z2427 79) 127),Z3813⟩,⟨Z479,(R Z1552 u96 96),(R Z2776 u56 56),Z4026⟩,⟨(R u32 Z797 32),(R u101 Z1889 101),Z3158,(R Z4151 u60 60)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2191 u44 44) u59 59),Z3522,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1313 u58 58),(R u57 Z2490 57),Z3876⟩,⟨(R u79 Z550 79),(R (R u32 Z1630 32) u64 64),(R u127 (R u120 Z2840 120) 127),Z4051⟩,⟨Z883,(R u101 Z1940 101),(R u127 (R Z3260 u123 123) 127),Z883⟩,⟨(R u85 Z1064 85),(R u76 Z2265 76),Z3615,(R u85 Z1064 85)⟩⟩,⟨⟨Z262,(R Z1393 u123 123),Z2594,Z3944⟩,⟨(R u79 Z648 79),Z1729,(R u120 Z2908 120),Z4089⟩,⟨Z926,(R u36 Z2022 36),Z3321,Z926⟩,⟨Z1128,Z2366,Z3672,Z1128⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1193 32),(R u127 Z2411 127),Z3774⟩,⟨Z400,Z1519,(R u120 Z2691 120),Z4004⟩,⟨(R u79 Z761 79),(R Z1813 u100 100),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4131⟩,⟨Z971,Z2112,Z3491,Z971⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1265 121),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3821⟩,⟨Z528,(R (R Z1579 u15 15) u63 63),(R u120 Z2792 120),(R Z4031 u60 60)⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 (R Z1904 u69 69) 101),(R (R Z3183 u46 46) u58 58),Z4158⟩,⟨Z1019,(R Z2217 u123 123),Z3563,Z1019⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1338 u74 74) u92 92) u122 122),Z2541,Z3881⟩,⟨(R u79 Z557 79),(R u37 (R u1 Z1672 1) 37),(R u127 Z2850 127),Z4056⟩,⟨Z898,(R u37 Z1970 37),(R u127 (R u120 Z3292 120) 127),Z898⟩,⟨(R u21 Z1077 21),(R u101 Z2304 101),Z3619,(R u21 Z1077 21)⟩⟩,⟨⟨Z287,(R u85 Z1482 85),(R (R Z2619 u52 52) u59 59),Z3952⟩,⟨(R u79 Z657 79),(R Z1760 u100 100),(R u57 Z2923 57),(R Z4098 u60 60)⟩,⟨Z932,(R u120 Z2047 120),Z3327,Z932⟩,⟨(R u21 Z1133 21),Z2371,Z3712,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1159 85),Z2376,Z3721⟩,⟨Z293,(R u32 Z1503 32),(R Z2645 u123 123),Z3984⟩,⟨(R Z695 u46 46),(R u36 Z1771 36),(R u57 Z2928 57),Z4116⟩,⟨Z945,(R u57 Z2067 57),Z3339,Z945⟩⟩,⟨⟨(R u1 Z44 1),(R u120 Z1218 120),(R u79 Z2417 79),Z3783⟩,⟨Z406,Z1544,(R u37 (R u21 Z2720 21) 37),Z4017⟩,⟨(R u79 Z772 79),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z3112 57),Z4141⟩,⟨Z985,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3509,Z985⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1280 121),Z2473,Z3854⟩,⟨(R u76 Z542 76),(R u127 (R u79 Z1598 79) 127),Z2799,Z4039⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),(R Z3205 u122 122),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1038,Z2252,Z3570,Z1038⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1364 u28 28) u59 59),(R (R Z2567 u52 52) u58 58),Z3907⟩,⟨(R (R u76 (R Z614 u74 74) 76) u92 92),(R u101 (R u65 Z1703 65) 101),(R u120 Z2893 120),Z4063⟩,⟨Z908,(R u101 Z1995 101),(R u120 Z3301 120),Z908⟩,⟨(R u85 Z1104 85),Z2325,Z3654,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1169 85),Z2380,Z3756⟩,⟨(R u79 Z334 79),(R u32 Z1512 32),Z2677,Z3995⟩,⟨(R Z718 u74 74),Z1782,(R u121 Z2941 121),(R Z4121 u60 60)⟩,⟨Z957,(R u57 Z2080 57),Z3399,Z957⟩⟩,⟨⟨(R u65 Z65 65),(R u120 Z1227 120),(R u127 (R u79 Z2424 79) 127),Z3791⟩,⟨Z476,(R Z1548 u96 96),Z2753,Z4023⟩,⟨Z777,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u127 (R u121 Z3143 121) 127),Z4146⟩,⟨Z992,(R (R Z2169 u74 74) u122 122),Z3515,Z992⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1310 u28 28) u58 58),Z2486,Z3873⟩,⟨(R u76 Z546 76),(R u32 (R Z1627 u28 28) 32),(R u127 (R u120 Z2837 120) 127),Z4043⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),(R u127 Z3247 127),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u76 Z2259 76),Z3579,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z1390 u92 92) u123 123),(R Z2591 u122 122),(R Z3915 u60 60)⟩,⟨Z618,(R u36 Z1724 36),(R u120 Z2903 120),Z4084⟩,⟨Z923,Z2009,Z3317,Z923⟩,⟨(R u85 Z1110 85),Z2361,Z3665,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,Z2387,Z3762⟩,⟨(R Z349 u69 69),(R u32 Z1516 32),(R u120 Z2684 120),Z4001⟩,⟨(R u79 Z757 79),Z1809,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4126⟩,⟨Z968,(R u121 Z2102 121),Z3427,Z968⟩⟩,⟨⟨(R Z87 u74 74),(R u57 Z1245 57),(R u127 (R u79 Z2428 79) 127),Z3816⟩,⟨(R Z480 u12 12),Z1553,(R Z2777 u56 56),Z4027⟩,⟨(R u79 (R u76 Z804 76) 79),(R u101 Z1891 101),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4152⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2193 u44 44) u59 59),Z3524,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z139,(R (R Z1314 u28 28) u58 58),Z2511,Z3877⟩,⟨(R u79 Z551 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u127 (R u120 Z2841 120) 127),Z4052⟩,⟨Z894,Z1958,(R u127 (R Z3262 u123 123) 127),Z894⟩,⟨(R u85 Z1066 85),(R u76 Z2268 76),Z3616,(R u85 Z1066 85)⟩⟩,⟨⟨Z284,(R u21 Z1449 21),(R (R Z2615 u52 52) u59 59),Z3945⟩,⟨Z650,Z1732,(R u120 Z2909 120),Z4090⟩,⟨Z927,(R u36 Z2024 36),Z3322,Z927⟩,⟨Z1129,Z2368,Z3707,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1196 32),(R u79 Z2412 79),Z3775⟩,⟨Z401,Z1532,(R Z2697 u100 100),Z4007⟩,⟨(R u79 Z763 79),(R Z1814 u100 100),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4133⟩,⟨Z972,Z2117,Z3495,Z972⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1268 121),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3823⟩,⟨Z532,(R u127 Z1592 127),(R u120 Z2793 120),Z4032⟩,⟨(R u79 (R u76 Z810 76) 79),Z1905,(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z4165 u60 60)⟩,⟨Z1025,(R Z2219 u123 123),Z3564,Z1025⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1340 u74 74) u92 92) u122 122),Z2560,Z3900⟩,⟨(R u76 Z596 76),(R u37 (R u1 Z1677 1) 37),(R u127 Z2852 127),Z4057⟩,⟨Z901,(R u37 Z1972 37),(R u127 Z3293 127),Z901⟩,⟨(R u21 Z1078 21),(R u101 Z2307 101),Z3620,(R u21 Z1078 21)⟩⟩,⟨⟨Z288,(R u85 Z1487 85),Z2630,Z3953⟩,⟨(R u79 Z660 79),(R Z1761 u100 100),(R u57 Z2924 57),Z4099⟩,⟨Z936,(R u120 Z2051 120),Z3328,Z936⟩,⟨(R u21 Z1140 21),Z2372,Z3713,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1166 85),Z2377,Z3722⟩,⟨(R Z298 u69 69),(R u32 Z1504 32),(R Z2646 u123 123),Z3986⟩,⟨Z707,(R u36 Z1773 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4117⟩,⟨Z946,(R u57 Z2070 57),Z3341,Z946⟩⟩,⟨⟨(R u1 Z45 1),Z1220,(R u127 (R u79 Z2418 79) 127),Z3784⟩,⟨(R u1 Z408 1),Z1545,(R u101 (R u85 Z2742 85) 101),Z4018⟩,⟨(R u79 Z773 79),(R (R u36 Z1840 36) u44 44),(R u127 (R u121 Z3132 121) 127),Z4142⟩,⟨Z988,(R (R Z2166 u74 74) u122 122),Z3510,Z988⟩⟩,⟨⟨(R u65 Z117 65),Z1288,Z2482,Z3861⟩,⟨(R u79 (R u76 Z543 76) 79),(R u127 (R u79 Z1599 79) 127),Z2804,Z4040⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),(R Z3206 u122 122),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1039 u92 92),(R u76 Z2253 76),Z3572,(R Z1039 u92 92)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z1365 u28 28) u59 59),Z2583,Z3908⟩,⟨(R (R u76 (R Z615 u74 74) 76) u92 92),(R u101 (R u65 Z1704 65) 101),(R u120 Z2894 120),Z4081⟩,⟨Z920,(R u101 Z1996 101),Z3302,Z920⟩,⟨(R u85 Z1106 85),Z2356,Z3656,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1170 85),Z2381,Z3758⟩,⟨(R u79 Z335 79),(R u32 Z1513 32),(R u120 Z2678 120),Z3996⟩,⟨(R Z719 u74 74),Z1785,(R u121 Z2942 121),Z4122⟩,⟨Z959,(R u121 Z2093 121),Z3412,Z959⟩⟩,⟨⟨(R u65 Z67 65),Z1235,(R u127 Z2425 127),Z3792⟩,⟨Z477,(R Z1549 u96 96),Z2770,Z4024⟩,⟨(R u32 Z791 32),(R u37 Z1873 37),(R u127 (R u121 Z3144 121) 127),Z4148⟩,⟨(R (R Z1011 u28 28) u52 52),Z2170,Z3517,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1311 u28 28) u58 58),Z2487,Z3874⟩,⟨(R u76 Z547 76),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u120 Z2838 120),Z4044⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1938 101),(R u127 (R Z3258 u123 123) 127),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1060 85),Z2261,Z3610,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z1391 u92 92) u123 123),(R Z2592 u122 122),Z3916⟩,⟨(R u79 Z645 79),(R u36 Z1726 36),(R u120 Z2906 120),Z4087⟩,⟨Z924,Z2011,Z3318,Z924⟩,⟨(R u85 Z1111 85),Z2362,Z3668,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1187 32),(R (R Z2406 u15 15) u63 63),Z3763⟩,⟨Z378,Z1517,(R u120 Z2686 120),Z4002⟩,⟨(R u79 Z759 79),Z1811,(R (R Z3099 u122 122) u123 123),Z4128⟩,⟨Z969,(R u121 Z2106 121),Z3452,Z969⟩⟩,⟨⟨Z88,(R u57 Z1248 57),Z2435,Z3817⟩,⟨(R Z481 u12 12),(R u32 Z1554 32),(R u120 Z2790 120),Z4028⟩,⟨(R u79 Z805 79),(R u101 Z1895 101),(R (R Z3180 u58 58) u64 64),(R Z4156 u60 60)⟩,⟨Z1016,(R (R Z2194 u44 44) u59 59),Z3545,Z1016⟩⟩,⟨⟨Z141,(R (R Z1336 u92 92) u122 122),(R u121 Z2516 121),Z3878⟩,⟨Z554,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u120 Z2842 120),Z4054⟩,⟨Z896,(R u37 Z1959 37),(R u127 (R Z3263 u123 123) 127),Z896⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2270 u100 100),Z3617,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z285,(R u85 Z1475 85),(R (R Z2616 u52 52) u59 59),Z3950⟩,⟨Z651,Z1756,(R u120 Z2910 120),Z4091⟩,⟨Z929,(R u36 Z2029 36),Z3323,Z929⟩,⟨(R u21 Z1130 21),Z2369,Z3708,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1199 32),(R u127 Z2414 127),Z3776⟩,⟨Z403,Z1533,(R u37 (R u21 Z2710 21) 37),(R Z4011 u60 60)⟩,⟨(R u79 Z765 79),(R u36 Z1819 36),(R (R Z3104 u92 92) u122 122),Z4134⟩,⟨Z980,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3500,Z980⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1271 121),(R (R Z2460 u44 44) u64 64),Z3825⟩,⟨(R (R Z534 u12 12) u15 15),(R u127 (R u79 Z1595 79) 127),(R u120 Z2794 120),Z4034⟩,⟨(R u76 Z814 76),(R u37 Z1908 37),Z3194,(R u76 Z814 76)⟩,⟨Z1031,(R Z2220 u123 123),Z3566,Z1031⟩⟩,⟨⟨(R Z162 u12 12),Z1341,(R (R Z2562 u52 52) u58 58),Z3901⟩,⟨(R u76 Z600 76),(R u37 (R u1 Z1678 1) 37),(R u120 Z2886 120),Z4058⟩,⟨Z903,(R u101 Z1985 101),(R u127 (R u120 Z3295 120) 127),Z903⟩,⟨(R u21 Z1080 21),(R u101 Z2310 101),Z3651,(R u21 Z1080 21)⟩⟩,⟨⟨Z289,Z1496,(R Z2641 u123 123),Z3954⟩,⟨(R Z669 u69 69),(R Z1762 u100 100),(R u57 Z2925 57),Z4100⟩,⟨Z941,(R u120 Z2053 120),Z3331,Z941⟩,⟨(R u21 Z1142 21),Z2373,Z3715,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1167 85),Z2378,Z3724⟩,⟨Z300,Z1510,(R u120 Z2674 120),Z3989⟩,⟨Z713,(R u36 Z1774 36),(R u121 Z2939 121),Z4118⟩,⟨Z954,(R u57 Z2074 57),Z3352,Z954⟩⟩,⟨⟨(R u65 Z62 65),(R u120 Z1221 120),(R u127 Z2420 127),Z3786⟩,⟨(R Z455 u74 74),Z1546,(R u101 (R u85 Z2745 85) 101),Z4020⟩,⟨(R u79 Z774 79),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z3137 121),Z4143⟩,⟨Z989,(R (R Z2167 u74 74) u122 122),Z3512,Z989⟩⟩,⟨⟨(R u65 Z118 65),Z1296,Z2484,Z3866⟩,⟨(R u79 (R u76 Z544 76) 79),(R u32 Z1608 32),Z2806,Z4041⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),(R Z3207 u122 122),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1040 u92 92),Z2255,Z3574,(R Z1040 u92 92)⟩⟩,⟨⟨Z179,Z1378,(R Z2588 u122 122),Z3910⟩,⟨(R (R u76 Z616 76) u92 92),Z1712,(R u120 Z2896 120),Z4082⟩,⟨Z921,(R u101 Z1997 101),(R u120 Z3304 120),Z921⟩,⟨(R u85 Z1107 85),Z2358,Z3658,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1171 85),Z2382,Z3759⟩,⟨(R u79 Z343 79),(R u32 Z1514 32),(R u120 Z2680 120),Z3997⟩,⟨(R Z720 u74 74),Z1791,(R u121 Z2943 121),Z4124⟩,⟨Z962,(R u121 Z2096 121),Z3415,Z962⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1239 57),(R u79 Z2426 79),Z3810⟩,⟨Z478,(R Z1550 u96 96),Z2771,Z4025⟩,⟨(R u32 Z793 32),(R u37 (R Z1888 u5 5) 37),(R u121 Z3150 121),Z4149⟩,⟨(R (R Z1013 u28 28) u52 52),Z2188,Z3521,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1312 u28 28) u58 58),Z2488,Z3875⟩,⟨(R u76 Z548 76),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u120 Z2839 120),(R Z4047 u60 60)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1939 101),(R u127 (R Z3259 u123 123) 127),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1062 85),(R u76 Z2262 76),Z3614,(R u85 Z1062 85)⟩⟩,⟨⟨Z247,(R (R Z1392 u92 92) u123 123),(R Z2593 u122 122),Z3943⟩,⟨(R u79 Z647 79),(R u36 Z1727 36),(R u120 Z2907 120),Z4088⟩,⟨Z925,(R u36 Z2016 36),Z3319,Z925⟩,⟨(R u85 Z1112 85),Z2365,Z3670,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1190 32),Z2409,Z3764⟩,⟨Z395,Z1518,Z2688,Z4003⟩,⟨(R u79 Z760 79),(R Z1812 u100 100),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4130 u60 60)⟩,⟨Z970,(R u121 Z2109 121),Z3488,Z970⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1251 57),Z2444,Z3820⟩,⟨Z512,(R u32 Z1558 32),(R u120 Z2791 120),Z4029⟩,⟨(R u79 Z807 79),(R u101 Z1896 101),(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z4157 u60 60)⟩,⟨Z1018,(R (R Z2195 u44 44) u59 59),Z3547,Z1018⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1337 u74 74) u92 92) u122 122),Z2537,Z3879⟩,⟨(R u79 Z556 79),(R u37 (R u1 Z1666 1) 37),(R u127 Z2849 127),Z4055⟩,⟨Z897,(R u37 Z1969 37),(R u127 Z3291 127),Z897⟩,⟨Z1076,(R u37 Z2290 37),Z3618,Z1076⟩⟩,⟨⟨Z286,(R u85 Z1481 85),(R (R Z2618 u52 52) u59 59),Z3951⟩,⟨(R u79 Z656 79),Z1758,(R u120 Z2911 120),(R Z4097 u60 60)⟩,⟨Z930,(R u120 Z2045 120),Z3325,Z930⟩,⟨(R u21 Z1131 21),Z2370,Z3710,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1205 u56 56),(R u79 Z2415 79),Z3780⟩,⟨Z404,Z1536,(R u37 (R u21 Z2716 21) 37),(R Z4012 u60 60)⟩,⟨(R u79 Z770 79),(R u36 Z1822 36),Z3105,(R Z4138 u60 60)⟩,⟨Z983,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3501,Z983⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1274 121),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3830⟩,⟨(R u79 (R u76 Z539 76) 79),(R u79 Z1596 79),(R u120 Z2795 120),Z4036⟩,⟨(R u76 Z816 76),(R u37 Z1911 37),Z3198,(R u76 Z816 76)⟩,⟨(R Z1036 u92 92),(R Z2221 u123 123),Z3568,(R Z1036 u92 92)⟩⟩,⟨⟨(R u76 Z172 76),Z1358,(R (R Z2563 u52 52) u58 58),Z3902⟩,⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R u101 (R u65 Z1692 65) 101),(R u120 Z2890 120),Z4060⟩,⟨Z904,(R u101 Z1986 101),(R u127 Z3296 127),Z904⟩,⟨(R u21 Z1083 21),(R u101 Z2311 101),Z3652,(R u21 Z1083 21)⟩⟩,⟨⟨Z291,Z1500,(R Z2642 u123 123),(R Z3958 u60 60)⟩,⟨Z671,Z1765,(R u57 Z2926 57),Z4114⟩,⟨Z943,(R u120 Z2057 120),Z3333,Z943⟩,⟨(R u85 Z1156 85),Z2374,Z3716,(R u85 Z1156 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
