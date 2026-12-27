import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2752600 : Store4 := (node (node (node (node (node (lf 57349) (lf 9076626847213796245654) (lf 16040911023) (lf 57349)) (node (lf 14161240211) (lf 1630279) (lf 140754267521214) (lf 14161240211)) (node (lf 15100813457) (lf 1744981) (lf 3277179) (lf 15100813457)) (node (lf 7315234853) (lf 139103053717709) (lf 7315234853) (lf 7315234853))) (node (node (lf 11074183301) (lf 8254906427) (lf 1859795) (lf 11074183301)) (node (lf 1237015) (lf 181425459019852) (lf 3318163) (lf 1237015)) (node (lf 125905424130181) (lf 47834259308566) (lf 123157382692916) (lf 125905424130181)) (node (lf 11745419407) (lf 1153045214430691488) (lf 11745419407) (lf 11745419407))) (node (node (lf 11208417415) (lf 68723570810925) (lf 1153058410315186392) (lf 11208417415)) (node (lf 14429905047) (lf 1695823) (lf 3309863) (lf 14429905047)) (node (lf 100617059377319) (lf 16711950553) (lf 126458065109076) (lf 100617059377319)) (node (lf 3557187603) (lf 1044961022799544484) (lf 3557187603) (lf 3557187603))) (node (node (lf 9731956871) (lf 4161241136) (lf 68727664902204) (lf 9731956871)) (node (lf 6241624085) (lf 6510223377) (lf 3342667) (lf 6241624085)) (node (lf 26391030824968) (lf 6241869909) (lf 1867876) (lf 26391030824968)) (node (lf 846777897163571364) (lf 128108608659625) (lf 846777897163571364) (lf 846777897163571364)))) (node (node (node (lf 1204357) (lf 12416639157) (lf 1007667) (lf 1204357)) (node (lf 46732801122323) (lf 56630687883271) (lf 17249050849) (lf 46732801122323)) (node (lf 55528894308389) (lf 50583239802900) (lf 125353990062096) (lf 55528894308389)) (node (lf 15906250925) (lf 53332690001999) (lf 15906250925) (lf 15906250925))) (node (node (lf 1543577607) (lf 1548349) (lf 2040055) (lf 1543577607)) (node (lf 1237139) (lf 14631420108) (lf 3211529) (lf 1237139)) (node (lf 1026915284316102788) (lf 972895731106496662) (lf 136351522422836) (lf 1026915284316102788)) (node (lf 16040452239) (lf 6913040483) (lf 16040452239) (lf 16040452239))) (node (node (lf 1122313) (lf 103916332548268) (lf 1153058409375531192) (lf 1122313)) (node (lf 12416458901) (lf 6375989319) (lf 3244331) (lf 12416458901)) (node (lf 127005875314855) (lf 6241869907) (lf 123159664394326) (lf 127005875314855)) (node (lf 12550840499) (lf 60480052543558) (lf 12550840499) (lf 12550840499))) (node (node (lf 13892706439) (lf 1613893) (lf 141304224522429) (lf 13892706439)) (node (lf 87971266216078) (lf 114912791199888) (lf 3342687) (lf 87971266216078)) (node (lf 8560118009301034123400) (lf 6510321749) (lf 136354877866086) (lf 8560118009301034123400)) (node (lf 846777897163456660) (lf 136355080093864) (lf 846777897163456660) (lf 846777897163456660)))) (node (node (node (lf 4630585349) (lf 16711622839) (lf 67076786634802) (lf 4630585349)) (node (lf 46732801122309) (lf 117661570228358) (lf 3162371) (lf 46732801122309)) (node (lf 55528894275589) (lf 990910679573217428) (lf 98967321215016) (lf 55528894275589)) (node (lf 3288719399) (lf 53332690051153) (lf 3288719399) (lf 3288719399))) (node (node (lf 4764917767) (lf 8389107771) (lf 2023655) (lf 4764917767)) (node (lf 1499287) (lf 6241755205) (lf 3293463) (lf 1499287)) (node (lf 56628003282983) (lf 136903762043093) (lf 123157516910646) (lf 56628003282983)) (node (lf 3288702993) (lf 59930162520101) (lf 3288702993) (lf 3288702993))) (node (node (lf 9740061023700435124228) (lf 4228309039) (lf 8255135803) (lf 9740061023700435124228)) (node (lf 972878685320429716) (lf 14027448463) (lf 3309887) (lf 972878685320429716)) (node (lf 1035923583082487942) (lf 6376087579) (lf 136353804124246) (lf 1035923583082487942)) (node (lf 837769598330101906) (lf 128108608413863) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 7674566190327676371080) (lf 6778560517) (lf 1153060609606779068) (lf 7674566190327676371080)) (node (lf 1318945) (lf 6107619411) (lf 3178861) (lf 1318945)) (node (lf 1433773) (lf 6241820749) (lf 138555109113976) (lf 1433773)) (node (lf 34638307581975) (lf 139104127590605) (lf 34638307581975) (lf 34638307581975)))) (node (node (node (lf 2508919334607006007301) (lf 16711622825) (lf 2023603) (lf 2508919334607006007301)) (node (lf 12147925125) (lf 5436383241) (lf 3227907) (lf 12147925125)) (node (lf 99517413531813) (lf 1761367) (lf 1376296) (lf 99517413531813)) (node (lf 12819243183) (lf 53332622835744) (lf 12819243183) (lf 12819243183))) (node (node (lf 11208302727) (lf 499757) (lf 16577781943) (lf 11208302727)) (node (lf 14429642899) (lf 14027432077) (lf 3309861) (lf 14429642899)) (node (lf 56628540137479) (lf 16711885015) (lf 136351656640566) (lf 56628540137479)) (node (lf 97318457409704) (lf 55531914428452) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 11342520453) (lf 1564859) (lf 2056379) (lf 11342520453)) (node (lf 119859250946194) (lf 1071971074416623758) (lf 3162443) (lf 119859250946194)) (node (lf 22542605918217) (lf 53332555817045) (lf 1835104) (lf 22542605918217)) (node (lf 32988906012692) (lf 9076870068535266394278) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 3422740499) (lf 125907840311429) (lf 16846282943) (lf 3422740499)) (node (lf 6509830161) (lf 14295916691) (lf 3309935) (lf 6509830161)) (node (lf 3288703013) (lf 139103053766869) (lf 3288703013) (lf 3288703013)) (node (lf 34088551759894) (lf 138554371571884) (lf 34088551759894) (lf 34088551759894))))) (node (node (node (node (lf 155655) (lf 9076653869361651826838) (lf 131407076245678) (lf 155655)) (node (lf 1220629) (lf 5839118407) (lf 140753999085758) (lf 1220629)) (node (lf 1351717) (lf 51132995624981) (lf 3342715) (lf 1351717)) (node (lf 11879686309) (lf 1008927827197329612) (lf 11879686309) (lf 11879686309))) (node (node (lf 13221666949) (lf 12819341499) (lf 1859763) (lf 13221666949)) (node (lf 47832446984211) (lf 1695949) (lf 3326211) (lf 47832446984211)) (node (lf 125906229502117) (lf 51682885550102) (lf 125356405981236) (lf 125906229502117)) (node (lf 16040452263) (lf 1153045214430625952) (lf 16040452263) (lf 16040452263))) (node (node (lf 13355901063) (lf 8389107765) (lf 1153058410315186360) (lf 13355901063)) (node (lf 118209782145159) (lf 5436465223) (lf 3326247) (lf 118209782145159)) (node (lf 96218610196615) (lf 1117015867454570708) (lf 1736788) (lf 96218610196615)) (node (lf 3959873587) (lf 1062975421309026468) (lf 3959873587) (lf 3959873587))) (node (node (lf 11745239183) (lf 4161241120) (lf 68727664771132) (lf 11745239183)) (node (lf 6241624077) (lf 123709085573265) (lf 3211615) (lf 6241624077)) (node (lf 128104447385737) (lf 8389369947) (lf 136354743648356) (lf 128104447385737)) (node (lf 846777897163571348) (lf 136904835915945) (lf 846777897163571348) (lf 846777897163571348)))) (node (node (node (lf 1204359) (lf 136901614297269) (lf 811091) (lf 1204359)) (node (lf 3556941829) (lf 12027736550504854511622) (lf 17249018081) (lf 3556941829)) (node (lf 55528088969221) (lf 46734747664404) (lf 126453501706256) (lf 55528088969221)) (node (lf 12684992677) (lf 1576312652513886286) (lf 12684992677) (lf 12684992677))) (node (node (lf 2617319431) (lf 4094124085) (lf 16712130791) (lf 2617319431)) (node (lf 12282159251) (lf 5436448837) (lf 3293453) (lf 12282159251)) (node (lf 1368103) (lf 1108004270019068054) (lf 138550545711156) (lf 1368103)) (node (lf 1450033) (lf 194620404039779) (lf 1450033) (lf 1450033))) (node (node (lf 2751537159) (lf 138551150198956) (lf 2056315) (lf 2751537159)) (node (lf 14564139169) (lf 7449862223) (lf 3309867) (lf 14564139169)) (node (lf 127005875364007) (lf 8255152219) (lf 125358687682646) (lf 127005875364007)) (node (lf 12148170899) (lf 60480052543526) (lf 12148170899) (lf 12148170899))) (node (node (lf 927837190414786694) (lf 5704884293) (lf 139104127525053) (lf 927837190414786694)) (node (lf 104464343318678) (lf 1728595) (lf 3162467) (lf 104464343318678)) (node (lf 8560118009301034107016) (lf 6510321741) (lf 138553901154406) (lf 8560118009301034107016)) (node (lf 1499191) (lf 1941613) (lf 1499191) (lf 1499191)))) (node (node (node (lf 2483200005) (lf 12416622761) (lf 2056439) (lf 2483200005)) (node (lf 12147925139) (lf 126457663250566) (lf 3187075) (lf 12147925139)) (node (lf 10773132750418941878276) (lf 972894631594852500) (lf 100066832859176) (lf 10773132750418941878276)) (node (lf 4228259887) (lf 53332689952801) (lf 4228259887) (lf 4228259887))) (node (node (lf 4765048839) (lf 4094074925) (lf 2023639) (lf 4765048839)) (node (lf 1761431) (lf 7315497029) (lf 3178789) (lf 1761431)) (node (lf 30239321546759) (lf 14564384981) (lf 125356540198966) (lf 30239321546759)) (node (lf 3288670225) (lf 55531981545509) (lf 3288670225) (lf 3288670225))) (node (node (lf 9731907719) (lf 1432179320012849198) (lf 1702428837122097210) (lf 9731907719)) (node (lf 972878684649324680) (lf 16040714439) (lf 3350935) (lf 972878684649324680)) (node (lf 1035927981531652230) (lf 14832853147) (lf 138552827412566) (lf 1035927981531652230)) (node (lf 1482805) (lf 127008828350631) (lf 1482805) (lf 1482805))) (node (node (lf 7674638256168252850312) (lf 11953940565911115702276) (lf 17249034479) (lf 7674638256168252850312)) (node (lf 270353) (lf 5839151123) (lf 3211631) (lf 270353)) (node (lf 1532077) (lf 8389369941) (lf 1532077) (lf 1532077)) (node (lf 34088551858214) (lf 139104127590573) (lf 34088551858214) (lf 34088551858214)))) (node (node (node (lf 10000343173) (lf 1116994424628740264) (lf 2056419) (lf 10000343173)) (node (lf 14295408773) (lf 5369282628) (lf 3252619) (lf 14295408773)) (node (lf 125905692598437) (lf 52232641372183) (lf 136350717116456) (lf 125905692598437)) (node (lf 11879702671) (lf 53332488618016) (lf 11879702671) (lf 11879702671))) (node (node (lf 13355786375) (lf 8389107757) (lf 16577650871) (lf 13355786375)) (node (lf 118209782145171) (lf 14832738501) (lf 3326245) (lf 118209782145171)) (node (lf 10846928735012546469894) (lf 136904298930389) (lf 138550679928886) (lf 10846928735012546469894)) (node (lf 1466419) (lf 130307766132933) (lf 1466419) (lf 1466419))) (node (node (lf 11342585993) (lf 12819292335) (lf 2072701) (lf 11342585993)) (node (lf 6241624091) (lf 1712209) (lf 3195211) (lf 6241624091)) (node (lf 26391030841380) (lf 68725987057755) (lf 136354475212896) (lf 26391030841380)) (node (lf 29140413874196) (lf 9076843046387410583718) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 3025491222364862709779) (lf 125908377182341) (lf 140754267586798) (lf 3025491222364862709779)) (node (lf 1319057) (lf 14698602707) (lf 3252619) (lf 1319057)) (node (lf 4094042157) (lf 123709890928845) (lf 4094042157) (lf 4094042157)) (node (lf 7010591510958326464662) (lf 1957999) (lf 7010591510958326464662) (lf 7010591510958326464662))))) (node (node (node (node (lf 141838207991812) (lf 9076653868811560468630) (lf 1007715) (lf 141838207991812)) (node (lf 3556941843) (lf 6912925767) (lf 137455464202430) (lf 3556941843)) (node (lf 29140078370853) (lf 51132995510293) (lf 100065222246416) (lf 29140078370853)) (node (lf 12685025453) (lf 1135030266232520908) (lf 12685025453) (lf 12685025453))) (node (node (lf 13221798021) (lf 16845873339) (lf 1728691) (lf 13221798021)) (node (lf 47832446984199) (lf 1794253) (lf 3350935) (lf 47832446984199)) (node (lf 125906229436549) (lf 119311441649815) (lf 126455917625396) (lf 125906229436549)) (node (lf 12819226767) (lf 1153045214162190496) (lf 12819226767) (lf 12819226767))) (node (node (lf 13356032135) (lf 139100906021045) (lf 1153058410315055288) (lf 13356032135)) (node (lf 12416458903) (lf 6376005711) (lf 3162411) (lf 12416458903)) (node (lf 127005338443943) (lf 1794139) (lf 136353669906516) (lf 127005338443943)) (node (lf 3691405331) (lf 1062977070777794724) (lf 3691405331) (lf 3691405331))) (node (node (lf 13892722831) (lf 4161142816) (lf 68726725247036) (lf 13892722831)) (node (lf 414364153214615564) (lf 123709085556881) (lf 3277151) (lf 414364153214615564)) (node (lf 6789194545579406164104) (lf 53332555767885) (lf 138553766936676) (lf 6789194545579406164104)) (node (lf 828761849185206420) (lf 136904835899561) (lf 828761849185206420) (lf 828761849185206420)))) (node (node (node (lf 9798992004) (lf 12416639145) (lf 811059) (lf 9798992004)) (node (lf 5704425477) (lf 127008023109831) (lf 141304224751841) (lf 5704425477)) (node (lf 29140078338053) (lf 50583239688212) (lf 1179664) (lf 29140078338053)) (node (lf 15906218149) (lf 1576312102422495310) (lf 15906218149) (lf 15906218149))) (node (node (lf 4764803079) (lf 499771) (lf 16712130775) (lf 4764803079)) (node (lf 14429642899) (lf 6241787981) (lf 3211543) (lf 14429642899)) (node (lf 30239724216359) (lf 9076770979996205891734) (lf 116560447045686) (lf 30239724216359)) (node (lf 3288719401) (lf 15504023779) (lf 3288719401) (lf 3288719401))) (node (node (lf 2751537157) (lf 1564735) (lf 8389615707) (lf 2751537157)) (node (lf 828750302433935496) (lf 14027448519) (lf 3326251) (lf 828750302433935496)) (node (lf 127005875298439) (lf 6376087635) (lf 126458199326806) (lf 127005875298439)) (node (lf 12550856883) (lf 56631426072614) (lf 12550856883) (lf 12550856883))) (node (node (lf 114908697059465) (lf 6778691653) (lf 1153060609606910172) (lf 114908697059465)) (node (lf 104464343285902) (lf 5839167571) (lf 3309923) (lf 104464343285902)) (node (lf 385069) (lf 8389402717) (lf 2031736) (lf 385069)) (node (lf 34638307680295) (lf 68726792429645) (lf 34638307680295) (lf 34638307680295)))) (node (node (node (lf 4630683653) (lf 136901614280873) (lf 2023651) (lf 4630683653)) (node (lf 14295408787) (lf 5436399685) (lf 3195139) (lf 14295408787)) (node (lf 10773348923201055662084) (lf 990909030104334484) (lf 123156577386536) (lf 10773348923201055662084)) (node (lf 7449468967) (lf 53332622934096) (lf 7449468967) (lf 7449468967))) (node (node (lf 9597689991) (lf 499765) (lf 2023607) (lf 9597689991)) (node (lf 12282159239) (lf 14832771277) (lf 3195173) (lf 12282159239)) (node (lf 56628540153895) (lf 136904298930391) (lf 126456051843126) (lf 56628540153895)) (node (lf 11215841098488869093392) (lf 59930162274341) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 11342520455) (lf 12819325111) (lf 2072827) (lf 11342520455)) (node (lf 972878685320429704) (lf 13893165199) (lf 3227973) (lf 972878685320429704)) (node (lf 1384489) (lf 14698569883) (lf 125359358771296) (lf 1384489)) (node (lf 29140480991253) (lf 131407143297191) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 1204243) (lf 125908377247941) (lf 17249001711) (lf 1204243)) (node (lf 6509830161) (lf 14430150867) (lf 3260783) (lf 6509830161)) (node (lf 1532079) (lf 123709890978005) (lf 1532079) (lf 1532079)) (node (lf 34088551858198) (lf 130307497500845) (lf 34088551858198) (lf 34088551858198)))) (node (node (node (lf 11074084997) (lf 1531963) (lf 2056403) (lf 11074084997)) (node (lf 14295670933) (lf 4698177544) (lf 3260675) (lf 14295670933)) (node (lf 99517145063557) (lf 51682885648454) (lf 138549740404776) (lf 99517145063557)) (node (lf 16040468655) (lf 1153045214430691536) (lf 16040468655) (lf 16040468655))) (node (node (lf 11208351879) (lf 1024061) (lf 2039929) (lf 11208351879)) (node (lf 12282159239) (lf 15906480325) (lf 3211559) (lf 12282159239)) (node (lf 10847144907794660253702) (lf 15101272277) (lf 123159530176596) (lf 10847144907794660253702)) (node (lf 3691421747) (lf 1062977070778040516) (lf 3691421747) (lf 3691421747))) (node (node (lf 756683911430455428) (lf 1564855) (lf 68727732019293) (lf 756683911430455428)) (node (lf 4093911061) (lf 6510223439) (lf 3244363) (lf 4093911061)) (node (lf 22542538801160) (lf 6510321755) (lf 138553498501216) (lf 22542538801160)) (node (lf 32988905898004) (lf 9076870067985174806694) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 10134659219) (lf 116561924366468) (lf 1153058960071049406) (lf 10134659219)) (node (lf 1843361) (lf 14430134419) (lf 3187075) (lf 1843361)) (node (lf 7315267629) (lf 139103322218709) (lf 7315267629) (lf 7315267629)) (node (lf 9076653869361651925158) (lf 201218077605934) (lf 9076653869361651925158) (lf 9076653869361651925158))))) (node (node (node (node (lf 1106053) (lf 101717107974313) (lf 1007699) (lf 1106053)) (node (lf 5704425491) (lf 5839052807) (lf 17249050873) (lf 5704425491)) (node (lf 29139809902597) (lf 50583239802948) (lf 123154966773776) (lf 29139809902597)) (node (lf 11879686285) (lf 53332690034775) (lf 11879686285) (lf 11879686285))) (node (node (lf 1105927) (lf 12819325083) (lf 1126035161941164210) (lf 1105927)) (node (lf 1252030384766599174) (lf 1794255) (lf 3178761) (lf 1252030384766599174)) (node (lf 810742502202318980) (lf 1108004270019068102) (lf 1474612) (lf 810742502202318980)) (node (lf 16040583343) (lf 1859683) (lf 16040583343) (lf 16040583343))) (node (node (lf 7305658333200028598407) (lf 139100905971885) (lf 1121531562716496056) (lf 7305658333200028598407)) (node (lf 14564139159) (lf 7449747535) (lf 3195179) (lf 14564139159)) (node (lf 100616656707719) (lf 6376104027) (lf 138552693194836) (lf 100616656707719)) (node (lf 12282405043) (lf 1892455) (lf 12282405043) (lf 12282405043))) (node (node (lf 11745222791) (lf 4026925088) (lf 141304224653501) (lf 11745222791)) (node (lf 12819112087) (lf 123159329751244) (lf 3318163) (lf 12819112087)) (node (lf 8560118005452542083208) (lf 68725987057749) (lf 1884262) (lf 8560118005452542083208)) (node (lf 846776247694688404) (lf 128108541542568) (lf 846776247694688404) (lf 846776247694688404)))) (node (node (node (lf 2483101701) (lf 136901614297257) (lf 679987) (lf 2483101701)) (node (lf 5704687637) (lf 127008023044231) (lf 141304157634784) (lf 5704687637)) (node (lf 55528894341157) (lf 990910679573217476) (lf 138548129792016) (lf 55528894341157)) (node (lf 15906349229) (lf 1843297) (lf 15906349229) (lf 15906349229))) (node (node (lf 2617434119) (lf 4094124085) (lf 16712130743) (lf 2617434119)) (node (lf 1237127) (lf 7315529805) (lf 3277079) (lf 1237127)) (node (lf 25841275035655) (lf 1108004270018969750) (lf 117659958689846) (lf 25841275035655)) (node (lf 3288703017) (lf 1876069) (lf 3288703017) (lf 3288703017))) (node (node (lf 2751602697) (lf 4228341815) (lf 8389615675) (lf 2751602697)) (node (lf 972865490509791368) (lf 16040730831) (lf 3244337) (lf 972865490509791368)) (node (lf 819750800968704134) (lf 8255168603) (lf 1753174) (lf 819750800968704134)) (node (lf 12282388627) (lf 60480052314150) (lf 12282388627) (lf 12282388627))) (node (node (lf 6493974569610265067656) (lf 5704818693) (lf 1153060609606910140) (lf 6493974569610265067656)) (node (lf 104463940632718) (lf 6107603027) (lf 3342691) (lf 104463940632718)) (node (lf 163831125229612) (lf 68725718556749) (lf 2064508) (lf 163831125229612)) (node (lf 30239992635415) (lf 1639370194458083372) (lf 30239992635415) (lf 30239992635415)))) (node (node (node (lf 4630814725) (lf 16711622837) (lf 2023635) (lf 4630814725)) (node (lf 117110136283283) (lf 4765294601) (lf 3219847) (lf 117110136283283)) (node (lf 10773348927599370608644) (lf 990910679573102740) (lf 125355600674856) (lf 10773348927599370608644)) (node (lf 11879702695) (lf 53332622934048) (lf 11879702695) (lf 11879702695))) (node (node (lf 10134560903) (lf 8389107765) (lf 16577781975) (lf 10134560903)) (node (lf 14429905047) (lf 15906513101) (lf 3227941) (lf 14429905047)) (node (lf 56628540203047) (lf 15101272279) (lf 1490998) (lf 56628540203047)) (node (lf 97318524493969) (lf 59380406698052) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 9731907717) (lf 12819325111) (lf 2056411) (lf 9731907717)) (node (lf 972878685320413320) (lf 16040714383) (lf 3211591) (lf 972878685320413320)) (node (lf 26940786663461) (lf 1810525) (lf 126458870415456) (lf 26940786663461)) (node (lf 32988906012708) (lf 9076870068535266394310) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 1543675923) (lf 117111747289221) (lf 17248936127) (lf 1543675923)) (node (lf 794657) (lf 14698586323) (lf 3285391) (lf 794657)) (node (lf 12483674284) (lf 139103322218715) (lf 12483674284) (lf 12483674284)) (node (lf 30239925518358) (lf 130307430383788) (lf 30239925518358) (lf 30239925518358)))) (node (node (node (lf 13221568645) (lf 8254890043) (lf 2056371) (lf 13221568645)) (node (lf 117110136283269) (lf 5369282568) (lf 3293443) (lf 117110136283269)) (node (lf 125906229469349) (lf 51682885648406) (lf 100067638165556) (lf 125906229469349)) (node (lf 12819226791) (lf 1013430876934635680) (lf 12819226791) (lf 12819226791))) (node (node (lf 13355835527) (lf 4094074925) (lf 141303956054201) (lf 13355835527)) (node (lf 14429642887) (lf 15906611405) (lf 3227943) (lf 14429642887)) (node (lf 10847144912193109417990) (lf 16711885013) (lf 125358553464916) (lf 10847144912193109417990)) (node (lf 3959857203) (lf 1062977070778040484) (lf 3959857203) (lf 3959857203))) (node (node (lf 9887797121270329483268) (lf 1564847) (lf 68727664902236) (lf 9887797121270329483268)) (node (lf 6241394709) (lf 6510223437) (lf 3293515) (lf 6241394709)) (node (lf 26391030841352) (lf 68725718605909) (lf 126459138850916) (lf 26391030841352)) (node (lf 103915996881045) (lf 136904835916005) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 14161207443) (lf 125358017388676) (lf 140754267586750) (lf 14161207443)) (node (lf 15100813457) (lf 981902380739747986) (lf 3219847) (lf 15100813457)) (node (lf 4094009381) (lf 139103322218701) (lf 4094009381) (lf 4094009381)) (node (lf 9076653869361651925142) (lf 16040911055) (lf 9076653869361651925142) (lf 9076653869361651925142))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80a2b9c2850639 0x7fa0fdc1fb0832 0xbb418f4203838e 0x117c20383068aeb) (w 0x15de219832688bf 0x15e61e6840d03ed 0xf622bdc1a900d5 0x11ea2bec4190846)) (q (w 0xc7a2bfc417083a 0x10741884581881e 0x6f40fa458388da 0x161e17683088b0b) (w 0x2cc2c4c4330655 0x163604c800c8b17 0x2bc006458f8126 0x105c19745918152))) (q (q (w 0x27418843298652 0x164e176831c865f 0x11c22cac4ff09b5 0x85c28d459788aa) (w 0x3f4067451b8426 0x115412384708b33 0x121c220459b8912 0x167e12e81fa8b3b)) (q (w 0x168621a825d03fd 0x146c28882190a51 0x168e22a846e8a37 0x29a2cbc4890b2d) (w 0x4640bb44ad895a 0x169e0de81da8b4b 0x12c2129c1bf04a5 0x2742a144a18942)))) (q (q (q (w 0x139c26f44b18a4e 0x16a60b782a10996 0x13360b784a50999 0x7ea2d5c43503fd) (w 0x10341dc45ad828e 0x1444106851e8b5f 0x84c10485128b63 0x60c0bb45b18b62)) (q (w 0x83410c85388307 0x16d60a081fa8b67 0x110a12bc25702ed 0x8022dbc429090e) (w 0x5ba2dcc417084a 0x10a422244cb8996 0x16f607e83a48b77 0x7622dfc3530741))) (q (q (w 0x107424245c1837a 0x85c28f45c38b16 0x4240eb45c58422 0x172615e83f88b8f) (w 0x13ca2e5c40f03b1 0x56a2e6c2a10b2a 0x9a414d45cf8206 0x174e22a847a8ba3)) (q (w 0x13242eac4fb0931 0x6341fc45d7800a 0x5aa2ecc3bd0782 0x176e1fc8189031a) (w 0xc522eec24702ed 0x7940f4842508d2 0x177612285dc88d3 0xa8400285d509b9))))) (q (q (q (q (w 0x125424b84ac8bab 0x107c2424497800a 0x177e2d281e4895b 0x75a2f0c27b0bb1) (w 0x71c0f245e3837a 0x179e0de81f28bcb 0x1722251c4a50945 0xefc0b583c10312)) (q (w 0x5da0c4c215023e 0x7940f182550316 0x109a10ac1c70406 0x7340bb4255839a) (w 0x17260478308894b 0x11640bb45e986d2 0x17b613683068bd7 0x126624d84990009))) (q (q (w 0x7fa24dc26d0a45 0x32291c14b094a 0x175c0b745ef8396 0x17c615e827c8baf) (w 0xe6a2f2c20b0bc9 0x13240b745f385c2 0x17d620283b68993 0x17ba26ec4dd0541)) (q (w 0x17be0f481e3023a 0x177e20f82250bbd 0xc1c2fbc40708c5 0x17ee243856e8bf3) (w 0x80a2fec18b03c5 0xfcc1df45ff8416 0x124c24880048c03 0x124e1b483088923)))) (q (q (q (w 0x1212301c369072d 0x9a4183460584ba 0x182622a847c8c0f 0xc42305c1bd03ed) (w 0x7da306c08306ae 0xf02307c321081e 0x12b40f1461184f6 0x185620484628c27)) (q (w 0x73c213461783b2 0xda42c3461985f2 0x111a30ec08f0c37 0x17ec221461f8672) (w 0x188610883d10856 0x174a311c33f088d 0x67c0764625890e 0x32c063814f0342))) (q (q (w 0x17ec22184410432 0x18841e880450856 0x90c04781d8818f 0xdb407b83968197) (w 0x189e10c86228c43 0x99a314c2f50655 0x1654271462b8366 0x321c6c38d0542)) (q (w 0x18742a7459580b2 0x18be2f9850c8c5b 0xc72318c3850621 0x2843074633880e) (w 0x18d631185428c1f 0xa8c07680c90c61 0x115c2a1860f0522 0x6840cf8485083a)))))) (q (q (q (q (q (w 0x4ac10c843f029e 0xf5402282810856 0x31c316845b071e 0xf44215863503d6) (w 0x12b42d041a18c5a 0x188c29680b104ba 0x10fe1ea83d10856 0x68421f82110a6d)) (q (w 0x170a0d0c54f0c5a 0x84410c814f033e 0x10fe0228339088e 0xf541e8842b0342) (w 0x170e10b84468343 0xf541e8842b087d 0x183e10b8526887f 0x684293462d8342))) (q (q (w 0x18c60c5824a8343 0x7940b581cb0b29 0x5c40ba824a8b2b 0xf44316863482eb) (w 0x67c30946358856 0x17bc0f181c7029e 0x109c22584628bdf 0x184e1b3862305fe)) (q (w 0x2413e85d90251 0x51425681e50c26 0x188c1e98171033e 0x17bc31a8229054e) (w 0x163c21f82910546 0xf5422d862d0342 0x31c215804507a2 0x148c03f82fe818f)))) (q (q (q (w 0x5dc1128223084e 0x10ac0e385e50316 0x6142ca407f87a6 0x121411181770316) (w 0x31c03f814f0bbe 0x163c14882a70bde 0x10fc31686230342 0xf541e880450856)) (q (w 0x53c10c844280ff 0x1fc1e880450856 0x62e05881fe818f 0x10ac0d0c2110885) (w 0x120a112c07f07a2 0x1fc11280c7033e 0x53a03fc3d50856 0x67c22182110432))) (q (q (w 0x1102063c0450906 0x10ac06342258856 0xefa063c3d507a2 0xd042e143d3857a) (w 0x148e1348316887f 0x31c245807f0ab1 0x32e0de80ca818f 0x161a0c5c2110315)) (q (w 0x1656047858f86e6 0x177e190840b0791 0xc22031c06300e5 0xcec22245ef86e6) (w 0xf7c1d683da8c27 0x2ec006462d8856 0x72409481e08177 0x114100463582e6))))) (q (q (q (q (w 0x102c1e646378086 0x18ee09a83ce8c73 0x18f6176849b0615 0x6e06a801b01a1) (w 0x111a31fc09b0621 0x18c2320c42b07be 0x18c60f281e30446 0xc82321c6390641)) (q (w 0x6640c14645850a 0x191e04185ee8307 0xc4a01dc03b07b5 0x108c0f04649813a) (w 0x193621181e48c97 0x12327c2f50c91 0x53410044a38946 0x95e12d82568ca3))) (q (q (w 0x7f2329c12503c9 0x115412d847d0346 0x67c1004655886a 0x7920cfc1c70406) (w 0x6cc28645fd8bfa 0x196612b82028caf 0x196e14283a90799 0x196210ac19f0429)) (q (w 0xdf41884659886a 0x197e04785ee8cbb 0x14ea00fc01f0625 0x2c42d04661847a) (w 0x96423f4663838e 0x120a332c5eb02ee 0x1592240c4810826 0xb5c2bd448384da)))) (q (q (q (w 0x17fe21785fe8af7 0x193a331c2090cc5 0x10bc0c5464f8666 0x94e0de82528317) (w 0x1224fc49f0009 0x12740024495892a 0x1276262816e800b 0xa820b7c4c702dd)) (q (w 0x136c15044c589b2 0x136626f82a0898f 0xeaa150c4e10541 0x13b41d544db89de) (w 0xeae27583aa89bf 0x114a270c50108a5 0x13f424e44538a06 0x131627e84c4893b))) (q (q (w 0x12d21d5c4fd0755 0x13fc24a44b589fe 0x5be27f816e892b 0x12da263c4ff098d) (w 0x13ec25f44b789f6 0x135627d84d4897f 0x12275c4f709e9 0x139c255400589ee)) (q (w 0x127e273849e8957 0x12ea26cc4e709b1 0x134c26144bb89a6 0x6261f281888987) (w 0x134e23283eb0785 0xc5c18983570842 0x4242d781d68843 0x7040df85d689cf))))))) (q (q (q (q (q (q (w 0x17f400e812889db 0x8d4133401d83ca 0x2d4055800c89df 0x13de21c83da89eb) (w 0x63c23844fb8292 0xaf420e84fd87ee 0xdf42c18311062e 0x17f412581e289ff)) (q (w 0x16aa22cc41f08b2 0xa14292450184ae 0xbcc14384988a07 0x7922d7c31f0646) (w 0x11b2333c1c7023a 0xbe400644fd89fa 0x840f04669865e 0xee231ac6350392))) (q (q (w 0x20c20581e90206 0x11fa186c30d060e 0x18d40f1466b88aa 0x7140fa46358392) (w 0x19be1ac83068cdb 0xfda338c4330cd5 0x1840764673857e 0x19de09a83cc8ceb)) (q (w 0xc4215fc2bf08e1 0x4cc0fb4679813e 0x19f61ab83088cf7 0x8c6118844f08c5) (w 0x3233fc4330909 0x2ea05cc0b9017e 0x97433540bb8186 0x64c0c881f88187)))) (q (q (q (w 0x5ee0bd84648d03 0xf22341c0310799 0x1a0a342c2c90596 0x9340f94683805e) (w 0x1a261f5846c8d0f 0xec622e83b10821 0x5ea22ec5f508c1 0x123c23f417b82fa)) (q (w 0x306060820482fb 0x132a2fac44d08c5 0xcaa345c1ad035e 0x9fa05dc43b0176) (w 0x1a3618883130576 0xa72347c009012e 0x4bc0af469184d2 0x19be177866e825f))) (q (q (w 0x1a4e17a83310621 0xe6234ac4870b45 0x8a42fc469785c2 0x8f41334699861a) (w 0xf5c0d1814e8d37 0x25c189414f87b6 0xc4e0d38402812f 0x1a52338c6710ba6)) (q (w 0xbf400642bf857e 0xa6c16483988d3b 0x4dc0f9469f85ba 0x4e40fb413784a2) (w 0xb1c16183c88d43 0x1a8e27983fc858f 0xf2a089c1810225 0x112c202848507f6))))) (q (q (q (q (w 0x31c1ec46a588c6 0x180a063c42907ae 0x694035460381ee 0x1112035c0eb01d2) (w 0x122c2dd41a5891a 0x1a9e1be83168b77 0x194234cc26d0d31 0x9b414e46518872)) (q (w 0xcdc059832a8d53 0xe601c803a8d57 0xeda01dc3410b75 0x2dc19546ad87d6) (w 0x1ac602b80d68d5f 0x14c07d80af01a9 0x34401b80d68d67 0x1ad62bd8484806f))) (q (q (w 0x4a60f285fd0251 0x15ca35ac41f0d69 0x10ac22146398c72 0xf5c03f83d88d6f) (w 0x1ae6176857280ff 0x1aee1ef83ad0779 0x54235ec14d0c59 0xeb403f46bf8082)) (q (w 0x110a360c42b07be 0x19aa361c42b07be 0x9b41dc46c58852 0x1b260ce84808d8f) (w 0xd6e1ad8387072d 0x5ee11d817b04cd 0x8ee1a3834d0611 0x92a1a6c3ad084d)))) (q (q (q (w 0x3f41d046cb831e 0x12040d480ec8d9b 0xcbe19e832e8d9f 0x1b46109811f03d1) (w 0x1b4e17a83330b15 0x23c36ac23503b1 0x3b236cc1bd0daf 0xcb236dc3a505a2)) (q (w 0x8d4131432d886e 0x115412f847e8dbb 0x10b4198832a8dbf 0x1b8e1c086928dc3) (w 0x1b9607d805b0199 0x1972362c4870d89 0x8dc131465d8676 0x8961ef82248dcf))) (q (q (w 0xcaa374c37b062d 0xcc4375c3270086 0x1102376c42d05ea 0x160c35384170776) (w 0x11ec189847e8883 0x20c21043138852 0x160e0eb81d90206 0x1b52353c08303b1)) (q (w 0xd4c18846d5837a 0x1074375435386aa 0x3cc13346eb8826 0xb44036806a8ddf) (w 0xd607480cf006a 0x111a035c2170889 0x8dc232406d87c6 0x1bce11b81d68de3)))))) (q (q (q (q (q (w 0xf8c19c8219088d 0x3dc13146f5885a 0x1be614983268def 0xcaa37dc367060d) (w 0x84422342fb85f6 0x81612e82048dfb 0x1112302c4350c09 0xd5c34446ff890e)) (q (w 0xccc3144689876e 0x802314c0b70876 0x2740f247018292 0x1c1607e80d08e07) (w 0x1c1e21782110c45 0x792384c1bb03b1 0x812385c11f0126 0xa3c34e4205886a))) (q (q (w 0x10de21b83290656 0x7dc12780770bad 0x7820f9c1f3026e 0xf5a2ebc11f0392) (w 0x10e412a469d8862 0xf340ca813a84ab 0xeb427d413b8792 0x22404884a28e1b)) (q (w 0x1c461b385f88e1f 0x5da113c22701b1 0x11c4236818f0446 0x13b627681d88e27) (w 0xe5238ac22701d1 0x5c24b4295852a 0x7640ee81bd0382 0xcdc1944305860a)))) (q (q (q (w 0xf843864717816e 0x29433d81148e1b 0x132c264849f096e 0x1c660c084648cf7) (w 0x6a60d482d70805 0xb5e120871903ad 0x2940fb80330641 0x1c6e17686448e33)) (q (w 0x1a6238ec18502c9 0x10940f2471f86e6 0x1c8e159829a8e43 0x187a392c3fb0901) (w 0x110a30fc217085a 0xea393c4290916 0x10643814729842e 0xdb41cd472b8c46))) (q (q (w 0x17341fe472d85c2 0xb4e16982908b9b 0x15406643d987b2 0x83c223472f816a) (w 0x10a42214731885e 0x68621781a08e67 0x1bf2291c0830a45 0x6dc03146fd885e)) (q (w 0x6de17a86e080c7 0x199a370c4290dfd 0x10ac03f4667840e 0x1bfe215834c80ff) (w 0x1caa385c2130e15 0x834397472b842e 0x116622a84588e5f 0x19c215fc455057d))))) (q (q (q (q (w 0x10c40be46718866 0x1c2e0e5870a82fb 0xafa347c2f90d1d 0xd9415042bf890e) (w 0x4440ed435986b2 0x1cde17685ec8e6b 0x110a39cc4890ba5 0x7da39dc42f041e)) (q (w 0x10d4061473d826a 0x1cfe14283c88187 0x198c29d47418752 0x51c0b347438a56) (w 0x138c1c5474580aa 0x3640774747898e 0x28c0e281f681df 0x164c162829e838b))) (q (q (w 0x5e408b45938506 0x1ac604c86b08e93 0x11ce23a8473084d 0xca223ac4010909) (w 0xaa2022c041008a 0x30a172c2e505c6 0xfcc236474b8912 0xab41cb474d89fa)) (q (w 0xccc2a8474f8732 0xcfc2a14551867e 0x127c260813c8ea3 0x1d562be82008ea7) (w 0x1d5e08a849f0971 0x98c133824f0d15 0xb74141829a8eb3 0x2041aa80d88eb7)))) (q (q (q (w 0x76400987568103 0x43c0eb40d983ae 0xe241c384dc86ab 0x14040a084a48ebb) (w 0x23c30b44a583f6 0x824329475f86e6 0x95c24247618132 0x1c0621c87008ec7)) (q (w 0x35a3b2c10902c1 0x179a3b3c0d500fa 0x4d40af4769826a 0x7f435f81fe8ed7) (w 0x1db604d80d68d7f 0x3ba3b7c0a3063d 0x1dc60058043007e 0x2c020803d01dd))) (q (q (w 0x16e62dc832a807b 0x1dce10680b103f5 0x8cc266477584ba 0x10ec35544cd8456) (w 0x18e614286388eef 0xa2614480a50c85 0xca2321c4b70991 0x10640f047798166)) (q (w 0x1dee044849683c3 0x1cfa3bec09d03c5 0xc1a39fc5730816 0x6c21b477f85da) (w 0xa4a00dc0fd0166 0x9b4185403f807e 0x1a661b386988f03 0x44e1dc8113076d)))))))) (q (q (q (q (q (q (q (w 0x12f21b2c3650735 0x93413143b782de 0xede1db813c8f07 0x13ba3c2c17903ad) (w 0x3dc1cd47878366 0x1e2e1b385ec8f13 0xa223c6c0a50931 0x55c0eb41398272)) (q (w 0x55e0de82610bce 0x1bda144c0490d21 0x103c2f44691847a 0x37413046f78dae) (w 0x29425140dd84ca 0xf2e1fe83ca8f1f 0x1e023c8c34b0821 0xd7c2fa479385da))) (q (q (w 0x5840c8813e8beb 0xcc0ae479582ba 0x14ec0e382048f2f 0x57c0b6813e840b) (w 0x4fe3ca8749022e 0x125424f84bd0972 0x5743a4815e82db 0x14ac3a585208e93)) (q (w 0x43c0ee47958a3e 0x97c304410f8466 0x4fa304c4310802 0x131426e84b3097e) (w 0x10440f78748898b 0x12cc261813e8f33 0x13121d5c3ab09b6 0x1e41d584110696)))) (q (q (q (w 0xd2c3cc407982da 0x127c15084db0972 0xa1403c80a30946 0xac41768283052e) (w 0x128405340798062 0x15d413780788757 0x175203cc2ed063a 0xc2a250c26f0506)) (q (w 0x1e4c176830900f2 0x130e331853680f3 0x2341b083710ba9 0x1756104853a898b) (w 0x125a1d5c3ab0d15 0xc740188077011a 0x1d623ccc57505da 0x23424f80e101be))) (q (q (w 0xbb418e803100ee 0x1e6603c87990aea 0x5b23bdc0910ef5 0x125a0b6c01504da) (w 0xc43bd479b8062 0x1e7e3a585548f3b 0x41c24b47a18a66 0xeac0b047a38062)) (q (w 0x76c0df879b0022 0xc7418580310f46 0x15621d5c57505da 0x70436b479b8912) (w 0x13721d5c0790756 0x5b21afc36f06be 0xeaa0b6c285052e 0x15d4176831d0f3a))))) (q (q (q (q (w 0x1b5e262830686df 0x1e76176828302da 0x1e723d1c077092d 0xc7401883ab00ee) (w 0xdbe1b7857505da 0xac425084df0f21 0x169c184830b0212 0xeae14282ed037a)) (q (w 0x1e760ad812d0991 0x114a3d2c13503e5 0xf0a10fc34b043e 0x41c2d3434b88d6) (w 0x127c1d541078122 0x28c052808f020e 0x8ac345879c8f4f 0x1e760de81d70466))) (q (q (w 0xd2a0acc1590bcd 0xa5c36b434b875a 0x13142f646d782c2 0x1d240f882608f53) (w 0x5fc2628307052e 0x127c25c86d7022e 0x1a2c22884a08daf 0x9ac3a481ef0822)) (q (w 0x12e43cc8307052e 0x127c14284df0dae 0xc743d380790506 0xdbc2ba80a3014a) (w 0xa0c3d4445185da 0x1e405180a505da 0x15d4176831d0f4e 0x1e4046845106de)))) (q (q (q (w 0xdbc2ba831d0f4e 0xa54183407985da 0x10d412b866a852b 0x1154236853707e6) (w 0xd5c1b7c7a10f36 0x17a417683090ade 0xa414f445185da 0x9ac14384a08daf)) (q (w 0x114604784508f33 0x1e86084823503b9 0x5723cbc02d0f2d 0x23c3d0415d8052) (w 0xc84017815c8f43 0x1e84228415d8f2e 0x1ee051807a88a3 0x104416583cf09bd))) (q (q (w 0x13841d582a1025a 0x1424f84a30cf6 0x41c11780db00f6 0x6f40ec823b0e32) (w 0xbb4184830b0562 0xc82096c5a7020a 0x56414f43ab8146 0x114c16482c5049e)) (q (w 0x10441a784e90716 0x1e7408287a509b6 0x22424c849f0e1e 0xbb40de8719025a) (w 0x5662288079020e 0xd64270c26b060d 0x12643ae870f0712 0x1c64083812d0112)))))) (q (q (q (q (q (w 0x1e40ac82ed037a 0x12643ce412d88a2 0x4242d38089093e 0x6f40838719025a) (w 0x4ba083c2ed08a2 0x13642d4804b0d16 0x13c40d6849c825b 0xa401783ef02be)) (q (w 0xacc09682c90642 0xbb411885f508ca 0xb2405383208053 0x1c3c00282a1095e) (w 0x16044809105da 0x29e143804b0539 0x41e176865f020d 0xc843228297027d))) (q (q (w 0x4be05a800c825b 0x41c1ab836f0e85 0xc8209fc2ed0612 0x56616482c50dae) (w 0x12c3a4802f0641 0x56426c84b9050e 0x186c09f436f8002 0x17f427a8658827f)) (q (w 0x14ec2ea81c70ca6 0x4b21f7c52b0aca 0x4b603b84b90982 0xbb424b816d0641) (w 0x30c29b416d802a 0x30e04183ef0f36 0xdbc26c812d02d9 0x4b6176801504d6)))) (q (q (q (w 0x30a228c0870989 0x4b2061c13f020e 0xc1a096c3870712 0x30c176812d06d2) (w 0x30e0838079027e 0x4b621884010e71 0x115423885670bba 0x18ec09fc79b0ab2)) (q (w 0x1d1c24bc2c90596 0x12be051866c893b 0xd5c11d849d0a4d 0xbb4184830b0562) (w 0xb43a4449d8ade 0x125405281330642 0xfcc093402d896a 0x12e60838526896b))) (q (q (w 0x159a260c645027d 0x158408181e70696 0x6ec0e1868b02c2 0x128c24f84db0822) (w 0x21c00a82690106 0xbb432282870982 0x5861a7831b052e 0xfec20686870901)) (q (w 0xa5e09a863b079a 0xf0c1e283ad07d1 0x40c0f3846b0ac2 0x70c0f7868b02b6) (w 0x136c09f84110376 0x20c21e8489052e 0x1dc24f84a304d2 0x1e6c14b41e7802a))))) (q (q (q (q (w 0x1a2c2e783c2852f 0xeb40e181ef07e2 0x4fc2ab84110706 0x79c2aa829709b6) (w 0x127c25182690602 0xbb419080a500ee 0xd141a78161002a 0x9ac3a3416180f2)) (q (w 0xaa20b0c07902c2 0x33a0e1c37f06ee 0x70c1a1850701f6 0x2842c98049009e) (w 0xb0416484970642 0xc64180843d02c2 0x30c24e808305da 0x58625c8079020e))) (q (q (w 0x7e420682510795 0x13ac09f813503ee 0xb2418d838b09ca 0xb209fc34706ae) (w 0xd1c1c584e3011a 0xc1c09f832100ee 0xa6a0f3c49d05da 0xc1c09f81e7058a)) (q (w 0x41c06182ed02c2 0x98a061c4b900f2 0x15ba06fc0e101be 0xaac1cd40c38186) (w 0x5425180f70542 0x45e0c08116827f 0xa20b0c0a90019 0x3dc11e813f02f6)))) (q (q (q (w 0x1e41c38389010e 0xa617686fb06ce 0x1194159836f02d9 0xdcc11e83070bea) (w 0x41c03c82ed010e 0x3740f8815a82db 0xc84259868b022e 0x1c641648491093e)) (q (w 0x119427184090716 0x8f401685f508c6 0x21c04683730462 0xa4083807905da) (w 0x944265402982da 0xa6014858e805b 0xaac043836f027d 0xda41cd8309060e))) (q (q (w 0xe2408382ed01ee 0xa40618079070e 0x1e639b802982aa 0x1e2046c2ed0f15) (w 0x114418540c386e6 0x41e1b4807881bb 0x13f2061c0c30add 0x11b407e83a3056e)) (q (w 0x156408bc4550912 0x1e41ab83af020e 0x1c62014c0290186 0x30e3878079837a) (w 0x134a083c2d701b1 0x47c0f4864d0452 0x5b612e84a482b7 0x107c23f41e78162))))))) (q (q (q (q (q (q (w 0x10d4058825d0b42 0x1b9435a80ec83df 0x1cbc058825d0b42 0x97c0bb41f9886a) (w 0x11c408c8672852f 0x115436881e90b46 0x1a438a80ec856f 0xbb40614069815e)) (q (w 0x126405286808187 0xc6e12884af04ca 0xd0e118817b0995 0x147428983458636) (w 0x4ee341813a8697 0xb5c25b83b50229 0xacc204875d03ae 0x144411b846508c6))) (q (q (w 0x64c131434f8a3a 0x8dc1b7c34304ce 0x14aa1c5c51f0a76 0xe2c061831b0686) (w 0x161c1768307002a 0x52435285248187 0x9742cf823d0256 0xc6e21a852b0162)) (q (w 0xa8426c80c30dee 0xe2415583930eba 0x161c00a834f070e 0xd0e01482ed060e) (w 0xe2e28f86f10a75 0x1d7426c80f70695 0xd2e00a83870712 0x8241a582ab0f11)))) (q (q (q (w 0xaae17683070426 0xc1c00a83450add 0x14dc07b858705da 0xe1c1c4875d09b2) (w 0x14ec0ad8532868b 0xc1c135834482b7 0x1e221a2c66305da 0xaaa1a1c3450686)) (q (w 0x30a155c5870052 0x1d7415084d901ee 0x9ac15583870712 0x30e1a182ed060e) (w 0xd141a7820d0685 0x161c18380150186 0x56a061c02905da 0x1442c9415b84da))) (q (q (w 0x127c253836f01e6 0xaae052823d0922 0x20c014815b0a25 0xbb418382690b0e) (w 0xc8403b82aa82b7 0xc1c00a80290592 0x17d2155c58705da 0xaae1558747047a)) (q (w 0x1b2a0adc0c302b6 0x7941e183438392 0x120c08f86d10c9a 0x20c014815b0a3a) (w 0x161c176830704d2 0xacc11e846482b7 0x13821a2c2ed060e 0x16c20adc15b05da))))) (q (q (q (q (w 0x74c06180290556 0xbb4183826b02b6 0xa4109851c8697 0x14d20adc34b02b6) (w 0xb2c1e283c907c2 0xed43a385330592 0x102420281d70206 0x8dc1f584630bea)) (q (w 0xa4289851f0716 0x56c18382690186 0xed406c42cb85da 0x1bc411b82d703ae) (w 0xc240448079037a 0xb2a1a5c2ed060e 0xaae1a280c30556 0x75c06c817904c1))) (q (q (w 0x8ac11984ca8597 0xaac047852a868b 0x56e176815b0612 0x5643a342ab8cc6) (w 0x8dc15985f5000a 0x7ac28880058de2 0x161c17683070556 0x56601480c302b6)) (q (w 0x56410682ab0635 0x161c183800502b6 0x56c0f580c305da 0xaac2e4852a800b) (w 0xc82002c2ed000a 0x4fc061c0a5050e 0x161c1838537010e 0x4fe1768389070e)))) (q (q (q (w 0x7942ee84190dbd 0x56e08f86d102b3 0x1204155c1a901d9 0x19940bb843104b2) (w 0xd3e12f86ce8637 0x177418d83f308dd 0x122422a80fd069e 0xe2e014851886df)) (q (w 0x56c32684670785 0xe8e109811f0da2 0x10c41e2c6450abd 0x97c1a7847f0142) (w 0x122415b85dd01fa 0x84c22a83a30aaa 0x9a404182ed0716 0x4fc39b8309060e))) (q (q (w 0x16331800505da 0x4fe218825f08e9 0x149a18dc34f0635 0xbb4184808f000a) (w 0x17721c5c369000b 0x166c18d43cb869e 0xc84050856f0912 0x1d1c164855901fa)) (q (w 0xd5c176837306e2 0xb261c58005068e 0x149a1b8c3730009 0x2d42d642c98592) (w 0x100c15380ee879b 0x73c204c1a901df 0x12140b881730292 0x9740f3859f0b42)))))) (q (q (q (q (q (w 0x83421a84550162 0xa428a846b8a62 0x1b641b8838b0aba 0x20c38443718592) (w 0x7e605881f90b42 0x144a1c5c0fd06e1 0x11be014851d0e96 0x11bc29b820d03f1)) (q (w 0x141b9838b046a 0x4520fcc3710592 0x114c25984110766 0x8fc03d84a30922) (w 0xc2c00b822f01b6 0x23c1b985a703b2 0xb240fc8079037a 0x141a3802905da))) (q (q (w 0xecc10f8410800b 0x76c0ec87350946 0xa5418e40798616 0x19c023407b85da) (w 0xda403d40678286 0x1134250407b800a 0x8f423284630566 0xc4184830700ee)) (q (w 0x36e2ba82ed063a 0x164284870b0019 0x36a0fcc05500b6 0xf841e040db86e6) (w 0x17b41b78516843f 0x12242b7422f8a3a 0x193410f856a847f 0x9a4241811f050a)))) (q (q (q (w 0x3f41e582b6843f 0x87c14ac2130912 0xc74041822f0426 0x15d40508309060e) (w 0x36c01482ed0ab2 0xc72117c00500f6 0xfcc1e183ad0a06 0xc1c134849b0236)) (q (w 0x14ac014851105da 0xd3c28184310cca 0x15d4050831d01fa 0x8bc290852b0912) (w 0x1403d80db05da 0x67c3898202845f 0x10d422a84890142 0xa4289851d0aea))) (q (q (w 0xace0a3800c8407 0x4ac0a4865b0ad5 0xa5429d83ef040a 0x15d405083570406) (w 0x1ec06d822f0ab2 0xade01485b1000a 0x81629d82b30409 0x66c02382810639)) (q (w 0x3402a814302ca 0x8142cb81df0bba 0x28415b80930132 0xbb42d882030aea) (w 0x8bc2ac83570052 0x11e002807b01b6 0x12242cd80fd0635 0xa0c228419b8a3a))))) (q (q (q (q (w 0x84c176821f0616 0xa41ab80a10336 0xac41b084a08407 0xbb410180830616) (w 0x177402a80668407 0x24c04c80a1001a 0x66c1018597052a 0x28c052831d0502)) (q (w 0x156402385750142 0x1ec06d802905da 0x11e1178357000a 0xbb4141879901b9) (w 0x11c3ca406786c2 0x11e002807b01b6 0x28c05280670639 0xbb41178575008e))) (q (q (w 0x7043cc4047800a 0x17d417681d90616 0xd2c141835e80cf 0x1dc04884990ef6) (w 0xc4014823700ce 0x36c235855c81b7 0xa428a82ed063a 0x14023807b0aea)) (q (w 0x36e119835480f7 0x1ee02386d900f5 0x15aa06ec2290b2d 0xc1a0cdc4830e1a) (w 0xbb4141879906be 0x19c04480910932 0x19e01882370bea 0x11ba048c08f008d)))) (q (q (q (w 0x15d4176831d00ce 0x80e023807b000a 0xc120cdc19b0a75 0xa140cd835701ba) (w 0xc2c18480310502 0xc74033820305da 0x24403d80050aea 0x1d5a03dc04705da)) (q (w 0x76403c80170466 0x1ec0de80a30b4e 0x19c04883090616 0x11c2ba831d0062) (w 0x16002802905da 0x5e2ee82570b69 0xa602a80af0199 0x592018c2ad0535))) (q (q (w 0x75a023c5dd0332 0x5fc08a40678302 0x1c1203cc1db03b2 0xf641ed407b8162) (w 0x1c9a057c3e30123 0x15ec07740dd87ca 0x52420f81cf090a 0x16ac2da81730dca)) (q (w 0x79c1e680b10ee6 0x198c294842f04ba 0x5a077c0050106 0x17bc2b881e30bfa) (w 0xbb433381c709ea 0x1c740f04017800a 0x77c023417f8232 0x8040bf8256808f))))))))) (q (q (q (q (q (q (q (q (w 0x3402a83cd028e 0x71c05880990126 0x13d200bc0ef002e 0x16320a3c5e5023a) (w 0x2d400b814700fa 0x78c2ee8630828f 0x264159820082ff 0x10bc0cf817f0126)) (q (w 0x5c0a381c70bfe 0x14ac1b38308802f 0x37439d8521090e 0x14a4176863d07ca) (w 0x5e00b80ef000a 0x14a206ec3e30d6d 0x1400b820f040e 0x3be07c85f2802f))) (q (q (w 0x1e4a0a3c3730e6d 0xd5c08b417f8106 0x15c400283af0ab6 0x161a08bc737000a) (w 0xda439b41818106 0x66e1b485ec8333 0x45e0a38199022d 0x1640d1819d02c9)) (q (w 0xa412f800d090a 0x5ac1f08152833f 0x92c02c818502ca 0x10640e4800d033e) (w 0x47c0f284590052 0xa607e81810e16 0x63c1e182690bf1 0x79432681c90496)))) (q (q (q (w 0x54e114845b023e 0xa62b1845b0051 0x158c01481810da1 0xa6002855b06e6) (w 0x191c08f815303d1 0x5c01482ed06ce 0x5e00281170ac6 0x1b22014c48902b5)) (q (w 0x17740a18165008e 0x11e244811f0b2e 0x11c0a1c3570b0d 0x20c04c800d00aa) (w 0x158c38585710052 0x181c1d14029800a 0xbb41b4818106d2 0x15c42b180290ab6))) (q (q (w 0x18040bb4029800a 0x45c00b8028808f 0x175c3258046802f 0x59c0b581970bba) (w 0x11e0ac81e88053 0x3208bc03b002d 0x15720a9c05900aa 0xbb408b81470336)) (q (w 0x7941a183be822f 0x47c1f286d10c9a 0x163a0acc561028f 0x5c08b81590106) (w 0x10fc20a818882b3 0x124c2ae415b87ca 0x54c0a3808302b6 0x45c0ac85650e16))))) (q (q (q (q (w 0x69208bc01705da 0x1ab423641478682 0xd5c2f64159890e 0x155c13683a902b2) (w 0x6640f2841f05da 0x10640a383e302b3 0x154057415b83ca 0x56c0ac814502ce)) (q (w 0x7942ee8419028e 0x5fc18c81e90c9a 0xfdc34a41458ac2 0x97c3624147857e) (w 0x51408c81470bba 0xa208cc117002e 0xf943858153023e 0x5e08b80170232))) (q (q (w 0x17c2014c42b00d9 0x8e1e083bf0046 0x78c0f481c90b49 0x5e00b852680db) (w 0x146a08bc689060d 0x5e002801702aa 0x1ce208cc27d0bb1 0x5da0a2c3ff0862)) (q (w 0xec2ac41478392 0x5661bf82a882a7 0x104418581d50771 0x5240d484ac82b7) (w 0x3f43b980ed03fe 0x5ae21a825d0162 0x5fe07681a90909 0x5a0b5c20d02d5)))) (q (q (q (w 0x1429c80cb8196 0x5ae002857102d6 0x5aa057c149015d 0x9b4388416b8916) (w 0x6260b5848e8303 0x5c0c0c2370301 0xc841438106831f 0x14cc0de86170112)) (q (w 0x2841b38155031e 0x65e1768017046e 0x6660b580b10ab2 0x1c040fd84770af9) (w 0x3bc284419b8292 0x63c30b80830dca 0xd9c10c8017046e 0x6240b581990ab2))) (q (q (w 0x67e31b800c8333 0x17ea0d2c3e30335 0xd620ccc1890332 0x30c185870f0eb6) (w 0x5c29d82ed04da 0x176a061c2ed0bda 0xefc00682bd00b2 0x1d1421181cf0782)) (q (w 0xf940b6811b0b42 0x6240cc80b1041e 0x5ac065853082db 0x3bc28540cb82da) (w 0x1c6c052810682db 0x185c04481bd02aa 0x5b41b38017046e 0x8dc30b80830dca)))))) (q (q (q (q (q (w 0x5a044c367002e 0x1572065c0cb0c3a 0x32c00b816b0c3a 0x32c10681ee8197) (w 0x5c32f8570820f 0x2ba0b5c00505da 0xea057c0bd085e 0x62a0b6c16b0432)) (q (w 0x63c2ac418984ba 0xf9410c87328317 0x110a0ccc555031f 0x75621481a987ca) (w 0x65a0c7c18f0a65 0x86421480890352 0x6640c7816b0196 0x226065816b0316))) (q (q (w 0x5ac044821901b9 0x226083816d0196 0x41c0b680c30ab9 0x7542b240c38112) (w 0x5ac06582190186 0x3e434b40898112 0x12242f4855a8187 0x14044801705da)) (q (w 0x124425980788197 0x1c342b4407984de 0x41e19086450502 0x1e4c0b5c08f002d) (w 0xb6127802c82db 0x14e400282ed020d 0x140b68563000a 0x7ba083c0170db2)))) (q (q (q (w 0x62e00285390b66 0x28c0b580790615 0x41c0c581bd014a 0x32c00b815505da) (w 0xfcc2d1407982da 0x22424380788197 0x5ae1a083a4820f 0xea40ad844b022d)) (q (w 0x155a08bc2ed04da 0x37610c803b01ba 0x86401d81a90aa9 0x187406e81170852) (w 0x5c0448079020e 0xe0c1538312802f 0xf7c22a82bf08e2 0x11f41fd863a80f3))) (q (q (w 0x53a044c28508aa 0x68c0fd40dd85a6 0x17740658664820f 0xf02065c66b04be) (w 0x1d5208bc3bd096a 0x96414b414f8872 0x10bc108844482b7 0x62e00380dc82db)) (q (w 0x1e7a0c7c1bf0b51 0x14ca0cbc2ed0f02 0xbb43c081970db2 0x68436c8530832f) (w 0x65c112834107be 0x1c4a0cbc61d011e 0x69c15182a70706 0xc0431286c50626))))) (q (q (q (q (w 0x9220ccc42908aa 0x11542cb874d0446 0x1b1418982a30286 0x65c04784550332) (w 0x65e13e81168287 0x50e29384870285 0x97405882ab0c09 0x68608281d68333)) (q (w 0x14e20d1c5c10a71 0x18742ad874b0db2 0x57a0d4c1430a52 0x71c3b0404b8096) (w 0x75610683cc82bf 0x16e20edc4350ec5 0x8340f341df8876 0x69610781a483c3))) (q (q (w 0x9fa034c00b00d1 0xaf422483bb0c7e 0x11b419d8417061e 0x1234309841306fa) (w 0x7be121875e83cf 0x1a200dc3370035 0x4b43894069854e 0x1e042b0412d8cd6)) (q (w 0x85c2db420385da 0x80e0a1820307be 0x121c32a825d0d7d 0x50c0e3842f0416) (w 0x32c29942058406 0xec29883690e6e 0x121c21481d30b8a 0x1e412f85dc840f)))) (q (q (q (w 0x22410b85b707ce 0x121c2148301071e 0x1ca42aa40798ace 0x81c3c980790196) (w 0x145a03cc4870852 0x121c03c87930196 0x50c10182050852 0x22616683d680f3)) (q (w 0x11b203cc01700f1 0x1e42b641438576 0x80e058821480f3 0x7a2102c2450c69) (w 0x17740bb85a3031a 0x110c10283e70c12 0x85c04184870852 0x121c21480ca831b))) (q (q (w 0x1e60d48079031a 0x15b2065c057019d 0x74069407980f2 0x6a6214859c831b) (w 0x1b203cc01700f1 0x1403c406d8bba 0x105421181fe80f3 0x13b2102c0b1041a)) (q (w 0x43e08781dd0222 0xc5a103c2e3073d 0x19407640218042 0x43e1a2810e843f) (w 0x88e11682390995 0x115421884890259 0x7740bc8266825b 0xcc191422f8466))))))) (q (q (q (q (q (q (w 0xaa2019c0a503ee 0x9ec006423384ea 0x424082867a848b 0xf8c0d2873a820b) (w 0x4160de8104834b 0x1c2124c2f30edd 0x148c0ee407180c2 0xa212bc10909ce)) (q (w 0x6f42e340298432 0x97e058859e84b3 0x109a13fc0950019 0xcfc0b6428385ee) (w 0xdf4220865c82db 0x57424f42958676 0x6fc0e080150d16 0x171c27381dd081e))) (q (q (w 0xb7c26340158212 0x8d400a84ee82bb 0x13400c401581ee 0x1d6200cc10b04e2) (w 0xdac1cd404d8446 0x6b4132410b85be 0x412026c04d04a2 0x1e3a082c0850116)) (q (w 0x160401941c18492 0xce12484a30382 0xcc07080e30031 0x130c07b83970eb2) (w 0xa8426c80150a4e 0x3dc3a7839706ba 0x3dc1cc851905ba 0x38626185268033)))) (q (q (q (w 0xe6c1b584d9009a 0xb7c26c40e381ee 0x5407b80e1009a 0xe2428c801501c6) (w 0xe6200ac019070e 0x6bc133401985ba 0x542b040e38472 0xf2409883fc802b)) (q (w 0x15cc14286390816 0x9ec013800c8263 0x22c18a85af0f46 0x10440ec82eb0106) (w 0x6b434582530442 0x8d4277861904c6 0x10c402680e10a6e 0x4c42b384df075a))) (q (q (w 0x136426e84d109f2 0x541d784550a32 0xb741cb835d0216 0x4ec19140278732) (w 0x4c62b982850816 0x20c30c82450629 0x7641d680610102 0x6fc0cc80ed01d6)) (q (w 0x195c34580fb043a 0x13bc12e80b1086a 0x1340708537046a 0x5422a851909b2) (w 0x9c1c383890216 0x97405880ec802b 0x19407d804d0a6e 0x1464154850d09b2))))) (q (q (q (q (w 0xe5c17082dd070e 0xd5c1bc83810736 0xe5a00ac10b002a 0x52013c38706ba) (w 0x82410a401581ee 0x4ee04d827e8103 0xb743a780330541 0xce1cb835d0732)) (q (w 0xce019808b0da9 0x1b20d7c0fb00c5 0x1b629384b10426 0x16c07d80630066) (w 0x5403c82e10a1a 0x1dd2019c39905b6 0x12fc09885670292 0xb7429b802709ba))) (q (q (w 0xe643a7801502aa 0x1e32019c0f70066 0xb413140638146 0x4c6085823509b2) (w 0x7dc128824f076d 0x36c09841c18b0a 0x15840de83870712 0x65435141dd8066)) (q (w 0x6563a0865b098e 0x1b409f85670216 0xe1c0ee845500f2 0x158400a80330712) (w 0x8d43c2813083bb 0x9ca098c1bd09de 0x87614f829b0022 0xcc1c383890261)))) (q (q (q (w 0x11a414285d08067 0x84c09f80470ace 0x149c258806d023e 0x774019845500f2) (w 0x7e40d74131802a 0xb84293806d0a1a 0xebc019813105b6 0xce00a807903ba)) (q (w 0xfec0a487410acd 0x158412e86050ee6 0x115401980150a6e 0x87426a875c80db) (w 0xf0c30c82448263 0x46c1f981d5040a 0x14dc0f0825d086a 0x54019806d08aa))) (q (q (w 0xbcc1d5401581ee 0x4402884a9092a 0xa1409c829b053e 0x5600a85588023) (w 0x5419e837d0d99 0x1a8200ac0150912 0xb4264849f00c6 0x7c41e74033849e)) (q (w 0x15c0b040518bbe 0x1acc09d80d701a2 0x8ac0eb406d81f6 0x1d4c25e811102de) (w 0x7d405280db027a 0x4460de85e7095e 0x15f40fd84770d6d 0x4f619c86fc8237)))))) (q (q (q (q (q (w 0x1b8209fc1090d8d 0x3e4315416f8672 0x6be2e5830881f3 0x75624c836309b9) (w 0xc720eec48b0ab1 0x78616382c50816 0x1b320fcc4890ce1 0x3cc3c3420586ee)) (q (w 0x88616682a8843b 0x88e1ff828d0d39 0x89a0d0c2410341 0x1e429642278b7e) (w 0xf7c1e0422b8a5e 0x4fc20587808473 0x9163428572827f 0xc2124c2370bc5))) (q (q (w 0xd5c23240318562 0x9d41fc4253862e 0x9a41da825284e3 0x9fe2fb830884a7) (w 0xc4a14bc2b50741 0xdd41d0429f88ae 0x9fe1b9827e8557 0xc82156c0fd00d1)) (q (w 0x115c14142b3880e 0x81624482048507 0x171a15bc0530019 0xa5427f42bb8c2a) (w 0x4d430542958676 0x860128020857b 0x13da012c1b10059 0xbe404b41b1875a)))) (q (q (q (w 0x3d607a872c812f 0x8e215fc23d0ddd 0x16ec2ae4239875a 0xb1e1c7833f0dc2) (w 0xb2615182a70709 0x1ba2169c36d0f11 0xa9c14f42dd84ea 0xa9e05c8436853f)) (q (w 0xbea182c43b0d5d 0x15fc2bb43098166 0xc22187c2cf059a 0xf22184c42d0672) (w 0xbac20583270502 0x1c60298070862b 0x7a147c28f0659 0x1f4006401f8136))) (q (q (w 0xa3a03ec6ed036e 0x69c2e940bf817e 0x69e22a847f0e26 0xcc431f807d0d25) (w 0x86428e407d85ea 0x78616181e0836f 0xa0e1ff82830551 0x82405ac0b50ca1)) (q (w 0x57c006428f838e 0x2ac10a428f851e 0xc6e14784390412 0xa3e18d8093051d) (w 0x153a119c2330779 0xc6e2a1856f0b2a 0x8441ef811b0c6d 0x46e021814d0872))))) (q (q (q (q (w 0xafa0a6c1cd0305 0xabc2d441838366 0x99c13184650326 0x1c8a118c17b0462) (w 0x10ec06042af855e 0xa5624682948183 0x118a05ec0bd0ce9 0xd9215fc44d068e)) (q (w 0x542a0432185be 0x1bac37c432380f2 0xcb620e84130546 0x28405882bd0a75) (w 0x115c15a82a8857b 0x10a42de847f0742 0x3f41a0824d0db6 0x1da41ee856a8663))) (q (q (w 0xaa40db82cf059a 0x10a420d84570076 0xd411a86a6859b 0x11ec16782a90b7e) (w 0x16f41d082b5059a 0x3f41a081bd0852 0xd619885e70256 0x172095c06b0a4d)) (q (w 0x3a406782270012 0xb8c36d82ad0276 0xe8415a82a905a2 0x8641a080fd0556) (w 0xc24154405d858e 0xe840b582b5061e 0x3a607e83350916 0x147416380170a8d)))) (q (q (q (w 0x6de0db80e90aa6 0xc2a113c7650ac9 0x10a41a0812b011e 0xab613682ed0916) (w 0x4ac0db82bd0069 0xd61a084290916 0x15941a082250ad6 0x16f2156c48b055a)) (q (w 0x151a02ec34100ba 0x14ea02ec05d055a 0x154c01d8211055a 0x13c11342ad81d2) (w 0x15ac28782250366 0x16f4155803505ca 0x5b4309853b018a 0x4ac0db82ad0a8e))) (q (q (w 0x14ea01ac3410852 0xd401d821100ba 0xd624580e90aa6 0x15e202ec41f0b41) (w 0x24c00640c5826a 0xce09b803281d3 0xcba095c45708fd 0x67a0b6c2f706ea)) (q (w 0x67e0e380990126 0xcdc05682fd0b11 0x78416f85cc815b 0x78613b8316836f) (w 0x5de0bb85eb04a9 0xe6a05ec1010179 0xb5401f42278462 0xae403482e6807f)))))))) (q (q (q (q (q (q (q (w 0x184029807300de 0x1be12185c080d3 0x151a095c4310255 0x105c040423186d2) (w 0x34402d821a8103 0xdec0f04255819e 0x9de22c852683c3 0xab60e382090e05)) (q (w 0x150a074c0e90251 0xad600a812980f2 0x15ba15cc43305f5 0x142a042bd856a) (w 0xc8c2a642c78a9a 0x8e413883be859b 0x9c609383df075a 0x1c42076c04301d9))) (q (q (w 0xf7c37e42d1846e 0x46e08d86bc85ab 0x2ac361847703fd 0xeb403f842b0422) (w 0x46c00681cf07be 0x2be05781a480ff 0xbfa08dc33905a9 0x1aec1fa8177067e)) (q (w 0xa441ed814b04f2 0xf7c21580070546 0x2408d82a5075a 0x150a004c2d500fe) (w 0x1784134856f05a2 0xa3c29380090bb2 0x2603f83df075a 0x241ef82110b6d)))) (q (q (q (w 0x9e415440098a6e 0x46e08d853680ff 0x152201ac0350ab9 0xd0438385430b2a) (w 0xa3c29383df006a 0x14dc004811b05aa 0x150c03c85488297 0xb540a583410e0e)) (q (w 0x14dc00483df0236 0x13ec19280ae8013 0x66c23b81fd0846 0x1cc40a4820f0856) (w 0x53a057c3e30e76 0x83c0a480af0162 0x5c29740af87c6 0x10ac31383390a5a))) (q (q (w 0xa601480af07c6 0x2be12b83570575 0x2d407480990405 0x2d60e3820b0856) (w 0x15ba074c1890a6d 0x171a084c1090de6 0x15bc07481bb046e 0x149c28c8561056a)) (q (w 0x240148537016a 0xa605b83288013 0x4f401483d103bd 0x153c29b8339016e) (w 0x2629b82110012 0x342014c237015d 0x189c2a140b582c2 0x5e1f1842b002e))))) (q (q (q (q (w 0x127a074c1910221 0x36c01680a50026 0x7dc0e281d703b2 0x153a016c1bd0bce) (w 0x5aa00bc6f5002e 0x1202052c341052e 0x294154411187fe 0x122c095811101fa)) (q (w 0x18b2052c559049a 0x63201ec771007a 0x44621284370132 0x10ac2468159034d) (w 0x46e1a08205028a 0xd4095c23702ad 0x156400480a50236 0x54a052c0170a32))) (q (q (w 0x2960528527042e 0x18fc04a80bf0019 0x74208dc2f50d26 0x3ec038414b82e6) (w 0xf7c06e86c080e3 0x240f5842b075a 0x1c42b080a5002e 0x6740c381b880e3)) (q (w 0x37401c806100e6 0x10ac1d683df0d82 0x29400b800903d6 0x186038856101f6) (w 0x1cac138814b0505 0x7ac215823904fa 0xf7c1d680170012 0x1c600580a50d82)))) (q (q (q (w 0x2409182490a4d 0x188c08c40738206 0x1c40398127042e 0xeb422d80170856) (w 0x51c239407187be 0x1b0c31182ff0802 0x5c2158127042e 0x29436083df075a)) (q (w 0x11e401e4073854a 0x74411982ff0dfe 0x1cc0b983f50246 0xf7c1d6800903d6) (w 0xa8c00580a50d82 0xf4c11c400b854a 0x10ac06e80710016 0xeb400b800903d6))) (q (q (w 0x62c05286c107be 0x10ac1d683df0d82 0x29400b800903d6 0x10ac06e80c68017) (w 0x142201ec00903d6 0x294030800b01ea 0xb6c16980a48017 0x195c34d400b8016)) (q (w 0x150a030c0f101f6 0x2a4212800d003e 0x35c0688037003a 0x761d7852700c2) (w 0x7400fc1bd0211 0x2c22d80170012 0x1acc35880b4803b 0x23400e403781f6)))))) (q (q (q (q (q (w 0x76005854f014a 0x7419f808d0a85 0x14642a7800b014a 0x20c30d401d802e) (w 0x18400f84b080c3 0x5c004801d0a32 0x153c005845b014a 0x2412c800a803b)) (q (w 0x149c11b80170a32 0x197a004c01d042e 0x1b4c2c5854305d6 0x2e00483390a4e) (w 0x85c32081110b15 0x240598339002e 0x17ec11240098016 0x2e00483390ac2))) (q (q (w 0xf7c00481a90add 0x45c1f88142803b 0x121c2db8217032e 0xf42b7800708aa) (w 0xeb41ef801d067e 0x14fa003c009002e 0x15942a58079002a 0x1e004800b000e)) (q (w 0x15ba005c28d0ef1 0x121c0d3401d8012 0x3e401b850c803f 0xf4114830c807b) (w 0xda43d08527042e 0x29428c854304da 0xaa201ec007002e 0x46c37183790016)))) (q (q (q (w 0x4ea005c01d007a 0xa9a01ec2f5017e 0x150c09f85270132 0x1c00b8519007a) (w 0x72003c00b0106 0x2e003854f0252 0x2c00bc0150a9d 0x1d42003c01d000e)) (q (w 0x24003856f00f2 0x1e00383390a9e 0x19e404f80210e41 0x2e1ff85d28013) (w 0x760a281c30259 0x86120806708c1 0x137201ec007053d 0x1c6424c80d907da))) (q (q (w 0x101c22680850116 0xb5c23185c108ca 0x18ca030c1bd0486 0x90c03084630586) (w 0x1ae245806a80cf 0x32a00cc3890031 0x72c293407181f6 0x8bc0c781d880e7)) (q (w 0x27e13182670326 0x782052c3ed08c9 0x149a04dc33d0136 0x78c29340b583ca) (w 0x27604e8526817f 0x149a063c1e90a4d 0x26429340938126 0x32e10985268133))))) (q (q (q (q (w 0x149a06cc11d0a4d 0x71c29340dd8412 0x3e60e4852681eb 0x149a084c11f0a4d) (w 0x49429341118246 0x4660e9821a822f 0x149a08dc2470a4d 0x170c293411d842a)) (q (w 0x48e3318526823f 0x149a092c6490a4d 0x19a429341278c9e 0x4b634785268253) (w 0x149a09fc15f0a4d 0x11c29341438d32 0x51630f8526808f 0x149a0a3c77d0a4d))) (q (q (w 0x5b42934097812e 0x53e39085268297 0x149a0acc19f0a4d 0xab4293415f8e3e) (w 0x206040852682c3 0x149a0b6c1d304a9 0x242934037806e 0x1ae03585268013)) (q (w 0xe52030c36d00c1 0xdb4030838900ce 0x19e03c856e80c3 0x1e618280b70101) (w 0x1ba040c59101a1 0x1cc05f41738106 0x5de218834c817f 0x113418f83ed0e8d)))) (q (q (q (w 0x7e214801e830f 0x62e2448433034d 0xc9c1ce832d0441 0xbc2c2418d883a) (w 0x8d40d7402f8bce 0xa2c354418f811e 0x135c0898001001e 0xbbc15084c70976)) (q (w 0x222000c40b0d8e 0xad42a7400f859e 0xc03b81c08113 0xbcc3224003837a) (w 0x6d2019c03303e2 0x1a203bc4cf01e6 0x1834231406981f6 0x6461b682308227))) (q (q (w 0x64e29680050a5d 0x14620cbc0fb043d 0x1cc05a41098212 0x24c05f419b8126) (w 0xc841c68396817f 0x15602a8518833b 0x1462089c1130b81 0xc0c1d8416782ce)) (q (w 0x3a607485e6833f 0x8aa0d2c27b0841 0xf20d4c52f002a 0x10c4005403d8916) (w 0x3fe07f82068017 0xc4a035c34100d5 0x3740ac41af800e 0x5f6003817c82b3))))))) (q (q (q (q (q (q (w 0x632048c4310121 0x86428c418d8826 0x6e61f28518836b 0x14620ddc3e10a31) (w 0x16428c405b80b6 0x36606c851880b3 0x14620e0c20d0a31 0x52428c41418282)) (q (w 0x48609085188293 0x14620b1c1630a31 0x59428c40cb8196 0x5a60b4851882cb) (w 0xfa20a8c15502a1 0x5541f341c582aa 0x4660aa8118838f 0xce40aac1b5088d))) (q (q (w 0xafc11341c9885a 0x1c5a0e5c39b058a 0x10e40be848507aa 0x1d9c09780d482fb) (w 0x456009811483a3 0x6e412d804502a1 0x84409e82010b56 0x1162148007016e)) (q (w 0x19fa09ec1b90391 0x19dc1fd840d0d0e 0x5520a8c1350c76 0x18420aac1b90852) (w 0x6e60dd83ad0242 0x742093c27b024d 0x36406341c98eda 0x5340b440d98132)))) (q (q (q (w 0xb2a0a6c1fb0402 0x984257813701d2 0x9440de8157005e 0x58c0cd800c805f) (w 0xca074c05500b2 0x5340b3403383da 0x13c0d9876a829b 0x1e60ac8078809f)) (q (w 0x10cc00581c3034d 0x15402c800c8017 0x55e37b854280b3 0x24e05580930239) (w 0x18ba055c1570ab1 0x5fc07d811d86d2 0x4720abc0b30866 0x36405f800d00d2))) (q (q (w 0x56c132811b0356 0x11540658157049a 0x9fa034c56f01ee 0x33405fc083047a) (w 0x1434059805b01f6 0x32c034836701de 0x2ac2a180050a9e 0xd243c8405b8ab2)) (q (w 0x93c06f810e80d3 0x36c03485a909b2 0x93436e4069837a 0x109406a85ab01e2) (w 0x14ec3bb81c1016e 0x2ae0568059066e 0x12240fc830f0b79 0x2ae19b80ab015b))))) (q (q (q (q (w 0x2ac0c9874b0add 0xcdc05640ab80b6 0x2ae36c80aa815b 0x1760cc80b100b9) (w 0x15ba055c1ef0155 0x2242b740ad815a 0x1aaa044c05b015a 0x15840418109029e)) (q (w 0x32c11e815f04fe 0x10cc02d80890156 0x17202dc0050a9e 0x16c2a1405d81fa) (w 0x934392805080b7 0x10cc03c87168113 0x9e07b802680f3 0x2ae36c86f70a61))) (q (q (w 0x153a056c6d90325 0x70412f40cd800a 0x16c05580d58292 0xae403f83c08157) (w 0x2e244800a80ff 0xa9c09080b300fd 0x6ec11180ab066e 0x17e203fc05b075a)) (q (w 0x92411b845d033e 0x2c136856f00de 0x1fc29b8561037a 0x1fe05680ab00b6) (w 0xcdc05b81c103bd 0x2ac03f805b0292 0x10c0e0814c80ff 0x6ec0d880910072)))) (q (q (q (w 0xe60a48431075a 0x10e002807f0a9d 0x1fe06b80a900b1 0xefc0118467018d) (w 0x117a048c3ad0212 0xefc1e083eb04d2 0x11a054c3ad0212 0x6ec08480910046)) (q (w 0x1a7c0004023875a 0xda407b810b060e 0xc641e3856104da 0x10c2b780cb0046) (w 0x2a2000c55900b6 0x50c2b040238376 0x10c02d80230196 0x62ac800106ce))) (q (q (w 0x332011c0670a9d 0x32c00d40018002 0x153c000804300b6 0x76a000c543000a) (w 0x10e0b8825b020e 0x542023c6f70ab1 0xcac194841d0502 0x23c33e40918866)) (q (w 0x1ce41fd81a7062a 0x23e19b84330912 0x23c054c1ef0add 0x2a2047c567008e) (w 0x23c0c980470e96 0x5f4060408f8db2 0x6e08c801a8153 0x1074212825d0151)))))) (q (q (q (q (q (w 0x10f4005801b0eee 0x3340008047011e 0x190a00dc0e10017 0x12c1168749035a) (w 0x17c24f80e50266 0x17b41378299010e 0xbbc337823b06a2 0x38c1708321033a)) (q (w 0xda41cd8603058a 0x2c07b804d0956 0x400d85590632 0x6c19b80788037) (w 0x2cc04840478016 0x1362b383370097 0x60c28680b300e1 0x15bc19b82a70132))) (q (q (w 0x14dc005804d003a 0x334000801b008e 0x6f40d040018a86 0x6e36980008017) (w 0x8f4310836d0395 0xfc0768292803b 0x7607b801c807f 0x167a015c02b0539)) (q (w 0xd5c00f40478292 0x17e18c8550809b 0xbd411a80bb0345 0x17c31f83110106) (w 0xd5c1b4854505ea 0x1512026c04d00bf 0x6ec1df40798da6 0x6441ab807c810f)))) (q (q (q (w 0xc12026c04d00be 0x11619c8045084a 0xe74187818d035d 0xcd4003848b007a) (w 0xf4369853c807b 0xdcc00f8034807b 0x1341ab803d06ae 0x15c41b98078803f)) (q (w 0x13400f855b0316 0x25402c401f86ae 0x7c0c78544807b 0x6042b0401f8da6) (w 0x4f4369856f0a86 0x15640da83390dc2 0x7c0da803b003e 0xca40cb803e809b))) (q (q (w 0x12c2b3403f81f6 0x1140e386fc8097 0x12a022c339000e 0x11429b8339000e) (w 0x21a00fc04d003e 0x10243024045875a 0x7fc0e781cd083e 0x5040a4843504ba)) (q (w 0x12e05881c10b3e 0x8dc373802504cd 0xdb411a80a509b2 0x1322012c389070e) (w 0xf40e4404d80c6 0xcf40e080fd00f6 0x2c4023805c807b 0x1e0c36240478382))))) (q (q (q (q (w 0x156407b856d046a 0x17e00f854e80bb 0x1b42b080250a19 0xcfc07b81b502aa) (w 0x93c045804c804b 0x179c2e0800b04a2 0xc6c01281350e7a 0x159c2b782430c42)) (q (w 0x17402f801f037a 0x2e29b856d000e 0x73c24280430811 0x974058841f039a) (w 0x1c00582110312 0x2e2ac856d0852 0x79c14a80c90741 0xb940b5402586fa))) (q (q (w 0x10e07e833b0556 0x19c24680250a85 0x15b41a0838f006a 0x10c0c1850c804b) (w 0x7741c78153036a 0x116c2b6838f0636 0x2c00f854f004a 0x7e1c881308017)) (q (w 0x961c383890329 0x14ba01ac2cd0ad5 0x6a429d40438036 0x101c12281d4809b) (w 0x840868031080a 0x4e42f180a305ae 0xc61208285037a 0x1b9c130849900ed)))) (q (q (q (w 0x4c0f98033095e 0x4e409b806f0492 0x82019c237037a 0xa140de80310566) (w 0x178c08a85c08043 0x17600d854e8063 0x2a02fc01b0015 0x11c29b406d80ba)) (q (w 0x1d4c143802a808f 0x20c001801304a6 0x1bc017802d0bc6 0x15842b780db046e) (w 0xcf400a8047037a 0x2c03685590002 0xae04186d48007 0xc6400180390a6d))) (q (q (w 0x3c174402d80da 0x16441ab839f02da 0x9d4041846501fa 0x1141e0806f07d6) (w 0x10c411b82490206 0xeb40dd843d0ade 0x2c19e81b9002a 0xc01683190072)) (w 0x2c000806d0ab2 0x1f 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1736825),(1,1026876796576374824),(2,8120885333),(3,2040039),(4,8117540287062052216884),(5,983093),(7,1040387595458486312),(8,3800421136335905292304),(10,16980287575),(11,16980295893),(12,53332153065504),(13,1761401),(14,1024097),(15,247617327813501966341865308230),(16,4612149937021454295085),(17,14362312789),(18,3800484196079222054988),(19,6510305367),(20,7969952775289411379241),(21,9999671349),(23,391846156621488175),(24,88255274450928889432997928),(25,37782732284079753585328168),(26,126458199507046),(27,972878684515082292),(29,16711950520),(30,123709353812008),(31,8486475169636157669521),(33,100063679004726),(37,1499176),(38,117659959001142),(39,56628540153873),(40,4058747614811174461495),(42,9195020328),(44,9799016488),(45,126458065264680),(46,991318),(47,1761333),(48,4612122915423690072104),(49,1787976884513071108),(51,8322211925),(52,2048766034326921987771991417274374),(53,136905708281908),(54,704565),(55,68723168157716),(56,972859992817410181),(57,12013690932),(63,7969822190145027342376),(64,972878685320413316),(68,9445196884334363533367),(70,563005485268787285),(73,1107986675685023796),(75,972894630654926900),(77,123709353992325),(78,14295408692),(79,27203708975711215706963988),(83,47833319546887),(87,65289853135170858488602665),(90,828760198978109492),(92,14429642884),(94,1013414382045110407),(95,10000244821),(97,6510329873),(98,463909248217456662),(99,846777896022474804),(101,12415565864),(106,15503646760),(108,846777893941313576),(110,12416639028),(113,3020234784),(116,1049439877441421352),(119,6510313489),(122,12282388532),(124,12550823988),(127,1013430876934627473),(130,215419098289421144135301373973),(132,125905154768936),(133,6510190624),(136,125905692565556),(137,534854480019374285745644036149),(139,125905155432500),(140,1116994424627699753),(143,1121531562716495924),(145,1499188),(146,972894631594852404),(147,1031442526463107124),(148,8117540287058696765492),(149,562984041973194793),(150,1026939476591665204),(151,100615448576132),(155,56628540227631),(156,56630687752199),(157,14295408774),(159,125906363392052),(162,136904768675892),(163,959370087072415796),(165,123709756710964),(167,950360687451996212),(169,16711614560),(174,1769967985911013454),(176,117110270623796),(178,6789194543930004275240),(182,614083548195143307569361199157),(183,139104932782264),(185,81922005327925),(186,16912982191),(187,1126026915805282482),(189,68725651120160),(193,8388943889),(195,2535605766653078265735964422422550),(200,138552692973661),(205,101166076813364),(210,567041827846015002991177736252),(218,16711622696),(219,33551491960483791483052078),(226,136355080093737),(227,128108541542441),(270,3557105681),(271,932349587208978577),(287,17248821372),(292,68723168157732),(315,138001058529332),(324,13221568582),(336,224306412503116),(343,7315497030),(347,80274080735364),(350,1015895),(355,1035945576267456614),(356,138553499295951),(366,8449622214436684669076),(370,123709689569425),(425,986407079945396372),(429,563003285842878496),(482,8486529149602854748182),(593,224851335888900),(603,3252517),(614,224854221955118),(618,3252549),(622,217709342736460),(631,3557163040),(640,828762948696899734),(680,119311306784854),(697,56631157776466),(705,567041827846159105529970335794),(708,118761685926038),(712,1237124),(716,1013428673481703560),(724,3320765255823988736044),(731,139104932921528),(739,454896551270432809),(748,9298203974172413624516),(753,32989040255012),(758,55531511914578),(763,68725651431484),(775,16711622708),(785,1121531562716471480),(788,14430150839),(802,56630687973398),(816,138550679412790),(827,463924642386993193),(829,16617114660564635238629881849370001412),(838,8412688192243149996164),(840,8389402686),(857,118759605018759),(860,56631157776469),(880,139104932790456),(923,55531511930965),(927,60480052510807),(931,432397797070323788),(942,1783478785128718412),(959,50583374045252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2752600,get4 s2752600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2752600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x3c2ac803d058d 0xb6005806d0632 0x113c079817b0cf5 0xbe4188811306ae) (w 0x5b402c850b00ea 0x9ec07e8591019e 0x1bc2c180130106 0x14d40de8249005e)) (q (w 0x8dc00183af005a 0xb1c19e8035087a 0x156418c800b001e 0x354021400380da) (w 0x74026400f8016 0xf1c001800f0632 0x1842b7400f81aa 0x541e38003001e))) (q (q (w 0x3e005800100da 0x178c13381790061 0x1d7415084b7099a 0x4dc1c982df004a) (w 0x4e1c38389037a 0xac400f83a900d1 0x4c008829b01de 0x6f409b81390712)) (q (w 0x6dc0084013850a 0x15cc39f80c305e2 0x18401a81370026 0x460de8301001e) (w 0x4e00180210065 0x284079816d0a1d 0x7ac21e81f504c6 0x22200fc00b037a)))) (q (q (q (w 0x3f411a801f047e 0x54009802b050a 0x442ac833d0006 0xf429b400380da) (w 0x46001801d0ab2 0xc008804b0099 0x6c005800f00b6 0x3e10e80038016)) (q (w 0x2c2b7801500b9 0x202009c01d0023 0x152c2c180fd04f6 0x17c0b982370052) (w 0x6e0de833d0006 0x94412781050bc5 0xc095823700de 0xc21e81190036))) (q (q (w 0x4c2ac800b0022 0x35c02b85908037 0x404359813b02da 0xcf400d800f0a0a) (w 0x10f408c80130ab2 0x2c000800b0006 0x171c13980a68027 0x22c04281bf0946)) (q (w 0x137404f85a909aa 0x38c00c81ad0542 0x8d407b84ef0216 0x15640018005004e) (w 0xaa2002c00b00da 0x2f409d82dd06a6 0x2c412e821f01d6 0x4c007850d0202))))) (q (q (q (q (w 0x1419e80af0ac2 0x400180110486 0x2e42c440038016 0xc19982f5024e) (w 0x1400b856e800b 0x59402080d2800b 0x9ec0c2800d00aa 0x66c09280f90496)) (q (w 0xcf4063814f016a 0x1422d809d0196 0x1562005c0030212 0x14005800f803a) (w 0x4600e80048017 0x2842ec8289019d 0x3f433b80c5074e 0x4e1e38285038a))) (q (q (w 0x113418e82af0e8d 0x17dc23184650502 0x3fc032835705b2 0x8f40c1850d05ca) (w 0xaa41ff82c1000a 0x52c04e833d05ba 0x4c2b380030ab2 0x27419e82dd08b6)) (q (w 0x1740088559000a 0xe6a008c0030016 0x1441fe84f302ba 0x15b2009c28506b6) (w 0x58429b40118022 0x10a00bc0030212 0x66008854f0c52 0x14d2007c00f0009)))) (q (q (q (w 0x112c14e828502ee 0x1cc04b846304d2 0x4a4006835705f2 0x14024805300ae) (w 0x45c0d2400d8006 0x40400680cf0b22 0xcf433081830a0a 0x1422d809d001e)) (q (w 0xc00c8011002e 0x1404049812e800b 0x4fc06e8111086a 0xc006c0f502c2) (w 0x14e2002c005001f 0xc0028011001a 0x360018144800b 0x183c00180370a19))) (q (q (w 0x14001804f013a 0x1400385670016 0x3c29b8005067e 0x2e00180ca800b) (w 0x14007c0010ad9 0x5e00280008023 0xd9c35c83890025 0x142a1401380ce)) (q (w 0x15bc307816e8033 0x4400c80670a9e 0x94400940198006 0xfa009c0f70d22) (w 0xce4348824d0166 0x3bc28680130a9e 0x14dc2a185670322 0x1c002801908b6)))))) (q (q (q (q (q (w 0xc08f40058022 0x4e00181228023 0x4b200cc00304ed 0xc0a3401b8006) (w 0x86001809c803f 0x1aa012c0030295 0xc30740278006 0x2600180088053)) (q (w 0x362015c00301d1 0x10a401340038006 0x15b40148152804f 0x160098005002e) (w 0x5e00381c70019 0x342014c4250d19 0x3f419e802100fe 0xcf40108598805b))) (q (q (w 0xb6005802c805f 0x2c00f80030051 0xb40004003800a 0x542b7801d0ab2) (w 0x62b6800100ba 0x2e010833f01a5 0x5600081b50a86 0x2424282c90805)) (q (w 0x1644073801902ea 0xc37080d70042 0x10a40038021067e 0x2c00081b50076) (w 0x34a001c001036a 0x5bc19c856f017e 0x5400081b50a9e 0x1d7403186448013)))) (q (q (q (w 0x15cc3bf826f04d6 0xd9c17685330abe 0xd9c2f6800500ce 0x242ac806705da) (w 0x6d401d8007002a 0xc2a140098002 0x2e05980088007 0x8c176808d0789)) (q (w 0xc005854f0ab2 0xec00380090142 0xe0028001036a 0xd9c00287370ac1) (w 0x15642b785430013 0x3431185b70a9e 0x10a401d80030056 0x60098001036a))) (q (q (w 0x15b40088007038d 0x153c02e85510866 0xaf2001c001000a 0x15642a18003003a) (w 0xbc03882b6800f 0xb040c3400b867a 0xaa423285f708c6 0x16441cf809b06ae)) (q (w 0x143400582e50142 0xaf407e823d0306 0x84012833d0036 0x42b0838f0006) (w 0xe0038543000a 0x5c003c00f0602 0xa000c0050002 0x8c2a785590012))))) (w 0x1a000c0030002 0x1004e 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h32 h36 h44 h52 h56 h58 h59 h64 h76 h78 h79 h100 h111 h120 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3957 u56 56) u78 78) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752600 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1391,(R u127 Z2850 127),(R u1 Z3 1)⟩,⟨(R u65 Z450 65),Z1765,(R u127 (R Z3261 u111 111) 127),(R u65 Z450 65)⟩,⟨(R u76 Z821 76),Z2117,Z3870,(R u76 Z821 76)⟩,⟨(R u21 Z1083 21),Z2372,(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1462 21),(R u121 Z2942 121),(R u65 Z69 65)⟩,⟨Z512,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3326,Z512⟩,⟨Z925,(R (R (R Z2194 u44 44) u59 59) u171 171),Z4041,Z925⟩,⟨(R u85 Z1167 85),(R Z2484 u111 111),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1518,(R Z3099 u122 122),(R u65 Z128 65)⟩,⟨(R u79 Z557 79),Z1958,Z3505,(R u79 Z557 79)⟩,⟨Z967,(R u76 Z2268 76),Z4117,Z967⟩,⟨(R u57 Z1245 57),(R Z2591 u122 122),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z331 79)⟩,⟨(R u14 Z690 14),(R u36 Z2029 36),Z3670,(R u14 Z690 14)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u14 Z2336 14),(R (R Z4144 u56 56) u120 120),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R Z1336 u122 122),Z2677,(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u76 Z1423 76),(R u57 Z2925 57),(R u65 Z21 65)⟩,⟨Z469,Z1785,(R u127 Z3293 127),Z469⟩,⟨Z898,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3910,Z898⟩,⟨(R u85 Z1106 85),Z2387,(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1500,(R u127 (R u121 Z3026 121) 127),(R u1 Z90 1)⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3352,(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z932 u81 81),(R Z2218 u111 111),Z4047,(R Z932 u81 81)⟩,⟨(R u85 Z1171 85),(R u57 Z2490 57),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z141,(R (R Z1547 u78 78) u96 96),(R Z3104 u122 122),Z141⟩,⟨(R u76 Z603 76),(R u37 Z1969 37),Z3521,(R u76 Z603 76)⟩,⟨Z971,(R u37 Z2281 37),Z4124,Z971⟩,⟨(R u121 Z1268 121),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u79 Z344 79),Z1712,Z3200,(R u79 Z344 79)⟩,⟨(R (R u79 Z772 79) u111 111),(R (R Z2060 u100 100) u120 120),Z3757,(R (R u79 Z772 79) u111 111)⟩,⟨Z1040,(R u14 Z2342 14),Z4151,Z1040⟩,⟨(R Z1340 u122 122),(R (R Z2698 u100 100) u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u76 Z1430 76),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z39 1)⟩,⟨Z479,(R (R Z1813 u97 97) u100 100),Z3317,Z479⟩,⟨Z903,(R Z2166 u122 122),Z4017,Z903⟩,⟨(R u21 Z1130 21),Z2437,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u14 Z1510 14),(R u127 (R u121 Z3036 121) 127),(R u1 Z103 1)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u37 Z1910 37),Z3428,(R u79 (R u76 Z544 76) 79)⟩,⟨Z943,Z2252,Z4056,Z943⟩,⟨(R u32 Z1196 32),Z2548,(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨(R Z162 u12 12),(R u32 Z1558 32),(R u57 Z3124 57),(R Z162 u12 12)⟩,⟨(R u76 Z614 76),(R u101 Z1988 101),Z3611,(R u76 Z614 76)⟩,⟨(R Z985 u81 81),(R u37 Z2291 37),Z4130,(R Z985 u81 81)⟩,⟨(R Z1282 u81 81),Z2630,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z401,(R u36 Z1728 36),(R Z3207 u122 122),Z401⟩,⟨Z777,(R u57 Z2076 57),Z3810,Z777⟩,⟨(R u85 Z1060 85),(R u14 Z2347 14),Z4165,(R u85 Z1060 85)⟩,⟨Z1358,Z2796,Z1358,Z1358⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u76 Z1440 76),(R u121 Z2938 121),(R Z61 u130 130)⟩,⟨(R u76 Z499 76),(R u36 Z1831 36),Z3321,(R u76 Z499 76)⟩,⟨Z920,Z2170,(R (R Z4030 u56 56) u120 120),Z920⟩,⟨(R u85 Z1157 85),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 (R u14 Z1514 14) 32),(R u121 Z3040 121),(R u65 Z117 65)⟩,⟨(R u79 Z551 79),(R u101 Z1935 101),Z3495,(R u79 Z551 79)⟩,⟨Z956,(R u76 Z2259 76),Z4062,Z956⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u76 Z181 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u121 Z3144 121) 127),(R u76 Z181 76)⟩,⟨(R (R Z669 u69 69) u78 78),(R Z2009 u111 111),Z3661,(R (R Z669 u69 69) u78 78)⟩,⟨Z992,Z2330,(R (R Z4137 u56 56) u120 120),Z992⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2642,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z420 1),Z1757,(R u127 Z3252 127),(R u1 Z420 1)⟩,⟨(R u32 Z797 32),(R u121 Z2100 121),Z3824,(R u32 Z797 32)⟩,⟨(R u21 Z1077 21),Z2361,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2803 u117 117) u120 120),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1392,(R (R Z2855 u117 117) u120 120),(R u1 Z9 1)⟩,⟨Z459,(R u36 Z1770 36),(R u127 (R Z3262 u111 111) 127),Z459⟩,⟨Z883,Z2124,Z3872,Z883⟩,⟨(R u85 Z1103 85),(R Z2377 u78 78),(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1475 85),(R u121 Z2943 121),(R u65 Z70 65)⟩,⟨Z528,(R u101 Z1889 101),Z3327,Z528⟩,⟨Z927,(R (R (R Z2195 u44 44) u59 59) u171 171),Z4042,Z927⟩,⟨(R u85 Z1168 85),(R Z2485 u111 111),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u14 Z1519 14),(R Z3100 u122 122),(R u65 Z129 65)⟩,⟨Z558,(R u37 Z1959 37),Z3506,Z558⟩,⟨Z968,(R Z2270 u100 100),(R (R Z4120 u56 56) u120 120),Z968⟩,⟨(R u57 Z1248 57),(R Z2592 u122 122),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 Z334 79)⟩,⟨(R u14 Z691 14),Z2046,Z3752,(R u14 Z691 14)⟩,⟨Z1031,(R u14 Z2339 14),Z4145,Z1031⟩,⟨(R Z1337 u122 122),Z2682,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1424,(R u57 Z2926 57),(R u65 Z25 65)⟩,⟨(R u14 Z476 14),(R Z1791 u33 33),(R u127 Z3296 127),(R u14 Z476 14)⟩,⟨Z899,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3911,Z899⟩,⟨(R u85 Z1107 85),(R (R Z2406 u15 15) u63 63),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1501 32),(R u121 Z3027 121),(R u1 Z91 1)⟩,⟨(R u76 Z541 76),(R u37 Z1906 37),Z3378,(R u76 Z541 76)⟩,⟨Z936,(R Z2219 u111 111),Z4048,Z936⟩,⟨Z1182,(R (R (R Z2511 u17 17) u33 33) u53 53),Z1182,Z1182⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1550 u78 78) u96 96),Z3105,(R u36 Z151 36)⟩,⟨(R u76 Z610 76),(R u37 Z1972 37),Z3524,(R u76 Z610 76)⟩,⟨Z980,(R u37 Z2284 37),Z4125,Z980⟩,⟨(R u121 Z1271 121),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R Z349 u69 69),(R u36 Z1723 36),Z3204,(R Z349 u69 69)⟩,⟨(R (R u79 Z773 79) u111 111),Z2064,Z3765,(R (R u79 Z773 79) u111 111)⟩,⟨Z1041,(R u14 Z2344 14),Z4152,Z1041⟩,⟨Z1341,Z2753,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u76 Z1434 76),(R u121 Z2935 121),(R u1 Z43 1)⟩,⟨(R u76 Z488 76),(R (R Z1814 u97 97) u100 100),Z3318,(R u76 Z488 76)⟩,⟨(R Z904 u17 17),(R Z2167 u122 122),Z4018,(R Z904 u17 17)⟩,⟨(R u21 Z1131 21),Z2444,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1511 32),(R u127 (R u121 Z3037 121) 127),(R u1 Z104 1)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u37 Z1911 37),Z3488,(R u79 (R u76 Z545 76) 79)⟩,⟨Z944,(R u76 Z2253 76),Z4057,Z944⟩,⟨(R u32 Z1199 32),Z2551,(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1579 u15 15) u63 63),(R (R Z3129 u53 53) u63 63),(R u76 Z172 76)⟩,⟨(R u76 Z615 76),(R u101 Z1996 101),Z3613,(R u76 Z615 76)⟩,⟨(R Z988 u81 81),(R u101 Z2311 101),Z4131,(R Z988 u81 81)⟩,⟨Z1288,Z2636,Z1288,Z1288⟩⟩,⟨⟨Z404,(R Z1737 u33 33),(R u127 Z3239 127),Z404⟩,⟨(R u32 (R u14 Z791 14) 32),(R u57 Z2080 57),Z3820,(R u32 (R u14 Z791 14) 32)⟩,⟨(R u85 Z1062 85),(R u14 Z2348 14),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2797,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1442 u96 96),(R u121 Z2939 121),(R u65 Z63 65)⟩,⟨(R u76 Z500 76),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3322,(R u76 Z500 76)⟩,⟨Z922,Z2188,Z4031,Z922⟩,⟨(R u85 Z1158 85),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1515 32),(R u121 Z3041 121),(R u65 Z118 65)⟩,⟨Z554,(R u101 Z1936 101),Z3496,Z554⟩,⟨(R Z957 u17 17),Z2261,Z4063,(R Z957 u17 17)⟩,⟨Z1235,Z2579,Z1235,Z1235⟩⟩,⟨⟨(R u76 Z184 76),(R u127 Z1597 127),Z3158,(R u76 Z184 76)⟩,⟨(R u14 Z681 14),Z2011,Z3663,(R u14 Z681 14)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2332,Z4138,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2644,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z429 u137 137),Z1758,(R u127 (R Z3258 u111 111) 127),(R Z429 u137 137)⟩,⟨(R u79 (R u76 Z808 76) 79),(R u121 Z2102 121),Z3854,(R u79 (R u76 Z808 76) 79)⟩,⟨(R u21 Z1078 21),Z2366,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1388,Z2806,Z1388,Z1388⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1393,(R u57 Z2923 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u14 Z465 14),(R u36 Z1773 36),(R u127 (R Z3263 u111 111) 127),(R u14 Z465 14)⟩,⟨Z894,Z2135,Z3902,Z894⟩,⟨(R u85 Z1104 85),(R Z2379 u78 78),(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1482 85),(R u121 Z2944 121),(R u65 Z71 65)⟩,⟨Z532,(R u101 Z1891 101),Z3328,Z532⟩,⟨Z929,Z2205,Z4043,Z929⟩,⟨(R u85 Z1169 85),(R Z2486 u111 111),(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1533,(R Z3101 u122 122),(R u65 Z130 65)⟩,⟨(R u76 Z597 76),(R u37 Z1960 37),Z3517,(R u76 Z597 76)⟩,⟨Z969,Z2276,Z4121,Z969⟩,⟨(R u57 Z1251 57),(R Z2593 u122 122),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 Z335 79)⟩,⟨(R (R u14 Z695 14) u142 142),Z2052,Z3754,(R (R u14 Z695 14) u142 142)⟩,⟨Z1036,Z2340,Z4146,Z1036⟩,⟨(R Z1338 u122 122),Z2688,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u76 Z1428 76),(R u57 Z2927 57),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u14 Z477 14),Z1808,Z3302,(R u14 Z477 14)⟩,⟨Z900,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3914 u56 56) u120 120),Z900⟩,⟨(R u85 Z1109 85),(R (R Z2408 u15 15) u63 63),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 (R u14 Z1503 14) 32),(R u121 Z3028 121),(R u1 Z92 1)⟩,⟨(R u76 Z542 76),(R u37 Z1907 37),Z3424,(R u76 Z542 76)⟩,⟨Z941,Z2220,Z4054,Z941⟩,⟨(R u32 Z1187 32),(R u121 Z2516 121),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u36 Z157 36),Z1553,(R u57 Z3111 57),(R u36 Z157 36)⟩,⟨(R u76 Z612 76),(R u101 Z1985 101),Z3525,(R u76 Z612 76)⟩,⟨Z982,(R u37 Z2287 37),Z4126,Z982⟩,⟨(R u121 Z1274 121),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z386,(R u36 Z1726 36),(R Z3205 u122 122),Z386⟩,⟨(R (R u79 Z775 79) u111 111),(R u57 Z2067 57),Z3773,(R (R u79 Z775 79) u111 111)⟩,⟨(R u21 Z1044 21),(R u14 Z2345 14),(R (R Z4162 u56 56) u120 120),(R u21 Z1044 21)⟩,⟨Z1352,Z2770,Z1352,Z1352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1435,(R u121 Z2936 121),(R u1 Z44 1)⟩,⟨(R u76 Z489 76),(R u36 Z1819 36),Z3319,(R u76 Z489 76)⟩,⟨(R Z906 u17 17),(R Z2168 u122 122),Z4025,(R Z906 u17 17)⟩,⟨(R u21 Z1142 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z115 65),(R u32 (R u14 Z1512 14) 32),(R u127 (R u121 Z3038 121) 127),(R u65 Z115 65)⟩,⟨(R u76 Z546 76),(R u101 Z1933 101),Z3489,(R u76 Z546 76)⟩,⟨Z945,Z2255,Z4058,Z945⟩,⟨(R Z1205 u56 56),Z2560,(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨(R u76 Z175 76),(R u79 Z1591 79),(R u127 (R u121 Z3132 121) 127),(R u76 Z175 76)⟩,⟨(R u76 Z616 76),(R u101 Z1997 101),Z3635,(R u76 Z616 76)⟩,⟨Z989,(R u101 Z2320 101),Z4133,Z989⟩,⟨Z1296,Z2639,Z1296,Z1296⟩⟩,⟨⟨Z406,Z1755,(R u127 Z3242 127),Z406⟩,⟨(R u14 Z792 14),(R u121 Z2093 121),Z3822,(R u14 Z792 14)⟩,⟨(R u85 Z1066 85),Z2356,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2798,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1447,(R u121 Z2940 121),(R u65 Z64 65)⟩,⟨(R u76 Z501 76),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3323,(R u76 Z501 76)⟩,⟨Z923,(R (R (R Z2191 u44 44) u59 59) u171 171),Z4032,Z923⟩,⟨(R u85 Z1159 85),(R Z2482 u111 111),(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 (R u14 Z1516 14) 32),Z3052,(R u65 Z126 65)⟩,⟨(R u79 Z555 79),(R u101 Z1937 101),Z3500,(R u79 Z555 79)⟩,⟨(R Z959 u17 17),(R u76 Z2262 76),Z4115,(R Z959 u17 17)⟩,⟨(R u57 Z1239 57),(R Z2588 u122 122),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R Z190 u100 100),(R u127 (R u79 Z1598 79) 127),Z3166,(R Z190 u100 100)⟩,⟨(R u14 Z683 14),(R u36 Z2016 36),Z3665,(R u14 Z683 14)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u14 Z2333 14),Z4139,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2646,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1760 u97 97) u100 100),(R u127 Z3259 127),(R u65 Z434 65)⟩,⟨(R u79 (R u76 Z810 76) 79),(R u121 Z2106 121),Z3866,(R u79 (R u76 Z810 76) 79)⟩,⟨(R u21 Z1080 21),Z2367,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1389,(R (R (R Z2830 u53 53) u56 56) u63 63),Z1389,Z1389⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1422,(R u57 Z2924 57),(R u65 Z19 65)⟩,⟨(R u14 Z466 14),(R u36 Z1774 36),(R u127 Z3291 127),(R u14 Z466 14)⟩,⟨Z897,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3909,Z897⟩,⟨(R u85 Z1105 85),Z2383,(R u85 Z1105 85),(R u85 Z1105 85)⟩⟩,⟨⟨Z88,(R u85 Z1487 85),(R (R u121 Z2945 121) u122 122),Z88⟩,⟨(R (R Z533 u12 12) u15 15),(R u101 Z1895 101),Z3351,(R (R Z533 u12 12) u15 15)⟩,⟨(R Z930 u81 81),(R Z2217 u111 111),(R (R Z4046 u56 56) u120 120),(R Z930 u81 81)⟩,⟨(R u85 Z1170 85),Z2488,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z139,Z1544,(R Z3102 u122 122),Z139⟩,⟨(R u76 Z601 76),(R u37 Z1961 37),Z3519,(R u76 Z601 76)⟩,⟨Z970,(R u37 Z2278 37),Z4122,Z970⟩,⟨(R u121 Z1265 121),Z2594,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z3199,(R u79 Z343 79)⟩,⟨(R u79 Z756 79),(R (R Z2058 u100 100) u120 120),Z3756,(R u79 Z756 79)⟩,⟨Z1039,Z2341,(R (R Z4150 u56 56) u120 120),Z1039⟩,⟨(R Z1339 u122 122),(R (R Z2696 u100 100) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1429,(R u57 Z2928 57),(R u1 Z38 1)⟩,⟨(R u14 Z478 14),Z1811,(R (R Z3316 u96 96) u120 120),(R u14 Z478 14)⟩,⟨Z901,(R Z2164 u122 122),Z3916,Z901⟩,⟨(R u85 Z1111 85),Z2435,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u14 Z1506 14),(R u121 Z3029 121),(R u1 Z102 1)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u37 Z1908 37),Z3427,(R u79 (R u76 Z543 76) 79)⟩,⟨Z942,(R Z2221 u111 111),Z4055,Z942⟩,⟨(R u32 Z1193 32),Z2541,(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1554 32),(R u57 Z3112 57),(R u36 Z160 36)⟩,⟨(R u76 Z613 76),(R u101 Z1987 101),Z3547,(R u76 Z613 76)⟩,⟨(R Z983 u81 81),(R u37 Z2290 37),(R (R Z4129 u56 56) u120 120),(R Z983 u81 81)⟩,⟨(R u121 Z1277 121),(R (R (R Z2619 u52 52) u59 59) u179 179),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z400,(R u36 Z1727 36),(R Z3206 u122 122),Z400⟩,⟨(R (R u79 Z776 79) u111 111),(R u57 Z2070 57),Z3774,(R (R u79 Z776 79) u111 111)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2346,(R (R Z4163 u56 56) u120 120),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1355,(R (R Z2776 u53 53) u56 56),Z1355,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u76 Z1436 76),(R u121 Z2937 121),(R u1 Z45 1)⟩,⟨Z495,(R u36 Z1822 36),Z3320,Z495⟩,⟨(R Z908 u17 17),(R Z2169 u122 122),Z4026,(R Z908 u17 17)⟩,⟨(R u85 Z1156 85),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1513 32),(R u121 Z3039 121),(R u65 Z116 65)⟩,⟨(R u76 Z548 76),(R u101 Z1934 101),Z3491,(R u76 Z548 76)⟩,⟨Z954,(R u76 Z2256 76),(R (R Z4061 u56 56) u120 120),Z954⟩,⟨Z1214,(R (R (R Z2562 u52 52) u58 58) u178 178),Z1214,Z1214⟩⟩,⟨⟨(R u76 Z178 76),(R u127 Z1592 127),(R u127 (R u121 Z3143 121) 127),(R u76 Z178 76)⟩,⟨(R u76 Z617 76),(R u101 Z2000 101),Z3644,(R u76 Z617 76)⟩,⟨Z990,Z2329,Z4134,Z990⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2641,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z408 1),Z1756,(R u127 Z3246 127),(R u1 Z408 1)⟩,⟨(R u32 (R u14 Z793 14) 32),(R u121 Z2096 121),Z3823,(R u32 (R u14 Z793 14) 32)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2358,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2802 u117 117) u120 120),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1456 21),(R u121 Z2941 121),(R u65 Z65 65)⟩,⟨Z505,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3325,Z505⟩,⟨Z924,(R (R (R Z2193 u44 44) u59 59) u171 171),Z4034,Z924⟩,⟨(R u85 Z1166 85),(R Z2483 u111 111),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u14 Z1517 14),Z3097,(R u65 Z127 65)⟩,⟨(R u79 Z556 79),(R u101 Z1939 101),Z3501,(R u79 Z556 79)⟩,⟨(R Z962 u17 17),(R u76 Z2265 76),Z4116,(R Z962 u17 17)⟩,⟨(R u57 Z1242 57),(R Z2589 u122 122),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R Z270 u5 5),(R u127 (R u79 Z1599 79) 127),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z270 u5 5)⟩,⟨(R u14 Z684 14),(R u36 Z2022 36),Z3668,(R u14 Z684 14)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2335,Z4141,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1331,Z2675,Z1331,Z1331⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1761 u97 97) u100 100),(R u127 (R Z3260 u111 111) 127),(R u65 Z447 65)⟩,⟨(R u79 Z812 79),(R Z2112 u97 97),Z3868,(R u79 Z812 79)⟩,⟨(R u21 Z1081 21),Z2369,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1390,(R u127 Z2849 127),Z1390,Z1390⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
