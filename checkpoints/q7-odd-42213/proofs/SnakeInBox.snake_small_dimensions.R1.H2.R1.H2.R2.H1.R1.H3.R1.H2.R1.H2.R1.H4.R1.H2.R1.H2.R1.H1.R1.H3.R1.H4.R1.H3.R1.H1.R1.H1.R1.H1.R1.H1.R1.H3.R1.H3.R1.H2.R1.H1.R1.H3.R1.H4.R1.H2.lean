import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2752572 : Store4 := (node (node (node (node (node (lf 17314365444) (lf 401453) (lf 14832738461) (lf 3326251)) (node (lf 13892968591) (lf 8389107757) (lf 1062975421309026468) (lf 3539301)) (node (lf 8117414157133615939724) (lf 5436399685) (lf 1144045712696983726) (lf 13087506460)) (node (lf 101716705222821) (lf 14430150867) (lf 1153060608667254972) (lf 14227955796))) (node (node (lf 1409392645) (lf 12550824083) (lf 17114587343) (lf 3350935)) (node (lf 945853788618653843) (lf 516155) (lf 1044962122311188646) (lf 3441009)) (node (lf 303139) (lf 1679437) (lf 811059) (lf 14228414548)) (node (lf 1925293) (lf 990910679573217428) (lf 17249050873) (lf 138553766936676))) (node (node (lf 13355786375) (lf 846777897163456660) (lf 14832836817) (lf 3539273)) (node (lf 117110136283269) (lf 21475328048) (lf 1958123) (lf 3219847)) (node (lf 88253503491431971867082756) (lf 14832738445) (lf 141303956185273) (lf 98967321215016)) (node (lf 12685025453) (lf 6376104027) (lf 3244301) (lf 12685025453))) (node (node (lf 1155085) (lf 12685107355) (lf 6913040483) (lf 3277149)) (node (lf 33537050976269) (lf 117111747289221) (lf 1067481769849749676) (lf 92368640737296)) (node (lf 3154452519) (lf 16040714439) (lf 17114816731) (lf 12080472116)) (node (lf 7449468943) (lf 51132995575837) (lf 3178789) (lf 7449468943)))) (node (node (node (lf 1597573) (lf 401425) (lf 139103053717661) (lf 3424565)) (node (lf 114908697059469) (lf 95509714816837451367415836) (lf 61029808136231) (lf 3457383)) (node (lf 14966841487) (lf 180325276221448) (lf 7449976881) (lf 126454307012636)) (node (lf 128105521225897) (lf 14430134419) (lf 1720444884831944766) (lf 139652204838996))) (node (node (lf 4630814725) (lf 1387141674136125476) (lf 14967070935) (lf 3473729)) (node (lf 5704491029) (lf 8523341871) (lf 128108608659625) (lf 3359091)) (node (lf 1351843) (lf 6241755205) (lf 2056403) (lf 15302156388)) (node (lf 1532067) (lf 122610110881991) (lf 3195139) (lf 136354877866086))) (node (node (lf 1122313) (lf 170428463464486) (lf 14832771233) (lf 3260747)) (node (lf 172041) (lf 1859779) (lf 8389501029) (lf 3441021)) (node (lf 95119098552453) (lf 5436465223) (lf 140754200232120) (lf 125355600674856)) (node (lf 15906218149) (lf 6376087579) (lf 3522833) (lf 15906218149))) (node (node (lf 95117487743109) (lf 12550824091) (lf 55531981545509) (lf 3277151)) (node (lf 10478164998020038557708) (lf 954875284410613892) (lf 7449927759) (lf 14362476560)) (node (lf 127005338443943) (lf 16040714383) (lf 2072701) (lf 139650057355316)) (node (lf 11879702671) (lf 12839492372788973043740) (lf 3309863) (lf 11879702671)))) (node (node (node (lf 1335443) (lf 97318457376912) (lf 1576329145188302926) (lf 3359031)) (node (lf 7674638247921714299016) (lf 103915996946589) (lf 1612349146650951718) (lf 3244397)) (node (lf 999903581619568782) (lf 1679555) (lf 202317522370608) (lf 138548935098396)) (node (lf 8560118009301034107016) (lf 51132995510293) (lf 1153061709118554334) (lf 1925334))) (node (node (lf 13221568645) (lf 101716973740197) (lf 17114587351) (lf 3293509)) (node (lf 46732801187861) (lf 17114325167) (lf 136355080093864) (lf 3375481)) (node (lf 1351717) (lf 14027432133) (lf 1728691) (lf 1335403)) (node (lf 3288703013) (lf 122060287959238) (lf 3326211) (lf 16644923512))) (node (node (lf 139273) (lf 16644513960) (lf 17248755873) (lf 3277139)) (node (lf 155037179789339) (lf 6778691653) (lf 8389500973) (lf 3359103)) (node (lf 125905424130181) (lf 7449731143) (lf 8389615707) (lf 136350717116456)) (node (lf 1433647) (lf 16846151899) (lf 3473689) (lf 1433647))) (node (node (lf 148439304617999) (lf 4094124085) (lf 1603340847750348836) (lf 3514795)) (node (lf 121506572230805) (lf 6912860231) (lf 7449731119) (lf 15771762704)) (node (lf 1384489) (lf 663629) (lf 1711436586065559612) (lf 15436636262)) (node (lf 16040583343) (lf 16980353243) (lf 3457321) (lf 16040583343)))) (node (node (node (lf 872488965) (lf 3959857203) (lf 1827035) (lf 3522871)) (node (lf 10403094675) (lf 851282596235411612) (lf 127008828350631) (lf 3285391)) (node (lf 1319069) (lf 1794255) (lf 1007715) (lf 12080021539)) (node (lf 10994736881380318609442) (lf 12544200348022960848916) (lf 1148555359906676926) (lf 126459138850916))) (node (node (lf 13221666949) (lf 846777897163571364) (lf 14967054545) (lf 3408201)) (node (lf 117110136283283) (lf 175926021685296) (lf 909419) (lf 3473785)) (node (lf 55528894308389) (lf 14832738501) (lf 3080313) (lf 16912449571)) (node (lf 7315234853) (lf 16711885015) (lf 3514795) (lf 17047576702))) (node (node (lf 92918464454789) (lf 8254873627) (lf 1153043565163184288) (lf 3473749)) (node (lf 120407060603027) (lf 46734412128261) (lf 139104127590605) (lf 3473791)) (node (lf 125906229436549) (lf 14966989007) (lf 8255135803) (lf 116560312827956)) (node (lf 3154436111) (lf 68725718605909) (lf 3293467) (lf 3154436111))) (node (node (lf 11745239183) (lf 4094074925) (lf 130307497435301) (lf 3391845)) (node (lf 121508719730829) (lf 127007486173319) (lf 140203773452495) (lf 10469269532)) (node (lf 1333091880732491784) (lf 114912791199888) (lf 1153060609606910172) (lf 17047249022)) (node (lf 3288719401) (lf 14832804045) (lf 3195179) (lf 3288719401))))) (node (node (node (node (lf 1106053) (lf 3288670225) (lf 16980353181) (lf 3457327)) (node (lf 927837190414786694) (lf 8389107741) (lf 1062977070777794724) (lf 3359079)) (node (lf 8117414157133615890572) (lf 180325276237892) (lf 1076488969238724782) (lf 116558702215196)) (node (lf 128104984289445) (lf 14698586323) (lf 2089087) (lf 15772319828))) (node (node (lf 2483134469) (lf 837768498751226002) (lf 1827023) (lf 3375425)) (node (lf 1220629) (lf 8523341883) (lf 1071984270166769830) (lf 3457393)) (node (lf 319523) (lf 5436448837) (lf 679987) (lf 1753123)) (node (lf 1433763) (lf 972894631594852500) (lf 141304291885304) (lf 139653278580836))) (node (node (lf 13355835527) (lf 516147) (lf 17248788697) (lf 3162443)) (node (lf 810733704834072708) (lf 1614019) (lf 1925347) (lf 3375485)) (node (lf 88255274378863047984037892) (lf 15906480269) (lf 141303956054201) (lf 13087604776)) (node (lf 15906250925) (lf 8255152219) (lf 3211535) (lf 15906250925))) (node (node (lf 9887797121270329483268) (lf 12819325107) (lf 13060772241828668530722) (lf 3293533)) (node (lf 51131384569877) (lf 125907840311429) (lf 1135037413930401964) (lf 98965710602256)) (node (lf 6912548903) (lf 13893165199) (lf 17114816699) (lf 15772057652)) (node (lf 91277957943850287122137102) (lf 68725718556701) (lf 3227941) (lf 91277957943850287122137102)))) (node (node (node (lf 1204359) (lf 97318524493969) (lf 139103053652125) (lf 3473717)) (node (lf 114908697043081) (lf 103916399665309) (lf 1612349146651181126) (lf 3506535)) (node (lf 104464343318670) (lf 745549) (lf 7449747505) (lf 10469859356)) (node (lf 128105521160329) (lf 14698569875) (lf 1720444884026638398) (lf 15302574180))) (node (node (lf 9463472261) (lf 1387141674136125460) (lf 17114587355) (lf 3506497)) (node (lf 3556941829) (lf 8523341883) (lf 136904835915945) (lf 3391859)) (node (lf 1368227) (lf 7315497029) (lf 2056371) (lf 15435874339)) (node (lf 1925307) (lf 999917878962176198) (lf 3227907) (lf 138553901154406))) (node (node (lf 2751537157) (lf 136901614280873) (lf 17248788641) (lf 3293515)) (node (lf 18790645768) (lf 1613893) (lf 7315693645) (lf 3473789)) (node (lf 125905692598437) (lf 6376005711) (lf 136904768684216) (lf 126455112319016)) (node (lf 15906349229) (lf 8255135771) (lf 3375385) (lf 15906349229))) (node (node (lf 95118293082253) (lf 16845856923) (lf 1603340847750594628) (lf 3293535)) (node (lf 88521223397525) (lf 1026932878448541828) (lf 7449927727) (lf 125353990062096)) (node (lf 127004935774343) (lf 8781650092566125265038) (lf 68726792364093) (lf 14228676692)) (node (lf 16040468655) (lf 12839492372788972978204) (lf 3375401) (lf 16040468655)))) (node (node (node (lf 1597587) (lf 97318323159184) (lf 192420910940238) (lf 3408183)) (node (lf 7674638256168252850316) (lf 139100905971885) (lf 131407277777095) (lf 3342701)) (node (lf 122058542678158) (lf 1794253) (lf 1657385143260282928) (lf 139648446742556)) (node (lf 385069) (lf 1531274456545771588) (lf 1153061709118554302) (lf 16644751480))) (node (node (lf 11074117765) (lf 103916265447589) (lf 17114587343) (lf 3211591)) (node (lf 46732801122309) (lf 139650796044462) (lf 136355080077480) (lf 3408249)) (node (lf 29140078370853) (lf 14832771277) (lf 137454121795762) (lf 1925283)) (node (lf 4094042157) (lf 122060220809414) (lf 3350935) (lf 16912449643))) (node (node (lf 2751602697) (lf 4228358203) (lf 1153043565163249872) (lf 3375445)) (node (lf 10537361555) (lf 5704818693) (lf 68726792429645) (lf 3383707)) (node (lf 99517413499013) (lf 7449862223) (lf 8389615675) (lf 138549740404776)) (node (lf 3288719399) (lf 14698569883) (lf 3490073) (lf 3288719399))) (node (node (lf 9731956871) (lf 4094124061) (lf 130307497681061) (lf 3162467)) (node (lf 121508719730843) (lf 179227241070663) (lf 69826438291535) (lf 136349106503696)) (node (lf 1333091880732508196) (lf 663569) (lf 14020088513050138345532) (lf 1925315)) (node (lf 16040452239) (lf 14832853149) (lf 3506473) (lf 16040452239)))) (node (node (node (lf 1409359877) (lf 483379) (lf 14967038159) (lf 3359035)) (node (lf 14161191059) (lf 1135011022429913260) (lf 131407143297191) (lf 3342703)) (node (lf 1319057) (lf 1925327) (lf 1007699) (lf 12080930868)) (node (lf 1433773) (lf 1531274456545656852) (lf 141304359002361) (lf 15301697636))) (node (node (lf 13221798021) (lf 846777897163571348) (lf 17248805081) (lf 3424585)) (node (lf 99516339626117) (lf 21475344444) (lf 876643) (lf 3506553)) (node (lf 55528088969221) (lf 15906480325) (lf 3080313) (lf 16912769148)) (node (lf 7315365933) (lf 16711885013) (lf 3547567) (lf 138555109113976))) (node (node (lf 92368171745412) (lf 94905178124558541550665754) (lf 1153043564894748832) (lf 3490133)) (node (lf 14698111123) (lf 55531042021381) (lf 139104127590573) (lf 3539327)) (node (lf 6641602578041397330052) (lf 16040730831) (lf 17114833147) (lf 14362771508)) (node (lf 7449468967) (lf 51133398294557) (lf 3326235) (lf 7449468967))) (node (node (lf 13892722831) (lf 4094074909) (lf 1062977070778040516) (lf 3424613)) (node (lf 6936696433977169445004) (lf 127008023044231) (lf 140203773452463) (lf 10940022812)) (node (lf 101716168335525) (lf 1728595) (lf 1153060609606910140) (lf 14363033684)) (node (lf 401455) (lf 16980353237) (lf 3244331) (lf 401455))))) (node (node (node (node (lf 1204357) (lf 401449) (lf 139103053717709) (lf 3375413)) (node (lf 10035389090457605750792) (lf 68723570810925) (lf 1892455) (lf 3408231)) (node (lf 12819062927) (lf 180324605132808) (lf 1144045712696787118) (lf 14362574876)) (node (lf 101716168319113) (lf 14295916691) (lf 1720444884832075870) (lf 136353669906516))) (node (node (lf 2483200005) (lf 1482805) (lf 2089183) (lf 3408193)) (node (lf 1946329093) (lf 516143) (lf 1071983720075411622) (lf 3482023)) (node (lf 417827) (lf 6241787981) (lf 1666398938913718322) (lf 1753251)) (node (lf 1532079) (lf 990909030104334484) (lf 3162371) (lf 15435915366))) (node (node (lf 13356032135) (lf 417831) (lf 14832836769) (lf 3195211)) (node (lf 954848892909928580) (lf 1630403) (lf 2056427) (lf 3391869)) (node (lf 88255274414894044026257412) (lf 8707854109071898083468) (lf 140754200363224) (lf 116559507521576)) (node (lf 12684992677) (lf 6376087635) (lf 3244303) (lf 12684992677))) (node (node (lf 9887797121271134789636) (lf 12819325083) (lf 15504023779) (lf 3211615)) (node (lf 10478164980977407000588) (lf 125908377182341) (lf 1957999) (lf 13087408144)) (node (lf 6912598055) (lf 16040845519) (lf 16846119099) (lf 136351522422836)) (node (lf 11879702695) (lf 68725718491165) (lf 3309861) (lf 11879702695)))) (node (node (node (lf 1335431) (lf 97318390276241) (lf 9298154428528259072156) (lf 3506485)) (node (lf 6493974569610265067656) (lf 139100906021045) (lf 1612349146651181094) (lf 3539303)) (node (lf 122056529363086) (lf 1486246157188972620) (lf 7315529777) (lf 15771861020)) (node (lf 8560118009301034123428) (lf 8043744303020015894674) (lf 141304358985951) (lf 15436791910))) (node (node (lf 10000343173) (lf 1387137825643986964) (lf 140202699579599) (lf 3522881)) (node (lf 5704425477) (lf 8523341871) (lf 136904835899561) (lf 3539315)) (node (lf 1466531) (lf 7315628109) (lf 1859795) (lf 15436374118)) (node (lf 1053944579064430754) (lf 122060287959250) (lf 3252619) (lf 139653412798566))) (node (node (lf 73733) (lf 12416614568) (lf 17248755921) (lf 3342667)) (node (lf 1269787) (lf 5704884293) (lf 7315693613) (lf 3506557)) (node (lf 99517145063557) (lf 7449747535) (lf 2056315) (lf 11275165736)) (node (lf 15906218125) (lf 16846135515) (lf 3408153) (lf 15906218125))) (node (node (lf 112710479126669) (lf 9224227824150620029082) (lf 1603340847750594596) (lf 3318163)) (node (lf 86322065875085) (lf 1026937276495052932) (lf 8523735119) (lf 126453501706256)) (node (lf 127005338427527) (lf 1712209) (lf 1711436586065690716) (lf 1753283)) (node (lf 12819226791) (lf 12839492372788570325020) (lf 3408169) (lf 12819226791)))) (node (node (node (lf 873787397950718084) (lf 1466419) (lf 14967070935) (lf 3424567)) (node (lf 7674638256168252850312) (lf 139100905971869) (lf 128108608413863) (lf 3162479)) (node (lf 122058542629006) (lf 1925325) (lf 202317522141232) (lf 11274616867)) (node (lf 483373) (lf 1531274456545771540) (lf 1153061709118423230) (lf 16913186940))) (node (node (lf 13221601413) (lf 103916265447573) (lf 14967087321) (lf 3260743)) (node (lf 99516339626131) (lf 4228358193) (lf 1925227) (lf 3424633)) (node (lf 55528357437477) (lf 15906513101) (lf 2039929) (lf 16643981347)) (node (lf 7315267629) (lf 14564384981) (lf 3416479) (lf 16913358972))) (node (node (lf 335881) (lf 4094124083) (lf 999920078052524192) (lf 3391829)) (node (lf 12550643867) (lf 6778560517) (lf 68726792429613) (lf 3408255)) (node (lf 125906229502117) (lf 6375989263) (lf 8523833435) (lf 139649252048936)) (node (lf 4228259887) (lf 9224371956933029675162) (lf 3522841) (lf 4228259887))) (node (node (lf 96216999387271) (lf 8389107771) (lf 130307766132933) (lf 3342691)) (node (lf 103914654638229) (lf 127008023109831) (lf 69826438291503) (lf 138548129792016)) (node (lf 1333088032240467976) (lf 14027448465) (lf 1711436585126035516) (lf 16644595832)) (node (lf 8781505959783715618958) (lf 121510733455517) (lf 3522857) (lf 8781505959783715618958)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 17114587351) (lf 3391803)) (node (lf 12013756563) (lf 1135011022429847708) (lf 1071984270166999238) (lf 3375473)) (node (lf 10805813393) (lf 1794243) (lf 1007667) (lf 1597603)) (node (lf 1417379) (lf 121510330785989) (lf 17249067261) (lf 15772450916))) (node (node (lf 7231862348606289805445) (lf 828761849185206420) (lf 14967054497) (lf 3457353)) (node (lf 117108525670533) (lf 175926021685296) (lf 1007723) (lf 3539321)) (node (lf 55528894341157) (lf 13758931085) (lf 3080313) (lf 17046683683)) (node (lf 7315234829) (lf 136354006221012) (lf 3383707) (lf 139654620758136))) (node (node (lf 92368641532038) (lf 12819341499) (lf 1153042465383121056) (lf 3539285)) (node (lf 981886983818403986) (lf 11953940565911115702276) (lf 130307497500845) (lf 85771570872336)) (node (lf 8412490009117514285188) (lf 14027448463) (lf 16980599003) (lf 125356405981236)) (node (lf 4228243471) (lf 68725718605853) (lf 3490077) (lf 4228243471))) (node (node (lf 11745222791) (lf 8389107765) (lf 1062977070778040484) (lf 3457381)) (node (lf 8117288054694580748428) (lf 963883583311200390) (lf 131407143362735) (lf 92369446043676)) (node (lf 101716705222823) (lf 6107603027) (lf 1153060609606779068) (lf 125358553464916)) (node (lf 3288703017) (lf 14832803997) (lf 3260715) (lf 3288703017))))) (node (node (node (node (lf 1335429) (lf 3288670225) (lf 121510330736797) (lf 3391797)) (node (lf 10035389090457605734408) (lf 68723570810909) (lf 56631493189671) (lf 3424615)) (node (lf 14966841499) (lf 180325276237832) (lf 7449976913) (lf 125354795368476)) (node (lf 128105521160357) (lf 14698602707) (lf 1720444884832075838) (lf 138552693194836))) (node (node (lf 4630683653) (lf 33538661720085) (lf 140202699612375) (lf 3440961)) (node (lf 3557007381) (lf 1040447) (lf 136904835916005) (lf 3539313)) (node (lf 811043) (lf 7315529805) (lf 2056419) (lf 15301640227)) (node (lf 1925295) (lf 990910679573102740) (lf 3187075) (lf 15772467302))) (node (node (lf 891803995215036551) (lf 516135) (lf 17248788689) (lf 3244363)) (node (lf 954862087049461892) (lf 1728707) (lf 1941613) (lf 3416479)) (node (lf 99517413531813) (lf 1695823) (lf 140754200363192) (lf 14362673192)) (node (lf 11611185293) (lf 8255168603) (lf 3457297) (lf 11611185293))) (node (node (lf 86321394720901) (lf 16845889723) (lf 1876069) (lf 3244383)) (node (lf 10478164998020038606868) (lf 1026937276964839618) (lf 8523735143) (lf 116557896908816)) (node (lf 10847144907794660253730) (lf 14966972559) (lf 9372081034554964132026) (lf 138550545711156)) (node (lf 12819243183) (lf 12839352759550854397980) (lf 3211559) (lf 12819243183)))) (node (node (node (lf 1597575) (lf 97318457409704) (lf 1826911) (lf 3522869)) (node (lf 7674566190327676371080) (lf 139100906021021) (lf 1612345298024710182) (lf 3178861)) (node (lf 122058542678170) (lf 1695949) (lf 202317522370640) (lf 136349911810076)) (node (lf 8560081976655523119240) (lf 1744981) (lf 141304358887647) (lf 1753195))) (node (node (lf 11074084997) (lf 1387141674136010772) (lf 14967038159) (lf 3547567)) (node (lf 5704687637) (lf 17114325179) (lf 128108541542568) (lf 3252619)) (node (lf 1859747) (lf 7315496973) (lf 1859763) (lf 1925155)) (node (lf 1417261) (lf 118761685926086) (lf 3293443) (lf 16643981419))) (node (node (lf 2751602697) (lf 16644513972) (lf 14564335777) (lf 3227987)) (node (lf 155037179543579) (lf 6778626117) (lf 8389501005) (lf 3539325)) (node (lf 125906229469349) (lf 6375989319) (lf 8523849851) (lf 15771959336)) (node (lf 8707709976289488437388) (lf 14967070931) (lf 3424537) (lf 8707709976289488437388))) (node (node (lf 112710479093893) (lf 1548349) (lf 1603336999258325028) (lf 3342687)) (node (lf 103914386186389) (lf 1630279) (lf 8523735087) (lf 9664552976)) (node (lf 783718705347707014) (lf 663631) (lf 1711436586065690684) (lf 15302418532)) (node (lf 16040452263) (lf 14832853205) (lf 3424553) (lf 16040452263)))) (node (node (node (lf 1089541) (lf 434227) (lf 17114587355) (lf 3473719)) (node (lf 7674638256168252833928) (lf 139100905906333) (lf 131407143526599) (lf 3211631)) (node (lf 10805813393) (lf 1695939) (lf 202317387923504) (lf 11275624488)) (node (lf 483375) (lf 1531270608053633044) (lf 1153061708313116862) (lf 17047404670))) (node (node (lf 11074183301) (lf 101716973625493) (lf 17248805085) (lf 3342663)) (node (lf 117108525670547) (lf 175926021685296) (lf 893035) (lf 3449251)) (node (lf 29139809902597) (lf 14027432077) (lf 3080313) (lf 16644333688)) (node (lf 4094009381) (lf 136903762043093) (lf 3449251) (lf 17046683755))) (node (node (lf 92918464454791) (lf 4228341787) (lf 1153043565163249824) (lf 3424597)) (node (lf 14698127515) (lf 55531042086981) (lf 110016824868412175078228012) (lf 3441023)) (node (lf 125905692565637) (lf 14027448519) (lf 8523833403) (lf 13087703092)) (node (lf 7449485359) (lf 1810525) (lf 3244315) (lf 7449485359))) (node (node (lf 113809185431687) (lf 68723570860085) (lf 128108474179749) (lf 3375461)) (node (lf 121506572181645) (lf 118211393151111) (lf 110621361574202983892762670) (lf 139647641436176)) (node (lf 1333091880732508168) (lf 14027432081) (lf 139105067180253) (lf 16913031292)) (node (lf 1450033) (lf 139103053766813) (lf 3162411) (lf 1450033)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 1827031) (lf 3277117)) (node (lf 14161240211) (lf 1564735) (lf 1071984270166999206) (lf 3408241)) (node (lf 1335331) (lf 1053962173398220994) (lf 811091) (lf 14227767331)) (node (lf 1532077) (lf 990910679573217476) (lf 17249067257) (lf 136354743648356))) (node (node (lf 11208302727) (lf 846776247694688404) (lf 17248805025) (lf 3490121)) (node (lf 117110136348821) (lf 21475344432) (lf 1941739) (lf 3187075)) (node (lf 55528894275589) (lf 15906611405) (lf 3080313) (lf 17046986878)) (node (lf 11879686309) (lf 1794139) (lf 3178765) (lf 139654889193596))) (node (node (lf 92368641532036) (lf 12685107379) (lf 1859683) (lf 3178845)) (node (lf 1286173) (lf 125908377247941) (lf 139104127393965) (lf 10939924496)) (node (lf 1368103) (lf 14966972615) (lf 16980598971) (lf 126455917625396)) (node (lf 7449600047) (lf 68725718556749) (lf 3522845) (lf 7449600047))) (node (node (lf 13892706439) (lf 4094009373) (lf 1044961022799544484) (lf 3506533)) (node (lf 8117414157133615939732) (lf 1035941177349128326) (lf 140203773255855) (lf 98966515908636)) (node (lf 128104984289447) (lf 185823505580115) (lf 1139548160517701820) (lf 126458065109076)) (node (lf 3288702993) (lf 16980353229) (lf 3309867) (lf 3288702993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2ec0a982910481 0x1f062a7858882a7 0x1f0e2b6851b0725 0x19e23e2c51b0b11) (w 0x1f2634f87c78d8e 0x85c3e5c0af0455 0x1f3e21683aa8f9b 0x1b123e8c6d30c21)) (q (w 0x58412447d38d8e 0x17ec0a18199055a 0x16ac2d385ad0bc2 0x20a2d2c0010b4a) (w 0x139c2c345a783e6 0x1f5e29485908fab 0x1f662118419063d 0xe8401c80b70029))) (q (q (w 0x14a41d047db873e 0x156c2bc47dd8af2 0x1f8636986d08fbf 0x1f4c34f47e38d86) (w 0x1f9e053822a8fcb 0x166c3ef47e984f6 0x1fb6230848a8fd7 0x14ec36886d30d61)) (q (w 0x1fc636386248fdf 0x15f23f9c6c10c89 0x1aa429247f58ab6 0x1adc30446a98b7a) (w 0x1fe621883ac8fef 0x1d6c3ac87690702 0x1ff628f846e8ff7 0x14ea3ffc6c70ca9)))) (q (q (q (w 0x181a400c5b70d6a 0x201615b88038fe2 0x9661e5825901a1 0xf2e2da86070459) (w 0xeb2403c6b70cad 0x156c2bd4809883e 0x53c3ce81ac9017 0x1622406c129028e)) (q (w 0x5ac023480f854e 0x204e36986229023 0x188a40ac59d0fe9 0xafc12488178fa2) (w 0x7740ec82489033 0x77610b822c83b3 0x177240dc6d30d39 0x19b432545dd8b72))) (q (q (w 0x20760cc830d0bfe 0x15f240fc0b90029 0x16cc300482184de 0x1b1c35946018332) (w 0x209629d88238c0e 0xe041d0482783ba 0x20ae14a857c9053 0xc7a416c4090741)) (q (w 0x6b2203c3f5080e 0x1b1c303482f837e 0x1cdc3ba80149063 0x196c338860c8e6f) (w 0x20ce1cb822d0eeb 0x20d633e86a50cb1 0x1b4241bc46f072e 0x20e615f88139026))))) (q (q (q (q (w 0x151a41dc6710cb5 0x131c2c0483d8496 0x210635b86b4907f 0x211629c88438c4e) (w 0x1ffc3594847857e 0x1a0e36986829093 0xe5a425c55d07a9 0x17fc0cc484d8a46)) (q (w 0x213e1fd88148bff 0x145440dc81b0da1 0x206c2c348518b16 0x2156201882a90a7) (w 0x3661c580d907a9 0x1f52424c8490a6d 0x205c15d48579026 0x1fde3fb86c8902f))) (q (q (w 0x101c3ed48598456 0x1f6e35b86c8880f 0x8bc42dc7f70ae1 0x207e060881e90bb) (w 0x159a42fc2050581 0x69c0d283d10b1a 0x1636153824887a3 0x205e15388170491)) (q (w 0xaec3f8c7f10d89 0x17bc35b862690c3 0x14ca432c2c110c7 0x148c11548678aca) (w 0xc343f9869690d3 0xbf41c0840690d7 0x101e022812b058a 0x1642436c6b70c75)))) (q (q (q (w 0x1adc30a486f8ab6 0x1abc2d546158dae 0x21ce00085fb10e3 0x11ec23f81c909c5) (w 0x70c0e4819090eb 0xa4c0d6419189c6 0xa4e35b85ee8393 0x191a0e4c28d0391)) (q (w 0xa36186800110e2 0x8a2438c2e510e9 0x14642364877842e 0x2066153881890f3) (w 0xfde06b83f707a9 0x11f243dc2a7057d 0x1484124487d89b2 0x220610b824890ff))) (q (q (w 0xa3e14782970359 0xa5e26f80390689 0x44c08682650565 0x16c62d985b09107) (w 0xe4c2d9c51f08d5 0x22162da86550cf2 0x2202443c54f0ad9 0x15742994889854e)) (q (w 0x223613e87cc9117 0x15c2447c27d0455 0x200c15d486190c2 0x85c13e88038456) (w 0xea42a24891815e 0xedc2a248938b2e 0x16f43088880912b 0x225e13e82bb0c46)))))) (q (q (q (q (q (w 0x5ba44cc35f05f9 0x165a0f2c1e502fa 0x158c0d648999132 0x22763f8856e9137) (w 0x5da44fc27d0582 0x81413e886590ca 0x13442b748a180aa 0x18fa452c27d1147)) (q (w 0x22a62f988a78ce2 0x1752455c5090add 0x10a41d645d58b76 0x814264889e915b) (w 0x22c602a8306915f 0xe4a459c2d10735 0x2a437f48b585a2 0x22e640386c8916f))) (q (q (w 0x22ee2b8851b0729 0x16dc2dc86c90cb6 0x22dcc6090c1a 0xe522d5c5ad0b56) (w 0x1b2429185b70cae 0x9f42dc85710456 0x16de264856c8b5b 0x11aa32bc0550195)) (q (w 0x35408748bd8992 0x219e1c38866917f 0x1d72460c0550609 0x2bc2d648c385a2) (w 0x2316051839a8b5b 0x18622fac5bb0be9 0x2bc0ee46198b76 0x16ee2dd860e918f)))) (q (q (q (w 0x8aa307c8730331 0x2bc28e85b98b72 0x1d042d6c5ad04fa 0x17ee2fd819890e7) (w 0x11aa464c8b90729 0x191c18648cb8a32 0xa4414581ac8c8f 0x233e3f88574919b)) (q (w 0xc0a351c6a50d45 0x14ac11f48d185a2 0x235606b83d491a7 0x173246bc5610856) (w 0x18e246cc6070d8e 0x1f1c2f648db8f8e 0x237e017805a91bb 0x8b2470c1c50475))) (q (q (w 0x1a9431e48e3815e 0x22da472c5d10c7b 0x27411148b7815e 0x239e47280ca813b) (w 0x1b442c6851d101d 0x40a2dec5bd0c22 0x35413648e980ce 0x15402886e084db)) (q (w 0x23b626d847c91d7 0x1634477c51d0b11 0x23ce3ff85cc91e3 0x17c247ac05502e9) (w 0x16ec47148f78d4a 0x226e262889a91f3 0x23ee090812511c5 0x173a47ec2830575))))) (q (q (q (q (w 0x23fe31385cf8d6e 0x792480c55b0b25 0xb1417e41e58256 0x9840e582989207) (w 0x241e02680ca920b 0xedc484c3810759 0x2436095816e9217 0xb9423f490f808a)) (q (w 0x8fc01d80149223 0xe841d38531070a 0xa9c4304913903e 0x1b142b649158a9e) (w 0x9f42b749178b6a 0x246e05580ca9233 0x240a48ec0d301fd 0x1ac049491f808a))) (q (q (w 0x8ac28e85709243 0x16d430386c51247 0x247c1db84068b6b 0x181e17283a6880f) (w 0x1662362c47f0f45 0x1834491491f855e 0xe1c18f49238d9a 0x184436985ea924b)) (q (w 0xa1c05885b88c23 0x26604c810c8b73 0x9ae13582690a65 0x1fce18687f30cc9) (w 0x247a130c2610535 0x80c160429b8ac6 0x247e40d85108ac7 0x2262493c54f101d)))) (q (q (q (w 0x4ac0b781ed1126 0x1d6a449c045058a 0xd7c2cb829f112e 0x156c3ca82c505fa) (w 0x164244bc04502be 0x20f444b8899884a 0x224e24d84951126 0x151242cc8590add)) (q (w 0x125444988978772 0x24a61dc87969127 0x224e24a88930a8a 0x17c435285d10195) (w 0x107c22a45f182ee 0x219602a88649257 0x57c3df88a10ea9 0x1e8a450c8930b42))) (q (q (w 0x24b626384c908fa 0x1c4c20382f50f2d 0x8ac3e680a70f12 0x16843df827d0f72) (w 0xeb2203c2171126 0x1e5c3ec82f5124a 0xe5a3ecc7b9058a 0xb4436249258a36)) (q (w 0x1e2405783970596 0x146c20f83ad0702 0x19c4364865b0ade 0x183417e892d0d6e) (w 0x101c187817b0c12 0x228449487d90a96 0x126424a8045058a 0x224c2d087bf04fa))))))) (q (q (q (q (q (q (w 0x101e19d847c85fb 0x22a4182460988fe 0xbbc02a82d102ee 0x11ac16583a68cb7) (w 0x15bc2ba851907ae 0x1adc36386c90cf2 0x1540bb85ef0bda 0xb14095815f103e)) (q (w 0x1efc2648205008a 0x92c3aa88930b42 0xbf43b484950a96 0x19e432d87888cf3) (w 0x92c3aa820502be 0xbf43b484950a96 0x1e241fe89128cf3 0x9bc14187130cb6))) (q (q (w 0x1efc162815f0cf2 0x814022812b0b42 0x12542a5824b0eaa 0x196e44982fd0ed2) (w 0x219233cc3fd0e25 0x131c28846c5840a 0xb2c1b7847b09ee 0x1a8431f8305060e)) (q (w 0x17bc2f986b70ce2 0x1b0434b805502ee 0x9d414081990bf2 0x81432d87a30d8a) (w 0x92c0b7875503a2 0x1214095815f0a96 0x1edc24c804505de 0x224c2d087bf0e7a)))) (q (q (q (w 0x24a424a82fd0ed2 0xbf614182c082df 0x5ba24ac3e30b71 0x19da0b7c8930b3e) (w 0x148423644998da6 0x1542f845b9845a 0x17c602a81768bdf 0x15222f9c8530a21)) (q (w 0xee42a4463f8776 0x1a5e1b983068cb7 0x1612362c0790129 0xf8c1ca47d989ce) (w 0x126624c86d0903f 0x1282368c6b70dad 0x40a429c4a708ca 0x13ec0d6486580d6))) (q (q (w 0x22863ed867a9127 0xe5a454c41b0755 0x1ef2489c2d10ffa 0x10942ca49298a9e) (w 0x24be1658480925b 0x153c1f188c90ae1 0x1b1c34248c98152 0x24ce09882409263)) (q (w 0x141249ac40d08a5 0x236c182493786c2 0x24e60e3810291b7 0x13ce27984f51039) (w 0x144449dc6b70d41 0x139c264848d0d0e 0x1f24288493d88c2 0x250628c848a927f))))) (q (q (q (q (w 0x250e1cc88b90ae5 0x11aa33dc6b70cf5 0x1b443434945906a 0x1a2635286888da3) (w 0x116a32ac9310ca9 0x100422e4931883e 0x10541f98456928f 0x252e264856e9293)) (q (w 0x152a33ec6a50cf9 0x24ec31d494d894e 0xdcc18485170c77 0x1f6c35a405380a6) (w 0x253e29b85710fb7 0x1fbc3e049518a9e 0x25561da890892a7 0x255e016802f0481))) (q (q (w 0x1dfa499c0a31265 0x79c417495989ce 0x256e02084a0905f 0x25762b687e50a2d) (w 0xc224afc52f0471 0xdcc18449618596 0x259619a845c92c7 0x25722d8c5b10001)) (q (w 0x10741d8495d8a9e 0x25a610386f692cf 0x15c24b5c0790225 0x56411e496d87c6) (w 0x25c6409858a92df 0x207a4b9c4610919 0x238411e49759092 0x1ad649d86b491c3)))) (q (q (q (w 0x166249dc4e70a21 0x132444e497789ca 0x18b6317862c92f3 0x25ee36d82bd857a) (w 0x15c24bec3730a2d 0x1b442c5497f8a9e 0x1a1e35b86869303 0x207a35bc3fb0741)) (q (w 0x119424e49838162 0x261e2a78586930b 0x1c224c4c843057d 0x12024c5c7ab0506) (w 0xabc2ca498d8a4e 0x1e824c7c89b035a 0x71c0ae499185a2 0xda42d349938066))) (q (q (w 0x264e09489928b4f 0x159a111c12d0445 0x13042814567898a 0x140626085008a07) (w 0xb9a17fc2c505fd 0xb1c1c642e78586 0xba616182e8871b 0xbb2175c2c305d5)) (q (w 0x130428242ed8586 0x138625f84e08a0b 0x572271c4bf09c5 0x4a40ad415d8252) (w 0x276134809c82b7 0x24da134c129105d 0x12dc26b482f8982 0x59e091816689af)))))) (q (q (q (q (q (w 0x13da0a0c1210281 0x12ec23144f78972 0x50e090814288c7 0x18fa0a2c1210289) (w 0x12fc0c8463f8b42 0x14e10380528323 0x1692103c4b909e5 0x16bc00044f38242)) (q (w 0x62d480008b4b 0x6622d4c5f70331 0x17f40cc45af8bf2 0x78e30181e28333) (w 0x96a2fbc61b04b5 0x190c186425b8c3a 0x17f6322830c8bf3 0xc32301c6490619))) (q (q (w 0x1934186461b8c96 0x1876327837e861b 0x118a1bfc65106fd 0x19cc23146438cea) (w 0x1916355852488c7 0x17da292c6ad0a49 0x1b1c12d45f78da6 0x1916363864484b7)) (q (w 0x78a2e3c6a50b8d 0x19c42e941e38d4a 0x177e31785de8ba7 0x1a522e4c62f0b91) (w 0x1afc2d4462f8d7e 0x17e635f85f88b53 0x2231c6bf08c5 0x1b042d740018d82)))) (q (q (q (w 0x17f636085fc8b5f 0x18722f1c6af0bc5 0x1a6431a461d8d5e 0x66634c81988c6b) (w 0x1762301c6990c05 0x19b431845d98cda 0x192633686628c63 0x1692325c66d0cd5)) (q (w 0x19b430d45a58cda 0x176e31085da8c37 0x52310c7730029 0xb1c00a4317862e) (w 0xb0e1618014858f 0x52162c2c50029 0xc4400a42c98592 0xc7618e80148623))) (q (q (w 0x52326c7430029 0x1dac00a464f8ede 0x198e3bb80148ca3 0x52335c7790029) (w 0x1dc400a466d8eda 0x19ce3ab80148ce3 0x5233ac6e50029 0x4c18f40158e02)) (q (w 0x1a5638e831e8027 0xc7a004c009063d 0x1ccc34a400f801e 0x18863998620863f) (w 0xb2204ec12d0139 0x49c32142c9825e 0x118e09384628c87 0x193a326c7170c99))))) (q (q (q (q (w 0x1c84328464f8e52 0x198e39d86628ca3 0x19b2335c73f0cd5 0x1cb4338466d8e4a) (w 0x19ce38d86728ce3 0x5233ac6df0ce9 0x4e42dc40158df6 0x1a5642282c08b73)) (q (w 0x1cda34cc2190c1d 0x1ec4004800f0026 0x18943e3846c8d4b 0x132445782c10a32) (w 0x16d431246ab8272 0x105c210800e8d5b 0x13840e5857c8d5f 0xe9c19d85290d7f))) (q (q (w 0x1b061fd87dd0742 0x1b1e29c88230455 0x210c15d46d3842e 0x13244be46df8a76) (w 0x139c3af46e58412 0x1c7616887a28e03 0x1bfa3a1c209108d 0x15e23abc27d0506)) (q (w 0x1ad428b46bf8d7e 0x1aaa35ac3730a6e 0x161a355c20504fa 0x149c2a684a509ca) (w 0x1db62ab880e8ed7 0x1dbe12089930205 0xe6a3b8c37d0519 0x23cc1cd47738152)))) (q (q (q (w 0x4c423747778196 0xe4c051851f0482 0x213411547798736 0x1652411c8310ffe) (w 0x2d432848438ab6 0x22be295857e908b 0x25ca479c0a50195 0x874136493782c6)) (q (w 0x2656123817692fb 0x14424cbc17104a1 0x5ca4ccc4b70972 0xfda4cdc1230242) (w 0xfde2ae8429070e 0x2824cec5d50d4d 0x2d4069821f0712 0x26562fa8994933f))) (q (q (w 0x14fc4d0c8f70d71 0x269621888429347 0x26524d3c4310b31 0x157c2be499580aa) (w 0xa240cc861e9353 0xcec01d82ea8513 0x102405f83a08c3f 0x26b631d83089357)) (q (w 0x122a4d7c0c10741 0xb024d8c46109ce 0x1a524d9c6bd0c5a 0x19c04b49b584de) (w 0x26e628e8248936f 0x26ee02a82d10611 0x1ee4004800f0cd5 0x26fe263850e937b)))))))) (q (q (q (q (q (q (q (w 0x49c4e0c46d0e4d 0x153c4a549c38242 0xcf401a82ea938b 0x271e05f8103074a) (w 0x161a4e4c5530ae1 0x9024e5c1d503ae 0x26e44e549cd84a2 0x11b24e7c1d503a6)) (q (w 0x7bc0e449d18976 0x5d24e9c12b0982 0x22124eac1230242 0x27224ebc4d305ae) (w 0x1544ea49c984ea 0x2766465856c93ab 0x276e02580ad0195 0x122a4eec67d0d71))) (q (q (w 0x1af24efc34f06a6 0x118423549e18baa 0xca4196847093c7 0x8fc295857c93cb) (w 0x27a6196846a93cf 0x27424f5c26f0575 0xa8c15d49d1896e 0x232e465856e93db)) (q (w 0x11c24f7c03b0585 0x28c11f456b8ad6 0x4c007864e93e3 0x12c0bc49f38012) (w 0x229c35d49f58276 0x268e4d1817893ef 0xec24f7c12913dd 0xc9c44249f9881e)))) (q (q (q (w 0xbbc4fc49fb8646 0x12dc25d846a93f3 0x27f62ab85868977 0x1f0a4ffc2f506d5) (w 0x27b2191c323064e 0x7f42ff49ed84ea 0x3c3364a0183f2 0x280e3c880130012)) (q (w 0x281631187e10b11 0x281e15f886302ed 0x16624cac995057d 0x18b415d4a098a4e) (w 0x281650282ba9417 0x32a506c37d0725 0x25c415f4a0f91fe 0x284616a830492e3))) (q (q (w 0xbaa509c2ef0761 0x28561d083a30672 0xafa50bc0050172 0xb2c1824a19941e) (w 0x1ff63fe83929437 0xce450ec00905d5 0x1a3250fc3a10746 0x227415d4a218c32)) (q (w 0x1ee400989bc913b 0x196431e88c0937b 0x23c63f088f09447 0x28961c083b70741) (w 0x202a513c6db0b15 0x16443dc4a298b36 0x4a411c4a2b898a 0x13045154a2d825a))))) (q (q (q (q (w 0x28be295823c9457 0xeca518c63305e5 0x14b42504a3385de 0x30400a4a358766) (w 0x1f1c2354a37817e 0x28ee05c82c49473 0xa0426888cf0581 0x28f63f882c0919f)) (q (w 0xc7a51bc0b9146d 0xb24162812d1116 0x12740f7890c8593 0x58c5034a3f8942) (w 0x290e0f885029483 0xafa522c84310de 0x159a42bc54f10ae 0xe2416343cd879a))) (q (q (w 0x29262a78584948f 0x24a525c06d0205 0x1cc0464a4d80f2 0x294631b82f2949f) (w 0x134e16784d308d5 0xbaa529c5e30281 0xbcc1814a558676 0xa940b2824894af)) (q (w 0xd341a4848a94b3 0x254015809294b7 0x7fe0ff82c08057 0x14ea52ec1b90281) (w 0x146c4a74a5f8d66 0x5be0b7849e94c3 0xbfa531c583093a 0x1b52532c49306c2)))) (q (q (q (w 0x16842a44a678c8a 0x29ae3e9894a94d3 0x17ca536c59f0a91 0xe9a2f9c4c90a9e) (w 0x26b43724a6f87f6 0x132446549ad86e6 0x146428f894294e3 0x19fc41d83989287)) (q (w 0x250c2b9846b0a36 0x250e16883048733 0x256a539c4c70905 0x9f4538403f807e) (w 0x29d6263846a92b7 0x29de1b084930a05 0xebc1d6835f05fd 0x13a4178848a94f3))) (q (q (w 0x29f6273858a94f7 0x238611e88e102b9 0x11ea4aec4c912b9 0xeba53fc4a708ca) (w 0x2d43264a818702 0x1dce16887729507 0x1612542c4a70a8d 0x118445e4a8789da)) (q (w 0x206e40d850e917b 0x258a414c3b51051 0xfec2c0496380a2 0x1b4636885869513) (w 0xe5a545c0bb12dd 0x118423645b38b66 0x2a0e05d8a82951b 0x2a3e2a787ef0b0d)))))) (q (q (q (q (q (w 0x2a461e083c50729 0x2a4e09181250491 0x1ac24eec9dd0a6d 0x14ca54ac53b0fa2) (w 0x85c1154a9788ca 0xe7c01c83a09533 0x2a761f189149537 0x1ffc1c94a9f8506)) (q (w 0x8ec10f89ee9543 0x161a4f7c3a50482 0x201c1c948ab9156 0x2a8e0f98112900f) (w 0x28e43594aa58b2e 0x46c22a4a398a76 0x14ec4fb8304954f 0x2aa6210859693ef))) (q (q (w 0x2a8629d8aa10d65 0xe92555c0b10455 0x10942cb4aad88f2 0x2ac6204857e955f) (w 0x16842ad82b11259 0x2ad61ba845a9567 0x2ade1d6835f075d 0x289255cc3b91011)) (q (w 0xce41d14405880a 0x19f42374abb8742 0xa9c2c34abd8c16 0x2b062538544957f) (w 0x17c2561c3d708a9 0x2b1615f86270526 0x116a563c59f0a89 0xbdc1d84ac98236)))) (q (q (q (w 0x5b41b285049597 0xec4566c4a1093a 0x2b3e17d83b912ce 0x1f2623587c90a1d) (w 0x1512568c11908ad 0x1f763ee8a6f08ea 0x290e2c88a430b29 0x1a34537c6190b19)) (q (w 0x2b5629483ac95a7 0xe824b2c9650b01 0x109422c4ad787fa 0x2b6e1c283a095b3) (w 0x11fa56ec1cd09c5 0x10544254adf88ca 0x2b8e15382b895c3 0x1f9a3f4c2170fd1))) (q (q (w 0xe0445447e7850e 0x14a42bc4ae585ea 0x2b9e1988335073e 0x228a574c06d0201) (w 0x46422a48a38502 0x10945644aeb8802 0x8241b985149593 0x2bbe0e584e295db)) (q (w 0x152a578c3870759 0x21b43134af38956 0x2bde102851495eb 0x8a257cc27d0ae9) (w 0x18645134afb84fa 0x22b61c388ac944f 0x1f7a57ec3fb073d 0x2bfe1fd87df8b3a))))) (q (q (q (q (w 0x26ce29f82091365 0x8fa580c41d0b21 0x4c3284b03852a 0x2c163c1800f0012) (w 0x291a4bec2af12f9 0x291e1d883ad05f6 0x204617d80731021 0x2c1e200806d01f9)) (q (w 0x92452c82a10c1d 0x2c2e0f585049613 0x2c3619683c10619 0x2c3e15582ad1039) (w 0x56a588c3bb0a89 0x132451c4b138076 0xfc41c38ae09473 0x37613280dc95c3))) (q (q (w 0x996294859d1259 0x15e40e5825d0359 0x1a641154b158afa 0x524106818e8d33) (w 0x1374240414980b2 0x7cc1b48502962f 0x1634308899a9633 0x2c6e168846e8c23)) (q (w 0x2bee090812515f5 0x192308c2050c21 0x139c3954065865e 0x13c1018a18963b) (w 0x266c46e89c28407 0x1c5439382050992 0x2c6a46ec4ab094e 0x1c9c4cdc1270242)))) (q (q (q (w 0x2c7e29f87349387 0x32a590c2830dbd 0x16324f0c53b13c2 0x2c9639e8b23952a) (w 0x2a4c39e829f1349 0x269609281230b1a 0x1cf2593c5310479 0x2c9439a46118c22)) (q (w 0x49409185a10b3a 0x2a544d28722964b 0x136c4e049a5964a 0x7244c78a29098e) (w 0x163439e84251566 0x49c397811f024a 0x1f1c4d28735164a 0x5d42f587d10bda))) (q (q (w 0x2706090812300aa 0x1c54125865b0e45 0x2c944d287351382 0x27062568546934b) (w 0x23b2514c00905d1 0x48c2c64b2582aa 0x15c4084b29824a 0x2cae19583029023)) (q (w 0x18424c0c9810919 0x48c46e85450b3e 0x1c544d28739024a 0x259a308c3b90496) (w 0x1634247873d05de 0x49409187d10d06 0x17ac47a4b2d824e 0xee4308872b165a))))))) (q (q (q (q (q (q (w 0x92c38a81210246 0xa9c30a85868c23 0x494091854f0b1a 0xba230ac9a50e72) (w 0x14a41d948f58676 0x29b2596c2ef0b32 0x2cc63088b2f8772 0xee42a588dd1639)) (q (w 0x1ce4598873d0c2a 0x18463918611134a 0x275230ac59f0a8d 0x139459648dd91ee) (w 0x49c091848d091e 0xcec51441278862 0x12a40a7847f08fa 0x269638f899b0e4e))) (q (q (w 0xeb41d983b505ea 0x1cbc29385290ac2 0x6b40a482e89453 0x11fc135847d0676) (w 0x169c4cd8727029e 0x126c089810f0e3e 0xed424b82fb0926 0x47c1d683b308a2)) (q (w 0xe1c4d2411f8e5e 0x13e4397852d0702 0x52408f85948293 0x10c4514859909f6) (w 0x275438a81270e56 0x1cf4549829f0e46 0x1ac434186191652 0x1af42fa86b30f8e)))) (q (q (q (w 0x47e30887350a76 0x127c093c3611205 0x1c644188afa8293 0x1cd452f8497823e) (w 0x1cd441288fa8b4f 0x1c9e137883e8c23 0x1cae1a181cd09c1 0x1c62397c8dd0c15)) (q (w 0x15f239ac11f11f6 0x168458848dd8806 0x16341e586129337 0x1c6409081250246) (w 0x82c36243cb823e 0xd661ac845c934b 0x275619683250a2d 0x9ec051882d0df1))) (q (q (w 0x289405183ca9453 0x205c13d86f90812 0x222430984970e72 0x47c38c81250246) (w 0x1fe439e43cb8e46 0x1c8c1db83810796 0x22242cf873c8797 0x47c38c81230a8a)) (q (w 0x270a091c6050fa2 0x125e1e5871f095a 0x125c39183b90245 0x182c33e872f0e2a) (w 0xf2c39a871e8247 0xf2e58f81238246 0xba224bca951101 0x1acc1e546f98076))))) (q (q (q (q (w 0xffc4b247159062 0x123e509848e8e5f 0x1cd61c083b50d6d 0x14ca2d3c1230b4d) (w 0x9ac04e80d70ace 0x23ec1da871e84d7 0x1c8c1e586bd0b76 0x1ce21e5c11f0e32)) (q (w 0x48c30845a78b4e 0x8b2091c11f0e32 0x48409282291452 0xe0408f87190796) (w 0x1c5439181230e3e 0xd0c56e411f8b4e 0x48e1998ae68243 0x2c32092c11d160d))) (q (q (w 0xf7c4eb43cb896e 0x184610088ce8b4f 0x17602e800300bd 0x17e108819b0425) (w 0x27ea108c385142d 0xf7c1914213864a 0x47c05285a48647 0x279c2948aac814b)) (q (w 0xa54204857d0b02 0x187c1d24715817e 0x20ac4f385810a52 0x187e20480bf052a) (w 0x160438cc72b0205 0x14f441186b28e3f 0x1cae09f822c8e47 0x160239cc59d10dd)))) (q (q (q (w 0x2af4116473d8676 0x20ae1de8456845b 0x75443fc87f0919 0x11dc17541d783ae) (w 0x1e744f944778076 0x23ee265846a919f 0x28ea4b2c51f059e 0x25e416049c38182)) (q (w 0x279e27d859892f3 0x224a43cc8791295 0x115a449c4a50982 0x100c2bf435986b2) (w 0x27ee20e83b293e7 0x285e0e981db0a29 0x2bf2514c51b150d 0xf141bf4a3b876a))) (q (q (w 0x297e140857086ff 0x291a543c0410761 0x2a4e0088005083e 0x11b419584cd1039) (w 0x432195c11f08de 0xb641cb4a958236 0xaf615e86ce85b3 0x223e5c2190f95)) (q (w 0x1aca556c37706ea 0x81a55ec53b110a 0x47c0004207823e 0x1dc608f87708003) (w 0x16aa2d8c11f0b61 0x47c2d245ab823e 0x17fe08f85fe8b4b 0x17ea300c11f0c01)))))) (q (q (q (q (q (w 0x47c2d445fb823e 0x16be08f85ae8b53 0x20720ccc11f0331 0x47c500481d823e) (w 0xa2608f82889403 0x183a146c11f0519 0x47c584460f823e 0x2b9e08f8b0e95bb)) (q (w 0x59a08fc11f0d31 0x200a2f4c5a50bd2 0x282c36d4699815e 0x2bee2d285e49417) (w 0xee45344b078286 0xb041508a009613 0x14842464b0d8576 0xce619c873c961f))) (q (q (w 0x1cf605780a70e05 0x7360e681cb0205 0xf9a46dc8db08d5 0xec258ec5f90cbe) (w 0x2c1a58fca4705fe 0x2ca6114822b004a 0x13b42c2834b0a1d 0x1ae435186b10fc2)) (q (w 0x66c0d28298965b 0x2aae13d8aaa9663 0x1b5a599c2cd0519 0x161c0b98b358526) (w 0x5ce2a784e702c6 0x2cde25f84c50af5 0x129237cc6f908f9 0x57c24f4b3982be)))) (q (q (q (w 0x2cf609c81789677 0x2cfe24f80450939 0xeca5a0c4c30982 0x26840bb4b4385f6) (w 0x58c44049a18a7a 0x2d1e2a787d4968b 0x20725a4c4e70be5 0x58c0bb4b4b89a2)) (q (w 0x2d3e01c82e8969b 0x11ea5a8c4c90a21 0x684589c47d1626 0x211a5a9c4c3097e) (w 0xb444604b55854e 0x2d661fe845896af 0x2d6e0d381a1041d 0x2d76255853f0f61))) (q (q (w 0x1ec25afc8470f61 0x203423e4b6196aa 0x12fc0d581a70f3a 0x18644784b638986) (w 0x14ec478c6bd0d62 0xa9c2cc87b896cb 0x2d9e26084c5053e 0x2d9e5b381f7108d)) (q (w 0x152c5b4c3b91205 0x127c5a0849d02fa 0x13045b387b10956 0x2d9e5ad84c30636) (w 0x2a6a51dc3811475 0x1e425b5c3fb0702 0x6dc2d74b6d85f6 0x15540b3832b0bce))))) (q (q (q (q (w 0x203c27684ef0a32 0x23c4571876d0b16 0x12140fb84b5054e 0x1e745b3840f02e2) (w 0x1f1c35e862d0952 0x2d7435887e10d66 0x10c43dc4b5d96b6 0x2d9a5b7cb6716ba)) (q (w 0xa9c5b24b718862 0x2d9c2078b710f72 0x1304261849f02be 0x2d942a587b096cb) (w 0x13045b7849f02fa 0x2d9c1d48b5b0986 0x5f618d8b6d1206 0x128c4498b5d0f71))) (q (q (w 0x6ac39984c10342 0x5fc24e47338986 0x2d6c26184c10e66 0x89c1cd417d82fa) (w 0xa9c4d387b8844f 0x269e21285988e67 0x1cca5aec0250281 0x1cce26084c5053e)) (q (w 0x2d960db81bb08d9 0x1e440fb8733108d 0x13042628b0096cf 0x2db621887909603) (w 0x1304262859f1131 0x1e4244ccb670f62 0x2d9c3d88b6f8772 0x20c4395860e96e3)))) (q (q (q (w 0x1894138827902ca 0x12d415f86991032 0x85c0be87a703ee 0x11f43b1879d015e) (w 0x12fc2a581810496 0xe0455c472b8986 0x1cac3c1879116e7 0x22643dc8b71054e)) (q (w 0x6841078b670f62 0x178c2fd472b834e 0x15441ec856c96e3 0x2dde13e869496eb) (w 0x7dc5a48b090f69 0x2d6c256879d0312 0x1e9c44c87b90e56 0x22643dc82a702fa))) (q (q (w 0x1540bc417d8f22 0x5f45b387b08e57 0x2266098872a82fb 0x207234dc6010d35) (w 0x12fc23e4b5b89d6 0x2d044864b678986 0x225c3c8490d893e 0x69c260890c912f)) (q (w 0x814562490d8986 0x15ba5a0c163158b 0x8143a74b798a9e 0x2df62d0889696f7) (w 0x252c10b8b451651 0x18642a7827d1146 0x1b543e986db0b76 0x2dea5bfc2a7168e))))))))) (q (q (q (q (q (q (q (q (w 0x2dee4a582b916c6 0x130424f815f1111 0x2dbc2a54b818986 0x2e1639987909707) (w 0x2d2244bc59f112d 0x1d3c15387a7040a 0x2df43da824b121a 0x2d2644b87b91706)) (q (w 0x2e045c3cb7f0f4d 0x9f44a586cf0c32 0x1ee42a78b490ec6 0x2d265be87b5112e) (w 0xa9c3d3820502e5 0x1ed4125890d0e9e 0x225c3dc8b8316fa 0x2d243ce8b670262))) (q (q (w 0x5ec24f8b8682e7 0x2d9c0b9876316a6 0x225c3dc8b490f3a 0x13045be87b51706) (w 0x196c3c841738986 0x144415a87d48cb7 0x1f4c34e86d91296 0x132434286830d12)) (q (w 0x208a44bc54f09ce 0x154440e490d815e 0x2d4e2cf865a9693 0x143a32dc5a10cb5) (w 0x1f1c351846b0602 0xa9c5a386d50db2 0x1ed426488971362 0x2d4c3dc84e70cb6)))) (q (q (q (w 0x12b43d3879d08c2 0x196e0b9874f0956 0x20725a9c2150491 0x203a5b3c4cd0996) (w 0x1ee42a787331072 0x2c241dc87b514da 0x20e632d82050f22 0xa4c2ff89f50b49)) (q (w 0xafc2f9862709de 0x25e413a82810e66 0x1e4458487b50a9e 0x81425a8a6d0f72) (w 0x25e65b7879d0cb6 0xc6c262859f1485 0x1ed4153885696df 0x196c10287911612))) (q (q (w 0x129c5b787b90f4e 0x20e4207817312f2 0x20e650782c08cb7 0x12fc26284030af1) (w 0x15b445c88b492f3 0x225e44b89b096df 0x15043dc8b6d1455 0x1dca515c1730cb6)) (q (w 0xb043c186250ffe 0x9bc1eb83fb0e1a 0x131459b857912f2 0x5cc32d8541097e) (w 0x29061538a4092f3 0x2db6306883b0ee5 0x85c20486990f05 0x92c3b18299054e))))) (q (q (q (q (w 0x15e451581ab0342 0x2cdc13784c5097e 0x6860b9865b0a82 0x6843a7820512f1) (w 0x1e9c02a8a4092f3 0x8144bc879d094e 0x28ac0b981a10e9e 0x1e9c5bf87628343)) (q (w 0x196c0b984ab0496 0x196e0d087b51456 0x16aa4bcc2bd1295 0xafc313829313ea) (w 0x25e413a82810bf6 0x1e7415385f309de 0x153c0b984b5094e 0x81451581a10f6a))) (q (q (w 0x17c20b9c65b0e9e 0xa9c0b18b47166a 0x25ec5a34b35840a 0x5cc59a87a692f7) (w 0x6843da865b0e9e 0x10c17f41739456 0x196e16883968343 0x1202515c04d0b55)) (q (w 0x6dc2fd4b7d8262 0x3242d588270456 0x5cc3d884b5009a 0x29742354b81842e) (w 0xb444114a5d88de 0xed422a4b83815e 0x2e261fe8b87883e 0xb445c5c3d91419)))) (q (q (q (w 0x4d40fe8178971b 0x4ec16d846e971f 0x1c8e05787229723 0x27ca5c9c2a313f9) (w 0x2e5625f84c5052a 0x1d3c102817316c1 0x2e5e102887a96c3 0x2e6629f86bd0c5a)) (q (w 0xc225cdc4ed0a29 0x2e543b14b9d80aa 0x81428b4b9f8e1a 0x2e8e10282b89743) (w 0xa7c26084c5134d 0x18b415f8b610f72 0x5cc3d8853f0d7a 0x15b23a7c74f040a))) (q (q (w 0x2d7a4d3c5510782 0x9dc2b74b5f82e6 0x9bc2c042778aa6 0x1e443998b5e96c3) (w 0x2e962ce8b0096bf 0x16bc2f3816711e1 0x1f842c5876d09ce 0x5c425a853b0d62)) (q (w 0x8040b987b10e9e 0x2e943dc873303f6 0x12d63da8b5f0f22 0x2dea3ecc54f0fb1) (w 0x252c3b1879d0952 0x23a2478c74f0f9a 0x20441cb86210146 0x28e437883d70a3e)))))) (q (q (q (q (q (w 0x132416886e50ada 0x18860b987b10e9e 0x18843ce84a916c5 0x1d8c3868119133e) (w 0x23c4137827d0506 0x1af42dd862d0e9e 0x1a8c35987d30ffe 0x5cc3d8853b0d72)) (q (w 0x23a61688a388c43 0x57c24f84a90f3a 0x188428e85190492 0x1af430c84c30982) (w 0x1d3c0b987b10a76 0xbfc22189668983 0xd401c80030206 0x2c0418d831505d2))) (q (q (w 0x118447443158232 0x1e7440684808637 0x1d8c38683150636 0xaec137827d0506) (w 0x18b43a784c3097e 0x25543c184c10f4e 0x1ec429d86bd083a 0xc560d381ab02e6)) (q (w 0xc6e14082010571 0x1f0418ac3150f71 0x12d429d86b10fc2 0x2e140b987b10f22) (w 0x2bc0548b9e896b 0x18860fd85fe8987 0x111c0728061012d 0x2cdc2bf870d07ae)))) (q (q (q (w 0x5f425f84c5172a 0x1d8c1388b8081cb 0x46c08780cd01ca 0x1d0c13789cf0de2) (w 0xa9c15982bb057e 0x12d420781ab034e 0x177c2dd86190c5a 0x32c02486b10fc2)) (q (w 0x14dc35e85d50986 0x2e940b987b10f72 0x1b7a066c7b50f22 0xfec2bf826f054e) (w 0x2e943dc80cd0f06 0x1ec425f84c50f22 0x2072066c7b502e6 0x16bc2f340e583f6))) (q (q (w 0x69e14f82ba82fb 0x1e0a0d5c4e7151d 0x12d420789550982 0xc5225ac733019a) (w 0x1f8425a87a7168e 0x33439985390d62 0x3363c881730f62 0x17fa0b3c17d02cd)) (q (w 0x1f520b9c2a90546 0x2f4303417d9282 0x12d628c848c862b 0x145a25fc2d30735) (w 0xd2c28a44c18376 0x2d432744c386a6 0xa0c4b644c58176 0x181e2ce88428bcf))))) (q (q (q (q (w 0x2922378c3c11419 0x19841f5470d86a2 0x46c37b46038c06 0x1cce2a8894e8cc3) (w 0x196a26ac4d50add 0x154c2b7474f8ffe 0x95612a86a88ec7 0x145a3c1c3251739)) (q (w 0x12f448c47918412 0x175432b479d896e 0x9e409e822e8f4f 0x1ed6057865a8f63) (w 0x1d8a26ac28109a9 0x940bc47b984ea 0xd44287480d8036 0x6d40bc48e98692))) (q (q (w 0x2506277858a91e3 0x4e410b813309e5 0x253e039804689e7 0x191a196c32d09ad) (w 0x1c1a4b6c3df07b2 0x27543014b018806 0x1ce24eac4c30782 0x136c0ad4b3789f6)) (q (w 0x2d8e2638b7c96bf 0x6b25bdc34b0605 0x33443841ad819a 0xa3e066828e90e3) (w 0x21d2466c0cd1199 0x3341344875819a 0x72606681c884d3 0x224c7c0cd131d)))) (q (q (q (w 0x3340074009819a 0x4e0668012801f 0x287a357c0cd0d5d 0x33450e4a1f819a) (w 0x2c560668b14943b 0x19ca066c0cd1559 0xa942ff4aad8012 0x2e0616884ba96fb)) (q (w 0x15fc1a181cd09c1 0x2e162ad82950206 0x19a2331c0130cc5 0x3c3384b958332) (w 0x2dea5cfc0090026 0x3c5564b7b869e 0x4a411e4aad8026 0x4c3264ba5825a))) (q (q (w 0xac40d64ba78012 0x2eae033803c9753 0x2b7a5d6c51d0451 0x3c3314adf8952) (w 0x6c415c46638012 0x17fa5d7c2291652 0x1d9a5d8c27104f2 0xa0c37e4bb3815e)) (q (w 0x11be230846e976b 0x143c28a820109ad 0x2a961588aa4976f 0x13825dcc11908b1) (w 0x40c2bf806b00da 0x279e15889e689c3 0x1fd25ddcaa5131d 0x9d436f4bbd851e))))))) (q (q (q (q (q (q (w 0x2f062648470977f 0x23256fc14f15bd 0x16745de4bc380f2 0x1ac06a81ac977b) (w 0x3fe147810301fe 0x8a25e2c1c50b01 0x2ef25e3c279027a 0x16742128403154a)) (q (w 0xdd41bb8662977b 0x2e9e0078ba69793 0x2c1e0148279160d 0xa945e5c1fb108d) (w 0x2cce1698b32979b 0xc0a5e7c0ad0b61 0x13bc2c34bd1864a 0x8a60dc822897a7))) (q (q (w 0x2f562c385090571 0x9f42b788a502e6 0x272c15c4bd78a9e 0x2f6e277851097b3) (w 0x12825eec1b70285 0x20bc24f41498292 0x1c3a5f0c4a117bf 0x12b42a54be38152)) (q (w 0x2f9e054871297cb 0x26b25f4c3290c05 0x4424d6c2d100a2 0x166c3fa4beb9632) (w 0x23762d088dc8feb 0x252a32ac6551361 0x14437947e58fca 0xdd41bb86a49363)))) (q (q (q (w 0x6b444d897c97db 0x2fbe26d81ac92fb 0x25f25f8c1e70225 0x1b344ec497d919a) (w 0x132432c883b0cfa 0x23d423e4bf3916a 0x195632a839697eb 0x127a5fbc62d0d4d)) (q (w 0x29c25fcc58709ca 0x20ec36686590cfa 0xc32538c2d1072e 0x6c42884bfb979e) (w 0x11f401c88f497fb 0x299c4fe48f588fe 0x25ca533c5570436 0x51c0d649739442))) (q (q (w 0x233411d8241043a 0x13ac0b2848c9443 0x2d2e2678b4a891b 0x2ffe1f984010025) (w 0x2fca4a2c9450725 0xd342884bf385a2 0x7ec15f434d8a2e 0x300e27f85989803)) (q (w 0x21d2602c11908b5 0x7c41474c0785d2 0x302e2ad892c9813 0x1ce2606c40315a1) (w 0xb444a24c0f89f2 0x30460288306928b 0x304e1f883ff1559 0x93a5ecc2a917b1))))) (q (q (q (q (w 0x7ec5ed424f844a 0xae4284891897b7 0x1f8431286cf0b0e 0x305630288310b76) (w 0x2c642cc4c178456 0x16ec5d74c198226 0x7342714c1b8c5a 0x23d423f847d0676)) (q (w 0x307e0148822983b 0x138a3bac7751555 0x306c36d4c218386 0x30961c68a969847) (w 0xf8c55587f715f1 0xf7c1ec881c984f 0x11a623483969853 0x260a615c6a315d9))) (q (q (w 0xabc45f47758eea 0x1441048838917f 0x2b462128ad09307 0xe5c1ca82cd0c05) (w 0x30be03c81ac985b 0x30c6106820b0359 0x238a619cb710285 0x2c1e057822b160e)) (q (w 0xa8461ac2a50c1d 0x2df61508b7c986f 0x202a61cc26f0205 0xdc4301480b89b6) (w 0x195616886549877 0x116209bc13709e5 0x220a1afc35f06ae 0x13ce27e836506d2)))) (q (q (q (w 0x156c2c983651085 0x49e0938a3e8b27 0x8ba619c1b71865 0x1c9c2dc4c3d8b76) (w 0x202c4c745b9845e 0x1c9e42182b10392 0x6b2405c99311a5 0x2d7c23f48d380fa)) (q (w 0x2f743e6499388f6 0x204c4774b5f918e 0x23be15388170576 0x16242c282a3040d) (w 0x16161578ba8840f 0x24025d4c4031029 0x12bc56345038a06 0x24fe49f8a8c9203))) (q (q (w 0x25c04781e9041d 0x2a362af8bee83d3 0x2f7626c840b0af1 0x260436d852114dd) (w 0x2fbe00181269303 0x160261fc3350d7d 0x2a36147857d151a 0xa62281c5930a05)) (q (w 0x30fc2bc429984ba 0x30fe2a688208b27 0xa3c0d684df0b01 0x264e17489929883) (w 0x15441c4c438006 0x136c5e288ec9073 0x2f1610b8aaa91db 0x2d6a622c1fb1761)))))) (q (q (q (q (q (w 0x13e43eb4b5b89d2 0x27c1e9838c988f 0xa9c402822a813f 0xed45b543d3842e) (w 0x2dae08c8b88900b 0x2ef2510cba51441 0x13e42794b898232 0x2d2e25b8b4a89e7)) (q (w 0x2d6a5b3c4b716cd 0x5940eb4b5b8972 0x299e1558a6683af 0xcaa4eac99913a9) (w 0xc52a432b93a2 0x14c41d2847913de 0x102411d852b0afe 0x11e614a80bf0482))) (q (q (w 0x2c5230fc7150c3d 0x1c9a38ac843166e 0x260453e4727884a 0x27541cd498189ce) (w 0x275602880ca93a3 0x207234dc69b09ed 0x2a437d49ef8aaa 0x10cc1588c02977b)) (q (w 0x129c27c8a628867 0x2a437e4c0388ca 0x312e1ba84589893 0x27ca4b8c4ef12e1) (w 0x100c38c81031016 0x313608c880b852a 0x1f525f8cbf11105 0x289c52c4c4f896a)))) (q (q (q (w 0x1c22513c2a709ea 0xcc41744c518152 0x7244d481ac98a7 0x6541388b289353) (w 0x20c43e385b89653 0x25c42ff45b98272 0x25c6138827902e6 0x1ec4117813f023d)) (q (w 0x25c662289708f63 0x115250dc2ef1435 0xe144164c5586ea 0xdc1d3482d816e) (w 0x3166172891118af 0x311615d8c45057d 0x2f40814c5b82e6 0x1ec08940bd80ce))) (q (q (w 0x79c0d64c5d8846 0x31860fd87b098bf 0xa3c036820b1499 0x5ce100817298c7) (w 0x31961fd84030e05 0x1daa630cc610571 0x1ec23b5c52717be 0x188415f47b19762)) (q (w 0x17fa310c27304fe 0xb025efc27304fe 0xbaa0b9c2bb02e6 0x109438a4c678662) (w 0x2ec238ac55b0b3a 0x5ce62d81730326 0x2c120c9c0b71239 0x6c4160491d86ea))))) (q (q (q (q (w 0xf4a62dc279045e 0x932634c2790402 0x15345fc4c6b8956 0x4c1614bf98a4e) (w 0xb9416f831f001e 0x15741c188d498db 0x8144c448d58812 0xfec38a49898a76)) (q (w 0x31c606c801298df 0x31ce01a8031011d 0x1b8207fc11701fd 0x23a63ac2050412) (w 0xbac57e4c7780e6 0x24be263892e98f3 0x1cbc63283591609 0xe7a397c26f04f6))) (q (q (w 0x8c0a14c7b8706 0x156c1588b148047 0x31fe294839e98fb 0x31e2640c0a71531) (w 0x31e629483fb1536 0x295457ec52915f9 0x304641ca890afa 0x321e1fd8c85846a)) (q (w 0xfec2c9812318f1 0xeec1fd87dc8247 0x15f423a8afc8fbb 0xeec4cd83fb1512) (w 0x2a262108c0e88eb 0x2c3257ec07f06d5 0x7e415f4b0d97be 0x2c3658682a503f3)))) (q (q (q (w 0x15f20fcc2a903f1 0x28b438d4c0f98fe 0x26d610289b4945b 0xb0415d820116f9) (w 0x102438c8ab098ff 0x12e02588f28e33 0x31fa479c9770a21 0x2ac60fd897797be)) (q (w 0x31fc5ef82a51801 0xc0c00f82dc9803 0x18408142dd860e 0x322613d86de80c3) (w 0x11aa4dfc9bf08f5 0xcc423d4c8b8052 0x46c3704c8d866a 0x167463e8264991f))) (q (q (w 0x31f61c188d684cb 0x1b7a508c04d1421 0x2ca25d8c5a51762 0x8a449d42198432) (w 0xa22114c20104f2 0x241c2d2493b96ca 0x241e2ff80a5814a 0x1b024cdc4af1335)) (q (w 0x2f7c15d4b29990e 0x321e153875496cb 0xb441168523106d 0xee456348378272) (w 0x1f6e3ed85389923 0x324e1c083b50755 0xe5264ac37b0765 0x584307486990d2)))))))) (q (q (q (q (q (q (q (w 0x32662638918992f 0x305e2a78217182d 0x18a62ac42318a9 0x243c24e4063865e) (w 0x1fdc2b9432f893e 0xa1c05883e30456 0x243e2ce8a448ae7 0xc4c522c31906f1)) (q (w 0xfc422b811b08a6 0x32764ee89e29937 0x1aec4538a33060d 0x4641fb882a9467) (w 0x20ae46a83f10a6a 0x15f42bc890507a9 0xfc42ae877b0706 0x25841d2482b9056))) (q (q (w 0x278435d80a3114e 0xe0c37480510a76 0x44a1d2c36d07e2 0xe9403c86df053e) (w 0xfc42be826f08b2 0x82416043a58aba 0x46c4d986e8920b 0x1c940e4826f074a)) (q (w 0x1dec2ae83f10afa 0xa9c3c443a59056 0x208436f829f1086 0xfc42ae83a5076a) (w 0x16cc3ae43a59936 0x7c415948219186 0x4b409785329057 0x25863e389e29087)))) (q (q (q (w 0x20824d9c2d113c5 0x16e63ff87c70b72 0xbfa64fc8eb13c1 0x28ea650c357001e) (w 0x3c009831f0586 0x328e1bb80cd160a 0x326a55ac41b1569 0xfd463e4c9b882a)) (q (w 0x13e417a849c87eb 0x32061438c8098fb 0x1272303c41d0c0d 0xe7a652c465094e) (w 0xe82653cc6d07f2 0x2fc41449c39386 0x1fbe3f789ce9053 0xa7c15386070cd5))) (q (q (w 0xa9c2a789788cd7 0x1b244ee88ca939f 0x10641d248019002 0x180434984d6874b) (w 0x1a4e253847e89af 0x154e2a985511695 0x6424eec27d0571 0x326424141918062)) (q (w 0x8bc11581310a3a 0x2e743a04b4b84fa 0x196a64cc7591186 0x1c92654c8370a3e) (w 0x166c2814cab9612 0x2d263b18b48995b 0x2baa657c3811085 0x340a44aeb86ee))))) (q (q (q (q (w 0x2f420a4c12f0256 0x143416e4bd18652 0x156c65742dd8992 0x1fce3f98412995f) (w 0x115239cc41d0e71 0x8144e74cb186ee 0x296c17883029967 0x32d626c848094b7)) (q (w 0x19d265bc387063d 0xd5c17f4cb99496 0x32ee530839485ff 0x32f6137827d1459) (w 0x138c09781290c11 0x2bd415f460988fa 0xbd465b82c895eb 0x340038011094a))) (q (q (w 0x1cfa164c12f0256 0xe0453c4cb7854e 0x4a40ce860894f3 0x28dc11f4609825e) (w 0x2bc6544cbf8e36 0xb3426787c29953 0x2ef4581871a9983 0x4a409680a3015e)) (q (w 0xa9c656873e9607 0xe9a5dec1a3053e 0x28c05386fb07fa 0x255620e8954995b) (w 0x127c661cac7105d 0x1282662c4a710a6 0x4bc095849f1986 0xeb2661c3b90346)))) (q (q (q (w 0xee42cf841d0fae 0x18e428f874e998f 0x1c8416888c111b6 0xa0c11f80a3146e) (w 0x34094812d04de 0xa9c2a7897900aa 0x1aac38d8cc70e7e 0x23023a7c2050992)) (q (w 0x236e10282d115ea 0x30c19c80f508b9 0x101451d8b290246 0x1cfc15388db0ca2) (w 0x1684164873907fe 0x29943a7873b1956 0x330c255864d05de 0x68c1dc8cc50c9e))) (q (q (w 0x1c008812b025e 0x106c1d84405801a 0x259c0d185050e9f 0x4ac09784a50772) (w 0x2fc14e4405880a 0x4b40ce8a2d047a 0x236e38d81a90252 0x1cfa202c4050e49)) (q (w 0x8140b1893d1202 0xeec46d824b0c9a 0x1c00884050ce2 0x89439d8467001a) (w 0x259e1dc872491b7 0x67414e80c5047d 0x4a4003812d0022 0x259c48049798352)))))) (q (q (q (q (q (w 0x8140b1893d0e7e 0x19c4233824b0c9a 0x340038011080a 0x153c3f285109203) (w 0x1c923f2c4c909ce 0x19ec4d9493d965e 0x153c4a589678d92 0x240465e893d0e7e)) (q (w 0x101433888db0e42 0x132400680070022 0x19f44d948db8e76 0x19c413e87cd0c16) (w 0x240600680070022 0x194442183810e49 0x1c20284c91202 0x32b249ec011001a))) (q (q (w 0x19ec11589e30596 0x252c36786c90b76 0x19441dd893d0a9a 0x101433882171202) (w 0x1c008827d0992 0x1cec46d8673001a 0x236e00680070022 0x19cc13e80af1071)) (q (w 0x1c39082050e76 0x25a480c011001a 0x24f6174833d0662 0x138c0908335012d) (w 0x299608e893d0902 0x189c14981630be1 0x1014338856315eb 0x25e45328675040a)))) (q (q (q (w 0x83c02d864d1202 0x1ca40d18609095a 0x674094812f11b6 0x25e600680070022) (w 0x8fc05181630bdd 0x4b4480897904de 0x81420286710252 0x1ca430484ad0c9a)) (q (w 0x34003801111b6 0x9f41418cbe9203 0x4a4006812d04de 0x19c457a82c092f3) (w 0x12b43268205080a 0x1ca448089790c12 0x1c008873b11b6 0x8d423a48db801a))) (q (q (w 0xeec2d08b290fba 0x12b444a87249203 0x320a4bcc8db0b42 0x48c061845d01ea) (w 0x93207ac3fb0d82 0x4448080f512f2 0x236c2d08cab000e 0x9ec34c40f58776)) (q (w 0x85c20f8c0d002a 0x19b41dc8405177a 0x236c2d080f50e42 0x44003800d0ce6) (w 0x131c273891e9203 0x15342c0873f0faa 0x215414a84031752 0x10142d08bbd0ce2))))) (q (q (q (q (w 0x2404125864d040a 0x1c00888db1956 0x107c247491f801a 0x1f4434182490a42) (w 0x8fc13782b70c46 0x58c102891f018a 0x2404125864d177a 0x32ac07a866d0772)) (q (w 0x44202867111b6 0x4a40068007025a 0x9bc33586de818b 0x169431082ba81eb) (w 0x1754065804d0cd6 0x1cc429d86bd0c5a 0x1c06287370cda 0x8fc051800d0022))) (q (q (w 0x3400a8129025a 0x19b407a80070022 0x4400680c50e6e 0x6a414e80f5800e) (w 0x4b44f8429d833a 0x1fe465b42b78252 0x1cec1da83811642 0x19b4062873701ea)) (q (w 0x1c008800d002a 0xf8c5308974880b 0xadc2028721091f 0x3d439d829d0506) (w 0x1c0628737002a 0x299200ac00d0022 0x3d6128818b0312 0x19d4394847f145a)))) (q (q (q (w 0x4a40ce89830cb6 0x15a400a8225025e 0x31439083970596 0x1ffc0068011000e) (w 0x31439b853f0d66 0xa760068011000e 0x260c15bc0f50ce9 0x252c3948609145a)) (q (w 0x4a40ce829d0a36 0x15a400a8225025e 0x1cdc29f86b30fa6 0x340088007018a) (w 0xe461c88574853b 0x4a409689f10539 0x13241688800853b 0x1c0628737080b))) (q (q (w 0x183a310c00d0022 0xa7c15c831b03f6 0x3d411e80ef021e 0x4644c182d30cea) (w 0x1c8400a8731025a 0x340088007018a 0x15a40ce841d0c12 0xe5c39f812f0252)) (q (w 0x1d8c2b7851b0a9e 0xa743e986bd0c5a 0x1acc3ff86210e52 0x31439b87210a7e) (w 0x3be0068011000e 0xc0c026836f0ee1 0x1cc44fd82ef060a 0xe5c35d88a706f6))))))) (q (q (q (q (q (q (w 0x14fc35987ff0596 0x4400380c50e6e 0x314c22c423d801a 0x8f42d1841f0232) (w 0xf7c07784c70902 0x4bc0948cbb07ae 0x14fc35987ff0ad2 0x4400380c50e6e)) (q (w 0x1c843108729001a 0x241415b40ef802a 0x182407780a3174a 0x1af431686210e52) (w 0x4bc094819d0a7e 0x1cdc2b48721002a 0x340088007018a 0x3d44ea867481df))) (q (q (w 0x28c29f86bd0baa 0x6743048a2d047e 0x8940978129025a 0x31439b8569002a) (w 0x9bc0068011000e 0x147c51c40f581de 0x1acc3ff82d10cb6 0x1c06287370a7e)) (q (w 0x4b44f8800d0022 0x44327826f0252 0x3bc07a800d000e 0x157442140ef8e42) (w 0xf0c5f440f5870e 0xc7c33883470faa 0x1ca447a84d90952 0xdec1cb83950cb6)))) (q (q (q (w 0x4bc094857f1086 0x1c39d87210e62 0x25a0cec011001a 0x62c0c4806d06ee) (w 0x1cb4272876b0592 0x4ac2a687d50b0e 0x67408e873f0346 0x1cfc20180df01ea)) (q (w 0x1d0c33a873b1752 0x1ffc58182510cd6 0x14ec35887e10d66 0x31439b87210e76) (w 0x8fc00680070022 0x3bc39d8295145a 0x541128129025a 0x3d61fe882881df))) (q (q (w 0x56392801501de 0x153c15388ab15c5 0x4ae1af890281df 0x9ec39d8ba90df5) (w 0x16ec54c826f04fa 0x1c84057853f0d7a 0x5433980c50e6e 0x4b60068011000e)) (q (w 0x28c0538ad70df5 0x14fc35e85bb1532 0x31439b8381076a 0x4b4657873b04fa) (w 0x3400a86730cda 0x324a096c011000e 0xe7c165830305de 0x1cdc29c86bb114e))))) (q (q (q (q (w 0xe041da841f018a 0x19b45b5836d07fa 0x6260068011000e 0x1c8a0c5c83f08d5) (w 0xb2c174833d1872 0x258c1378cb8833b 0x14e435d88a70e46 0x31439b80150ce6)) (q (w 0x8f60068011000e 0x1af4316827d01dd 0x1ac43f086b30fa6 0x19cc096873f0a72) (w 0x1c0628737002a 0xc7a14ec00d0022 0x31c62e819d196a 0xfdc0c481190e42))) (q (q (w 0x1d0c37d86750806 0x4a415982a71912 0x19b40d481a3025e 0x54339812d0e7e) (w 0x31439b829d0e76 0x4a60068011000e 0x1c8406382d10479 0x317418f8377170e)) (q (w 0x19d420183f70232 0xa9c64487430df6 0x19b40d481a30566 0x54339812d0e7e) (w 0x31439b829d0e76 0x193c0068011000e 0x3400880070252 0x561ec8570800f)))) (q (q (q (w 0xb1c162841f0765 0xf7c66040c5800e 0x4b605685a48253 0x128424e81ef0a09) (w 0x6261da839e825f 0xe7a0cec06b01f5 0x4f45d641a387fa 0x2b420d4c8a5050a)) (q (w 0xeec53641ef8b3e 0x3160628a02847b 0x1c18e8311062e 0x12040e28938850b) (w 0x14644a241c5839a 0x213214ec56d0a36 0x1ffc4188aab0162 0x15d43f8885e8163))) (q (q (w 0x11dc1d142b78506 0xddc4de42c59576 0x1f7436042c786ea 0x1f1c3fe42c98776) (w 0x2944bb43118ffe 0xc761638454862f 0x23201dc03b18ad 0x277218fc09706ba)) (q (w 0x14744a5435f840a 0x12741b283aa8747 0xd841b283b08787 0x128617a88a888ef) (w 0x2022304c2eb073d 0x1a52310c3b50702 0x40a335c1bb036a 0x62a130c0fd04c2)))))) (q (q (q (q (q (w 0x24341cb826f0a3e 0x30ea0c5c7ff0f8e 0x1194349467586de 0xe1405c83a08d27) (w 0x11940b78ca4870b 0x85c053880282df 0x1bee14182a70d83 0x1dda391c41f163d)) (q (w 0xa9c4bd4731916e 0x1ff602986e28ed7 0x20061bb83751559 0x139c0b18b0f0b19) (w 0x1b4636889369013 0x2dba414c59f188d 0x1b2433d846b0a3e 0x230c33dc54f0b6e))) (q (q (w 0x30a241fc75d0992 0x273c27682750502 0x210e15382050be6 0x932426c4ed1851) (w 0x11dc48748a9895a 0x1ce4648824d0956 0x1d6c1dc841d14d2 0x26e436848ab8ece)) (q (w 0x24dc346861902c6 0x1b4615387688d1b 0x21fa46dc0030185 0x1cc243fc6190d0e) (w 0x1952398c3d70806 0xec41bd88b705de 0x168420f8ab9181a 0x1d9c5b987590772)))) (q (q (q (w 0x19563ad88ab0ed2 0x1512455c41f08ad 0xee458488a99152 0x168432a875d0eb6) (w 0x2d8442f46558ece 0x174c2dc862b098e 0x1ff22dcc0cb0b9a 0x160438f84c7023a)) (q (w 0x1ff608e845c8e3f 0x32644b1836d0dc6 0x9bc160862710da 0x16e405188b70e3e) (w 0x1d64461875d0e62 0x1d04102874100aa 0x2b042a28b730956 0x19543af875b0772))) (q (q (w 0x20022dcc7670b42 0x195622b845d082a 0xfcc55a84011559 0x93232ac11d0caa) (w 0xb2c0d1471f82e2 0x1f1c17e89e30dfe 0x1a9c34f83810c5a 0x26b437282090eb2)) (q (w 0x1fea0d1c5b90992 0x1f9431287c71366 0x1d5c37f84c905fa 0x134c5a4894a8e63) (w 0x1a0c3e387d314f6 0x118426486230c4a 0x24b42b088008fcb 0xa7c15387691592))))) (q (q (q (q (w 0x8040fd87e50576 0x1b8c32a87570e62 0x1d04255875f0346 0x1d742dc87610e3e) (w 0xe6445c87728347 0x1bfc3ab88b707c6 0x230c4d686e30caa 0x13240d188950eb2)) (q (w 0x68e45485b90eba 0x202231dc63b1741 0x1d043af86d70d0e 0xa9c5a386db0c32) (w 0x64232ac75f0b72 0x54423e847f0676 0x1c7e02683088323 0x1cc6200833108b1))) (q (q (w 0x14a42a28a770755 0x21fc36b47e58b2a 0x2ab23fdc5870db6 0x114095480981ae) (w 0x129c2328ca5093e 0x127c02281e48257 0x1f6c44341e5893a 0x22560a88a4690ff)) (q (w 0x1662454c75712a1 0x1f5c3e7490197d6 0x68e0d185488f9f 0x24361ad83570f9d) (w 0x2e8248fcac11485 0x1f840be492d8992 0x32ea0bec4e70d06 0xa0c06f8849116e)))) (q (q (q (w 0x212465d493787c6 0x24e628d8abe9093 0x10a6214842f1559 0x147c1d582ef0915) (w 0x107448743ab86f6 0x25161798304921f 0xeba4bac059136d 0x258434f497985f6)) (q (w 0x22f63e388bc92c3 0x16da4bdc1b708e1 0x22a43b345b78a9e 0xe045b987650d6e) (w 0xe041d083d707fa 0x26de3808a8e9153 0xe4061800b0e45 0xe7c06f830f0e36))) (q (q (w 0x30e1c083f91152 0x2754371880116d5 0x14dc35e85d50146 0x22a406186ff0626) (w 0x236a061cb730eca 0x10a448448a98016 0x1ec40440c38186 0x24a214c113021e)) (q (w 0xed4061480980e6 0x236e2b08a428187 0x165458a81f110dd 0x47422a49098ab6) (w 0x273e51586469373 0x232a1d4c3a90b31 0x1412465c7c70fa6 0x258428849dd83e2)))))))))) (q (q (q (q (q (q (w 0xcf4174496189ce 0x13244104035806a 0x20863e387ff0eba 0x1ffc16884c90b65) (w 0xdbc40e45b38f8e 0x17c45ce851103b6 0x30840c749f1840a 0x9740e08c5e945b)) (q (w 0x2ac00e88268383 0x1194259491b9236 0x5dc0af84a3094a 0x2e74182850b05de) (w 0x2ce2251c05502e2 0x81457b817709ca 0x28e605387048a17 0xfa2530c51f0459))) (q (q (w 0x1c0a185c3ed0616 0x72c11f43e98506 0xb0a1f6c15508fa 0xa12161c47f1222) (w 0x27da161c2c302b2 0xe1c44549f780aa 0xf605d803c9117 0x2a5241cc2831071)) (q (w 0x2c5a532c0d70832 0x2ec1424a7782aa 0xcf453f4abb816a 0x6942b343438686) (w 0x269c40e4567905e 0x2af2568c92717b6 0x18b45ea4abd85a2 0x246435887e10d7a)))) (q (q (q (w 0x1acc3e9827d0a9e 0xfbc1fc8ba695eb 0x2c3e05380ca9607 0x5ba58bc51d1645) (w 0x87c142416f894e 0x2c8e12081590476 0x2422594c04d15f5 0x2d262018b398b3a)) (q (w 0x12243af84650a15 0xc1c57b8c9905de 0x8142f8805502e2 0x128c244875e8a17) (w 0x2d8c3ae4b6189ca 0x156412a82b896c7 0x16a427b837d0546 0x178431784630bf2))) (q (q (w 0x217a0a2c761028a 0x14440ed8145036e 0x1ac43af846516c6 0x17c435c86a30c5a) (w 0x81435e85f50e56 0xb3416589430eba 0xc1c1b7830505a6 0x15429f86bb114e)) (q (w 0x1af42fa8055169a 0x2d820a2c2050a7e 0x95628885170602 0xe5a231c5070a15) (w 0x18dc2fe8bcf06fa 0x2d34179450b8c66 0xdc41b783010a16 0x51412a84630a2a))))) (q (q (q (q (w 0x1ffc45386a30be2 0x1acc35d86b90bea 0x1d84102853f0d7a 0x51602a8535071e) (w 0xa0415c81b50add 0x221c1938b2a84ab 0x229c35987d317a2 0x1a92193c5370d76)) (q (w 0x25fa231c3ef07f2 0xa9c14182b90fe2 0x18e0de80628ab3 0x1f720dec11b18b9) (w 0x168423a462f8b42 0xb262d082c888eb 0x24323eec4211051 0x102c62047f1885a))) (q (q (w 0x24361ba8ca29053 0xf0a25bc4b709ad 0x10b43e743c385ea 0x1f3e0038bba89af) (w 0xc42595c4651989 0x2bc0c5431185a2 0x2b8e57187968317 0x2d8609081cd04c1)) (q (w 0x2d8e1f984191771 0xa120ffc28103fd 0x35c0698b6f8012 0x2b7c0a78bf4973b) (w 0xf042b84adf88ca 0x2f3c0654ba58aa2 0x191c1868a2b1777 0x2eec02685b0977b)))) (q (q (q (w 0x2f460d8846c9777 0x2f5620182950205 0x2fa655d88df047d 0x2fae1fe83bb03dd) (w 0x2afa5fac2a70ff5 0x2b6a505c2a71416 0x92c5794adb816e 0x210e42185b69843)) (q (w 0x243261cc377173d 0x474201845d1292 0x4744868b869877 0xfdc3c6877f0806) (w 0xfdc3c6490d8f1a 0x30e61ba8c389883 0x1e6416584d90689 0x13b430188b50726))) (q (q (w 0x16242c587c50aaa 0x311e19085690f4a 0x100c6208c391255 0x311a495c78d023a) (w 0x310603680df054e 0x8045c984b70a1d 0x130c27682d103f6 0x1d7a261cb7b06de)) (q (w 0x311e05180af17aa 0x130c629ca910fe5 0x1f8445386a31882 0x1ac435d86b90ffe) (w 0x243c29f87ad0d66 0xc3c20185690f4a 0x4740368c470642 0x1e3449583b90f52)))))) (q (q (q (q (w 0x24ae51585fa8987 0x44c1b581f10a01 0x19c5ea450185ee 0x4744cf82851576) (w 0x40c0e081129883 0x19c015808f005a 0x315e0698a948057 0x1ec280802b0ce2)) (q (w 0x2e7c20d84590b3a 0x100c3968c390986 0x1e341fb878d023a 0xdd420d84548057) (w 0xae015890c8987 0x168420181191155 0x1cb63c686718772 0x22ae606841f0f19))) (q (q (w 0xac37682a70e85 0x1cb43d4859d0f5a 0x9bc4c148ab9156 0xcd419b8581188e) (w 0x1dfc01586ed0806 0x1e34455844d076a 0x27840578288921b 0x19ac15182a90d2a)) (q (w 0x8243d686b5108e 0x2e7c1ad87390513 0x15a406f87a5121a 0xed43bf872d0f52) (w 0x1bb43c688ab00a2 0x167414448478056 0xa2602885690f4a 0x11644868a45108d)))) (w 0x1e341da877f0512 0x1bb439687a91156 0x107c20180df0056 0x15c78d0232))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3219460),(3,163),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,14020088513048997437500),(17,10773348923201055662093),(21,139103657238630),(26,14228693133),(29,990910679572848773),(30,59244043621148172366184581),(31,1044962122310688903),(37,153934379589637),(41,59378191638545),(46,11275468937),(47,11879645328),(48,8117414157133615890445),(49,1207024624592855044),(50,9887945740058838016004),(76,999887088206897294),(78,12081062043),(79,117661972979867),(82,27181383709),(88,1878047778421514269),(94,66498779238544706290983045),(97,968391029953650740),(98,8043708269820587851908),(102,119860794368133),(108,9224371956933029240979),(110,981889732597473426),(114,32039854985043497118474284),(119,14095024016102882517052),(122,118211795656861),(127,76472675441733133644497041),(143,762603102947862041928107458564),(144,16913375373),(145,9445872501803837989073),(146,923324245609709713),(147,72241878051680067519840390),(148,1711554783766814797),(149,633900564528076347922993299616),(150,27179786261),(151,9371990951566763475142),(155,93696436970541933161422885),(160,10773132750418941878276),(161,10773348923201055662084),(162,810714459084849193),(164,127558852722851),(169,828761848849604741),(173,810742502202318980),(174,1026915284316102788),(179,32040297616812779986288679),(183,1121527164602982526),(185,1819630179841818677),(190,1860056472005165118),(196,990910129817403588),(197,1032519373351505834279147438133),(200,76170886956420411069636741),(201,8117526762517664342163),(204,1806001728584532012),(206,56825896815999337094086801),(208,126457663250575),(209,9445854480808191361076),(211,21476401212),(212,14020912673430744506413),(213,572025880273805374),(214,102266259734690),(222,13893091473),(224,105016045478050),(226,567044850418962585529831628948),(228,1139514621721690274),(230,8744747577974843482260),(235,1612459097813557295),(236,170427658133519),(238,169328347742228),(241,128452426897000134244352014),(242,8781695141208057651377),(244,62870489056614781230874760),(247,1148554808942854301),(252,175930383654953),(255,175930249420817),(257,34087612088337),(259,945824577910272770929064509484),(264,1026939476591943827),(265,1878056575655616589),(268,1387163664771358760),(273,102266662445202),(275,102762089250996398223433765),(276,111232539170909070238826541),(278,30528992813381748808515604),(286,140204444393656),(295,16644513845),(298,14020966716627682312237),(300,18925707291),(301,126035017979635242799349786),(304,623988277361513036796581281932),(306,1148557007966068898),(308,105015844151461),(309,76776087722471078795387035),(310,9224227824150620029085),(315,1711436585125765173),(322,9798992004),(326,477431043759636484),(327,1139514621251829917),(329,3449129),(331,626464158473250091408106291333),(332,860291444757594268),(333,140203706269883),(334,14020088505353087189077),(347,563009333223563293),(350,209461126332464),(353,574473397570477072627467960454),(354,8597155632980245651604),(355,1144034166146474110),(356,139104932765844),(364,12544168821175965876229),(366,812186593374775202268337193009),(371,125358554316997),(372,116561924366468),(373,125358017388676),(374,125358554259588),(382,175930249445405),(383,126457864577158),(389,1567320846287667228),(390,1837526928123871308),(392,1878056576125411364),(394,8449599696438547423365),(395,1441305819500363805),(397,175930249560109),(398,628940643457511087476915183742),(399,7637744768020833730696),(401,14021056788617746849869),(403,572025880273592390),(405,881443836964103230413219414052),(406,13429788191944442880044),(407,8781695141208057561256),(412,1153060606586691772),(417,1121523316177870989),(422,202317387915312),(428,1153042465383112864),(431,1441220604396478505),(447,219908701585491),(450,990910679572979859),(454,981902380739747986),(456,114852565035843692616187925),(460,7707625167042179892444456842395668),(465,1711436584656011315),(466,1153060607525593172),(468,77078245444445487419154622),(469,108207052182773762571952211),(481,70126220951342823417462991),(485,1837528577726980174),(486,1144052860663341242),(488,1157563659545469103),(489,571990141582049300),(500,954848891298807869),(502,70126147164347284642439316),(506,140202431127709),(507,139102919516317),(514,563016480653484092),(515,8560320698774472663204),(532,549707039670082672057144975412),(537,140204511453359),(561,1117014217918627960),(564,102762421355449467036540948),(567,1603338098971279396),(570,1139547610292068540),(571,131406136795343),(572,1139527816062607517),(582,196819494387759),(583,4612231000715570683924),(586,562996686222671901),(587,66524614664230),(588,3137893),(592,1040450275608510671),(593,812178135432517987165048176681),(602,1612356293946564646),(603,37480722248663321169739820),(605,195720251220036),(607,1531274456545263621),(608,1657368647431487533),(609,8117540288163107569809),(610,8412530535465772695652),(617,1603350193599430733),(618,1711436586065633325),(619,77380661366789332052598982),(624,5132068668660404439587100711616657),(625,138554371571884),(633,131407143362720),(635,13503584176538181550126),(640,5152301558848911588035202412298375),(641,9445881522747927412910),(642,139654017433774),(645,102770759315295980877348932),(658,1945622115810689074),(681,563017580701925422),(684,572025878327197725),(689,175925887311889),(691,9372081034555299676359),(693,107599010086635118155767844),(697,37783433354946639397535773),(706,140200551743650),(710,170432825540646),(713,9445872513899271258321),(722,3317764),(723,1878069770868924493),(724,1751958533056086060),(725,3252228),(726,68725651447861),(727,1769972931565568044),(728,3350532),(729,1878069770868924436),(730,15385147558008749203476),(731,1711437685778587740),(732,136901278269492),(733,3547445),(734,227057674731558),(739,3481873),(740,3547409),(743,3449113),(745,3514649),(746,3547417),(748,3318043),(749,3350811),(750,3514653),(751,3547421),(753,3252517),(755,1711436586065502237),(756,459392453443903492),(759,26391030841364),(760,162730942472230),(761,4686036005155565453360),(762,3547433),(763,124826092160020613624643610),(764,1751958535203831884),(765,1783483730447679532),(766,1769972933713313868),(767,1819512527466643500),(768,1842030525603495980),(769,37480611536681379444654108),(771,140204712845502),(772,68916889258320926755881092),(775,477413449425846276),(776,8389361709),(778,140204444549304),(780,3547447),(781,1824016129241759820),(782,218259098599507),(783,1153060607123431581),(784,1761493),(790,3547457),(791,1139547610292068500),(792,3318085),(794,3285319),(797,180876911181865),(798,3481929),(799,139104932765880),(801,224307217989731),(802,1878068121400131634),(803,1783483732595425356),(804,3318109),(805,3318111),(806,756685010740740136),(807,1026900988382969956),(808,954843394345042004),(810,9187514475588973748276),(811,18790817812),(813,1531279404348096532),(816,139648782286864),(817,1135026966690889852),(821,8121065517),(822,117657543164036),(824,139104932782237),(825,810728206269186100),(826,4575269962973801226268),(828,1144035815682195484),(829,38388006945227194952753220),(830,3481957),(833,3383655),(835,3449191),(836,3481959),(838,4685968447312864198697),(841,1121523316177797284),(842,8120664112),(843,180324604715016),(844,382840057213919282),(845,311994441502579288907440308268),(849,3481969),(850,1117012568181407864),(852,1860053722890649650),(853,68726255165481),(854,11843372695856515293204),(855,140202699489415),(858,66527701630993),(859,1139529467276443796),(863,9445872513899271258316),(864,34088887427101),(866,7674638264415596716168),(867,544968543817842708),(872,139650056839220),(873,66524480446484),(879,8120680508),(882,202318528946193),(888,1531276106215891012),(892,71335183677961896250147013),(893,69827377405981),(896,1035926878865449012),(902,14093884498192559104071),(906,1148557008704340130),(908,626473226154803001119393161364),(910,1144039658134085701),(911,180325276221445),(913,7969961827022981349508),(915,9445881522747860230306),(917,162730942472228),(919,5192923322089133148237815404273717),(920,9445732877569730281629),(921,563016480049553468),(922,139102651064468),(923,1116972980930379896),(924,140204713033943),(926,116558701961237),(929,8120680465),(935,118761685901510),(939,98966516506685),(945,1711436585125773371),(949,572025879065493552),(950,210015244501051),(951,4624934140076169162931527503552660),(952,3911092595229719101444),(953,1531279404817883165),(954,4612068869479248314397),(955,414377899525832712),(956,7221379674953011468425913254453316),(961,1477231810236153897),(968,202317387923473),(974,208915598762037),(979,29058474004),(984,122112871452864041124741140),(986,1531279404348096565),(988,208915598770235),(992,1720444885033271358),(993,114860497212369227316109380),(994,1720444882952806462),(995,3416421),(996,4058770140507771895876),(997,1387155418501308469),(998,169330495422517),(999,1153061707238965408),(1000,3383607),(1001,3416445),(1002,1720444884832018494),(1003,1153061708313116883),(1004,1720444885033345118),(1005,3121273),(1006,1148554809681010895),(1007,140204713017564),(1008,3383679),(1009,3137917),(1010,5192928283219313987066473135718574),(1011,1387177408264028189),(1012,20669964317),(1013,1148557009912430812),(1014,1612349146651205702),(1015,1396185711593791535),(1016,9445881502405955821775),(1017,477433793344028748),(1018,1148557009912299708),(1019,3121461),(1020,140202229817554),(1021,4686022494356817559590),(1022,9445723876418527666321),(1023,3416405),(1024,981899629812654132),(1025,279256165802983444),(1026,139102651064453),(1027,1896066026362781764),(1028,7674638256168252833927),(1029,76472970621166809125200020),(1030,1333091880732368901),(1031,210015244730462),(1032,1040449722765156487),(1033,3137857),(1034,140204712886460),(1035,69823015305254),(1036,69822344200230),(1037,210563859578960),(1038,32039854985043497118449708),(1039,12544348966810663755796),(1040,126038929220839361126760468),(1041,15384967400829514850324),(1042,2531449),(1043,66524010545172),(1044,77380587431177754084917405),(1045,139654017310906),(1046,1139529467276009619),(1047,139654017376430),(1048,3416373),(1049,25692699239112873404039188),(1050,2924885),(1051,3726683702385613021204),(1052,562976344452079636),(1053,3514709),(1054,1153058409375244457),(1055,68915413117926276724334644),(1056,3449209),(1057,940872817863825228918562340905),(1058,64079746868077093224218708),(1060,4612231004565539356692),(1061,9335052421375286984858),(1062,2576175538225186111841110199746604),(1063,140204712829116),(1064,4685968442363652587568),(1065,1121523316177813670),(1066,1153060609606459549),(1067,572025879065509936),(1068,37783433354932895502188564),(1069,1391681012522254396),(1070,37783433282875301464145940),(1071,21475328041),(1072,563017029805129788),(1073,2629929),(1074,66497856833787026402869393),(1075,1017933926738911410),(1076,102770058275970783923052564),(1077,1652879343401680972),(1078,3449161),(1079,1153061709319880926),(1080,76170886956420413016080517),(1081,6641584539998488272936),(1082,9298203974172413624516),(1083,169328817643556),(1084,114861087508179586625536036),(1085,21475876912),(1086,9335097462319832735908),(1087,572025880273846364),(1088,170428463489062),(1089,1144036362821042318),(1090,15385071001765033975876),(1091,1711437685778645084),(1092,170432825565222),(1093,1139534965237276850),(1094,169333179981877),(1095,1387177408264028180),(1096,68725181497397),(1097,631419243840446821342454792354),(1098,571997517344345888979043000482),(1099,572025879065829446),(1100,162738794266665),(1101,1148555905367113890),(1102,563017030878871612),(1103,563017030878797872),(1104,3121509),(1105,208915598884909),(1106,1711436586065240109),(1107,3514697),(1108,98966516703367),(1110,14698610903),(1111,1139540462862303411),(1112,180325276237865),(1113,1531279404817883156),(1114,1531279404817883218),(1115,98966516178965),(1116,3121493),(1117,114860497212360430753120276),(1118,1878069771003273284),(1119,1148539963320828061),(1120,180324605132841),(1121,1026919676791791668),(1122,1531305793096949828),(1123,169330495365156),(1124,4686035991410395021341),(1125,15385147566807593812028),(1126,851279847053607069),(1127,1026940575633997924),(1128,1477236208819634246),(1129,837764099563708551),(1130,1139532766214004893),(1131,1148538865957093533),(1132,2531609),(1133,9445881510103007060174),(1134,1139548161389854877),(1135,92370050818182),(1136,68915560935102388437680260),(1137,1387155418031472676),(1138,2695449),(1139,22078980104),(1140,202317387915335),(1141,11275468809),(1142,77380587552798587014054061),(1143,69825297088550),(1144,10920963408737201324040),(1145,111230584370045441329168432),(1146,8560320698774942154901),(1147,3481897),(1148,1950105371452784676),(1149,1603336999258398788),(1150,175930249560093),(1151,2629913),(1152,77078245408419437501218970),(1153,117661570228358),(1154,21475328017),(1155,10330654094726774751261),(1156,9445881522747390787746),(1157,136904097587413),(1159,1148557008637190350),(1160,8560320698775009263749),(1161,13135613059885548470292),(1162,69827377725500),(1163,1878069772278399068),(1164,1711436586065690677),(1165,153939748495365),(1166,8043735294171023548500),(1167,633902378359608692429211500750),(1168,62870636653085369849487502),(1169,15790975927630359339028),(1170,1531291498975887380),(1171,210015244755038),(1172,1144050653183565944),(1173,477413449425846281),(1174,1657393389127729193),(1175,1031448570488528965),(1176,1153040266292756640),(1177,846777897162416149),(1178,5192920847418054202111183753412764),(1179,810716660524294173),(1180,210015244632147),(1181,59153161093693426472634461220579426332),(1182,64080337249461892902092932),(1183,4058770141607484588068),(1184,1720444882952634415),(1185,1477236208819552264),(1186,12102532341912316706824),(1187,9445705857621770371229),(1188,9445719372819370082461),(1189,1711436586065633340),(1190,1121523316177961144),(1191,891803995416363143),(1192,572025880273715260),(1193,572025880273731646),(1194,17114521813),(1195,846777897163235461),(1196,1035944471051493460),(1197,14021128846212858413109),(1198,4686036000207159296048),(1199,1022420481855627428),(1200,4685959440113609506864),(1201,22012264465),(1202,195719848419405),(1203,1715930838569099349),(1204,1143993478645424169),(1205,999903582626250897),(1206,14610384314611744284750),(1207,8449437547608159715461),(1208,14905541226990418763829),(1209,1400679964164792358),(1210,62870636635070971340005509),(1211,1819630178432040989),(1212,1040450275608510599),(1213,13134568224770857869357),(1214,9408654724793481052317),(1215,1711437685778513980),(1216,572013783833624614),(1217,4026695697),(1218,1071984270167023814),(1219,1720444885033402430),(1220,8120680489),(1221,1135033560404377661),(1222,1130533264211607716),(1223,9445881505701738938530),(1224,1135032458745126981),(1225,5132024103121443089840328007811204),(1226,238065742643241),(1227,16644513833),(1228,24696938544),(1229,9335174024063388131496),(1230,3023129),(1231,118209647976595),(1232,544961945942671368),(1233,544961945942654984),(1234,7674633757517434462344),(1235,1711436585126060123),(1236,77380587498728999716487330),(1237,9335025395928627847325),(1238,68726255427601),(1239,8117540287063797440645),(1240,136349106503689),(1241,1603340847884836949),(1242,12684566569),(1243,69519876027733593257656372),(1244,8191345279406278156433),(1245,1477236208819634217),(1246,1144034165945630846),(1247,111229735725244657940938832),(1248,1153058409173942441),(1249,544758907139085351666620579974),(1250,1711437685778587708),(1251,564567156693471044646867304605),(1252,208915598639163),(1253,1720444884831576111),(1254,9150431836806961201300),(1255,477431043759636489),(1256,7464768570850734446870384051716116),(1257,1139542110049312935),(1258,18790645777),(1259,15385147562958699274317),(1260,114861087508179586625798212),(1261,153937332477957),(1262,139654017433791),(1263,1612345298024915023),(1264,8120336392),(1265,1603340847884836932),(1266,1603336998922854436),(1267,1148555359436914863),(1268,13134536697925876686916),(1269,21476384830),(1270,175930384293947),(1271,314473948358500805854194155564),(1272,500950148459309269538111541888698710065193),(1273,1139548160517439645),(1274,1333121018260430853),(1275,66525151658025),(1276,118761684983879),(1277,140202162667718),(1278,1720444884026376251),(1279,71939609662749818444439694),(1280,1819512527466668073),(1281,119861130412236),(1282,572024229194088508),(1283,279249567927812104),(1284,1148548762098712766),(1285,69827176546364),(1286,1531274456948449348),(1287,21542109192),(1288,180326685523973),(1289,122060287959111),(1290,8412688192243149996164),(1291,202315508604967),(1292,34088081850376),(1293,180333263233032),(1294,1026940575633998021),(1295,68916815471344631917691028),(1296,6789217066326523355284),(1297,187471430713385),(1298,1121517267924459668),(1299,572013783833526319),(1300,1720444882952806479),(1301,3252233),(1302,623993417214851902772849442952),(1303,1130504673687797908),(1304,215511124787271),(1305,13909844948905871671304),(1306,8560329703775375245478),(1307,959366236432547868),(1308,117658213589013),(1309,139102651064516),(1310,25568968752),(1311,8560329705973257404550),(1312,572013780746444808),(1313,9445881521098660233422),(1315,8523395679932774629508),(1316,1720444885033402462),(1317,66498484090639526938181777),(1318,7674638264415596716172),(1319,6493974569610130817159),(1320,224307217809479),(1321,14646949005897947717636),(1322,130307430326404),(1323,12102532341912451006532),(1324,170431214927919),(1325,13209345994085242626116),(1326,881501563282706316697627066372),(1327,1711436586065559597),(1328,30528439411059537521967124),(1329,9408961004756541432034),(1330,120407060521102),(1331,572017632392921147),(1332,139104932790456),(1333,1878069772278341692),(1334,140204444418232),(1335,238052790648870),(1336,4612140928724499922964),(1337,1044961020786016365),(1338,1603411766250586180),(1339,8449626711987857039533),(1340,1035946675981164678),(1341,196819494387791),(1342,1720444883556876350),(1343,1121526065091354820),(1344,118761685950662),(1345,6678478045741919027240),(1346,1153058409308528824),(1347,999917878961578119),(1348,140204712976591),(1349,8449437547608159789189),(1350,77380587539282836839481501),(1351,572025880273862718),(1352,1531276106215890964),(1353,127008090284179),(1354,122056126636174),(1355,1126026915805282482),(1356,169328817643540),(1357,990910679573217413),(1358,572025877857533981),(1359,69827377668125),(1360,544986138151632964),(1361,1076482369484349600),(1362,1153061707238989984),(1363,999920078052524177),(1364,1153061708312993982),(1365,1387155418031472669),(1366,981897982156111924),(1367,140754603065534),(1368,1819630178432065565),(1369,140204713124015),(1370,9445705861470195286161),(1371,118761685926095),(1372,16711868626),(1373,99516339626118),(1374,544994935318478933),(1375,210015244730478),(1376,1153058409308528856),(1377,999917878492004445),(1378,4161085478),(1379,140204444549336),(1380,1153061706836607121),(1381,999917878962151559),(1382,76775349875234927529214087),(1383,9187523510829668032647),(1384,520014602449234964372709370695047522500652),(1385,197370860421158),(1386,138003609223383),(1387,972894631594533012),(1388,1153061707105042592),(1389,990910679572783251),(1390,93695662193775639827628036),(1391,70126220964851420994281604),(1392,139102919516314),(1393,1441291533097074736),(1394,1040450275608535247),(1395,38387305887874955239481388),(1396,66498484090639526938230929),(1397,999917878290653329),(1398,24696963089),(1399,138554371571901),(1400,122060489294039),(1401,1121523315305283753),(1402,1697926886896156725),(1403,202317522141225),(1404,1711436585126035509),(1405,2400260),(1406,8781650092566125265031),(1407,140204713017557),(1408,1139536064882180124),(1409,995412629463040040),(1410,981901280825409620),(1411,93090977841985093397528616),(1412,139104932782264),(1413,139654017433777),(1414,1819630178432000029),(1415,153935184896008),(1416,140754200363221),(1417,71335183677961894102401192),(1418,77380587633858430155210914),(1419,69827243745318),(1420,16040902799),(1421,1603336999258464292),(1422,32039965719555534293139484),(1423,67103352950438942177542276),(1424,68727597416477),(1425,8449455563656137965702),(1426,9335097462319832539309),(1427,950360688592978068),(1428,2400265),(1429,9187519006129857609894),(1430,1697926886695206991),(1431,140204444410040),(1432,103915929854108),(1433,477431044229414981),(1434,69827377815593),(1435,1148557008704356527),(1436,1148557008100360354),(1437,1071984270166999079),(1438,10920927384338698674184),(1439,1071984270166999175),(1440,6912720937),(1441,1040453574143393927),(1442,1396172513494868009),(1443,1720444885033345086),(1444,1148557008099885213),(1445,940927525705320017646215143444),(1446,1333122117772058632),(1447,116561924366485),(1448,1657393389731881008),(1449,170436315299878),(1450,8523817008),(1451,1477236208819552297),(1452,9445732881968514990237),(1453,4095641104608263618604),(1454,10773132750418941878293),(1455,93098061459272188368846852),(1456,76171071383303461140668564),(1457,140752186900637),(1458,14906410421716353663005),(1459,4021845121114304888878),(1460,1121515618052923526),(1461,118211795878045),(1462,1391667816369397789),(1463,981897982155833478),(1464,1319612968828518444),(1465,16711868629),(1466,1711436585126027349),(1467,68727597342768),(1468,1711437685778645052),(1469,180326282944580),(1470,222108462866476),(1471,69827377815605),(1472,195720251220053),(1473,1878056575655444533),(1474,631425893006340754539971584148),(1475,990910129817387168),(1476,140204712411293),(1477,1531292598890307652),(1478,1531292599561445461),(1479,1333121018059104264),(1480,13134536697925339521029),(1481,210015244632123),(1482,1580821747216007212),(1483,21475876905),(1484,8523817001),(1485,1657394487230062640),(1486,927853683961716870),(1487,1035947774888738918),(1488,202317387923497),(1489,175926021685289),(1490,1711436584253612092),(1491,981897982156013608),(1492,140204712624285),(1493,59243416400319521383055493),(1494,1387176309222187044),(1495,792374716120381773289605185576),(1496,4464589481486630371332),(1497,1135006070466060309),(1498,756690507694317608),(1499,111234605192738378271555660),(1500,1153043565163184285),(1501,27449819221),(1502,10330654112321578319948),(1503,68727597416507),(1504,1603350193599184932),(1505,6494042131851214160008),(1506,169330495365149),(1507,1387164214124494893),(1508,1135026966891733116),(1509,8120680495),(1510,991279),(1511,27448221717),(1512,13134568224772871036973),(1513,1720444884831682607),(1514,9334867740801054703756),(1515,1000371018179327176932072439861),(1516,14094753694022032130095),(1517,202318663221295),(1518,9445872513899338244253),(1519,1819512527667970077),(1520,9371990951566763212966),(1521,1116978477548609557),(1522,1121522215793655977),(1523,1144000075715485717),(1524,56826192044975357254770822),(1525,140204444393629),(1526,1117012568382251128),(1527,72241878051680067519840389),(1528,1144036363022368910),(1529,563005484933226578),(1530,572024230268166182),(1531,3023169),(1532,115461677083684206663426110),(1533,3911115114327367581717),(1534,1657385143259996197),(1535,121509860581523),(1536,222122824515613),(1537,1148554809681158351),(1538,1153043564894748829),(1539,76170886956420412948971652),(1540,9335128966624020021405),(1541,140754603188414),(1542,1153060607727698077),(1543,77380587498748243787415740),(1544,180325276237841),(1545,1139532215585505332),(1546,93394205601241853764010037),(1547,4686035978764534849556),(1548,9408965503957450866848),(1549,130869909601354515875250216),(1550,5111741693517791455449574748192925),(1551,126033652911562739270451205),(1552,1121523315305259177),(1553,115758336856171651191423016),(1554,619039843558363570424115511442),(1555,4612172453919945277469),(1556,309517049787042102961060036652),(1557,28522168337),(1558,6896326306411165735022234807009300),(1559,837764099563724943),(1560,837766848812695697),(1561,262473513724754995070386872324),(1562,477416199010222084),(1563,58278344491012),(1565,77380587480733291763605588),(1566,1950091627557322772),(1567,1153060607592718397),(1568,9335020874733257367686),(1569,5132024103121443089840328007811207),(1570,1819630178432172085),(1572,756690505009790997),(1573,9445732885816738578577),(1574,9335079421529151479956),(1575,115465624213971494951698470),(1576,1035913683047981077),(1577,102762605804875805354459156),(1578,990910679170154641),(1579,999885438805221518),(1580,70126147164368727669645445),(1581,1441321209106374676),(1584,792374716341918343659568668692),(1585,5131964674744637221160028231409809),(1586,139103052660764),(1587,125358352932996),(1588,69822545502228),(1589,1121524415823552692),(1590,1031444175731146949),(1591,1148557008704282786),(1592,75566055071188231870718099),(1593,7674732831760427630725),(1594,11275468849),(1595,7674566190327542120583),(1596,9335183030162325938380),(1597,990912329042010308),(1598,9408884439714182652111),(1599,222122824515644),(1600,169333179719709),(1602,5192923325111595289270520364048533),(1603,139649251532840),(1605,13134568224772870938629),(1606,1044961022799651021),(1607,92369781587984),(1608,140204444549335),(1610,122060220710995),(1611,3910970976596820025348),(1613,1153060607526371543),(1614,544994935452770372),(1615,92368641400852),(1616,1035947775090065607),(1618,1121527164602982598),(1619,69219046926248289211367629),(1620,1531279404347858985),(1624,8191345279406076854417),(1625,572025878931275817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752572,get4 s2752572 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752572 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x442144c34f0e19 0x26406980fb0382 0x67c0d2820e8133 0x83e1768344833f) (w 0x1fe2176c41f0f29 0x11dc521470d8772 0x12ac38685290fae 0x8946488b2f049a)) (q (w 0x1c361dc841d0b3e 0x116a396c90b0f0d 0x107448548478fe2 0x264456a891e9157) (w 0x167c1dc80550eee 0x2cbc1258753083a 0x243645587870b72 0x114c3f88af10cc5))) (q (q (w 0x247e2cf83b9083a 0x291620e83b90761 0xc3c64884931485 0x29142cf841d0b22) (w 0x124c29487f88927 0x1fc460244938772 0x167c1dc83f30cc6 0x22ac2064a45883a)) (q (w 0x1c3448648ab948a 0xc641f787870152 0xf5c52287111156 0xccc22d470d923e) (w 0x124c386433388ae 0x1c3652d87708927 0xe041dc82ed0759 0x1ed452e42ed8f2a)))) (q (q (q (w 0x132c1b78b290ee2 0x26cc50888d1060a 0x1a2c3ff87c7114e 0x1a2e23087ed0d0a) (w 0x29f44d983c716cd 0x1f8433e848d157e 0x196c32986590d06 0xa9c23084e714ce)) (q (w 0x1fb61bd83ae891b 0x17fc10084cd12c1 0x4b43888a2103a2 0x123405180a91766) (w 0xbbc17887ed14ce 0xbb43c389910d16 0x124c3df84e70f66 0x152c25687a108c2))) (q (q (w 0x1e541dc8af30f56 0x1fb424648ab8ea6 0x2ecc34582ef05e2 0x119c27387b31322) (w 0x2c1c1cb448d8e5a 0xbbc0be86050ca6 0x12341d683b106f6 0x1d9c5d982a7042e)) (q (w 0x7941a08096891b 0x11544d285050cc6 0xec4066852d05ea 0x16408d88ad075a) (w 0x1eac255873b148e 0xee45b98787091a 0x124c3df824b083e 0x28620f2c7531156))))) (q (q (q (q (w 0x1e1c02882091766 0xa9c0f28b730dea 0x22ac12584930f7e 0x82443d41e58ea6) (w 0x7960f287948683 0x226a246c63b1375 0x14b44bc463b89f6 0x2e3c64b4663959e)) (q (w 0x1a32345c20513ea 0x142c179468d89ce 0x1a34460837106de 0x1ecc3d089911376) (w 0x229c0f2883b054e 0x1e1c3ca84930f7e 0x564126450b85da 0x1cb64a68a470d26))) (q (q (w 0x1eac0b184e70ff5 0xb2c59985550e5a 0xbbc458830506de 0x1cec3d9841f0762) (w 0xa9c1dc805502e2 0x124c3df88a703ca 0x142c17687870f2a 0xbb43158b9685db)) (q (w 0x7943ca84930f7e 0x197429088f883cb 0x2bc09c8ca9106e 0x1ffc3e389128273) (w 0xf52176c72b0bda 0x2dc2249c0d707e6 0xc603450b84f2 0x11940978a3f061e)))) (q (q (q (w 0x158406b89008e5b 0xd40a582608e77 0x11945b08a7f08fa 0xe541be8b328fdb) (w 0x169458648378736 0x1af42ea804b0c5a 0x1b345ba404b8a7e 0x196c319883b0bfa)) (q (w 0xdbc244877105e6 0x14444fa88c106e2 0x18e434f85170be2 0x16cc26482050bda) (w 0x2e443b8448985a2 0x26ec460851f0692 0x1ffc3e3863d0cb6 0x1ddc2e685d107c2))) (q (q (w 0x1b3602a82d10196 0x1324094876313e1 0x1f1c34f88a705a2 0x20ec5c6867d0d96) (w 0x325c2f8467d8cfe 0x2df45d146cb9402 0x17d45c7862d0f1e 0x1b2a44dc12d00aa)) (q (w 0x1e3c096889b04ea 0x2b402a85f5171e 0x1b2e2ea80550196 0x1c1244dc37d0ce9) (w 0x28c05488ab989a 0x5c436587950f4e 0x1b2e23381390eb6 0x2bc05488ab0eb5)))))) (q (q (q (q (q (w 0x1e9e23381710146 0x4ec1a483250ee1 0x26ec460865b0736 0x814320865d05da) (w 0x4ee168878f0d96 0x2fea176c7950f4e 0x29423d3c46109a6 0x2e343d388ab979e)) (q (w 0x1e3c17686810cba 0x190446089bb0692 0x4ee168813b0d96 0x1d8a176c20905f9) (w 0xaf613a82a3057a 0xe4a320c1450ec9 0x19f441d82751852 0x1dc422f846b0cfe))) (q (q (w 0xbbc27281db094a 0x2e3c4608b5102be 0x18e434f89f50be2 0x15410284c90bda) (w 0xb8617083a68cfb 0x4c44298a1b0d25 0xa4c0bb872b02be 0x1b42365c05510da)) (q (w 0x251a368c4ad158e 0xee40d147a78232 0x19543b441a38eb6 0x253232ac1a30b3e) (w 0x1d6c1dc8655049a 0x1b241bd88068cab 0xf5c07d856d04d6 0xd417184c715de)))) (q (q (q (w 0x1a4c23e87ed0596 0x464523815111ea 0x11941dc84ad0ad2 0x9ae1f1855881f7) (w 0x1bfc07d88570ebd 0x153c38d826b083e 0x1b4406187590b72 0x1da43ad83b90caa)) (q (w 0x20022b6c1a30b3e 0x4b42ff46c9915a 0xf5c4e48395100f 0x1a1c1d586c908aa) (w 0x1b5436b87ff0fa6 0x3ec3af8701168e 0x153c3b0871b083e 0x1da406187590b72))) (q (q (w 0x195436881a30b3e 0x8040fd875b0772 0x15b410486e3023a 0x1bfc3ab8a9c81f7) (w 0x1da4061875901f6 0x16e43ad81a30b3e 0x46c364845481f7 0x1b8c41f83d7083e)) (q (w 0xee407d875d135a 0x1da406187590b72 0x3ee3ad81a30b3e 0x22d20d1c9670539) (w 0xec41bd82ef1446 0x28f426a456d875a 0x14ca0fec28103fa 0x294a04ec09f013a))))) (q (q (q (q (w 0x2b4596896d036e 0x13242db894b1782 0x1f1c3b0854f0b66 0x1d9429e86b30fa6) (w 0xbca04fc2d101f6 0xc1418486370692 0x29720dbc0c9179e 0x196c0268b290a3e)) (q (w 0xdbc2fc42f38196 0x190226acb750a1e 0x16622dcc75901f6 0x24ea24dc3b30936) (w 0xa44d1464188c2 0xbbc64a4655803e 0x1ffc468865b0d93 0x1b4635d88a70d66))) (q (q (w 0x1d6a3abc9370ecd 0x6dc492483f8e72 0x26e242bc2a70b0e 0xc6446d48b187fa) (w 0x14442548a728633 0xdc2728b191042 0x98414d80a30072 0x23c0fb820d1862)) (q (w 0x1c6c033805912ea 0x1a8c3598569083a 0x1d043b4853b0d72 0x1d6407d8765028a) (w 0xde08d875b170e 0x4b45df8bcd0bfd 0x2f3449580ca8537 0x6bc14dc29b177e)))) (q (q (q (w 0x1c6c5a487670b0a 0x1af42ea841d0ec2 0x1d6407d87650a7a 0x20863b4875b12aa) (w 0x44c40080430105 0x100408c8aa508b2 0x15841d98361155a 0x20842ca85970a52)) (q (w 0x20863b4875b083a 0x1cc06980370ce5 0x44c087840106ee 0x1d9c3ad841d0852) (w 0xde08c87690b3a 0xc6c2ea87610535 0x18b4410859d0ece 0x3ec3b2853d0d7a))) (q (q (w 0x1da43ad89550eb2 0xecc1778c108537 0x2bb427285990a52 0x107401b86e306e6) (w 0x1ae435186bb114e 0x1d6c14d829f0a7a 0xde07d87650ed2 0xbec22c88010105)) (q (w 0x2a943af84010226 0xd842488aad0232 0x158427283b305de 0xdc2ca85970a52) (w 0x1a0c14d829f048e 0x3ec3b2853d0d62 0xde3b4875b083a 0x20fc1b08c131211))))))) (q (q (q (q (q (q (w 0x1d6c20e871b0b3a 0x3ec3b287570ed2 0x1da43ad89550eb2 0x992041c0370dfe) (w 0x207c1ca876707ae 0x22dc29e86b30ffe 0x1bfc04189fb06f6 0x1d6c4aa8759006e)) (q (w 0x3ec3b2871b0ed2 0xdbc2768bb6806f 0xf6c2d58b330d22 0xe5c1ca832905a6) (w 0x22dc20f8c950cb6 0x1a8c35987ff0ec2 0x30c3ac853d0d72 0x3ec3b280370eb6))) (q (q (w 0x5fc4ba408381be 0xe2424e84a50ce6 0x1c0440883b30a5a 0x5143a0811909ca) (w 0x20c37f83f71002 0x18b420f83410dc6 0x30c3ac853d0d7a 0x1d943b380370eb6)) (q (w 0x12a4461417f81f6 0x1ffc2428a3510ae 0x1d0435d88a70d66 0x2c5c0af841f028a) (w 0x1ac43f0817f157e 0x1d6c06187590a7a 0x99607d8765006e 0x104c6168bcf0cdd)))) (q (q (q (w 0x9943af89df0537 0x2afc2c585190aaa 0x1d84153817f1272 0x1f8434186b30ffe) (w 0x30c3ac853d0d62 0x3ec3b280370eb6 0x27c3ae40838106 0x5fe01b81710952)) (q (w 0x99601b80c30b71 0x27c0bf89850eb9 0x139404182650e82 0x27e01b80c30eb2) (w 0x20c07d89b70ec9 0x1d6a0bfc037054e 0xa9c0bf8a8f013e 0x3ec3b280370106))) (q (q (w 0x141c06483068107 0x1d843f98b751522 0x1acc3e987ff09da 0x254c29c86bb114e) (w 0x1d6407d8765064e 0x20c17780370186 0x27e01b82a70eb6 0xdc04f82a7151d)) (q (w 0x2b8204fc0fb0eca 0x13643398aad01b6 0x12a423f847b02a2 0xbd416588c308ca) (w 0x5143a0808305f6 0x1d9c3ad80c30eb2 0x3ec3b28037013e 0x1343b88396813f))))) (q (q (q (q (w 0xc140db84ed06e2 0x1d8404f88570606 0x1ffc242808305de 0x229c35887e10d66) (w 0x30c3ac853d0d76 0x3ec3b280370eb6 0x122c28c8abe813f 0x14fc35886830fc2)) (q (w 0xbbc04f875f0e02 0x3ec3b280370106 0x20e1b181a0806f 0x27e1f883ff1405) (w 0x30e20b84211405 0x3a06dc13b0ef5 0x96a07dc8ad156e 0x5162ab821b0556))) (q (q (w 0x1820bfc8250f99 0x28c482808704de 0x1af44f0862d0b92 0x186104853700a2) (w 0x68620c8423119d 0x22c1b541b7821a 0x45c0db408b8082 0x96e03681a0836f)) (q (w 0x36411080f904d9 0x233c0d6864f0aca 0x1ca403d807900e6 0x96c033806d00d6) (w 0x36612d81170226 0x22c04a8357008d 0x6b441581ed03ce 0x220a023c7290b0a)))) (q (q (q (w 0x1ca42c28047034a 0x233c06b810c808f 0x96c0368117008e 0x432023c06b01b2) (w 0x45c023864f01a6 0xf52023c25b00ce 0x99c13180a101ee 0x233c0d6864f0716)) (q (w 0x1ec03c8073020a 0x19c12d80d9008e 0x11e394806b00da 0x1ca40d682670925) (w 0x2072045c10900f2 0x1f042c3835317a6 0x1e7c55c878a8143 0x28436b88410a76))) (q (q (w 0x16b41ef879b0f96 0x1e842a6826f182a 0x212c63881010f46 0x22c0d78bff11ae) (w 0x11c08b88cf077e 0x42403d829f01a6 0xdc05b877d0136 0x72c107408b816a)) (q (w 0xddc080825d035a 0x1ca405b808b17fe 0x1ec0698047022e 0x2ffc07e408b80f2) (w 0x11c08b807b0116 0x10040db408b81a6 0x24c1bb81a08137 0x43404d81010382)))))) (q (q (q (q (q (w 0x11c08b87290116 0x107c3c5408b81a6 0x34c08b810f0137 0x28a4573408b8116) (w 0xee412840a18f8a 0xdc3c58241150e 0x3c406a82690b5a 0x15c089810d0382)) (q (w 0x23c0d083d70e52 0x233c03d83750126 0x2de08c83f30802 0x1e8c1e18b350f31) (w 0x15042cf852f0a62 0x9441dc893117d2 0x1e8408880f312ae 0x193c02c87490806))) (q (q (w 0x1ca40d080930132 0x1ec08c8375011e 0x11c1f98401119e 0x2ae42988be881b3) (w 0x3640e0895704a2 0x1643c585ad006e 0x100c3d083d70c9e 0xdd40498099011e)) (q (w 0xfcc467807b008e 0x1ca408c84010342 0x100c3d08047016e 0x38401080648133) (w 0x19c04840218376 0x2de1fc82e080cb 0x2c3a06cc4270631 0x5d2070c7e711b2)))) (q (q (q (w 0x16ec09b81dd0192 0x1af415586190bea 0x3260b1853d092e 0x78a07bc4190925) (w 0x76427a816503ae 0x109c57840f9855a 0x43c1b3810a8213 0x4de2f28a5c8217)) (q (w 0x1dfa0bac7db16f1 0x2c5b441a1815e 0x11f416f84e2836f 0x75e25384650d26) (w 0x2c4a0ecc2231115 0x138c174847d02b2 0x5b4481830f10ea 0xcbc24f849d0336))) (q (q (w 0x277455141e388ca 0x2b7a107c361105e 0x9c43e54221894e 0xb9419f8a7e84b7) (w 0x129c2328c5910e2 0x9962718b1284bb 0x99e2d083b91935 0x2462136c2e30011)) (q (w 0x64c14242ab8a3a 0x22e414e40bd817a 0xab62d28172853b 0xb8627c82f509ad) (w 0x1602172c37708b9 0xbd43a743278806 0xd5e112824c867f 0x21621b3c2810c01))))) (q (q (q (q (w 0xe2e13e85230a36 0x29c2155c2ab0455 0x132413e80af0716 0xf8c14e87728717) (w 0xddc5d3429d8992 0x1e2c09c877a8787 0x10bc1d943d58e8e 0x1aac3ca441985ea)) (q (w 0x117611288728853 0x13243e387d310f1 0x10041f980088923 0x1d5409c87a28927) (w 0x1c0c05d884489af 0x148e1028b5089eb 0x135a2b2c217111d 0xc122dcc17108ce))) (q (q (w 0xc51f82ef11ce 0x11f4165833b180e 0x15446381310d26 0x15a40b8838f015e) (w 0x16e43d184a708ca 0x1bdc1b985128bcb 0x56c017809112d2 0x131c19d83350d26)) (q (w 0x7cc1328b130686 0x1cb4417819b03d6 0x13942f2860b0d46 0x1e8c23284a702de) (w 0x8941c785690b72 0x140ec402f82e2 0x2c4c26c8993137a 0x11940cd81a509fa)))) (q (q (q (w 0x28fc1878c4283b3 0x996232882f0a0a 0xe3c253816f03b2 0xbc3df84d70f2e) (w 0x1512017c22502e2 0x107c44a41d98b42 0x119408e87ed11ea 0x1e8c1eb87130dee)) (q (w 0xe2c2d684951306 0x2bc0ec81e504fa 0x1e5c1c7873f0772 0x1d542558217044a) (w 0x16ac4b6402f805e 0xdbc1b8867d110a 0x1324244848d015a 0xd0e3db87a30e3a))) (q (q (w 0x47453f80350125 0x1c4c1b684c70dee 0x14542888aed03e6 0x189c350882f05fa) (w 0x1cb419f84e51616 0xd0c253816f0d96 0x1d54102838f0f7e 0xbc01b83b91842)) (q (w 0x100c3fe41f38f2e 0x2f9c36687128687 0xdb41a144958f6e 0x131c029848d0dee) (w 0x125420182950b02 0x168456087a30e3a 0xee4610875503e6 0xbe01780370f2e)))))))) (q (q (q (q (q (q (q (w 0xbc3c48b730f2d 0xfbc2508a1e805f 0x1f1c3e989d880a7 0x64411041f38992) (w 0x3920c8c4ab08ca 0x8042ba89c9099e 0x2b04642824c8443 0x16841fd82c90c7e)) (q (w 0x30ac31442c98776 0x17cc2778842892b 0x2aa226bc205054e 0x2fdc372450589f2) (w 0xb4446542ed85da 0x164c22945138992 0xbd4294800907fe 0x15d652383b1075a))) (q (q (w 0x16e63be8aab0e0d 0x3122f2cc750571 0x26004800f0026 0x1de401b401387fe) (w 0x300c27e8264818b 0x22c1424265894e 0x101e20386928c9f 0x1d120b6c16d1125)) (q (w 0x166c484467385a2 0x1e415881108d23 0x25f4466819c8d43 0x2d406986a1033b) (w 0x35c4f3819c816b 0x27d464b419d8ac2 0x1c1c1418ba28d43 0x18b43e985b70e92)))) (q (q (q (w 0x282a355c6db0daa 0x1aac55f46cd8506 0x1d4a355c54f054e 0xa2c0b646e3976a) (w 0x3600688cd0522 0x5b650a853111c1 0xa2e1d382370d25 0x66c1d0823703ad)) (q (w 0x1146368b2b0706 0xe1423282c305f2 0x7644a6828b000e 0x1b3438241d7894e) (w 0x139422a81190a9e 0x4bc6528acd06b6 0x2b1c0f2802f03ae 0x129c1618acf03b2))) (q (q (w 0x75e003838508ca 0xa9c36d862d0bc9 0x57411f826f157e 0x1394585819b0122) (w 0x10c022849f17c2 0xbc2a0803f025e 0xcc419e87a70006 0x14c429682eb061e)) (q (w 0x75c05f8a15074e 0xb240f2802f0a9e 0x1a8201fc0031842 0x271410285f104ea) (w 0x1c2c37e87070636 0x17d43e988fd054e 0xa9c36d86d50c5a 0x2462078045924e))))) (q (q (q (q (w 0x57601782c903ca 0xaec3128a6b0f15 0x1c14153854f0506 0x7940eb815d1216) (w 0xfc0178c210592 0x81417e403f806e 0xa2e659878a82bb 0xbc0f28c210e8e)) (q (w 0x14c41c0823f04de 0xa144d780c10076 0xb240eb8385007e 0x182201fc0371842) (w 0x75c18787dd1536 0x17c0e7898e8587 0x13ec1bb8337066a 0x1f5c0078237046a))) (q (q (w 0x319c1cf8c7b074e 0x75c0038c2108a6 0xe1414282c30b3e 0x2dc50e405f884a) (w 0x26bc0608383074e 0x75c01f82c300be 0xec593403f806e 0x227201dc9af0182)) (q (w 0x1d24643805f8992 0x73e2a7828b016f 0x73c11ac2830e09 0x8d414541cf8702) (w 0x5b405f81cf12f2 0x29a453681e5005e 0x1b8c05b41cf9842 0x5b405f81cf016f)))) (q (q (q (w 0xbc2a7803b050a 0xfc5348a6d03ca 0xdc610838503ae 0xff41c082348077) (w 0x1aac2728afc807f 0x304142800f05f2 0x5b4029823482db 0xfe41f783d7007e)) (q (w 0xbc1088437088e 0xfec1fe81e50b3e 0xbc1eb89151842 0xfe1fd81e50b3e) (w 0xcbc54b81a50799 0x11941428127043e 0x13cc59f4053894e 0xe7463684a100a6))) (q (q (w 0x1194253825d10ea 0x30842cf844b007e 0xfe1fd83f907de 0x139427c86ab005d) (w 0x1e2a029cac103ca 0x5b61b6820512ba 0x2dc0b6809115f9 0x2b040f2802f0a9e)) (q (w 0x432048c2f900a6 0x2bf406e844906ba 0xbe404886af0a0a 0x2182048c3d700a6) (w 0x14ac2a6823f04de 0x14142c882c5053e 0x14c2a281e50fba 0x84414280c11842)))))) (q (q (q (q (q (w 0x156438240539582 0xbc2a780b7040a 0x2b040f28c2100a6 0x1084022802e80a7) (w 0xf5c0488053081e 0xff41fc83ef1842 0x2b0410883fb03ca 0x3c5b74045807e)) (q (w 0x3c5728044801f 0xfbc01f8ac10422 0xee01b803b07f2 0xc2201fc9650c05) (w 0x4c48440459456 0x14e20e859f04ce 0x32c57b83511155 0x21b42e786a3060e))) (q (q (w 0x15415f86270c52 0x13ec3f24091840a 0x1a8c49640dd8b2e 0xafc04886290efa) (w 0x5b6102845306da 0x132420082b70e05 0x6961eb877d160a 0x20e20e7c2d10ad9)) (q (w 0x233c20087070152 0xf5c10281a5039e 0x7940b68109034b 0xb84253848500a6) (w 0x3a0b6c41d0b3e 0x3e2008bff07e6 0x107406e829f02d9 0x1e2a0b6c59f000e)))) (q (q (q (w 0xdb404840db81b6 0x73e153841f08a6 0xdc426b87d30cf9 0x17cc24684b909da) (w 0x81416882a70992 0x73c19f801283af 0x75c0f285a104ce 0x47417241cf890a)) (q (w 0x252455a800883af 0xba108c11d03ae 0x6940f241cf839e 0xddc4dc41a587fe) (w 0xc1445580ca846b 0xdbc313886d0b9e 0xa9c02a809110f6 0x15542924237840a))) (q (q (w 0x2eec59982450c86 0x18b416985cf0ee2 0x8dc1b8836f0c4e 0x814048887b140e) (w 0x15424281cf0f36 0x24601782a701b6 0x2c1408d81a51961 0x1a2c3b688ad081e)) (q (w 0x188c31387e10526 0xa9c02a887b140e 0xcfc102877d0f02 0xd542e18070834b) (w 0x1a2c04280010eda 0x1f8414985c713ea 0x188c313862902c2 0x1b9c1b98341140e))))) (q (q (q (q (w 0x1e043be8205034a 0x5b401782a70122 0x5b6253805501b6 0x1dba0e7c4c90cf5) (w 0x144c2d9826f0146 0x5b601d816c846f 0x131c64389eb0b01 0x1284235862b00a6)) (q (w 0xdec28f85d30b42 0xe5c17981e507ae 0x1ffc3e385b30736 0x129c3a48673000e) (w 0xdc610816d0e8a 0x275464740538076 0x1d1462480530b9a 0xdc610803b02da))) (q (q (w 0x28c02942458232 0x258c0f286391016 0xec3398745135a 0x3084253816d0e92) (w 0x8da12ec245006e 0x7cc1eb82110a82 0x14c051880b03ca 0x1d2401d86730e8a)) (q (w 0x9743708245094e 0x7ce0b680371842 0x18e41b788e90605 0xdf45f942378d3e) (w 0x295c1b8830d07b2 0x18dc31c84c9046e 0x16842018210848b 0x2eec12281e504cf)))) (q (q (q (w 0x97437081f30b9a 0x19cc3a2874d090a 0x129c0b687490076 0x15d20f9c0371842) (w 0x79445685a1083e 0x14c2e68bbb048a 0x1c24281f31892 0xec33987450e9a)) (q (w 0x3084253816d0e92 0x1fcc4074053806e 0x1d1a0f9c6d5046e 0xdc610816d00a6) (w 0x78c5f78c0680a7 0x1b5c55f416d88ca 0x153c0f186cb09ca 0x1d1c06d82050f2a))) (q (q (w 0xbc0ec8c210076 0x9160298037158e 0x9760ac826d0d25 0x163c6018109148e) (w 0x11942a2800714c6 0xf442b3832e8517 0x2c7c10f8389152e 0x1c456825d050a)) (q (w 0x2b3c610833f0a8a 0x3084145872d08ca 0x1df41768702843f 0xbc04881a50dce) (w 0x794017854f016e 0x19c1bc40919842 0x2de0018b9d01fa 0x17408182330079))))))) (q (q (q (q (q (q (w 0x2dc11a8331066e 0x3c55d811908aa 0x2b1c19f841f0122 0xc10f854b1842) (w 0x1c19f86630e46 0x91401b80530076 0xee02985450b42 0x101a029c3530fe5)) (q (w 0x1cb202ec4a708ca 0x8c454b863b0ace 0xc4c1c6805d02aa 0x49c005814902da) (w 0x24625384650496 0x13641ff82330b01 0x157450140fd90fa 0x5b64d4857d09fa))) (q (q (w 0x5b41f885771849 0x1a4c53f82310466 0x24459280fd05d2 0x1194093800b0006) (w 0x24612584a70292 0x1d1c0b782a71589 0x244232849f02be 0x129c125803b0a86)) (q (w 0x83c0f14091806e 0x114421d81910e5a 0x24454286150b42 0xee4253803b006e) (w 0x276c30740918076 0x18b42ea89ed03f2 0x49e255883c81fb 0x24ca0a4c3b90075)))) (q (q (q (w 0x144c2d98bc104de 0x7cc0b6c2d10f8e 0x153c0e783df07b2 0x92c30a802f0992) (w 0x4ec16887470956 0x1d1a0b7c0370f1e 0x7942d0813b024e 0x2443c5803702de)) (q (w 0x2460a4877b0292 0x49e27c842d10dd 0xee01d83bb0121 0x2f7a048c2d1039d) (w 0xa7c08a4149814a 0x9ec360416f9102 0x164c63186be8323 0xd045fc86e90afa))) (q (q (w 0x4640c586250daa 0x1c940c887050806 0x1e2c3bd82d107aa 0x12ac2c6815f054e) (w 0x85c2d083bb07aa 0xf5c0c541a58076 0x1dec05782d10736 0xec3c585a10776)) (q (w 0x6960d286130ffe 0x1c520e7c0a518fd 0xbc0f1ca89013e 0x30a0d2c725034a) (w 0x1c943f5890909b2 0x6dc11141f38b42 0x15f454b812f04be 0xd94501855d079e))))) (q (q (q (q (w 0x129c232843d0256 0x8940d281f30b42 0x277408a412b8076 0x4bc5b48b3f0086) (w 0x1194501855d013a 0x8940d281f3094e 0x5ba021c12b0076 0x4be1b183611676)) (q (w 0x12740af836902dd 0x18143e8812f10a6 0x2742be826f0f9a 0x8943bd84a708ca) (w 0x5a4126416f8076 0x157c0d684fd093e 0x1c94095804302de 0x11942d088ed150a))) (q (q (w 0xec11281a5094e 0xa9c36a8bf88087 0x5ec165826f1046 0x2c4c53f85810af2) (w 0xbc02184d900ba 0x129c23288ed03e6 0xec112877b015e 0x10e0d285a1150a)) (q (w 0x129c23286f914fd 0x12740bd82648257 0x18143e8812f10a6 0x129c2328131118e) (w 0x4be01d82250ef6 0x2a5c11182630215 0x1a4c1748005071a 0x4ac2bb809d025e)))) (q (q (q (w 0xffc222809f086a 0x1684542804307e2 0x694232803b044a 0x20ca021c3b90776) (w 0x1a8c4e8409d94c2 0x7ec31286290ffe 0x16942fd817312e2 0x85c40182710b56)) (q (w 0x4f41538191015e 0x85c057809d027e 0x17a4440409d85a2 0x15146358548813f) (w 0x10e021803b044a 0x10a085c2a70321 0x3840f240438b42 0x38601d82170086))) (q (q (w 0x65c12b804f013d 0x17042eb80d100c6 0x29c2d580e701d2 0x177430287d1050e) (w 0x15cc10b87e70c1a 0xe6c28d837d003e 0x29c24283e30eea 0x85c3f3860d1076)) (q (w 0x2b1c017401f8076 0x1543a284ab0df6 0x38400f877b0772 0x7e01d804303ca) (w 0x29b2027c6fb0075 0x13c0178ac718d6 0x10c0f2803b044a 0x1c0a00fc01f0776)))))) (q (q (q (q (q (w 0xec38386210716 0x18e1538890809f 0xa9c031805f0ef9 0x10c0f2854f04fa) (w 0x1a8c372405f8076 0x1a64314877d0dce 0x84414f827d0576 0x1074170800f01ba)) (q (w 0x85c02f802f0b3e 0x79402783b90076 0x17c2027c6210086 0x23dc1af8205048e) (w 0x1f3441886250c16 0x2a4c142405f84fa 0x129c1dc8465159e 0x57c53786ce813f))) (q (q (w 0xc42638a2d0ade 0x544349805d08fa 0x10c10b827d013e 0xbc2a784650076) (w 0x253412684a71922 0x8940f2804f0772 0x13e00f80430076 0x13c3ca805f0075)) (q (w 0x52c3e7405d8086 0xbc47a859f084a 0x16b41eb80630fda 0x2754374811d044a) (w 0x9f43e6860d0ba6 0xec05780430f2a 0x1d1c253801f0e0a 0x13c3bd846500ba)))) (q (q (q (w 0x1741c5878a80bb 0x13c3ca803b0ef6 0xa9c44e405d8086 0x12ac563802f0a9e) (w 0x9f421484c90e8e 0x1e5402e83bb0076 0x161a04fc04f0086 0x153c15384e51846)) (q (w 0x9340178b3f02e2 0xc544a68ac70cda 0x27c3c58465094e 0x1741fe83bb15b6) (w 0x1c1410b822504fa 0x10c0278795003e 0x1fdc54c401f8076 0x105c004402f8ade))) (q (q (w 0xee0eb845706b2 0xee42cf8ad50b29 0x11dc39c4043883a 0xd6c49a404f921e) (w 0xc645218591061e 0x27e125803680bb 0x1f4c46583910455 0xc945ad40d19062)) (q (w 0x227a06ec5110a2e 0xb2c5a540e18a9e 0xe8c068412b9046 0xeb2068c4c90fa6) (w 0xa9c401412f8712 0x4f449f416f842e 0x222209ec201099a 0x2b1c3aa417392e6))))) (q (q (q (q (w 0x69620f874682f7 0xc620dbcc6d073d 0x8b20ebc01f082e 0x201a0f9c2db027e) (w 0x11a447141f982ca 0x1af42dd85210a3e 0x83e05786b30ffe 0x87e2668bfd08d9)) (q (w 0xbfa111ca2b13c1 0x1ac490808d0082 0x256c0a0422d8106 0x1b8c54e423188e2) (w 0xda119c5690dfa 0x2fc01b40f581ea 0x4540758112817f 0x4440e0808c81d7))) (q (q (w 0x22b45758ba6811b 0x1cc5ce4115883e 0x6f4087811315d6 0x1cc0d280ea848b) (w 0x9365b587468497 0x27ec29882510471 0x220a12ec3bd0566 0x934063825d0b3e)) (q (w 0x79c134845508b2 0x3c406a824b020e 0x24c02080030016 0x2e039811b18ee) (w 0x2a542008423174d 0x1cc532800b0202 0x272c28a400b8236 0x29c62d40f189de)))) (q (q (q (w 0x24640d88bac820f 0x92e13c866b0582 0x2992126c0ef0f0d 0x93413781010112) (w 0x35c31687d30fc2 0x2c1435e86b30d62 0x11641bb83750a6e 0x107c29a811b0b46)) (q (w 0xef2044c5830e06 0x9361fb8b630b42 0x1040f3826904b9 0x35463b809300ae) (w 0x2f540808abb020a 0x37c6328037052a 0x9762d0806d0236 0x79c07f802d018d))) (q (q (w 0x34c0828093011e 0xbdc0f8836a83cf 0x1b414280ff160a 0x34c0f3806701da) (w 0x2a52082c721020a 0x79e0368b0500f6 0x40414781c11499 0x1c841de810503ce)) (q (w 0x113406f8c650236 0x4162d082250876 0x14040e0c4f306d5 0x1ec1de8c4105ee) (w 0x41401b825d160a 0x16742d0844d0876 0xddc48e41058236 0x976226824c83cf))))))))) (q (q (q (q (q (q (q (q (w 0x46c3bd841f0225 0x107c3bd425f80e6 0x934082845904c7 0x37c632811b04be) (w 0x93453281e6849b 0x1e4046424d80e6 0x19c05b828f005a 0x31c43c2828511ba)) (q (w 0x79c5ce855d074a 0xddc22683750872 0x37c632811b0e42 0x97422c408d849a) (w 0x23408d80df18ca 0xa3c574800884bb 0x446088807900f6 0x3fc0d682970011))) (q (q (w 0x44c033807900f6 0x44406a80d3050a 0x934390825d020a 0x46c06f8c6508b2) (w 0x1dea046c263011a 0x98c22a81e707ee 0x37c08d8c65011a 0x3a400c85a4811b)) (q (w 0x17542ef8c7f0196 0x1b3c45d40198c5a 0xa0c00c41058cba 0x44614880368033) (w 0xda0a3c147006d 0x54c01b42398472 0x8ee11d803682a7 0xda11fc23f006d)))) (q (q (q (w 0x89406342418482 0x2ee05d8036818f 0xda05cc0b9006d 0x53401b40c18182) (w 0x87610e8036829b 0xda0a7c14f006d 0x56401b415582aa 0x56e112815a82b3)) (q (w 0xda126c295006d 0x72401b425d919a 0x97e4b780368393 0xda132c95f006d) (w 0x267c01b428b9356 0xa564e680368523 0xda14bc9c7006d 0x28dc01b42b393a6))) (q (q (w 0xb1642a80368587 0xda164ca83006d 0x187c01b42db9516 0xb961128b3085c3) (w 0x22da176c4c5006d 0x25f401b42f9844a 0xc4e5c2803685ff 0xda18cc479006d)) (q (w 0x89414c43258e4e 0xcbe4e180368533 0xda130c22504c1 0x29dc01b403d807a) (w 0xcd61f680368663 0x22a219bcabb006d 0x2c8c01b433f844a 0x8961128b6086ab))))) (q (q (q (q (w 0xda1accbd5006d 0x310401b435d945e 0xd8e27a803686c3 0xda05ac0b5006d) (w 0x3401b419d833a 0xde0b68036801b 0xa9c43d87ef16c9 0x1e1400f877e82db)) (q (w 0x161c02987c086cb 0x307c11743698a9e 0x1af42dd86b30166 0x26cc41a877286f3) (w 0x15ec2be84c707ae 0x5940fd88188707 0xe365c9860e870b 0x7cc201818b0daa))) (q (q (w 0x85c3c780af05a2 0x1c140b9816508c2 0x21420b9c2a70322 0x1ba4207820906e6) (w 0xeec091834308a6 0x1c140b9877b0812 0x139c233813d0322 0x4f65bf8795054e)) (q (w 0x11d4051826f02dd 0x5ce5bf87950c5e 0x1f8455f8c3f175d 0x1af4358862d0b76) (w 0x5cc3c9853d0192 0xa9c27382170f1e 0x2dfc3ca83fb0f16 0x192c0b285fe8193)))) (q (q (q (w 0x29f411483c70826 0x1a8c53d8abf1726 0x1ae42dd86830fc2 0x14f424b86bd0d62) (w 0x139c10b878f0f26 0x29ec6164173854e 0x181430686831076 0x15542be826f0f9a)) (q (w 0x2bc2a685190a36 0xe5c44d83088453 0x183c1a1c01d0736 0x21b44638219160e) (w 0x1b5c0b185bb0ffe 0x1f543fd86db0daa 0x100c54681d10452 0x2bc0c88c690e0a))) (q (q (w 0x4f43c580c90ef6 0x139c10b87250f1e 0x3265bf8795054e 0x125c243817d0d61) (w 0xa9c3c981730a7a 0x5cc2d080c882e7 0x217a064cb7f0f2a 0x275c40e41738d5a)) (q (w 0x13243e98b751852 0x97443282fe8323 0xed41c081b68453 0xd9e13a8366836f) (w 0xe464f188a10731 0xaae41887d30555 0x1e141ccc9550f25 0x14742a787bd184e)))))) (q (q (q (q (q (w 0x29c15586b30a76 0x132443f439d84f6 0x1eac3d487ad0f32 0xe9e1f482ba8747) (w 0x2eaa1e6c1b517a1 0xdd40a6805918e6 0x3c328836300f6 0x1d0c37380891022)) (q (w 0xe9c06f81190522 0x14e435e8af50c5a 0x1dfc153877b0ad2 0x9d432a8c968113) (w 0x2e8c10285f10946 0x13943c085350e8a 0x1aec45385f5151e 0x18b435987d304aa))) (q (q (w 0xa9c2a7853b0d7a 0x2a3a044c77f0112 0xa9c044848512b2 0x187433384128113) (w 0x1f843548589078a 0xf641b789ce878b 0xf3e1cd83050606 0x10421e8c41d108d)) (q (w 0xe6a1eac5fd0cca 0x10ec1d943ed9076 0x1ffc43443af875e 0x4cc47844079062) (w 0x1f1c2b583108267 0x14a414b441185a2 0x93405f84090e32 0x306c13c8166852f)))) (q (q (q (w 0x1a3210cc5bb0432 0x1fcc1034417854e 0x10865c48796840f 0x9f438283270f29) (w 0x1e5a193c26f04f6 0x222414f84299816 0x2aac30287d1168a 0x1e340b185a1042e)) (q (w 0x27f44f74435803e 0xdbc1b887e10faa 0x1f2433b81fb0402 0x118416889b312c2) (w 0x2b4c25a443789ce 0x12d221cc7fb0a3a 0x139c30b87fb0d12 0x2fd221dc2a71112))) (q (q (w 0x13240d1443d82c6 0x76c0ef84968347 0x77e3b887b483b7 0x111e2398aef0529) (w 0x1126370836d154d 0xe7c16589630606 0xe0420f83b105de 0x1aec4538b03076a)) (q (w 0x1544110439f8a7e 0x1d3437182fd0ae2 0xf5c1fe86fd0ea6 0x1af431686b70742) (w 0xd1c29f86b30fa6 0x8861c083b5073e 0x1bf4590829f0379 0x275437083751162))))) (q (q (q (q (w 0xed429f86bd0baa 0x884051839f0836 0x1b8408d84c2837b 0x28ec1fd82cb12c6) (w 0x229c1cf81bd0ea6 0x6f61da853f0d76 0x1d1a110c9510ea9 0x2dcc3a841bd837a)) (q (w 0x4520dec747037a 0xee408e81158986 0x2bb43a387510dc2 0x1b5c42084e70a6e) (w 0xf8c37e86d90d46 0x1f6436a87d312fe 0x1b821cfc1bd0e8a 0x139c5768747022a))) (q (q (w 0xe7c37186d90d46 0x1d1a08ac7d90ad2 0x46408a84578772 0x14e43a8839f0dc6) (w 0x1f6436b88410ad2 0xe7e643858a822b 0x160c29c86b10fc2 0x139c1cf446989ce)) (q (w 0x6ec15c439f8b06 0xaea236c2010a22 0x115c10886fd0292 0x1b842ea874d0b42) (w 0x321c4c081650682 0x1d1c23487510b06 0x1d4c1cf86db0c5a 0x10744844115822a)))) (q (q (q (w 0x52638b87470b3a 0x114c3f88ad51485 0x28ca22bc41d0772 0x47437088eb06e6) (w 0x323422c85e70dfa 0x153435987d30962 0x290c29c85270a52 0x6f43a281490ea6)) (q (w 0xc3c22b8751083a 0x1b8c624848e88d3 0x121423444738dfa 0x6f4239874488d3) (w 0x18437044738ea6 0xdb43f88375089e 0x11cc227c41d1772 0x1d4423480d9174e))) (q (q (w 0x11a60a4848508ae 0x1b8422a836d00c1 0x840434475846a 0x327c47583730d6a) (w 0x1b8429c86bd0b92 0x1d4408c84748043 0x1861b98060810f 0x11d640e8c290e65)) (q (w 0x143430d8b7d0571 0x1d344e4876307b2 0x11e619081bd0e8a 0x121e0fd82a50571) (w 0xc843a6847908e9 0x23ca23ac1bd0e8a 0x134410085850a9a 0x11d223cc1af1146))))))) (q (q (q (q (q (q (w 0x11e435e862d090e 0x1acc3e986b90d46 0xcda23ac7170a72 0x9bc13e81030016) (w 0x10741b78475090f 0x11cc03086e100da 0x5242cf87510ea6 0x28ca23ac1150eaa)) (q (w 0x2c6402485990a52 0x7dc14f8093012e 0x1af431682c10dbe 0x1b840368475090e) (w 0x21c228844d00c2 0x1d4c29c8473083a 0x524234859f0ea2 0x21e24281150eaa))) (q (q (w 0xae423e829f1411 0x2c640fb81bf0386 0xb06047809703d2 0x11fc2418225088d) (w 0x16c46f8031005a 0x301c29683ae805b 0xb601680030082 0x13940cf82690751)) (q (w 0xbbc041848b012a 0x14b422f83af090a 0x48443a84830a4e 0xb41608041806a) (w 0x1a0c20e84550962 0x2414370811d0d62 0x14e435e862d08e6 0x11a42cf8751037a)))) (q (q (q (w 0x2e9a02dc4850292 0x42622683750212 0x18b448286e100b6 0x167c3a885390d7a) (w 0x1a0c020405b88d2 0x1d440de85390d62 0x12142588109023a 0x2d3c24140418b3e)) (q (w 0x7a408181bf0386 0x12c40168041012e 0x107408e810908aa 0x167c3a881bd08e6) (w 0x16c137848508d2 0x13ac2d4402d8292 0x1d340108aed0b7e 0x31d429c86b90d46))) (q (q (w 0x9d401680218dc2 0x1d443a9805b0502 0xb60a484690b3e 0x10608a8755010e) (w 0x4aa02dc0af13a9 0x21e3e9827d015e 0x3da020c0410e8d 0x1d1c07bc561070e)) (q (w 0x1841bb86e08213 0x113c5d3811908b2 0x1d443a3841d0212 0x1ee43074109803e) (w 0xd1417f84c703a2 0x1c5c16582d30662 0x14dc35987d308ca 0x1d4c3a681bd0e8a))))) (q (q (q (q (w 0x1b400f87510292 0xbbc1d7411586ee 0x4541cb83cf06f6 0x1ffc09486bb114e) (w 0x1ae435184790212 0x107429b86b30fa6 0x18437087470e2e 0x1d340de87450232)) (q (w 0x5243a9801f0ea2 0x8a4158896a822b 0x107438b81150146 0x46403086e10e8e) (w 0x7c3a8814908e6 0x13fc1ba89fe822b 0x6741148ba70102 0x20608c841d0e2e))) (q (q (w 0x3422680ed0015 0xbec0398a47152a 0x45404083370176 0x1d1c20e84650e2e) (w 0x46403086e10212 0x7c3a8814908e6 0x2c13e817e8017 0x6f43a2801f0ea2)) (q (w 0x2502005c1490ea6 0x2b41cb400d8552 0x155427685e91666 0x203c2de858b0f8a) (w 0x1ffc3a6800d190e 0x14dc35887e10d66 0x1d443aa81bd0e8a 0x2c006c74b003e)))) (q (q (q (w 0x40a020c0410e96 0x2a3a040c0670176 0x143a084c755190e 0x16ec043411586de) (w 0x1d52043c6bd0d66 0x2940b6400b8016 0x7c40f684a48243 0xbec03981131106)) (q (w 0x46c09086fd06c2 0x103c3a683410dc2 0x186431684650082 0x1d4429f86bd0baa) (w 0x4ae0058583003e 0x2f4c263854d13e5 0x306c10c826f17b6 0x2f1410b86fd08ce))) (q (q (w 0x1d343a9812b1112 0x1af42dd8619090a 0x1ae435186b10fc2 0x1d440de87450a7e) (w 0x2c2c18c87003e 0x854128823a8257 0xdf454886450146 0x9d41b3881d0c86)) (q (w 0x228c5e9835304de 0x4a42a7810901de 0x1d34643812b15ea 0x18b4242804108ce) (w 0x1acc3e987ff0d7a 0x1d1429f86b10fc2 0x1d440058583037a 0x18cc52b400b803e)))))) (q (q (q (q (q (w 0x143c0da85ae8213 0x104c1b886650a2a 0x1a8c273874d0fe6 0x321a095c5370d72) (w 0x1041e385870b06 0x1d4429b86b10fc2 0x5b6005874b09ce 0x1d2c3a880410256)) (q (w 0x117c4df412b8016 0x2dec4ef836f0596 0x1a0c45386a30256 0x14dc35886bb0d72) (w 0x139c02087510962 0x22b2095c00b0e96 0x321c0be419d8772 0x46c658419f8b06))) (q (q (w 0x67c34e8aed0dc2 0xd1c1a7819d174e 0xee43a584e7081e 0x115426183c2833f) (w 0x103c209811b077e 0x1b840da85af0cca 0x1d3457685150a1e 0x27ac2be41bf8772)) (q (w 0x161c3a9854d0b42 0x1a9c31684e7168e 0x160c643869d0fc2 0x2bb422481be83d3) (w 0x4ac1dc819f03d2 0x1d2c2738041081e 0x1b8c15d412b8016 0x1154229811d0b42)))) (q (q (q (w 0xdd40ce8ba6833f 0x2bb4370819f06ee 0x1a8c29b87510772 0x1b5c36c862d1082) (w 0x1d2c27389fd0db6 0x12d20cfc40f0546 0x1a0c27380f1142e 0x1ae435186b10fc2)) (q (w 0xdc40b687f281e3 0x1d4429b80f10696 0x67c095874b0e9a 0x1452078c0410016) (w 0x7a40fd8aed0892 0x139c20780f10772 0x2c0cf812b0e96 0x12c44df40f18082))) (q (q (w 0x1ae435185350696 0x1ac4341848b08be 0x2dec165834f06a6 0x10429b86bb114e) (w 0x115a095c00b0e96 0x3c43aa800b0b3e 0xb408e8a4a82db 0x297c4e484730042)) (q (w 0x2e9413780a3078e 0x4a41ea83c11522 0x1d3409587d30ffe 0x1d540a487530082) (w 0x1d4429b86b301e2 0x1d14005874b02da 0x2e9a005c747037a 0x167c06c833307a2))))) (q (q (q (q (w 0x2bb2010c3b9003e 0x32841d8402d933a 0xee4199845b003e 0x1b0c34183aa8083) (w 0x1b8c2a785e71192 0x67402085a10ea6 0xee4010875509ce 0x6f43a2874b0dfa)) (q (w 0x640824041803e 0x10602087468033 0x2b5452182330ea9 0x1d142b4840d061e) (w 0x3c60ce801f037a 0x144576899d0195 0x1d1408d86e11892 0x9ec0b74105837a))) (q (q (w 0x1d2c27381048257 0x13c3aa4105803e 0x112c0788753020a 0x1043a3801f088a) (w 0x2122020c00b034a 0x1043a886fd0506 0x2c1eb81bd0e8a 0x13e0de87451892)) (q (w 0x20da078c0830225 0x14ec35987ff1892 0x1043a883d70e9a 0x2e9c1a381bd0e8a) (w 0x13c3a983ff07e2 0x14c44fd40418016 0x3cc06a882b0476 0x434089836b0146)))) (q (q (q (w 0xd1c1eb807f106e 0x13e22084450836 0x6b413784330441 0x54c295821d052a) (w 0x3ce326825f02b2 0x944148804f0592 0xfcc5d387170e9a 0x100c3a9845d0802)) (q (w 0x1ffc3a3800b07ae 0x1d143a885370d66 0x13fc2c8404f837a 0x25442b887550a9a) (w 0x41638b826f04ba 0x1d143a680a3106d 0xa443264149837a 0xbdc082829502b2))) (q (q (w 0x1d1c20d8443009e 0x1acc3ff81490fa6 0xd1c22e87510a6e 0x1d4c20083f3174e) (w 0x1040de87450806 0x3ca027c00b07ae 0x117438b82510522 0x6f43a2800b07ae)) (q (w 0x5240278acb0ea2 0x106c29b86b30ffe 0x2e9c1a387510e8e 0x100c3a9840107e6) (w 0x13e00583d70082 0x3ce41b89c903f1 0x18b43ff87d30636 0x2d1c3fd86db0daa)))))))) (q (q (q (q (q (w 0x1d54643854f09ce 0x4160de87450e9a 0x1d2c08281190041 0x13c3a3841b003e) (w 0xd1c201875307ae 0x10420083f3174e 0x231411f400b8016 0x362c1800c8043)) (q (w 0xe6c548803f072d 0x2f6c5968190807f 0x13242a788a30f72 0x1ae435186b30fa6) (w 0x504012865a8083 0x11ac238851f041e 0x13e35987c70ffe 0xf04006c39f0019))) (q (q (w 0x1acc3ff8673141a 0x1d2429f86b10fc2 0x4160de87450016 0x5265b382a91795) (w 0x5245ed8b71009d 0x52629f86b90d46 0x2ca424e82ef1285 0x1f1c235804f08be)) (q (w 0x13e35d88a70d66 0x132c28385fd0211 0x1f54272874b009e 0x5242ab8b930546) (w 0x229c35887e10e9a 0x6f43a2853f0d76 0x145a084c00b0e92 0x13341008abd0cea)))) (q (q (q (w 0x52629f86b90d46 0x5240848b7b0019 0x12cc33980df020a 0x229c35887e10a6a) (w 0x1d2429f80410d76 0x1d340de87450016 0x181c6048580801b 0x1d4c201859d0e72)) (q (w 0x1d2438b84c70992 0x10600687550016 0x19cc020820f08d5 0x1d1429f86b30f8e) (w 0x4160058749037a 0x13c2f084e509a9 0x1d4c09488a30462 0x258c370811d0626))) (q (q (w 0x1f4c29a84b30e9a 0x1ae435186bb114e 0x26cc3a5800d0eaa 0x28c55e83d70a32) (w 0x11ac28f865b004a 0x19cc02084710ffe 0x1d1429f86b30f8e 0x4140058749037a)) (q (w 0x1062648436801b 0x32440bd8753190e 0x1d143a683b903b2 0x12bc3a58749037a) (w 0x343a8800b003e 0x146453a857e801b 0x6ec4bd404f8a9a 0x1ffc1138310820b))))) (q (q (q (q (w 0xc241a489428213 0x3600687468293 0x340de8c490e89 0xf8c264839082a7) (w 0xee40ec87530dc6 0x1d2433984af02a6 0x1bf40de87450016 0x7c3a58747001a)) (q (w 0x5b605482f282a7 0x17543ff87c70162 0x19cc29f86bd0d66 0x6f43a2800b0e92) (w 0x54c3a8800d0dfa 0x361f880128017 0xfc441b83470011 0x312a009c3d707fe))) (q (q (w 0x27a40ef40b18846 0x83c09f81090976 0x1acc3e387ff05a2 0x1a9400f8b9e8213) (w 0x5be5c0879a82a7 0x5ee14f82a70851 0x2ea40c8c3830e09 0x23740c8419f8ab6)) (q (w 0x2c6a0c8c01f0f1a 0x8e409887d50932 0x1e5c0c8852b0a9a 0x11843bd817b033e) (w 0x7c04f863f0f1a 0x1754090417b8f16 0x14dc35e862d0c32 0x1e4c3cb87050323)))) (w 0x5ec42782e10f1e 0x34b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3219460),(3,163),(4,14631420108),(5,1376296),(6,16980353230),(7,14832746653),(9,12544925502331368939540),(10,14020088513048997437500),(12,37782842987078687123546132),(15,2040039),(16,841856052795360005665344487476),(17,10773348923201055662093),(21,139103657238630),(22,18858491921),(23,4612235516959581970452),(26,14228693133),(27,15385413288531457646644),(29,77380661285724535068532881),(30,59243416400315122732539956),(31,484618585200518495566461695462882941304852),(32,38388006936221095813619774),(33,140204444410046),(34,218275070476356),(35,1026907036435193956),(37,66527567355933),(39,107603732989098573951705156),(41,499957839130476620),(45,153937332576273),(46,5192928284126414216179162248020124),(47,68725181423657),(48,990879889488814097),(49,69827377668149),(50,62870636581019528467644549),(64,66497856775238581174181940),(65,15436669071),(67,13909889992593022558261),(68,954832948380508244),(69,8412422443576889213028),(70,1139527264494559316),(72,572025878931538005),(76,8412710679450598801493),(77,15302647908),(78,4686031499356915015733),(79,136901614182452),(80,945824577319936425974219505708),(82,27181383709),(88,1153042464778748049),(90,631416521395998294261552521268),(91,544756791260619565993779429509),(92,117107988783156),(93,86321663090740),(94,66498779238544706290983046),(95,117108525670452),(96,117107988668468),(97,140202699571404),(98,7221379674953011108132994792587316),(99,954845044417790005),(100,117656267841589),(102,119860794368133),(104,15385147562958229307445),(108,1153061707776221399),(109,125358688600105),(110,911156513711617640744901541932),(112,572025879400980528),(114,32039854985043497118474284),(117,999903581418201230),(119,14095024016102882517052),(120,1035949973442117792),(121,63145226128565795686883490911029133351),(122,118211795460148),(123,140202431144093),(124,128461577598996836237328431),(125,972895731106545799),(126,130870906009286563630252073),(127,76472675441733133644497041),(130,1603336997245001773),(131,1441321209106374685),(132,113944985123830542419533861),(133,8523259933),(136,103915459944500),(138,202317522370639),(143,762603102947862041928107458564),(144,96725503811573756671639581),(145,9445872501803837989073),(146,923324245609709713),(147,9445881522747994726607),(148,1711554783766814797),(149,69822545371156),(150,27179786261),(151,122060287959187),(153,10920963413135516311560),(155,1000363149867216657154738290692),(156,55531041890345),(157,117654522863657),(158,77380439897725120696590389),(160,10773132750418941878276),(161,10773348923201055662084),(162,1878070867628875802),(163,95119098552372),(164,12101519022650376617992),(166,92919806599220),(167,125905424130100),(169,981897982155620454),(170,125905692565556),(172,125905155432500),(173,774711505958502453),(174,175930249388061),(179,32040297616812779986288679),(182,7221379702755242727682439632977949),(183,195728371441749),(185,4612100382582011928596),(186,572025880273846332),(189,633901773859710813126410969140),(190,1860056472005165118),(191,66526158225461),(196,990910129817403588),(197,1032519373351505834279147438133),(200,69827109404701),(201,8117526762517664342163),(204,1806001728584532012),(206,16711901399),(207,633902378470131508336535576661),(208,1035944469373296661),(209,563006585048891477),(210,633901773084884511086070800436),(211,21476401212),(212,14020912673430744506413),(213,572025880273805374),(214,102266259734690),(219,8449599697538193727694),(224,69823657373976097115603086),(226,567044850418962585529831628948),(228,1139514621251829812),(230,8744747577974843482260),(231,1441305819500478493),(235,140754603155675),(236,139104932921560),(237,66527902998575),(238,169328347742228),(241,1148557008704290978),(242,16913473660),(243,981901281026252884),(247,1148554808942854301),(249,30528992889942942473682949),(252,32040334631904714414153749),(254,563017030408970281),(255,175930249420817),(257,34087612088337),(259,7748194942241065260447735499817004),(264,9445723876418997428369),(265,1878056575655616589),(270,12550823988),(271,13578406980197492211757),(273,26643210260),(274,76171071383292465822990389),(276,5172559195142712144406017662394420),(278,69520577224711166858862737),(282,8191345279406076829841),(283,228705666981956),(284,846777896962129972),(285,846777896961998900),(286,140204444393656),(287,846774597487591476),(288,846777896022474804),(290,8191327250710896287889),(293,114859760166774358537576493),(294,139100905775156),(295,16644513845),(298,14020966716627682312237),(300,18925707291),(301,169330495414325),(302,851275997957562420),(304,623988277066311086771828523061),(305,14967013460),(306,1022420481855488052),(307,9335174016365933863057),(309,572025877857435677),(310,1031444175261311109),(315,1711436585125765173),(322,9798992004),(324,1720444885033148487),(325,9335025395928627650612),(326,477431043759636484),(327,1139514621251829917),(328,118208037281844),(329,3449129),(331,9335079439120800653364),(332,860291444220592181),(333,6896326306411350224982619575664668),(334,68726255427613),(341,15385147566804842225684),(342,1441221706860896260),(345,1139542110049198132),(347,563009333223563293),(350,572025879401029680),(353,959348643239198748),(354,1153060609606262836),(355,1144034166146474110),(364,12544168821175965876229),(365,8449437545957482864692),(366,812186593374775202268337193009),(368,1153060607123234868),(370,103915594154037),(371,125358554316997),(372,116561924366468),(373,125358017388676),(374,8412422444675662381108),(377,7221379702755242727682439632977940),(380,85767611654165),(382,175930249445405),(383,9408623198495906701364),(389,1567320846287667228),(390,1837526928123871308),(394,8449599696438547423365),(395,1441305819500363805),(396,1139527816062410804),(397,175930249560109),(398,628940643457511087476915183742),(399,7637744768020833730696),(401,14021056788617746849869),(402,9445881522747860074548),(403,1153051261340721205),(405,881443836964103230413219414052),(406,13429788191944442880044),(407,544758907139085351665345282100),(410,70126147164345635039248436),(411,86321663098932),(412,1153060606586691772),(415,85771907293237),(416,21475876881),(417,56498842758250091759557708256578273285),(422,202317387915312),(426,8449455563653923258420),(427,12416516149),(428,9334773163559008436276),(430,1130504672546816052),(431,1441220604396478505),(433,7822090597270244720668),(434,116556286443604),(435,1842040974185308206),(436,115457101809200041988554814),(444,1697903792789823493),(447,219908701585491),(449,633901773896424096260000751645),(450,69825900986415),(453,68726255427637),(454,115457101741646044624945156),(460,140204377284728),(462,9150148078140572213277),(465,76776087821561268934590556),(466,1153060607525593172),(467,11806871056065411842110),(482,1022576860345943824476309798962),(485,1837528577726980174),(486,1603336999258169389),(488,9445881502405955805344),(489,571990141582049300),(500,954848891298807869),(502,1932094823381630996),(506,140202431127709),(507,139102919516317),(514,563016480653484092),(515,15384998935372755279892),(520,15385147562958229315620),(523,69825901404201),(524,127008023134415),(528,1139528364341829758),(538,76473745532991055715442717),(539,38387379746922589688864830),(540,572017632728301606),(541,69825901010982),(542,572024230268166185),(561,1117014217918627960),(566,1657500592115269677),(567,1603338098971279396),(571,131406136795343),(580,4612163455518930968596),(583,4612231000715570683924),(584,1878069770868719652),(585,121509860581509),(586,21542846481),(588,3137893),(589,631424986422665533904655990951),(592,1040450275608510671),(603,37480722248663321169739820),(607,1531274456545263621),(608,1657368647431487533),(617,1603350193599430733),(624,5132068668660404439587100711616657),(625,138554371571884),(635,13503584176538181550126),(640,5152301558848911588035202412298375),(641,9445881522747927412910),(645,10810269442293295915054),(649,1878069770868924476),(657,1657393389731881001),(681,563017580701925422),(689,175925887311889),(690,169333179719700),(706,140200551743650),(710,170432825540646),(722,3317764),(723,1878069770868924493),(724,1751958533056086060),(725,3252228),(726,68725651447861),(728,3350532),(729,1878069770868924436),(730,15385147558008749203476),(731,1711437685778587740),(732,93095700780472947628744754),(733,3547445),(734,227057674731558),(739,3481873),(743,3449113),(745,3514649),(746,3547417),(748,3318043),(749,3350811),(750,3514653),(753,3252517),(755,1711436586065502237),(759,26391030841364),(760,162730942472230),(762,3547433),(763,124826092160020613624643610),(764,1751958535203831884),(765,1783483730447679532),(767,1819512527466643500),(768,1842030525603495980),(769,37480611536681379444654108),(771,140204712845502),(775,477413449425846276),(776,8389361709),(778,140204444549304),(780,3547447),(781,1824016129241759820),(784,1761493),(790,3547457),(792,3318085),(794,3285319),(798,3481929),(799,139104932765880),(800,59153161093694031046224732977424089116),(801,224307217989731),(802,1878068121400131634),(803,1783483732595425356),(804,3318109),(807,8412422442476639387748),(811,18790817812),(813,1531279404348096532),(816,139648782286864),(824,139104932782237),(828,1144035815682195484),(833,3383655),(835,3449191),(840,9408979025201693687970),(842,8120664112),(843,180324604715016),(845,311994441502579288907440308268),(849,3481969),(850,1117012568181407864),(858,66527701630993),(866,7674638264415596716168),(867,544968543817842708),(868,122060219768903),(872,113949449821376977683742740),(873,66524480446484),(879,8120680508),(882,202318528946193),(888,1531276106215891012),(893,69827377405981),(902,59489605704199404844644805676062244868),(910,1144039658134085701),(911,180325276221445),(917,162730942472228),(919,5192923322089133148237815404273717),(920,9445732877569730281629),(922,139102651064468),(923,1116972980930379896),(924,140204713033943),(925,77077507502626042832748701),(926,116558701961237),(929,8120680465),(945,1711436585125773371),(949,572025879065493552),(953,1531279404817883165),(955,414377899525832712),(961,1477231810236153897),(968,202317387923473),(974,208915598762037),(984,122112871452864041124741140),(988,208915598770235),(993,114860497212369227316109380),(995,3416421),(998,169330495422517),(1000,3383607),(1001,3416445),(1002,1720444884832018494),(1007,140204713017564),(1008,3383679),(1009,3137917),(1012,20669964317),(1013,1148557009912430812),(1016,9445881502405955821775),(1017,477433793344028748),(1018,1148557009912299708),(1020,140202229817554),(1021,4686022494356817559590),(1023,3416405),(1026,139102651064453),(1028,7674638256168252833927),(1030,1333091880732368901),(1031,210015244730462),(1033,3137857),(1034,140204712886460),(1035,69823015305254),(1037,210563859578960),(1038,32039854985043497118449708),(1043,66524010545172),(1044,77380587431177754084917405),(1046,1139529467276009619),(1048,3416373),(1051,12544263402266236141588),(1053,3514709),(1062,2576175538225186111841110199746604),(1063,140204712829116),(1069,1391681012522254396),(1070,37783433282875301464145940),(1071,21475328041),(1073,2629929),(1075,1017933926738911410),(1077,1652879343401680972),(1078,3449161),(1083,169328817643556),(1085,21475876912),(1087,572025880273846364),(1088,170428463489062),(1089,1144036362821042318),(1090,15385071001765033975876),(1091,1711437685778645084),(1092,170432825565222),(1094,169333179981877),(1099,572025879065829446),(1100,162738794266665),(1101,37480611536678631001169948),(1102,563017030878871612),(1105,208915598884909),(1106,1711436586065240109),(1107,3514697),(1109,459413896471044117),(1110,14698610903),(1111,1139540462862303411),(1113,1531279404817883156),(1118,1878069771003273284),(1119,1148539963320828061),(1120,180324605132841),(1123,169330495365156),(1125,15385147566807593812028),(1129,837764099563708551),(1130,1139532766214004893),(1138,2695449),(1143,69825297088550),(1146,8560320698774942154901),(1147,3481897),(1149,1603336999258398788),(1151,2629913),(1154,21475328017),(1155,10330654094726774751261),(1156,9445881522747390787746),(1157,136904097587413),(1159,1148557008637190350),(1160,8560320698775009263749),(1162,69827377725500),(1163,1878069772278399068),(1164,1711436586065690677),(1165,153939748495365),(1168,62870636653085369849487502),(1169,15790975927630359339028),(1171,210015244755038),(1172,1144050653183565944),(1175,1031448570488528965),(1182,64080337249461892902092932),(1185,1477236208819552264),(1186,12102532341912316706824),(1189,1711436586065633340),(1191,891803995416363143),(1192,572025880273715260),(1193,572025880273731646),(1194,17114521813),(1196,1035944471051493460),(1197,14021128846212858413109),(1201,22012264465),(1205,999903582626250897),(1211,1819630178432040989),(1212,1040450275608510599),(1215,1711437685778513980),(1217,4026695697),(1219,1720444885033402430),(1220,8120680489),(1221,1135033560404377661),(1222,1130533264211607716),(1224,1135032458745126981),(1226,238065742643241),(1227,16644513833),(1228,24696938544),(1229,9335174024063388131496),(1232,544961945942671368),(1233,544961945942654984),(1235,1711436585126060123),(1238,68726255427601),(1240,136349106503689),(1241,1603340847884836949),(1242,12684566569),(1248,1153058409173942441),(1252,208915598639163),(1258,18790645777),(1264,8120336392),(1266,1603336998922854436),(1267,1148555359436914863),(1270,175930384293947),(1273,1139548160517439645),(1274,1333121018260430853),(1275,66525151658025),(1276,118761684983879),(1277,140202162667718),(1281,119861130412236),(1282,572024229194088508),(1283,279249567927812104),(1284,1148548762098712766),(1285,69827176546364),(1286,1531274456948449348),(1287,21542109192),(1289,122060287959111),(1295,68916815471344631917691028),(1298,1121517267924459668),(1299,572013783833526319),(1301,3252233),(1304,215511124787271),(1305,13909844948905871671304),(1308,117658213589013),(1309,139102651064516),(1312,572013780746444808),(1313,9445881521098660233422),(1315,8523395679932774629508),(1316,1720444885033402462),(1318,7674638264415596716172),(1319,6493974569610130817159),(1322,130307430326404),(1323,12102532341912451006532),(1324,170431214927919),(1325,13209345994085242626116),(1326,881501563282706316697627066372),(1332,139104932790456),(1340,1035946675981164678),(1341,196819494387791),(1342,1720444883556876350),(1344,118761685950662),(1348,140204712976591),(1351,572025880273862718),(1353,127008090284179),(1356,169328817643540),(1357,990910679573217413),(1359,69827377668125),(1360,544986138151632964),(1367,140754603065534),(1368,1819630178432065565),(1369,140204713124015),(1375,210015244730478),(1377,999917878492004445),(1380,1153061706836607121),(1381,999917878962151559),(1384,520014602449234964372709370695047522500652),(1386,138003609223383),(1387,972894631594533012),(1388,1153061707105042592),(1389,990910679572783251),(1390,93695662193775639827628036),(1393,1441291533097074736),(1398,24696963089),(1399,138554371571901),(1403,202317522141225),(1404,1711436585126035509),(1405,2400260),(1407,140204713017557),(1408,1139536064882180124),(1412,139104932782264),(1416,140754200363221),(1418,77380587633858430155210914),(1420,16040902799),(1422,32039965719555534293139484),(1424,68727597416477),(1431,140204444410040),(1434,69827377815593),(1435,1148557008704356527),(1436,1148557008100360354),(1438,10920927384338698674184),(1439,1071984270166999175),(1440,6912720937),(1441,1040453574143393927),(1443,1720444885033345086),(1444,1148557008099885213),(1446,1333122117772058632),(1449,170436315299878),(1450,8523817008),(1451,1477236208819552297),(1452,9445732881968514990237),(1454,10773132750418941878293),(1455,93098061459272188368846852),(1459,4021845121114304888878),(1461,118211795878045),(1462,1391667816369397789),(1465,16711868629),(1466,1711436585126027349),(1467,68727597342768),(1469,180326282944580),(1470,222108462866476),(1471,69827377815605),(1473,1878056575655444533),(1475,990910129817387168),(1477,1531292598890307652),(1478,1531292599561445461),(1481,210015244632123),(1482,1580821747216007212),(1483,21475876905),(1484,8523817001),(1485,1657394487230062640),(1488,202317387923497),(1489,175926021685289),(1492,140204712624285),(1493,59243416400319521383055493),(1496,4464589481486630371332),(1502,10330654112321578319948),(1505,6494042131851214160008),(1506,169330495365149),(1507,1387164214124494893),(1508,1135026966891733116),(1510,991279),(1511,27448221717),(1513,1720444884831682607),(1515,1000371018179327176932072439861),(1516,14094753694022032130095),(1517,202318663221295),(1518,9445872513899338244253),(1520,9371990951566763212966),(1521,1116978477548609557),(1522,1121522215793655977),(1523,1144000075715485717),(1525,140204444393629),(1526,1117012568382251128),(1528,1144036363022368910),(1536,222122824515613),(1541,140754603188414),(1542,1153060607727698077),(1543,77380587498748243787415740),(1547,4686035978764534849556),(1548,9408965503957450866848),(1550,5111741693517791455449574748192925),(1556,309517049787042102961060036652),(1559,837764099563724943),(1561,262473513724754995070386872324),(1562,477416199010222084),(1563,58278344491012),(1565,77380587480733291763605588),(1566,1950091627557322772),(1570,1819630178432172085),(1575,115465624213971494951698470),(1576,1035913683047981077),(1577,102762605804875805354459156),(1578,990910679170154641),(1579,999885438805221518),(1581,1441321209106374676),(1584,792374716341918343659568668692),(1586,139103052660764),(1587,125358352932996),(1591,1148557008704282786),(1596,9335183030162325938380),(1598,9408884439714182652111),(1600,169333179719709),(1605,13134568224772870938629),(1608,140204444549335),(1611,3910970976596820025348),(1614,544994935452770372),(1619,69219046926248289211367629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752572 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5c407840f1819 0x1c142018ba9009e 0x17543bd82d102da 0x1acc3e387ff0d7a) (w 0xef429e86b10fc2 0x5ec0d2878b0f26 0x1574270417b82e2 0xfc11a80a31406)) (q (w 0x161c40784ed081e 0x46c2018c55009e 0xd040b686e90e0a 0x18b41538569077a) (w 0x1f1c3ff86bd0baa 0x14dc35887e10d66 0x1dec168878f0f26 0x16740b887970f16))) (q (q (w 0x1c1201fc17b0b42 0x1ba408d82970242 0x18b430c85d50682 0x1e4c3cb85370d7a) (w 0x16842ce803f0f1e 0x27c31f403f82f6 0x1e5c53d82068243 0x146c3f586830fc2)) (q (w 0x196c1eb83db0b96 0x11843c7877305e6 0x133426380a905a2 0x7c3c689b30996) (w 0x134052813682f7 0x5ec32e85d50196 0xb4400f878d08c2 0xf8438641378152)))) (q (q (q (w 0x32c3b9865b009a 0x175434188a71076 0x118434086770cfe 0x4dc065c0a905a2) (w 0x7c090878d0ef6 0x73a090c78f02e2 0x14dc35e862d0baa 0x1e2c38281210f26)) (q (w 0xfc126826f0f1e 0x4f42128796807f 0xeec3c6812308a6 0x1e2c3c9801f0b42) (w 0x1c12090c03f07f6 0xa3c3e683d716da 0x1094559826f1212 0x1dec09e8797033e))) (q (q (w 0x1e4c00f878d0b42 0xfc090878b000e 0x231c52d81088243 0x16ec35982d11706) (w 0x118435e86bb114e 0x183a084c6b10d06 0x1e5c15383c50aae 0x296c263813f15fe)) (q (w 0x1acc3e38c9d08de 0x1aec45386b10d06 0x11843c785bb178e 0x1af430c821714b2) (w 0x48e29e81090ef6 0x183a09bc78f1761 0x48c16a81370542 0x29643c785bb178e))))) (q (q (q (q (w 0x14f410b86bd0c32 0x48e090878b007e 0x4f639288890841 0x62c2ce809d0f2d) (w 0x1acc2b4877b05a2 0x1c14201878f0a7a 0x131c5ed409d84f6 0x76c55f854d0afe)) (q (w 0x213c3cb888902ce 0x9c43828403013a 0x1f8430c826f04f6 0x2f1c35c86a30d62) (w 0x85c29e86bd0b76 0x74c09b409d8f1e 0x31bc3cb8ae3054e 0x2ac51c877b027a))) (q (q (w 0x1e3404e86c71706 0x85c0b887250246 0x1af430c862d0d66 0xfc090878b0a7a) (w 0x15f419c8c78807f 0x266a04ec3fb181e 0x2c06d8793003e 0x7444414121807e)) (q (w 0xc6402587048247 0x81402a878f167a 0x14e406d86bd0bea 0x14d4128800b0f16) (w 0x15f2025c03f0242 0x4de2ad850305ca 0x139c34187e1189d 0x34613e80d0827b)))) (q (q (q (w 0x16c200ac5510029 0x92200dc3090036 0x6bc19a8215186a 0x16ec57d8b5e827f) (w 0x1aca0b3c53b0d7a 0x2a8429d851b122e 0x1ffc3e987c282f7 0x4f4311887a833f)) (q (w 0xa9c00f878d040a 0x1c942128690834b 0x1e340b181a50f2e 0x4820dec00b003e) (w 0x1dec3828435064a 0x1c940de83fb0806 0x6943cb859b0a6a 0x2c00f878d02c6))) (q (q (w 0x6fe2cd8c0a837b 0x1f3416583ed0c19 0x28e43bd83270906 0xfec25684db0296) (w 0x6f429a81210806 0xac458a83d70b0a 0x156c0df859b0e4a 0x27c4e0803e8243)) (q (w 0x6f42cd8121007f 0xfe01f81bc8243 0xfa0dec81b0b0d 0x3243cb403f8b42) (w 0xfc00f878d0242 0x3261b98790807f 0x8ea090c14f0015 0x2f94005414f8a56)))))) (q (q (q (q (q (w 0x7466538152837f 0xaec08381d5023d 0x1a5435e862d0b76 0x41e053827b0a76) (w 0x1e3208fc0a9091d 0xcdc08141d3803e 0x4ee09d878a83b7 0x77e213842d0011)) (q (w 0x62a0f4c98d0afd 0xb0c1b1418b85a2 0x30e20e80c283db 0x2b2a0ebc59f03ad) (w 0x140454207885e 0x22e08d80b0800b 0x1a6a058c01f1485 0x1674192420f8972))) (q (q (w 0x2f608b80bc8433 0x2d201dc11d0075 0x2cc0f940118022 0x7ce13e82aa816b) (w 0x1cea110c27d182d 0x153c5ec42278856 0x8a608b82288463 0x1402119c4cf05b9)) (q (w 0x6d4072407f80fe 0x6d6106800a81cb 0x2a0a3c1470015 0x12a4005420d895a) (w 0x82e105800a846b 0x2a0c1c1830015 0x15c005405980b2 0x5360a6800a80af)))) (q (q (q (w 0x2a0c3c1870015 0x5ac005416982d2 0x52e0a5800a82d7 0x2a0a8c1510015) (w 0x61400541818302 0x27e04f800a830b 0x2a0c6c18d0015 0x5c40ad400b831e)) (q (w 0x63e0b884ae82b7 0x11fa0b8c17106ad 0x9f448a42518242 0x1c1c00286ea84bf) (w 0x9a61c489fa800b 0x1a40da8059012d 0x1af400e8c3c80d3 0x9ec29d810713c2))) (q (q (w 0xa0c00c4107814e 0x1ebc00f87a48033 0x20741948782852b 0xe040c442978f5e) (w 0x1bcc4d886968313 0xb7c0c487928547 0x452154c3bb07f2 0x82c526411589d2)) (q (w 0xce019815a8557 0x56e2408345038e 0x8d423281511221 0x154409a80dc838f) (w 0x252c24882b70ec6 0x18943e982050992 0xa0c42f86290d46 0x3c607883b081bb))))) (q (q (q (q (w 0x1f8453e89f902f9 0x3544698284856f 0xb06087811301a6 0x9e014802703b9) (w 0x10ea0eec057149d 0x3448442c382c6 0x1c093c127001b 0x42429e42c9883a)) (q (w 0xb763d587870f42 0x13740ab82e31319 0x136c0a5847c82af 0xb962d28c4485c7) (w 0x209a0d9c1b30981 0x16ec05980270686 0x229c35987ff0d7a 0x23a013c5390d76))) (q (q (w 0x183a059c06700b2 0xf345be42f398b6 0x92c61b82ba85ef 0x2f74061424b84fa) (w 0x30e2ad859d1692 0x1ce4201835b08b1 0xc2620e859d121e 0x96c0bf850b16bd)) (q (w 0x119c06187b3004e 0x1af42dd8bc5000e 0x2d2416e417f8a7e 0x296420e800702fe) (w 0x14fc35e8619042e 0x4240138c3282ff 0x1c2c41386d304b6 0x186452c817f05f2)))) (q (q (q (w 0x1af42dd8bc5042e 0xac38441098a7e 0x2f14084817f8f56 0x42629f86bd0b76) (w 0xee2ce84030075 0x1ba401d81070e09 0xef43c7879500b6 0x1af42ea85350212)) (q (w 0x13c428a403b8a7e 0x17e42d4836f03f6 0x8bc0dc81430bc2 0x4a4057825b03e6) (w 0x9f400a87ff0a26 0x1e7413e83790fa6 0x1f4c35e85bb0076 0x14fc35986b90d46))) (q (q (w 0xee0d38606802b 0xdf41cb82d30b55 0x1ffc25b81150c36 0x17ec35c86a30d66) (w 0xb341b88044820f 0x17ec35d88a7020e 0xa941508b7d025a 0x41e08d896a808b)) (q (w 0x6d403488090509 0x2f2408382ff00d6 0x10740038291044e 0xc5c38841098236) (w 0x18b414f82a50212 0x50e29f86bd0baa 0x241401d86f50576 0x6e629f86bd0c5a))))))) (q (q (q (q (q (q (w 0x26cc05482191601 0x20542bd84c70026 0x7ce003859d0ab6 0x6ec0a186b50de9) (w 0x11629f82b5008a 0xcdc0a1c531047d 0x6d411681dd13f6 0x1c084858500d6)) (q (w 0x190402241bb823a 0x1acc3e382a1054a 0x51c0dd40458a7e 0x1d0c37a81090b0a) (w 0x9bc00380df008a 0x9cc5e68906808b 0x7cc022871104fe 0x1f1c0dc826f0baa))) (q (q (w 0x14fc35e86b30ffe 0x1ecc10c816e808b 0x1acc3e38007008a 0x4c48440458a7e) (w 0x1e94015859d18a2 0x1acc3ff80450f56 0x4e003841d0a7e 0x1c14022cbcd062d)) (q (w 0x1af4162862d0baa 0x1e5429e859d0ab6 0x4e00a80130f1e 0x25403680770011) (w 0xdd400440779012 0x1de03b810986ee 0x44c294808313f5 0x6b20dcc41d1832)))) (q (q (q (w 0x202404a806b00ea 0x1dc06c88ad089a 0x6e203ac00700ae 0x18b40d380d98232) (w 0x6e20d3c53f0d7a 0x6ee08c81b9853e 0x3361f980cd00d1 0x1b7408d81b90dbd)) (q (w 0x18b408f81a7120a 0xa120d3c53f0d7a 0x33603581db019a 0xabc06681b500e9) (w 0x46414880d90b0a 0x4b41114075800e 0x26645be812d8bf6 0x1ae435182a5056a))) (q (q (w 0x4b42ff41db8a7e 0xa0413a812d979a 0x1c2c03a86ee83e7 0x9bc0ed874303e6) (w 0x69c13a82830502 0x91200ac013002a 0x46421286df053e 0x47c48287050dd2)) (q (w 0x7cc29e86bd0c5a 0x4c00a878f077a 0x4442c240138a6a 0x1e1a00ac07501b2) (w 0x1c0c055808d0496 0x241437387e90da6 0x1af42dd862d0f02 0x36629c86b30fa6))))) (q (q (q (q (w 0xa7c08e87430dcd 0x1e1c38186070612 0x36606c827d04f6 0x69e373811b0371) (w 0x1e1c0d38015074d 0x18b4482803b0dce 0x364003853f0d7a 0x29455840158026)) (q (w 0x139463284c70a22 0x156c39c88150af6 0xee3c087870b3a 0x6e43a180750dcd) (w 0x1a8c01d83e90232 0x1af435c862d0baa 0x36400a826f0a7e 0x4e009877b0026))) (q (q (w 0x183a00ac15f0319 0x1b7c34a82a10402 0xa0c08f403b979a 0x60c0ee864e80eb) (w 0x36608b8047029a 0x8208fc2d711f5 0x120c23e82cb0a5e 0x156c1624021898e)) (q (w 0x8613780208307 0x1b4432d889b0735 0x7762ce82c8834f 0x88e15788290011) (w 0x1af42ea891b02cd 0x69a113c4670a7e 0x1ffc013816705a2 0x16ec5e2888d0d66)))) (q (q (q (w 0x1074057853f0d7a 0x14fc35987c702de 0x21c3ca4027844e 0x4c00382350186) (w 0x1af42dd8bc50e0a 0x1e52043c0270a76 0x21c3c5804b01a2 0x9e013853b0d66)) (q (w 0x11fc26382cb02f5 0x21e232812108fa 0x25a068c86b09ed 0x59e08b806b036a) (w 0x67a043c235010d 0x2bea0bdc4c70596 0x32012cb5d004a 0x4fa006c41d0b3a))) (q (q (w 0x18640af82490542 0x14dc0e186bd0016 0x85400687b309c6 0xc42b083870a66) (w 0xcec1748009002e 0x11f423f88f518fa 0x9c23282350242 0x49a09fc0070026)) (q (w 0x253a093c41d0b3a 0x5ae17d816b00ae 0x30ba0cfc9e705fd 0x16445f808f00d2) (w 0x2f240b5828500ce 0x1bd408e80f70022 0x229c0b689630e22 0x1aec2ea87ff0f8e)))))) (q (q (q (q (q (w 0x1e8429b86bd0d66 0x49c20e813f1322 0x23e0038013004e 0x1864124829f0935) (w 0x14c40af853b0d7a 0x8fc00582150a56 0x70c0e582e90062 0x11fc47a833b09c6)) (q (w 0x119411a812108fa 0x5ac375413f8026 0x69e05182ed13aa 0x9040a78147033d) (w 0xd7406c849e828f 0x5a44f386eb1412 0x974482858509f6 0x69c0a3826f0222))) (q (q (w 0xdc38340d9806e 0x175431680d900ea 0x36629b86b30d7a 0x127c2958187047d) (w 0x13ec0b489e71412 0x1baa0a3c2ff0b0a 0x4b20a7c0610452 0x6bc0a783d71392)) (q (w 0x46435987d30336 0x4b603a87070a6e 0x9bc48281070dd5 0x4b417f8585028e) (w 0x175420e8707034e 0x5bc35e862d00ea 0x1d629b86b30f8e 0x5bc03a81f30a25)))) (q (q (q (w 0x36429b86b30f8e 0x49c047813f083a 0x9c0098007083a 0x4c00381e280eb) (w 0x46447a81cc811f 0x21c1eb83e30e0a 0x11f423f833b09c6 0x4c23282350242)) (q (w 0x3660478795004e 0x16cc14080250821 0x9c29c86b3080a 0x23c3ca80d90f16) (w 0x7743bd402580ea 0xa12013c0250026 0x1b41a280d304da 0x3c0048225024a))) (q (q (w 0x3dc232823518fa 0x7ec2d4407582d6 0x2c741f3834d0cbe 0xb3c13b8af90aa2) (w 0x256c26481a91296 0x3dc0f380750efa 0x241405186e70232 0x1e1c3c0827d0aca)) (q (w 0x1f1c31680130e06 0x1ae435186b30fa6 0x14ec35e85bb1902 0x1dec01280270f0e) (w 0x82c0fa4027804a 0x13ec0b482b100f2 0xbfc12e80cc80eb 0x183a047c11b0522))))) (q (q (q (q (w 0x232c152820105aa 0x1c0c1f483a705fa 0x1e040b58075011e 0x1f4c3dc86bd0c5a) (w 0x1b9437384c90d66 0x1df429c86b90d46 0x1c0938787027e 0x940098027083a)) (q (w 0x1f7a009c0250ef6 0x24bc5ba402589b2 0x9e3e987ff1716 0xd5203ac26511e9) (w 0x874433408f866e 0x3662ce8182819b 0x1af431682051329 0x12fa009c0130a7e))) (q (q (w 0xc8c0684107901a 0x8145d0834d0a22 0xc1c1a88af681a3 0x32092c05506de) (w 0xbca093c73908ee 0x2482096c21714b2 0x1ec1ad8585036a 0x1c52185950b22)) (q (w 0x15c02c8284827f 0x2a64138812c80af 0x2dac38840599236 0x1c006412d8fd2) (w 0x51e4aa8012801b 0x53e25e84b9157d 0xd40e2803303d1 0xce2bf81030a4e)))) (q (q (q (w 0x19c03585850581 0x12640b7406b800e 0xbbc540416f829e 0x4dc26f82988307) (w 0x1a443fa859b03be 0x4de003801f0fd6 0xedc512833f14f1 0x67e11a847c830f)) (q (w 0x61a0d3c20d0a8d 0x63c0ec4187803e 0x256424a83408353 0x1e2420e8690835f) (w 0x168461d86e7035e 0x1c00f8b730772 0x5c459741af87ae 0x2c656a80b08387))) (q (q (w 0x167c20e84530fe2 0xee45bf8789038b 0x6bc0f28b7306ca 0xb402d41af87ae) (w 0x72e15382b6805b 0x289c30285a50f61 0x118410b81cb016a 0x47c32483ea839b)) (q (w 0x59430286770f62 0xf04230843b0396 0x16c47f8562823f 0x6140c0893c83bf) (w 0x131c23e847b02a2 0x151c293854d005e 0x83408b801f027e 0x161403c80ea805f)))))))) (q (q (q (q (q (q (q (w 0x45c45f8261035a 0x67416340eb800e 0x20c431289050dee 0x107c08c84550f9a) (w 0x4fe1dc827d03de 0x4fa0a8c3b90389 0x6bc33881e500c6 0x1cf4095413f87ae)) (q (w 0x4dc0c387890e06 0x1bec3c4413783ca 0x61c09b870302a2 0x7940b88b08826f) (w 0xf8c03187128303 0x6061eb81510302 0x1c2c383811f0399 0x47e17c812b0e12))) (q (q (w 0x1a142d58a5b0c8d 0x11840c580b50c72 0x1c741ed83e1042e 0x1c4c3d687b70f46) (w 0x16840ec820d023e 0x5441dc801f03ca 0x1c4a05ac18107ae 0x2d41f1870916fe)) (q (w 0x7c1eb813702a2 0x25e414240b5827e 0xed41c08805105a 0x1ef208fc0b50f0a) (w 0x188c62241378ff2 0x47c3d481cb054e 0x255418587bd0c92 0xed406f87af0ad2)))) (q (q (q (w 0x3ea08fc0b50f0a 0x62414280fb85be 0x13243cf831515b6 0x844379820901c2) (w 0xe041eb85830b46 0x47c3dd8785076a 0xe041da8137016a 0x195a070c0b50f0a)) (q (w 0x31a08fc2bf11fe 0xcc080803901a6 0xce26c806d02b6 0x2417a807b0381) (w 0x9bc3798bed0066 0x119415383d30406 0x4641fb82c30f52 0x814057838f083e))) (q (q (w 0x384019c1390f3e 0xd0201cc0b507ae 0x258a09bc5d30c56 0xa1209fc05b11ca) (w 0x1fc059c0b318ae 0x6b20adc11d00f6 0x34c06a80c700d2 0xaac14780ff0202)) (q (w 0x2fb40ad800900da 0x1a6003811d07ee 0xc7c03b80670509 0x22063c057023a) (w 0x2fb4063809700da 0x1a204bc057023a 0x139c01686f3083e 0x3842c1838f0f52))))) (q (q (q (q (w 0x31e05a803907ae 0x2ce08c841f0165 0x35402b81670359 0x24036810101a6) (w 0x2cc03c807b051e 0xfdc08c816b17da 0x4dc02d4079800e 0x31c02dc0790de6)) (q (w 0x2d407083d70072 0x1eec03180e08073 0x1eea01cc0b50072 0x17e08c830900be) (w 0x1c06181390f3d 0xa5c09980d080c7 0x12143d78055024a 0x1a8c31e88f707b2))) (q (q (w 0x1b3c306883b0c16 0xd7c15282a10b76 0x1eec44688310c4a 0x1ef4070805f00c6) (w 0x88a02fc0b50072 0x181c2ce8a89166e 0x46407b841d0612 0x8b41344063800e)) (q (w 0x7dc03580eb012e 0x20c431281bb0572 0x2bc4c186f3111a 0x18c3dd827d0232) (w 0x220203cc41d01ee 0x34c0af810f053e 0x6d40a58097031a 0x223430287d101d6)))) (q (q (q (w 0x31f4004806d049e 0x260c379823508ca 0x1e7c13e80af00f2 0x18c3dd81190716) (w 0xf5c02f841d01ee 0x2d401c87bd01c2 0x17e085870e8073 0x2ce2036c0b50072)) (q (w 0x25543c24079800e 0x1ef403c87bb07c6 0x1c3c1eb841f00da 0x2f0a01cc0b50072) (w 0x139c0de406d8416 0x2d0c0e3828480f3 0x106c0db40b38702 0x20c1d940b5882a))) (q (q (w 0x31e1c380d7021a 0x104a068c2d30e3d 0x13bc42640d385e2 0x35e42d8a9881ab) (w 0x38631685d5062d 0x972075c0070359 0x1c0e44101800e 0x43e0038a468217)) (q (w 0x862099c00705fd 0x1c07f4137800e 0x52e003832e81ff 0x8a20adc0070b09) (w 0x1c1604181800e 0x30e00380c2830b 0x20da003c007024d 0xd1c5e2860d1076)))))) (q (q (q (q (q (w 0x1ef44aa800d0f0a 0x29c3d7803900be 0x1894156400d8e1e 0x96442e405f880e) (w 0x17ec2ec85e30046 0xaec0fd82570bfe 0x189407380e905fa 0x248c2da86110bba)) (q (w 0xe4233800d0f76 0x1c3c13d80a70f5e 0x8e3108784801b 0xb443bb804d00bd) (w 0x29c3d780390046 0x17e3cf870f04f6 0x197431285bb18c1 0x8c14f87731706))) (q (q (w 0xe402f87bd0c0e 0x1c3c13d80a70f5e 0xe7406b40238f3e 0x1e7c01187bb0992) (w 0x1c3c053827b001a 0x2d41d6400d8072 0x100c3c28381076a 0x139c01686f28047)) (q (w 0x107c02d87a900d2 0x160c1c7800d0806 0x8c06187bd005b 0x319c5b5405b801a) (w 0x1e1202fc8051476 0x16c006805f005a 0xb403187bc805b 0x16b43c2402d801a)))) (q (q (q (w 0x1fe449480d680b7 0x9f401c83a10146 0x16c1fe83b50702 0x3401687bb00b7) (w 0x101c2e6400d8072 0x1ea2016c7850cae 0x1ef420f810f0586 0x18e1da8955100a)) (q (w 0xb403181730f75 0xe438780a704f6 0xcc3de402d801a 0xb420180c30046) (w 0x17c3c24023801a 0x34011879f0272 0xe402d400d805a 0x3600687bb005a))) (q (q (w 0x32011c15b0309 0x8340ec402d8772 0x1cf409587088067 0xae00f802b0f5a) (w 0x16e2dc82670dd5 0x1b9c381811d0e5d 0x17e11588b304f6 0x2bc39e8c3b0dcd)) (q (w 0x16c0ce85a100be 0x188c30286530682 0x116a02dc2170396 0x1bdc20f811b0212) (w 0x6742d0871d027e 0xcc015805b0f12 0x34016803916e6 0x2be2003c02d000e))))) (q (q (q (q (w 0x1b3c52c8a7b0aa6 0x16ec28c86130d0a 0x85c2b280d70b6a 0x19e4512402b84fa) (w 0x1eb401580a3014e 0x794019c01f04be 0x3401c800712aa 0x1e64048877e80b7)) (q (w 0x16b43bf405f8f5a 0x2dfc2d6878880c7 0x1a60f2801f00c6 0x16c00680070072) (w 0x3c08c83d08187 0x18c015873d01af 0x30c00f81510b3e 0xe400381e500b6))) (q (q (w 0x242a003c02d001a 0x2202dc3fb016a 0x18e20d80b507f2 0x79400680390065) (w 0x152a019c00d00b6 0xb4019818f02e2 0xce006801f000e 0x1c006817114d1)) (q (w 0x3401c8069005a 0x3400381c30066 0x2dfc0d08220800f 0xaa4352400d854e) (w 0x11940cf402d83a2 0x82404b86f28067 0x1c3c9403983ee 0x25e20480fe80d3)))) (q (q (q (w 0x2d615c8813130d 0x1ba41dd81091591 0x75c1f189050ef6 0x1e5c01586250b3e) (w 0x79454c8b7f1062 0x7c003803f0f1a 0x1c14053827b00d2 0xfc3ca402b800e)) (q (w 0x30e0038069007f 0x1a400f878d16fe 0x2fac3cb40e7800e 0x7c003878d16fe) (w 0x3a6061802b00d2 0x1e5c2cf8425005d 0xac034801f001a 0x260c374838b0f16))) (q (q (w 0x1dec05780c304fa 0x2b62006c00701d2 0x1ba4017c109023a 0x77c2cf81d707ae) (w 0x1c3bd87970b5a 0x9f4074802b00d2 0x1e073800d0186 0xa9c15087b70c1d)) (q (w 0x21dc15d81b103aa 0x246c2dd862d0d2a 0x1c29d86bd0baa 0x6cc129860e801b) (w 0x246c5e6800d05ca 0x1a8c35e85d50c5a 0xae00385370d72 0x20143d6841f021d))))))) (q (q (q (q (q (q (w 0x1c48d812d055a 0x18b4015836d076a 0x14dc35e85bb0baa 0x76c3c4402b800e) (w 0xab4172827104f2 0x1754316891b001a 0xac00385370d7a 0x1c0c04686e68057)) (q (w 0x1c48d82ac80d3 0x14dc35e85d50c5a 0xac3cb808d800e 0x12e455f87b68057) (w 0x60c4fb40c3897a 0x39e1da8a3b0596 0x1ac43f080c30055 0x1b4a015c0070a6e))) (q (q (w 0x29e00380a7050e 0x2922006c27d0019 0x142430082890796 0x8c44a886310466) (w 0x2f5c48c8b7713da 0x1f8435e862d04fa 0x229435d88a70d62 0x14dc35987d30a9e)) (q (w 0x3401540e9800e 0x5f42aa80d2801b 0x139c3f082a7157e 0x186431680588057) (w 0x14dc35e85bb0baa 0x1cd43c44059800e 0x1e5c02c80a3015e 0x36006808d0f7e)))) (q (q (q (w 0x166003827d0da5 0x23602c80af01d1 0x1e241da838115ad 0x1c4c02c80a3015e) (w 0x340468797014e 0x14dc35887e10186 0xec003400d800e 0x51c3c7827d0156)) (q (w 0x213c13786d28077 0x159400381470f2a 0x14dc35e85bb0026 0x2d6202cc00d000e) (w 0x167421288d50212 0x131c06486e9023a 0x1ae4351879515fe 0xec00381470a6e))) (q (q (w 0x51c51c80070026 0x1e006800700b2 0x104c1b8801b0cdd 0x1ffc5bd86f10fe6) (w 0x3635d88a70d66 0xed420f8a930165 0x1efc0a387948037 0x1e3c0a387b68077)) (q (w 0x1e8c0a3878a80b3 0x29e10586c4811b 0x1c12055c0130f2d 0x1e22057c713028e) (w 0xf641b440b38026 0x34e36d80c987be 0x332074c35318a5 0x1c42066c0eb000e))))) (q (q (q (q (w 0xec07a80ff8322 0x49e00387b30f2a 0x1c2415382b70d61 0x3d41da81ed12f2) (w 0x1f840a781910e6a 0xe041c7853f0d62 0x46c091412b800e 0x29437b808312ee)) (q (w 0x28c05789d50762 0x3d41da801b083e 0x51c09580590e6a 0x14fc35e85d50c5a) (w 0x1fca00dc007024e 0xa2a041c371077e 0x1c05f824d0286 0x82c03e80948247))) (q (q (w 0x2f40918057089a 0xb8404b81190326 0x1c1437480bf049a 0x1af431681910682) (w 0x1ba203ec0070a6e 0xe9448280090116 0x213c2ce802504de 0xe3c1fd807d0f2e)) (q (w 0x14dc35e862d0242 0x6c3c78127000e 0x6c07381268037 0x1f65cc801a804b) (w 0x1f43cb89b5109d 0x6e00d8025024e 0x96003809f037d 0x6c03ec1e50f75)))) (q (q (q (w 0x2e407d8736812b 0x1cd440283b51476 0x1c04a83810036 0x1541028a40812f) (w 0x25402d8096817b 0x6e00d879300b7 0x256003809f034d 0x6e02d803f0035)) (q (w 0x29a02dc4e70879 0xff4008818100ae 0x1c08d8425017e 0x25e15381aa8023) (w 0x8fc01980bf1315 0x19144d38215098e 0x19bc321837f0826 0x9d41b384ed0332))) (q (q (w 0x228c0d58bd304de 0xa9c0778927157e 0xe3c233854f029e 0x1f4c00d81210ad2) (w 0x4240084033800e 0x1e5c03083f50dd2 0x1c07a83fd0232 0x2bc14181ce8023)) (q (w 0x6c01980590022 0x1af42ea862d0d66 0xce29b86b10fc2 0x2cfc24e84630295) (w 0x1ea423282350942 0x153c50584e509ce 0x6c14183b50702 0x29e00380f50e1e)))))) (q (q (q (q (q (w 0x29c073c9550f79 0x902019c0330f26 0x2bc13780bf1132 0xbf42fa887b0d2a) (w 0x81429c86bd0c5a 0xcc4cb80070036 0x29c07a870e814f 0x39444e40bf800e)) (q (w 0x86c1a983e50782 0x10f448a88ef140e 0x58c14182a7102e 0x39c02a87af0a9e) (w 0x1e4c05f80330036 0x22b40164033814e 0xed401987a90942 0xb605387930702))) (q (q (w 0x242a019c10908a9 0x18e016819d00c6 0x1c12053c0250059 0x23dc314815d17d6) (w 0x69410287970be2 0x1e3400d80a702c6 0xeec016801f00c6 0x1c07a401b805a)) (q (w 0x25fc0108886805b 0x5ec23e4021800e 0x184c5a9406388fe 0x23d40038063047e) (w 0x1d412040638036 0x27c10680070036 0x2c203ac0070242 0x442053c431040e)))) (q (q (q (w 0x1c11c40b1800e 0x396003823a817f 0x902073c007047d 0x1c05c40f5800e) (w 0x30600380c08173 0x87207dc0070281 0x1c0aa4111800e 0x49e00381588247)) (q (w 0x402096c0070499 0x1c0854101800e 0x4e600382908217 0xaca062c0070189) (w 0x1c16d413f800e 0x4ce00381328283 0xf209bc007026d 0x1c52e403d800e))) (q (q (w 0x52e00383348287 0xc620aac00706b1 0x1c19b4159800e 0xde003803682e3) (w 0x20205dc0070175 0x1c1284081800e 0x27e003809e82e7 0x532090c0070241)) (q (w 0x1c0b6414d800e 0x5ee0038b5c82db 0x23a043c007010d 0x1c06c408f800e) (w 0x15541e08588800f 0x12e4064802081b3 0x2a3c3ff87d30fc2 0x22429d86b30d62))))) (q (q (q (q (w 0x952010c2a70036 0x2a7c38740898fa6 0x1e1c0c880688193 0x6060c8817e80d3) (w 0x1b54316808901f9 0x153c15383690db6 0x5ca044c3d907be 0x55407380350a5e)) (q (w 0xd609681210036 0x203c55f80a301d1 0x27cc457854d01ce 0x4b4201832109b2) (w 0x961dc802481d3 0x2fc0b885311685 0xcb41c940bf81ea 0xdc4166868f0a1e))) (q (q (w 0xbc40b2881d0b52 0x5f409e851b0aaa 0x18b4153846d0faa 0x1a8c35987ff0d7a) (w 0x1f842738b930d72 0x2c2207ac5390d62 0x3d4034413d813e 0x119c04b8341029e)) (q (w 0x1ac43f086bd0c5a 0xb6207ac01b0a7e 0x19943378001179e 0x122c1a787f30826) (w 0x29f428c851b0aaa 0x1a0c35987ff0b0e 0x139c29f86b10fc2 0x141c2968a32829f)))) (q (q (q (w 0x17ec56880271456 0x2f4c276827506d2 0x261c07781290636 0x64420f817f0a9e) (w 0x1af43168121054e 0x1f8435987d30ffe 0x14fc35c86a30d62 0x6c07a877f0f4a)) (q (w 0x1a941a3829a804f 0x48438783f701d2 0x155428d8a7d0f5e 0x1ea43dd82a70faa) (w 0x9c012801b0f0a 0x188c2e5831681d3 0xf843f982f102fa 0x3a40548395070a))) (q (q (w 0x146c28e8a7d0f5e 0x1ea415387d50aaa 0x94013801b0f0a 0x3e42368b9481d3) (w 0x1864341802b0d46 0x197432986590c5a 0x1f5453e851d01d2 0x1ea427387af1726)) (q (w 0xae0138025054e 0xa1403b807317e1 0xfdc09c808100ae 0x46c20f8403025a) (w 0x1c3c0528c0080ef 0x17541a086f300ee 0x1eec01586db0c5a 0x9401387af0b06))))))))) (q (q (q (q (q (q (q (w 0x5142ed80ce8057 0x33e40e830d04ea 0x454181845f125d 0x21b41b782f114f6) (w 0x1b6435186d70d0e 0x33c1ec80f281d3 0x1a8c236812901d2 0x59431687ff0fa6)) (q (w 0x37c36d86d50db2 0xa9c06487d50ff6 0x1e142a784e70f5e 0x9c3d4802b0036) (w 0x39a013c0250242 0x16f2015c0eb0222 0x57c18180090106 0x127424f82ef05ea))) (q (q (w 0xe32041c4e509da 0xa9c5ed808308da 0x1ac43f086bd0c5a 0x1ae435186bb114e) (w 0x14dc35887e10186 0xba400b82cb098e 0x6c090847d0676 0x119411a81730b06)) (q (w 0x3340a94083804e 0x127424f82f502d2 0x5a401540c9890a 0x7ac005402b827e) (w 0xb8c064802b17c2 0x23d401280830f76 0x11f419d82e90062 0x5cc2c1801b0242)))) (q (q (q (w 0x2e0138465046a 0x1634031861901a5 0x843c287af054e 0x52c5f0821502be) (w 0x15a42718aef0336 0x11f40b9833b0016 0x9c232823511ea 0x160c00d8121004a)) (q (w 0x154507887a8017 0x2f43bf817f0152 0x9e005801b040a 0x2fc404980ed01c9) (w 0x2d0c0398531021a 0x107c1fb808f0212 0x2f4c28e858c8057 0x1f843e882a702c2))) (q (q (w 0x18e5cc800a8063 0x1bcc39588630681 0x2fc08c802b0262 0x160c20f8997025a) (w 0xae00f800b040a 0xac039cbe3023d 0x814031807d0f0a 0x7c005801b054e)) (q (w 0xdbc5cd4027804e 0x314c05685aa8057 0x1f4c45181290bf6 0x18dc4a240838ffe) (w 0x5e430783670052 0x17b431c8ba30636 0x249c27680830c4a 0xa9c3f08031130e))))) (q (q (q (q (w 0x1542a7805b040a 0x325c61481068053 0xc6c2f8802b02c2 0x188c2f586530d3a) (w 0xa610282a70052 0x17dc06783c9124d 0x188c31284ed0fc2 0xaf45d180b5099e)) (q (w 0x6540cb821b04ea 0x9ac14a82a70052 0x16c00d806306ca 0x2c10280270a9e) (w 0xc1436483968017 0x1e4a013c2d3015a 0x7dc00a4029807e 0xc60e98792802b))) (q (q (w 0x23d401080350f29 0x1c1423282350232 0x1e3c07a81910f1a 0x1e4c00d81210016) (w 0x5421c40218016 0xc4273876b054e 0x16843ca809f0a6a 0x83403a826f012a)) (q (w 0x5600581210042 0x540058b990f25 0xc459a803e8043 0x2c00a80210a6a) (w 0x5605987848017 0x2ba010c0ab0f25 0x1bda01ac059008a 0x464201806100ee)))) (q (q (q (w 0xa145f8806480b7 0x1164007807f00f6 0x4e420f80c7058e 0x1b4080400f8232) (w 0x1bdc02b800e80c3 0x18e09c8743001f 0x3440fc824315b9 0xa841b989d503fe)) (q (w 0x18643d68063001e 0x4e435d88a70baa 0x3e29d86bd0c5a 0xf5c11a801b1839) (w 0x168c0078465010e 0xd408c805b0076 0x18b43cb80590242 0x4c29d86bd0baa))) (q (q (w 0x3e00d800b002a 0x1ac0b3806d0265 0x18e08c80570212 0xbc40f085c500e1) (w 0xa8c0428aed0b56 0x21b42e386a3004e 0x189431386290ffe 0x26c43798373057e)) (q (w 0x3dc01c841d00c6 0x107403140278272 0x1ea201cc0f70272 0x9e08c81b9004e) (w 0x31f419d80f70011 0x119411a847d08fe 0x1e4c00a8121004e 0x3c00587bd0036)))))) (q (q (q (q (q (w 0x1f41f1801880c7 0x1c3c3de87af026e 0x6c005801517c6 0x3e00780630033) (w 0x27c01286150f2d 0x3e005800f041a 0x8e09181270045 0x2fc13782470571)) (q (w 0x268c5a681310f5a 0x81401a89970be2 0x1af42ea85f50c5a 0x9620f80550a72) (w 0x3c00d800b0026 0x1ef40dc8b40806b 0xd43d4800b0232 0x14ac0a04063801e))) (q (q (w 0x2c415889e7030a 0x8c05f40658202 0x464031899700ca 0xd43de841d001e) (w 0x6601a80190016 0x64005801b0041 0x10340ab82848033 0x29c097815b00ba)) (q (w 0xa7c0784023826e 0x7c3d681191682 0x3c00c83b9083e 0x2f9c2f740358016) (w 0x1eb40b18205006a 0x7c005801b0f12 0x35a01ac019001e 0x8c0a8859f0772)))) (q (q (q (w 0x167c1dc801f0036 0x10c20e815103ae 0x1e5a00dc0350032 0x44a005c01b0016) (w 0x2d0414f8aaf1632 0x18a40ae87050232 0x8140b185f111ee 0x167c09b81e5084a)) (q (w 0x2c007801f0036 0x6c29a80310032 0x2ac014400b8032 0x2e40608284801f) (w 0x84c31a8a568033 0xd4c20986030cd2 0x364027880f157e 0xb443e382a707ae))) (q (q (w 0x319c19e88088037 0xe005800305d6 0x8e16b84cb1109 0x6454d83ef143d) (w 0x107c5a1810f0942 0xa600583b50702 0x1974340826f0189 0x7f404480fd122a)) (q (w 0x1ebc3c282d10a9e 0x58c5184035932e 0x64fa81770002 0x2f8c1f182d10eed) (w 0x14a021c70f0f0a 0x282c50283e507ba 0x153c14182a7122a 0x14e38787af009f))))) (q (q (q (q (w 0xe5a02ec00b0095 0x22f2031c39301c6 0x2d1c03c86d50602 0x1f8c2f34065912e) (w 0x1e643be82a7168e 0x1ae005854f0e0e 0x1c1c3a180770dd5 0x1e6c3d082a70322)) (q (w 0xb9a036c00b0b06 0xa140a68bab0e62 0x1eac02b816b02e2 0x1a40a7841f0272) (w 0x1bd407f802d023a 0xd0415385830b46 0x53c0c040718016 0x1f84061812b00d2))) (q (q (w 0xd0415385830d62 0x28203ac6bd0c5a 0x8c1c98a0d001a 0x9bc082801b0736) (w 0x229c35987c70ffe 0x1ac43f080c30d76 0x64436f82d10b06 0x1d4242802900d2)) (q (w 0x18b4153834100e2 0x1ac43f080c30d7a 0x26242c1806d0a72 0x10fc56a400d854e) (w 0x295404e80030afe 0x201451d83b50032 0xe005873507f6 0x50c2e8863d01a1)))) (q (q (q (w 0x10dc06583170a1a 0xc2f0878505a2 0x21ec13785a903ee 0x1c3c15d827f04e6) (w 0x160c1a086f300ee 0x1e7c230807d0f5e 0xa9c273843902ca 0x322c30740038016)) (q (w 0x155410f832b16ce 0x1a8c53d87d51726 0x18a434187e10f8e 0x59400186230c4a) (w 0x1e7c27384610872 0xe00582a70f5e 0x1acc2ea87ff02d9 0x2dea00cc2d10d7a))) (q (q (w 0x174405087f30c7a 0x5b403183e107b6 0x1f84168827f0ee6 0x17342e587ff0f8e) (w 0xaec43d81fb062e 0x1dc014870f0f0a 0x1e7c2c183410de6 0x1ea4153807d0f5e)) (q (w 0x6e005800d0006 0x5b437980770e1d 0xa43c282d112c6 0x1ffc3e3886d0b9e) (w 0x1ea400d86250c4e 0x1f43cf85830006 0x2d5a001c00b001a 0xa401587850002))))))) (q (q (q (q (q (q (w 0x18a443682930d46 0x1ea402a8b970c4e 0x1e7c0018205017a 0xf2000c00b001a) (w 0x15c165864f029a 0x1452b816b008e 0x141c1d186eb0e0e 0x104c4d380d90992)) (q (w 0xa0c1b386370cde 0x1f4c3f088a701de 0x12e427784ed0c5a 0x1af435986b10d76) (w 0x254c29c8a8f0e86 0x15a42c182a7012e 0xe5cc800b0002 0x5c41428377016d))) (q (q (w 0x5ac09c808b08b2 0x2443d483d7083e 0xd04379811d086e 0x1ebc2c185690b46) (w 0x1e14153879f0992 0x352002c00b005a 0x261c45185b70f72 0x188c31287e10fa6)) (q (w 0x12006c4c90a9e 0xb43c2800d006a 0x1e7c3d782a700a6 0x600580010006) (w 0x7c0f281a90279 0x5ba001c00b0772 0x2dcc00040058016 0x1bac04c80328037)))) (q (q (q (w 0x46436d862d0682 0x1e6403582a7168e 0x8e005877d0136 0xd941318a13112d) (w 0x400183b90a6a 0xce15380408057 0x107c08c81091585 0xcc38486ed00be)) (q (w 0x14006804f0682 0x7c2c182a70056 0x400183b9033a 0x67400d80230016) (w 0x400183b9003e 0x402e87948003 0x740bd89e08007 0x16a44f285e101f6))) (q (q (w 0x9d4140881d0f8e 0xf0427784ed0d66 0x2a3c43f853902ea 0xa9c3c7879312a6) (w 0x43c580030992 0x1943c640058016 0x153c2648005003e 0xa9c000878b0006)) (q (w 0x2d5401840038016 0x1e2c0018205082e 0x1e7a000c00b0002 0xe000800b011a) (w 0x319c4ea8661170d 0x1cd44028a3b0146 0x1af42ea814707f6 0x17400580010a72))))) (q (q (q (q (w 0x2ba002c0010076 0x4c3df801900b6 0x1f1c0028015001e 0x400185390d66) (w 0x361cc87bc800b 0xe0a007c001000a 0x1c0f8870f0216 0x5430387390b3a)) (q (w 0x156c0018793001e 0x400287bb0f7a 0x3e0008010800b 0xbf405282f71641) (w 0x2e3452d8bbc8023 0x2bc007801505a2 0x1a0c45384d30022 0x18b42ea87ff0f8e))) (q (q (w 0x1af435986b10d76 0xc23080590a72 0x34008c001000a 0x9c3c9400d8002) (w 0x1ef40068015090a 0x50a00dc0010022 0x10c065804d15f6 0x54168801b0e1e)) (q (w 0x118400887af001a 0x160008003000a 0x1eb43cb80290029 0x250a006c001000a) (w 0x1444ea81491156 0x4e4142816b0dee 0x1eb438e8019015e 0x1f1c2ea8797000a)))) (q (q (q (w 0x1af435d88a70d66 0x2c00080118f46 0x1bc08c81028037 0x4b420c80090816) (w 0x39c29880bb07ee 0x64057812d0176 0x1eb4006801b029a 0x1acc3e38797000a)) (q (w 0x2c00087a30a76 0x3601487ac8013 0x6e0008797000a 0x400d80110029) (w 0x18404040118016 0x12402886f700ce 0x1e8c1a381490926 0xa3400580010232))) (q (q (w 0x1c7400c8b8d015e 0x542d38011002e 0x229c00487bf0036 0x1acc35d87ff0f8e) (w 0x43d187b70a76 0x3c05740098016 0x175402280010026 0x16429c86bd0c5a)) (q (w 0x1e4a004c0010012 0x1bca007c009005a 0x1c3dd89ad0072 0x1ef43cf800f06ca) (w 0x2c0048793000a 0x7743dd400f8002 0x1e4c3de80050f52 0xd92008c0010012)))))) (q (q (q (q (q (w 0x1c3c0088955053a 0x1ef43cf8793001e 0x2c00080050012 0x1e243cb8b73000b) (w 0x27c11e80098002 0x2cbc3bd400f800a 0x1404f8009001e 0xfc09e81e48013)) (q (w 0x107c18e400f800a 0x45c3cb819d0772 0xa741eb86f70e26 0x1eb43d181a3135a) (w 0x460058001003e 0x5e0058b2f0f15 0x1404f8b2f0021 0xba00cc009001e))) (q (q (w 0x1c14374859f03ae 0xa744d681a307ae 0x4400b80190062 0x24007809f0a6a) (w 0x63c5884005800a 0x14005801f0b3e 0x1af40b080e08013 0x56429b89a10e26)) (q (w 0x8143db87bf0f7a 0x4002899700aa 0x51c025803a801f 0x3c1cc80010016) (w 0x26840b1800c801f 0x1400087bd0f2e 0x4941078522801b 0x1f4c45386a30f72)))) (q (q (q (w 0x1ae409a816302c2 0x268c4d086b30d76 0x132402a82050a6e 0x341cc80050002) (w 0x3c02a82050006 0xe0008015000a 0x79401f83b903b1 0xb406e8712801b)) (q (w 0x243d187970f5a 0x400f818f001a 0x36a004c00b000a 0x7c0c787891922) (w 0x400580050006 0xe3c001c0030012 0x1ef401280208013 0x3e00480050002))) (q (q (w 0x17c446081631155 0xdc11b85ed0c72 0xb443d789970912 0x1c03e84c9040a) (w 0xc00780130f3e 0x1e004800b000a 0x1eec303829f00e5 0x1c0078013040a)) (q (w 0xa740048003000a 0x4c003870f0f3e 0x2c0048003001e 0x1e00080090042) (w 0x63c2f688bd0019 0x1e8c0b182d10be2 0x1c102801f0f5a 0x400180050016))))) (w 0x324400f818e8003 0x2c00280070002 0x2c00180050276 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h11 h12 h16 h27 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h112 h122 h123
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u15 := (R u27 (R u12 (R u11 Z518 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752572 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R u56 (R u32 Z1197 32) 56),(R u112 Z2370 112),Z3525⟩,⟨(R u79 Z346 79),(R u32 Z1515 32),(R Z2592 u122 122),Z3783⟩,⟨Z721,(R u36 Z1819 36),(R Z2854 u120 120),Z3948⟩,⟨Z1026,(R u121 Z2093 121),(R Z3210 u122 122),Z4118⟩⟩,⟨⟨(R u1 Z40 1),(R u121 Z1280 121),(R u112 Z2416 112),Z3613⟩,⟨(R Z455 u75 75),(R u32 (R u27 Z1554 27) 32),(R Z2644 u123 123),Z3828⟩,⟨(R u21 (R u1 Z836 1) 21),Z1905,(R u57 Z2927 57),Z3996⟩,⟨(R u85 Z1064 85),(R Z2166 u122 122),(R u112 Z3302 112),Z4146⟩⟩,⟨⟨(R u65 Z118 65),(R Z1340 u122 122),(R u112 Z2472 112),Z3660⟩,⟨Z505,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u101 (R u85 Z2742 85) 101),Z3868⟩,⟨Z904,(R u101 Z1940 101),Z3096,Z4017⟩,⟨(R u85 Z1104 85),(R u37 Z2278 37),Z3375,(R u85 Z1104 85)⟩⟩,⟨⟨Z247,(R u85 Z1481 85),(R u57 Z2490 57),Z3746⟩,⟨Z688,Z1756,(R Z2802 u120 120),Z3900⟩,⟨(R u27 Z941 27),(R u101 Z1996 101),(R u121 Z3143 121),Z4044⟩,⟨(R u21 Z1145 21),Z2347,Z3488,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 (R u32 Z1202 32) 56),Z2374,Z3566⟩,⟨Z383,Z1525,Z2613,Z3789⟩,⟨(R u79 Z770 79),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u56 Z2863 56),Z3954⟩,⟨Z1033,(R u121 Z2106 121),(R (R Z3234 u59 59) u64 64),Z4123⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1310 u28 28) u58 58),(R u79 Z2421 79),Z3617⟩,⟨(R u12 Z472 12),(R u32 Z1562 32),Z2677,Z3833⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1910 37),(R u121 Z2940 121),Z4002⟩,⟨(R u85 Z1069 85),Z2201,Z3319,Z4151⟩⟩,⟨⟨Z141,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u112 Z2476 112),Z3666⟩,⟨(R u12 (R u11 Z567 11) 12),(R u101 (R u65 Z1704 65) 101),(R u56 Z2764 56),Z3876⟩,⟨Z921,(R u37 Z1959 37),(R (R Z3101 u122 122) u123 123),Z4026⟩,⟨(R u85 Z1109 85),(R u37 Z2291 37),Z3399,(R u85 Z1109 85)⟩⟩,⟨⟨Z285,(R u85 Z1490 85),Z2551,Z3754⟩,⟨(R Z697 u16 16),(R Z1760 u100 100),(R u56 Z2812 56),(R Z3908 u43 43)⟩,⟨Z969,(R u101 Z2000 101),Z3158,Z4049⟩,⟨(R u85 Z1158 85),(R Z2352 u48 48),Z3505,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1233 u96 96) u120 120),(R (R Z2403 u43 43) u48 48),Z3572⟩,⟨Z402,Z1543,(R (R Z2619 u52 52) u59 59),Z3813⟩,⟨(R u79 Z774 79),(R u101 Z1890 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3959⟩,⟨Z1041,Z2135,(R Z3258 u123 123),(R Z4128 u43 43)⟩⟩,⟨⟨(R u65 Z65 65),Z1316,(R u79 Z2427 79),Z3639⟩,⟨Z478,(R u79 Z1599 79),(R (R Z2698 u100 100) u120 120),Z3858⟩,⟨Z883,(R u101 Z1932 101),(R u121 Z2944 121),Z4007⟩,⟨(R u21 Z1077 21),(R (R Z2221 u75 75) u123 123),Z3327,Z4157⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R (R Z1445 u76 76) u91 91) u96 96),(R u112 Z2480 112),Z3703⟩,⟨(R (R (R Z644 u5 5) u9 9) u15 15),(R u36 Z1726 36),(R u56 Z2768 56),Z3880⟩,⟨Z925,(R u37 Z1970 37),(R u57 Z3111 57),Z4031⟩,⟨Z1129,(R u101 Z2316 101),Z3436,Z1129⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u15 15),(R u32 Z1501 32),(R (R Z2567 u52 52) u58 58),Z3763⟩,⟨Z704,(R u36 Z1771 36),(R u56 Z2816 56),Z3913⟩,⟨Z989,(R u56 (R u36 Z2023 36) 56),(R (R Z3181 u58 58) u64 64),Z4090⟩,⟨(R u85 Z1170 85),(R u112 Z2358 112),Z3512,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z1242 57),(R u112 (R u79 Z2412 79) 112),Z3579⟩,⟨(R u65 Z437 65),(R Z1547 u96 96),Z2636,Z3823⟩,⟨(R u112 (R u79 Z807 79) 112),(R u101 Z1895 101),(R u57 Z2923 57),Z3983⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2142 u58 58),(R Z3263 u123 123),Z4141⟩⟩,⟨⟨(R u65 Z70 65),(R Z1336 u122 122),(R u112 Z2466 112),Z3653⟩,⟨Z495,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u37 (R u21 Z2716 21) 37),Z3862⟩,⟨Z898,(R u101 Z1936 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4013⟩,⟨(R u21 Z1083 21),(R u112 Z2255 112),Z3337,Z4161⟩⟩,⟨⟨Z179,(R u21 Z1467 21),(R u112 Z2485 112),Z3712⟩,⟨Z651,Z1730,Z2796,Z3884⟩,⟨Z929,(R u101 Z1986 101),(R u57 Z3124 57),Z4039⟩,⟨(R u21 Z1141 21),Z2335,Z3447,(R u21 Z1141 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1511 32),Z2586,Z3776⟩,⟨Z717,Z1810,Z2849,Z3941⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2060 u100 100) u120 120),(R Z3205 u122 122),Z4102⟩,⟨(R u32 Z1187 32),(R u112 Z2366 112),Z3519,(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1199 32),(R u112 Z2371 112),Z3540⟩,⟨(R Z349 u69 69),(R u32 Z1516 32),(R Z2593 u122 122),Z3784⟩,⟨Z723,(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z2855 u120 120),Z3950⟩,⟨Z1028,(R u121 Z2096 121),Z3211,Z4119⟩⟩,⟨⟨(R u1 Z41 1),(R Z1282 u91 91),(R u112 (R u79 Z2417 79) 112),Z3614⟩,⟨Z459,(R u32 Z1557 32),(R Z2645 u123 123),Z3829⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1906 37),(R u57 Z2928 57),(R Z3997 u43 43)⟩,⟨(R u85 Z1065 85),(R Z2167 u122 122),(R (R Z3312 u96 96) u120 120),Z4147⟩⟩,⟨⟨(R u65 Z127 65),(R u27 (R u11 Z1353 11) 27),(R u112 Z2473 112),Z3661⟩,⟨(R Z506 u76 76),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z3873⟩,⟨Z906,(R u101 Z1941 101),Z3097,Z4021⟩,⟨(R u85 Z1106 85),(R u37 Z2284 37),Z3384,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1484 85),(R Z2511 u33 33),Z3747⟩,⟨Z690,Z1757,(R Z2803 u120 120),Z3901⟩,⟨(R u27 Z945 27),(R u101 Z1997 101),(R u121 Z3144 121),Z4045⟩,⟨Z1154,Z2348,Z3491,Z1154⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1214,Z2375,Z3568⟩,⟨Z392,Z1532,(R (R Z2615 u52 52) u59 59),Z3791⟩,⟨(R u79 (R Z771 u75 75) 79),(R u37 Z1875 37),(R u56 Z2869 56),Z3955⟩,⟨Z1035,(R u121 Z2109 121),(R (R Z3236 u59 59) u64 64),(R Z4125 u43 43)⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1311 u28 28) u58 58),(R u79 Z2424 79),Z3618⟩,⟨(R u12 Z473 12),(R u27 Z1566 27),Z2682,Z3835⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1911 37),(R u121 Z2941 121),Z4003⟩,⟨(R u85 Z1073 85),(R Z2217 u123 123),Z3321,Z4152⟩⟩,⟨⟨(R u12 Z155 12),Z1435,(R u112 Z2477 112),Z3668⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1712,(R u56 Z2765 56),Z3877⟩,⟨Z922,(R u37 Z1960 37),(R (R Z3102 u122 122) u123 123),Z4027⟩,⟨(R u85 Z1111 85),(R u37 Z2296 37),Z3432,(R u85 Z1111 85)⟩⟩,⟨⟨Z287,(R u85 Z1493 85),(R (R Z2562 u52 52) u58 58),Z3755⟩,⟨Z698,(R Z1761 u100 100),(R u56 Z2813 56),Z3910⟩,⟨Z972,Z2009,Z3178,Z4082⟩,⟨(R u85 Z1159 85),(R Z2353 u48 48),Z3508,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1234 u96 96) u120 120),(R (R (R Z2404 u15 15) u43 43) u48 48),Z3574⟩,⟨Z403,Z1544,Z2626,Z3817⟩,⟨(R u79 (R Z775 u75 75) 79),(R u101 Z1891 101),(R u56 (R Z2882 u52 52) 56),Z3960⟩,⟨(R u21 Z1044 21),(R (R Z2138 u44 44) u58 58),(R Z3259 u123 123),(R Z4130 u43 43)⟩⟩,⟨⟨(R u65 Z67 65),Z1325,(R u79 Z2428 79),Z3644⟩,⟨Z479,(R (R Z1601 u91 91) u96 96),(R (R Z2699 u100 100) u120 120),Z3859⟩,⟨Z894,(R u101 Z1933 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4008⟩,⟨(R u21 Z1078 21),(R (R Z2222 u75 75) u123 123),Z3328,Z4158⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1449 21),(R u112 Z2482 112),Z3707⟩,⟨(R u79 Z645 79),(R u36 Z1727 36),Z2770,Z3881⟩,⟨Z926,(R u37 Z1972 37),(R u57 Z3112 57),Z4032⟩,⟨(R u21 Z1130 21),(R u101 Z2320 101),Z3437,(R u21 Z1130 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1503 32),Z2574,Z3765⟩,⟨Z707,(R (R (R Z1791 u3 3) u33 33) u43 43),Z2823,Z3915⟩,⟨(R (R Z1011 u28 28) u52 52),(R u56 (R u36 Z2030 36) 56),(R Z3183 u58 58),Z4094⟩,⟨(R u85 Z1171 85),(R u112 Z2359 112),Z3514,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 (R u27 Z1248 27) 57),(R u112 Z2413 112),Z3589⟩,⟨(R u65 Z441 65),(R Z1548 u96 96),Z2639,Z3825⟩,⟨(R u112 (R u79 Z812 79) 112),(R u101 Z1896 101),(R u57 Z2924 57),Z3984⟩,⟨(R u85 Z1060 85),(R (R Z2143 u44 44) u58 58),Z3291,Z4142⟩⟩,⟨⟨(R u65 Z71 65),(R Z1337 u122 122),(R u112 Z2467 112),Z3654⟩,⟨Z502,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u37 (R u21 Z2719 21) 37),Z3863⟩,⟨Z899,(R u101 Z1937 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4014⟩,⟨(R u21 Z1085 21),(R u112 Z2261 112),Z3339,Z4165⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1470,(R u112 Z2486 112),Z3713⟩,⟨(R u79 Z657 79),Z1732,Z2797,Z3886⟩,⟨Z930,(R u101 Z1987 101),(R u121 Z3132 121),(R Z4040 u43 43)⟩,⟨(R u21 Z1142 21),Z2336,Z3449,(R u21 Z1142 21)⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1512 32),(R Z2588 u122 122),Z3778⟩,⟨Z718,Z1811,Z2850,Z3942⟩,⟨Z1017,Z2064,(R Z3206 u122 122),(R Z4114 u43 43)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u112 Z2367 112),Z3521,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 (R u32 Z1200 32) 56),Z2372,Z3563⟩,⟨(R Z378 u16 16),Z1518,Z2594,Z3786⟩,⟨(R u79 Z764 79),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z2856 u120 120),(R Z3951 u43 43)⟩,⟨Z1029,(R u121 Z2100 121),(R (R Z3232 u59 59) u64 64),Z4121⟩⟩,⟨⟨(R u1 Z43 1),Z1288,(R u112 (R u79 Z2418 79) 112),Z3615⟩,⟨(R u12 Z470 12),(R u32 (R u27 Z1558 27) 32),(R Z2646 u123 123),Z3830⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1907 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3998 u43 43)⟩,⟨(R u85 Z1066 85),(R Z2168 u122 122),Z3317,Z4148⟩⟩,⟨⟨(R u65 Z130 65),(R u27 (R u11 Z1355 11) 27),(R u112 Z2474 112),Z3663⟩,⟨(R Z507 u76 76),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z3874⟩,⟨Z908,Z1957,(R (R Z3099 u122 122) u123 123),Z4023⟩,⟨(R u85 Z1107 85),(R u37 Z2287 37),Z3385,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z272 u5 5),(R u85 Z1487 85),(R u121 Z2516 121),Z3752⟩,⟨(R Z693 u16 16),Z1758,Z2806,Z3905⟩,⟨(R u27 Z954 27),(R u101 Z1998 101),(R u121 Z3150 121),Z4047⟩,⟨(R u85 Z1156 85),Z2349,Z3495,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1220,Z2380,Z3569⟩,⟨Z400,Z1533,(R (R Z2616 u52 52) u59 59),Z3792⟩,⟨(R u79 (R Z772 u75 75) 79),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u56 Z2875 56),Z3956⟩,⟨Z1037,Z2112,Z3240,(R Z4126 u43 43)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1312 u28 28) u58 58),Z2425,Z3619⟩,⟨(R u12 Z474 12),(R u27 Z1571 27),Z2688,Z3841⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1913 37),(R u121 Z2942 121),Z4004⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2219 u75 75) u123 123),Z3322,Z4153⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R (R Z1441 u76 76) u91 91) u96 96),(R u112 Z2478 112),Z3670⟩,⟨Z618,(R u36 Z1723 36),(R u56 Z2766 56),Z3878⟩,⟨Z923,(R u37 Z1961 37),Z3105,Z4028⟩,⟨(R u85 Z1112 85),(R u101 Z2310 101),Z3433,(R u85 Z1112 85)⟩⟩,⟨⟨Z288,Z1496,(R (R Z2563 u52 52) u58 58),Z3756⟩,⟨Z702,(R Z1762 u100 100),(R u56 Z2814 56),Z3911⟩,⟨Z981,Z2011,(R (R Z3179 u58 58) u64 64),(R Z4084 u43 43)⟩,⟨(R u85 Z1166 85),(R Z2355 u48 48),Z3509,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1235,(R u112 Z2409 112),Z3575⟩,⟨Z404,Z1545,Z2630,Z3818⟩,⟨(R u79 (R Z776 u75 75) 79),(R u101 Z1892 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3981⟩,⟨(R u21 Z1046 21),(R (R Z2140 u44 44) u58 58),(R Z3260 u123 123),(R Z4131 u43 43)⟩⟩,⟨⟨(R u65 Z68 65),Z1326,(R u112 Z2462 112),Z3647⟩,⟨Z491,(R u32 Z1608 32),Z2700,Z3860⟩,⟨Z896,(R u101 Z1934 101),Z3052,Z4011⟩,⟨(R u21 Z1080 21),(R u112 Z2250 112),Z3331,Z4159⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u21 Z1452 21),(R u112 Z2483 112),Z3708⟩,⟨(R u79 Z647 79),(R u36 Z1728 36),Z2771,Z3882⟩,⟨Z927,(R u37 Z1973 37),(R u57 Z3117 57),Z4033⟩,⟨(R u21 Z1131 21),Z2325,Z3439,(R u21 Z1131 21)⟩⟩,⟨⟨Z332,(R u32 Z1504 32),Z2579,Z3774⟩,⟨Z709,Z1808,Z2824,Z3916⟩,⟨(R (R Z1013 u28 28) u52 52),(R u112 Z2046 112),(R (R Z3184 u58 58) u64 64),Z4098⟩,⟨Z1180,Z2362,Z3515,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),(R u112 Z2414 112),Z3591⟩,⟨(R u65 Z449 65),(R Z1550 u96 96),(R Z2641 u123 123),Z3826⟩,⟨(R u112 Z818 112),(R u101 Z1898 101),(R u57 Z2925 57),Z3992⟩,⟨(R u85 Z1061 85),Z2148,(R u112 Z3293 112),Z4143⟩⟩,⟨⟨Z87,(R Z1338 u122 122),(R u112 Z2468 112),Z3656⟩,⟨Z503,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u37 (R u21 Z2720 21) 37),Z3864⟩,⟨Z901,(R u101 Z1938 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4015⟩,⟨(R u21 Z1086 21),(R (R Z2273 u76 76) u100 100),Z3341,Z4166⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u85 Z1475 85),(R u112 Z2487 112),Z3715⟩,⟨(R Z669 u69 69),(R Z1737 u33 33),Z2798,Z3896⟩,⟨Z932,(R u101 Z1988 101),(R u121 Z3137 121),Z4042⟩,⟨(R u21 Z1143 21),Z2339,Z3456,(R u21 Z1143 21)⟩⟩,⟨⟨(R u79 Z343 79),(R u32 Z1513 32),(R Z2589 u122 122),Z3780⟩,⟨Z719,(R Z1813 u100 100),Z2851,Z3943⟩,⟨Z1020,(R u57 Z2070 57),(R Z3207 u122 122),Z4116⟩,⟨(R u32 Z1193 32),(R u112 Z2368 112),Z3522,(R u32 Z1193 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z1201 56),Z2373,Z3564⟩,⟨(R Z379 u16 16),Z1519,Z2610,Z3787⟩,⟨(R u79 Z766 79),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u56 Z2862 56),Z3953⟩,⟨Z1030,(R u121 Z2102 121),(R (R Z3233 u59 59) u64 64),Z4122⟩⟩,⟨⟨(R u1 Z44 1),Z1305,Z2420,Z3616⟩,⟨(R u12 Z471 12),(R u32 (R u27 Z1560 27) 32),Z2675,Z3832⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1908 37),(R u121 Z2939 121),Z4001⟩,⟨(R u85 Z1068 85),(R Z2169 u122 122),Z3318,Z4149⟩⟩,⟨⟨(R Z139 u75 75),(R u27 (R u11 Z1358 11) 27),(R u112 Z2475 112),Z3665⟩,⟨(R Z509 u76 76),(R u101 (R u65 Z1703 65) 101),Z2753,Z3875⟩,⟨Z920,Z1958,(R (R Z3100 u122 122) u123 123),(R Z4024 u43 43)⟩,⟨(R u85 Z1108 85),(R u37 Z2290 37),Z3395,(R u85 Z1108 85)⟩⟩,⟨⟨Z284,(R u85 Z1488 85),Z2541,Z3753⟩,⟨(R Z694 u16 16),(R Z1759 u100 100),(R u56 Z2811 56),Z3907⟩,⟨(R Z959 u3 3),(R u101 Z1999 101),Z3155,Z4048⟩,⟨(R u85 Z1157 85),(R Z2351 u48 48),Z3500,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1230 u96 96) u120 120),Z2382,Z3570⟩,⟨Z401,Z1536,(R (R Z2618 u52 52) u59 59),Z3810⟩,⟨(R u79 (R Z773 u75 75) 79),(R u101 Z1889 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3958⟩,⟨Z1038,Z2117,Z3245,(R Z4127 u43 43)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1314 u28 28) u58 58),(R u79 Z2426 79),Z3620⟩,⟨(R u12 Z475 12),(R u79 Z1595 79),(R (R Z2696 u100 100) u120 120),Z3854⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1915 37),(R u121 Z2943 121),Z4006⟩,⟨Z1076,(R (R Z2220 u75 75) u123 123),Z3325,Z4156⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1443 u76 76) u91 91) u96 96),(R u112 Z2479 112),Z3701⟩,⟨(R (R (R Z640 u5 5) u9 9) u15 15),(R u36 Z1724 36),(R u56 Z2767 56),Z3879⟩,⟨Z924,(R u37 Z1969 37),(R u57 Z3106 57),Z4029⟩,⟨Z1128,(R u101 Z2313 101),Z3434,Z1128⟩⟩,⟨⟨Z291,Z1500,(R (R Z2565 u52 52) u58 58),Z3757⟩,⟨Z703,Z1765,(R u56 Z2815 56),Z3912⟩,⟨(R Z983 u91 91),(R u56 (R u36 Z2017 36) 56),(R (R Z3180 u58 58) u64 64),Z4088⟩,⟨(R u85 Z1168 85),(R u112 Z2356 112),Z3510,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨Z35,(R u57 (R u27 Z1239 27) 57),(R u112 Z2411 112),Z3577⟩,⟨Z405,Z1546,Z2632,Z3820⟩,⟨(R u79 Z805 79),(R u101 Z1894 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3982⟩,⟨(R u21 Z1050 21),(R (R Z2141 u44 44) u58 58),(R Z3262 u123 123),(R Z4132 u43 43)⟩⟩,⟨⟨(R u65 Z69 65),Z1328,(R u112 Z2464 112),Z3651⟩,⟨Z492,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u37 (R u21 Z2710 21) 37),Z3861⟩,⟨Z897,(R u101 Z1935 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4012⟩,⟨(R u21 Z1081 21),Z2252,Z3333,Z4160⟩⟩,⟨⟨Z173,(R u21 Z1461 21),(R u112 Z2484 112),Z3710⟩,⟨(R u79 Z648 79),Z1729,Z2778,Z3883⟩,⟨Z928,(R u101 Z1985 101),(R u57 Z3118 57),Z4037⟩,⟨(R u21 Z1133 21),Z2329,Z3445,(R u21 Z1133 21)⟩⟩,⟨⟨Z333,Z1507,Z2583,Z3775⟩,⟨Z715,Z1809,Z2832,Z3917⟩,⟨(R (R Z1014 u28 28) u52 52),(R u112 Z2052 112),Z3192,Z4100⟩,⟨Z1182,Z2365,Z3517,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),(R u112 (R u79 Z2415 79) 112),Z3602⟩,⟨(R u65 Z450 65),Z1553,(R Z2642 u123 123),Z3827⟩,⟨Z830,(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z3995⟩,⟨(R u85 Z1062 85),(R Z2164 u122 122),(R u112 Z3296 112),Z4145⟩⟩,⟨⟨(R u65 Z117 65),(R Z1339 u122 122),(R u112 Z2471 112),Z3658⟩,⟨Z504,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u101 (R u85 Z2736 85) 101),Z3866⟩,⟨Z903,(R u101 Z1939 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4016⟩,⟨(R u85 Z1103 85),Z2276,Z3372,Z4167⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u85 Z1478 85),Z2488,Z3742⟩,⟨Z671,Z1755,Z2799,Z3899⟩,⟨Z936,(R u101 Z1995 101),(R u121 Z3138 121),Z4043⟩,⟨(R u21 Z1144 21),Z2346,Z3458,(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z344 79),(R u32 Z1514 32),(R Z2591 u122 122),Z3782⟩,⟨Z720,(R Z1814 u100 100),Z2852,Z3944⟩,⟨Z1022,(R (R (R Z2086 u9 9) u33 33) u43 43),(R Z3209 u122 122),Z4117⟩,⟨(R u32 Z1196 32),(R u112 Z2369 112),Z3524,(R u32 Z1196 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
