import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 745551) (lf 13429734148748914294828)) (node (node (lf 1207006484530069517) (lf 1736788) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 4094009381) (lf 6107603027) (lf 1007667)) (node (lf 117110136283283) (lf 12282388627) (lf 68725987057755) (lf 69826371108926)) (node (lf 14698373275) (lf 9224227824150620029082) (lf 123710025212065) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 15906513101) (lf 69826572574823)) (node (node (lf 11745222791) (lf 125358687682646) (lf 11745222791) (lf 11745222791)) (lf 4228259887) (lf 51132995510293) (lf 17114783975)) (node (lf 47832447000599) (lf 846777897163571364) (lf 123709890928845) (lf 141304291885280)) (node (lf 14966595735) (lf 1564735) (lf 15504023779) (lf 3326257))) (node (node (node (lf 2617434119) (lf 1245208) (lf 2617434119) (lf 2617434119)) (lf 26940786647049) (lf 16040730831) (lf 132507191861423)) (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 51682885648406) (lf 16980598971)) (node (lf 12282159251) (lf 101717107859607) (lf 69825498701903) (lf 3293453)) (node (lf 158336117121048) (lf 1613893) (lf 1062977070778040484) (lf 3350935))) (node (node (node (lf 1677795333) (lf 116560312827956) (lf 1677795333) (lf 1677795333)) (lf 8560081976655523119240) (lf 7583965201) (lf 62129789599792)) (node (lf 1220629) (lf 132503030833321) (lf 1794139) (lf 139105067180253)) (node (lf 17593863929864) (lf 1531963) (lf 14967070935) (lf 3162395)) (node (lf 29139809902597) (lf 712783) (lf 1108016365720846502) (lf 3162451)))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 1794255) (lf 132507057823949)) (node (node (lf 11611021453) (lf 1884262) (lf 11611021453) (lf 11611021453)) (lf 11879686309) (lf 6107586579) (lf 67076786634802)) (node (lf 99516071190661) (lf 33538661834789) (lf 68725987057741) (lf 140203773386943)) (node (lf 14832328853) (lf 1423171021246464044) (lf 141302345474265) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3342715) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 13758931085) (lf 69826572574767)) (node (node (lf 1187857) (lf 139652339056726) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 50583239688212) (lf 16577781943)) (node (lf 10256777027746147745798) (lf 846777897163456660) (lf 15101305037) (lf 3187075)) (node (lf 12819062927) (lf 1432213954964701238) (lf 59930162520101) (lf 3309875))) (node (node (node (lf 11208302727) (lf 125354526933016) (lf 11208302727) (lf 11208302727)) (lf 26391030824968) (lf 1071978771065200782) (lf 140203773255855)) (node (lf 1812127763) (lf 26941189333009) (lf 9076798002144061571222) (lf 1144052860663316666)) (node (lf 14429642887) (lf 9076653869361651925142) (lf 12913288357932669026382) (lf 3293455)) (node (lf 1843361) (lf 5704818693) (lf 1892455) (lf 3162439))) (node (node (node (lf 2751602697) (lf 131953475846196) (lf 2751602697) (lf 2751602697)) (lf 385069) (lf 123709085573265) (lf 141303419363537)) (node (lf 29138736029701) (lf 1466419) (lf 6241869851) (lf 1153060609606910172)) (node (lf 6789122479188201341064) (lf 8254890043) (lf 17114587351) (lf 3326235)) (node (lf 55528894275589) (lf 712711) (lf 132506789388457) (lf 3178845)))) (node (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (lf 30239321546759) (lf 6241787981) (lf 139104127590605)) (node (node (lf 13758734477) (lf 117661971955796) (lf 13758734477) (lf 13758734477)) (lf 11611185293) (lf 14295916691) (lf 2023603)) (node (lf 14295408773) (lf 32988906012708) (lf 12839492372788973043788) (lf 9445881521099197104318)) (node (lf 12684894357) (lf 12685107381) (lf 8302034753247350751392) (lf 3244331))) (node (node (node (lf 13221798021) (lf 117657408552976) (lf 13221798021) (lf 13221798021)) (lf 127005338427527) (lf 1695823) (lf 13503521126143398363182)) (node (node (lf 2951695242168969052172) (lf 138553498501216) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 11879702695) (lf 990910679573217428) (lf 8389615707)) (node (lf 100615582834835) (lf 30239992635415) (lf 16980353237) (lf 3260675)) (node (lf 999887088542466190) (lf 12819325111) (lf 59380406698020) (lf 3277117))) (node (node (node (lf 1122313) (lf 139648178307096) (lf 1122313) (lf 1122313)) (lf 128105521160359) (lf 62128917192783) (lf 1974385)) (node (lf 10134659219) (lf 62125695672361) (lf 123709622509781) (lf 68727731888189)) (node (lf 1253401) (lf 101717107974313) (lf 15101321435) (lf 3277077)) (node (lf 10805780625) (lf 55531042021381) (lf 7449927719) (lf 3342663))) (node (node (node (lf 92918464454791) (lf 116560447045686) (lf 92918464454791) (lf 92918464454791)) (lf 1433773) (lf 132505178579089) (lf 9445818464107210014928)) (node (lf 10182836929063844724740) (lf 3959873587) (lf 14832853203) (lf 1153060608667254972)) (node (lf 7969822190145161576584) (lf 4501284810151336230938) (lf 53332690051153) (lf 3293473)) (node (lf 99517413531813) (lf 1468229559387799558) (lf 1941613) (lf 3342685)))) (node (node (node (node (lf 4630683653) (lf 3260783) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 7315628109) (lf 1080994217999302828)) (node (node (lf 96216999387271) (lf 131955623329876) (lf 96216999387271) (lf 96216999387271)) (lf 15906218125) (lf 1744981) (lf 1859795)) (node (lf 30238247673875) (lf 103916265447589) (lf 15101305051) (lf 141304359002337)) (node (lf 990895282853200012) (lf 139100905971885) (lf 9445746396616225063072) (lf 3178801))) (node (node (node (lf 2617319431) (lf 138548129792016) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 778319) (lf 132507192058063)) (node (node (lf 7674638247921714299016) (lf 138553766936676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226791) (lf 1761367) (lf 8255135803)) (node (lf 14429659287) (lf 30239925518358) (lf 53332690034775) (lf 3350935)) (node (lf 999903581216882830) (lf 140200551833775) (lf 130307766132901) (lf 3244351))) (node (node (node (lf 1677795335) (lf 123156577386536) (lf 1677795335) (lf 1677795335)) (lf 128105521225897) (lf 5436448785) (lf 62129722499121)) (node (lf 14161207443) (lf 97318524493969) (lf 123159866687700) (lf 68727664771132)) (node (lf 18143619751945) (lf 101717040857256) (lf 140202833862863) (lf 3227927)) (node (lf 1351717) (lf 125907840311429) (lf 9076870068535266394278) (lf 3260747))) (node (node (node (lf 92919001325701) (lf 126456051843126) (lf 92919001325701) (lf 92919001325701)) (lf 1417261) (lf 1080987069898670224) (lf 9445818464106941382832)) (node (lf 99516071190675) (lf 12282405043) (lf 16846119067) (lf 69826438225983)) (node (lf 1269907) (lf 12819325083) (lf 53332622934096) (lf 3227941)) (node (lf 125906229469349) (lf 5436383241) (lf 68727060930637) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 155653) (lf 155653)) (lf 810742502202318980) (lf 181425459019852) (lf 13429788193594314162220)) (node (node (lf 1207006484530044932) (lf 1753174) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 7315234853) (lf 5704933395) (lf 811091)) (node (lf 10268876933) (lf 12550824083) (lf 68725718605909) (lf 141304358887615)) (node (lf 14698373275) (lf 1548349) (lf 141302345490649) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (lf 96218610196615) (lf 14027432077) (lf 62129856897103)) (node (node (lf 13892706439) (lf 126458199326806) (lf 13892706439) (lf 13892706439)) (lf 7449485359) (lf 50583239802948) (lf 17114783959)) (node (lf 47832446984211) (lf 846777897163571348) (lf 139103322218709) (lf 141304291786976)) (node (lf 10403111055) (lf 69823216705591) (lf 15436906723) (lf 3162419))) (node (node (node (lf 188423) (lf 116558433779736) (lf 188423) (lf 188423)) (lf 26391030841380) (lf 14027448463) (lf 140203773452495)) (node (node (lf 1543675923) (lf 138554572243056) (lf 1543675923) (lf 1543675923)) (lf 16040452239) (lf 119311441748119) (lf 17114816731)) (node (lf 14429642899) (lf 105015642742935) (lf 69825364451415) (lf 3326221)) (node (lf 158336117121040) (lf 5704884293) (lf 1044961022799544484) (lf 3178821))) (node (node (node (lf 2751537157) (lf 123157382692916) (lf 2751537157) (lf 2751537157)) (lf 8560118005452542083208) (lf 62128917192721) (lf 62129655382064)) (node (lf 29138736029715) (lf 132503030833297) (lf 6376104027) (lf 139105067180221)) (node (lf 119307280507017) (lf 4228358203) (lf 17114587355) (lf 3195163)) (node (lf 55528894308389) (lf 843855) (lf 132506789404901) (lf 3227987)))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (lf 30239724216359) (lf 14631420108) (lf 132507057823917)) (node (node (lf 13758505101) (lf 1966192) (lf 13758505101) (lf 13758505101)) (lf 12685025453) (lf 12470404365078758055954) (lf 2056439)) (node (lf 117108257235077) (lf 33538661834773) (lf 68725718556749) (lf 9445881521099734106334)) (node (lf 12684845197) (lf 1423205656064114740) (lf 141302345441489) (lf 3326247))) (node (node (node (lf 13221601413) (lf 83572547584016) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 15906611405) (lf 69826438291535)) (node (node (lf 26940249612297) (lf 125359358771296) (lf 26940249612297) (lf 26940249612297)) (lf 4228243471) (lf 117112149942421) (lf 16577650871)) (node (lf 10256777044238889312262) (lf 1499191) (lf 16980386013) (lf 3195139)) (node (lf 14966841499) (lf 1432213954964701230) (lf 55531981545509) (lf 3178813))) (node (node (node (lf 11208351879) (lf 126454038577176) (lf 11208351879) (lf 11208351879)) (lf 128104447402149) (lf 1712209) (lf 1080995317645164718)) (node (lf 3422740499) (lf 62125695688745) (lf 1108004270019068054) (lf 2072701)) (node (lf 14429905047) (lf 9076626847213796245654) (lf 12913288357382577635406) (lf 3178773)) (node (lf 10805780625) (lf 6778560517) (lf 7449927779) (lf 3211591))) (node (node (node (lf 2751668233) (lf 138550545711156) (lf 2751668233) (lf 2751668233)) (lf 483373) (lf 132505178595473) (lf 132507191877809)) (node (lf 46730922074117) (lf 3691421747) (lf 6376087635) (lf 1153060609606910140)) (node (lf 7969714099905612644488) (lf 4228341811) (lf 17114587343) (lf 3178785)) (node (lf 10773132750418941878276) (lf 843783) (lf 128108541542568) (lf 3244381)))) (node (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (lf 56628540153895) (lf 7315529805) (lf 139104127590573)) (node (node (lf 918828891648401540) (lf 123159530176596) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218149) (lf 14698602707) (lf 2056419)) (node (lf 14295670933) (lf 32988906012692) (lf 12839492374438441812044) (lf 9445881518900173848766)) (node (lf 846764701211852940) (lf 139100906021045) (lf 9445746397716005191840) (lf 3260715))) (node (node (node (lf 7231862348606289805445) (lf 123154966773776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298439) (lf 663631) (lf 13503584177088541343790)) (node (node (lf 97316511015053) (lf 139653010145376) (lf 97316511015053) (lf 97316511015053)) (lf 12819243183) (lf 972894631594852500) (lf 8389615675)) (node (lf 118207768879251) (lf 34638307581975) (lf 16980353229) (lf 3293443)) (node (lf 999903581619568790) (lf 140200551866551) (lf 55531914428452) (lf 3309885))) (node (node (node (lf 22541129293831) (lf 98967321215016) (lf 22541129293831) (lf 22541129293831)) (lf 101716705222821) (lf 53331750412305) (lf 62129856946257)) (node (lf 10403094675) (lf 62125695639569) (lf 119311441764505) (lf 68726792364093)) (node (lf 18143619768341) (lf 101717107974297) (lf 123710025162959) (lf 3326229)) (node (lf 15100813465) (lf 11953940565911115702276) (lf 60480052543526) (lf 3162443))) (node (node (node (lf 92919001325703) (lf 117659958689846) (lf 92919001325703) (lf 92919001325703)) (lf 1532077) (lf 132506252353681) (lf 9445818464107210014896)) (node (lf 10182981044251920580612) (lf 3691405331) (lf 14832853147) (lf 2089087)) (node (lf 7969822190145161560200) (lf 12819341499) (lf 53332690051105) (lf 3326241)) (node (lf 95119098552453) (lf 663621) (lf 68727060930661) (lf 3211615)))) (node (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (lf 56628540137479) (lf 6241755149) (lf 1135039063399170220)) (node (node (lf 113809185431687) (lf 138552693194836) (lf 113809185431687) (lf 113809185431687)) (lf 8707709976289488437388) (lf 51132995625029) (lf 1859763)) (node (lf 47830433718291) (lf 103916265447573) (lf 139103053766869) (lf 141304358904033)) (node (lf 990895282450497676) (lf 16980091061) (lf 1859683) (lf 3211569))) (node (node (node (lf 73735) (lf 139647641436176) (lf 73735) (lf 73735)) (lf 26940786663461) (lf 909391) (lf 132507192058031)) (node (node (lf 7674638256168252850316) (lf 139653278580836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11745419407) (lf 52232641470487) (lf 13946306041455445753914)) (node (lf 100615582834823) (lf 34088551759894) (lf 69825498701915) (lf 3178761)) (node (lf 1318945) (lf 17114325175) (lf 128108474179749) (lf 3277119))) (node (node (node (lf 2751537159) (lf 138549740404776) (lf 2751537159) (lf 2751537159)) (lf 128105521160329) (lf 62128917192781) (lf 62129789829200)) (node (lf 12013756563) (lf 132503030849705) (lf 119311374647448) (lf 563017030879117372)) (node (lf 17593863946260) (lf 101717040857240) (lf 15101321423) (lf 3277079)) (node (lf 29140078370853) (lf 125908377182341) (lf 1071984270166999206) (lf 3293515))) (node (node (node (lf 92919001391241) (lf 131953610063926) (lf 92919001391241) (lf 92919001391241)) (lf 3288703013) (lf 1080987069898653840) (lf 9445818463007429755056)) (node (lf 117108257235091) (lf 12550840499) (lf 9224371956933029675162) (lf 69827176546398)) (node (lf 1532059) (lf 16845889723) (lf 53332622934048) (lf 3260709)) (node (lf 125905424130181) (lf 5369266184) (lf 68727060930605) (lf 3342687))))) (node (node (node (node (node (lf 155655) (lf 3342691) (lf 155655) (lf 155655)) (lf 1026915284316102788) (lf 1695949) (lf 13429788191944442740780)) (node (node (lf 9731940485) (lf 1835104) (lf 9731940485) (lf 9731940485)) (lf 7315365933) (lf 6107619411) (lf 811059)) (node (lf 12147957909) (lf 837769598330101906) (lf 53332555767885) (lf 140204578824415)) (node (lf 10403094669) (lf 68723570860085) (lf 123710025179297) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 14832738501) (lf 62129856897071)) (node (node (lf 13892968591) (lf 131955757547606) (lf 13892968591) (lf 13892968591)) (lf 4228243495) (lf 50583239802900) (lf 17114783927)) (node (lf 47832446984199) (lf 828761849185206420) (lf 15101305045) (lf 141304157569248)) (node (lf 12819062935) (lf 69823216672815) (lf 1876069) (lf 3227955))) (node (node (node (lf 319495) (lf 117657945423896) (lf 319495) (lf 319495)) (lf 22542538801160) (lf 16040845519) (lf 140203773452463)) (node (node (lf 3422724115) (lf 139654083887216) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715618958) (lf 1108007568621101266) (lf 17114816699)) (node (lf 118209782145171) (lf 7010591510958326464662) (lf 69825364418639) (lf 3211535)) (node (lf 1319065) (lf 6778626117) (lf 1062975421309026468) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 125356405981236) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034123400) (lf 101553901350691461298487312) (lf 141303419363565)) (node (lf 46730922074131) (lf 132503030800529) (lf 6241869907) (lf 141304224653501)) (node (lf 119309428007063) (lf 4094124083) (lf 140202699579599) (lf 3244315)) (node (lf 55528088969221) (lf 647175) (lf 128108608659625) (lf 3277139)))) (node (node (node (node (lf 9798992004) (lf 3260781) (lf 9798992004) (lf 9798992004)) (lf 25841275035655) (lf 1679437) (lf 139104396091597)) (node (node (lf 11610988677) (lf 2064508) (lf 11610988677) (lf 11610988677)) (lf 15906250925) (lf 14430150867) (lf 2023651)) (node (lf 117110136316053) (lf 29140480991253) (lf 12839366271999406669900) (lf 9445881521099734106302)) (node (lf 14832328845) (lf 1423205656064114732) (lf 141302345441441) (lf 3162411))) (node (node (node (lf 11074183301) (lf 100065222246416) (lf 11074183301) (lf 11074183301)) (lf 100617059360903) (lf 15906480269) (lf 69826438291503)) (node (node (lf 44533509529617) (lf 126458870415456) (lf 44533509529617) (lf 44533509529617)) (lf 7449600047) (lf 121510599237829) (lf 2056315)) (node (lf 10256777044238822162438) (lf 34638307680295) (lf 139103053717709) (lf 3227907)) (node (lf 12819030159) (lf 1432213954964668462) (lf 59930162274341) (lf 3195197))) (node (node (node (lf 11208417415) (lf 131951596797976) (lf 11208417415) (lf 11208417415)) (lf 101716705222823) (lf 6510223439) (lf 1144046262788145326)) (node (lf 5570224147) (lf 62125695688721) (lf 1108007568621101206) (lf 68727732019293)) (node (lf 118209782145159) (lf 9076653869361651826838) (lf 123710025195735) (lf 3195157)) (node (lf 15100813465) (lf 55531042086981) (lf 61029808365607) (lf 3227975))) (node (node (node (lf 79790579942186610048679940) (lf 139650057355316) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 483375) (lf 132506252353741) (lf 132507057856721)) (node (lf 46732801155093) (lf 3959857203) (lf 8255168603) (lf 1153060609606779068)) (node (lf 7969822190145161576596) (lf 4228341787) (lf 9371954918371161194702) (lf 3211553)) (node (lf 10773348923201055662084) (lf 6912925775) (lf 131957033582760) (lf 3277149)))) (node (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (lf 56627600613383) (lf 6241755205) (lf 130307497500845)) (node (node (lf 1216014783430647814) (lf 125358553464916) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12684992653) (lf 14430134419) (lf 2056403)) (node (lf 117110136283269) (lf 29140413874196) (lf 123709890978005) (lf 9408965512754617893054)) (node (lf 990879889287708812) (lf 16980091067) (lf 9445746397716005126304) (lf 3309867))) (node (node (node (lf 1105927) (lf 125353990062096) (lf 1105927) (lf 1105927)) (lf 819750800968704134) (lf 6376005711) (lf 13503584176538181550126)) (node (node (lf 6493974569610265067656) (lf 126459138850916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702671) (lf 990909030104334484) (lf 8523833435)) (node (lf 10268893319) (lf 34088551858214) (lf 9298167940976811344076) (lf 3318163)) (node (lf 999903581619568782) (lf 17114325179) (lf 59380406452260) (lf 3326269))) (node (node (node (lf 1140924423) (lf 100066832859176) (lf 1140924423) (lf 1140924423)) (lf 101716168319113) (lf 6510223437) (lf 62129856946225)) (node (lf 14161191059) (lf 11215841098488869093392) (lf 123709622509721) (lf 68727664902236)) (node (lf 13745439023113) (lf 101717107875993) (lf 140202833862871) (lf 3162391)) (node (lf 15100813457) (lf 125908377247941) (lf 131407277777063) (lf 3195211))) (node (node (node (lf 84122371432581) (lf 123157516910646) (lf 84122371432581) (lf 84122371432581)) (lf 1532079) (lf 1080987069898670284) (lf 8892402629997261095088)) (node (lf 10182981059645083369476) (lf 3959840787) (lf 14967070931) (lf 69827243663455)) (node (lf 155037179535378) (lf 12685107355) (lf 53332689952801) (lf 3178789)) (node (lf 125905692598437) (lf 565257) (lf 62129722662989) (lf 3277151)))) (node (node (node (node (lf 2508919334607006007301) (lf 3309935) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 10847144907794660253702) (lf 14027432133) (lf 1135037413527748780)) (node (node (lf 11745239183) (lf 139652204838996) (lf 11745239183) (lf 11745239183)) (lf 1433647) (lf 51132995624981) (lf 1728691)) (node (lf 30238247673863) (lf 101716973625493) (lf 14832853205) (lf 141304224686305)) (node (lf 990895282853150860) (lf 16980091053) (lf 6913040483) (lf 3244337))) (node (node (node (lf 1543626759) (lf 98966247473176) (lf 1543626759) (lf 1543626759)) (lf 22542605918217) (lf 7449862223) (lf 140203907735759)) (node (node (lf 7674638256168252850312) (lf 131956831289446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452263) (lf 5839151127) (lf 17114833147)) (node (lf 118207768879239) (lf 101717107957927) (lf 53332690001999) (lf 3178765)) (node (lf 53328528744465) (lf 17114325167) (lf 130307497435301) (lf 3309887))) (node (node (node (lf 1140924421) (lf 100067638165556) (lf 1140924421) (lf 1140924421)) (lf 6789194545579406164104) (lf 7584096337) (lf 62129789829168)) (node (lf 14161240211) (lf 132503030849681) (lf 123159866687640) (lf 68726725247036)) (node (lf 13745371906056) (lf 101717040758936) (lf 17114603743) (lf 3293463)) (node (lf 24741763391493) (lf 116561924366468) (lf 1108013067185963174) (lf 3342667))) (node (node (node (lf 756688309946753158) (lf 138550679928886) (lf 756688309946753158) (lf 756688309946753158)) (lf 4094042157) (lf 1728595) (lf 1007715)) (node (lf 12147925139) (lf 12148170899) (lf 1810525) (lf 69827176546366)) (node (lf 1794203) (lf 12550824091) (lf 53332622835744) (lf 3309861)) (node (lf 99517413499013) (lf 647245) (lf 68726792429645) (lf 3162467))))) (node (node (node (node (node (lf 141838207991812) (lf 3178861) (lf 141838207991812) (lf 141838207991812)) (lf 1026919682631049348) (lf 1794253) (lf 139104396091621)) (node (node (lf 95117487743109) (lf 1867876) (lf 95117487743109) (lf 95117487743109)) (lf 3984766962290204639244) (lf 5839151123) (lf 679987)) (node (lf 14295441557) (lf 1482805) (lf 68725987057749) (lf 140204578824383)) (node (lf 12684845205) (lf 68723570810925) (lf 141302345490593) (lf 3260711))) (node (node (node (lf 10000375941) (lf 3309947) (lf 10000375941) (lf 10000375941)) (lf 100616656707719) (lf 15906480325) (lf 69826572574799)) (node (node (lf 927837190414786694) (lf 138552827412566) (lf 927837190414786694) (lf 927837190414786694)) (lf 3154436111) (lf 46734747664404) (lf 16577781975)) (node (lf 10256632912558071889926) (lf 846776247694688404) (lf 139103322218701) (lf 3162371)) (node (lf 14966546583) (lf 1432179320012849198) (lf 59930162520133) (lf 3277107))) (node (node (node (lf 10134560903) (lf 123155503644696) (lf 10134560903) (lf 10134560903)) (lf 26391030841352) (lf 16040714383) (lf 131407143362735)) (node (node (lf 5570207763) (lf 139654889193596) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 999917878962176150) (lf 16846119099)) (node (lf 12282159239) (lf 9076653869361651925158) (lf 12913153249393756520526) (lf 3244303)) (node (lf 1319057) (lf 6778691653) (lf 1062977070777794724) (lf 3293509))) (node (node (node (lf 1677860873) (lf 126455917625396) (lf 1677860873) (lf 1677860873)) (lf 8560118009301034107016) (lf 132506252353743) (lf 132507192107217)) (node (lf 46732801122323) (lf 1080961229026328744) (lf 8255152219) (lf 141304224522429)) (node (lf 119309428007049) (lf 4094124059) (lf 14967038159) (lf 3277083)) (node (lf 55528894341157) (lf 843863) (lf 132506789404841) (lf 3342675)))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (lf 56628003282983) (lf 5436448837) (lf 139104396091565)) (node (node (lf 13758472325) (lf 2080894) (lf 13758472325) (lf 13758472325)) (lf 12684992677) (lf 14698586323) (lf 2023635)) (node (lf 12147925125) (lf 33538661720085) (lf 12839492374438441861196) (lf 9445881521099733975230)) (node (lf 14832607387) (lf 1423205656064065580) (lf 9445746397716005191888) (lf 3195179))) (node (node (node (lf 13221666949) (lf 1179664) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 8707854109071898083468) (lf 13503584177088541540430)) (node (node (lf 2951623176328392572936) (lf 131956428636256) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4058562945784431820814) (lf 990910679573217476) (lf 8523849851)) (node (lf 10268893331) (lf 34638307680279) (lf 14832804045) (lf 3252619)) (node (lf 855771900466610318) (lf 11732696719070832541742) (lf 59380406698052) (lf 3244349))) (node (node (node (lf 747680011046158471) (lf 138548666662936) (lf 747680011046158471) (lf 747680011046158471)) (lf 101716168335497) (lf 7583965263) (lf 1144045712428351662)) (node (lf 3025491222364862709779) (lf 26941055115281) (lf 1108007568553951382) (lf 68727732019261)) (node (lf 7896026202252887867526) (lf 9076653868811560468630) (lf 140202833862875) (lf 3227925)) (node (lf 15100813457) (lf 46734412128261) (lf 6913024039) (lf 3293511))) (node (node (node (lf 84122371432583) (lf 1490998) (lf 84122371432583) (lf 84122371432583)) (lf 163831125229612) (lf 123709085556881) (lf 141303419314353)) (node (lf 46732801122309) (lf 3557187603) (lf 4501428942933745877018) (lf 1139548160517701820)) (node (lf 7969822186296669536392) (lf 8254906427) (lf 1843297) (lf 3244321)) (node (lf 10773348927599370608644) (lf 6912925703) (lf 131957033566376) (lf 3293533)))) (node (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (lf 30239724199943) (lf 7315497029) (lf 139104127393965)) (node (node (lf 9731956871) (lf 126458065109076) (lf 9731956871) (lf 9731956871)) (lf 15906349229) (lf 981902380739747986) (lf 2056371)) (node (lf 1237015) (lf 32988905898004) (lf 139103322218715) (lf 141304359002353)) (node (lf 990895282853200020) (lf 12685058221) (lf 9445746397715736690848) (lf 3326251))) (node (node (node (lf 1543577607) (lf 126453501706256) (lf 1543577607) (lf 1543577607)) (lf 1035923583082487942) (lf 7449747535) (lf 140203907735783)) (node (node (lf 7674566190327676371080) (lf 131956697071716) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040468655) (lf 990910679573102740) (lf 8523833403)) (node (lf 12282175639) (lf 34088551858198) (lf 1826911) (lf 3326211)) (node (lf 999903581619536014) (lf 12819292335) (lf 130307766132933) (lf 3211583))) (node (node (node (lf 22541666164743) (lf 1376296) (lf 22541666164743) (lf 22541666164743)) (lf 128105521160357) (lf 7583965261) (lf 62129856716849)) (node (lf 10403111059) (lf 11216124826914795126800) (lf 123709622493337) (lf 68727664902204)) (node (lf 18143619768329) (lf 101716973658265) (lf 15101321431) (lf 3211543)) (node (lf 123705863905425) (lf 117111747289221) (lf 1108016365787996386) (lf 3244363))) (node (node (node (lf 92918464454789) (lf 125356540198966) (lf 92918464454789) (lf 92918464454789)) (lf 12483674284) (lf 1008921229322190992) (lf 9445818464107209818288)) (node (lf 10268876947) (lf 11289668611578937106450) (lf 14698569883) (lf 69827243532351)) (node (lf 155037179789339) (lf 16845873339) (lf 53332555735073) (lf 3195173)) (node (lf 99517145063557) (lf 663561) (lf 62129722662957) (lf 3293535)))) (node (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (lf 10847144912193109417990) (lf 14832771277) (lf 1957999)) (node (node (lf 13892722831) (lf 123159664394326) (lf 13892722831) (lf 13892722831)) (lf 3288719399) (lf 46734814781461) (lf 1126035161941164210)) (node (lf 47830433718279) (lf 103915996881045) (lf 16980353243) (lf 141304291885296)) (node (lf 12819112087) (lf 1135011022429913260) (lf 194620404039779) (lf 3309873))) (node (node (node (lf 122887) (lf 100065759117336) (lf 122887) (lf 122887)) (lf 26940786663433) (lf 14966989007) (lf 140203907735727)) (node (node (lf 7674638256168252833928) (lf 138553901154406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226767) (lf 6376054807) (lf 16980599003)) (node (lf 118209782161559) (lf 105015777091751) (lf 69825498701911) (lf 3195149)) (node (lf 158331889188880) (lf 1144019321196298414) (lf 1062977070778040516) (lf 3326271))) (node (node (node (lf 22541666164741) (lf 1474612) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123428) (lf 6510223377) (lf 508967238280806448)) (node (lf 7748434236364146507923) (lf 97318390276241) (lf 123159866671256) (lf 141304224768189)) (node (lf 17593863946248) (lf 101716906541208) (lf 140202699612375) (lf 3326231)) (node (lf 55528357437477) (lf 125358017388676) (lf 1108016365787996326) (lf 3178833))) (node (node (node (lf 756688309946753156) (lf 139650191573046) (lf 756688309946753156) (lf 756688309946753156)) (lf 7315267629) (lf 5839167571) (lf 1007699)) (node (lf 14295408787) (lf 12550856883) (lf 53332555817045) (lf 69827176415294)) (node (lf 12550627475) (lf 16845856923) (lf 53332488618016) (lf 3326245)) (node (lf 125906229502117) (lf 745549) (lf 68726792429613) (lf 3195235))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd161a286910699 0x43c0fe83970651 0x232617c8348869b 0x232e08781f70651) (w 0x1302466c6af0dfd 0x19fc25148cf88fe 0x19fc37f48d18daa 0x2356214809291a7)) (q (w 0xbac46bc0ed0625 0x1a8c2b284c491b3 0xe94105833491b7 0x1dd43c881ed04de) (w 0x1c9c39687290e5e 0xb0c05348dd800e 0x1a4434d85d891bf 0x238e090815a91c3))) (q (q (w 0xc9c0fc81f10c31 0x12ae34e84ab084e 0x239634786950e15 0x12c4303802f07bd) (w 0x123c35f86e9095e 0x23a6340833691cf 0x12c2475c6870981 0x23be37488ed8d2a)) (q (w 0x1ba2478c2eb066d 0x11fc25248f38d7a 0x23de35184c891eb 0x1abc36c48f98272) (w 0xc9c12a832291f7 0x23f609a800c84ab 0x1a3c26648ff825e 0x206c3c344c7898e)))) (q (q (q (w 0x1e1e34586e8899b 0x215a480c1cd02e1 0x434258490386ae 0x241e30388f2920b) (w 0x2234447888b110e 0x242e41287d49213 0x20363f6881b1019 0x5aa486c6bd0dd9)) (q (w 0xef413b490f839a 0x244e0e688849223 0x16ca48ac3bb0689 0xeec1a449178d06) (w 0xd5443749198d4a 0x2476420891b90ae 0x247e447891910dd 0xc52490c6af0df5))) (q (q (w 0x19fc37d492385d6 0x249e4818840924b 0x1baa494c6af0df9 0x1c64486492b8d7a) (w 0x1d8e4128762925b 0xc8a497c1c5035d 0x1d5c09449318d22 0x24d60e281689267)) (q (w 0x24de00980111245 0xa9e15582a70669 0x1bba49cc1c50361 0x17c4377493b885a) (w 0x1bc249fc4fd127b 0x1cd43ae49418c0e 0x1d7634b86ea8e6b 0x1f6a4a1c90310bd))))) (q (q (q (q (w 0x9bc20187950ff2 0x251e31f8276928b 0x1e5a4a4c3a10691 0x12c23cbc26f0e72) (w 0x1a941a4494b891a 0x253e1138344929b 0x16ca4a8c47f094d 0xe6c37649538d0a)) (q (w 0x23e62b488f892ab 0x21823acc8210eb1 0x12c2430c105020e 0x1ce43af49578a62) (w 0x256614482768ebf 0x14cc4adc60d0de1 0x257e0bc800c92bb 0x258629886bd12a9))) (q (q (w 0xc044b1c17901bd 0x1aa42ef496581fe 0xe6c19149678452 0x25ae110834492d3) (w 0x44c4b4c2f912d1 0xece1d9827692db 0x1bb24b7c59d0b65 0x17c437845878b0e)) (q (w 0x25ce35a86fe92e3 0x25d6347869d0695 0x163a4bbc6bf09f5 0x1a1c25349798a4e) (w 0x1e563ca826e92f7 0x25f60e6855d0b2d 0x25524bfc6210e01 0xb8433d49818a56)))) (q (q (q (w 0x1aac1a549838c1e 0x261e09c81b6930b 0x40c4c4c0f70019 0x263608181729317) (w 0xc4a4c7c6c70d3d 0x242c40a49918d0e 0x1c2a4c9c6310806 0x1a441549958d7a)) (q (w 0x265e410872c9057 0x186a4ccc0070f22 0x266e2df85c30526 0x12d24cec39904ed) (w 0xc94194869d0dce 0x267e27e84b48dcf 0x1f5a4cec3931339 0x265e2018007132e))) (q (q (w 0x16c24d0c2eb0621 0xe0c36b49a38cfa 0x5f428f84fa934b 0x26a630885c0934f) (w 0x9da4d5c2eb0669 0xefa4d6c395073a 0xefe0db81b106f2 0x37a39bc7390e6d)) (q (w 0x208c3e9473985fa 0x26be04184030e7a 0x128c4d8c6830b5d 0xec414782769367) (w 0xbe446483250646 0x26de17f869e936b 0x90a4dcc0fd12d1 0xbfc13b49bb83c6)))))) (q (q (q (q (q (w 0x26fe0878968937b 0x129a4e0c6af0da9 0x1afc34f49c38d06 0x271e0f185b2938b) (w 0x15fa4e4c3c7110d 0xa3433849cb88ba 0x93411a49cd8cf2 0x1b1413b49cf8562)) (q (w 0x274e08b815e93a3 0x128a4eac4630af9 0x17c436a49d7878e 0x1cbc396800693b3) (w 0xc5434384a48e5b 0x276e0bd81b28e5f 0x21da4c7c493131d 0x105c36a49dd878e))) (q (q (w 0x27864de834893bf 0x38425449e3845e 0x279e17c832093cb 0x1bf24f4c22504ed) (w 0x3b449149eb8742 0x26664cc826e93db 0xc4a4f7c1ff13cd 0x1e4413749f18d02)) (q (w 0x27ce34283348f23 0x27d6252867f0da9 0x100a4fbc67d0b5d 0xe4413b47d78fae) (w 0x19fc36c49f9872e 0x13ea4fec4a313f7 0x1b0c2b189ff82fa 0x280e30a85c09403)))) (q (q (q (w 0xc8a502c97b0629 0x3b418a4a07851e 0x36e06d83049413 0x672182c0890535) (w 0x184c2e04a0b810a 0x283e34086fe941b 0x1a508c5050945 0x57a393c7290e4e)) (q (w 0x1af43864729823a 0x28561d0833a9427 0x57a50bc2eb0671 0x13f42584a1980a2) (w 0x28761ed85c29437 0x1c5250fc5f30da9 0x3a40b04a218776 0x28960f182449447))) (q (q (w 0x2ea513c179032d 0x1a0436c4a298112 0x1d8641187609457 0x12da516c2e30175) (w 0x1ac5124a2f87b6 0x1244180869e9463 0x28d607f89629467 0x1c524b2c49112c9)) (q (w 0x8a442b4a37876a 0x65a51dc86f1473 0x5e40d74a3d82fa 0x29064e484a2947f) (w 0x1a7a521c48d0991 0x1b5a1bfc37f06fa 0x5a2522c5fb070e 0x242c3f94a4780a2))))) (q (q (q (q (w 0x152e2a5890b8806 0x28da1bac375073d 0xaec0534a378d8a 0x29261e084b6814f) (w 0x12ca525c5f10b81 0x1a142d84a4d891a 0x91a528c315149f 0x2940da4a5380d6)) (q (w 0x295e04e80bc94ab 0x67252cc6210df5 0x191413b4a5b8112 0x297e2a984c494bb) (w 0x2986249854d0989 0x1aac0a284950995 0x29962ae870e94c7 0x129a533c3c10b89))) (q (q (w 0x16742e94a699392 0x247e08b891e94d7 0x9cc17d82050641 0x29b60ec832884e7) (w 0x2512537c2910339 0x5c2538c62b0c5a 0x18845354a738092 0x29de1fb866094eb)) (q (w 0x165a53cc4670b2d 0x154c2cb4a7b8aae 0x17cc36b4a7d88ce 0x2a0630f85e094ff) (w 0x12da541c5f30b69 0x4141944a8589fa 0x2a2623083fa950f 0x2741624a8b80d2)))) (q (q (q (w 0x2a3e1178346951b 0x23ea548c61f0df5 0x5ec1c04a9389fa 0x2a5e2688a42952b) (w 0x65a54cc0e114d9 0x13411a4a9b82f6 0x225a11ac2b90686 0x25621a1c8990c42)) (q (w 0x43425949598566 0x2a7e29b88cc953b 0x1c32550c6211241 0x2a8e35085e10d26) (w 0x1772552c69b0641 0xf041fd4aa78d42 0x2aae34d83249553 0x1a54ec48d1539))) (q (q (w 0x1a9c2ee47378e6e 0xfea556c5a10bc6 0x11843314aaf80d2 0x2ace119834a9563) (w 0xeca55ac09d036d 0x80419243b38772 0x2ae615e8346956f 0x1a9435e83b90e1a)) (q (w 0x232415c834a9577 0x1b0413b82b985f2 0x1aa45474abd8d16 0x2b0635488c8957f) (w 0x23da503ca070649 0xe841a24ac38aaa 0x188432e4ac58412 0x29b61c18a6c958f))))))) (q (q (q (q (q (q (w 0x2222564c1d7105d 0xaec0db4acb87ce 0x2322566c3b7068a 0x11cc05f4acf8766) (w 0x2b4e014819c95a3 0x2b562f886ad0ddd 0x2b3a4dac2b91369 0x2aec4ce4acf8d4a)) (q (w 0x12c05a4abb85f2 0x148c2584ad78092 0x2b6e2d085d695b3 0x20bc56ec2d31115) (w 0x1c3c31f89d095bf 0xe843874ae18e26 0x2b8e34086ad066e 0x2b9617c81371231))) (q (q (w 0x18dc51b891115c1 0x1a4c2e24a378d42 0x1c3a574c6e915cf 0x2bae4e88277076a) (w 0x1c46388868b0e25 0x812389c3c71171 0x237a576c0290522 0xac46a48df888e)) (q (w 0x29e02580a691ab 0x2b9206dc37d01b5 0x134c54e437d86a6 0x278e35489e2953b) (w 0x262a48fc121123d 0x1ccc0034ae58012 0x1cae39580068e67 0x9ba003c731000d)))) (q (q (q (w 0x1e3c13747318f1a 0x9be3c9826e8f1b 0xbda3c7c7a505ed 0x1ea417b47938f4e) (w 0xbde3d182f68f4b 0x100a3d1c7d30805 0x1f6420147a78faa 0x1f4e3ed84028f53)) (q (w 0x122a201c7dd0805 0x1f9424547d58fc6 0x1f6e3f3848a8fb3 0x167a245c7e10915) (w 0x20142cf47dd9002 0x1f8e3ff859e8fc3 0x167a3f2c8030b3d 0x20a435d459f8ffa))) (q (q (w 0x1aee41386ba8fcf 0x1e023aac8230ea9 0x208c3e447819046 0x1ff641188128f93) (w 0xbda398c8230e61 0x208c3d142f79046 0x122e411848a8f47 0x1cfa2cfc8230b3d)) (q (w 0x20943a6473f904a 0x1dde41287768e9b 0x20223d6c8250f59 0x209439547ff904a) (w 0x1e36412878c8e57 0x1f8a3d3c8250f4d 0x20843a747e3904a 0x1de641087788e9f))))) (q (q (q (q (w 0x1f123c2c8210f09 0x20843e647c59042 0x1e3e410878e8f9b 0x1f723eac8210fa9) (w 0x206c3bd47dd9042 0x200640d88188ef7 0x9ba003c81b000d 0x206c3d4426f9036)) (q (w 0x1d063fc87408f53 0x1dc23a4c7f90e91 0x1fe43e347718ff2 0x1f3e3fc87ce8f8f) (w 0x1fda3f7c7f90fdd 0x1fe439947f78ff2 0x1f4e3fc87d28e67 0x1dfa3dfc7c10f7d))) (q (q (w 0x1f043b4477f8f82 0x1e2e3e0878a8ed3 0x1ed23a9c7c10ea5 0x1f043a147b58f82) (w 0x1dce3e087728e87 0xd123d0c7c10f41 0x101c47347c193c6 0x200e34283148ff3)) (q (w 0x32402c1e314a1 0x1712404c13b0262 0x1a64409c6dd0be2 0x206625b84b309fa) (w 0xc4240dc1e30b69 0x2662410c1e312a6 0x784411c2ef05da 0x1772412c3170626)))) (q (q (q (w 0x20a611488278d52 0x19c6304846d0ce1 0x1864473c2970dd9 0x12dc213869513c7) (w 0x148c528c8ef0962 0x2bc6175831295df 0x25124a6c3b31299 0x16c42d9827f082e)) (q (w 0x121c1f4872c95e7 0x7dc1924af58982 0x278c3744af785f2 0x2be6233858e93c7) (w 0x12440064afb8ab2 0x278a57fc90515fb 0x922580c4af084e 0xc42581c2d300ca))) (q (q (w 0xf0425a4b0583c6 0x29fc3408b04960f 0x178430f86fc9613 0xcda585c6930d5a) (w 0xb41904b0d85d2 0x9ce13982fb161f 0x1b52588caed0339 0x265a589c5b10cfa)) (q (w 0xfea58ac4830902 0x116c2bf4b1788ba 0xca40ec85b29633 0x12a425180e10d06) (w 0x25ee4bd83129637 0x2c7610782151331 0x90a58fc6bd0e1d 0xc8a590c1d90412)))))) (q (q (q (q (q (w 0x2fa139c2fb04e6 0x764576824900a2 0x4643964b238472 0x2c9e0448276964b) (w 0x174a594c06b02c1 0x2cae2ce86210426 0x100a596c53b12e5 0x5d2597c45108b6)) (q (w 0x1a5c37740c98192 0x22c19386191663 0x2cce0ce8aed0112 0x132a59ac5f50cb5) (w 0x195c3804b378d2a 0x57411f833a9673 0x2cf61098a6a9677 0x2cfe003875b0259))) (q (q (w 0x24fe2bf893f0cc5 0x265a5a0c2fb1529 0xbc44cc4b438232 0x2d1e58a84a4968b) (w 0x269a5a4c7e50d11 0x269e35f85610926 0xbf424a814301bd 0x2b5a5a5c0fd02f2)) (q (w 0x16b41fd4b4d830a 0x12940a98336969f 0x54c586832696a3 0x203c3024b0d81c2) (w 0x47439b4b538fa6 0x5840af80eb01ca 0x464072815a96ab 0x17c02b873696af)))) (q (q (q (w 0x2d5e5ab8b5516b3 0x1cdc1788119066d 0x77c108820b0f2e 0x2d6e124824703ca) (w 0x4645aec2f3066d 0x2d7c5ac8b5a96bf 0x2d6e2d3868896b3 0x15ea5b0c4ff0945)) (q (w 0x90a5b1c4ff0a76 0x15a458f4b65843e 0x1a8c58f4b678d46 0x2dae27e897096d3) (w 0xea61d4826d0759 0x19821d6c5ab0d11 0x2c542534b6d8c3e 0x2c662828b1896df))) (q (q (w 0x12d4599829911a9 0x14c408986ef033a 0x6ec32882390d2e 0x2bb419348d5891a) (w 0x23542988113033a 0x2cca46ac1bb0472 0x235441885310226 0x194411c81bb037a)) (q (w 0x1e8c3f4851091ab 0x20ba5b9c4e316e3 0x14c43774b75838e 0x2de6035824896ef) (w 0x14c45bdc1130961 0x2dfe21586ec96fb 0x198a5c0c1150961 0xfec1248b838b5a))))) (q (q (q (q (w 0x1bea5c2c06b08ba 0x1a0419a4ad595aa 0x1ac1e383fa970f 0x2e2e10883389713) (w 0xcdc07582111689 0x2cee5af8b3b0676 0x2e225c6c5f10cb5 0x2d25c7c88708ba)) (q (w 0x22025c8c0970112 0x137c2634b8f971e 0x2e5621e865a9727 0xce4592c11d1649) (w 0xbcc07a815c972f 0x9140f28b97065e 0x23545c74b998e9e 0x2e6e035815e91ab))) (q (q (w 0x15fc1e080e1133d 0x1ac22e83fb02c2 0x2e76310865a933f 0x2354441848d133d) (w 0xfc246ac39b171e 0x17cc2d74b8f8422 0x2e86283857e973f 0xe225d1c6af14fd)) (q (w 0x2e9e3988ba58f56 0x2ea636e86d506d2 0x2c4a5d5c5f30a0e 0x1cb25d6c5f30a0e) (w 0x1e4410880eb01ca 0x19fc3598339094a 0xd8c5d34baf8d02 0x2ebe59d8baf0db2)))) (q (q (q (w 0x8ec3c88b990669 0x19f435985b10482 0x2eac4404bb18d02 0xb2c168888d110e) (w 0x2e925d5c8d5060e 0x116c35883690f46 0x198c36e86d508a2 0x141c5d685f303be)) (q (w 0xeac13787ba88a3 0x19825dac3631767 0x141c4e54bb788ba 0x223422888869773) (w 0x23545d58881060e 0x16d412083fa88a3 0x123408984b50782 0xac1ef4bab8be6))) (q (q (w 0x67425a8bbb8852 0x15dc5d54bbd8226 0xb442f98ba909fa 0x267c44683070596) (w 0x1ac42a5499f891a 0x1bf25d5c8fb0db2 0x1f4c2a5879506c6 0x23544cf8886977f)) (q (w 0xbc4344445188a2 0x267e2b384c691ab 0x1df25e0c6b30db1 0x2f160f78bc38e66) (w 0x221a5e3c6a30e29 0x2ef2228c451170a 0x67457683270d3a 0x1146228888295db)))))))) (q (q (q (q (q (q (q (w 0x2cec3cd83a30f19 0x1bf259dc27f05ae 0x1c025c2c2a10546 0xb5c5e4c2a10546) (w 0x1a0433f8b509797 0xc9c17c835c96a3 0x1041224bcd8652 0x1e6a5e7c05702be)) (q (w 0x1ffe16b86030ffe 0x132a5e8c27f0826 0xd7423e86ab0296 0x27241cd8b1b0946) (w 0x15bc0a884df0472 0x180a5e9c88d0932 0x275a5eac7a3100e 0x17c1224bd78902))) (q (q (w 0x14c41cd8bbc97b3 0x2f6e0dd8881091a 0x2e125eec27f17a9 0x2e1e150829f170e) (w 0x9142ce804507e1 0xb5c135827b15e6 0x1e9c3cd87cb170e 0x1bea5efc4390a76)) (q (w 0x2bcc33e859d0c62 0x205416b826b04f6 0x1e625f0c7a70f36 0x2f9616b8be38e62) (w 0x22325f3c0190b69 0x1f7a5edcbd317b6 0xe8c19a47df8f46 0x2fae13f860297d3)))) (q (q (q (w 0x3d25f4c2f117d1 0x2a325f6c7270e96 0x1c5c4ca4a8d876e 0x2fc61dd8b1e97df) (w 0x2fce0af823f0671 0x2f7a5fac01902c1 0x1d7c2014bdf80d6 0xb5a5fbcbcf025a)) (q (w 0x1e8c13b8799053a 0x9ec5e683990726 0x3840618bf703b2 0x1ac22a816102be) (w 0x10d4228823902a2 0x11545ef4bf98a76 0x168a5efc45117f2 0x265417c869f0c6e))) (q (q (w 0x123435e86a30e2e 0x2fee38b8b6897f3 0x222c4378bf9111d 0x1e3c3c84bf99102) (w 0xaf44ce478f86d6 0x14dc2288bf897fb 0x22225fcc45f17be 0x187c31b8bff967a)) (q (w 0x223c38b86a3132a 0xf2c3954c019116 0x2f7c6008bf89807 0x14dc5e9845108be) (w 0x2f4e5ed857f0af6 0x325edc6310df9 0x22325efc14d028a 0x1e842014bd397a6))))) (q (q (q (q (w 0x9f42fe82d717f3 0x14ec2a086d5170a 0xcea602c6af11f6 0x2ebc603c2a1053e) (w 0x1e6c14f82d6975f 0xf442d6872b048a 0x54c08c811d0952 0x2ebe13f8baf02ae)) (q (w 0x9f45a882a11751 0x2d465d786dd0daa 0x133a5d7c5751711 0x3026246814b0d46) (w 0x302e440888f10de 0x54c08e801d0e59 0x2042d385a902ae 0xd9439f8689066e))) (q (q (w 0x2f945af879b0f3a 0x303613f8bb505ae 0x47400381e50489 0x2d7c19d87b102ae) (w 0x9b4150829f0712 0x2eac35884eb181a 0x2eae13f85fd0a96 0x8ec607c2a10669)) (q (w 0x2c4c13e86811762 0x122a5d8c6dd0daa 0x1b646068bb516be 0xb5c5f287990d66) (w 0x1eba608c5fd04fe 0x1b640f283890e5a 0x55c08e8681048a 0xa7c5af833b066a)))) (q (q (q (w 0x3044609c26d0542 0x2ec413f8bab0802 0x6f45d78c051816 0x4b25d5c537060e) (w 0x5840af80e50086 0x1ea43ad8c0500ca 0x1abc36a85fd0a76 0x100c5ab857f086a)) (q (w 0x17f429d857f086a 0x3d25abc6af0daa 0x1d2c3ad812d0002 0x57c06187a30f52) (w 0xc1c602806502c2 0x17f429d857f086a 0x2ebe5ab86af0daa 0x18c45d8c59d0d11))) (q (q (w 0x25145df82f11817 0x1ea43ec87d3103a 0x1940b0815f0186 0x17f45ab8baf180a) (w 0x14ec36a8b8504fa 0x10d422886af11f6 0x9f436e4b578afe 0x152a5dfc5ff175f)) (q (w 0x2f5e2bf843517ae 0x30162fe83cd1365 0x2cf41f84bd797ae 0x30c07a8001025a) (w 0x18cc035816102be 0x1d343aa87c90ffa 0x2efc16b879b0f32 0x2cfa319c57f086a)))))) (q (q (q (q (q (w 0x30c0f28c118086 0x30560b0815f048a 0x305e39b87d107e1 0x4640f2811d167a) (w 0x1ac0af8245182a 0x1b5260ac57f086a 0x30662fe840f13ee 0x18cc151829f1829)) (q (w 0x2f5c22f8bab060e 0x11445d5857f16ae 0xd8c5f2463397a6 0x2d5e47d88cd1792) (w 0x23da5d5c569111d 0x128c2b4814b08fa 0xf1c447886f09be 0x2d4424c856f02a2))) (q (q (w 0x2f3247bc1bd060e 0x9144fc8b5183b2 0xd3c0db8209013a 0x1a8c2b482f90296) (w 0x223c43781130776 0x5440358881105e 0x2f5e0de81bb0472 0x16ca609cbbf1825)) (q (w 0xcd411d82111806 0x1e9c5da86830912 0xbc422686d9181a 0x2ea45f2879b0d66) (w 0x6f45df8c1305ae 0x2d5c47b8bd71832 0x18cc2bd8579037a 0x11441838bd3177e)))) (q (q (q (w 0x1cac08e8bf28c67 0xb5c5f2879b05e2 0x2d5e31b88be91ef 0x5825dfcc011119) (w 0x16c25e9c05f01d6 0x1ac1224c018b3a 0x30365f68b289807 0x1cda5fac05f17e9)) (q (w 0x7940b0815f0186 0x15a43874c138482 0x21bc35e83bb0d46 0x220260ac88d111e) (w 0x2586446888f12c2 0x9043428bd10b61 0x306e0af8bf3180e 0x231a60ec41317d5))) (q (q (w 0xdbc1d54c1f8ad2 0x308e31b86789843 0x300a612c59d0b5d 0x7945f34c27843e) (w 0x1c9c6098bd897cf 0xc9a5ecc8071022 0xbe4609c88d133a 0x30ae0b080e11853)) (q (w 0x223c31f83b91425 0x30a6614888d1116 0x1d343d3850501e9 0xa7406182d70f36) (w 0x794615815f02c2 0xc1c0ec827b0482 0x30ae20c8bd48e9b 0x2bce57985b104d6))))) (q (q (q (q (w 0x30b620a84190b69 0x1cb43f680e50a21 0x1bf2617c7d70f52 0x18c41358c31874e) (w 0x1e8440e8b8505ae 0x100c3e9867d0f76 0x2f7460085b10f52 0x138c2b9874d185a)) (q (w 0x106c4d7474d8a82 0x79459f803d015e 0x30b45fb403d8186 0x57c0b080c3007a) (w 0x15043a68065059e 0xf62b9857109c6 0x127427280c70915 0x167421d8630818f))) (q (q (w 0x1ff40ae80c70d12 0x8b45938ad68e9b 0x2d2c5e6810f001a 0xd3c446882f0736) (w 0xe841b5874d022e 0xd8435b86ff0df6 0x90416b8be50f32 0x8e40a881d904f6)) (q (w 0x2f2417c86ab058e 0x1ffe13f87fe8e9b 0x26be355814b069d 0x8246014ad785f2) (w 0x19f437f83a115ae 0x1d3461687ff0b62 0x2f2422881bb037a 0x1e3c21b8c0a8e9b)))) (q (q (q (w 0x1ff406386ff0df6 0x5843cc86b70186 0x90416b8be502be 0x1e3e5e4830704f6) (w 0x18c440f878b184d 0x16c433e86fb086e 0x2f443c78bcf1802 0x2f323c7c57d1792)) (q (w 0x5444468b278736 0x1940b080e10472 0x1bfc33e8af297ef 0x8241a783a1165a) (w 0x45c5fb81d9048a 0x1e3c032845302be 0xf45e4874d0afa 0x18cc43786ab05f2))) (q (q (w 0x464395403d88a2 0x57c3cd8453823a 0x9ec12081e505ae 0x2fd45a18bf28e9b) (w 0x2f742d885b50d0a 0x20a3c7cbcf185a 0x1cf404a80af0836 0x46439587270e8a)) (q (w 0x7943a6815f023a 0x15043c7827b0482 0x1cf62b9857109c6 0x1a142508b3b0b5d) (w 0x57419d83391732 0xb5c3ce823b0482 0xb5c3cd845304f6 0xfc23a2c27b03ca))))))) (q (q (q (q (q (q (w 0x10ec318881d0f9e 0x912579c3390422 0x1bec57981570666 0x16c4342867d0dfe) (w 0x1d1461687ff1802 0x18c23a2cb87037a 0x1cb437d8817086e 0x2f3c08c867d17ea)) (q (w 0x306c60085b10b6a 0x117c5c38bd10e9a 0x2e1c39e87450afa 0x18cc2288307007a) (w 0xc9c34b86ec807b 0x1d163cb88108e7b 0x13fc07a474d97d6 0x1ffe35b86fe81eb))) (q (q (w 0x223c579c7171115 0x2d0e1c783709677 0xbc43cd84530671 0x2232229cbe505ae) (w 0x8fc0ae4b3b9676 0x2e244b04b998672 0xf459d86330aee 0x2cec60a496188a2)) (q (w 0x1bb418d8aba97a3 0x30a4446888f0d7a 0x2aee59d886f0d56 0x2fb25eec4190b5d) (w 0x1d4407a84030a0a 0x46408e8737000e 0x2aea07ac15f02c2 0x2eac5df475189fa)))) (q (q (q (w 0x1d460ec87511577 0x20441b887b5071d 0x139c13f8beb0e9a 0x3d43c78be709d2) (w 0xccc14f8161185a 0x3d65cd82450662 0x2fac2da84a11819 0x2f3c183872d1016)) (q (w 0x5845cd8119185a 0x2fac4068510871f 0x10041c78bd317ce 0x30b4183816101ea) (w 0xeac13588f681eb 0x16c434283350542 0x1c5ec87bb17d6 0x3d402f8065047e))) (q (q (w 0x2f3c6168b9b0232 0xf44b0875117a2 0x1cf201ec4510c66 0x123425a40f58736) (w 0x31c066815c871f 0x1b5c2d486890916 0x1e645f2836b06c6 0x6f42b982d7119a)) (q (w 0x1abc5c285010a0e 0x10c5f6475184f6 0x1e3e0af81610186 0x141c12081e50ea2) (w 0x1bec21d8be08ea3 0x140428481bd0ae6 0x4b2406c6af170a 0x167410f87890e6a))))) (q (q (q (q (w 0x30c5f68bf50b66 0x9140af873582c2 0x23de5e786af170a 0x1bea4b0c5ff0b69) (w 0x2efe2a0857d086e 0x2f462ff827d0dad 0x23dc109833317b5 0xb5c032824502be)) (q (w 0x1e8c3d38799102a 0xc1c3a8880d177e 0x2e1428085090a0e 0x2c1a3a8c6af17a2) (w 0x1b5a406c48d0226 0x1a043d88389169e 0x2d7c19a811d000e 0x114c13682a1180e))) (q (q (w 0xc1c0de857717ae 0x90413d85070ea2 0x1a22229c1e50476 0x1b5a2d4c6cd0b52) (w 0x114c3c748f793ee 0x7941208507060e 0x1e3e0618bec88a7 0x16d25a7c0310019)) (q (w 0x1e3c5944bd98da6 0x1e725f0c30717b7 0x9fc10f82d70f0a 0x16cc2da829f0b3a) (w 0x2f8402f8bf5048a 0xb2439a824497c3 0x2e6c1838be100ca 0x5d239acbd7179e)))) (q (q (q (w 0xb5c1b8879b0ec6 0x19f413f86d317ca 0x16d414f83310666 0x17c5fa82450b66) (w 0xfea5ebc11917b6 0x1e3c5fa8bdb88be 0x2e6c5eb806502c2 0x141c2808307179e)) (q (w 0x17fc4d18bd0979f 0x2041e5801c97a3 0xb5c3cd873f0e56 0x46408e8245053e) (w 0xfea00ec15702a6 0x2ed434486d70b4e 0x2e6419b80c702b2 0xb5c35982f10f32))) (q (q (w 0x2f4400e8c0717ca 0x1cd45e781bd0aee 0x141c284875108a6 0x762288633007a) (w 0x1ca201ec22f069d 0x74443408180ae 0x114e00b8244803b 0x1c922d3c27f175d)) (q (w 0x18ce38787150c6e 0x1cd60f2805f0491 0x1a2239fc23d0671 0x1043c747518196) (w 0x2e66123815f02c2 0x44c5e681d90491 0x8e444688810736 0x1cd40358b98975f)))))) (q (q (q (q (q (w 0x2d425ccc01d060e 0x1ac0b0824901c2 0x8e40a8888d0736 0x2d465cc8507003a) (w 0x2204035880d07f5 0x123408984b4901b 0x15dc27e880c979f 0x2c445e6480d96a2)) (q (w 0x2f5e1d086fe9623 0x2d442bb8b891019 0x2d460ec85b4901b 0x2f8620784131365) (w 0x91c25180411629 0xfec5f0844d02be 0x1ac1e3816101d6 0x2e66406801d1732))) (q (q (w 0x18fc1de86ad0e29 0x223c5d586d90d46 0x2c441c189f911f6 0x22044458baf0226) (w 0x6ec035823902a2 0x1ae45da86d8975f 0x1f443d3878d16b2 0xfec22683f10f96)) (q (w 0x8445d485ad0bfa 0x77c12382130416 0x18c25acc06b0492 0x2ebc5cc4bf3902e) (w 0x2ebe228801d101a 0x2f842268045132d 0x128c5c484810906 0x2fd61e3806b048e)))) (q (q (q (w 0x2fd25fbc5410dfd 0x2ebc035824903ca 0x1bf25d7c80d003a 0x183c4954c0b8d6e) (w 0x10940194c0d8732 0x34205805103b2 0x6240c682470486 0x824025809f09e6)) (q (w 0xeec56b81b70366 0x2eac4478b4b0296 0x21bc5ac8aba8313 0x20bc0dd83070312) (w 0x25645914189837a 0xe0c0db8bcd0762 0x23ec2b3809f08d6 0x1474297888d0816))) (q (q (w 0x52c11c85310226 0x2aee5fa8880831b 0x222c0dd8151031a 0x63639a81bd105e) (w 0xa2456bc2dd04ed 0xe0c1398bcd1646 0x223420588fb08d6 0x14c4089851d0a5e)) (q (w 0x6341ae8abb0472 0x8e40a887350312 0x6ec5d7880d003a 0x6f441784511116) (w 0x11ac05d401d9732 0x187c4f54189813e 0x11ac31c8448831b 0x2432139c567013e))))) (q (q (q (q (w 0x7444344518e2e 0x103c20988d0803b 0x1f4c40786008e6b 0x27ae40f8630901b) (w 0x133a55dc60f0535 0x2a5211ac715046a 0x1ac436c4b238d82 0x18ec11785d896b3)) (q (w 0x2ebe38b8c0c9733 0xeba00ec01d1105 0x1a4c38a43af8f76 0x306e1d9870e97eb) (w 0x128a613c48d099d 0xec413b4c298902 0x30d636086ee9867 0x128a61bc43b1679))) (q (q (w 0x45c2634c3988fa 0x175c15e82769877 0x183c34986c10bba 0x2ea61ec6f10dda) (w 0x10941ef4c3f810a 0x404620c4b10966 0xb045754c438016 0x30366068b69132a)) (q (w 0x1baa622c63b0bbd 0x311e13b899d0c1e 0x12c425984250815 0x1c2c34985d69893) (w 0x31361de8ae09897 0x313e2a0853b0fa5 0x31462a0853b0fad 0x102a5b0c48116c1)))) (q (q (q (w 0x31562b08c538ace 0x197262bc14b1231 0x17cc3314c598c6a 0x317622f857c98b7) (w 0x133a62fc6970649 0x1a642ee4c61822e 0xe0c4fe4c63899e 0x17cc4d94c659636)) (q (w 0x1ab436a4c678a0e 0x31ae35886d498d3 0xc8a636c3830db9 0xb043254b0f961e) (w 0x31c65b4899518df 0x23ca639c08b0339 0x2ea63ac60d0a5a 0x1c3263bc2dd013a))) (q (q (w 0x2a3a63cc63f077a 0x27e41914a8f876e 0x25c05a4c7b8226 0x31fe220864c98fb) (w 0x15f25edc06717b5 0x57a640c44d0872 0x17f42d74c8380b2 0x109c1ef4c85878a)) (q (w 0x322610d8338990f 0x1e543c88733164a 0x25c042800c9917 0x32646c0bd017e) (w 0xd1a647c07100ee 0x157c2624c918442 0x325614181ea9927 0x325e1e880eb0951))))))))) (q (q (q (q (q (q (q (q (w 0x19f438a861f0ba5 0x49a64cc6d90d5a 0x317264dc0070eb6 0x17cc32e4c5d837a) (w 0x327e3528a12993b 0x12da2c0c5810b0d 0x181c37445878a46 0x31961e38c649943)) (q (w 0x23da559c6a91565 0x1772651c3c70be6 0x18242e34ca58092 0xd2c024816e994f) (w 0x32ae2f885ae9953 0x15fa656c45d0af9 0x8645354caf88c6 0x5b402381729963))) (q (q (w 0x32d608b88ce9967 0x2fa46fc8df0e29 0x123c25a4cb78112 0x237e34b88de9973) (w 0x32ee30581ff0b81 0x15e265ec3c71635 0x3845234cbf88ba 0x33062d085c0948f)) (q (w 0x330e081807502d1 0x132a55cc2c11571 0x8241a24cc5891a 0x332607684a4998f) (w 0x1bea665c36d074d 0xa0c5ea4ccd8c4e 0x46c08f8736999f 0x1f5c2018af519a3)))) (q (q (q (w 0x33563bc87d699a7 0x2a2266bc4d11295 0x148c3784cd980ce 0x27be1cb89ee99b7) (w 0x331266ec10f156d 0xf1c2544cdf829a 0x6840d3819499c3 0x138c27584a48343)) (q (w 0x338e3578688834f 0x3396257802f0961 0xca419182fd169d 0xbac3444ce7896a) (w 0x33ae31f871099d3 0x33b638882c3036d 0x1642482c4d71209 0x2940db4cef839e))) (q (q (w 0xd5c0fc832899e3 0x1a8431b870a99e7 0x33de1b488d499eb 0x23e624684d311f1) (w 0x33e631e85590e21 0x12d267dc6430bc1 0x156c6784cfd8b7a 0x18f42b5871099e3)) (q (w 0x340635e898099ff 0x5a2681c6110ddd 0x12ca682c1cb00f6 0x12da683c4b1084a) (w 0x5242634d098a42 0x34360a484ce9a17 0x164a687c6070b81 0x18341ef4d118392))))) (q (q (q (q (w 0x19c0af4d138c0e 0x1c2c637870e9a2b 0x345e0de89d498df 0x255a68cc2090675) (w 0x346e24684d3020e 0x131268ec6950dd9 0x18844944d1f8d2a 0x348e0fc83249a43)) (q (w 0x163a692c06502c1 0x12442584d278aaa 0x34ae15986769a53 0x170a696c2990c35) (w 0x156c2c84d2f8b42 0x25de2a689769a63 0x1c42699c5250961 0x186a69ac43f0882))) (q (q (w 0x22c05f4d37852e 0xe6c4a04d3988e2 0x34f63a787ae9a77 0x171a606c7171819) (w 0x8e42f54d3f83b2 0x350609c816a8bd7 0x252a6a1c5070945 0x13226a2c10d09a6)) (q (w 0x15842644d478926 0x4ec6544d498926 0x352e0e9816c9953 0x1a746a6c3bb069d) (w 0x1c744a04d4f8d4a 0x354e355834e9aa3 0x1af430387170dd1 0x28863528a209aab)))) (q (q (q (w 0xd2a6abc523095d 0x4341924d598452 0x94017816e9ab7 0x240609f890082df) (w 0x1bba521c6ab1485 0xbe41924d5d89fa 0x7e407c83249abf 0x358e14882029ac3)) (q (w 0xc8a6a6c6a51a99 0x7e46af4d6586a2 0x23ac19c4d6786a2 0x27e41da8b409ad3) (w 0xb745a0c27713a2 0x40c0064d6b85c6 0x18ec16d86729adb 0x9926b7c6f1135a))) (q (q (w 0xd1a6b8c22505b6 0x1a842eb4d738d52 0x106427184029aeb 0x26de35489b69aef) (w 0x35e631b86a10bbd 0x35ee1d183a51289 0x20a26bec0310405 0x26b461a4d7f8b42)) (q (w 0x3bc39b4d8184ee 0x141c4fe4d8381ce 0x124408087389b0b 0x145c24989769b0f) (w 0x1a3c38c8a6492ef 0xecc64f4d898d2a 0x4844758336993f 0x36361b982769b17)))))) (q (q (q (q (q (w 0x363e37686e9052e 0x1b5c00b87371aed 0x364618886d90626 0x9726c9c1370689) (w 0xc4a00fc029003e 0x124c64948239046 0xe1c36c4c938d46 0x365e26c816c9b2b)) (q (w 0x131a6ccc3f30af1 0x17126cdc13f09aa 0x17946bf4d9d8c2a 0x4945c581ec9aff) (w 0x1e543c887330ef2 0x368614186dc9b3f 0x192e16184470c95 0x36861c38da10621))) (q (q (w 0x4946d1c0450671 0x369e35886889b4b 0x25b26d4ca07159d 0x1aa4547496d86a2) (w 0x36ae2f98b12951f 0x13026d6c3b70689 0x13026d7c7150a6e 0x1a741924925924a)) (q (w 0x36ce0ff8a0c9b63 0x36d631b86a11425 0x15e26dbc3830ddd 0x1ea43ec4db989fa) (w 0x36f621383dc9b77 0x1c546dfc695099d 0x1abc29f86fa9b83 0x12440bc87389b87)))) (q (q (q (w 0x31161128c449b8b 0x371e09d807302d1 0x18626e4c38312e1 0x5a26e5c42d0532) (w 0x14c43764dcd826e 0x374634a84b49b9f 0x373a6e9c0e11491 0xb6452b4dcf8d7a)) (q (w 0x16626ebc07b1bab 0x1ad4344443f887e 0x376e20885109bb3 0x198a6eec147036d) (w 0x2a526efc4190822 0x2a044924a9585fe 0xd141a381170d36 0x2daa6f0c53f0d52))) (q (q (w 0xc41ee4b6b8706 0x183c31b8c9e9bc7 0x1834236867a9bcb 0x12342688ad88cf7) (w 0x5f4364869e9bcf 0x37ae0de89ca9bd3 0x3072696c42d1a59 0x1c5c6da4c1d8cb2)) (q (w 0x2bde1a88af69b6b 0x337a57dc71b15f5 0x179c6b84cdf8d56 0x35861ab8d609ae3) (w 0x371a622c5e71889 0x146c3fc4dc786aa 0x30162858c048ff3 0x31c2484cb3b1211))))) (q (q (q (q (w 0x1a2c5854c718d46 0x2f4613d8bd09617 0x323211ac6a30469 0x1a843194c8d838e) (w 0x35be2f38d6e8c67 0x1f603e800900fd 0x1fe23d840508f1 0x11e62ed868d0bbd)) (q (w 0x310a23dc2fd1ac1 0x10445f045db8922 0x2f862088c188bbf 0x303239ac50b0e69) (w 0x78c4914c0d8d46 0x13fc28284029833 0x35862ce89c69887 0x33f269dc52b1a75))) (q (q (w 0x1bb4378873d0d2a 0x33f6089839b0a62 0x1a5425a8031190d 0xe6c4aa873d0de2) (w 0x20aa6f6c5310226 0x52c437482b80d6 0x275c5b5881a9bdf 0x372c0ce4b6b9042)) (q (w 0x26626f9c6f11be3 0xa841b180c30086 0xce412183150622 0x37d610982eb1356) (w 0x37d4121827d0621 0xc526fac21305d6 0x9141758df50022 0x37de3f086889beb)))) (q (q (q (w 0x9126fcc1e90629 0x26526fdc21500ae 0x84c19c4dfd8e32 0x1afc28f89549bff) (w 0x168e2d1869e9c03 0x378a701c4270de1 0x360c6214e05884a 0x2fc2703c9d7094e)) (q (w 0xd9419a4bf18d4a 0x27cc2e94e0986c6 0x382e15182a113e7 0x31fa706c12102b9) (w 0xfa439b4c7f856e 0x1292708c4031c1f 0xdf44634e138d06 0x3856435884f10fa))) (q (q (w 0x152270bc3ed132d 0x16ba70cc7a70fe6 0x386e34183c50bea 0x38763518493099d) (w 0xce270fc1c5036d 0x388e0918e2185e6 0x389628589df0945 0x3c2713c2a90c69)) (q (w 0x365a714c7270e96 0x9ec0f74e2b86ae 0x3b40728bc49c5b 0x9140ae827b01d6) (w 0x5b25e2c06b048e 0x35a2717c13301f2 0x191423c4e318242 0x38d632287149c67))))))) (q (q (q (q (q (q (w 0x29fa71bc13502d1 0x29742f049a39346 0x10fc2c94a5d8d42 0x38e62838578887f) (w 0x48409181251c51 0x38f629586ee9c77 0x38fe3518555099d 0x390623685290b29)) (q (w 0x390e27284eb0af1 0x391614f82a90cc1 0x355a666c67f1999 0x9fc5a94e4789a2) (w 0x1f62724c65b0cc2 0xbe46b244eb89d6 0x29561de8a548fb3 0x65c15f82951b19))) (q (q (w 0xafe0d98939032a 0xcdc19a80410251 0x359602384c69273 0x363635a85430df5) (w 0x1bf2725c1cf0361 0xf3c2534e4d91d2 0x150c2a28944879f 0x394617688d69c9f)) (q (w 0x394e23784690815 0x1ba272ac71917e1 0x12d272bc9e30c26 0x10442bd4e598d32) (w 0x11344a24e5b8afa 0x1ccc3c4821c9cbb 0x376c3d487ec9cbf 0xd2c11082769bb7)))) (q (q (q (w 0x398634586970d82 0x398e14982890ce9 0x102a5e1cbc303d9 0x174a732c5330a3e) (w 0x84c733c3390d0a 0x8641d289aa9cd3 0x380e2128e029cd7 0x97a736c1e30629)) (q (w 0x1ba2737c2650046 0xa5c0ce4e718d2e 0xd4c15c4e738532 0x4f46b2816a9ceb) (w 0x290e09f8a429acb 0x39de3d187e90a19 0x5c5e144e989d2 0x196a73cc3110626))) (q (q (w 0x39ee31386fb086a 0xf1c253830f0b69 0x100c1f48d829cfb 0xfa46c187e09cff) (w 0x9bc1d74e8187ce 0x3a0e0f38310875f 0x38a2742c35113cd 0x14e43eb4e878186)) (q (w 0xa8c3184e898a7a 0x253411089bc9d17 0xd4c55b49bd868a 0xf0c4cb4ab78212) (w 0x35663548d589d1b 0x1782747c1150969 0x48419b4e918412 0x141c2524e9385d6))))) (q (q (q (q (w 0x3a5e29f88cc9d2b 0x92274cc5e30bb1 0x1ac7064e9b83c6 0x3a7e09f834a9d3b) (w 0x91a750c2130669 0xbac7504ea38426 0x3a9607b816c9d43 0x12a2753c0ed02b9)) (q (w 0x17ec4a24ea98782 0x3ab61c287949d57 0xcea757c065048d 0x1a843864eb18df2) (w 0x3ad635485e09d67 0x35f62e08d7d0b7d 0x1a2275bc4870d11 0x1bdc3444eb98fba))) (q (q (w 0x3af608181689d77 0x29ca75fc1230981 0x4fc0b8404d809a 0x3b0658a84a294e7) (w 0xcd2761c5250b29 0x43c0064ec5941e 0x391e2468e469d8f 0x3b26291848d19c9)) (q (w 0x1e32765c9750991 0x364a766c7830502 0xc3c2544d9386aa 0x3b4617c83469d9f) (w 0x7aa769c4bf0675 0xa142d84ed5802e 0xbbc58e4ed78502 0x1cdc3e84ed985da)))) (q (q (q (w 0x3b761e38d609db7 0x1e42499c72b1265 0x140c36a4edf8ef2 0x1a441904ee18d62) (w 0x3b960738c9a9dc7 0x2512773c797103d 0x78c6004ee98c4a 0x1abc36b4eeb8be6)) (q (w 0x3bbe29f8cac9ddb 0xc5a778c50114e1 0x14fc2bc4ef383b2 0x25ea77bc45d1deb) (w 0x4e42634ef981da 0x3bf61e384a69df7 0x3bfe07480e31915 0x56a780c5010af1))) (q (q (w 0x141c6324f038232 0x1f6e39b87da98cb 0x32562d98c950b5d 0x2d1a782c0e3132d) (w 0xc425a3c3c30792 0x1f341f84f0785da 0x2fa65f48be49e13 0x3c2e2a0862b0df5)) (q (w 0x25ea3c7c0190f1d 0x2662786c0ed078e 0x140c6144f0f97a2 0x2cfa788c3c71853) (w 0x1f7c2324f1385de 0xc040a08a3488cb 0x3940ae47df8922 0x16ca78ac11b146b)))))) (q (q (q (q (q (w 0x15fa78bc1e507a2 0x3c6622a83fb082a 0x11541e28bdd0afd 0x3c76592815a9e37) (w 0x3c7e20187730385 0x3c86535823b1801 0x572791c3851ca1 0xbcc3444f2580d6)) (q (w 0x3ca628586d49e4f 0x1982601c2131805 0x1ac1fd4f2b8c4e 0x91a797c4111e5b) (w 0x8443964f31854a 0x1adc4a24f338f22 0x233a79bc6b51e6b 0x138c36a4f398242))) (q (q (w 0x54c47a4f3b8d62 0xe1436b4f3d919e 0xe0c3784f3f8d66 0x3d0e1a888c89e83) (w 0x2e7a7a2c27d1289 0x6a405a4f47878e 0x3d1e2ce8f468353 0x19847a4c27f0cb5)) (q (w 0x1ea43f6850e9e97 0x320e08f8c828fdb 0x15fa7a6c4150fd9 0xdb40bb4f4f8a0a) (w 0x3d4e3c687829ea3 0x196a7aac5f91ced 0x17e436a8f578822 0x3d6e0a58a969eb3)))) (q (q (q (w 0x3d6a7a9cf530439 0x11fc7124f5b8d56 0x3d7e1e487369ebb 0x28ba7b0c4611c89) (w 0x149425b4f638222 0x3d9e13d83109ecb 0x38aa7b4c4fd1ded 0xf1c4104f6b820a)) (q (w 0x3dbe33e85d29edb 0xe327b8c62114b2 0x3af27b9c7310f56 0x140472e4ebd80f2) (w 0x3dd628389d69cbb 0x3dde28484550afd 0x1cb27bcc2ad0cc1 0xab42e94f7b824a))) (q (q (w 0x1c3ad4f7d854a 0x200c4e34f7f9272 0x12a2401c1e3078e 0xa143314f818792) (w 0x37d60f18df49f07 0x1cb248bc3c7122d 0x47c0ae4f8581de 0x1141234f8780ae)) (q (w 0x10f421a86609f13 0x3e360218e869f17 0x7941244f8f919e 0x3cec70c4f918022) (w 0x39562ae8e549f27 0x1caa7cac01b0491 0x1c6458f4f978422 0x3e6e1f787369f33))))) (q (q (q (q (w 0x128a7cec71d1301 0x3d27cfc3cd17ba 0x1a2207ac71d0a56 0x10ec4904fa189ce) (w 0x26527d2c5451f47 0x143a7d3c6370d42 0x11fc77e4fa98802 0x1cdc02b8f889f57)) (q (w 0xeec38d87109f13 0x36d27d6c6370aba 0x19f437e4faf8776 0x207c2018e8b1f3e) (w 0x1a147cf87a69f63 0x1adc3188371102a 0x1da43cb81751816 0x140c5ac4fb19f62))) (q (q (w 0x3ec67d88e189f67 0xfa42ef84e3185d 0x3ac23f8b8913ae 0x3c442014fb58872) (w 0x17fc36b4fb78e6e 0x3eee1e684a29f73 0x3ef61098e23132d 0x2e247da85df1f6d)) (q (w 0x3ed607280eb0872 0x222a7dfc6ff111d 0x1af422886ef171a 0x2f247984fc1911e) (w 0x21bc72a888e9f87 0xdac3d24fc5910a 0x92414f821e9f8f 0x5445934fc9848a)))) (q (q (q (w 0x1e0c7e481d901c2 0x55408d80eb0e56 0x233c08f83e71f56 0x1464294840a9f97) (w 0x8bc4fc8bcc8a53 0x222444782f91a9a 0x3edc21d892110de 0x7647e5888d180a)) (q (w 0x55439587831f92 0xf9c7d580e101d6 0x233c08b811b023e 0x15cc78f4fb782a2) (w 0x3c540ad80650872 0x12940d38e170236 0x3e7c78b83ef1f6e 0x223278ac47f0b3a))) (q (q (w 0x1e941b28fc51f66 0x14e427685430d12 0x3c540728e170e66 0x16741f78f171f3e) (w 0x385e7db830708fe 0x1fa478ac4390f45 0x129c20a81a70a1e 0x310a7e5c47f094a)) (q (w 0x15cc29e815b19a2 0x5727e6c47f094a 0x3f3e668873700ae 0x15c7e8c0450489) (w 0x2e927eacfb51fa7 0x1b6c344836505ee 0x13b425185ad0b56 0x27042a442f789c6)))))))) (q (q (q (q (q (q (q (w 0x1b5a36dc4a10b5a 0x302c7e383630b52 0x2e1416987950c62 0x15240ef86af0386) (w 0x9040af86db0946 0x33447c487f5102a 0x1ea43d387d30ee6 0xbdc60280eb0806)) (q (w 0x3eac0728fd503be 0xbde21c847f060e 0xeec2d68c690c65 0x14fc283888f0946) (w 0x2c9c44682f70ade 0x54423f886f1112 0x3f540ec80e10a6e 0xbde7db8e171f56))) (q (q (w 0x1e3472787b70755 0x91c0ef82a11f3e 0x3f4c19d868505e2 0x3ed41088da500ae) (w 0x484467847f1f56 0x3b5c7dc42f785ee 0x215a36dc5431af6 0x36343f642f785ee)) (q (w 0x9ac3d24b278d96 0x139c7e4868903de 0xf8466987830efa 0x1cac39987e100d6) (w 0x47c08d812119a2 0x1ab437d47a5882a 0x1c7469d4ba58dde 0xf9c1e487a498d3)))) (q (q (q (w 0x385e17c8d4c9a77 0x129a7dac6b30dad 0x11fc18384a51a76 0x3d5c5934d3b919e) (w 0x2e942f886071116 0x87a593c4fd1886 0x38b40f7824704d2 0x1df41f38f579f92)) (q (w 0x55439587330f06 0xbdc1838d3b01d6 0x233c08f811b0242 0x1e961f387a49a77) (w 0x100c7dbc78b1f91 0x3f1e25f8d3a9f73 0x385e4378e17111d 0x3f4a7eacfc71e49))) (q (q (w 0x1dfc7c487371c5a 0x3e2479784029f13 0xc1c17b80eb01ca 0x128469d84e30872) (w 0x1aec3444f2f9faa 0x1e0c3be8f568d77 0xfa47e9c72b0e66 0x3ac072806b07ce)) (q (w 0x3f5e17b83071faa 0x150c7ecc3c30805 0xc8c32289f89fb7 0x1a2410482e90bc2) (w 0x1f845e285a10d42 0x13b41f383e91112 0xd747ed8549111e 0x5444438fd70656))))) (q (q (q (q (w 0x1fec69d843901c2 0x3ac0728fc71f12 0x128c18382f71faa 0x3f625e2c47f1e5e) (w 0x3ac0728f890872 0x128c18382f71faa 0x34ec29c847f1e5e 0x38b412342f7978a)) (q (w 0xab41d54bc5848a 0x38b61fa815c9a77 0x3f342b9801502c1 0x3cbe23f84a7094a) (w 0x38b623f8e2d094d 0xeaa17bc2f710ad 0x1edc3d9838904d2 0x91a7c4c72b0e66))) (q (q (w 0x26b41648b270552 0x221c44681c3123e 0xbb43ca829d119e 0x143c273868905d2) (w 0x5843b68fcf0fe2 0x76c39987e507c2 0x1cac3c183e71f92 0x105408f811b07ea)) (q (w 0x129c25287a50242 0x334a3d2c47f119e 0x3eac1f087a50a06 0x11fc25284a7082a) (w 0x1ec613787b08f4b 0x3efa593c27d1ee5 0xd1448a86810742 0x82442f886f1412)))) (q (q (q (w 0x1e9400a801b048a 0x48408b847f094e 0x3b442f47a5919e 0xbdc1af87a51f7f) (w 0xf8420147a582a2 0x3f362e88fc89f8f 0x3f3e490843b1289 0x1e963d284bf1c59)) (q (w 0x15143578f5d0805 0xbdc7df4fd58a86 0x33447e347a58f4a 0x9f414f8f729f7f) (w 0xc5c122824905da 0xfd47df801b1412 0x129c27f85050a0e 0x233c42f80ed094a))) (q (q (w 0xbdc42f4fbf88fe 0x3f5c0768f2e9faf 0xbde17b87a51f7e 0xab47e747a590ae) (w 0xe9a7dfc921119a 0x10ec15684030f7e 0x213c38c8d009f9f 0x340641e884710a2)) (q (w 0x284a7ebce55107d 0x284e3508645077a 0x3f6e2538f4d0949 0x3d5a7eec2f10f29) (w 0x1e8c3eb87750f0a 0x4141a989689fbf 0x1a241988bc49fc3 0x1dd43c58f569fc7)))))) (q (q (q (q (q (w 0x3f7a7f2c59f0fc2 0x32c7f2868909ce 0x139c7f140cb9fa6 0x1ccc20187e10efa) (w 0xf9c06581230e6e 0x105423f83e107ea 0x32e46783c90086 0x4141a982f91b51)) (q (w 0x36a642f888f10de 0x3f7e1e483e1132d 0x11fc25280cb094d 0x181432d40cb9f56) (w 0x3f844374fab85a2 0x83c4a24fe3911a 0x1c5c4aa4fe787da 0x3f061cd8fc09fd3))) (q (q (w 0xda43444feb911a 0x3e5600a8f949fdb 0x25fa7f7c3f50489 0x2102562cf71158a) (w 0x2f5c1a44ff19fc6 0x2d425ebc68b0d5a 0x2d46378873d0be2 0x2f9c7c8865907f5)) (q (w 0x32c2508f8f0022 0x2d4438e888b0f4a 0x32c25084fd01c2 0xfea5a8c39b110a) (w 0x91412483331672 0x233c2508011002e 0x10ec7d586609673 0x10c59c8e869f57)))) (q (q (q (w 0x31a44454b39919e 0x32c5a888871672 0x114a59cc8850f4a 0x5c12444538022) (w 0x1b2c7f84b518022 0x3f3259cc7a51672 0x1f4c12287890666 0x3e3c21d8011002e)) (q (w 0x142c2818921119a 0x32c3d28b39111a 0xfea59cc8cf0086 0x3f3644285950896) (w 0x20bc04b806f009d 0x347e6871b15ba 0xafc12281790412 0x3c008801716a2))) (q (q (w 0x223c0e6855d1f1e 0x13f407088851082 0x2b7646781170942 0x2b727e6c7191301) (w 0x2ce606587a51672 0x221c0bd85a114b9 0x7145f381971ce6 0x84c37788890be2)) (q (w 0x22347f886bd0736 0x8240708841111e 0x1af47f4884c9fe7 0x1e0c7e44fe990a2) (w 0x2ce61838b389feb 0x3fde219843b0cb5 0x3fe646780431935 0x3e327fdc2c90f21))))) (q (q (q (q (w 0x11fc46784a30032 0x3ff606587a51f1b 0x3b9259ccb39060e 0x1e944204ee581de) (w 0x400659c885e9fff 0x400e0ed827d062d 0x10ec802c6b50805 0x922803c7010dfe)) (q (w 0x60c24b500984fe 0x9dc3608381136e 0x178419f833d045e 0x184c1f9865b0c3e) (w 0x1aa42d085c50be2 0xedc61941838782 0x184c3e0c7c1067b 0x22242d081830b8a))) (q (q (w 0x221c6a8888b07ce 0xe0c1e084b910de 0xc5418981d903c6 0x12647fc80c105de) (w 0x129c27e88cf022e 0x25ca060c47f094a 0x76c46e8fdf0746 0xbac091892303c6)) (q (w 0x129c20a88cf0086 0x22120c1c47f094a 0x3f22060c1830182 0x1e44445878514b2) (w 0xe0c13e829f1aa2 0x2214443868105da 0xc5418b8249048a 0x7841e880151246)))) (q (q (q (w 0x129425384fd0182 0x306467847f0086 0x16d441082850719 0x3f7c7408dd892e7) (w 0x39c23f83c70786 0x16d460e82489867 0x139c3448e8103c6 0x128c1fd84110a1e)) (q (w 0x244c0b480511866 0x20443f880e108fe 0xcac17583591b06 0x233c02181171672) (w 0x3047728b39a002 0x10c3d28fff2002 0x3f4a060c6cb119e 0x180a7e9c019078e))) (q (q (w 0x78c4028317050a 0x248c0f08182a017 0xfd41f38fc88307 0x403e0778c9aa01b) (w 0x1ffa808c3c716d5 0x76c46e50138746 0x184c2e248dd85d6 0x23760f188dca02b)) (q (w 0x223428183851f7d 0x76c7fc82ef0626 0x1294253841503c2 0xe1c7df501788fe) (w 0xc5c176888d0a06 0x129c20a9017062a 0xe327dfc47f094a 0x1eac7e485d11242))))))) (q (q (q (q (q (q (w 0x400c3c887310f0a 0x91412482ed053e 0x78400a8315062e 0x11fc25388cf0086) (w 0x10c7728fbea02f 0x2ce44274fbf919e 0x40040608fbf0306 0xe943c84b398f4a)) (q (w 0x13a80cc8cd070e 0x406459c501b812e 0x1cb480988dd0622 0xbac091818301de) (w 0x10c06090011f7e 0x217a060c7a5119e 0xfb47e44b399fe2 0x1d5c3ad87a7099a))) (q (q (w 0x3f9c3c28fc89f7f 0x49a7f3c2450f22 0x128c5b085051f7e 0x3e3c0088019002e) (w 0x233c061847f0086 0xb4440e8e8a824f 0x10ec35b87970fa6 0x141438086ff200e)) (q (w 0x2d845e483330426 0x5c5a882450946 0x49c7c780110032 0x11fc46787a50196) (w 0xd8c37f41278182 0x1ed41c64fbf8d6e 0xf847df85071886 0x76c7fc82ef0626)))) (q (q (q (w 0x3fc623f84a503c2 0xc5417790171ff1 0x233c0218ee51fe2 0xe3413e82429fe3) (w 0x141477b4ff98666 0x401c105843b0c62 0x3fe475089ab0e02 0x404c46e83112032)) (q (w 0x360c396881f0f5e 0xbac091818301de 0x10c3d281271fe2 0x21ea060c0c1119e) (w 0x49e43f89dd120e 0x22d445b8de511e5 0x24b445741839176 0x2ba430388c5135a))) (q (q (w 0x49e1e081270306 0xb2c12382a90cbd 0x18dc2d08d748307 0x49c446487f8bc6) (w 0x1e4414e81831676 0x140c344860505da 0x3f7c1f987e509ce 0x1ccc1fa881107ce)) (q (w 0x78c0ed87370e5a 0x13f423f81d903c2 0x1e0c8064127882a 0x10c25389078e56) (w 0xe326f2c8cf08fe 0x1cc47f387ab0a06 0x9141249003053e 0xc5c1768de5002a))))) (q (q (q (q (w 0x129c20a8127062a 0x233c23f8043094a 0x1fa41f087a2824f 0x167a6f2c4150a1e) (w 0x1a241c687ab07ce 0x3f9e23f84e70a06 0xf9c7f8c7d30fc9 0x40063448ff987c2)) (q (w 0x400e20a8de50da2 0x2bc32d82d7048d 0x7043028635043e 0x205c3c58083012a) (w 0x1d243b8879d1016 0x1f943ee87e10e82 0x9b41f383f507e6 0x139c2818fe70d12))) (q (q (w 0x105423f90030802 0x3fe43e986ba8e83 0x76c3a046bb87c2 0xbbc18a831303c6) (w 0x129425381270006 0x32c467847f0086 0xd3a093c0c10f4a 0xb2c3c847418d4a)) (q (w 0x140c3eb474985a2 0xecc3a04fe78a16 0xb3e1678ffaa01b 0x22127fdc52b1155) (w 0xe1478350178a56 0xda45d8821e9e0f 0xfd47e94bb184da 0xff47d44fd387ce)))) (q (q (q (w 0x30c3d2900e9f53 0x403e4678043024e 0x10c80cc0c31935 0x87a80fc8cf203b) (w 0xf841f384030f16 0x2ce428585032043 0x2d4412284a3053e 0x407c0088019002e)) (q (w 0x11fc02181270f4a 0x3e82093d00f119e 0x78c20a8fdf0fca 0xbac49184a5094e) (w 0xfea807c3e708fe 0x1f9a80fc9ab047a 0x90a811c4e706d2 0x78449150258416))) (q (q (w 0x1ccc807502781de 0xdbc80f500fa04e 0x139c28787e70822 0x91a3f3c7f10942) (w 0x367c10589ab0542 0xfd41e184030d72 0x11fc0ed87e70946 0x92235cc3e105d6)) (q (w 0x128c13e87e787ea 0xc441b49023071a 0xda6175847f0d72 0x1ac435ccfd90945) (w 0x3a0434483691fce 0xf843d7847f05d6 0x29de53b824886d3 0x29dc11f8c1d07f5)))))) (q (q (q (q (q (w 0x180c1368e090c6a 0x3f9c616828512e6 0xf1c4eb8f6d1036 0xf841f3836903c6) (w 0x1cdc40f881108fe 0x403c813872d0f5e 0x2521b4c123024a 0x157451b40958556)) (q (w 0xaae45d88b7116a 0xcd41b7c36f0d11 0x29de34086d492e7 0xda406587a51f1d) (w 0x30760608127119e 0x6425187a515b9 0x233c1b480cb183a 0x49e23f81270182))) (q (q (w 0xc4a1b4cd990945 0x3f7c17786bb1fda 0x129c56ec47f1ff2 0x13fc2828c431b06) (w 0xda460ec3e108fe 0x366623f88cf0086 0x11fc6cc850706d1 0x21a26ccc1270182)) (q (w 0x21b4432886b1aaa 0x4400b82451fe6 0x3e3c0088b171f1e 0x366406584a10f4a) (w 0x304093850709fa 0x3046cc8ffc8183 0x198416981be8183 0x10ec14286030afa)))) (q (q (q (w 0x310c40d88210866 0x360c40885050942 0x3bc073872d0ede 0x11fc46780431dfa) (w 0x1e9409380c113ae 0x49c23f8f7508fe 0x3245a1486b8182 0x1ed410f83330193)) (q (w 0x201c40887610f02 0xa7c0218beb0e9a 0x3243c6474d84fe 0x6fc3b687630f5a) (w 0x19642be8b390666 0x19f42ce874d05a6 0x91414f827f0d0a 0x5c7c88f1717ce))) (q (q (w 0x13fc2828f8f0022 0x32c06081270f4a 0x217a064c8cf10d6 0xf447c7474d9826) (w 0x3043d280c90946 0x30623f886b0196 0x1e9406085071f19 0x30643580cb024e)) (q (w 0x184c35283b3163d 0x1af465086e910f6 0x1c6438b88ae8193 0x49e1f48adc8197) (w 0x21dc45b871717e1 0x102c4d68d028ec3 0x5f4223864b0c8a 0x7140d981b70e2a))))) (q (q (q (q (w 0x213443d86a50776 0x1af43b080c90e2e 0x1d0402582368ec7 0x1c4434b863f0c6e) (w 0x21ea3a0c6a50e1e 0x32438b884d026e 0x2ba23b0c7610ec6 0x181c4a083831de6)) (q (w 0xf0c1f48fde8ec7 0xeec3a081b690d7 0x14dc38d81d3026e 0x2b765f888748e83) (w 0x4042574c03b1fa1 0x21e25a1c47f0196 0x1cb41f78bf11f4e 0x1c5c5b583cd1d12))) (q (q (w 0x6721e6c53708fe 0x9dc20585330122 0x192c3228447135a 0x6dc38a817d02f6) (w 0x4dc1dd81c50366 0xf34426887b0d4a 0x38429b86bd1686 0x3eea1e6c0e701de)) (q (w 0x23125a1c403185a 0x32646188b70192 0x22343b187611175 0x129c27e83c10192) (w 0x2cec29b847f094a 0x21f43a088b08193 0x222c7e288c7109e 0x2dae43584a28e83)))) (q (q (q (w 0x14dc23f876109fa 0x223c3a08539111a 0x2212064c0c901ce 0x1afc20547418e3a) (w 0x328423684670ec3 0x21040e688870b2a 0x222c3a09017110a 0x14dc064853f111a)) (q (w 0x402c396880a8193 0xc5461683d105de 0x2fae0f184a5094e 0x2fac44783cd1119) (w 0x30406481e315d2 0x2d0a1e6c47f0f4a 0x360c1e685430a8a 0x3240f18ae917d6))) (q (q (w 0x32606087a508fe 0x1fb21e6c4170cc5 0x3f5c4284b439bbe 0x2b7656e88b297d7) (w 0x304e2e280291ac5 0x340e377819d0d26 0x2d0e7c584e31685 0xf3659783cd0805)) (q (w 0x22126b1c41716a5 0x22326ccc88f0e32 0x28844374ddf9f8a 0x3db64478ef38d7a) (w 0x2234724861f0a6e 0x21ba7bac5050ae2 0x14cc6814bf197e2 0x26b413b840b0c26)))))))))) (q (q (q (q (q (w 0x5f40bd82c3088e 0x4dc0e281b3036e 0x3bcc381886f1082 0x14dc447888717e2) (w 0x128c07083c1111a 0x14f429c8f75094a 0x3043d2847f1bbe 0x3f6a5f8c0c9060e)) (q (w 0x14fc2a1854508fe 0x21aa681cbf10182 0x3dd60738ddf8a86 0x30fc7c7c06f0019) (w 0x20bc234809f191a 0x103416382d30816 0x3dd425187ed1686 0x4dc15f817d02f2))) (q (q (w 0x21bc4209017039a 0x14fc29b847f110a 0x340c07085450a86 0x3245f880c10f4a) (w 0xbbc39b40c9911a 0x201418a83d11aee 0x10e40f184a5094e 0x3a242874bf188fe)) (q (w 0xf1c2518c2d09c6 0x39c6c1872d0fe2 0x78c5748bf101de 0x326060847f0192) (w 0x49a681c123019d 0x69c20a8de50a7e 0x49e23f84a5094e 0x37962768e810d11)))) (q (q (q (w 0x15227bac47f05d6 0x3dd47d3c7fb0872 0x15147ec4fd79b06 0x3f5e6c18fd70a86) (w 0x37da7d3cd831f4d 0xce419b82130dee 0x138c7d384bf1bef 0x49c6c18fd70946)) (q (w 0x11fc1758da50182 0xf0c2514fa78192 0x3e9c29e8e891886 0x49c0738d830e5a) (w 0xbac6d290270182 0x22b2093c0c908fe 0x1c3c35086ed0a56 0x138c2874fa78d7a))) (q (q (w 0x78c23f89d7185a 0x3eea287cd830fe2 0x143c29e8e891886 0x248c0738d830e5a) (w 0x409c6d2812703c6 0x30423f80c905d6 0x49e1778fde8193 0x141c09390030625)) (q (w 0x129c0d384a50a16 0x241a093c3e908fe 0x39c077830d15d2 0x1cb421c8fe68a1f) (w 0x39c0778ae9120f 0xc3428784a31f77 0x21aa287c12708fe 0x379623f80e71bca))))) (q (q (w 0x1a842d086371d31 0x49c2878de49d33 0x379621c8e188a1f 0x143e060850f0191) (w 0x3f5e6c184390805 0x128c271850b07d2 0x32406081270a1e 0x3eec4eb412788fe)) (w 0x49c0f18ae917e2 0x49e06480c108fe 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(14,8412530502476195242009),(15,6789194545579405975685),(30,74357461157846294518423702),(38,7969822193993922060423),(62,92369178460297),(63,131956429430928),(64,247720521641435143),(74,1216014784571498502),(83,113260906021007),(96,756656420283916329),(99,1751951388109856789),(100,6198664502954663780393),(101,1157565308946219104),(109,100067639189659),(122,9335137992514435580052),(147,6198497868666859069481),(183,7969880750134456926341),(193,4169450593401734242312),(196,8892262985418631422092),(198,131404458352762),(208,1004423673317326988),(211,52232909922324),(212,57732701861173651116753032),(282,631424986680919950936589533351),(298,6936791021115222950025),(311,220455974060076),(313,1085494518219399313),(339,30239925592079),(341,633894217187642256193265385572),(348,9076626847213997645974),(351,67103500276664964442407060),(359,1783457341564592145),(379,756652571858640921),(386,8707709976289488437393),(414,12819292332),(417,8855473099851636269140),(418,855785096552431766),(422,101167217877125),(436,436900847076155474),(439,441397847687389234),(442,1135011022027194523),(446,140200014946457),(447,1108009767241474203),(455,990910129817288852),(468,174830805049398),(470,4501460462632102674469),(471,4648863265240792809516),(473,140200551833772),(479,76774980719648480066453646),(486,123314603001751481291939888),(487,382851053470777349),(513,224306412503116),(543,9445746396616225054880),(552,1148557009375428796),(553,22542538678277),(562,33853465129440271045066768),(572,130857454854310),(573,1031423831812808851),(581,14351972260597132320786),(597,594282855571058041966338416809),(611,122060287959190),(614,3285287),(628,3542193743102302847003),(629,14757823148216879308818),(660,15101305038),(677,4649007398023202455628),(704,9335178524913900683425),(707,9335065929974743072916),(719,213861857525859),(721,9224480048822248685746),(723,68725651152941),(724,37782953708079925550268453),(749,1026939476591943827),(751,55531042119757),(757,128108541542441),(793,77078319285472674971369662),(805,131957436235919),(824,77380144857964065217847501),(829,77380587593332632860598448),(860,15052957544796440379470),(861,2555890649416319543882778390511666),(877,172884214057974943905535714886222642405431),(883,636377652609971868687901425812),(904,1153061708313116862),(905,1135032458745126981),(915,213856219611140),(916,247715573369208839),(917,216055242866692),(918,218254266122244),(919,414377898519330836),(920,213858904293420),(921,222652312633348),(922,68725181653069),(923,224851335888900),(924,7748447747163028619411),(926,77380587498732848476881044),(927,2029367050631890780169),(928,141304224686176),(929,3350797),(930,200664764760108),(932,1783487578738401321),(934,6567824606745649446964),(935,3252501),(936,549493036112076819),(937,3350805),(938,3186967),(940,3252503),(942,1153060608666992819),(943,3350807),(944,139105066926284),(945,633901773564567414845756317716),(948,3350811),(952,3318049),(953,3350817),(955,3219749),(956,3252517),(957,3285285),(959,3350821),(960,3186983),(962,3252519),(963,1153060609405583580),(965,3350823),(966,216057927548972),(967,3099363781346339233798),(968,217707194990636),(969,14757656497436332810258),(970,222105241501740),(971,224854020571180),(976,3350833),(977,213861052039244),(978,92364815900697),(979,216060075294796),(980,220458121805900),(982,3219773),(984,174276485693484),(986,3350845),(991,3350847),(992,1040432681274671254),(994,3252549),(995,3318085),(996,3187015),(998,3252551),(999,3318087),(1001,222657145061452),(1002,14647120165776485146642),(1003,217709342736460),(1004,846777347407683732),(1005,27204004159657834113449988),(1006,218259904036963),(1007,14295687315),(1008,224307217989731),(1009,216060880781411),(1010,222108194734179),(1011,37936372719652),(1014,4575224926977527496780),(1015,3318109),(1019,3318111),(1020,9445872508950864920789),(1022,3187055),(1023,69825297104955),(1024,3285359),(1025,454910295165706260),(1026,486444288650321940),(1028,100615582834820),(1030,33853944789827131569438764),(1033,69219341984054532276715580),(1036,567041827846159126976353247292),(1037,486444289657053225),(1040,454900949786730537),(1041,18135842856281024290144260),(1042,18135842856281025699545094),(1043,1044962122311065766),(1044,1044962122311065769),(1045,83572547723273),(1072,84122639433780),(1077,405371800923971602),(1087,140203907670245),(1124,9076653869361651949718),(1125,846777897163497605),(1126,69827377741886),(1127,51682885672982),(1128,563009333223923780),(1129,69825297276990),(1130,549493036112371767),(1131,382838957232504857),(1132,382838957366747161),(1133,1148536666665402575),(1134,2576009637333004807194080471728132),(1135,631423777164660390964994629766),(1136,1071984270166614182),(1137,391843406298685460),(1138,1153061708313116883),(1139,9445872513899875238061),(1140,67624126308374),(1141,51682885394454),(1142,1130524467246309524),(1143,77380587570808037050065044),(1144,34088551882774),(1145,1153061709319864540),(1146,50583374045204),(1147,563009333827764284),(1148,140202162692249),(1149,69827377725500),(1150,84122774159492),(1151,10268893316),(1152,68010047315137820840108168),(1153,101716973527080),(1154,8302025742199402438809),(1155,37782437163212662322020356),(1156,990861195576475748),(1157,192970331111500),(1158,1153061709319733436),(1159,8302007694811517321352),(1160,140200551858348),(1161,10805780576),(1162,1148519072331514006),(1163,55531042136100),(1164,1148519072331612310),(1165,101715093667880),(1166,101708449775640),(1167,6789203529133858168855),(1168,69827377872990),(1169,30240126828564),(1170,572017632124526614),(1171,101716972601368),(1172,69827377872958),(1173,1153061709319864508),(1174,1148557008301686972),(1175,855768601864618126),(1176,1112492474403037332),(1177,3172948079714691497988),(1178,828746454143238280),(1179,30240126607365),(1180,84023517582450822507331602),(1181,9335178522163913654413),(1182,1139548159443697773),(1183,626473224678613065226743316512),(1184,9445872508951536042172),(1185,101715093651496),(1186,3320765255823988736044),(1187,1148550412171165868),(1188,9076626847213796114495),(1189,990910679707459732),(1190,9408668240540568223894),(1191,7010591510957722353799),(1192,47834460618772),(1193,55529901023268),(1194,1153060609606779061),(1195,1139529467276443796),(1196,105015844151461),(1197,9445872508950931939516),(1198,1153060609002676412),(1199,10402971780),(1200,563005483322286116),(1201,945853788350218387),(1202,117110270509203),(1203,1071984270166646953),(1204,1139511873076895892),(1205,7010591510958125162646),(1206,1139527815995498665),(1207,56631627382820),(1208,1153060607593250925),(1209,3615931166055800913958),(1210,950360688727212182),(1211,1139534415481462938),(1212,77380587521269540660576461),(1213,382843355748802580),(1214,9445881507353825247385),(1215,572019281996005438),(1216,1153060609606820021),(1217,77380587593332631719485609),(1218,7932928714643804045462),(1219,8191322747111268884622),(1220,84122639843460),(1221,10268876934),(1222,7969822190145161461893),(1223,9076816018191838306482),(1224,45633759518740),(1225,33854018585810625662386222),(1226,9445881522749001547998),(1227,3320765255821304053764),(1228,2140029502323630850052),(1229,76171182117838041390874820),(1230,139100905971886),(1231,118761685901462),(1232,32989040255012),(1233,4612194984565687156772),(1234,103912238432364),(1235,16980336855),(1236,9335097462319832735908),(1237,34088551882790),(1238,16980091054),(1239,968378385771675814),(1240,59380406575172),(1241,486444291267928132),(1242,9076626847213997441172),(1243,9224412492627606724791),(1244,1139511873076895891),(1245,454892702644117542),(1246,77076031591943567811354774),(1247,1139511873076895877),(1248,69827377856604),(1249,54431530385428),(1250,9335160511064878760114),(1251,454917442998018089),(1252,15301517381),(1253,62128917282848),(1254,9445818464106941382829),(1255,833265998501306502),(1256,140204578291884),(1257,83015275585544),(1258,508960090515308561),(1259,55531511914578),(1260,130300517498972),(1261,999903583431557270),(1262,1026920776303419446),(1263,563017029805252677),(1264,74355948497810652302508182),(1265,77380587633869427754893516),(1266,81919790981188),(1267,846777897297813668),(1268,1040433780048076967),(1269,15053047628335000698926),(1270,382836208453320729),(1271,1031425482020004013),(1272,67623992074260),(1273,495452588020785190),(1274,563009333223923732),(1275,67627213692996),(1276,12685058222),(1277,68725651431484),(1278,563000536661000252),(1279,1126021967399051474),(1280,140202498285778),(1281,8560320698774472466596),(1282,382843355278901268),(1283,828761849185280148),(1284,382835108740366361),(1285,8117414157133011886213),(1286,9335097462319832473764),(1287,69825297104947),(1288,436895898602676292),(1289,1153061709319823535),(1290,105007051751446),(1291,30240126844950),(1292,75318694191126),(1293,972894631594459229),(1294,8560320698775009263749),(1295,563017031214735452),(1296,1148555359906676919),(1297,238708374114467845),(1298,454892702174330888),(1299,990895282853150867),(1300,7674638263316085088398),(1301,68725651243059),(1302,72845455256526777146785932),(1303,8449599696438547349637),(1304,454892702174330905),(1305,9224480046622218576019),(1306,382819713698390024),(1307,9445881516150925017260),(1308,127005875298344),(1309,127004800630824),(1310,990912327162527892),(1311,855771900198150286),(1312,125350500278354),(1313,8191327264458348617881),(1314,563017031214342189),(1315,6789122479188200300553),(1316,990910679572709445),(1317,1044961022799282285),(1318,972895731307806868),(1319,59380406312996),(1320,633901773527669423100053332116),(1321,26391030841369),(1322,9408839390520346411162),(1323,7674638264415596716168),(1324,572024230469492830),(1325,8117414164280642797713),(1326,9408879933363091505318),(1327,9076811512942943682767),(1328,1108009218089877719),(1329,118761685704851),(1330,9445881521099733999806),(1331,1062975421308764229),(1332,125350030491668),(1333,60480052568102),(1334,828761847171096613),(1335,8117414164280978440340),(1336,38387490413869084560539692),(1337,65289927187904618030112904),(1338,572019281996062758),(1339,68726725247027),(1340,77380144799411771631329440),(1341,9445746394417134698656),(1342,77380144799408473029337248),(1343,563017031214735420),(1344,1108012517094113391),(1345,563012082606833700),(1346,972894630654935133),(1347,846777897163456665),(1348,62126970511368),(1349,62126970707985),(1350,8781474434586324025489),(1351,1040432681274720431),(1352,131400163344478),(1353,121504558719036),(1354,1126004373065261239),(1355,9076811516241478590614),(1356,846777897162416149),(1357,990895284665188500),(1358,968391031027835033),(1359,122604070346814),(1360,572025879736934494),(1361,9445881514501657313446),(1362,1022420481855627428),(1363,1148545463832297638),(1364,13221101576),(1365,1022418282630906004),(1366,1085494519158988966),(1367,43985028849681),(1368,62129655119889),(1369,8523224525002509566087),(1370,8191210148874247389329),(1371,8449433044008532385925),(1372,9076874545743393079471),(1373,76473450268042321884119180),(1374,76473819184913246393303190),(1375,8523251547150365376687),(1376,8523251547150365401238),(1377,9408852906269715611798),(1378,55617339886213690410459230),(1379,572019282331623472),(1380,123705863905296),(1381,1884247),(1382,8191183131675536392342),(1383,9408668240540769550486),(1384,72846082459336082153635976),(1385,8117414159882596286597),(1386,76472675504764283819761758),(1387,1085469776657350801),(1388,9335065929974743187604),(1389,1108016365787996389),(1390,77380587516765934992490550),(1391,131951059410985),(1392,77380661402831873436532908),(1393,77380661402821421431185430),(1394,10268876933),(1395,1130533264211607716),(1396,2751758343),(1397,9445881518899099713708),(1398,564567156693371961605902041236),(1399,633901773527669425848832401556),(1400,32989040254996),(1401,141304359002224),(1402,1787980734951243780),(1403,824258248953725061),(1404,77380144799411771899838671),(1405,9408924968811891458255),(1406,117112149426308),(1407,66498890031610683836121220),(1408,42540427933789595742189732397735125202),(1409,508929300297359377),(1410,454896551270432809),(1411,990909030103941189),(1412,4612194980714644938793),(1413,1130530511204114494),(1414,465520164715451854924640624661),(1415,846777897163571333),(1416,564567155771003225575670349972),(1417,563009333827960868),(1418,3136320334185749331972),(1419,62128917086216),(1420,508960089911697440),(1421,56826302738913760392159300),(1422,31131979875570177766735876),(1423,9445881522749001416894),(1424,91820294275113),(1425,1139515171947372722),(1426,1787959290313760772),(1427,558479892791304238),(1428,22542136057876),(1429,4685981958111746252841),(1430,69825498669118),(1431,1837530776884428881),(1432,1139540462862303411),(1433,42041703709569996652487871197344858257),(1434,508967237811044429),(1435,1130538760897486998),(1436,68173345226776),(1437,141295700902000),(1438,495452590638030889),(1439,3173083187703512612868),(1440,140199880671404),(1441,4575301489820795904048),(1442,16624611794786442849337348),(1443,3394583758416468148230),(1444,14905518706793661481010),(1445,14429888659),(1446,53198897996225465208152199),(1447,108312969494662),(1448,26391030702085),(1449,37480722248671019093557292),(1450,15089819488501457166344),(1451,9408974517205159870566),(1452,68725651497020),(1453,4501496501875354673202),(1454,34088551628819),(1455,34088551653395),(1456,53332421550148),(1457,572010485097603104),(1458,727939572700668332718904606726),(1459,1153061709319692478),(1460,9445881522747390746814),(1461,3394606281363481575442),(1462,131399223476272),(1463,25692551701197325070286852),(1464,4575211414528975290444),(1465,4575220423377497473100),(1466,1318928),(1467,1139548160517644476),(1468,26391030824985),(1469,990910679573217461),(1470,1139529467276443829),(1471,9445872513899875115196),(1472,8117540287063797440645),(1473,4169419068205819101221),(1474,69827176046639),(1475,69822679752751),(1476,454910296977645593),(1477,247725470047715335),(1478,130299712094288),(1479,98531217821735767085752359),(1480,6494033124651959386247),(1481,8265141262350883684502),(1482,508966137896763471),(1483,14646962519995230396420),(1484,74357830281905344559374511),(1485,22542136057878),(1486,572019282331623504),(1487,563012082607079492),(1488,563003285440167968),(1489,572025879736918076),(1490,76473265944723366846775390),(1491,274751466596843564),(1492,4612172457768168833068),(1493,14967038078),(1494,4612194980717128228900),(1495,1148557009375109293),(1496,5963278512146756822074980332527622),(1497,567488191557648428),(1498,567488191758975020),(1499,62129789739056),(1500,563012082338537504),(1501,15302434957),(1502,68916889244808477129744544),(1503,572024229395554336),(1504,68725651243067),(1505,30224768984008543076139012),(1506,88255274414892394825711620),(1507,9408965508355497582782),(1508,69825296998447),(1509,91883048268161378104475664),(1510,6936791015617329299604),(1511,990910129817288885),(1512,68726255132717),(1513,382828510462550021),(1514,37480832969667857997201452),(1515,75866884406893704238850142),(1516,4612140933121606918180),(1517,53330877554705),(1518,454917444675936324),(1519,118209782145156),(1520,68726255394893),(1521,167679415926828),(1522,4132331908230449299472),(1523,486444287844851717),(1524,314470621930798349222781698064),(1525,9335065894784531349528),(1526,3099287203109908037636),(1527,9408979023553701462238),(1529,14610325770565971460142),(1530,9408947493957323702462),(1531,572024229395554366),(1532,167681563672652),(1533,9408979020803647135934),(1534,1139542110049312935),(1535,1035888394213187625),(1536,59380540940324),(1537,463901000940683289),(1538,68726255427661),(1539,30239858483222),(1540,1148539965200310455),(1541,69826370846779),(1542,9408979020803647135925),(1543,247725470584791078),(1544,387339256311463940),(1545,71335072983970160288530573),(1546,1153039710563565622),(1547,3763523143486863884292),(1548,454893802491289620),(1549,77380661420849020725026988),(1550,2555890649416577825324157471465478),(1551,1135029716073300092),(1552,1432213958991274030),(1553,77380661380308928101482672),(1554,59380540940356),(1555,1108007568553975958),(1556,68725584339012),(1557,37480832969669508069965868),(1558,55531578957860),(1559,2515249074903823188992562502352900),(1560,96114288681857373186736174),(1561,314463067251320478054253502470),(1562,1139540462862303419),(1563,463926292258414633),(1564,116004651442244),(1565,122060287959063),(1566,633901773749088905377800224956),(1567,7674638256168252850309),(1568,8412688192243149996164),(1569,1837521980522930254),(1570,1108018014987870377),(1571,77380587633869974691815598),(1572,8043753310768959438996),(1573,77380661402830224840515806),(1574,77380661402831873436410028),(1575,1824027674583752780),(1576,1783495277937418316),(1577,122610177990860),(1578,14967038156),(1579,1148536114828992690),(1580,906210194089666827543604756526),(1581,563012082606932016),(1582,53332622385169),(1583,1130504673687797908),(1584,1108007568553951255),(1585,74357498236003469619413142),(1586,6789217039383924580437),(1587,4612194980717128228932),(1588,1139543212245655733),(1589,68726725247067),(1590,103912238317660),(1591,633902378359595187678180262094),(1592,633902378470248625024578281678),(1593,8117490733720645304465),(1594,9445881522748665798861),(1595,8892267488468502978700),(1596,9445881521099734130863),(1597,959367887847833774),(1598,6493974569610130817159),(1599,1144046262788169905),(1600,6510207008),(1601,47830903496711),(1602,68726255534157),(1603,130307430326404),(1604,463901001544548359),(1605,2089231806845254059076751080964100),(1606,936845489315389576),(1607,92918531629193),(1608,74355948497810652570968233),(1609,140202431152343),(1610,88255311515560969450618884),(1611,454914145603756037),(1612,5172623582532897679568312717508646),(1613,1992356458997280194564),(1614,563012083211083824),(1615,9445881522748464226476),(1616,9445872513900143747292),(1617,563012082606972988),(1618,9076843046387410083975),(1619,8892375604549394137252),(1620,609131788111892360949530787975),(1621,130298906689604),(1622,62128917299232),(1623,508960090381090833),(1624,495452590638030895),(1625,7969822190145161560199),(1626,83019436843093),(1627,7674638263316085088392),(1628,990912328840544404),(1629,8892375604550803300525),(1630,6936804533558808641621),(1631,62128917299292),(1632,1062977070912282788),(1633,6789122479188201316485),(1634,1108004270019092630),(1635,855785096552300583),(1636,414377900465627161),(1637,1432179319744348187),(1638,572019281391935567),(1639,37480832969667857997201445),(1640,1842020078028251140),(1641,28413077566733106960080900),(1642,161084493905996),(1643,1013430876867567764),(1644,62126970576913),(1645,9445872506202488479932),(1646,1031425481885761669),(1647,972895731307700359),(1648,55531511914516),(1649,572025878730129458),(1650,990910679573217413),(1651,544758000333941088814342766726),(1652,549493036112338997),(1653,9445881516150320775343),(1654,77380661294717441678770326),(1655,8302034753247350751377),(1656,8301967182757513920662),(1657,8449455562006065258644),(1658,9445881521099398504670),(1659,441397847553171511),(1660,9445881516150522241214),(1661,9408947490108965773478),(1662,1153060608197435573),(1663,1153061708514320574),(1664,5608377720136916172824),(1665,26297162090371741957390355),(1666,6789163011584847675537),(1667,972894631594926228),(1668,8302007727800557535380),(1669,122060287959175),(1670,1108007568553951367),(1671,9335137996365948010660),(1672,1153045214564942040),(1673,1139543212782297220),(1674,17593863946257),(1675,508960090515251217),(1676,91813382119446),(1677,139102651064473),(1678,1153060607593439420),(1679,1130538761300148439),(1680,572025879736934462),(1681,8449437547608159887508),(1682,184665178586120209),(1683,77380661308244735987212496),(1684,990910679572709523),(1685,77380144857966262831538351),(1686,138554573168781),(1687,1044962122512498852),(1688,8302025743848535875744),(1689,1013428677710069908),(1690,1153061706366836926),(1691,1135039063399170237),(1692,8892253978219376681096),(1693,1432213958185967674),(1694,2597141),(1695,1062977070777794597),(1696,7969961801733610045576),(1697,563003285440184388),(1698,990910129817165977),(1699,9076798003793396162710),(1700,1108005919353659542),(1701,8302007711854148894868),(1702,1148518522240155798),(1703,1148533915738488982),(1704,9335137994716412084412),(1705,7932955736241568268438),(1706,1148557009375502556),(1707,9335065929974743187652),(1708,8523224525002509721750),(1709,7859141737249454194841),(1710,1139548160517439581),(1711,828762948898160788),(1712,463926291520200745),(1713,37480722248671019093499948),(1714,67103352950413652806238343),(1715,1031424932129874068),(1716,423386197419933718),(1717,1148550408278778001),(1718,84122639941766),(1719,77380587593334832286630057),(1720,8892371076208741654664),(1721,8523251547150365376678),(1722,1148548762434330850),(1723,1837528577726980174),(1724,1148550411701772454),(1725,38386715538020300621275180),(1726,71335183677961894102401192),(1727,127008962437289),(1728,1139540462862188716),(1729,1842018980395655174),(1730,563003285440069692),(1731,959366236768223379),(1732,1148557008301613246),(1733,423386197889835033),(1734,69826371084375),(1735,9445872513898734149806),(1736,2535603286540910613948541442342918),(1737,855784545857093785),(1738,563017029805056045),(1739,554661822953447983371139596436),(1740,141304223744096),(1741,1013431976378949785),(1742,8449626711987856973988),(1743,16617114660564635238629881849370001412),(1744,563000534513369133),(1745,30239925387271),(1746,47832447205383),(1747,563003835598651442),(1748,689133214815928372),(1749,563012082607030308),(1750,828762948495523990),(1751,631424986976139899957829845014),(1752,950360688592978068),(1753,9335097462319832539309),(1754,1148557009375518910),(1755,1139548160517701693),(1756,121502545199184),(1757,27204004159657838140555282),(1758,130306356584580),(1759,1130538761300140182),(1760,77078097870495646521737366),(1761,572025879535558743),(1762,959366236499771539),(1763,6752269527285920596103),(1764,1153060607592603709),(1765,131957302001805),(1766,6789226065828122886280),(1767,1153061709319676092),(1768,1130524467044843668),(1769,990910679572062229),(1770,7674633757517434462344),(1771,7674633757517434527889),(1772,572011034853392434),(1773,37480131907821365780660300),(1774,8191210153272293834887),(1775,4685900884521286934546),(1776,571985728915503451014106456151),(1777,116561924366501),(1778,567506335982895180),(1779,1139534415213011092),(1780,628949711360424914528851345563),(1781,508960090381033489),(1782,1153060608130326709),(1783,14429642806),(1784,72544293960510362747142292),(1785,633901773527669423098173849748),(1786,3800484172986658922534),(1787,8275537585286510760625446454632470),(1788,454892702778163205),(1789,463893304023654407),(1790,9408979023553500029150),(1791,463901001544704022),(1792,140754468692149),(1793,1153060606586691772),(1794,121510263562405),(1795,250093207523088300872695193606),(1796,33539064520742),(1797,463901001477644326),(1798,391843405828882440),(1799,224855966498820),(1800,3320805789321354428420),(1801,54432000286740),(1802,9297726534876007923736),(1803,815242802086527030),(1804,4649011904371877331020),(1805,62129185644621),(1806,1148539965468762262),(1807,999903581149773966),(1808,30239120080915),(1809,47832447107091),(1810,563017029335531597),(1811,13503584176538181550119),(1812,1918569481602930360324),(1813,4543789653634535239848178455068820),(1814,391859898503315476),(1815,65289927187903518518485139),(1816,423386197419933721),(1817,1148545463831879846),(1818,77078245480481981489201327),(1819,6789122479188067025031),(1820,563003286044188752),(1821,3209981195393813356548),(1822,1139548160517742780),(1823,1148541614467727510),(1824,9445818456959444689056),(1825,53332421533776),(1826,62127776063527),(1827,1139534415213011140),(1828,307043285955912527111399260236),(1829,8302034716959037333646),(1830,572017629976780822),(1831,38386900045993434027507756),(1832,382838957635182617),(1833,123709689569425),(1834,140204712927415),(1835,77380587633869427217891501),(1836,1022438075987951764),(1837,53332622811168),(1838,309514329703929954547395837996),(1839,30829305680793252013326340),(1840,76473819184913245789298838),(1841,8892402627796626940069),(1842,16980353230),(1843,495452587550883862),(1844,495452587550908438),(1845,572013781216305199),(1846,454892702778335252),(1847,8560118009301034123397),(1848,1153060608667254963),(1849,1067474069577007252),(1850,9076622342514455814294),(1851,3542193746401240399948),(1852,247606143699950350403966746630),(1853,572024230469533775),(1854,3984951630218375176245),(1855,27204041057646836273553429),(1856,3689794718939480498197),(1857,454896551270432813),(1858,846777347407683748),(1859,1918569482702643314692),(1860,1783478785128718412),(1861,13503521126143398363185),(1862,27203967239140392348729348),(1863,8117526774614708363397),(1864,1108016365720846375),(1865,391847256133115929),(1866,563003285440184340),(1867,572025878663061566),(1868,1148550411634647206),(1869,454892702644117512),(1870,391843406902665236),(1871,74356870835014338048475289),(1872,463904850171043881),(1873,463901001410486280),(1874,7969822190145161576595),(1875,382835107062530056),(1876,108308070047764),(1877,309519165997544756920166334510),(1878,14905532195049400811564),(1879,216195324652494865),(1880,4685972946511357853718),(1881,9445881521099197178046),(1882,1071983720075288742),(1883,549493036447842323),(1884,14647264289761727758386),(1885,4685914399718014181426),(1886,6789163015433339715717),(1887,423386199232012307),(1888,27808430148951558582222852),(1889,9445746397715535364256),(1890,572008833883758630),(1891,99515802730630),(1892,9335065929974877429893),(1893,609133602681357522099328303254),(1894,1328595429071634469),(1895,3394583752918373408805),(1896,9076653869361651949734),(1897,427889797517205542),(1898,10773132750418941878293),(1899,55531914371117),(1900,31131795439656287464644612),(1901,179771359150084),(1902,463926292661051433),(1903,161082346160172),(1904,68726725238869),(1905,1112492474403037348),(1906,25691666153874806527926278),(1907,201764276387884),(1908,279808000370424894123485380652),(1909,4612194981816908029993),(1910,69827377856572),(1911,572019281593294880),(1912,2576175538225075449395465706487852),(1913,1148557009174118454),(1914,572010485164728400),(1915,572019281593335895),(1916,382843355748802585),(1917,122060287959193),(1918,55531042127892),(1919,2089231806845364757556692634509333),(1920,563003286044237904),(1921,247715573369307155),(1922,222852783928994738480156295172),(1923,68723436593188),(1924,1787985132931104774),(1925,572024229798355023),(1926,454910295635566617),(1927,309515537338333352333466976260),(1928,68726255476821),(1929,25993897608793307228454916),(1930,213861387681868),(1931,454917444138770437),(1932,53331481591816),(1933,454917444944371744),(1934,14646962510098753290244),(1935,3542180229004751282192),(1936,4058770141607484596265),(1937,562996686625349657),(1938,22541666271252),(1939,549493036112338963),(1940,563017030879060045),(1941,572019280452378672),(1942,43985028849689),(1943,3579096240098713477140),(1944,283753167957860360),(1945,143617668984422448746939432964),(1946,38387933077173461364097068),(1947,4686026980362446815276),(1948,423386199433338905),(1949,68726725271643),(1950,3468402264857574121497),(1951,68726724976693),(1952,1153060608667254845),(1953,9076653868811761819798),(1954,27203708975711765798461486),(1955,563012082741321813),(1956,508967236401504301),(1957,62129789599789),(1958,4575224926977527496773),(1959,436895898468458528),(1960,155037179830299),(1961,30829748429675369062522886),(1962,309519165997571786765207502926),(1963,48855051561269917769169213553247305732),(1964,563017031214809165),(1965,1013431976379195575),(1966,563017029469773901),(1967,1842018981469372422),(1968,62125561405457),(1969,1031445275444158597),(1970,1013428677709955220),(1971,270245118056210477),(1972,995365344221339735),(1973,554661822953434477520529596566),(1974,1139541562507640886),(1975,67627347927078),(1976,572019281996005414),(1977,558479892791279660),(1978,247616723202991183738379345941),(1979,68725986926624),(1980,508950742586228783),(1981,14647106637931078631428),(1982,56631426015279),(1983,212944427136656475319624056836),(1984,50583239294981),(1985,508950742452011053),(1986,14647097629632178044934),(1987,391835709247488007),(1988,311979932732338774043544043524),(1989,62128782958640),(1990,28413151353713248478363669),(1991,689131017068421252),(1992,454889953395122181),(1993,38085775490320789081276492),(1994,37936372719621),(1995,14499388562457818710020),(1996,9408979023552627589310),(1997,1842028878281981956),(1998,1139548160853287093),(1999,454917444139106381),(2000,441403896880578610),(2001,69827377741903),(2002,69827377684559),(2003,633902378470167538238770430048),(2004,1567320846489067599),(2005,901257829469579458237841375273),(2006,1148550411634614455),(2007,1148557009375518903),(2008,5624908488673081985938627359446261627037378280062340596858898),(2009,68725584339004),(2010,68726724984891),(2011,123616428434603792144596998),(2012,2069028632356399382493496514510854),(2014,2089311044680208033113542966165508),(2015,69825297096763),(2016,9335043392729313558608),(2017,4685896367724969664520),(2018,139096677417014),(2019,224306412576844),(2020,88859811120683203371794438),(2021,4575224928076837855252),(2022,1148557009979449525),(2023,4095582550115653992502),(2024,22542404354055),(2025,1764780106180336712452179629326342),(2026,15053115190025522962517),(2027,28715309012628463943852038),(2029,37480242588286357860892692),(2030,1819484489450373164),(2031,27204041057645736291876870),(2032,139100503318681),(2033,99516070985782),(2034,2069053397503233977329353310126084),(2035,1783494178157273166),(2036,76472675473252831397281816),(2037,8117382613242311721040),(2038,441397847553171506),(2039,37935902933028),(2040,3763586205431351590988),(2042,118478493701241618152095750),(2043,7584186447),(2044,450414394603135052),(2045,1139536064882180192),(2047,92369177993301),(2048,36875927252432732461563954),(2049,2028478672963555947239153980645426),(2050,1837538475210555468),(2051,1837538473264382014),(2052,490917101146767368),(2054,9408663734191759081622),(2056,77380586962747861326274601),(2057,69825297080375),(2058,9335083949869669654692),(2059,16980353120),(2060,1992356458997481521156),(2061,747680011247485063),(2062,243207575561216004),(2064,27204041017101243474305030),(2065,15053110685878018875453),(2066,247724370938896420),(2067,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69c18985072005 0x11fc17584a5094e 0x143c07389068a1f 0x241e81382eb1b4a) (w 0x1e525f8cf750a1d 0xc3c1c282cf204a 0x15fc6d086dd037e 0x100c2a4840f082e)) (q (w 0x2fc421c87fb05d6 0x3f543b589070946 0x360c39387330e5a 0x3043d2850f01ce) (w 0xbac6d290270192 0x26aa167c12708fe 0x1e5410589bb0542 0x39c1c283870e66))) (q (q (w 0xb3c0f189230622 0x49c17590271b4a 0xfd47ab40c98192 0x366456e412787ce) (w 0x14dc29e85451162 0x1bd43108b48859f 0x241e14182488a1f 0x49a3e3c7c70ef9)) (q (w 0xfa43e9877d0f12 0x21ea093c0190786 0x2ce23c4c8750e3a 0x223a3d2c0c90f4a) (w 0x217c437884106fa 0x1a843228dfc86fb 0x22f45f8c99d1693 0x1ba414b82ab1942)))) (q (q (q (w 0x22ba155c6bd0dda 0x32c15588ab1942 0x178c2df42ab8d7a 0x23142d086071eaf) (w 0xaae15588bb1182 0x22225aec12316b9 0x223c5f8c92d17e2 0xbcc75d8b5c9eeb)) (q (w 0x11fc3f28f5f1d77 0x6c00a82449ebf 0x3d7a7ddce230e6e 0x100c7afcfbb0426) (w 0x37942a283e90fa6 0x12942538415034e 0x3a644344fd988fe 0x2196432886d10ce))) (q (q (w 0x2f12436c01107f5 0x1ddc39582110076 0x3ff610887369fe7 0x1a846fe86430815) (w 0x223c44285271112 0x197a155c8650556 0x1e441558749120e 0xbc4104820b1c4e)) (q (w 0x1f843ba8689178a 0xfd439b872d0e4e 0x138427683e907e6 0x3fcc3f988150a92) (w 0xaae1e0853708fe 0x3e9c350839b10cd 0x2d741d0865f963e 0x366400c85370556))))) (q (q (q (q (w 0x102a155c3e7111e 0x2fc4432c5170a4e 0x10e4155490790be 0x2fc62d08f568557) (w 0x3aec3f283c30fa5 0x15142a1847f10d6 0x3fca7abcfd90556 0x197c1d08b5d10da)) (q (w 0x38642a484110fe6 0x138c4478d990a6e 0x3047ec82ab0946 0x324365847f0f4a) (w 0x8e406084390472 0x1efc0c183aa8cbf 0x10443fd82f10022 0xcec19c8e290832))) (q (q (w 0x10e425f8e190a92 0x197c1098e2307de 0x128c27e84e31212 0x1e947ec847f0556) (w 0xbdc06080c90d96 0x104443642ab8472 0x150c1f487ed1c52 0x11fc25182ab0a8a)) (q (w 0x32436587a51fb2 0x197e11c82f70182 0xfec11f823d050d 0x10443da87970716) (w 0x82c1d1841b0832 0x388c5ae87ed1bee 0x3247ec865f018a 0x128c15585450a86)))) (q (q (q (w 0x12fc23f86cb0f4a 0x1e947ab82390182 0x8e406086cb0192 0xfbc2298e28847b) (w 0x3f6411e82131c46 0x1e9417b80c90182 0x25ca11ec2390d96 0xa8c31a428785e2)) (q (w 0x21aa155c65b0cc6 0x8e4060823d0a72 0x21b661086888cbf 0xf0c7fc836f0d75) (w 0x11fc32f80c516ba 0x14e429f86cb0f4a 0xdbe11c80c1047a 0x197e711845301e1))) (q (q (w 0x84c7138fc110bd 0x20743a5865f0d77 0x15c428287d30f46 0x11fc1b784a309fa) (w 0x1b2c3d282f70192 0x8f429c853f0a7a 0x3eea1b7c2390182 0xfa4621881d0d76)) (q (w 0x13f42b885050fa6 0x11fc1b784a5094e 0x14f436587a50192 0x30411e85390a7e) (w 0x21b45ae423d8472 0x3eec39b820b018a 0x1f741f487bf0032 0x14fc29e84031d12)))))) (q (q (q (q (q (w 0x30423f83c30a72 0x14f406481270472 0xdbe11c80c10a72 0x223235dc28303dd) (w 0x8f423f836f1a86 0x1a241b2879286df 0x1aec3ba877b0b3e 0x49c2768f3b1f66)) (q (w 0x2ba400280190f4a 0x8e406080c90872 0xfd47f246bb88fe 0x11fc7e980c50d12) (w 0x13b400c82390192 0x8e406480c1024e 0x8e406084390d76 0x3c478a874a824f))) (q (q (w 0x1dee00280010d77 0x10e47fc8ce31c31 0x1e9a3c9ce29018a 0x5c7e487830872) (w 0x1dee3bd87930022 0xd4c6d48cdd1011 0x1e4e437884105f2 0x196c31a82cb0cc5)) (q (w 0x138c285877a90db 0x11fc3d281270946 0x8e406082f70192 0xd8c36c412786de) (w 0x1a243f087bf0756 0x35ea3bdce1909da 0x150c47d89c1050a 0x388c5ae820b0ef6)))) (q (q (q (w 0x10e41f48e29018a 0xbdc06480c108fe 0x1284093836f0472 0xf0c11e888d0032) (w 0x3864285888c8ef7 0xb44745490989c6 0xcb45a88e4f0dfa 0x3aec3448e2905e2)) (q (w 0x1f74108820b103a 0x3f9c3a9865f0fa6 0x11fc7ea86af0a16 0x30427182f70192) (w 0x138c3f6432d8472 0x2424196888c8cbf 0xdbc11e82390182 0x11fc093877b0946))) (q (q (w 0x49e11c80c10872 0x221a196c6b311a9 0xf9c093436f8f26 0x217c17b836e824f) (w 0x9121b7c2390192 0x27e402883b7198e 0x357c191816903b2 0x14fc44281cd020a)) (q (w 0xd4c55b880906de 0x2104060886f05f2 0x32442f888705ee 0x69c6f2436f8472) (w 0x49c25285070a16 0x8e4060823d111a 0x1f4c7af477b88fe 0xfa43bd85451faa))))) (q (q (q (q (w 0x129425381a70a16 0x30423f888d06de 0x49e093823d0472 0x1b7211ec1470689) (w 0xdbe2f98b1314da 0x49c3bdc47f13ad 0x235616b8b648f27 0x242621c84e31c31)) (q (w 0x8e4283850b0182 0xdc12349738f26 0xaa4152892894db 0x1abc5c2824316cb) (w 0x16a47e4806911aa 0x1abc47b8a7f0bfe 0x91c1fb866291ab 0x90432b83fa9843))) (q (q (w 0x2ec437e86311842 0x77c1c4826d06c6 0x167446a86d30b6a 0x1abc00280c50d12) (w 0x3f22062c7d3103a 0x4400b8f170b3a 0x1e8406280f10002 0x3f543c587530f6a)) (q (w 0x138c23f89730a8a 0x324093850b0182 0x1e4c250823905ee 0x9063668b5a818b) (w 0x49c23f80c51df9 0x195e1e38126818b 0x2582366cd7b1c31 0x10e41e386cd03be)))) (q (q (q (w 0x49c0628c0516ba 0x8e406084e30a0e 0x235634086d68ea7 0x30423f86cd1f61) (w 0x49c0628c050472 0x3e44229820b0872 0x17cc369859d1c52 0x16d42d98ae90bfe)) (q (w 0x138c28382f70192 0x1e4c3a982390182 0x31423f8657094e 0x5c35d40c5824e) (w 0x1d4c32b84a7018a 0x30423f879309c6 0x301411c82f70192 0x34ec76940c5824e))) (q (q (w 0x167459e8213050e 0x31411c87a4850f 0x18bc165893e85ef 0x3fac1cd86bd0c6a) (w 0xa1c42f888d111e 0x310c3e987bf103a 0x14fc2b885730a0a 0x314064847f0a7a)) (q (w 0x3043c984e309fa 0xa1e09382f70472 0xfbc7cf8f171f79 0x49c23f859d186e) (w 0x217c7ba888c8c5f 0x31429b80c9110a 0xbdc317828709fa 0x8e4060879309c6))))))) (q (q (q (q (q (q (w 0x138c06287ec8c5f 0x18bc2a282870f26 0x2d0a317c2390182 0x38ec19c888b0476) (w 0x76400b868501ea 0x3843178c2d1f3e 0x22344428657094e 0x1e4c17b828710be)) (q (w 0x8e406480c108fe 0x1862060c0c5024e 0x316377842d1ce6 0x2a32064c19d08a2) (w 0x3d611782dd0c76 0x322062c0c50339 0x714064c39b0d7a 0x33244204127820a))) (q (q (w 0x369217bc85f050f 0x10d45ca462f85d6 0x18bc6c146579c32 0x1b3616687948d77) (w 0x6fa3a9c0e710d5 0x182c2e34793859a 0x204a3d2c5e903ea 0x204e1948aab0706)) (q (w 0x221c42b85e51595 0x17c4636832692c3 0x25842e185c70d36 0x223407084a30782) (w 0xbdc060885703f2 0x23d43bd888708fe 0x240c0fc881292c3 0x240e1dd89bc9027)))) (q (q (q (w 0x1e4e3b787930f21 0xf04409875310bd 0x215c23f85391a86 0x384443888d0182) (w 0x14dc51b8aca8ea7 0xf043d288850e36 0x30442b847f0946 0x25843a9888b110e)) (q (w 0x6da3d2c88f0ef6 0xeec48c8d0511be 0x237e3528dc7026e 0x1a2427686cf0cad) (w 0x368473c84ed9d02 0x237c43782eb0c5e 0x244c07385370786 0x128c1e0881310be))) (q (q (w 0x221c07087a508fe 0x1d4c0608857111a 0x195e4b0877b111e 0x13b41fe83ff0a91) (w 0x18bc6c187fb05d6 0x18bc6d08e7908fe 0x39c32b891d05d6 0x128c1e0881310be)) (q (w 0x11fc07087530f4a 0x221c44680c110ae 0x23d44b081510ef6 0x23d40728b6a89db) (w 0x195e23f88410a72 0x195c6cc89811109 0x223c35e847f05ee 0x32bc59d465789da))))) (q (q (q (q (w 0x1dee63c8aea8ea7 0x26743d2c3bd19d5 0x1dec34883231027 0x222a3bdc6bd175e) (w 0x20bc3a9877b195e 0x223c36581bb0396 0xadc5fe825c8ea7 0x267434883bd1b5e)) (q (w 0x1e40fb8329064a 0x45c0978135001a 0x1af425c87531c56 0x1ae23a9c56f111e) (w 0x21bc31786b99b06 0x1d4c42f81c511be 0x215c23f849901c2 0x1d4e47a888f0182))) (q (q (w 0x247431786b90949 0x14f429c87531286 0x13b429b80c108fe 0x1ba235cc65702a2) (w 0x34d4500840b0842 0x1d4e35e83bd1b12 0x26b23bdc6a51835 0x244c2ca890d0ea6)) (q (w 0x223c4428537202e 0x1ae42768d990cae 0xbec4a3871489db 0x3b441f46578d2e) (w 0x21401946b990ba 0x21760e288de8ea7 0x3ffa4a3c6810621 0x34ba4b0c35306a2)))) (q (q (q (w 0x173c10e49738bca 0x211c07688629303 0x2cf64a386d8937b 0x2d6e00689f91195) (w 0xd1c0a381410442 0xbe435283bb1232 0x1a441de8b1e96d7 0x6da5cac325133a)) (q (w 0xed43888baf8c96 0x2ec657582770d42 0x21a25fec3bd19d9 0x1652426c84d01da) (w 0x1ba44f184210392 0x224045861890d3 0x38d230cc19d0dde 0x3260dc6a1077a))) (q (q (w 0x5e413b8c21811a 0x30de0ce819702f6 0x21725d8cbfd1761 0xec617485d86aa) (w 0x210409080eb02be 0x4458b4c2f90de 0x141c2718c2e98db 0x13b429e85050ae6)) (q (w 0x215c6798126985f 0x22340708c798736 0x141c27e80c1185e 0x3cbc4204c2f89da) (w 0xad4053801e995f 0x2141de8a55036a 0x232c01989f90316 0x4d4006807903ee)))))) (q (q (q (q (q (w 0x4140e28e2b025e 0x31e200fc85b06ae 0x204c2284033820a 0xcc00f42b58e2e) (w 0x30bc25383c1195e 0x30423f84b90932 0x141c2b784fd0a6e 0x89c1a3401f89da)) (q (w 0x7c41d98813801a 0xe6c4dc89bf1d0a 0x3ffa42dc6a505f2 0x38524dcc96116d6) (w 0xcac4dc81511fc2 0x7e2768507003e 0x2426276850b1211 0x3e6c31a49b9911a))) (q (q (w 0x200415180eb01ca 0x1fec32d8b43094e 0x152420884150fea 0x32c2f884390fda) (w 0xe6c4aa8d010dde 0x13b427184fd08fe 0x26e435e86cb003e 0xcc44640cb803e)) (q (w 0x13f40608e190a16 0x32c00f84ed09c6 0x764541401f8872 0xd5c6798329110e) (w 0xd5e0fc89728197 0x32423fac3c11392 0xbe41cb89f90766 0x35c40949738d4a)))) (q (q (q (w 0xca41488acf0766 0x1a9417c819d032e 0x217a06bc9731196 0xb6405a401f803e) (w 0x6540ce81a3135a 0x27405a4813810a 0x1c644d6890c92e7 0x26e6114864a921b)) (q (w 0x26fe27685071109 0x9da4a7c13b129d 0x340a52ac2db05c2 0x6c3968b5d1ea2) (w 0xbac35d8315094e 0x2d0e3b4847f0c5e 0x32bc617c0ed1081 0x4847164c79803e))) (q (q (w 0x138c16787ec9923 0x324423f84a7082a 0x13b463c8847137a 0xb3e4df801f060e) (w 0x215a61bc9ad186d 0x237e48d81c511be 0x22463cc17b04ed 0x32be4d6819d032e)) (q (w 0x14143eb8b4310dd 0x13b4271853d1886 0xeec4a74cc7803e 0x3dc0818857001a) (w 0x1c5246fc91b11be 0x1c5c48a81b71372 0x26e609b81c50776 0x2d0c06088df198d))))) (q (q (q (q (w 0x14f462185050fae 0x14dc16784ed09c6 0x26e456e48df803e 0x21d41aa86a50d7a) (w 0x30442c82cf0a6e 0xb3e4df88df1162 0x10543fd8d83094d 0x15262718e190a92)) (q (w 0x3ea43f88b430fd5 0x11fc31784e30a92 0x26fc46f82cf0a93 0x2422167c01f09da) (w 0x3f2a3f5c2cf0ade 0xb3c2b7801f01da 0x237c5f5884e91bf 0x262a46fc2cf0fd6))) (q (q (w 0x215c1dd885d129e 0x222242ec91b10de 0x27241f389099afe 0x30429b885c929f) (w 0x2604344485d91be 0x13b43f5854891bf 0x7c42e82cf0ade 0xb3e0fc8e84803f)) (q (w 0x129a00fc01f111d 0x7e430c44ed882a 0xe6c19183290d2e 0x1fae5b5887c8a93) (w 0x326a42ec96110dd 0x15ec00c80431e7a 0x233c47a80c30946 0x216c437496188fe)))) (q (q (q (w 0x217c2838fff0fd6 0x217442f47eb92c2 0x1fae00f87eb10b7 0xbde183847f05ed) (w 0x129c08d811f1fbd 0x11fc42080ed119e 0x1fac17b850509fe 0xf1c60e42f7803e)) (q (w 0xda242ec9510fd7 0x3e34252436988fe 0x31b4743496188fe 0x21ac4a849818942) (w 0x141c4278fe91302 0x20f44b084fd09fe 0x3ce446781250246 0x310a4a8c01f05ee))) (q (q (w 0x141c42e86bb07c2 0x233c092895106d2 0x215a17bc01f05ee 0x6ec6cb485d8182) (w 0x126447a80e10af6 0x233c08b856f0972 0x25460a880c1123a 0x2bcc445860f11e5)) (q (w 0x2606231882e92c3 0x26e60dd81d10afa 0x1bbc149828d04b9 0x40c07b800d044e) (w 0x3a924dfc39d02d2 0x1e4039800d09b2 0x240c4b089b9137e 0x12e424c88cf022e)))))))) (q (q (q (q (q (q (q (w 0x223443786bd0ade 0x254427e850710ae 0x240e0a880c1123a 0x1cdc2d590230d11) (w 0xf843f58e0692a3 0x7147b547eb983a 0x158c2b5840a92c3 0xda600f8368937f)) (q (w 0x1faa019c0c10065 0x217c317850708fe 0x13f4283888d0066 0xbdc1b4801f1206) (w 0xc4c6fc89508067 0x13a17bc4a7062a 0x1bba1b4c2230142 0x8744d547eb9ce6))) (q (q (w 0x25460218ee49207 0x233a56ec28f0de1 0xbe448f4af3803e 0x21bc420885f123f) (w 0x247e48f884096d7 0x2dae42d8b6b15e5 0x7c5b58f391081 0x3846b38a4096d7)) (q (w 0x2174437847f11ea 0x244c08280d69483 0x21bc42f8a4109fa 0x35e060894310ba) (w 0x128c520c7f51595 0x1cc4af4beb88fe 0x38ec0b482bf001e 0x22243fa84a701c2)))) (q (q (q (w 0x45c27e847f07ce 0xafa3fac1cd0aba 0x1fd457942bf82f2 0x3044a18beb110a) (w 0xcc5b580d710ba 0x1cc1b440d790be 0x1a242d5900286d3 0x129425386d10a06)) (q (w 0x22123fac9230626 0x3b47724af38066 0x24244434b6b8086 0xfa43968fe713ae) (w 0x215c23f83e707c2 0x3bc07380c110de 0x3a046d34c1d81ae 0x3f9c25189d710d6))) (q (q (w 0xbac317872d07c2 0x3bc073847f183a 0x39544464c1d81ae 0x2d244864c6d90de) (w 0x2234444855d202e 0x2bcc0198c1d07ce 0x253e4a784a69693 0x304437885708fe)) (q (w 0xbac3fa4c1d9692 0x35c019847f183a 0xbdc5e140339692 0x1294253801b0502) (w 0x233c09189230626 0xcc63682eb0c5e 0x7c060847f1692 0x19ca00fcaf301ae))))) (q (q (q (q (w 0xce2f3863705c2 0x198200fc01f111d 0xbe46ac40d78c4a 0x26b454d827685ef) (w 0x2a6e152821c8feb 0x100a579ce2316ba 0x2d8c72d8cd10866 0x14fc0a980eb0afa)) (q (w 0x7c29f88cf1082 0x21bc4b4888c9693 0xf24669884092d3 0x129c20a853f07c2) (w 0x11fc5a484a509fe 0x1a5c49d4b49803e 0xc8c2a481f10126 0x15264658329033a))) (q (q (w 0x2d6a49dc12310d5 0xd417b8a8f0282 0xbe47cd87371112 0x21bc7ea80e501d6) (w 0x2d6e00f885d1082 0x307607280eb1c1d 0xcec36d8d23110d 0x369402282e90d0a)) (q (w 0x48407280eb0e6e 0x3845ad8fd51082 0x1abc7ae854510ba 0x51c15c46db803e) (w 0x5ec0bc8277001a 0x24c4465819703e2 0xbd47cd48cb8652 0x9042ff8e4f1112)))) (q (q (q (w 0x27e436b829d151e 0x221c1e888cb0706 0x13f4357847f1ace 0x7c477142f585f2) (w 0xedc1d889f904ee 0x89c0a3834b068a 0xbd407e810f001a 0x32440e4886f05f2)) (q (w 0x12947ea88851082 0x217423f86db094e 0x7c3578f5d1692 0x307464842f590be) (w 0x3f5406089270763 0xec441e46db803e 0xbd442d8fd50db6 0x3e742a442f5803e))) (q (q (w 0x405c19181c90d2e 0x384442888d0736 0x51c0a0800c8763 0x8841db83450db7) (w 0x1f6657b87d9133a 0x6ca11ec2270479 0x8f400680d101a6 0x3a1458781f1067a)) (q (w 0x1f640e4839b05f2 0x21044468c9110de 0x2d2442e83b1110a 0xec642f82f50a6e) (w 0x94c04984690179 0xe9446f425383e2 0x20f619b83390dee 0xba4193825504a5)))))) (q (q (q (q (q (w 0x103420580a3107a 0x1cdc39584030f06 0x6da129c00d006a 0xba405283370742) (w 0x53c193840b04ee 0x240fb808f011a 0x5ec0be817904a6 0x405c0e4819d032e)) (q (w 0x38407280eb0736 0x4846488885111a 0x30423f84b9124e 0x7c2a285430a6e) (w 0xec442d885f0656 0x23e5a4885d05ea 0x90434485cb0fc9 0x1bec7df8fb506d6))) (q (q (w 0x3f3c37d42418d5e 0x10ec3e982411276 0x142c28184a70df6 0x1abc46688f5119e) (w 0x24c2120c01f08fe 0xd147a1822113f2 0x233446783a1022e 0x3ce443780e112d2)) (q (w 0x34c1c0827684a7 0x8f41a2800d0442 0x2c3c0f8833d1cc2 0x34e3ec82f91d0a) (w 0xe644ce833d12d5 0x2234467811701a6 0x216c43782530482 0x217400f88411e72)))) (q (q (q (w 0xcb2047c85f011e 0xbdc56540d38fca 0x1762129c86f026e 0x179c0bd861f13d2) (w 0x35ec44481970dfa 0x222c2ff859b0b3a 0x32c2da85b309fa 0x7c444389c913ae)) (q (w 0xca44988cf303b2 0xf9c06940cb8d5e 0x222c2f985fb1c9e 0x34e2a285430fa6) (w 0xafa12ac0731c6d 0x35c4069412f825e 0x3403c83e71112 0x13f414e8255025e))) (q (q (w 0xe0c47d86d713f2 0x150c29b847f0196 0x3d7444281cd0a8a 0x7c29f82530d5e) (w 0xbf400640cb820a 0xca419181f701a7 0x73412a839b04a7 0x223400f853f110a)) (q (w 0x250c42e81050196 0x32e42f808f0182 0x1264467811712c1 0x23c42e81cd0972) (w 0x118431842558196 0xab440e83fb105e 0x1f4c028807b07ce 0x12840b483e11242))))) (q (q (q (q (w 0x2fac08b8f5d0a06 0x1abc4668241119e 0x3044a1801f0196 0x90612a885d011e) (w 0x94c0398cb502d1 0x250c120888d0736 0x23c06582550182 0x2904253408f90ba)) (q (w 0x217404780e108fe 0xaa410e408f90be 0x9061e48e8c8197 0x1cda129c1470019) (w 0x1bf212ac0e501d6 0xacc12e42bf8c52 0x10441fd42f5933a 0x1abc281900086d7))) (q (q (w 0x1f846ec43b188fe 0xfec0288dcc8fb3 0x3847eb81c50822 0x23c23f83e9094e) (w 0x216e1aa801f0a86 0x23c23f8c2f094d 0x8941158c3690bb 0x237e33384789197)) (q (w 0x128c42e885b10dd 0x38449a485b88fe 0x24d6233859490bb 0x246c0b4493b8e3a) (w 0x3f5c20883fb00a2 0x129c25180e107d2 0x215442c8137039a 0x30423f885b1ffe)))) (q (q (q (w 0x7c2a1853f011e 0xcf44ed827690b7 0x25a638e888c92c3 0x14fc2a285431e99) (w 0xbbc1d8496b803e 0x23d21d8c3c710d6 0x150c1d8486b9cfe 0x1972520c6af1eba)) (q (w 0x290442d4b498c52 0x150c435801f011e 0x7c3578f5d0a8a 0x25ac42d486b811e) (w 0x377c42d486b90d6 0x7c43588f501ce 0x26b43f5485b811e 0x1a6c1a783b7067a))) (q (q (w 0x1cb47f347eb8d26 0x129c25180e701de 0x233c5b584a690d7 0x23d642d808f08fe) (w 0x253e23f84a1129d 0x25ae3c687b7074d 0x23d6437894f11e9 0x253e3df82ed074d)) (q (w 0x332442d8951119d 0x23c47a847f094a 0x21ac28183b090b7 0x11fc1f086af1eba) (w 0x30442d88568763 0x21ae14081ec90b7 0x1a243f08e7d1d05 0x1bdc1d1878d1aee))))))) (q (q (q (q (q (q (w 0xcdc3c1878b054a 0x12fc1f3883d0672 0x3042a282eb08fe 0x7c047885b0c5e) (w 0x17dc0f385b4907b 0x1a2431887910fc2 0x1ad46c683a50746 0x207c17587ed200e)) (q (w 0x26ac065870091eb 0x2c413e8f668197 0xe941d180950f22 0x106c1fd806d0196) (w 0x1e0c0e088f50822 0x1cac3a3876f0e76 0x3bc35d872d0e4e 0xf8417580c1094e))) (q (q (w 0x18bc00f83b107ce 0x23c467812308fe 0x1cdc3ec406d90b6 0x1b41e483c70482) (w 0xbac00f83e107ce 0x233c091847f0c5e 0x1f5a036c85b011e 0x310c28284ff1686)) (q (w 0x23c79c83e100da 0x1292036c83d10b6 0xbac03684a31866 0x23c00f847f0c5e) (w 0x45c6a6401f90b6 0x4dc6a5406d82b6 0x4400c8b16811f 0x2c61428ba6812b)))) (q (q (q (w 0xc7c17a40c1855a 0x70604681928197 0x283217ac1c51b8d 0x18ec2ec431f83ea) (w 0x106e2ad893a8763 0x2e4223fc0511511 0xe6c543462f80e2 0x1cee30982768d77)) (q (w 0xca23a3c2b3036d 0x27dc50f47d9972a 0x170c6de85c0907b 0x4144fc832890b7) (w 0x23d63968e88919f 0x2d224a8c455199d 0x95420149f7970a 0x17040178dbc9483))) (q (q (w 0x7c413b4a878b86 0x2d0e191832905f6 0x174a317c2df0c5d 0x3aaa312c6250432) (w 0x187c5c64b498bf2 0x2dae7228e5e96b7 0x1c525c8c397064d 0xb044d646498c92)) (q (w 0x2fae6268aea972b 0x307632186a11bf9 0x11e2617c05902b9 0x192c38a4c338c3e) (w 0x6c4bd4c37836e 0x31b634685c2989b 0x324628585031289 0x2ed265ac5ab094d))))) (q (q (q (q (w 0x332619c8cc7854a 0x1d143004ce39d26 0x276e1da89da8e8b 0x1662675c3b7069d) (w 0x14dc4754ced88da 0x2176028885c9a03 0x652681c55d1a21 0x119c3274d0582fa)) (q (w 0x34be10d89989a47 0x100a69ac4630cc1 0x3b7c0f64d3b88ae 0xe341d287b09a87) (w 0x35664d68df28f63 0x672486c52b1219 0x184c4954d718706 0xbfc1d882769b13))) (q (q (w 0x1aa419e834f0d36 0x369e1408f729b2f 0x26b461e4daf86c6 0x115c3f64c3d988a) (w 0x31164d686ec8fdb 0x23726dececd0439 0x11541fd48dd83c2 0x130408b8ac49b8f)) (q (w 0x373622f8aae958b 0x1d22692c1bd1a49 0x37667e482490f0a 0x22226efc5510815) (w 0x37244024de594b2 0x36245754dc9862e 0x2bae58f83bd133a 0x236258fc6450bb1)))) (q (q (q (w 0xca6c4c9ed10d6 0x27a458f40338c1e 0x33d258fc6a104ee 0x191c2ec4e07937e) (w 0x1b04205827713d2 0x9da707c68b0d7e 0x2e643788e158c1e 0x386637686930d82)) (q (w 0x389e307828b0ce5 0x11e252bc2dd14ad 0x2e62715c9ad045e 0x1aa43778d810d26) (w 0x38d60c084fa9c5b 0x9da71bc2b10ce5 0xaf471b4a95952a 0x35f414485c09c6f))) (q (q (w 0x1afc28f86ee8513 0x39861048c329c77 0x38aa488c3b51221 0xa744d64e2b8c76) (w 0x38ae71589ac9cfb 0x5aa73fc33d036d 0x178c6604e81826e 0x327e3228c9e9983)) (q (w 0x1cea741c13702e1 0xcf454a473b8d82 0x1ba254ac6ef0c26 0xc42742c6110a66) (w 0xe845324e8b91ba 0x3a3602b815e94cb 0x1bc2752c42113c5 0x1cee4d686ed0e76)))))) (q (q (q (q (q (w 0x33aa752cea50dd1 0x2b745064ceb845e 0x14ac39d4a0d8c26 0x3aae3118ee895bb) (w 0xeec09b8baf1441 0x3aee0ed8310975f 0x1aa419e803d1b01 0x282e0818a0a807b)) (q (w 0x125a675c6a919d5 0x33aa06ec0dd09ee 0x3741c044f78d2e 0x91a06ec2ff136e) (w 0xb0c2f049b780b6 0x38762af8e1c8587 0x2ada521c4d31485 0x13447644ab785f2))) (q (q (w 0xbde1a882f69d93 0x2e6233dc71d0cf5 0x15a46064b998d52 0x318e3538c62981b) (w 0x3bea765c6ab1d95 0x1a4432b4ecd8aae 0x247e379891e8caf 0x382a161c2bb0585)) (q (w 0x1a5c5eb4e0b8432 0x32e18d80ca97af 0x2bca18dc39b0a91 0x1a4c7074549800a) (w 0x383e1f4902095e7 0x3e224dcc9b91225 0x1a343f54ed386c6 0x30f62f38c3c8fd7)))) (q (q (q (w 0x16f46738009190d 0x1a5c377869d096a 0x44c19485310646 0x33f46f64ce78736) (w 0x18be0e3862e99fb 0x4ba6f6c4d51d99 0x26b454a412f81ee 0x204e0e38812952b)) (q (w 0x3852575c55d15d5 0x26b437686f10d82 0x3b3603381609c2b 0x3b7e3458697069d) (w 0x2582771c2850cb9 0x5da772c33d156a 0x2dfc495417786ce 0x3b9e773863496ff))) (q (q (w 0xc52774c17d0365 0xe6c5994efb83c2 0x15ac1de86489667 0x3c5603a816a8c93) (w 0xefa797c4690b29 0x26745a147478e8e 0x3b1473087009687 0xa3c6be4ec58a7e)) (q (w 0xeca6bec5a11982 0xce38b8db50066 0x187c1a783a10e01 0x45c2ee84790d36) (w 0x3ce629f86a90982 0x1c74303852b1add 0x3d3634986ec9e7b 0x37227a8ce2b1c31))))) (q (q (q (q (w 0xbbc18a4dc983c6 0x258e24889629eaf 0x87a7aec11f0981 0x35f46a8421f8072) (w 0x17726a8c5e30c0e 0x1aa42d08add045e 0x146c296840a9ebf 0x3fc24889569ecf)) (q (w 0xb601684b69ed7 0x3dd644c8faf1139 0x23ca7c4c53f17ad 0x215a473c6bd11ce) (w 0x37844474f8d9652 0x1cec1178a13076e 0xd7c2988dc9110e 0x378600f888110be))) (q (q (w 0x215a7c8c1171e49 0x33926f0c86f1bc2 0xc04119800d09ba 0x1aa41a483450d3a) (w 0x183c3774f9b86be 0x223c7c487c1135a 0x3e6c13883bb0e46 0xd7c2b784b90f82)) (q (w 0x3e4400f88810a62 0x376417683149f13 0x215c7c48de09f23 0x8bc13b4de190de) (w 0x326e5748c9a9f13 0x20126f0cde11081 0x1cec37888950be2 0x1f04138852b073a)))) (q (q (q (w 0xe8415f48959126 0xe0c1a486ad104a 0x222c66d8e710dd2 0x9e44438d510c26) (w 0x3f1429187c11b92 0x1aa41af8895110a 0x3e6e0f08fc8912b 0x184c37784bf17ad)) (q (w 0x148c08b81e3110e 0x1a044a482be9f3b 0xe0c189882505d2 0x222c13c8f911f3a) (w 0x22147e287410f82 0x3e1c6f088951102 0x3e340ab801f0b92 0x217c354835f022e))) (q (q (w 0x252654789ac912b 0x378604281110339 0x2da44ac8951e49 0x68e0be81a31ca6) (w 0x2256437889510ad 0x156c792c09f036d 0x18441ea85c49f1b 0xa0c13d86629f3b)) (q (w 0x225644a88409f3f 0x97c7378293040d 0xa4e1598276840f 0x3742159c4570cb5) (w 0x37c40ce86ef0056 0x39be29181c90222 0x22027d3c1111025 0x14c470c4fa9803e))))))))) (q (q (q (q (q (q (q (q (w 0x3ce27d7cfa90d52 0x217c442888f1322 0xcc7d783831f63 0x36e47a64faf8452) (w 0x18a43cb85d9165e 0xc5437d82810c3e 0x3efc343867f090a 0x223c7d8853f1e72)) (q (w 0x373c42f88850d52 0x45c6804b2f9f52 0x239c1d9900d0e1e 0xc4c35e82e90a62) (w 0x222c59783831f62 0x1aa47d48faf10be 0xa345bb4b2f8452 0xc5458f81d904c2))) (q (q (w 0x8a4174869b05fe 0x34061148d4d0d7a 0x3d362d081fb1439 0x3ce433f8c330df5) (w 0x260449f4f398a7e 0x76413082c705be 0x1a6c17f8315163e 0x45c0288d4d05d2)) (q (w 0x1b2c59d815b02c2 0x8a479c888f0d7a 0x25946478d009303 0x346478fa69a03) (w 0x14c468081470282 0x22044c081bd105e 0x8a479c888f003e 0x191416c8a8c9303)))) (q (q (q (w 0x1b40de882f135a 0x26041c1831305d2 0x217c4428f39111e 0x1b644a8229165e) (w 0x31fa4c0c69b1051 0x9842ca84790cd6 0x57447580510a6e 0x16c420b8e4e8cd7)) (q (w 0xc2450782bf0b66 0x389a184c6810d0a 0x1aa46cb834f031a 0x56c0dd866a831b) (w 0x1a040ec818d022e 0xe0c189831705d2 0x8a4354871d1c32 0xbb4184418d9caa))) (q (q (w 0x196a184c317062a 0x70c23c861f08c2 0x16c6445856f0452 0x16c2335c09f0815) (w 0x46c08f872b0eda 0x984028816102ba 0x8a437785f1051a 0x16c600f88810a46)) (q (w 0xafc0ae811f1045 0xc4c130868100a2 0x2c2c2d883830516 0x9e418481d903d2) (w 0xd3c44383a1067a 0x222c11486a91afe 0x2204291818d1302 0x2db423c4309803e))))) (q (q (q (q (w 0x76413083f7058e 0x3d347378383062e 0x5040ae800d00a2 0x222c1848117028e) (w 0x15bc1148fc5031a 0x63600f88810a46 0x1c6448688e7193d 0x63442f43098a46)) (q (w 0x39c2036c06d112a 0x63634b869d1602 0x6622d8cc870ddd 0x96c4d680890352) (w 0xd2c675833d04b2 0x6a611486a9069e 0x68e04281c90345 0x18bc6ab85831dc9))) (q (q (w 0x33c1b3838c8c5f 0xc4c18a84870502 0x1db417487ad0e56 0x19c41781c30352) (w 0x56c0ae806100b2 0x2204291856f0d96 0x32411c1c9003e 0x38f43768c870c5e)) (q (w 0x1a7418983831cde 0x179c0d482e90d2e 0x25940e485230bca 0xab466584ee8c5f) (w 0x401c28986b51b1a 0x12f43f884030f6e 0xf2c668872b097e 0x20bc0338a89078a)))) (q (q (q (w 0x208c08d811f0c5e 0x221c2f3888b0d96 0xc24447856f0bca 0x20ba289c01f1102) (w 0x14403381111026 0x51c0a0815d001a 0x22042918513022e 0xaca289c3e1003e)) (q (w 0x18be6c684030bea 0x7a46fc83cb12a5 0x121470d87d69027 0xf84411c4c115ea) (w 0xf7a4a9c53f121b 0x33942578c8d083a 0x6a448a869d04b2 0x3dac29885e50452))) (q (q (w 0x51c7d3800c9303 0x20bc4a9888f1302 0x5740dd81bd00a2 0x221c2f3888b02b6) (w 0x22047b585310bca 0x6a44174953803e 0x32b462e818d0376 0x1794379853f0e46)) (q (w 0x14c444285e71116 0x16c20c6c01f1102 0xc4c67284af0706 0x1af46a682e90d3a) (w 0x254c08b818d111e 0x7c44082290a62 0x22142f288871026 0x1b442f851309ba)))))) (q (q (q (q (q (w 0x1b643788950972 0x21020c6c2ed0625 0x1a6c6b9406d80da 0x234c30f83a10bc2) (w 0x6a635484c1124a 0x34640908c331c99 0x1646de45138242 0x38345788363054a)) (q (w 0xbac49183370672 0x172442f85b18242 0x397a44ac06d0472 0x39844924953890e) (w 0x3fc00649819ad2 0x248c39f85b09603 0x214a39fc12105d6 0x2254706873f1d3a))) (q (q (w 0x289a036c06d0b92 0xe944a9473f81fe 0x4846c58d690982 0x14fc090898090a7) (w 0x1b60368840912b 0x2e1c3148e45055d 0x1eac39883a5054e 0x14fc7df845d071a)) (q (w 0x26062988c4492a7 0x19ea513c2251c29 0x176431c840b14aa 0x1a2c34986c10d7e) (w 0x11042f04b0b8bce 0x10744f4840b165f 0x2db66f98595073a 0x1b0435f84b50392)))) (q (q (q (w 0x14dc34586930d2a 0x21a42d280e10a46 0x31162d285230a6e 0x237e2f388df0b29) (w 0x289c58586e90392 0x31162918537188a 0x1a5435f8b6d0969 0x37cc75283950d26)) (q (w 0x2db60e485230b2a 0x177263fc8770d52 0x168434586c113d2 0x35fc43d4c878bca) (w 0x21ec619865a90f7 0x1ba42f8839513d2 0x16542258c870dda 0x179429185a1141a))) (q (q (w 0x3d4243dcc7f0392 0x3cf4619c8770d52 0x1b4070887b0bce 0x1b462285230a6e) (w 0x13742988a50988b 0x1aa461e4a518972 0x35fc5284c3d8a62 0x311461ec875187a)) (q (w 0x3ad2622c06d01c2 0x2a4634986ad1522 0x148c434868b16d9 0x1ab454086fa96db) (w 0x21ba63fc68b0d26 0x1a3c34e81ab069e 0x10b425a81a1032a 0x31fc37489e3084e))))) (q (q (q (q (w 0x37cc1ce839513d2 0x2bbc2918b6d0b0a 0x2db62d281ab81c2 0x321c742855b1bbd) (w 0x148c2d08a0d10f6 0x3845b681ab0bca 0x377c46f41ab80da 0x1ba430681c90836)) (q (w 0x6ac51385231616 0x1b40708c3d0a46 0x7246f941ab988a 0x252442a487b8a46) (w 0x21ee43d83831042 0x21dc54781c91ab1 0x1a5c25a83c110f6 0x21a629188690d2a))) (q (q (w 0x237e42a8a8f15b9 0x7242ca844b1e5a 0x1a5434b84b50782 0x39f43c849498a46) (w 0xc340ed86890d6e 0x1cb43c187e51f92 0x1ac1f4872b0e66 0x172434e847d11be)) (q (w 0x237e2d280e301d2 0x16dc7968f5f10a9 0x1bb446f84b50782 0x112c07089490dd2) (w 0x148c29b81c90b2a 0x16de29b80e110d2 0xc4246fce2b10a9 0x237c506c1e3149e)))) (q (q (q (w 0xe0c2f8866d1866 0x16543b086ed0dd2 0x148c0e48e410836 0x16dc336c5231aa2) (w 0x16de1af806d0a6e 0x1f0411781170351 0x237e1ce8855135a 0x21ec0d0803d10ed)) (q (w 0x1b8c25a83c10852 0xe7434a86970ec2 0x148c57785851be6 0x1f04437403d8ab6) (w 0x278c21681a10dc7 0x37cc1ce803d0dd2 0x3842918aef0b0a 0x1b8a01ec0e110d2))) (q (q (w 0x12d423e84c1022e 0x112c0708f2d0782 0x148c0e488df0b2a 0x25243768e851cae) (w 0x102a2c2c52301c2 0x3a1420546e387aa 0x154437184b50d2a 0x3842c285230ab6)) (q (w 0x237c4ae403d807a 0x10a40d045858816 0x1a543b08bd7096a 0x21dc1e0882090d3) (w 0xe0c34a8869096a 0x102c306895d0dd2 0x148c2ad85510b0a 0x354403680e10cda))))))) (q (q (q (q (q (q (w 0x8bc70a45858a46 0x16dc2c2803c8cdb 0x6ac442806d06be 0x294201ec01f1102) (w 0x15bc1148f390bca 0x8a479c41ab90de 0x181c16d82068b0b 0x14c46b78e15144e)) (q (w 0x179c2c285e706b6 0xf403680e10356 0x15bc0708a508357 0x1a745478a94840f) (w 0x137429889570d2a 0x15bc07084b9040e 0xe743e0420790de 0x6a437681170b6f))) (q (q (w 0x19b629f866d1522 0x17c4303881b10ed 0x137425b88ef0782 0x12e4298866d10aa) (w 0x6ac1af82070ade 0xf601e806d01c2 0x22020d5c5e70b09 0xfea01ec01f007a)) (q (w 0x81e225858b1492 0xfec1e08e591051 0x215622b8e108cdb 0xf14708466d8cda) (w 0xf7c6e8486987f6 0x37c40ce80911c7a 0x7244d687f51cde 0x20d442a88688123)))) (q (q (q (w 0x96c04888559baa 0x19b610381c90cda 0x564336846110d1 0x14ac07180e901c2) (w 0x2a3430f862e8cdb 0x164417873705b2 0x334469d462f80ce 0x19b4317815f10d2)) (q (w 0x35fc44588870122 0x14ac07180e901c2 0x19b62a285430452 0x249457a843b17e5) (w 0x6dc2c18ad890f7 0x1fac67582c30d3a 0x221c1db8823022e 0x222c1f08d7f0122))) (q (q (w 0x1aa429580e90cda 0x19b607081c90452 0xc0425a80250019 0x2a3c42a823d0d3a) (w 0x11840e48091076e 0x244317820710d2 0x15146bf888b110e 0x14ac07180e90a86)) (q (w 0x81e33680e10452 0x1f041388d7f0121 0x19b410381a9022e 0x21bc114852b01c2) (w 0x1b401e86f30e46 0x2a3c34d85dc840f 0x13a11ec6a9045e 0x1f40518233028e))))) (q (q (q (q (w 0x23404486e3001a 0x1afc0ce873f096a 0x2a544d687f50d2a 0x12d41ed800c809f) (w 0x2b3434e8301028e 0x242027c04f151e 0x72402785ef047a 0x1b8c5478090809f)) (q (w 0x15444ab84b70d3a 0x38402785830ab6 0x1b437987230a56 0x81c01e886f06be) (w 0x20a2027c01f1102 0x179c26e89570d32 0x1f600f88930972 0x1e0c45581e31f91))) (q (q (w 0xfa4547872b152a 0x1ac4ab86950d3a 0x14c42e484b909ba 0xd7c42c801f1126) (w 0x194438e878900fa 0x38c07480e1009e 0x1bba027c03d00da 0xec42ec89ad0cca)) (q (w 0x232a03ec6950d32 0x1a3c03e882d038e 0x15bc26e895718ba 0x12e40d585310bce) (w 0x15bc391853f01c2 0x1614438407d8de6 0x1c8c00f85e700fa 0x401a03ec6f30ade)))) (q (q (q (w 0xd2472d80918742 0x130408b815319a2 0x13744ab869d08fa 0x15bc07480e10972) (w 0x220443786a90a7e 0xf4027807d06be 0x3fd201ec06d003e 0x5641fd404f8e56)) (q (w 0x81e3e183d280fb 0x1ac58b84dd1491 0x161634e8cea847b 0x217a317c11f1d19) (w 0x8bc548403d807a 0x130415688d28cdb 0x397a411c87b124a 0x3a4c19c83a51b4a))) (q (q (w 0x2e6a414c2eb0242 0x1cb43a4824902b2 0xe8c445821111ba 0x4844148e930672) (w 0x172407180e905d6 0x20b60228e5e9053 0x1d8242ac5c90472 0x724376895d0836)) (q (w 0x106e29888850e82 0xe0c20d853f10f5 0x215c10888dd0622 0xe941d1888110aa) (w 0x172400f8e930672 0x20a432882eb0242 0x1b442f80e901c6 0x76c6cf403d807a)))))) (q (q (q (q (q (w 0x114429441b83c6 0x223a3a0c1211ad2 0xf443788850612 0x106e175841a8613) (w 0x1af438c8a651d25 0xf4442888f0d42 0x14ac68143098612 0x227444984db0e32)) (q (w 0xf400f84b90612 0x1af450989808613 0x20546bb82aa8ec3 0x1cac39b84c11396) (w 0xf841f4815502b2 0x12dc23e83c1162e 0x12e422e84dd12ae 0x15bc07180e901c2))) (q (q (w 0xc242e4888b0a62 0x7c440806d007a 0xaae01e888e80db 0xaac184c7170ec1) (w 0x3dd443842ab80da 0x33d41d085371b16 0x227435e87171b6a 0x7c03686510556)) (q (w 0x1302036c85f007a 0x20a62a182ab890a 0x208a036c06d1081 0x3ca429c543203a) (w 0xc423a5c7270e96 0x3afa42ac74b002e 0x71c6574859890e 0x406424384c09197)))) (q (q (q (w 0x82c4d548df8e96 0x41c03648ef874a 0x1b8c22285909293 0xfec2f785e10896) (w 0x8cc0b58051194a 0x12dc1e086a90276 0x94740495d89ae 0x1cec1db8ede93c7)) (q (w 0x15b2509cdf30dda 0x6dc2f0817d088a 0x26b419e82c3125e 0x1aa43f58a13073a) (w 0x2a2c564895c8587 0x32a41aa891b1116 0x15b626b86a90656 0x222c3f5ca8b105d))) (q (q (w 0x5bc0b5891b03ae 0xcac2b6800d004a 0x124434c869d0a46 0x161c1e08ad9091e) (w 0x1b44a4813709ae 0x15b6540870082df 0x2da0b7c16f1109 0x1e448740b7812e)) (q (w 0x1cc487492f89ae 0x2b64248892f001a 0xd644a4806d09ae 0x41c6a5492f82de) (w 0x24be03684d7125e 0x23f607d810b11f9 0xce42058209165d 0x1644437841d05d6))))) (q (q (q (q (w 0x73408b84c10a6e 0x11f434785870a46 0x135c56c848f0d32 0x24bc036816f11fa) (w 0xa943cb416f90be 0x388c5ae88591bee 0x306446e84870246 0x248c578828105d6)) (q (w 0x24be0928b8a91fb 0x143a47ec2eb11fa 0x2d7410884bb0e66 0x38246058fbf066e) (w 0x30640f088fd0746 0x221225dc2eb1246 0x11b4205416f82de 0x166421f87f91293))) (q (q (w 0x73438e84d70a46 0x38520b7c06d02de 0x2c1a21fc6ed09ee 0x372441084f781c2) (w 0xf8457489968b33 0xbbc00c83c510a6 0x78c5828821062e 0x20846e983168ff3)) (q (w 0x1e5c4f5485383c6 0x215642a8af092bb 0x5bc442499785d6 0x284e2f88a6693d7) (w 0x27ae00f89eb1101 0x2c12161c22f0585 0x4dc48a4a2785d6 0x293e1758dfe9493)))) (q (q (q (w 0x35f24c0c7a51301 0xd1a528c6070bc6 0x293a532c68f0d3a 0x13dc40d4a678242) (w 0x2a061da8cfe89ef 0x2f92545c48f0d3d 0xf0440d4a8d853e 0x2b262a78cf49523)) (q (w 0x388c1f786251689 0x167460081e50672 0x17821f7c1210426 0x572566c6470462) (w 0x156460e4ad981c2 0x2bbe1098df495bb 0x218a583c3a30f29 0x381c444486399fa))) (q (q (w 0x2c2e63a86bd07ce 0x146c6238a810815 0x219c4df82b50f4a 0xf9c1848c750d7a) (w 0x1d2c5938b50856b 0x14fc4778fbf10b2 0x223c184c2eb125e 0x54442b8c19160a)) (q (w 0x7c365888900da 0x22b2433c2eb060e 0xc1c1f3886713d6 0xe0c298843e90cf) (w 0x1b40a881370ff2 0x215c328888910de 0x219c1f38307111e 0x217a21fc8871616)))))))) (q (q (q (q (q (q (w 0x10fe21f87f999fa 0x24bc42c83a31d15 0x2944565486785d6 0x217a4f5c941060e) (w 0x25044f58a818736 0x24bc3ff88dc93d7 0xbac42c88670622 0x10fc29889ea8fff)) (q (w 0xe0c5068886887f 0x219e42b885f0be2 0x217c1c18599110d 0x219c374869510ae) (w 0x2b1c3108f208b33 0x16661cd859890cf 0x23ac0a980191935 0x78c582831705de))) (q (q (w 0x1662475c7ff1042 0x13dc6e445998a62 0x1bb42f886950ff2 0x215c29888870de2) (w 0x26fc3bd44f78b32 0x388c3a5459990de 0xbac4978a670426 0x1d863b088888ef7)) (q (w 0x84c57884530ef5 0x1d861c1801f0ec2 0x16623bdc8590e95 0x184447386bd0ec2) (w 0x14c44478a8111e6 0x223c6e7885709ee 0x296433f8ac48b33 0x21bc036835f1112)))) (q (q (q (w 0x22223b0c3070ffe 0x14c408383e70586 0x21bc4d681370972 0x14fc37987ff0ec2) (w 0x222c77781bb0706 0x2a0421f859910ae 0x1ffc18484ba8587 0xb4c33144bb8a7e)) (q (w 0xc2447e446388c6 0xc2629f87ff1f7e 0x1fe23b0c2131ee1 0x2224336886f0976) (w 0x1ab43608a5904ee 0x1b2c37886ed0c26 0x3da40a8853f003e 0x1b43568de48977))) (q (q (w 0x12ec2988cfd0dda 0xb0c42b888b0a7e 0x221427b843f0b32 0x10fe7588e308587) (w 0x32225dc6211cd1 0x217a064c5310226 0x74427bca8115da 0x117c1f9882f1042)) (q (w 0x16660838531110e 0xe2c0f383091f91 0x207c3d6878d0f16 0xf9c1fb8631102a) (w 0x14fc7df84c10086 0x2cb46c682ad0b32 0x15f42198ddb090a 0x14fc00f8e5b0af6))))) (q (q (q (q (w 0x215c36586511676 0x15bc1618151110e 0x41c29884f68717 0xe9c3df881e89ef) (w 0x2cb46c682ad0c62 0x19b66168b708b33 0x15e422a83f71f71 0xf9c1f085990cda)) (q (w 0xc244758ae91f7e 0xe2c0dd84f703c6 0x2cec29f801f02a2 0x221c42b86cb0ca2) (w 0x32ba184c56f0586 0x38444489570b0a 0xf9c26e882f16ea 0x15bc25c8c5d1652))) (q (q (w 0x48443781170a62 0x2dc424288410982 0x396c2bd857d0866 0x2cec184853f003e) (w 0xb0c42b86510d96 0x44c588438b8ade 0x13de2988a8110be 0x17c40a38bd716ed)) (q (w 0x2bbc600800d10de 0xe0c444873f1bc2 0x78c475803d06be 0x6f441784f7060e) (w 0x2104298838b0376 0x2cec443853f0612 0x15bc16186cb0ca2 0x1bc0b4403d90ae)))) (q (q (q (w 0x18c1e58b168613 0x13de3bd8c188717 0x2dda2c2c22f1c65 0x16144d685999be2) (w 0x22241c584f710de 0x17bc42f83e907ce 0x14c408389b90192 0x7c44587230d7a)) (q (w 0xf442b856f0586 0x14c42cc44f782a2 0xc5c177874a8b33 0x2ba42cc8383160a) (w 0x49c42f81e30716 0x1af42988107038a 0x13dc29f8b3b0e46 0x7c3658151110e))) (q (q (w 0xf442b856f0586 0xe2e02f8cd0824f 0x2cca27bc05f1445 0x10cc2be466d8226) (w 0x19b6298866c8f5b 0x2dd23ffc06d1595 0x1ffc06481bb13aa 0x222c2b782c30e46)) (q (w 0x3772064c03d024e 0x19b43ff48e7812e 0x2dc46f5882f16ea 0x210429c853d003e) (w 0x324365853f1676 0x15bc161803d024e 0x23ce036888891d7 0x20bc5ba83ef0cda)))))) (q (q (q (q (w 0x187c16882d31de6 0x116c2fa865b0cc6 0x49c391884111d6 0x2cec29b8857007a) (w 0xb0c36580c90a7e 0x19d201ec8870ade 0x29441448ba50c3e 0x32630385e30b42)) (q (w 0x19d473182dd1b01 0x20bc44485e31982 0x363430f845f07ce 0xf4303801f1bb6) (w 0x112c2bd84fd0f5a 0x194459d853f0afa 0x49e2b782c30d96 0xa2637d82ad0c61))) (q (q (w 0x2d4a16ec67f11a6 0xf9c436863504d2 0x117472487a7102a 0x1b2c6568b3a87df) (w 0x18d437987228c6b 0x49e2b782c3024e 0x14f429c83ef1675 0xb0c36581270a7e)) (q (w 0x215c01e85a50ade 0x1cac7118f6c824f 0x8fc1f3886d102a 0xff478c83e900c6) (w 0x196c30f86630a6e 0x2cec22d857f0832 0x49c3658e5b0a7e 0x49e42b856f0586)))) (q (q (q (w 0x21b40318af5102d 0xfbc1e08419162e 0x11f424284bd096a 0x15e427e83e707c2) (w 0x1dbc0df43ef88ba 0x16842f643fd8e5a 0x17c40ec85c50b8e 0x2abc33182490782)) (q (w 0x21ea31ac2d300d2 0xfec03183e7097a 0x234c33f86fb055a 0x19b623e84b50782) (w 0x1eb63d1876b037d 0xf846e6866d08aa 0x11f424284b50782 0xff642c83fc8cdb))) (q (q (w 0x1aa406486690bad 0x1b2c59d886f1fc6 0x3262d0888b0bc6 0xccc1fe80630489) (w 0xf046e680c91d8a 0x168466085bf03b2 0x13041f488890bc6 0x14c4083866d07ce)) (q (w 0x1b2c59d888b0c0e 0x49c01e856f0586 0x32064c85702a2 0x1cac52e800f0462) (w 0x232c3b6827104ea 0xff64178859037e 0x1f0c393859f0ea1 0x66987a6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(14,8412530502476195242009),(15,712789),(22,8117540287062857785477),(25,9408979020804250853545),(30,9335079439121337032791),(38,7969822193993922060423),(39,252556090025577527100190015492),(54,1139537711398584407),(62,360325355799781397),(63,131956429430928),(64,247720521641435143),(71,8302007711856162185364),(72,1837573659851210828),(74,62128916701189),(83,113260906021007),(88,490925898380771374),(91,7674566190327542120583),(96,4095668111361614233652),(98,626473226597592430476898074772),(99,1751951388109856789),(100,626462041377092019191068475479),(101,626455393059973521956687487112),(105,99517815898244),(107,508963388110798895),(109,100067639189659),(110,5071174397523272421231499501068471),(122,1085494516071653521),(147,9335011860383150039072),(151,999920074293977235),(183,76473081499814375340114007),(187,155037179813915),(193,4169450593401734242312),(196,8892262985418631422092),(198,32989308690452),(208,1004423673317326988),(209,8301732974134400450693),(211,52232909922324),(212,571983915489803958286568579094),(213,72846303851795110653861975),(224,6936754982421592703109),(259,14315123807345938309124),(271,10847144912193109417993),(282,631424986680919950936589533351),(286,37222846541993165531313896024982233113),(288,3320796782121629925382),(297,100615448576132),(298,1842018978516606982),(311,220455974060076),(313,1085494518219399313),(323,684597726600118325),(324,906210496653181138927253831743),(329,105015844151468),(339,30239925592079),(341,51683154124822),(345,62129789829197),(346,77380661434357070223302708),(348,9076626847213997645974),(351,572024230469156911),(353,9445872499604613038167),(359,1031427681043259561),(366,110621398472192531379150926),(378,824251650810216583),(379,1040432131384615062),(386,8707709976289488437393),(388,55616491349509745386070151),(397,626470203544975451130223132820),(399,9335097462319832473769),(406,563003834994483255),(414,12819292332),(417,8855473099851636269140),(418,855785096552431766),(422,101167217877125),(427,1040457421158785193),(436,788222853791268999),(437,51132458631176),(439,55617266090229096805867612),(442,1135011022027194523),(446,69272856854552),(447,1108009767241474203),(453,15089828488003660734473),(455,990910129817288852),(468,174830805049398),(470,4501460462632102674469),(471,4648863265240792809516),(472,74357830281905344559308966),(473,140200551833772),(479,76774980719648480066453646),(486,123314603001751481291939888),(487,382851053470777349),(503,289945169890452245160141323516873183748137),(510,190836766340606702149822730957632978558138290217811974),(513,224306412503116),(525,1764713253186938012756388855562244),(543,38387490341792246518718486),(552,1148557009375428796),(553,22542538678277),(561,508966138030661649),(562,33853465129440271045066768),(572,130857454854310),(573,1031423831812808851),(575,75324130361361),(581,14351972260597132320786),(597,594282855571058041966338416809),(605,4685981958108659130390),(611,122060287959190),(614,3285287),(628,3542193743102302847003),(629,14757823148216879308818),(630,418881500093194260),(635,238713322386694149),(647,1000293939306824141793743487026),(649,70126220505415531538866201),(660,15101305038),(676,10847144930335655264275),(677,4649007398023202455628),(694,74357461319966531831709758),(704,9335178524913900683425),(706,1148545463831945391),(707,9335065929974743072916),(716,626473226597592426628607377556),(719,213861857525859),(721,9224480048822248685746),(723,68725651152941),(724,37782953708079925550268453),(728,30830818381368988665061396),(731,9335092936727154057366),(749,1026939476591943827),(751,55531042119757),(757,128108541542441),(780,5132068672287477190466749028532369),(786,508963389318815791),(791,391835709717291015),(793,77078319285472674971369662),(794,72543998542330374631268369),(804,1148555360443424943),(805,131957436235919),(811,77077913330979720920457388),(815,4575224928077240451148),(820,20272795989112937857062602076141436932),(821,119860458823823),(824,77380144857964065217847501),(829,9335137996365679403184),(860,6715425574331791884309),(861,1139511872942538905),(870,14905478150204336472081),(877,12282159236),(881,1031444175731146949),(883,636377652609971868687901425812),(904,1153061708313116862),(905,1135032458745126981),(915,213856219611140),(916,247715573369208839),(917,216055242866692),(918,218254266122244),(919,414377898519330836),(920,213858904293420),(921,222652312633348),(922,68725181653069),(923,224851335888900),(924,7748447747163028619411),(925,1153060608197492910),(926,77380587498732848476881044),(927,990909028627644563),(928,314467601055266492132563820548),(929,3350797),(930,33853944789819433645621292),(931,76774980719650129333895310),(932,1783487578738401321),(933,3099161102320341663748),(934,6567824606745649446964),(935,3252501),(937,7231862348606625349765),(938,3186967),(940,3252503),(942,1153060608666992819),(943,3350807),(944,4685981958111276490793),(945,633901773564567414845756317716),(948,3350811),(952,3318049),(953,3350817),(955,3219749),(956,3252517),(957,232759024621528825423844130820),(959,3350821),(960,3186983),(962,3252519),(963,1153060609405583580),(964,9482765964655509372982),(965,3350823),(966,216057927548972),(967,3099363781346339233798),(968,217707194990636),(969,119687825367244666030006296),(970,222105241501740),(971,224854020571180),(976,3350833),(977,213861052039244),(978,1153061708514443439),(979,216060075294796),(980,220458121805900),(982,3320765255822310834192),(984,38387969849055071787474988),(986,3350845),(991,3350847),(992,1040432681274671254),(994,3252549),(995,2662693),(996,3187015),(998,3252551),(999,3318087),(1001,222657145061452),(1002,14647120165776485146642),(1003,217709342736460),(1004,633902378470167534939766292628),(1005,27204004159657834113449988),(1006,218259904036963),(1007,14295687315),(1008,224307217989731),(1009,216060880781411),(1010,222108194734179),(1011,37936372719652),(1013,79172421058601),(1014,37480869804610860333277262),(1015,3318109),(1018,9335043388884110278804),(1019,3318111),(1020,140754468642868),(1022,3187055),(1023,139100301754455),(1024,3285359),(1025,454910295165706260),(1026,486444288650321940),(1028,100615582834820),(1030,33853944789827131569438764),(1033,55528894136325),(1036,567041827846159126976353247292),(1037,486444289657053225),(1040,454900949786730537),(1041,38387527302855832113430532),(1042,18135842856281025699545094),(1043,1044962122311065766),(1044,69825095983126),(1045,83572547723273),(1046,3763342978612457521156),(1054,4612194984565687418948),(1062,8855247886883912065045),(1065,66498890031566697129222185),(1066,207992062516618671998376230918),(1068,51682885427219),(1069,8560320698774942154884),(1070,828746454142197769),(1072,84122639433780),(1073,9445872499604612448308),(1074,139103322218702),(1075,4685981960860659916841),(1076,250091091976681944363867111428),(1077,10773348932546904498180),(1078,906210194089666827543739220009),(1087,140203907670245),(1098,70126220505421030774726681),(1124,9076653869361651949718),(1125,1139531663681945745),(1126,69827377741886),(1127,828761848916770969),(1128,563009333223923780),(1129,69825297276990),(1130,68726724984883),(1131,382838957232504857),(1132,382838957366747161),(1133,1148536666665402575),(1134,314454301432251563378183651334),(1135,232759024621524321824216760324),(1136,1071984270166614182),(1137,391843406298685460),(1138,1153061708313116883),(1139,8191210153272293859463),(1140,67624126308374),(1142,1130524467246309524),(1143,571987392802971689),(1144,34088551882774),(1145,1139509671972618327),(1146,29319956398883712532529156),(1147,563009333827764284),(1148,140202162692249),(1149,69827377725500),(1151,10268893316),(1152,68010047315137820840108168),(1153,727939572995847766944275300358),(1154,8302025742199402438809),(1155,77078356066365882694942772),(1156,125906363687014),(1157,192970331111500),(1158,4169419075903608242180),(1159,8302007694811517321352),(1160,17114325164),(1161,10805780576),(1162,1148519072331514006),(1163,55531042136100),(1164,1148519072331612310),(1165,101715093667880),(1166,101708449775640),(1167,77075810226509982814887959),(1168,69827377872990),(1169,30240126828564),(1170,572017632124526614),(1171,101716972601368),(1172,69827377872958),(1173,1153061709319864508),(1174,1148557008301686972),(1175,391843407506776071),(1176,1112492474403037332),(1177,3172948079714691497988),(1178,77380144799411771899764896),(1179,30240126607365),(1180,84023517582450822507331602),(1181,76473450434700800018735264),(1182,1139548159443697773),(1183,626473224678613065226743316512),(1184,9445872508951536042172),(1185,101715093651496),(1186,3320765255823988736044),(1187,67623992074276),(1188,1085491219885859022),(1189,990910679707459732),(1190,9408668240540568223894),(1191,15089720408761308700718),(1192,307042983687550624507871477797),(1193,2576173062949238382459756111872044),(1194,1153060609606779061),(1195,1139529467276443796),(1196,105015844151461),(1197,9445872508950931939516),(1198,33854018585804027250196524),(1199,10402971780),(1200,8191178623127905370262),(1201,959364587232329875),(1202,117110270509203),(1203,1071984270166646953),(1204,141303419248764),(1205,283758665985802284),(1206,1139527815995498665),(1207,56631627382820),(1208,1153060607593250925),(1209,6494042131851214160008),(1210,950360688727212182),(1211,1139534415481462938),(1212,77380587521269540660576461),(1213,382843355748802580),(1214,9445881507353825247385),(1215,572019281996005438),(1216,77380661434362019905781973),(1217,77380587593332631719485609),(1218,7932928714643804045462),(1219,8191322747111268884622),(1220,84122639843460),(1221,10268876934),(1222,7969822190145161461893),(1223,9076816018191838306482),(1224,45633759518740),(1225,33854018585810625662386222),(1226,9445881522749001547998),(1227,25389656068923175989297158),(1228,2140029502323630850052),(1229,76171182117838041390874820),(1230,139100905971886),(1231,118761685901462),(1232,32989040255012),(1233,4612194984565687156772),(1234,103912238432364),(1235,16980336855),(1236,9335097462319832735908),(1237,34088551882790),(1238,16980091054),(1239,968378385771675814),(1240,59380406575172),(1241,486444291267928132),(1242,9076626847213997441172),(1243,26391030841351),(1245,454892702644117542),(1246,8264952076524132671509),(1247,17114587340),(1248,69827377856604),(1249,54431530385428),(1250,9335160511064878760114),(1251,454917442998018089),(1252,15301517381),(1253,62128917282848),(1254,9445818464106941382829),(1255,833265998501306502),(1256,140204578291884),(1257,83015275585544),(1259,55531511914578),(1260,130300517498972),(1261,1148539963320828054),(1262,1026920776303419446),(1263,563017029805252677),(1264,74355948497810652302508182),(1265,65289263100601720005361797),(1266,81919790981188),(1267,846777897297813668),(1268,1040433780048076967),(1270,382836208453320729),(1271,1031425482020004013),(1272,67623992074260),(1273,495452588020785190),(1274,563009333223923732),(1275,572024230469533743),(1276,12685058222),(1277,68725651431484),(1278,563000536661000252),(1279,1126021967399051474),(1280,140202498285778),(1281,8560320698774472466596),(1282,382843355278901268),(1283,828761849185280148),(1284,382835108740366361),(1285,8117414157133347430533),(1287,69825297104947),(1288,436895898602676292),(1289,1031448570488528965),(1290,105007051751446),(1291,30240126844950),(1292,75318694191126),(1293,972894631594459229),(1294,8560320698775009263749),(1295,563017031214735452),(1296,1148555359906676919),(1297,238708374114467845),(1298,454892702174330888),(1299,454896551404675113),(1300,7674638263316085088398),(1301,68725651243059),(1302,72845455256526777146785932),(1303,8449599696438547349637),(1304,454892702174330905),(1305,9224480046622218576019),(1306,382819713698390024),(1307,9445881516150925017260),(1308,127005875298344),(1309,127004800630824),(1310,990912327162527892),(1311,855771900198150286),(1312,27203967239144241109311494),(1313,999917329071923353),(1314,563017031214342189),(1315,6789122479188200300553),(1316,1148519072331514009),(1317,1044961022799282285),(1318,972895731307806868),(1319,463901001746030614),(1321,26391030841369),(1322,132503634845865),(1323,8892267488468502978696),(1324,572024230469492830),(1325,8117414164280642797713),(1326,9408879933363091505318),(1327,9076811512942943682767),(1328,1108009218089877719),(1329,118761685704851),(1330,950363987329343654),(1332,125350030491668),(1333,60480052568102),(1334,216195324652478471),(1335,8117414164280978440340),(1336,38387490413869084560539692),(1337,65289927187904618030112904),(1338,572019281996062758),(1339,68726725247027),(1340,77380144799411771631329440),(1341,9445746394417134698656),(1342,77380144799408473029337248),(1343,563017031214735420),(1344,16980090932),(1345,563012082606833700),(1346,972894630654935133),(1347,8560320698774942154901),(1348,62126970511368),(1349,9224480046622621474994),(1350,4132331908230315040784),(1351,1040432681274720431),(1352,887268506998317097),(1353,121504558719036),(1354,9335178527112722571438),(1355,9076811516241478590614),(1356,846777897162416149),(1357,10847144917140509089798),(1358,968391031027835033),(1359,122604070346814),(1360,572025879736934494),(1361,9445881514501657313446),(1362,1022420481855627428),(1363,1148545463832297638),(1364,13221101576),(1365,1022418282630906004),(1366,1085494519158988966),(1368,62129655119889),(1369,8523224525002509566087),(1370,8191210148874247389329),(1371,1031424932129742981),(1372,9076874545743393079471),(1373,76473450268042321884119180),(1374,76473819184913246393303190),(1375,8523251547150365376687),(1376,8523251547150365401238),(1377,9408852906269715611798),(1379,572019282331623472),(1380,77380661420846272550281435),(1381,1884247),(1382,9076838540037728886919),(1383,9408668240540769550486),(1384,72846082459336082153635976),(1385,8117414159882596286597),(1386,76472675504764283819761758),(1387,1085469776657350801),(1388,81915294171144),(1389,1108016365787996389),(1390,1148557008704381135),(1391,131951059410985),(1392,77380661402831873436532908),(1393,77380661402821421431185430),(1394,10268876933),(1395,1130533264211607716),(1396,2751758343),(1397,77380661434359820077244597),(1399,463926290647785513),(1400,32989040254996),(1401,76473819401112418329657513),(1403,824258248953725061),(1404,77380144799411771899838671),(1405,9408924968811891458255),(1406,117112149426308),(1407,66498890031610683836121220),(1408,117107988676740),(1409,508929300297359377),(1410,454896551270432809),(1411,14905541203348301398060),(1412,4612194980714644938793),(1413,9445881522748665798743),(1414,465520164715451854924640624661),(1415,846777897163571333),(1417,563009333827960868),(1418,3136320334185749331972),(1419,62128917086216),(1420,508960089911697440),(1421,56826302738913760392159300),(1422,31131979875570177766735876),(1423,77077581330138582339649705),(1424,91820294275113),(1425,1139515171947372722),(1426,1787959290313760772),(1427,558479892791304238),(1428,22542136057876),(1429,4685981958111746252841),(1430,69825498669118),(1432,1139540462862303411),(1434,508967237811044429),(1435,1130538760897486998),(1436,68173345226776),(1437,141295700902000),(1438,563000534983155748),(1439,3173083187703512612868),(1440,140199880671404),(1441,9334881263145949929620),(1443,3394583758416468148230),(1444,37783101318059662709833774),(1445,14429888659),(1446,53198897996225465208152199),(1447,108312969494662),(1448,26391030702085),(1449,37480722248671019093557292),(1450,15089819488501457166344),(1451,9408974517205159870566),(1452,68725651497020),(1453,131407545245776),(1455,34088551653395),(1456,53332421550148),(1457,572010485097603104),(1458,69827377356839),(1459,1153061709319692478),(1460,9445881522747390746814),(1461,279805279438555332391464910852),(1463,25692551701197325070286852),(1464,4575211414528975290444),(1465,4575220423377497473100),(1466,1318928),(1467,1139548160517644476),(1468,26391030824985),(1469,990910679573217461),(1470,1139529467276443829),(1471,9445881522749269713084),(1472,8117540287063797440645),(1473,4169419068205819101221),(1474,69827176046639),(1475,69822679752751),(1476,454910296977645593),(1478,130299712094288),(1479,98531217821735767085752359),(1480,815249400700108948),(1481,8265141262350883684502),(1482,139104261497021),(1483,14646962519995230396420),(1484,8892375605650314944687),(1485,22542136057878),(1486,572019282331623504),(1487,563012082607079492),(1488,563003285440167968),(1489,572025879736918076),(1490,76473265944723366846775390),(1491,274751466596843564),(1492,4612172457768168833068),(1493,14967038078),(1494,4612194980717128228900),(1495,631424986754742959874925396121),(1496,77380661375799826956157078),(1497,567488191557648428),(1498,567488191758975020),(1499,62129789739056),(1500,563012082338537504),(1501,15302434957),(1502,68916889244808477129744544),(1503,572024229395554336),(1504,68725651243067),(1505,30224768984008543076139012),(1506,88255274414892394825711620),(1507,9408965508355497582782),(1508,69825296998447),(1509,91883048268161378104475664),(1510,6936791015617329299604),(1511,990910129817288885),(1512,68726255132717),(1513,382828510462550021),(1514,37480832969667857997201452),(1515,9261094287949012394078),(1516,4612140933121606918180),(1517,53330877554705),(1518,454917444675936324),(1519,118209782145156),(1520,68726255394893),(1521,167679415926828),(1522,4132331908230449299472),(1523,486444287844851717),(1524,314470621930798349222781698064),(1525,9445881518900375175340),(1526,3099287203109908037636),(1527,9408979023553701462238),(1528,1085497268072390852),(1530,9408947493957323702462),(1531,572024229395554366),(1532,167681563672652),(1533,9408979020803647135934),(1534,9445881505701805949078),(1535,1035888394213187625),(1536,59380540940324),(1537,463901000940683289),(1538,68726255427661),(1539,30239858483222),(1540,1148539965200310455),(1541,69826370846779),(1542,1148557009375387829),(1543,247725470584791078),(1544,387339256311463940),(1545,71335072983970160288530573),(1546,1153039710563565622),(1547,3763523143486863884292),(1548,454893802491289620),(1549,1148555359436914863),(1551,1135029716073300092),(1552,95117554851974),(1553,77380661380308928101482672),(1554,59380540940356),(1555,1108007568553975958),(1556,68725584339012),(1557,37480832969669508069965868),(1558,55531578957860),(1559,13745371906055),(1560,96114288681857373186736174),(1562,1139540462862303419),(1563,5172633493308612027649046307143830),(1564,116004651442244),(1565,122060287959063),(1567,7674638256168252850309),(1568,8412688192243149996164),(1569,1837521980522930254),(1572,8043753310768959438996),(1573,77380661402830224840515806),(1574,3136216737647807332357),(1575,1824027674583752780),(1576,1783495277937418316),(1577,122610177990860),(1578,14967038156),(1579,1148536114828992690),(1580,906210194089666827543604756526),(1581,563012082606932016),(1582,53332622385169),(1583,1130504673687797908),(1584,1108007568553951255),(1585,8560329703775374983318),(1586,6789217039383924580437),(1587,4612194980717128228932),(1588,1139543212245655733),(1589,68726725247067),(1590,1112516666678870180),(1591,633902378359595187678180262094),(1592,633902378470248625024578281678),(1593,8117490733720645304465),(1594,9445881522748665798861),(1595,8892267488468502978700),(1596,11678351515),(1597,959367887847833774),(1598,6493974569610130817159),(1600,6510207008),(1601,47830903496711),(1602,68726255534157),(1604,463901001544548359),(1605,2089231806845254059076751080964100),(1606,936845489315389576),(1607,92918531629193),(1608,37782363340203724858834988),(1609,140202431152343),(1610,88255311515560969450618884),(1611,454914145603756037),(1612,5172623582532897679568312717508646),(1614,563012083211083824),(1616,9445872513900143747292),(1617,563012082606972988),(1618,9076843046387410083975),(1619,8892375604549394137252),(1621,130298906689604),(1622,62128917299232),(1623,9335043388883304874129),(1624,495452590638030895),(1625,7969822190145161560199),(1626,3726688205987186515988),(1627,7674638263316085088392),(1628,990912328840544404),(1629,8892375604550803300525),(1630,6936804533558808641621),(1631,62128917299292),(1632,1085497268072390820),(1633,6789122479188201316485),(1634,1108004270019092630),(1635,567488191758958631),(1636,38083487882363923601915926),(1638,572019281391935567),(1639,37480832969667857997201445),(1640,1842020078028251140),(1641,28413077566733106960080900),(1642,161084493905996),(1643,1013430876867567764),(1644,62126970576913),(1645,9445872506202488479932),(1646,1031425481885761669),(1647,972895731307700359),(1648,55531511914516),(1649,2555799030065094259274660068925462),(1650,990910679573217413),(1651,139102516609205),(1652,549493036112338997),(1653,1040432131183337622),(1654,77380144799410672119685280),(1655,8302034753247350751377),(1656,8301967182757513920662),(1657,8449455562006065258644),(1658,9445881521099398504670),(1659,441397847553171511),(1660,9445881516150522241214),(1661,9408947490108965773478),(1662,140754468642997),(1663,1153061708514320574),(1666,990912325283381388),(1667,972894631594926228),(1668,8302007727800557535380),(1669,122060287959175),(1670,1108007568553951367),(1671,9335137996365948010660),(1672,1153045214564942040),(1673,1139543212782297220),(1674,17593863946257),(1675,508960090515251217),(1677,139102651064473),(1678,1153060607593439420),(1679,1130538761300148439),(1680,572025879736934462),(1681,76775681952659250477670574),(1682,436871705521192977),(1683,77380661308244735987212496),(1684,990910679572709523),(1685,77380144857966262831538351),(1686,138554573168781),(1687,255033179546521786635035754500),(1688,8302025743848535875744),(1689,1013428677710069908),(1690,508967237542346769),(1691,1135039063399170237),(1692,8892253978219376681096),(1694,2597141),(1695,1062977070777794597),(1696,7969961801733610045576),(1697,30225285519868054475153412),(1698,990910129817165977),(1699,9076798003793396162710),(1700,1108005919353659542),(1703,1148533915738488982),(1705,7932955736241568268438),(1706,1148557009375502556),(1709,7859141737249454194841),(1710,1139548160517439581),(1711,828762948898160788),(1712,463926291520200745),(1713,37480722248671019093499948),(1714,67103352950413652806238343),(1715,1031424932129874068),(1716,423386197419933718),(1717,1148550408278778001),(1718,84122639941766),(1719,77380587593334832286630057),(1720,990879888884990013),(1721,8523251547150365376678),(1722,1148548762434330850),(1723,1837528577726980174),(1724,1148550411701772454),(1725,38386715538020300621275180),(1727,127008962437289),(1728,1139540462862188716),(1729,1842018980395655174),(1730,563003285440069692),(1731,959366236768223379),(1732,722987209224346665920328048644),(1733,423386197889835033),(1734,69826371084375),(1735,9445872513898734149806),(1736,2535603286540910613948541442342918),(1737,855784545857093785),(1738,563017029805056045),(1739,72846340961463739788607638),(1740,141304223744096),(1741,1013431976378949785),(1742,8449626711987856973988),(1743,16617114660564635238629881849370001412),(1744,563000534513369133),(1745,30239925387271),(1746,47832447205383),(1747,558479892791279653),(1748,689133214815928372),(1749,563012082607030308),(1750,828762948495523990),(1751,558480992504234021),(1752,950360688592978068),(1753,9335097462319832539309),(1754,1148557009375518910),(1755,1139548160517701693),(1756,121502545199184),(1757,27204004159657838140555282),(1759,1130538761300140182),(1760,77078097870495646521737366),(1761,572025879535558743),(1762,959366236499771539),(1763,53331481886728),(1765,131957302001805),(1766,53330877685777),(1768,1130524467044843668),(1771,7674633757517434527889),(1772,279805278626961644643747430406),(1776,8117526762517664243845),(1777,116561924366501),(1779,1139534415213011092),(1780,628949711360424914528851345563),(1781,508960090381033489),(1782,15101255833),(1783,14429642806),(1784,72544293960510362747142292),(1785,633901773527669423098173849748),(1788,454892702778163205),(1789,463893304023654407),(1790,9408979023553500029150),(1792,140754468692149),(1793,1153060606586691772),(1794,121510263562405),(1796,33539064520742),(1797,56628540219439),(1798,391843405828882440),(1799,3320805788220366635047),(1800,3320805789321354428420),(1801,54432000286740),(1802,1153060609002799278),(1803,815242802086527030),(1805,62129185644621),(1806,140202431144086),(1807,999903581149773966),(1808,30239120080915),(1809,47832447107091),(1810,563017029335531597),(1812,1918569481602930360324),(1814,5132046388157991857516951312457900),(1815,65289927187903518518485139),(1816,423386197419933721),(1818,9224371956933029675195),(1819,9445818463007429484711),(1820,563003286044188752),(1821,139104060399804),(1822,1139548160517742780),(1823,1148541614467727510),(1824,9445818456959444689056),(1825,53332421533776),(1826,62127776063527),(1827,1139534415213011140),(1828,307043285955912527111399260236),(1829,8302034716959037333646),(1830,572017629976780822),(1831,38386900045993434027507756),(1832,382838957635182617),(1833,123709689569425),(1837,53332622811168),(1838,309514329703929954547395837996),(1839,30829305680793252013326340),(1840,127558851878951),(1842,16980353230),(1843,495452587550883862),(1844,495452587550908438),(1845,572013781216305199),(1846,454892702778335252),(1848,1153060608667254963),(1849,1067474069577007252),(1850,9076622342514455814294),(1851,3542193746401240399948),(1852,247606143699950350403966746630),(1853,572024230469533775),(1854,16980090927),(1855,8191178622027588354190),(1857,7969822202790015082632),(1858,1153060609606852813),(1859,1918569482702643314692),(1860,1783478785128718412),(1863,8117526774614708363397),(1864,1108016365720846375),(1865,391847256133115929),(1866,563003285440184340),(1867,572025878663061566),(1868,1148550411634647206),(1869,454892702644117512),(1870,391843406902665236),(1871,74356870835014338048475289),(1872,463904850171043881),(1873,463901001410486280),(1875,382835107062530056),(1876,108308070047764),(1877,34156250045217882449068076),(1878,14905532195049400811564),(1879,216195324652494865),(1881,9445881521099197178046),(1883,549493036447842323),(1884,14647264289761727758386),(1885,270245118056177705),(1886,6789163015433339715717),(1888,27808430148951558582222852),(1889,9445746397715535364256),(1890,70126220505421030774784055),(1891,99515802730630),(1892,1139534415213011077),(1893,67103352950426848959185046),(1894,17593863929873),(1895,3394583752918373408805),(1896,9076653869361651949734),(1897,38083487882362272186679300),(1898,10773132750418941878293),(1899,55531914371117),(1900,31131795439656287464644612),(1901,179771359150084),(1902,463926292661051433),(1903,1130507972356915350),(1904,68726725238869),(1905,508967235126427693),(1906,8191178622027588354193),(1907,38085258954455229361668140),(1908,999919526551486614),(1909,4612194981816908029993),(1910,69827377856572),(1912,2576175538225075449395465706487852),(1914,572010485164728400),(1915,572019281593335895),(1916,382843355748802585),(1917,238718270792957957),(1918,55531042127892),(1919,2089231806845364757556692634509333),(1920,563003286044237904),(1921,247715573369307155),(1922,222852783928994738480156295172),(1923,68723436593188),(1924,1787985132931104774),(1925,572024229798355023),(1926,454910295635566617),(1927,309515537338333352333466976260),(1928,68726255476821),(1929,25993897608793307228454916),(1930,65287897906426778783719557),(1931,454917444138770437),(1932,53331481591816),(1933,454917444944371744),(1934,14646962510098753290244),(1935,3542180229004751282192),(1937,562996686625349657),(1938,8191286718314249896081),(1939,549493036112338963),(1940,563017030879060045),(1941,572019280452378672),(1942,43985028849689),(1943,77379554490089513927573649),(1944,283753167957860360),(1945,143617668984422448746939432964),(1946,38387933077173461364097068),(1947,4686026980362446815276),(1948,70126220757660545743331415),(1949,68726725271643),(1951,68726724976693),(1952,1153060608667254845),(1953,9076653868811761819798),(1954,27203708975711765798461486),(1955,563012082741321813),(1956,508967236401504301),(1957,62129789599789),(1958,8560329707623531487365),(1959,436895898468458528),(1961,30829748429675369062522886),(1962,309519165997571786765207502926),(1963,29139474219027),(1964,563017031214809165),(1965,1013431976379195575),(1966,423386199231766535),(1968,62125561405457),(1969,1031445275444158597),(1970,1013428677709955220),(1971,139103053717710),(1975,67627347927078),(1976,572019281996005414),(1977,558479892791279660),(1979,68725986926624),(1980,508950742586228783),(1981,14647106637931078631428),(1982,56631426015279),(1983,212944427136656475319624056836),(1984,50583239294981),(1985,508950742452011053),(1986,14647097629632178044934),(1987,391835709247488007),(1988,1040433780786299047),(1989,62128782958640),(1990,8301967182756507205777),(1991,689131017068421252),(1992,2292164841303107079818803161399302),(1993,38085775490320789081276492),(1994,37936372719621),(1995,14499388562457818710020),(1996,9408979023552627589310),(1997,727939572700690847966047551493),(1998,9335083949870810767524),(1999,62127776047141),(2000,441403896880578610),(2001,69827377741903),(2002,69827377684559),(2004,1736791),(2005,901257829469579458237841375273),(2006,1148550411634614455),(2009,68725584339004),(2011,123616428434603792144596998),(2015,69825297096763),(2017,4685896367724969664520),(2019,224306412576844),(2022,1148557009979449525),(2024,22542404354055),(2029,37480242588286357860892692),(2030,1819484489450373164),(2035,1783494178157273166),(2038,441397847553171506),(2039,37935902933028),(2040,3763586205431351590988),(2043,7584186447),(2044,450414394603135052),(2045,1139536064882180192),(2046,15089684372816524361732),(2050,1837538475210555468),(2051,1837538473264382014),(2052,490917101146767368),(2056,77380586962747861326274601),(2057,69825297080375),(2058,9335083949869669654692),(2059,16980353120),(2061,747680011247485063),(2067,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a400c801b1f21 0x124427383fd1b52 0xf0420a84b516e2 0x13f41f483e1162e) (w 0xf9c444845d0af2 0x41c1f784c1022e 0x1b2c00f81510de6 0xff46e2835889cf)) (q (w 0x6fa1fec1170656 0x2972334c81f0ee6 0xe741ca89ad045e 0x19a443685f10dde) (w 0x1440b483fd10de 0x222408b85a109ce 0xf9c26083e107d2 0x1af427e810707de))) (q (q (w 0x1c8c2bc86350de6 0x1b2c064865108ba 0xf42d2856f0586 0x215c0a881270376) (w 0x232c60d8aca8193 0x18d44178531020e 0x2cec44786510d7a 0x32429b853f0aea)) (q (w 0x15bc16186cb10ae 0x21ba064c127007a 0x22546d9839b1c5a 0x22242f185a100da) (w 0x2cec445860707ce 0x49e29888410d96 0x8f41f3811311e5 0x215c4208531024e)))) (q (q (q (w 0x15bc16184b90192 0x1a642e2403d807a 0x49e04f8e1e8193 0x285211ec46b0815) (w 0xd4c4da42c38412 0x2bc40f38952872b 0x21521f7c2eb1246 0xbac00f86ed0706)) (q (w 0x21640a885310d7a 0x223c38b82eb1b4a 0xff415a888e87fb 0xad438b888e856b) (w 0x41c6eb8cae856b 0x117c27e81c5105e 0x15f4225857b007a 0x274052847687fb))) (q (q (w 0x18ec30682c50cf2 0x38546b782db044a 0x179c76283a10a62 0xf9c01e856f1112) (w 0x67439f8c2088ef 0x8ac11289ad0fea 0x26b45d244e78a62 0x11e430f86650c76)) (q (w 0x179c298810709ce 0xf41f3888908ee 0xad61fe81bb056a 0x2b2a23bcce710bd) (w 0xf4447886f0066 0x6ac5654033856a 0xad401e803310de 0xe0c35e80c48067))))) (q (q (q (q (w 0x1b2c1f78313111e 0x1d2a062c2eb110e 0xc6c42f4095812a 0xfa404a80c51286) (w 0x54411c801f020e 0x15e427e88590376 0xcc1fe888b08ba 0x25940064033807a)) (q (w 0x41c17a81371d7a 0xcc11c891b10de 0xce1fe81bb007a 0x16842f2831f163d) (w 0x254c444817b111e 0xe0c14083e7032e 0x14c40838af11246 0xbac6d2888b012a))) (q (q (w 0x21640a8801f0d96 0xcc1fe82b50376 0x33cc42f4095807a 0x7c04a88611502) (w 0x21ba04ac03d0066 0xcc1f380c59212 0x222a019c03d012a 0x48c7bd4095995a)) (q (w 0xad660d88888357 0x166478d89ad0b3a 0x221c00f86cb16e2 0x222c22e857f0d7a) (w 0x2c2a17ac107038a 0xcc29f888f0e2e 0x14fc29b888f05ea 0xbd601985390a7a)))) (q (q (q (w 0x8242d085e5154d 0x12fc1f383391112 0xbac29f888f0637 0xfbe17a8033007a) (w 0xf6c00688ff06d1 0x11ec3ec8b430dce 0x217c44781f9021a 0xfbc1b4c2391286)) (q (w 0xcc29b853f05ea 0x28ec56542f5807a 0x8e443783bb1b26 0xcc29f803d111e) (w 0xff638b898087df 0xff217ac2f507dd 0xff635e80330a6e 0x1e0c30f8b350f4d))) (q (q (w 0xa941d0821d0e2a 0x12fc1f48339066e 0xf9c44486a10a6e 0x14e429e82391116) (w 0xbd42ba803d0d7a 0x221c1fe82eb0066 0xf9c15a8b4285eb 0x8e44a1885f021a)) (q (w 0xcc17a86bd0a6e 0xc6c01e42b5807a 0xda417582b50066 0x14fc29b803d056a) (w 0xcc29f888f0066 0xad634985e08067 0x1ffa019c03307dd 0x1cda17ac033060e)))))) (q (q (q (q (q (w 0x371a18dc0e901c6 0x1e0c70687a70032 0xf8472f821d00c2 0x12da1b4c04507ce) (w 0x44c2988b7d0956 0x14c45bb845109ba 0x12e417a8a8110be 0x1af4019803d0ade)) (q (w 0xfbe29f888e85eb 0xda21fec0331081 0x216426082a5090a 0xf411c8d8b1ad2) (w 0xbd41f783fd0242 0xf9c01988f285eb 0x14c408988ca8067 0x25b417a886e86d3))) (q (q (w 0x33f2019c03d0066 0xcc442403d8e3a 0xfbe0e7859485eb 0xd3a1fec48f1401) (w 0x1241a7447b828e 0x139e13d8ac68957 0x7242cc86951779 0x16661ae8ce68a7b)) (q (w 0xbd4565803302dd 0xcc01e82f48067 0x5be119847a807b 0xbd41cd85230a79) (w 0x3b4201ec03d0066 0x11ee11483510d52 0xf601981130079 0xc9a29ec0c30e95)))) (q (q (q (w 0x1bba334c6ef0b7a 0x2b344ce874d0b7a 0xf541ed800d0816 0x1a5434e8491091e) (w 0x43448285870d1e 0x148c2d086cb09ae 0xcc2cc8587860e 0xcac565803d05ea)) (q (w 0x16f667e80328b33 0x34336c3db0b89 0x33ac54781470632 0x1b9436f899d1466) (w 0x2b2c354803d0b42 0x94c675467985f2 0x20bc0ea83690e7e 0xc9c0ec82011606))) (q (q (w 0x21bc44582f90cf2 0x21042de871d10ae 0xbd401985870a46 0x44c2cc8acb007a) (w 0x80433643698066 0x238415b82608b0f 0x344f48277194a 0xade34882fd05f6)) (q (w 0x44c1ab839b0cd1 0xc7c7a68af3056e 0x16840fc8f9d0a46 0xbd41b480330bca) (w 0x232a019cacb007a 0x36fc387403d81ea 0x319a15bc6a501eb 0x13cc29a42f5878e))))) (q (q (q (q (w 0xd5e1e385b2863f 0x25d21b4c69d18ad 0x141c36c44c38986 0x123426884c489e7) (w 0x166631c8ada8a6b 0x137a2dec47d099d 0x26442524669891a 0x19e6074872c8cdb)) (q (w 0x1802372c20b1e65 0x1b945cb46e7882e 0x1d4617580e301d2 0x34423ecc71918e1) (w 0xcc44145178a2e 0x31840af47f59102 0x1841758f128fff 0x56c0b08313006e))) (q (q (w 0x289414f824890ab 0x3092430c1e300d6 0x9c049487b878e 0x1782049c199032e) (w 0x17820ccc5a11f12 0x1a8c6fe48eb8d32 0x23f62ab859291e7 0x2cda28bc54d0a2d)) (q (w 0x189c38049098d16 0x14741fe49538a82 0x11d42208d7487fb 0x190c6ba441d883a) (w 0x25604a888492cb 0x52c6a9824d0691 0x3e62126c6ab067a 0x1c8a4b6c6a30aaa)))) (q (q (q (w 0x260637886ef0d7a 0x237a4c8c3871d75 0x17c436e477b8ef6 0x26e6280840291bf) (w 0x129401b80151629 0x27560ad81610952 0x37a4f4c11319ad 0x27ae24a8301028a)) (q (w 0x2836439801f10e1 0x1fd450ac01f1105 0x294623086349467 0x18163cb88110c09) (w 0x2d2222dc45b1669 0x224a533c6b30d62 0x3302547c01f0066 0x242c2a34aaf8c0e))) (q (q (w 0x23ce2aa88f29217 0x16b425b84fd0db9 0x18442e24ac58782 0x1bbc3088df095b7) (w 0x3dfa228c53308a2 0x2bb617580e701de 0x3702579c4391289 0x111e0db86a3088e)) (q (w 0x129257ac0e71f09 0x2aa41c74b0b8906 0xb52554c0e102b2 0xe8c6054b1197c6) (w 0x2cbe0768802963f 0x2cce1e185f911a1 0xc4a59ac50118d5 0x27d2368c6810da2))))))) (q (q (q (q (q (q (w 0x155454b49f58a0e 0x2cde20f8592952f 0x2e7a5a1c5150b25 0x2d161e38efd0d06) (w 0x3d724f4c52513d1 0x143439984850a86 0x1fbc07480ed01c6 0x3bf41878a8296bb)) (q (w 0x2db65cf8ca30d06 0x25c42d74b7d878e 0x35c436b497189fa 0x3b925c5c5f11a5a) (w 0x15a42674b978296 0x2cce2858b3297c7 0x2fce07280eb0e65 0x17742eb82bd0c99))) (q (q (w 0x30763578a1e857b 0x64a610c06b1d4d 0x3845424c338112 0xe1c0f38946950b) (w 0xa3c5374947948a 0x17ba147ce730b8a 0x29be2f085d70452 0x30f622e85390af1)) (q (w 0x35d2622c4d71ec9 0x33d431b85e70d26 0x178c69b4c478e36 0x8042c38bcd0b86) (w 0x2f362d08d6707b6 0x315e6c3849106fd 0x1caa635c10d0645 0x28ac5824c7181c6)))) (q (q (q (w 0x1a5c36f83229457 0x245e48b84a28dbf 0xb263fc3e10fa5 0x110c05a402d8062) (w 0x11142624443817e 0x131a643c6a70bae 0x1040af4c9b888a 0x38c33c4c9f80b2)) (q (w 0x14dc03587fe8cf3 0x14bc28e840a994b 0x297e3538a5e9953 0x1ca2657c52119d9) (w 0xe84478472980b2 0x335e2d088269997 0x3a4673c3850dc9 0x248c4d0899101c6))) (q (q (w 0x4ba676c2eb0672 0xdd40ce412f838a 0x332419b4375832a 0x2144083889c99e7) (w 0x1fb622787ec99fb 0x1b8a680c54d1a8d 0x14742584d038ac2 0x31160838c449a23)) (q (w 0x346613e827b062d 0x5cc258802515f9 0x74c2928c451966 0x308e38d8c2295fb) (w 0x31da684c3d51a11 0x6243274c7788e2 0x5240a1800c8c9f 0x25226a5c4c71a77))))) (q (q (q (q (w 0x9ec6004d4d88ce 0x1b926a8c5f7158e 0xb4c7574d5785e2 0xe8c1d28ba69ab3) (w 0x35be2ff8d7a9acf 0x198a6b8c45d0cb5 0xdfc6f44d7d85a2 0x364e0bd81929b17)) (q (w 0x166206fc30301bd 0x18245f843038d4e 0x12ba6d4c6e30b33 0x1aac2674dbd8a5e) (w 0x1643964dbf8296 0x1e0c54d4dc580c2 0x1cac6e3c339066e 0x373e1f182409b93))) (q (q (w 0x374e22088e511b5 0x32226eac59d173d 0x19943764c898086 0xbfc1264dd78dde) (w 0x1702126ca5505c2 0x45c50c4a559642 0x1f662aa87d89433 0x2fba590c2f106e1)) (q (w 0x18f42b28bef8d46 0xf2400b84a69bb7 0xf0c5084ddd83de 0xc0e2f183029423) (w 0x1bea144c2890dfd 0x2da6efc5410876 0xec1f84de580de 0x71c5cb4de987f6)))) (q (q (q (w 0x15042268578972f 0x1b5406089209be3 0x1abc46688fb06c6 0x37d60758ec08183) (w 0x1aac18081450695 0x243e083890e9bef 0x16d2580c1111601 0x3efc1d34dfd8502)) (q (w 0x1abc37f8921055a 0x27fa6ffc7d30f7a 0x2c943eb49ff8a3a 0x341628e8d049c0f) (w 0x2ea68ac1bd1a29 0x1b0c6374e15812e 0x38661ed838e98df 0x265263ac71718e9))) (q (q (w 0x1af43878d8f0582 0x193270fc7171b1f 0x10a41ee4e278582 0x3a46384e2b8056) (w 0xdcc145829298e3 0x3a400989228517 0x304c21742939446 0x304e0a584c69447)) (q (w 0x38b644d801f114d 0xbe419183410e71 0x38ce160834e8e73 0xbe41b9833f0645) (w 0x2b0418c885a86e7 0x1a5400585a101ba 0x36606c84950922 0x35406c837319ad)))))) (q (q (q (q (q (w 0x2b0418e8a8681ab 0x335c39c810101a2 0x1a7c1bf837706f6 0xbe42d086a901aa) (w 0xa5c07e832681a3 0x8bc13b81ff0b82 0x209c06882f90b42 0xa5c19340d18b42)) (q (w 0x209a06ac1ff0b82 0x342d080d98466 0x7c44940dd81a2 0x227218ec8831b86) (w 0xc741b9c8a9003e 0x1ce61178826863b 0x8045438327133a 0x209e17c85a101ba))) (q (q (w 0x175a18ec31d111a 0xf7242dc5a10d52 0x186c4cd85c10402 0x274434f8497080e) (w 0x34417c85a10d52 0x125e42d8637104e 0x16840ff8a8701a9 0x13c42c74ac185f2)) (q (w 0x199c34f840b09ea 0x186c1bb86390cca 0xf64193831d09b6 0x8042e185c1150e) (w 0x9dc24b80dd156e 0x187c17c85a10d52 0x1ce4560882710b6 0x80400640dd8b42)))) (q (q (q (w 0x3224bc233063b 0x8cc24b84db943a 0x3742d080d10bba 0x80426d40dd8d52) (w 0x16840688497801a 0xe4c31c861a89b7 0xf6419385c10816 0x1684006802f169e)) (q (w 0x13c418e85c289e3 0x8bc5608277131e 0xbe435485dd0bae 0x37406c84db01a2) (w 0x124c4e240d18b42 0x102c1ec8ada81bb 0x7fc5c844db8402 0x13d607e8ec689e3))) (q (q (w 0x37dc0064667864e 0x5f42a88e4a8e73 0x216e50a8880904f 0x12d429685690d91) (w 0x314c27c848d07aa 0x361c62b84cf09f2 0xbe4246869f028a 0x34da4e2c6a90b42)) (q (w 0x161c19386e10856 0x389a215ce190402 0x17846a984450e0a 0x1aa40a68233099e) (w 0x10ae08a842a8dc3 0x10ac00681011389 0x1aa4246869f0dc2 0x3442f182f90b42))))) (q (q (q (q (w 0x7fc1cc83268857 0x6641178e328dc3 0x1c1617c86a904ee 0x40417c8c5709e2) (w 0x6624e2c5a10d52 0x2b061bb82771572 0x29724e2c1411389 0xbe42784adb8d8a)) (q (w 0x101c5e6825289e3 0x1a7c4e287050d92 0x101e35485a105f2 0xd3c129c20104a5) (w 0x101c1bb837b064e 0xbe434f89c515b6 0xc9a1bdc6a90b42 0x8cc0cc8377063a))) (q (q (w 0x344278837b0baa 0x168417c869f138a 0x12d218ec3530d52 0x191c371840b0a5a) (w 0x1b04370819904ee 0xbe434f831d0d7e 0xc8a18ec6a90b42 0x1a7c18e8a071582)) (q (w 0xc7617c85a10d52 0x13740d081c91d85 0x34b42978421096e 0x102a0d0c71f1a6e) (w 0xc642e281a11f3a 0xc9a0d0c48f0dc6 0x191c1a981a104a6 0x1c1413b86451572)))) (q (q (q (w 0xbe42d086a90332 0x271421580d10bc6 0x1aa40b74199863a 0x6860ff8d9c82df) (w 0x94e32683b302dd 0xbe435482330bc2 0x9d420280d10bc6 0x16841ea81a10332)) (q (w 0x8041c88326863b 0xbe40cc831d001a 0x16841ea81a1138a 0xbe413a8252863b) (w 0x94c0a3870484a7 0x45400682330bc2 0x3442f186a9063a 0xf540d08405138a))) (q (q (w 0x2a2c20542538b42 0x24a444786430e0e 0xe8430f8a33111a 0x8cc2f0825305f2) (w 0x5bc21585a10d52 0x4ec559427585f2 0x184c1c981988277 0x8042c38bcd064e)) (q (w 0x9d40068115156e 0x271417c85a104a6 0x3442f1888a8333 0x13e471f86c884a7) (w 0x27ac34f84df06fe 0x3213ac49514c6 0xbe455b83530276 0xe441cb87048277)))))))) (q (q (q (q (q (q (q (w 0x5141ca8274863b 0x66417c85a10d52 0x4ee07c813a84eb 0x220400f814b1105) (w 0xd846ec437b8332 0x7fc0068705006a 0x172419581d90402 0x220c17c8275064e)) (q (w 0x1ac0cc8881003e 0x3442f28857063a 0x385a129c25306f6 0xd3c30f83a11252) (w 0xbe4354832b0bc2 0x9d411984f484eb 0xdec44685a104a6 0xd4c09d89b484a7))) (q (q (w 0xdec12988410277 0x1aa409d42538d52 0x380c0d0413b86f6 0x154c382840b0732) (w 0x133c26f86c10b06 0x37424a8a630d3e 0x6641bd813b1466 0x1aa42d082f904a6)) (q (w 0x1784713834e8343 0x37426d800d0466 0x3442f1837b1466 0x1aa42d082f904a6) (w 0x7fc80a42758342 0x1bac2c486ee863b 0xdfc309833c86ff 0x1754323834f133a)))) (q (q (q (w 0x1aa4267869505f2 0x28cc13a8553098e 0xe4e068825306f6 0xe564158adf048d) (w 0x2e604f84690171 0x8405c839510ad 0x184c19382e7004e 0x2674006837f0402)) (q (w 0x1784104822f0466 0x133c26386950726 0xdec09d8a330aa6 0x94c06885e30bca) (w 0x68435485a105f2 0x804333402184ea 0x8bc119899d001a 0x8426f8c9b0bc2))) (q (q (w 0xdec09d8a3304ea 0x168417c82530332 0xd3a010c1a10d52 0x3411985e10e12) (w 0x28cc06e856509b6 0x168417c825306f6 0x9e01081a10d52 0x9c2638fcd09bd)) (q (w 0x4ec51980210d7a 0x860cc825306f6 0x36f2013c6e30b7d 0x1aa467d40b98d3a) (w 0xf1c4d940d18466 0x4ee17f895881bb 0x2aba058c3630161 0x6663038bf11c0a))))) (q (q (q (q (w 0xc8a09ac1350611 0x34e194820101a6 0x22144458c4710ad 0x8ce3518a968343) (w 0x396c2bd8e5d0af9 0xcdc54d833884a7 0x2fcc2418efc84eb 0x1843ba877d0e4e)) (q (w 0x1c646c742e780b2 0x120425343098a56 0x1f2c3e887a704aa 0xdfe6fa84a886f7) (w 0x24821c9cd011ca5 0x101e4668405855a 0x3d6a215c17b0369 0x74450544f18aae))) (q (q (w 0x14b60e78f8c89f3 0x243a2c1c5651ba5 0x123c4ff458789ae 0x111e2b584468bab) (w 0x3b92323c69315b5 0x1af4228464d838e 0x199e1e3891688a3 0x29ba35fc0e31ead)) (q (w 0xbc4f146c98d52 0x1c1611c8a50805f 0x1c1e38d86c31591 0x1a4c4e882b10bb1) (w 0xb0c2ec42b18d42 0x1a22161c6a10e22 0x150c144482b9fe2 0x243e802881f0806)))) (q (q (q (w 0xe1c77682831341 0x2d2428689c0922f 0x1b624acc7a30fd2 0x3d3a4d9c6b109c6) (w 0x95478149c588aa 0x2d5403080590e6e 0x14ac1cd819c93c7 0x27ae60782428737)) (q (w 0x27fe1b28363066d 0x282e35185550989 0x34a2528c71d19b5 0x1a9c2eb40ff81fe) (w 0x29ea537c5e30b42 0x225a545c557166e 0x21e254bc01f0066 0x181432d4a9b8d56))) (q (q (w 0x2ae60d3890a9567 0x2b0623485530b21 0x3e8a54bca971145 0x10d44904ac98872) (w 0x26b45bb4437886e 0x2cde0e28ee895b7 0x15445a14b4f8ac6 0x164c20f85969687)) (q (w 0x2d560768efc8b27 0x13ea1bdc37b07e1 0x20e227dc17d0a32 0x17444924519837a) (w 0x2e46090853f124b 0x2f3636185630e1d 0x303e2f1823108f1 0x311e24785151209)))))) (q (q (q (q (q (w 0x4d2629c43916e5 0x2d1c25441358396 0x261617c8984968f 0x135409984951585) (w 0x3bf420c8b1498af 0x119264dc3c70952 0x24e2232c5030a16 0x120c2018d7b0ebe)) (q (w 0x58266dc6870902 0x18721c5c15b0716 0x3bb214cc299085a 0x101a216c5ff1dae) (w 0x15a4385461d8a7e 0xf145f083fa99f7 0x34061eb84b697c3 0x1e5256bc2e315ad))) (q (q (w 0x320c39b4d2997e6 0x270405886d89907 0x23841a740b18d5e 0x23860448a2c869f) (w 0x1aa43648709099d 0x1f4421983f08d93 0x1c260aa825507f6 0x1e8a013c615004d)) (q (w 0x1856770865b089e 0x1c9215bc14b056d 0x38ac14d4a2d8d7a 0x36760818f149b0f) (w 0x14242bc84130da9 0x11541e18f2c9b7b 0x11f463083389ba7 0x291c58b4dd98d0e)))) (q (q (q (w 0x1adc1d18b209beb 0x35f62fd8d7c9643 0x2e446b44e039af6 0x35a602182409723) (w 0x3bf2702c53b1691 0x1841fd4e278b7a 0x30be08e8c2e9c67 0x31ba677c52519dd)) (q (w 0x9fc58844098812 0x10fa588c65b0cc2 0x2ac0ad443f8242 0x20244644c6f82ba) (w 0x82c4f548c9956e 0x29e62ac8a7893d7 0x277a49ac5591269 0x156420549df882a))) (q (q (w 0x5541224ab78a9e 0x395635a82889c97 0x32ee2d085e31975 0x395e35086c30e1d) (w 0xd624bcc71d12f1 0x39660b5816d00f6 0x28f26d2cda50ef5 0x277c4a2451d8a3a)) (q (w 0x234c6668d7a947b 0x38e622e8e38999b 0xb526d4cda90815 0xbcc6ab4e5d8f32) (w 0xbe41a98d5a9aaf 0x10262af84089ab7 0x3142731c6e70951 0x348c3394e6f964a))))) (q (q (q (q (w 0x237472589229a47 0x293c1d18119023a 0x13ea725c2131356 0x382c15744fb8aa2) (w 0xe94153862d0432 0x39ce1498b248aa3 0x2f02157cb87055d 0x78c6764bc1870a)) (q (w 0x27fc1528da699db 0x28aa740c339066e 0x2a4425b4a2b89fa 0x1c52548c4fd0da6) (w 0xa9469742b5856a 0x34be17588f10672 0x351e351855f1a8d 0x1292745c2ef1d6d))) (q (q (w 0x3a9c44e4e8d9922 0x3b43974ea590a2 0x17c41e08d3e9d5f 0x228c00f88969a7f) (w 0x3ad679f89449d63 0xe1c7768283062d 0x3aee547889e9d6f 0x3c1275ec5091de1)) (q (w 0x38c73c4ebf81d2 0x110423a4e798626 0x1b0c013840a9d83 0x158c774402793a2) (w 0xf661ec840a9d87 0x1cfe6f0873f0019 0x320e07480e31905 0x26c435c89dd094d)))) (q (q (q (w 0x2a4235cc87713ba 0x78c589880501c2 0x108e2118ec0900b 0x26c64438b2f1101) (w 0xe2a429ca2b10a5 0x140422684031906 0xe2e2bd857d1cb6 0x268a00ec01d10bd)) (q (w 0x26c442049a38be6 0x28ae64f804e9363 0x64a548c63908f1 0x404193431f863e) (w 0x36747c74b2f85fa 0x14e41554c8382d6 0x20f62f9883c8557 0x327e2058ca91a01))) (q (q (w 0x352a680c54901e5 0x291475a4d9d8ad2 0xcd40208aec9bc3 0x32576c2eb066e) (w 0x355c19d4e5b827a 0x396c2634eb5866e 0x339e1c38ce69cb7 0x4cc2634ec18622)) (q (w 0x1244754e5b9cb6 0x267e09c899e91d7 0x344258dcb1b10bd 0x2b144d14d11891e) (w 0x37924d1c5f311ee 0x8c452e4ac58396 0x2dce5b9857c9bcb 0x6d604e83bd0369))))))) (q (q (q (q (q (q (w 0x6d45a089f91865 0x2d02619c0fd02f2 0x64e0da81930112 0x27e41cb83911bc9) (w 0x4540168db09bcb 0x2c0c417402d9702 0x2e0635a890a9607 0x2d1454183831531)) (q (w 0x265254cc3c71946 0x3c024cac6430aca 0x189c5a44db18a72 0x2f4c12a8f1c9d8b) (w 0x31448094ec78102 0xbac76083389da3 0x3b961048d789d83 0x82c3c887511d39))) (q (q (w 0x3ba617581210672 0x1652103c7a3040d 0x26447744eef88de 0x1d443c84ee985d6) (w 0x1d46175899115e2 0x197433184111d55 0x3bc60e985968823 0x38d207fc52501fd)) (q (w 0x12ba71ac4930ac2 0x1ab44ec4ef38dc6 0x131a33bc70b0cee 0x301c7bc46698cd2) (w 0x41c269816c980f 0x2c3e587885e9e07 0x12ca782c56b1e49 0x3a40ae44b38d2a)))) (q (q (q (w 0x86c6944f1380c2 0x249c42f42198432 0x34a62d684a8924f 0x3c5621b85410af1) (w 0x3d642a283a512b1 0x36344908929163e 0x32d45044d8d8d5e 0x32d607686850d06)) (q (w 0x2f263148bc90cc1 0x15c43d388150511 0x34142054f1d889a 0x32a4042838f07ae) (w 0x1acc7454f21838e 0x27a64f4885e9d17 0x25e2089c11310bd 0x34ac386497988da))) (q (q (w 0x15a45f5470d8c7e 0x416082885e97d7 0x2f3217ec2fd10bd 0x2e143304d2b8776) (w 0x2e8c73c4f258c52 0x1abc522838505da 0x2b1e1418ac69e67 0xfea79ec45d1af9)) (q (w 0x217a7a6c9df08ae 0x7f442f4397872e 0x7c60f8885e83fb 0x217a190c32110bd) (w 0xd3442f4325864a 0xc8e191885e869b 0x217a086c10d10bd 0xca442f4327864e))))) (q (q (q (q (w 0x43e087885e8653 0x217a07ec0fd10bd 0x40442f40f981f2 0x426084885e8203) (w 0x217a08ac11510bd 0xd4442f41f783ee 0xd4e1a9885e86a3 0x217a17cc2f910bd)) (q (w 0xe4442f42fb85f6 0x7e60fc885e8723 0x217a0ffc1ff10bd 0xc1c1af42018402) (w 0xd6e183835a86bf 0x80a1acc30706b1 0xc1c1cf4203860e 0xc6618c885e873f))) (q (q (w 0x217a1ccc39910bd 0x279c42f495592aa 0x26d64da885e93cf 0x36a4fcc9f910bd) (w 0x2a7442f40db860e 0x281e503885e953b 0x217a4cec99d10bd 0xae442f4acf959e)) (q (w 0x2a96552885e8573 0x217a555caab10bd 0x2bdc42f4b4b9696 0x2c36586885e95ef) (w 0x217a57fcaff10bd 0x2f3c42f4c0d981a 0x2ef65de885e979f 0x217a2edc5db10bd)))) (q (q (q (w 0x31ec42f473d8e7a 0x27be4f7885e98f7 0x217a482c90510bd 0x357c42f4cdd99ba) (w 0x35166a2885e9abf 0x217a6b5cd6b10bd 0x380442f4c6998d2 0x38be717885e9c03)) (q (w 0x217a747ce8f10bd 0x319442f4e759cea 0x3d0e7a1885e98cb 0x217a55ecabd10bd) (w 0xdbc42f4e179c2e 0x26f618389bc86df 0x217a32bc65710bd 0xbdc42f491f923e))) (q (q (w 0x32e065885e85ef 0x21325a0cb4110bd 0xb3c42f484d860e 0x24c6498885e859f) (w 0x217a467c8cf10bd 0x2bac42f46bb8d76 0x36ce6d9885e95d7 0x1b223dc47b10bd)) (q (w 0x31ac42f406d860e 0xdd6183837498d7 0x217a36fc6df10bd 0x136c42f4497892e) (w 0x35606a885e89b7 0x217a511c3071445 0x13d442f46e18dc2 0x34e069885e89eb)))))) (q (q (q (q (q (w 0x217a18ec31d10bd 0x311c42f40218042 0xe6e1cd885e988f 0x217a4c2c98510bd) (w 0x232442f4c5f98be 0x356e6ad885e9193 0x217a72cc3071cb1 0x32ec42f4b2f965e)) (q (w 0xc1e18386b89977 0x217a35cccbd10bd 0x64c42f4c339866 0x32f66f2885e8327) (w 0x217a016c02d10bd 0x2dec42f4a999532 0x129c3438a0890bf 0x2fa00ac0150026))) (q (q (w 0x13546494b7b88e2 0x233421e890a9bcb 0x5727a7c6af0dfa 0x1d6c0944f51964a) (w 0x3bc62683168253 0x313622786608eb7 0x91a382c6510e09 0x76c18b4f579d22)) (q (w 0x23761d188dc9eb7 0x3d1277dc0e91df5 0x197479d8363170a 0x24844948eed1cf6) (w 0x1c427a2c6af1eb2 0x28b63508715145a 0x1a4c34c823508f1 0x15944b2864312ce)))) (q (q (q (w 0x1b1417d869e846b 0x27e452d8b408acb 0xbec1c883268d3f 0x13442468ef292cf) (w 0x3bce55585c294b7 0x309a57ec4d715f9 0x6d44fc4c278d46 0x42c51741938326)) (q (w 0x6d60e48e408217 0x10fe109843f1ccd 0x24a2517cdc31b19 0x157c3854d8d9af6) (w 0x3bb2385c6a30d86 0x76c1c3824304fe 0x3b246898e4684ff 0x12e43fa4a5194a2))) (q (q (w 0x229c278887c9a27 0x1fd2720c89b1162 0x2214437888109e2 0x344c4464e479c82) (w 0x2192723ce471a27 0x11842ca882f0a5a 0x3b2644586610896 0x216c2ab814b12c1)) (q (w 0x94469189829ebb 0x1aac6a983491476 0x946307823910de 0x3d74128869d099d) (w 0x1aac3798ec9049a 0x21bc42d814b0aae 0x1a5c6db8312849b 0x2ae47b8425185d2))))) (q (q (q (q (w 0x9446a98a3b1112 0x164426a884101da 0x1184417852d10ca 0x17c4225844f0826) (w 0x25a4445865d0cc2 0x22142ab801f049a 0x52c3558f430472 0x21bc24c888d10b6)) (q (w 0x2102126c8850392 0x91c03582519bda 0x216c442824d10ae 0xa941568e470932) (w 0xe8414e83a50542 0x14b6010801c849b 0x197644389c9173d 0x260e35385570a69))) (q (q (w 0x16bc022865914a5 0x177c227859b06f6 0x27242f78b89057a 0x215c44585c9110e) (w 0x1654308871e857b 0x102c1e08e531446 0x11f42498529094e 0x58408b81bb099e)) (q (w 0x1c140768c21105e 0x12e415e85a10042 0x220437985570d4e 0x215c035888b1306) (w 0x196624984fa857b 0x1a9c0768def1c4d 0x2c3a511c8870656 0x323c0fb825d0516)))) (q (q (q (w 0xbdc1a8814517be 0x20bc51182f908f6 0x8a46bf89c919b2 0x260c4408557057a) (w 0x32c587425d9116 0x11ec1a88c8f15ee 0xfba065c2f90452 0x223438f8c1d09fa)) (q (w 0x1d32114c6f31116 0x37bc07081d919d6 0x10c022815d048a 0x1ac5c485df06f6) (w 0x12e400580cb10ae 0x221c17c832b0b92 0x260c44080211392 0x364006400b8d96))) (q (q (w 0x133c2f78699092a 0x8a40058bdf05ee 0x272466c882f08d2 0x155c3538021110e) (w 0x10c444589831102 0xb4479b400b84ba 0x1c0452986ff0c52 0xd2455c82090742)) (q (w 0x105442b835f12ea 0x29a425284a71afe 0x12e4267869d08fa 0x32e07681510d4e) (w 0x308442b80c51445 0x10c400580cb022e 0x22042b785c904ba 0x222c19585571306))))))))) (q (q (q (q (q (q (q (q (w 0x1614294869e8017 0x336407081bb105e 0x8d4035815d02be 0x10c3848b44818b) (w 0x8d4483888d018a 0x221c4d889c90bde 0x22040a885c90972 0x2c44785571306)) (q (w 0x38fa062c2391116 0x52c005888f06d2 0x544062802106be 0x155c631400b8472) (w 0x17942de8a68818b 0x28ec17b80ed018a 0xcac0a5800b10ae 0x155c4c188810d4e))) (q (q (w 0x1cb43b781c28017 0x32e3488324818b 0x120c19c8c891265 0x76c80442298d0e) (w 0xf1c5ec8666846b 0xa2e09c84ce84bb 0x1294254841719b5 0xbde20c8600857b)) (q (w 0x38121b4cc4f04a5 0x1244620437b9e4a 0x2a04082832287df 0xaa415689aa88f7) (w 0x16f616586610923 0x5ca2efc2fd12c5 0x78c17b4709820a 0xbde1358f071e7e)))) (q (q (q (w 0x35a483cb1516a9 0x280420540d78596 0x146628c884e92c7 0xcc42281bd1061) (w 0x123c20545198a32 0x182c0ff85c6891f 0x38c449287409063 0x3a43a0c53f0242)) (q (w 0x10fe090843e924b 0x171a500c68d17e9 0x36f46ff48df91be 0x2bde29f8aa09447) (w 0x33e25aaccd503d9 0xe0c4d14b898e36 0x130409083a697b3 0x264c48784850f7e))) (q (q (w 0x2f7e01d8736921f 0x7f61cb81fd064d 0x6225fac1ff064d 0x2cb2647cd6b010a) (w 0x20343988c4f080a 0x18046f88807101e 0x124437e44058da6 0x348e2978c7299f3)) (q (w 0x35fe62e85370ffd 0x1a041c188d71501 0x101246bc6fb174a 0x27046de8363050a) (w 0x1abc46684f30a0e 0x25146488b58880b 0x1966361865896b3 0x2e9677685fb16b1))))) (q (q (q (q (w 0x36de042810f0339 0x33ac2b487231ce1 0x26041ce89ad0c9a 0x37fe227865a8c9b) (w 0x3816037813d02d1 0x3c9a723c0ed15d9 0x1f2c6f44e718906 0x3c947228f6e9d93)) (q (w 0x3ab47144f278c42 0x120c00881590e66 0x115471289c507f6 0xa145a3880d0786) (w 0x141c27989c107d6 0x3ab6357853b0a82 0x3cde5c2829f1edd 0x10d621a8f491f15))) (q (q (w 0x13fc7a1c5050a95 0x5142674f498afe 0x33527aec6ab092a 0x6c0f684810786) (w 0x3b475784a50952 0xcec10b8ba699ab 0x23c210bc11d13fe 0xc7a7afc9ab0082)) (q (w 0x3b6a18fce2b084a 0x37a4241803b01de 0xf0c50884a9162e 0x2bd45a3442588ba) (w 0x12a420789d49db7 0x27964f28326881f 0x3b227b2c0e1064d 0x11743f64ec98f4e)))) (q (q (q (w 0x3da66ef87d68fdb 0x23cc4b68b950de1 0x1bba5cac52b0e32 0x32ae356867d1956) (w 0x199a6fec2851bf9 0x19f46ef4ecf9d9e 0x16ce2da85b317aa 0x1f2c33e8f1d1bd1)) (q (w 0x2f543d3887b0b5e 0x2bd44054bd58a0a 0x19f42d783e50c06 0x16be2828bd51bbe) (w 0x12a2301c43307f5 0x149c4ad4bd58da6 0x256e2ad8f2e8a4f 0x7a47678bdd120d))) (q (q (w 0x27b41f183c7196a 0x2f761758c891e1a 0x5962628165099d 0x3c8267cc3a519f1) (w 0x8e431a4f1d8222 0x8b41db8d528c6b 0xb3c42b422d829a 0x19de27e8676859f)) (q (w 0x2f7e1fd801117bd 0xfec008803b1c51 0x46408e87269e43 0x3a9c01c82749e5f) (w 0x1dd43c08f2f142e 0x245c58340399b12 0xc7c0ce4781874a 0x22142aa81a0863f)))))) (q (q (q (q (q (w 0x102c1ec8ca68343 0x329e1758038960f 0xc8a133c26710ad 0x7e442b4ea78d36) (w 0x3e417e832483f3 0x336e78a8cda9ed7 0x227444c8343176d 0x3db609f8e749e2b)) (q (w 0xe027b8c69d0641 0x152c2bd438185f6 0x32dc5a04f75938a 0xc8a65bca571ad6) (w 0x8c0064f798d2e 0x215a011ccb302e6 0x41c57e407380e6 0x98e13188569ef7))) (q (q (w 0x78467384bd142d 0x3d3463f4f7f890e 0x27ac3a5879500c6 0x265c1c28f7f1246) (w 0x24bc33f8487090a 0x31624cbc2eb1322 0x8ec34486af14ce 0x1e5c71187dd103e)) (q (w 0x784175841b0f22 0x138c7fc4c5983c6 0x2bc436c877b0bf2 0xe143598f3f065a) (w 0x91a196c2eb125e 0x16f410582cb07ee 0x26441f3832d18b2 0x78c0f0899705d6)))) (q (q (q (w 0xe84772833a865b 0x18dc09085d71402 0xd8c6054c598d42 0x1274767882098ff) (w 0x127680883c71006 0x2b3e09f8353159d 0x33ee35e86a319f5 0xafa767c43d12b9)) (q (w 0x17e45ce4f7f849a 0x14f600b853c973b 0x13d40ce4f859ebe 0x3e2e04580b69f13) (w 0x30962fe89df1849 0x149a7c6c1a70a8d 0x1af45bf45278e3a 0x21cc0198a0c96ff))) (q (q (w 0x2d1c0218c209f1f 0x338414083e319aa 0x3e460768eaf0cda 0x37147ccc04302b9) (w 0x120c1e187d7168e 0x129425481a707c6 0x2b9e57386ee9f3b 0x2bb65768f5f168d)) (q (w 0x2792693c71b1a4d 0x3e8e2838d850706 0x12d264dcc9b10f5 0x15f27d3c0e10a62) (w 0x4e45f14faf87f2 0x1b1c71a4be38d46 0x342e2b38d0a9c6b 0x330a695c6a51a55))))) (q (q (q (q (w 0x1a8c2044cc383a2 0x24d638d89348813 0x265264fc111193d 0x73c4ad49958d42) (w 0x303e31d8c0e92b7 0x2faa464c3531191 0x1c645754beb8d46 0x32c63168cb095d7)) (q (w 0x3cda39fc1c70e7d 0x18a47624f378546 0x3ec635084ce9d8b 0x320a232c50708c9) (w 0x71c0c94fb583a2 0x1a7e0e3869e8327 0x5220dc1e10835 0x1b2c5c5401581d6))) (q (q (w 0x201640288529717 0x215a16fc2df10ad 0x7cc42b42e185c2 0x7c60f8885683e7) (w 0x215a2f4c5e910ad 0x179c42b45e58bca 0xb9617288568bcf 0x215a16dc2db10ad)) (q (w 0x96442b42d985b2 0x1ee03d885684b3 0x215a03cc07910ad 0x1c442b407780ee) (w 0x7de0fb885680e3 0x215a1aac35510ad 0x96c42b435186a2 0x95e12b885684b7)))) (q (q (q (w 0x215a110c22110ad 0x89442b42238446 0x8ae1158856844b 0x215a0fac1f510ad) (w 0x93c42b41fb83f6 0x92e1258856849f 0x215a113c22710ad 0x99442b425f84be)) (q (w 0x986130885684cb 0x81211bc239046d 0x8e410142058472 0xd7611c835c8407) (w 0x17b22f7c2390bdd 0x8e41af45ed8472 0x8e611c835886bf 0x18d21acc01f145d))) (q (q (w 0x7647b246358ca2 0xe1c11a8eec90a7 0x215e0fc85c2846b 0xbbc00c8ae90e95) (w 0x78c5828821062e 0xd4c6354a2f82a2 0x17a442b4ae985f2 0x36141878ce09ecb)) (q (w 0x3ee61e385070cce 0xf1c43d8bd51e19 0x1047874bd581da 0x28c44308e9b1e0e) (w 0x33b2787c06b03c6 0x2a327ddcc1902a6 0x2a36124824517a2 0x36f4809843b121d))))))) (q (q (q (q (q (q (w 0x14fc74b861d1b86 0x754568443b8d5e 0x397a568c2e5121f 0x3ef602283e71e26) (w 0x3a40ae80130629 0x28e42f382609f83 0xd5403c87389f8b 0x1aac1aa8e9e8e73)) (q (w 0x326e1f18c9a9d3f 0x2fa7e4cf2f1d01 0x3f2e04382df00ee 0x7f25bdc2e516f5) (w 0x28b20fec697021e 0x7027e6c3bd0c8a 0x67c48881a5072e 0x19245a041a5821e))) (q (q (w 0x706087834d18be 0x3f3e5f98b0b0e65 0x310a7e9c5e90ce9 0x3f562bf857d0a82) (w 0x358424d849f0e5d 0xb6c13b4d6183c6 0x1a541454fd785c2 0x4e43518569186e)) (q (w 0x25c11b428b838a 0x188e3118dfe9fb3 0x1f72014c0290405 0x11f41ef86890b4a) (w 0x12c43c884290056 0xae1c18385033a 0x1cb422b844f0fad 0x12dc1e083e907f6)))) (q (q (q (w 0x1ac0ae80e101c6 0x209479943df9e26 0x10a61c2800101d2 0x1b625c806d152d) (w 0xd2c1d0869b0ad9 0x28e40d48117068a 0x5c0f641a98d52 0xe141768f070626)) (q (w 0x20122b6c7770f1a 0x5341a248058be6 0x1aac6624dff844e 0x3f864c188889fbf) (w 0xbbc76c8041009d 0x78c736881302ba 0x3e62027ca3100d6 0x5fc06f4e6d8076))) (q (q (w 0x15e02b824681bf 0x5fe29783d5096d 0x43276cc13f1fbd 0x268c53f80e113e2) (w 0x2bc407089a293e3 0x16840fd8a1c9347 0xf6c54e4a1d8bca 0x393e20c8e4e9f33)) (q (w 0x42608481f70651 0xc9239cca390e71 0x250c2ed82fd03f2 0xd2c09d826485fb) (w 0x88413b413b868a 0x25341d982ff068a 0x2536170826685ff 0x26ea6afc1f91abd))))) (q (q (q (q (w 0xaa61658c9d0552 0x327600d80191245 0x17cc4a38f3f1765 0x2bc41c2841a9fbf) (w 0xacc201441b9246 0x6361c2818c8567 0x196a7f1c4390981 0x1d127f2cd7d1dce)) (q (w 0x179466b4fe98832 0x1c463e4cd79472 0x3fae16f808918fb 0x2bca09dc13b04c5) (w 0x29c437e89211efa 0xd5a131c6af0b3a 0x1c32429cefd10a6 0x2dfc374899d083e))) (q (q (w 0x1c2a20fc6bd0c1a 0x107c4ce840b0c7e 0x3552374cddb0d46 0x2da2386cddb1cca) (w 0x29c62b481171996 0x333a579cc271725 0x2da643d896f07c6 0x33ea60ac32b1829)) (q (w 0x8c43234ccb8c6e 0x2f0e1e48bc28463 0x12413b81f104cd 0x14bc1c740498446) (w 0x8941d84ccf8dc6 0x84c4f943b18bce 0x343c33d8de293e7 0xddc3498fd70b7e)))) (q (q (q (w 0x17a430389411942 0x19ee2a98af886ef 0x265457cc8651b1d 0x3be2650c5550d46) (w 0x25043b183830782 0x37f4615476381da 0x21ec254848107c6 0x221c4e48a691e1a)) (q (w 0x194436580ed0ec6 0x17c47a08f0c9857 0x20fc3b1830710ee 0x349c57d8948860f) (w 0x3bc23b1c4d51bca 0x7e42e34cfb88ce 0xfac1bf4ef18bd2 0x27244438c0507c6))) (q (q (w 0x19c62f186709e1b 0x18dc61189cd0561 0x9dc0fa8a028563 0x1c44362840b0c8a) (w 0x1b162d0870f1cae 0x38fa4e6c5550a69 0x187c08b88e591ca 0x155410989f30676)) (q (w 0x126024825e9407 0x145628a854f0b29 0x2a2c5a18a7d0815 0x29f604e8fd88a9f) (w 0x102a2a7c4d10a9d 0x3302545cb430ab6 0x2d25a1c1f50c16 0x198416380bd0846)))))) (q (q (q (q (q (w 0x1bba611c61f0c96 0x35a272bc4fd135a 0x12a458581a70872 0x222c22e8e570af2) (w 0x2eba6b4cd991102 0x7d42e04baf8ad2 0x1e40064d998c26 0x2eba7ecc0731e83)) (q (w 0x71443787250d7a 0x3fc61808fd8975f 0xd5409b891902e2 0x2ebc26c8f8f038a) (w 0x7c44f344d98e4a 0x4c407c89b49233 0x15a41dd8c3681f3 0x15a426341318d4a))) (q (q (w 0x21bc0a584df13cf 0x13663928a3309b2 0xd44113814d1309 0xd441cc8918829b) (w 0x15a41dd82b69233 0x216c43784d9056f 0x39c2508bde89b3 0x3e0e13e8f82975f)) (q (w 0xa2c2f883bd1cad 0x15fc271854b0c46 0x12e43798095138a 0x222c22e88890d7a) (w 0x184c6b4892a8c47 0x2bc47138383110e 0x24441de88f11c8e 0x188c0dd8c370742)))) (q (q (q (w 0x1af44408bab0272 0x136435184b90de6 0x35a61d0828a9257 0xa2c1d083e315d9) (w 0x223444088890a0e 0x12e426c81511256 0x12043f683fa8517 0x248c25484a70026)) (q (w 0x2212009c0ef193a 0x233a145c85b0516 0x2ff4467492b83e2 0x3e3e43d888697fb) (w 0x1bbc35d85f103f2 0x3fce4a184fd1502 0x221c0708ea90639 0x7c435c8329154a))) (q (q (w 0x6ec61b89110732 0x250c35e86231fe6 0x1bcc5d586a31112 0x7e45fe431d8272) (w 0x31942bf88870376 0xc74392888d0a0e 0x216c22e8bab0272 0x250c37988811116)) (q (w 0x308a145c8850516 0xc7638a8c371432 0xe666c48fc90ee9 0x28245ee85070026) (w 0x222c42088d91f22 0xbac14588811112 0xc9a35cc88509b2 0x13d400682e903ee))))) (q (q (q (q (w 0x2d2c08b8149066e 0x2f761d084c71433 0x138c5fecc810a95 0x2544e28d898afe) (w 0x256445845d003e 0x308c754c0771a75 0x1a8c4458715186e 0x1af45408bdd0e2b)) (q (w 0xe0c7698b0c97bb 0x3ac57186d907d6 0x3e740fc815301ca 0x22342838e391e1a) (w 0x6f44178bdd0e4a 0x1a8c5d580950376 0x222c420885b08ba 0x136437988811112))) (q (q (w 0x25635c828b09be 0xa2e3518d1f0e1d 0x102a04ac0951109 0x3b0c20544d99a72) (w 0x19945e346b9888e 0x20c43498beb1222 0x17a42b488571de2 0xe0c070831e8ccb)) (q (w 0xf047158d850952 0x13947d0431f8a0e 0x1247a0826689cb 0x414467896705b6) (w 0x7e44a18f6b0bd2 0x345429b8c3a9063 0x385400648cf98ba 0x6242058b0708e2)))) (q (q (q (w 0x17a40fc86651c56 0x29c4437418985ca 0x387426f813f181a 0x2da4206840b1926) (w 0x1c344e4888716c2 0x194436587171bb6 0x2204444885b012a 0x99c0fa82fe8ccb)) (q (w 0x544437891d027e 0x1f5c6448eda85ff 0x1384335470d85d6 0x34e405e870d09c3) (w 0xb9403d82ff03a2 0x112c226845f105e 0x17a428389c50afe 0x171a17fcfb9110e))) (q (q (w 0x17a430581f5063e 0x9dc31f8dc0863f 0x2eac09c891113b6 0x6ec18f86a30de6) (w 0x2547dc888705fe 0x1994446888910b6 0x20c444342ff9102 0x25417f894318ca)) (q (w 0xbfe332888d1102 0x3abc4fa8d3f0951 0x62218fc50701da 0x233c4178b4b16ea) (w 0x324c78685e9063e 0x141c17f84df1082 0x222442d8665111a 0x24e204ac0951102)))))))) (q (q (q (q (q (q (q (w 0x254442418985e2 0xbfe1aa8900812b 0x1c643ec858312f9 0xc247428ab6863f) (w 0xc7a184c6bd0e32 0x405c6c7431f89aa 0x22342aa86a30e32 0x160e04a856f10b6)) (q (w 0xbfa332c35514e5 0x3846a042ff89aa 0x1c367ec84d515e2 0x7b475586150ee9) (w 0x248c28186d3193a 0x11f407084a5094e 0x3d1c26a8ac302d6 0xe1c5998c571fb2))) (q (q (w 0x7b44914615870a 0x1cc43c8877515ea 0x34152821b001e 0x45c09e8a1711e2) (w 0x1c341c383850c2a 0x3f6417f886f03a6 0x22244458c571e8e 0xbfe04a858310b6)) (q (w 0x45c253847d1c7d 0x14ac22085948b07 0x155438c87d911e6 0xc242f88f8e8883) (w 0xc2644486a3172a 0x1a0452283e316a9 0x1d6c7d98313062e 0x270c2e946159666)))) (q (q (q (w 0x104432d829f07e6 0x140c3698c911d56 0x18541c383e319aa 0x22347a38b33031a) (w 0x222c42080ed0612 0x25417f885b1112 0xc2618f888c85ff 0x17c443d8aeb1ff5)) (q (w 0x1c6435e892d0dd6 0x5ca18fc6a30ade 0x4140e98d651e82 0x104662b894309aa) (w 0x61c05081490361 0x102a0c3c9f909ea 0x385405e808b0136 0x38fa30ace530137))) (q (q (w 0x1a8c2aa8c370d2a 0x22404c82768e1b 0x29842c58e15017a 0x1a8c03886150812) (w 0x64c03b81a28133 0x2d2c2aa8149001a 0x10260a4870c8347 0x2d622c5c4f50392)) (q (w 0x2ccc7d98eab189a 0x162c0d1870c8eb7 0x11a47e5458b8392 0x2247c4800d0a52) (w 0x1f6416f80988fb3 0x2d2c2c58911076a 0x104442040998392 0x267418f43b58aaa))))) (q (q (q (q (w 0xb064b688f30582 0x5341a884f51abd 0x1cc472e875a863f 0xf8c07282408823) (w 0x19c66c815d07d6 0x45c27a81a3105e 0xe840e4870d0812 0x2224160888d1f66)) (q (w 0x1ea22c5c3b51116 0xdc40ba876707c6 0x1d6e5af86b305e2 0x27e23b3cdcf19b1) (w 0x20bc2088099053a 0x1d6c5af83eb0ece 0x221c18f886f0b16 0x22345998fb31e8e))) (q (q (w 0x222444583b50582 0x1c3408b88e8876b 0x9e42fd89110dae 0x21bc2c581c9076a) (w 0x22347a38887063e 0xc7e444888b0582 0x221c50581f91ee1 0x249c26a83091532)) (q (w 0xc7c1c1888b1082 0xce47c18cc68613 0xc9c41782e908c2 0x1c3427a81170346) (w 0x222c37981c90812 0x21bc0fc83a10706 0xe0c7a38887059e 0x222c18f82c1111a)))) (q (q (q (w 0x26441741a39112 0x17c40648e3e8133 0x33643b383c11dc2 0x244413c82170132) (w 0x2d7c0e48a190e1a 0x7e4167886f0346 0xb044468f47110e 0x222c18f83830612)) (q (w 0xbfc04a885b1112 0x219437840999102 0x32638d8ddb0c1e 0x102c13b837912ed) (w 0x376c29380c90c7e 0x102a064c96d11e6 0x379467d81d30b26 0x68e2aa871b09aa))) (q (q (w 0x1c6c5c48bcd0815 0xb3e0d180988583 0x119c31e86771269 0x7240da86590816) (w 0xbfe35185550e36 0x2d02184cbeb05c2 0x216a18fc9431256 0x30aa167c095059e)) (q (w 0x1c6c6ed8c0d10ca 0x22321bcc88110b6 0xb3c42083790612 0x26438d885b1112) (w 0x82412f4095812a 0x236417583988133 0x17454442cf93da 0xde630f8bc68613)))))) (q (q (q (q (q (w 0xe6664e8937162d 0x19443798b3b1829 0x1046739815a876b 0xada293cddb10c9) (w 0x3c1420542b78e4a 0x25322c5c1cb169e 0x2e344c0459383e2 0x13f427f854b087a)) (q (w 0x198c1638c7c887b 0x18642f88dcb09ea 0x194427e85771302 0x1a6c4f246198376) (w 0x18fe2e385c10782 0x74c38446778be2 0x27f41e088de8de3 0x1d6e2cd8a4a8e13))) (q (q (w 0x350a33bc3830ced 0x2bc4491818d070e 0x5a463e89888ecf 0x71403d8cc30112) (w 0x15f421e857e8fb3 0x37d4713443d9632 0x389a41ac835078e 0x27244438a89148e)) (q (w 0x1f644458835906a 0x306c0e289db04ee 0x1af435081390ad2 0x2174713487b8e4a) (w 0x9dc3ec88331512 0x4e42b48c1b13b6 0x22ac45783c7038a 0x1c9435e86a110f6)))) (q (q (q (w 0xa6c21084748fb3 0xa6e04480bf0886 0x15407389331b91 0x221c1cc8b171c4e) (w 0xbac25c882f1392 0x276c13b829b1116 0x15a409c81c5135a 0x1a842e485691836)) (q (w 0x1a645f140558d7a 0x96c02a88848843 0x179439287d904ae 0x102c1c18b7e80ab) (w 0xe847238e1d15e2 0x4e425c899516ce 0x221c7dc888c84af 0x22142f2825708eb))) (q (q (w 0xb7c13b405580aa 0x1a840e289db106a 0x21042b48fcd0272 0x210402a82591116) (w 0x15643788850bca 0x10e45b0842516a5 0x395c2df85790782 0x187c7a5865b0be2)) (q (w 0x1af46cc8911145a 0x16842d285c90d96 0x1d9a12bc45d1f9a 0xe8472389ab1c8a) (w 0x95c392888d0d8a 0x1694350845d0732 0x259443784b90ad2 0x222c04a80550b42))))) (q (q (q (q (w 0xe8422886b880ab 0x26b471380e11c8e 0x1a844438475038a 0x15a47e688410272) (w 0x21bc02a80950972 0x95e210896480ab 0x367202ac0551109 0x45c7134421801e)) (q (w 0x222c32e85691d02 0x108465385a5196a 0x21bc49182eb11b2 0x1540a880ed09be) (w 0x216c04a86a10b92 0xd5439c813a80ab 0x168406c8a39027e 0x1a6c36444218bca))) (q (q (w 0x3a7c210834512ea 0x1a84420891b027e 0x25402a8a390656 0x108616f829a868b) (w 0x2eac6f78d4f0991 0x1bcc1a2815109be 0x15451c832b0d42 0x170a02ac85b012a)) (q (w 0x32821a2cd4707b2 0x8242ee465d8e32 0x7ec1a28117142e 0x155435084d51cb6) (w 0x7ee2d085e512ca 0x329c00d85831f81 0x7ec42080ed1412 0x21bc17585c90b4a)))) (q (q (q (w 0x1c6456e8af883f7 0x27244438b6d111a 0x1a842aa888b03f6 0x7ee42d8055012a) (w 0x135409f83551d95 0x2e0058840868b 0x28e402a8555068a 0x15642d809503f6)) (q (w 0x2eac5e38b4313a1 0x28ec17583350742 0x168474c83b10412 0x15431b86a10de6) (w 0x2cec66541fb812a 0xd1632886f3111a 0x22140fd88871f72 0x7ee42d809500aa))) (q (q (w 0x1a4c15889651291 0x1c1c38d855519ea 0x179c0fd858390b6 0x2daa02ac09500aa) (w 0xe20fdc39908ba 0x27d425485f3193a 0x2114175850701da 0x92c52e4039914a)) (q (w 0x1aec75382fb03e2 0x250c540810508f6 0x175a125c055012a 0xbec0f882770c8a) (w 0x41423d86bb1d4e 0x92c4a186a11502 0x7c602a8095111a 0xca2125c34d0765))))))) (q (q (q (q (q (q (w 0x170c54384271a6e 0x16842f281f90b82 0x35cc125800c8767 0xd4451c8df7029a) (w 0x15404a886f05f2 0x17c41e088d08497 0x16840fc85c10b86 0x107c385840a88f7)) (q (w 0xc8220fcddb0e2e 0x10845a046b985f6 0x36747e681f700ee 0x384a210ca81038e) (w 0x10f464a861902b2 0x2a04417806105ce 0x27245ed845d162e 0x1bcc4458841110e))) (q (q (w 0x1af42f286198972 0x20cc2b484208d8b 0x211c45583c719b2 0x17943628421915e) (w 0x3f3413b46c5911a 0x102c2af84930aca 0x7e46cc89651352 0x18622afc6a10b42)) (q (w 0x1b142af84210d7a 0x25402a81f109be 0x269c20541f1911a 0x22416f80be8843) (w 0x179423d40bf838e 0xe243bc87ae88f7 0x1acc76b8ed50abf 0x287c2d586dd13ea)))) (q (q (q (w 0x221c5d68c670be6 0x254283888b08f6 0x7c644281f100aa 0x22322b2c6a11895) (w 0x306a30cc637083e 0x1b1635083b10d26 0x35d411289f91d4d 0x1b262f386371af2)) (q (w 0x179c16d822504c9 0x250c08286c884cb 0x18cc0d284c68d93 0x1b145a08d9d03fa) (w 0x107c36484df0ad2 0x1a8402a81f10c6e 0x406a0f8ca15012a 0x107e11580710292))) (q (q (w 0x2540f8865d1119 0xb9c30187a28d8b 0xb9e00b81eb0eea 0x82419c81171f61) (w 0xc9c13082e90d3a 0xa3414b83dd004a 0x170c54384270c36 0x16842f281f90b82)) (q (w 0x37f41734297812a 0x328c7888b451506 0x221c4e488411666 0xa5c6f6856f0342) (w 0x155432e86c50496 0x216c0f88055012a 0x1542f3858280ab 0xb5202ac1f1012a))))) (q (q (q (q (w 0x316c4a3865b0546 0x1e7c6f483d30be6 0x1f5c3e987c50f9a 0x1524396409588ba) (w 0x3a2465641a18f0a 0x1e4c62d41f19eee 0x6343be828103da 0x1dec399892315e2)) (q (w 0x3f7c3b3424b90b2 0x152447880f3180e 0x3ce3a787850356 0x179c31b855d0ac9) (w 0xb6416242978e36 0x191411283bd013a 0x15962138d3685cf 0x26da02ac0551101))) (q (q (w 0x45c07a4583842a 0x1a8c7508a4f0742 0x1b167558ab281eb 0x304c311c62309bd) (w 0x37bc43781310376 0x30da364c6bd0ad2 0x1bcc3828bab16ea 0x7c44186a30d7a)) (q (w 0x3a841d08aef110e 0x1b244448a4f022e 0x222c02a801f1106 0x1c2e15b886e8d93) (w 0x1c5e00f86c91106 0x1c6629b8e39183d 0x6dc76f8a7d014d 0x29e0a58131088e)))) (q (q (q (w 0x2e4a098cd691d41 0x45c09886f30e32 0x1c5c02a86c9149e 0x39c58541319112) (w 0xfac1cc89328e33 0x141c38c801f149e 0x38b445185071f22 0x15400f87170262)) (q (w 0x4c6442888b0d92 0x724053c3bb014d 0x4c402a855510de 0x131c2c6870c8d93) (w 0x293c07a83a1022e 0x4c42aa86c91d42 0x8da098c88900aa 0x4c444142378576))) (q (q (w 0x262c4654131803e 0x72c0db80971cca 0x187c321866115be 0x11741dd8a211f9a) (w 0x4fc02a8131110a 0x31ca15dc86f0d7a 0x15a415d458d83a2 0x1b2c15b42bb911a)) (q (w 0x102a15bc86f0576 0x185c37742bb9c3a 0x2bb2364ce650816 0x17bc1d086131cae) (w 0x1b242188257088e 0x269c4ed89ad04ee 0x4c40e281391f9a 0x1af40a880550972)))))) (q (q (q (q (q (w 0x3e0c5da46c9856e 0x1b26364888c8e1b 0xe1438bc6b309e5 0x24cc1658a6c8e73) (w 0x1b944d58a171766 0x264428387190e72 0x54425c86f30d92 0x15415b902705d6)) (q (w 0x1cb45e08790856f 0xadc44246c98e32 0x30ec61042b78ad2 0xadc02a84df1082) (w 0xb2c5db42b78ad2 0x294c08c8ce68ef7 0xadc44547af9842 0x4c23eccded056f))) (q (q (w 0x20ce44682b70cba 0x4c4005c00b10dd 0x1d22098c7d9056e 0xade61087af164a) (w 0x3b446c8efb031a 0x4c441982eb1082 0x220c44580550fb2 0x1a743704131803e)) (q (w 0x102c12b8be30bde 0x4144d384511682 0x39a41d0837884af 0x221a1bcc2130676) (w 0x26746d985cb10a6 0xe841de891113e6 0x6ec34e8699186e 0x131c3118be30bda)))) (q (q (q (w 0x2eac10981391bb2 0x1a8c379888906fa 0x15444686bd02a2 0x95a228c131110a) (w 0x117421e81bb133a 0x12e43798fcd133a 0x2234228888500aa 0x95e3798bab0262)) (q (w 0x1c4221ec14b13cd 0x45c1bc4451983e 0x137c21e886f13ce 0x15412b88890d7a) (w 0x294a1bcc6f31756 0xde4446443d8426 0xd3426f8d9c86f3 0x14b41ae8fcd1682))) (q (q (w 0x12e409880551082 0x22142b4837904ae 0xde67438e9484af 0x544311c6f306f9) (w 0x38a47438e208f5f 0x3a8c32a8a768fb3 0x10c01d8e690672 0x376474a84530fb2)) (q (w 0x54444487af0426 0x141c02a86a30262 0x19545d447af84ae 0x54c16582d11cd2) (w 0x84c6ec8e95087a 0x1a8c44488410e16 0x1ebc5dc85070d96 0x15a402a813104ae))))) (w 0x87b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,220453289377796),(5,8855477610603995136054),(9,4575301483770797268997),(10,382835107062423557),(14,8412152194057900466201),(15,712789),(16,127008962437172),(17,65288783404191010264350866),(19,631425288691045456954275774638),(20,774709855079800873),(21,164643277076354404632065895226710651935256398306590764),(22,8117540287062052216884),(23,7969880749585170899077),(25,16980287575),(28,326706632176223947020502505361711456231464),(30,76473450461721295787819153),(36,574460400068223070638363279400),(38,7969822193993922060423),(39,30527369432344319551021076),(42,17114497064),(43,216195324652494855),(54,1139494275454263349),(56,79723788034088),(57,84121834545192),(59,79723788017704),(60,84121834528808),(61,84122371432488),(62,360325355799781397),(63,131956429430928),(64,247720521641435143),(71,8302007711856162185364),(72,1837573659851210828),(73,66498447197157976790220944),(74,11419241672602720447495385127421834064212437106692),(76,8560118009300697546791),(77,65894131807253458274287751),(83,631421964071223009182487937065),(88,4686035995257410584622),(91,7674566190327542120583),(92,972894631259308211),(95,936843839980765224),(96,572025878461775924),(98,3541923490836615577604),(99,1751951388109856789),(100,9408979020803848462524),(101,1112490274037334068),(104,9408879933364500881543),(105,8449455563653923258420),(106,70126147164345635039248436),(107,508963388110790697),(108,1044962122311065735),(109,100067571884085),(110,59380406648917),(111,945858736152543379),(121,36264914493380496962117746860115997359175792525316),(122,633902377326437832633704947753),(124,9076626847212118368308),(126,10000425012),(127,123709555384467),(128,117107988783156),(130,10268876852),(132,6936804518167793008680),(133,8449599696438547390597),(134,117108257234996),(135,10000310324),(137,14295408692),(138,117107988668468),(147,8191286718313780134033),(148,14757782581731278340102),(151,122060555886739),(152,1148549860602585141),(154,828746454008995975),(157,609136623815170812868958421032),(166,968374534258720808),(178,9076798001593970008217),(183,1040435979809603719),(187,155037179813915),(191,1031443076219510932),(193,4169450593401734242312),(195,8191322746561513037876),(196,84023517582453021866131474),(198,68723436593172),(201,9408839361381476212788),(204,9335137995816192155860),(208,119989651124386389173518340),(209,1148550411231879321),(210,1148522918474457140),(211,52232909922324),(212,69822255308792517060386856),(213,1787976884513071108),(218,1153054010859307213),(224,77078097730863163929305140),(248,14610384318460303433760),(249,95118829854760),(250,125905692565544),(251,90718635196456),(252,125905154768936),(253,2292164854299133481697757454548998),(254,138000320208948),(255,125905692565556),(256,125905155432500),(257,774709854475821097),(258,1026915284114505769),(259,30226466282644251840389124),(267,18740600954530314533937159),(268,255041339906525182220868722709),(271,10847144912193109417993),(272,100617059360808),(273,96218475716648),(274,127005338427432),(275,100616522227752),(276,255041643134230372695291396100),(277,127004801294376),(278,968374537145409671),(280,9408970008103679787143),(281,1148541614467752086),(282,4686035973815725793288),(283,1035919733113798697),(284,101717039816745),(286,1085487370991141009),(288,3320796782121629925382),(293,296333799213776940494682828504375551379489893390532612),(294,572025328839942191),(295,101716033871912),(296,15101255704),(297,37782510954677715259981856),(298,1842018978516606982),(299,631421963849830553447354474581),(300,128105521225768),(301,128105520898088),(302,563005484463267876),(303,8560118009300832780328),(304,8560081975006121230376),(305,314474552710833739215743172652),(306,8892371076208741384232),(307,8560118009300698333224),(311,220455974060076),(313,1085494518219399313),(314,88859811125191751070040070),(319,4686035973815725793318),(323,684597726600118325),(324,110621398517234025747955790),(325,9445881505704557863102),(327,69219342092158518741434516),(329,247727118711201797),(331,1148550411634614312),(332,138554371768461),(333,4868332958840008307124918316834952),(339,30239925592079),(340,4612194980714175127593),(341,53332421566486),(343,38387453335714109019439118),(344,633902378396466153429483135184),(345,15053052131385275007054),(346,77078097870500594793824422),(347,20771479556892768090213700853664260100),(348,9076626847213594787892),(349,1148536116305559702),(350,21103705443539299784353635982117109780),(351,572024230469156911),(352,9408947495606456778942),(353,5192928279894509769247105644683286),(359,307039356024458893554222309380),(364,97318524297256),(365,132503030849576),(366,110621398472192531379150926),(367,97318390079528),(368,132503030833192),(370,132503030603816),(371,1148544910317723688),(378,563012082607071317),(379,110016861775403971802210345),(380,12282388532),(381,12550823988),(382,65289853261297492416692264),(383,9408924968811555586173),(385,1085494519158989007),(386,8707709976289488437393),(387,5192923329040604049862136034672693),(388,62126970511365),(396,103916265316404),(397,1842001386330562566),(398,190836492476324349070129459939123933038485408634372121),(399,1148513572759175208),(400,846777896962129972),(401,846777896961998900),(402,828760198978109492),(403,846774597487591476),(404,846777896022474804),(406,20771479561851480308687769019397480472),(414,12819292332),(417,8855473099851636269140),(418,1148550411634532476),(422,101166680678452),(423,609138438975003851867305590934),(424,101717106917416),(425,101717107744820),(426,101717107744808),(427,55531914567716),(428,4686036006805437079607),(429,101717040627765),(430,101717040627753),(431,101715026550825),(436,8214690364031415881901383115702304),(437,51132458631176),(439,55616048501530842670792756),(441,139652339761278),(442,76170443977821176980406325),(443,633901773564567417596147302440),(444,2535541386516779333806071476174852),(445,21104030036377521703014940302641840186),(446,69272856854552),(447,27808430148951558582378502),(448,9224227824150619832372),(453,309514329740850451647054479385),(455,990910129817288852),(456,12685107252),(457,74357239914028594581651601),(458,1080947483116642342),(459,12684992564),(460,508960087898234885),(461,9335065899184054960180),(463,1135011022429847605),(468,174830805049398),(470,4501460462632102674469),(471,4648863265240792809516),(472,9076883578784056729640),(473,623994323872435739228702670888),(474,1148550410560528508),(479,76774980719648480066453646),(486,123314603001751481291939888),(487,382851053470777349),(492,1031444175261311109),(495,36558151411956187476448152720309952534),(503,8412688192238989238404),(510,17114554581),(513,224306412503116),(514,38388006963241044042039381),(515,69827377741871),(516,631421964071236519981839810695),(519,27808430162463454560198676),(520,14646962521644095184916),(525,309511305987302251089151295506),(526,631421964145050523924038295749),(527,1040449721154461736),(528,139102651007180),(529,1080995317242536077),(530,2292164854300498689402741293948981),(532,2576175538827914847540069577990149),(533,999903583431557262),(534,572025878931587117),(538,508967237408383021),(539,69827377635407),(541,314474553042879639991171342361),(542,5172608729671532678215175783587925),(543,4685936913316292403225),(544,77078356133924276428005536),(545,7637744768020833730696),(547,9408807865323961450646),(552,633902378433346121429419016316),(553,22542538678277),(557,508967237811183693),(561,508966138030661649),(562,37783064352511172675223568),(570,1135032456933187637),(571,139102516609076),(572,130857454854310),(573,69823915254531130474790952),(575,75324130361361),(581,14351972260597132320786),(583,117112150016204),(584,61026586763311),(587,70126147164364874680680500),(590,9445872431976057053225),(597,74355948493304302285168775),(601,1130522268021588116),(605,4685981958108659130390),(609,8006855317920656318630),(611,122060287959190),(614,3285287),(620,72845824340035836140724360),(621,76473007717344430653481012),(624,112159917989979),(626,53882311630898),(627,4685981960860659458085),(628,3542193743102302847003),(629,14757823148216879308818),(630,418881500093194260),(632,123709488275639),(633,563017030140862524),(634,10000318516),(635,238713322386694149),(636,990895282383364229),(637,137454054760658),(647,1000293939306824141793743487026),(649,70126220505415531538866201),(650,77380661308244186030014624),(651,9445872500154771898583),(652,64685390346984377635577889),(654,986405429000274068),(659,9408979020803848511703),(660,15101305038),(662,69822218027972258880102425),(666,1108009218291196117),(670,3099219650765100589062),(676,10847144930335655264275),(677,4649007398023202455628),(679,9445818456958974992544),(680,572013781216280623),(687,1319588229816942636),(690,1135039063399112893),(694,118781573913544846685339688),(704,9335178524913900683425),(705,56628070391815),(706,1148545463831945391),(707,1013427024415604872),(709,9408758316379728429201),(710,8117490733720175542417),(713,72846340749789057327202344),(716,1085494519158907076),(719,213861857525859),(721,9224480048822248685746),(723,68725651152941),(724,37782953708079925550268453),(727,11602052044979634663527755374228911367704898011157),(728,30830818381368988665061396),(729,21104009729205490045424673557297070116),(731,9335092936727154057366),(734,4169324478868675223593),(746,137453853434069),(749,1026939476591665204),(751,959349193935314996),(754,128108608659496),(755,132506789404712),(756,132506789388328),(757,128108541542441),(758,131957033582633),(759,131957033566249),(769,5302157320),(770,37480722248663321169739820),(778,68010120926460533521055879),(780,77078097884011393205633076),(782,572025878663061551),(785,140191356846104),(786,508963389318815791),(791,391835709717291015),(793,77078319285472674971369662),(794,1031386442443857937),(799,584377824689692690899568074804),(803,1148555909192319142),(804,1148555360443424943),(805,131957436235919),(806,42041703729380363155399135358583226513),(807,5152328798668263857952305454391436),(811,77077913330979720786182196),(812,140202833830103),(814,1148557008704381143),(815,4575224928077240451148),(818,65289927183388373549121576),(819,55531511914532),(820,8265141262350816575638),(821,119860458823823),(822,414377898989232148),(824,77380144857963515462033613),(827,574473395282612384192801513524),(828,1787958190802116614),(829,77380144799410672119767247),(847,9408830365177337749556),(860,846779546632224820),(861,1139511871801598004),(863,29139474259987),(866,20605326101997283227819880855571382316),(868,309512818251381413798393987076),(870,14905478150204336472081),(872,563017579627978772),(877,12282159236),(879,9482766002593492795444),(880,9335083923479846879284),(881,1031444175731146949),(882,17531453724441157293981700),(883,13429734148748914237484),(884,77380661434357070358356020),(888,8302007711854148780084),(898,125901665017873),(899,1148550411634614491),(900,70126146885093315647807548),(901,9408974516654398169142),(902,4649088457317393342510),(904,1153061708313116862),(905,1135032458745126981),(906,2843685335061080771429824441476516205403177000),(907,563003285440004155),(908,50583239565331),(915,213856219611140),(916,30238717452295),(917,216055242866692),(918,218254266122244),(919,414377898519330836),(920,213858904293420),(921,222652312633348),(922,68725181653069),(923,224851335888900),(924,563003285439995957),(925,1153060608197492910),(926,77380587498732847335899188),(927,990909028627521670),(928,38386973832958182785490948),(929,3350797),(930,33853944789819433645621292),(931,76774980719650129333895310),(932,1783487578738401321),(933,3099161102320341663748),(934,6567824606745649446964),(935,3252501),(936,309503145848709327832360493081),(937,7231862348606625349765),(938,3186967),(940,3252503),(941,1044961018638082147),(942,1153060608666992819),(943,3350807),(944,4685981958111276490793),(945,9408924968811891450009),(947,309515234996215998633901981700),(948,3350811),(952,3318049),(953,3350817),(955,3219749),(956,3252517),(957,508967237542338601),(959,3350821),(960,14905541237433698803765),(962,3252519),(963,1153060609405583580),(964,9482765964655509372982),(965,3350823),(966,216057927548972),(967,3099363781346339233798),(968,217707194990636),(969,119687825367244666030006296),(970,222105241501740),(971,224854020571180),(976,3350833),(977,213861052039244),(978,1153061708514443439),(979,216060075294796),(980,220458121805900),(982,3320765255822310834192),(984,38387969849055071787474988),(986,3350845),(991,3350847),(992,1040432681274671254),(994,3252549),(995,2662693),(996,3187015),(998,3252551),(999,3318087),(1001,222657145061452),(1002,14647120165776485146642),(1003,217709342736460),(1004,16624648652234798334525444),(1005,27204004159657834113449988),(1006,218259904036963),(1007,14295687315),(1008,224307217989731),(1009,216060880781411),(1010,222108194734179),(1011,37936372719652),(1013,79172421058601),(1014,558508482442772561),(1015,3318109),(1018,16980295764),(1019,3318111),(1020,140754468642868),(1022,3187055),(1023,74357129229057792038608904),(1024,3285359),(1025,454910295165706260),(1026,65289853135177458309832745),(1028,100615582834820),(1030,33853944789827131569438764),(1033,55528894136325),(1036,567041827846159126976353247292),(1037,486444289657053225),(1040,454900949786730537),(1041,38387527302855832113430532),(1042,18135842856281025699545094),(1043,1013430322749120654),(1044,69825095983126),(1045,302088200883787143912926838834),(1046,3763342978612457521156),(1048,1085493414545752104),(1054,563012082607030340),(1062,8855121764102300934165),(1066,3173110225794890932244),(1067,8560320698773867495464),(1068,51682885427219),(1069,1753300),(1071,990910679573217332),(1072,454892702577008665),(1073,9445872499604612448308),(1074,139103322218702),(1075,4685981960860659916841),(1076,250091091976681944363867111428),(1077,10773348932546904498180),(1078,906210194089666827543739220009),(1087,140203907670245),(1098,70126220505421030774726681),(1124,9076829513045654052916),(1125,1139531663681945745),(1126,69827377741886),(1127,972895723521777681),(1128,563009333223923780),(1129,69825297276990),(1130,68726724984883),(1131,626468994618899092284591743001),(1132,382838957366747161),(1133,1148536666665402575),(1134,314455812589526081664652034054),(1136,8892267487368991350926),(1137,391843406298685460),(1138,77380661366794280324751510),(1139,8191210153272293859463),(1141,9076870067984167673991),(1142,1130524467246309524),(1143,571987392802971689),(1144,34088551882774),(1146,29319956398883712532529156),(1147,563009333827764284),(1148,140202162692249),(1149,69827377725500),(1150,9445746396616225120416),(1151,10268893316),(1153,727939572995847766944275300358),(1154,8302025742199402209332),(1155,250089580487348004608691716100),(1156,138003206561942),(1157,3542202753600629358668),(1158,4169419075903608242180),(1159,8892344050210917417096),(1160,17114325164),(1161,10805780576),(1162,1148519072331514006),(1163,572025875844210733),(1164,1139511322648936488),(1166,101708449775640),(1167,77075810226494035533922327),(1168,69827377872990),(1169,30240126828564),(1170,314466089639593440526574231573),(1171,101708315557912),(1172,69827377872958),(1175,391843407506776071),(1176,1112492474402766900),(1177,3172948079714691497988),(1178,9408924968811891384480),(1180,84023517582450822507331602),(1181,76473450434700800018735264),(1182,1139548159443697773),(1183,626473224678613065226743316512),(1184,9445872508951536042172),(1185,101715093651496),(1186,3320765255823988736044),(1187,563012082606710829),(1189,990910679707459732),(1191,15089720408761308700718),(1192,307042983687550624507871477797),(1193,572019281593229374),(1194,1153060609606778932),(1195,1139529467276443796),(1196,21104030014089462360109902238228889646),(1197,1153045214430617745),(1198,33854018585804027250196524),(1199,10402971780),(1200,8191178623127905370262),(1201,1148538865353081036),(1203,102815344263220),(1204,141303419248764),(1205,283758665985802284),(1206,1148557008301646014),(1207,56631627382820),(1208,77380587354569826074599492),(1209,6494042131851214160008),(1210,950360688727212182),(1212,9335137992517187469517),(1213,382843355748802580),(1215,572019281996005438),(1216,9335133494965008302268),(1217,127008694264021),(1218,7932928714642998607924),(1219,8191322747111268884622),(1221,10268876934),(1222,7969822190145161461893),(1223,9076816018191838306482),(1224,562979093835259945),(1225,33854018585810625662386222),(1227,2535581001202573302387110565978136),(1228,2140029502323630850052),(1229,76171182117838041390874820),(1230,139100905914420),(1231,118761685901465),(1232,32989040255012),(1233,534854476883373738474619723829),(1234,103912238432364),(1235,16980336855),(1237,34088551882790),(1238,16980091054),(1239,968378385771675814),(1240,1026937273473998889),(1241,68725852823612),(1242,9076626847211917049908),(1244,15053106167432971141196),(1245,454892702644117542),(1246,8264825944947502260245),(1247,17114587340),(1248,69827377856604),(1249,54431530385428),(1250,53332018831392),(1251,454917442998018089),(1252,15301517381),(1253,62128917282848),(1254,1148553160010948821),(1255,833265998501306502),(1256,140204578291884),(1257,83015275585544),(1258,27808430148951556166459412),(1259,55531511914578),(1260,130300517498972),(1262,1026920776303419446),(1263,68727664648261),(1264,74355948497810652302508182),(1265,1842018980529963033),(1267,140202229817494),(1268,123709488275508),(1269,247725470450524196),(1270,382836208453320729),(1271,1031425482019938356),(1272,65289853261284845751672892),(1273,495452588020785193),(1274,563009333559468052),(1275,572024230469533743),(1276,12685000756),(1277,68725651431484),(1279,33539064520726),(1280,1148548762098712766),(1281,633902377437118297076432035881),(1282,382843355278901268),(1283,828760199582089268),(1284,382835108740366361),(1285,1148541614534877394),(1286,117661972742198),(1287,69825297104947),(1288,53332018872397),(1289,1031448570488528965),(1290,1753173),(1291,30240126844950),(1293,972894631594459229),(1294,1040457422299242536),(1295,563017031214735452),(1296,1148555359906676919),(1297,2576175541549400078894363406999606),(1298,454892702174330888),(1299,454896551404675113),(1300,7674638263316085088398),(1301,16948752297899146146178560586592354308),(1302,77077876509571710413684926),(1303,5645158596301002547241),(1304,454892702174330905),(1305,2072790),(1306,382819713698390024),(1307,9445881516150925017260),(1308,127005875298344),(1309,127004800630824),(1310,309521885379608566890307633196),(1311,855771900198150286),(1312,27203967239144241109311494),(1313,999917329071923353),(1314,563017031214342189),(1316,1148519072331514009),(1318,972895731307806868),(1319,463901001746030614),(1320,9335137992516717682876),(1321,26391030841369),(1322,71335183677961893228970025),(1323,8892267488468502978696),(1324,572024230469492830),(1325,69219305198682468769243342),(1326,9408879933363091505318),(1327,8523409190731657134287),(1329,118761685704851),(1330,950363987329343654),(1331,4612240023311276949550),(1332,125350030491668),(1333,60480052568102),(1335,1085498367584018647),(1338,572019281996062758),(1339,68726725247027),(1340,77380661380305078804144288),(1341,9445746394417134698656),(1342,1035919733248090153),(1343,563017031214735420),(1344,16980090932),(1346,972894630654484501),(1347,8560320698774942154901),(1348,62126970511368),(1349,77379554494590914934702240),(1350,309518863470797812551794163720),(1351,139103254085719),(1352,1085495069048955046),(1353,121504558719036),(1354,9335178527112722571438),(1355,139103657705574),(1356,6788964831207721967668),(1357,1112515566226948150),(1358,968391031027605556),(1359,122604070346814),(1360,572025879736934494),(1361,9445881514501657313446),(1362,1022420481855488052),(1363,1148545463832297638),(1364,66498853138067003025858581),(1365,1022418281489924148),(1366,1085494519158988966),(1367,1139543212379906212),(1368,62129655119889),(1370,8191210148874247389329),(1372,29017724939481407440912404),(1373,76473450268042321884119180),(1374,76473819184913245789143092),(1375,8523251547150365376687),(1376,68010194893611054184792209),(1378,936832844864520327),(1379,4685981958108189401125),(1380,8523849807),(1381,1884247),(1382,9076838540037728886919),(1383,9408807852128613900340),(1384,8892344033168151609384),(1385,8117414159882596286597),(1386,76472675504764283819761758),(1387,132503634845841),(1388,81915294171144),(1389,1139548160517644462),(1391,131951059410985),(1392,77380661402831873436532908),(1394,10268876933),(1395,76473265985273360310304932),(1396,959370087005102132),(1398,227806962269929492498805596184),(1400,32989040254996),(1401,9408848405968622649494),(1402,1787975784867209222),(1403,4686036006804967399511),(1405,9408924968811891458255),(1406,1013427026496004244),(1407,66498890031595289398247476),(1408,14295408774),(1409,648580471500079129),(1410,454896551270432809),(1412,4612194980714644938793),(1415,846777896961876020),(1416,34156213048129349400985616),(1417,563009333827960868),(1418,3136320334185749331972),(1419,62128917086216),(1420,508960089911697440),(1421,56826302378620841930293300),(1422,31131979875570177766735876),(1423,69826370822199),(1424,571990141984759834),(1425,1139515171947372722),(1426,1787959290313760772),(1427,558479892791304238),(1428,22542136057876),(1429,4685981958111746252841),(1430,69825498669118),(1431,959370085729984564),(1432,1139540462862303411),(1433,68727060734029),(1434,68726725288027),(1435,999919526551429270),(1436,68173345226776),(1437,141295700902000),(1438,563000534983155748),(1439,3173083187703512612868),(1440,140199410892852),(1441,1085494519158644776),(1442,563012082606972948),(1443,414377900196921350),(1444,37783101318059662709833774),(1445,14429610036),(1446,53198897996225465208152199),(1448,26391030702085),(1449,37480722248671019093557292),(1451,9408974517205159870566),(1453,131407545245776),(1454,8214690355266556165292223898001429),(1455,34088551653395),(1456,53332421550148),(1457,572010485097603104),(1458,69827377356839),(1459,1153061709319692478),(1460,307042983466207710022134759492),(1463,25692551701197325070286852),(1464,4575211414528975290444),(1465,307038449625372706996845379616),(1466,1318928),(1467,1139548160517644476),(1468,26391030824985),(1469,72845344517507293060857896),(1470,563012082606972981),(1472,38387933104204405648506956),(1473,4169419068205819101221),(1474,69827176046639),(1475,69822679752751),(1476,1148550411231813822),(1477,72544293924448577694703738),(1479,98531217821735767085752359),(1480,314467903397433403022699077654),(1481,8265141262350883684502),(1483,999917327058567313),(1484,8892375605650314944687),(1485,22542136057878),(1486,4686036006804967260237),(1487,563012082607079492),(1488,563003285440167968),(1489,572025879736918076),(1490,2576175538828874190838386907365422),(1491,274751466596843564),(1492,4612172457768168833068),(1493,14967038078),(1495,15089855533794372001813),(1496,77380661375799826956157078),(1497,567488191557648428),(1498,567488191758975020),(1499,62129789739056),(1500,563012082338537504),(1501,15302434957),(1502,68916889244808477129572404),(1503,572024229395554336),(1504,68725651234869),(1505,247613700076591728398025506822),(1506,88255274414892394825711620),(1507,9408965508355497582782),(1508,572019281391910959),(1509,91883048268161378104475664),(1511,990910129817288756),(1512,68726255132717),(1513,382828510462550021),(1514,4612149944720048955417),(1515,9261094287949012394078),(1516,65289853423427077526134885),(1517,53330877554705),(1519,1842016232623218706),(1520,68726255362056),(1522,4132331908230449299472),(1523,486444287844851717),(1524,314470621930798349222781698064),(1526,3099287203109908037636),(1527,9408979020804720935127),(1528,1085497268072390852),(1529,1824004580007124998),(1530,8449455560357066211380),(1531,572024229395554366),(1532,167681563672652),(1533,9408979020803647135934),(1534,38084742414102567051690016),(1535,1035888394213187625),(1536,59380540940324),(1537,463901000940683289),(1538,68726255427661),(1539,4169324483266855952406),(1540,1148539965200310455),(1541,69826370846779),(1543,1085494519158661255),(1544,387339256311463940),(1547,3763523143486863884292),(1548,454893802491289620),(1549,1148555359436914863),(1550,572025879736918108),(1552,382835108136296470),(1553,4868370109736678803360605614776400),(1554,563017030543646797),(1555,1148539965200310422),(1556,68725584339012),(1557,633901773564526818120230674457),(1558,55531578957860),(1559,30238247649287),(1560,96114288681857373186736174),(1561,9408839364679943987252),(1562,1139540462862303419),(1564,116004651442244),(1566,508960090381574231),(1567,7674638256168252850309),(1568,8412688192243149996164),(1569,1837521980522930254),(1570,123709353918617),(1571,1013430326977044532),(1572,8043753310768959438996),(1575,1824027674583752780),(1576,1783495277937418316),(1577,558498586838073420),(1578,14967038156),(1580,631422266376505425373113540633),(1581,563012082606932016),(1583,1130504672546816052),(1584,1108007568553951255),(1585,8560329703775374983318),(1586,6788964824610383765556),(1588,1139543212245655604),(1589,7859159753297231028276),(1590,1112516666678870180),(1591,220690127113060369),(1592,1769943792292634630),(1594,1148557009375371469),(1595,8892253977669620867212),(1596,11678351515),(1597,959367887646474292),(1598,6493974569610130808872),(1599,69826370838587),(1600,6510207008),(1601,65287897906426778783727761),(1602,68726255534157),(1603,70126220951342823417462991),(1604,56628540227591),(1605,2089231806845254059076751080964100),(1606,936845489315389576),(1607,77077913263409231419187252),(1608,37782363340203724858834988),(1609,140202431152343),(1611,454914145603756037),(1612,5172623582532897679568312717508646),(1613,3800484189477118459908),(1614,37936842579973),(1615,981903480318443653),(1618,74356870952059540653473817),(1619,252569994295902161458660843524),(1620,14832804046),(1621,9335043396577402855492),(1622,62128917299232),(1623,77380144799408472895103136),(1624,572013784303329327),(1625,7969822190145161560199),(1626,454917993894682649),(1627,77077913267912831046582324),(1628,990912328840544404),(1629,1085494519158644788),(1630,9408879933363292528692),(1631,62128917299292),(1632,1085497268072390820),(1633,828746454143213701),(1634,1108004270019092630),(1635,567488191758958631),(1636,38083487882363923601915926),(1638,314470925601283958557255327788),(1639,69219046921744689315553428),(1640,1842020078028251140),(1641,28413077566733106960080900),(1642,247615816287224993892413014041),(1643,127008962437160),(1644,62126970576913),(1645,172884213550892417266390405701732030316568),(1646,1031425481684066356),(1647,972895731307700359),(1648,55531511914516),(1649,2555799030065094259274660068925462),(1650,990910679573217413),(1651,309503447969474753250602401796),(1652,549493036112338997),(1653,1040432131183337622),(1654,37782658352987170354176022),(1655,8302034751048126169233),(1656,8301967182757513920662),(1657,4648854256392002174998),(1658,9445881521099398504670),(1659,441397847553171511),(1660,572024226576769071),(1662,1143996227424780312),(1663,1153061708514320574),(1664,48854727042712331440346837525182193668),(1665,8449613206687674122437),(1666,986405427121127564),(1667,972894631594926228),(1668,8449622214436684669076),(1669,118761685901447),(1670,1108007568553951367),(1671,9335137996365948010660),(1672,120411020501140),(1673,8322211924),(1674,53327991848977),(1675,508960090515251217),(1676,29140346839060),(1677,139102651064473),(1678,1153060607593439420),(1680,572025879736934462),(1681,7859236316688711581841),(1682,436871705521192977),(1683,77077913344507014826090704),(1684,4021845122214286106644),(1685,140754602909879),(1686,138554573168781),(1687,255033179546553311831286497284),(1688,8302025743848535875744),(1689,1013428677710069908),(1690,508967237542346769),(1691,1135039063399170237),(1692,8892253978219376681096),(1693,14429642884),(1694,2597141),(1697,30225285519868054475153412),(1698,990910129816936500),(1700,1108005919353659542),(1701,122060287959172),(1702,132506252427473),(1704,572019281996062765),(1705,7932955736241568268438),(1706,1148557009375502556),(1707,2029371555881054167044),(1708,508929300431577105),(1709,959367336950964276),(1710,1139548160517439581),(1711,8449437548705657290792),(1712,3800484189481346703401),(1713,37480722248671019093499948),(1715,4685756755037546512428),(1717,1148550408010080308),(1718,84122639941766),(1719,2576175537620538721078412552167479),(1720,62129789829217),(1723,1837528577726980174),(1724,1148550411701772454),(1725,38386715538020300621275180),(1726,563012081197359145),(1727,609131486839280759284240097288),(1728,1139540462862188716),(1729,1842018980395655174),(1730,563003285440069692),(1731,71334445664062866655125668),(1732,38084742414100367625781280),(1733,76776087812551869449257115),(1734,314474552969038610054706028588),(1735,9445881522749001416924),(1736,2535603286540910613948541442342918),(1737,846779545021481100),(1738,563017029805056045),(1739,72846340961463739788607638),(1740,9335097462319832473640),(1741,1013431976378949785),(1742,140202229817476),(1743,16617114660564635238629881849370001412),(1744,563000534513369133),(1745,30239925387271),(1746,232759024621528839717696741380),(1747,558479892791279653),(1748,8892371100950639321294),(1749,563012082607030308),(1750,828762948495523990),(1751,558480992504234021),(1752,563003285842878544),(1754,1148557009375518910),(1755,8117414157132810461236),(1756,121502545199184),(1757,27204004159657838140555282),(1758,563017030140936269),(1759,122060220809399),(1760,77078097870495646521737366),(1761,572025879535558743),(1762,218254735982601),(1763,118478493705750165850341382),(1766,53330877685777),(1768,1130524467044843668),(1769,436895898266837017),(1770,563012082741321796),(1771,9335178533711067709628),(1772,9076798001585446117414),(1773,1148557009375387855),(1774,88255274563533723457126437),(1775,69827176439887),(1776,2535603291982183741980529763196974),(1777,116561924366501),(1779,1139534415213011092),(1780,12027736550504988786756),(1781,508960090381033489),(1782,15101255833),(1783,14429642806),(1784,69825498677327),(1785,633901773527669423098173849748),(1787,968375087236694163),(1788,454892702778163205),(1789,463893304023654407),(1790,55529901105197),(1791,7932955736791659372584),(1792,140754468692020),(1793,21104030014087648602418576122127507497),(1794,64986551926765506207555719),(1795,27203708975708465048772612),(1796,33539064520742),(1797,56628540219439),(1798,391843405828882440),(1799,3320805788220366635047),(1800,3320805789321354428420),(1803,747680009971744820),(1804,8449599695888791535749),(1805,62129185644621),(1807,9408979023553701331164),(1809,47832447107091),(1810,563017029335531597),(1811,74357129229024811320778772),(1813,14228693133),(1815,65289927187891973176582196),(1816,423386197419933721),(1817,43985028718597),(1818,120960977658043),(1819,9445818463007429484711),(1820,563012082338611285),(1821,139104060399804),(1822,1139548160517742780),(1823,1148541614467727510),(1824,9297717512285738139702),(1825,53332421533776),(1826,62127776063527),(1827,3173222820734921252885),(1828,307043285955912527111399260236),(1829,4685936895723972141081),(1830,572017629976780822),(1831,314469716712371345072197058604),(1832,382838957635182617),(1833,123709689569425),(1834,110621398472192531379216462),(1836,534845108999723981187220381749),(1837,999917878961709188),(1839,30829305680793252013326340),(1840,127558851878951),(1841,901254202544546668358113001492),(1842,16980353230),(1843,495452587550883862),(1845,572013781216305199),(1846,1677885447),(1847,314466089934835922396606816260),(1848,549493036313665555),(1850,9076622339214444511284),(1851,3542193746401240399948),(1852,247606143699950350403966803974),(1853,572024230469533775),(1854,16980090927),(1855,8191178622027588354190),(1856,4575067280097163911190),(1857,7969822202790015082632),(1860,1783478785128718412),(1861,4612127419023585878035),(1862,309510702520629220342969499668),(1863,8117526774614707970100),(1864,1108016365720846375),(1865,391847256133115929),(1866,563003285440184340),(1867,572025878663061566),(1868,1148550411634647206),(1869,454892702644117512),(1870,391843406902665236),(1871,7932924208294592192552),(1872,463904850171043881),(1873,463901001410486280),(1874,76774611649632621593542664),(1876,968356942744461352),(1878,2576175538527306917812122180821038),(1879,414377898519330841),(1880,126458200227942),(1881,9445881521099197178046),(1882,2287643987311497232388),(1883,572025875709927444),(1884,14647264289761727758386),(1885,139103255052384),(1886,314474553005990655443782287404),(1887,27203708975707365537128454),(1888,309501634506904309066553769988),(1890,38388006967750691788636218),(1891,123627312153226566145671193),(1892,30830929201459865328386116),(1894,17593863929873),(1895,33854018585813373099032620),(1896,14610393316862055637047),(1897,38083487882362272186679300),(1898,10773132750418941878293),(1899,55531914371117),(1900,972895731307700377),(1901,14647129172425581174790),(1902,463926292661051433),(1903,1130507972356915350),(1904,68726725238869),(1905,508967235126427693),(1906,1148550411701772327),(1907,38085258954455229361668140),(1908,37782141857665005685907481),(1909,4612194981816908029993),(1910,69827377856572),(1911,77379554490089513793355921),(1913,70126147029240944149037108),(1914,572010485164728400),(1915,572019281593335895),(1916,382843355748802585),(1917,238718270792998917),(1918,55531042127892),(1919,2089231806845364757556692634509333),(1920,563003286044237904),(1921,7933059319581545537686),(1922,9408771827179080302737),(1923,68723436593188),(1924,1787985132931104774),(1925,572024229798355023),(1927,309515537153829871254816047108),(1928,68726255476821),(1929,29138736037893),(1930,76775645018628802216624176),(1931,454917444138770437),(1932,53331481591816),(1933,454917444944371744),(1934,968391031698628741),(1935,3542180229004751282192),(1936,2951785325157102559250),(1937,562996686625349657),(1938,572024230469304367),(1939,572019281995890735),(1940,563017030879060045),(1941,572019280452378672),(1942,43985028849689),(1943,1751930493294796804),(1944,283753167957860360),(1945,314474553079579449162203340806),(1946,38387933077173461364097068),(1947,69825900978223),(1948,70126220757660545743331415),(1949,68726725271643),(1950,563012082338209833),(1951,68726724976693),(1952,689131016531525672),(1953,311990209856341742286021501006),(1954,572025879736991852),(1955,563012082741321813),(1956,311990209856310214339448127520),(1957,62129789599789),(1958,563017031214538760),(1959,38388006891177951707627582),(1960,14646962506250126950404),(1961,30829748429675369062522886),(1962,309519165997571786765207502926),(1963,74357719596934541949083656),(1964,563017031214809165),(1965,270245117720600596),(1966,122060220588179),(1967,34088551882759),(1968,62125561405457),(1969,1031445275444158597),(1970,8892362092100639424552),(1971,139103053717710),(1972,14610393330607360524364),(1974,9076766458802043297844),(1975,67627347927078),(1976,950362887817560116),(1977,558479892791279660),(1978,311990209745647764845791658016),(1979,68725986926624),(1980,1130506872912248884),(1981,123709353820313),(1982,56631426015279),(1983,4686031508153813434415),(1984,50583239294981),(1985,62127776178221),(1986,207992666979528472166138044437),(1987,391835709247488007),(1989,7674768860557446545543),(1990,105784551419031454325784596),(1993,38085775490320789081276492),(1994,37936372719621),(1995,14499388562457818710020),(1996,8449577176787116400692),(1997,727939572700690847966047551493),(1998,3800457171732007165972),(1999,62127776047141),(2001,53803250067910460447424564),(2002,69827377684559),(2003,1139527817807560725),(2004,1736791),(2005,901257829469579458237841375273),(2006,1148550411634614455),(2007,436900845532217353),(2009,68725584339004),(2010,7969682573058819375249),(2011,123616428434603792144596998),(2012,563005485268770869),(2013,37782658352987170354241561),(2014,215417586800046681877540683794),(2015,69825297096763),(2017,4685896367724969664520),(2018,72846303851798961427906600),(2019,224306412576844),(2020,963154829515184409838279139332),(2022,9408920468511067455663),(2023,14942277077601376845828),(2024,22542404354055),(2025,72846562344935913623519272),(2026,15053115174631689027616),(2027,132503634845736),(2028,84122438541352),(2029,37480242588286357860892692),(2030,1819484489450373164),(2032,123709488275558),(2033,47834259382294),(2034,20937876514619975096159613612529664041),(2035,1783494178157273166),(2036,33853944789828779494457388),(2037,779210706197209128),(2038,441397847553171506),(2039,37935902933028),(2040,824257148368265256),(2043,7584186447),(2046,15089684372816524361732),(2051,1837538473264382014),(2057,69825297080375),(2059,16980353120),(2067,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b823d7cbb904ad 0x152a419cc291426 0x7fc419c8330872 0xbd459988870b42) (w 0x1bcc2bc81391762 0x117428381bb0972 0x95c36581310e4a 0x21ba17ac7af087a)) (q (w 0x20ca3d7c8410a5a 0x2ccc26f8d9d0402 0x15e42d084b90de6 0x4c421e82f51067) (w 0x2e9a41ac2570a0e 0x1b740ef86b30596 0x17cc6d58a1f18b6 0xbd428388351092))) (q (q (w 0x117402a813104ae 0x95c2838832906b 0x20d400e843d05ea 0x117409880550972) (w 0x2b4c19342578ad2 0x137c26242f5821e 0x95e12b8884887b 0x16c12244c59bda)) (q (w 0x20d61cb8bf49067 0x214e2aa864311c9 0x27e434f8aa5150d 0x3bcc0e083d890bb) (w 0x21ba0e0c4f5001a 0x95c2aa8055014e 0x29e26282570016 0x21721ecc4c51081)))) (q (q (q (w 0xe841de8a030b12 0x704204814913ce 0x3d1c0ec8395110e 0x19645a58c030426) (w 0xd741ec888d1112 0xcac26286a30262 0x17b412b8441014e 0x13d406941c180aa)) (q (w 0x14a477782ba8813 0x3215dc55510a6 0x306c62f82310402 0x2d2c1cb89f9030e) (w 0x45c7b88e3e830f 0x10ba118c32915b2 0x102c191818508de 0xbec1c081810a52))) (q (q (w 0x190c38185b90b76 0x17842ee8a5d0c8e 0x7640ff82450412 0x168403586a30462) (w 0xe5e17d898e8703 0x8240238a5d0c2a 0x2de412282bb058e 0x10241c081d903fe)) (q (w 0x1c1441781870462 0x1ac54c88870b42 0x1a8c1ae83d9111a 0x154053832b0aaa) (w 0x4c412b81c10cba 0x17bc7304047898a 0x11843828a530cc2 0x72402340a785a6))))) (q (q (q (q (w 0x184c182404784ae 0x2ca2098ca8103fe 0x222a040c08117e6 0x3e02023ca15008e) (w 0x1dd45e2418796a2 0x7062298f2f02aa 0x3782023c0471101 0x8c615485f31fee)) (q (w 0x11747228db11c1d 0x167c745872684af 0x7841e987c30e62 0x28c452982450596) (w 0x11746be806b04ae 0x3f9212bc3e907ce 0x17e479f81838306 0x3cb41f083e704ae))) (q (q (w 0x106a15dc45d00d6 0xc16175892f0e96 0x20aa1c0c23b1341 0x355c20b8a67090e) (w 0x2d445f683e10416 0x3cb46be8c5b0cc6 0x117474e83e914a6 0x8da1ecc1210556)) (q (w 0x39dc36a404b8096 0x3e5450242379fee 0x21ba20dc1e101de 0x11c00f8883076a) (w 0x76c7be83ae876b 0x10be36c8b3d0cfa 0x90c341830f1d29 0xe1c1d78b1d1efa)))) (q (q (q (w 0x1c6420d8739085e 0x232444343af8a0e 0x110643f8886885f 0x26ec12482a5043d) (w 0x1104444421f83c6 0x133402383af043e 0x15437983a90f76 0x17c0f7421f876a)) (q (w 0x90c1238c990502 0x385c44485a50412 0x37bc5d5852d003a 0x154379886f06fa) (w 0x87c02fc6a30972 0x1bcc1d487b70eee 0x28541da85070742 0x1b9c36e421f910a))) (q (q (w 0x22321d7c5071b0a 0x19443798b3b16ce 0x7c44183a108a7 0x1ac499446f808e) (w 0x91c38c9027006e 0x1c644c886e5142e 0x141c81382eb0e72 0x1dfc6ee89ea890f)) (q (w 0x1acc40388110e62 0x1b641d789fb0d02 0x398c4fa44c58a0e 0x157c0f744cd8a0e) (w 0x13141b18cc70486 0x16b44f58bb283df 0x361436e86810d66 0x27d2262c5070db2)))))) (q (q (q (q (q (w 0xce2294c5071a52 0x3c22afc2f30186 0x14a42af83891a7a 0x13141b18cc70486) (w 0x121c0f785a5003a 0x15fa0f7c507030e 0x13161fc8069037e 0xeac3de87711f9e)) (q (w 0xa0c12182490422 0x141c0c38d850dba 0x1312294c26904d6 0x3b4c3de80e50ee2) (w 0x27d446882110756 0xa0414282430492 0x9ac28381870a52 0x12e424381ef04d2))) (q (q (w 0x15402386510de6 0x221450a846f043e 0x7be0da840a81cb 0x1a8c2aa870f0d86) (w 0x39410fcb890e36 0xb02124c3a1008e 0xe842ae8269836a 0x1a9407280470e36)) (q (w 0x7c12488730583 0x87e10f80468493 0x13540dd8ec71081 0x163c2ca88111016) (w 0x1b6436b84fd0c02 0x121e236840d0ca2 0x1c6c2aa84d50515 0x3d40ff83208517)))) (q (q (q (w 0xcac444888706ba 0x15424383830516 0x1c4431b86ad0d2e 0x2e2438786c30816) (w 0x220c2aa86a315c2 0x3d6023871b003e 0x18dc30f8bff00a9 0x7c44185550e22)) (q (w 0x223407a80470e36 0x7c124888312da 0x2b8207ac3a101ca 0x92638d86a30aaa) (w 0x84c12181db1681 0x15743d28a371d62 0x9e412482c1141a 0xe84072871b01ea))) (q (q (w 0x11a072c04700aa 0xfd425440f588a6 0x90c1238c99061e 0x1c6420d8739163a) (w 0x15c7e742498a0e 0x17c70b877d0412 0x9240c3837d1bde 0x141c35180550de6)) (q (w 0x3a642f88a5480af 0x15423a86d50bc6 0x17e28386cb008e 0x1ab402f852d06f9) (w 0x222431b86331402 0x1bcc442886f00ae 0x1b2c00f804700aa 0xde202bc56901ea))))) (q (q (q (q (w 0x3a8c10980371bb2 0x370201bc507030e 0x27cc19d861f022e 0x1c4202fc6a30426) (w 0x15a45fd805f16ae 0x11c32886f31676 0x1c6437240f580aa 0x92628389ab0e72)) (q (w 0x272412e81d91f45 0x1ab436c8a6f110e 0x222431b86330d2e 0x221428381870492) (w 0x1b2c02a804700be 0x15e072805701ea 0x17e81382491109 0x21ba02bc56900ad))) (q (q (w 0x15e02b80f58776 0xd1402a8ea11111 0x187c4f9428b808e 0x154446888917de) (w 0x11c1458619008e 0x3a52145c5690d46 0x84c01b81551bb2 0x3e5c3ab40379d46)) (q (w 0x30c3438939066a 0x744e484a90946 0x11c01b888910fe 0x141c0c386a3003e) (w 0x2eac02a80e50516 0x141c02f81871d6a 0x15407286f30516 0x1a7a01bc88500ae)))) (q (q (q (w 0xdc4414057877a 0xe1c59e4037803e 0x1540ed83b50a0e 0x90c1408c9880bf) (w 0x2eac4448e170412 0x21bc56787af1bde 0x141c35180550de6 0x220c44283b500be)) (q (w 0x3d401b8279003e 0x7c145888280bf 0x61e175899082ab 0xa2e36c82850da9) (w 0x15a436586331111 0xcd410989111106 0x141c14586810d5a 0xdc13c80e502aa))) (q (q (w 0x221402f8055003e 0x1c3c361840a806f 0x1554351871b1712 0x1d8c4d886e880bf) (w 0x1c6c29380c91aaa 0x7c10f88828193 0x11a10fc0f5006e 0x1ac7ab41a38346)) (q (w 0x18dc35181a31082 0x280c4448cf50d26 0x1554072821f00aa 0xdc38d801f1106) (w 0x38943a24037808e 0x14c12240e594ee 0xc3c57a8889163a 0x201c26683af01de))))))) (q (q (q (q (q (q (w 0x19443c8873117ca 0xdc2d38719008e 0x14e28380551782 0x141c36c8f6f1111) (w 0x128c1878fee8347 0x141c2e986831d2a 0x68c44482a3053e 0xdc029829f0546)) (q (w 0x37bc5c9405380aa 0x1bcc437842f1756 0xed42d280530d46 0x1a2207ac88501ea) (w 0xc2c444859d1ac2 0x2c4c59e872f0d9e 0x141c02a805303c6 0x68e00e862280a7))) (q (q (w 0x221400f805500a6 0x7c44180f5076a 0x14c237815480a7 0x9241508bb281eb) (w 0x141c2d390270e72 0x1a1c17880e4843f 0x2ed438b40e58d02 0x382c07283351766)) (q (w 0x39628385a70426 0x7478b822913ad 0x84c07285a50b3a 0x1bcc283821f1112) (w 0x15401b80470ca2 0x14c07a8885003e 0xe846da845080a7 0x1bcc59d81551106)))) (q (q (q (w 0x11c02986370ca2 0x14a072c3b5003e 0x221a029c04710fe 0x68c02980e51f72) (w 0x3d600f805500a6 0x382419a82a117c9 0x36146e6823b0d0e 0x141c1e3866713ae)) (q (w 0x3d42d38053110e 0x11c32880550a0e 0x1e42029c0e5006e 0x14c44240e59ea2) (w 0x220c064888c80a7 0x14c00f804700aa 0xdc16382fe80ab 0x14c00f888300aa))) (q (q (w 0x4dc2c54037808e 0x323c03a84d880a7 0x1c6c1dd826880ab 0x19c420540758d4a) (w 0x32631b871b0e0e 0x23e401bc0371101 0x26b4686873e81eb 0x1af424686a30c92)) (q (w 0x2dd418e41558a62 0x23c20d1c45d0742 0x19c41781a318c2 0x221401b848d0ffe) (w 0x68e35186bd1116 0xef4488861715b5 0xff40aa87150816 0x68c0dd81bd105e))))) (q (q (q (q (w 0x117442086bd006e 0x3d443788851116 0x152a0aac6f31756 0x187c32d841907c6) (w 0x309a0d1c4e308ba 0x382c16a421f93a6 0x9e46e2893f0f3a 0xef44888b5f133a)) (q (w 0x19c0d18bc70742 0x32b44e585370ffe 0x123435184b90de6 0x21bc0aa80370d7a) (w 0x222c22e88890e4a 0x68e07a8841110a 0x44c29880570e29 0x6ec0de8bab105e))) (q (q (w 0x2214420845d0346 0x1c9435e81551116 0x15e07a80370de6 0x55603880770019) (w 0x2ff20d1c113064d 0x13f46c7888d1eee 0x32b44e5853709c6 0x15c35184b90de6)) (q (w 0x6da114c8851116 0x1c443258c231d52 0x8ee442888b08ba 0x45c69d88f10349) (w 0x20bc11d83a1184e 0x8a40dd81bd1756 0x15c442886f1082 0x15e07a80370de6)))) (q (q (q (w 0xc720d2c4d31db1 0x19c41783bb038e 0x117424686a30ffe 0x290c42088851116) (w 0xeec38a4229806e 0x8a40dd81bd105e 0x2214445845d0d7a 0xdc02b8a431082)) (q (w 0x2eac02b832b0e16 0x146c20540578de6 0x1a8c63a8ddb1c3e 0x1dc4af81948453) (w 0x34e4297808b00e2 0x22c63e419585ca 0x8ee78e840b001a 0x92601b88f91081))) (q (q (w 0x9a60fc85e904c1 0x8ea10fc21f006d 0x1234505423b838e 0xdc02b829f89a2) (w 0x236c7b38ce480af 0xb0624684d31cb6 0xdc24686a31a19 0xbfe0de8ecc858f)) (q (w 0x1cfc213882f1f4e 0x258c60d89ad15b6 0xb1c35e8037091a 0xb1e01b8f6700ae) (w 0xe8408b88f110dd 0xb1c3218a2d099e 0xb04420848d0d46 0xb064428057006e)))))) (q (q (q (q (q (w 0x2d7c4d58f5f03f5 0x221c2f28026858f 0x187c321865b0be6 0xe843198a2d0d26) (w 0x11744468fcd058e 0x222c013c5c9006e 0x3d4420886f00ae 0xad2160c8850582)) (q (w 0x23c450b83a10412 0x1a8c32184cf022e 0x327a185c037091a 0x297c01b8d9d07fa) (w 0xb0402b848d09a2 0x2dcc2bf42c1806e 0xd162468dbe863b 0xb061608379806e))) (q (q (w 0x2f3c00683d70815 0x34345a583fd1952 0xdc160848d0d46 0x21c16f80b48583) (w 0x1124006807f00ee 0x67c0d689110286 0x1a8c26786431a1a 0x12341608643145a)) (q (w 0xdc14f803700ae 0x2dd40458b7a80af 0x10c4205407f905e 0x144033854b00fe) (w 0x15fc3ff857d0a02 0x1fa043cf770972 0x2bcc2058d3b00ee 0x2444223407f905e)))) (q (q (q (w 0x27c61f8a291a76 0x20bc5ba82e500fe 0x112205ac44b08be 0x1fc235863d013e) (w 0x2d404381bd105e 0x1bcc124888d07fa 0x221447c848d0d46 0x15e01b80570452)) (q (w 0x285a03fc2291119 0x203479f4087964a 0x273402b40b584d6 0x293a02bc0370d46) (w 0x21bc44486a318c2 0x6b602b8037091a 0x322c40582f71781 0x8a608c8b251c16))) (q (q (w 0x133c69d8111071d 0x117479683c11952 0x15c01b848d0d46 0x3d4437830b1082) (w 0x3d6442888b035a 0x3d2088cdef099d 0x1fc07ac0371812 0x8a4751407f806e)) (q (w 0x3bec0c38889149e 0x3c3a0d6c86f05d6 0x221c0f18ced0d7e 0x3bec0d6830b1b52) (w 0x1ac43782eb07fa 0x9243288057006e 0xdc1a280f500fe 0x3d61ae847680ff))))) (q (q (q (q (w 0x5240c9818f01a5 0xf042678bcf0226 0x222c3828b17105e 0xdc24686a300d6) (w 0x5441ae84b9003a 0x34e03f824900ae 0x87a0c9cc071765 0x3c7202bc05700d6)) (q (w 0x309a0d6c1c7191e 0x6f441781ad1a76 0x1fc124803700ae 0x14d4442837901a6) (w 0x15e2b480370d46 0x34e203fc6e3071d 0x43468340d383a2 0x22320d6c48d09a6))) (q (q (w 0x2ee4445421f934e 0x203210fc21f1102 0x231a114c9c11b2a 0x130c2674249934e) (w 0x3f62113c6ab044e 0x3d0c44e429f9eba 0x15c27184310972 0x17c43c38e268583)) (q (w 0x4e43108d711c92 0x15c391888d1112 0x2ebc185c45d0ade 0x10c428385051886) (w 0xb0427e84e30a6e 0x2204656845d0afe 0x12e47a48cac8583 0x11142f0434588ba)))) (q (q (q (w 0x3a7c4ba869b099e 0x1a9c1aa813f1472 0x15c1a2889c86f3 0x175c2f28876868b) (w 0x1a6430f86f519d2 0x133c72487dd08fa 0x2ebc62881391c4e 0x11742838fd50a0a)) (q (w 0x138c29b86a70b92 0x1be43c58902875f 0xec6b887d10c52 0x105478c84191bd2) (w 0x17cc6f0403b88ba 0x2dc4357882b1e4a 0xbac267847d0076 0xd141d788710272))) (q (q (w 0x32b42bf853709c6 0xb042e486a706f2 0x210422e84310972 0x4cc07b80de8077) (w 0xf2443540df892a 0x37a44918af11dfa 0x9da099c57f175e 0xec44540df81be)) (q (w 0x108201dc21f0816 0x13fc2a588c70862 0x272c6568b191742 0x12e4462889d08ba) (w 0x7b435f421f80ae 0x1647c18dc5120e 0x2154628877f002a 0x3b458c8fd502c2)))))))) (q (q (q (q (q (q (q (w 0xb06656854108ba 0x35dc3d088cf05a9 0xd0c79b8d711e96 0x117402b8f15112e) (w 0xb0465685411396 0x7ec50b43438972 0x57c43780e300b2 0x131c08b814b02b6)) (q (w 0x32b429b83430b92 0x87c2b7815109be 0x21ac35f41fb8076 0x314448387791b8a) (w 0xd1602c80150a82 0x15f422683f916dd 0x5402c834506f3 0x271400ac16110aa))) (q (q (w 0x87c0fd8899109a 0xee01d81510972 0x13fc20684b917f9 0x2274656845d0afe) (w 0xc2a0fdc03b00ae 0xd44c5421f881a 0x247417781690e6e 0x126c72481330a1e)) (q (w 0x1a9c6f48e270792 0x4bc7ec821f0b92 0x14dc25c81c50272 0x1f343bc8c4f09fa) (w 0x15fc5d7850718a2 0x103429d840308ba 0x7ec4208cad0a82 0x39c2099c8810076)))) (q (q (q (w 0x4cc445421f8b9a 0x233c00780948267 0x15042e4831d1a96 0x138c0fd83430582) (w 0x117465689cb0a6e 0x137c01d840d0972 0x256099856f02a2 0x2264462884d0029)) (q (w 0x12e40998151012a 0x5601d840d00ae 0xee4e284b91b11 0x34c05e84e11ee9) (w 0x20ec03d81d105ca 0x112c22f844d0ae2 0xee02b84b90076 0x34c05e809f0841))) (q (q (w 0x231c03d81d105ca 0x117c22684651076 0xec2be857b0896 0x194402b889d10a2) (w 0x89c6b6403b802a 0x87c10e409582d2 0x382458f89391ebe 0xe346bd826d0d6e)) (q (w 0xbac4918af10502 0x247404a86648267 0x4e4097813310de 0x13f42a085370972) (w 0x31443c287590a0e 0xa7c0e28c4f0f66 0x1ecc5d7813310de 0x313c20187590f0a))))) (q (q (q (q (w 0x27145b184b918a2 0x15fc28385410a6e 0xd5409f8168812b 0x323452b80de825f) (w 0x20bc03d82e5017e 0x4ce22580df838a 0x210404a816988be 0x2bc201dc03b002a)) (q (w 0x15f204ac9231b4e 0x15f422f88410266 0x2f201dc0150076 0xec44040bd8cd6) (w 0x102c5d082488077 0x3eba099c431089a 0x2c5427f84a70a96 0x71c69c813313aa))) (q (q (w 0x15c25c883b05ca 0x18402889c501da 0x2152099c05900ce 0x5844e284b9068a) (w 0x164099837901da 0x3b44e2816100c2 0x34e405e41339102 0x4cc01d40bd838e)) (q (w 0x3ee41144015802a 0xee29d85410d5e 0xb9469c823d0179 0x4ce02b888e817b) (w 0x3f640068103025d 0x1aac6ff83490602 0xd400641fb86aa 0x38407b8103168e)))) (q (q (q (w 0x1dc531800c8207 0xe3210fc0bd00e2 0x2ebc57889230502 0x124438042278f6a) (w 0x92604a8229874a 0xedc54a88d314d1 0x21bc0fd8bd70742 0x242180c139111a)) (q (w 0x21bc18081fb175e 0x4cc0dd891d0272 0x542b9857709fa 0x285a048c5050a0e) (w 0xf9472f80070252 0x25407380ef07c6 0x404c1138c430452 0x15dc2b985070122))) (q (q (w 0x24600a81330972 0x14dc437829f025d 0x37c44540ef8376 0x15e4225845f08ba) (w 0x4cc6f8810301de 0x2ac1e18b1681bf 0x3d2c3308b111af6 0x1be444583a3074a)) (q (w 0x12e42ba853b15da 0x117444540ab9be2 0x4cc06f80ab0af2 0xf1c24f882a8157) (w 0x360c5ef83eb0786 0x7cc55d40ef85d6 0x344d68277011a 0x103420580a3014a)))))) (q (q (q (q (q (w 0x223404a80ef0806 0x1f3c6f4408d9fae 0x3ee43c08ead0786 0x28e1d28df10076) (w 0x6dc0bd81790119 0x28c09c8b370366 0xe8437b83a50746 0x14dc2ba853b15da)) (q (w 0x37c438c81bb0972 0x5a42bc408d8ca2 0x37c09980ab011a 0x23642080150122) (w 0xc4a048cfbf1ca1 0x25141d38f83141e 0x13fc0768c430f7e 0x28e5e480910a0a))) (q (q (w 0x2445e48b110c4e 0x2ac10f888a8157 0x6ec44785770ae6 0x35240de882f00ae) (w 0x2ae6f7886f0d56 0x19b4670828119a9 0x3b40558df11d5e 0x137c00a8057111e)) (q (w 0x2ae046856f02a2 0xfec1e483c7059d 0x15dc2838e8102ae 0x37e4f688d905d6) (w 0x1c642548ce11785 0x30bc14080df0207 0x5405588d913da 0x92200ac08d01da)))) (q (q (q (w 0x2362b985072026 0xb1a00ac0151101 0x2c7c1d180ab8c42 0x2ae37c80aa81bf) (w 0x2ac3308b871621 0x159c5cb40ab81be 0x128c5d784a68253 0xf8c0318b150806)) (q (w 0xf745b083fb081a 0x17042df80310782 0x14ec27f84ee825f 0x2c5435b8c0b06da) (w 0xf0c1e4860516a6 0xf8c2e9823f07f6 0x3d2c2f8812f0b36 0x188406b8bb71ae2))) (q (q (w 0x222422e85a507d6 0x4a4205412f802a 0x4a63088613134e 0x542f6812f1115) (w 0xdec71c412f8266 0x37c444586af08ba 0x5a628387391382 0x22ea097c133025e)) (q (w 0x3dca0bcc8c11dba 0x3b7444341fb98fe 0x22d4391849c843f 0x87e02b856f043e) (w 0x5a445f8edd1171 0x540978179043e 0x2b546b8412f80ae 0x20bc094864c82f3))))) (q (q (q (q (w 0x1eb210fc56f09fa 0x15fc2bc84250a76 0x8a622e85c91be2 0x87e22e8635043d) (w 0x314461080431db5 0x37c42bc84250452 0x172425c814b043e 0x21bc00a845d0c6a)) (q (w 0x2232097c133025e 0x222c099812f02d2 0x19f46ef8c42825f 0x200c4e38667175e) (w 0x1274443421f83c6 0x4bc2b780570e46 0x1c4c10f4229802a 0x117411481691172))) (q (q (w 0x87e0978133002a 0x2d8441082850b65 0xf1c3338c2d0b6a 0x87c45b8fb903c6) (w 0x4be0978133002a 0x159c0c58c770815 0xedc04e8b97035e 0x71c0a589ad073a)) (q (w 0x159c73f418b934e 0x52c235809f11c2 0xa4573421f838e 0x6743498e2b051e) (w 0x90461c40298dde 0x8fe562898a8453 0x14cc04584710b1a 0x87c0c589a70816)))) (q (q (q (w 0x672124c8bf106e 0x36471589ad1316 0x16842f18bf11732 0x78c33340d98c1a) (w 0x3646f18bf0850b 0x2b1206ccaaf0c0e 0x102c4c5808b08e2 0x13f410f89a7007a)) (q (w 0xa3e09580ce807b 0x251206cc19901b1 0x7640ed8ae71cfa 0x2b9c13c8202853f) (w 0xc5c1c1838d09f2 0x76c1c64203853e 0xf04502897b053f 0x310c3da8baf0406))) (q (q (w 0x141427f850709fa 0x85412242038c0e 0x5dc18942cf80b6 0x1cdc09582ef019e) (w 0x37341e4849b07d6 0x2ebc3af876909fe 0x1cdc58a828e8257 0xc4c20d858306ce)) (q (w 0x9ac13682ed05ae 0x22320bbc7a10ebe 0x4ac41781770406 0x310c2828571175e) (w 0x194476e88870972 0x4aa0bbc50702a2 0x22c11f412b88be 0x62c4d3840b0052))))))) (q (q (q (q (q (q (w 0x22340e28607043e 0x20bc0df857d0896 0x1dcc44381770256 0x12e427e85071886) (w 0x3b744378151025e 0x133a014c01507c6 0x14dc29d83eb0452 0x3b6a095c71907c6)) (q (w 0x117c0df876f07d6 0xa409585790af6 0x544355813307c6 0x20a014c86f027e) (w 0xfc12280af03b6 0xfe03483f1008a 0x20bc124803d1119 0x15cc6f483c9007e))) (q (q (w 0x310c3a185070ae2 0x13fc28287a70f96 0xa7c18a403d8972 0x76c5e5403f8626) (w 0x1146e68245048e 0xfc2508d8300b6 0xf414486810d6e 0x1f4c3da87a1103a)) (q (w 0x13fc28386511886 0x364444403d8a0a 0x37f44104083911a 0x141c1e388030b5e) (w 0x20c44340af89fe 0x15f40dd80af0107 0x141c01e8541089a 0x4bc32884b9002a)))) (q (q (q (w 0xf6014886f0266 0xc341648f351055 0x6fc122824703b6 0x9041fa876b008a) (w 0x284425184a50f46 0x37c42bf84cf08fa 0x36629d8537050a 0x36422a803b0105)) (q (w 0x4cc0978651038a 0x21bc09f81510d56 0xf414287190052 0x6ec041403b802a) (w 0xa1401d84050af6 0x194400a8029007a 0xa64378133025e 0x1ed46d38fc3200d))) (q (q (w 0xbbc35f803f0626 0x24473683c9167e 0x2ca42bb85731e5a 0x2104076806b1842) (w 0xa1a01dc5070a0a 0x14dc0a584c908fa 0x2e14123403d8d56 0x2d1c020867f1b4e)) (q (w 0x3abc04884a50cda 0x2104076806b1842 0x37c4142803d080a 0x21bc01484df0076) (w 0x12e400a856f0266 0x20aa014c12f0ca2 0x2efc7508f5f162a 0x25404686b70746))))) (q (q (q (q (w 0x13fc283902705d6 0x310a01dc8ef0a0a 0x117411388111f56 0xe8c44585050a0e) (w 0xf625c803b1c8e 0x19f42fb8ddf1af5 0x2bc4e3881b1c8e 0x4cc01e83c71832)) (q (w 0x13fc01480150972 0x28fc006403d8a0a 0x4e44658cc3013a 0x71441782391c0a) (w 0x1cdc1088832807f 0x13fc6bd8c4303b6 0x2bd43b740838a0a 0x32041fd81bf00b6))) (q (q (w 0x12846e68083089a 0xec07680e71c8e 0x19444479027015e 0x5402b84b9007a) (w 0x844704403b8052 0xf65788095168e 0x14ec37b80ef0805 0x285a02dcdf10af2)) (q (w 0x245c3648ce70086 0x27c4c3408391f6 0x102c046c82f18aa 0x71401f85330a3e) (w 0xf0c02d403f9082 0x223202dcdcd08be 0x391c1d0805b007e 0x12e401e80e101da)))) (q (q (q (w 0x23bc6f887190656 0x1c6481380830266 0x5401d813311de 0x18a43bd40298052) (w 0xc4c6d783148077 0x2c146ef880c807b 0x9ac1768f3f070a 0xfe28085090d5e)) (q (w 0x2f202dc0291101 0x87c11d4083838e 0x1f2a048c7df05ca 0x1702057c3f118e2) (w 0x361c2e340bd8bca 0x366170860b03ea 0x340a073c33d13c1 0x330c00640ef8ace))) (q (q (w 0x15846df412b826a 0x6442a7412f8926 0x4d66f38a510e3a 0x7240da893b0815) (w 0x7ba0bbc71d0aae 0x6460e489350e36 0x25e428b867b0815 0x324c20541b58e3a)) (q (w 0x7be6938afb08da 0x7d644285071119 0xb644b942039102 0x8a61c38f5a844f) (w 0x8ee1f183eb1d7d 0x343211fc01b07a5 0x3a418a42418d4e 0x296a124c3d3047e)))))) (q (q (q (q (q (w 0x133a142c54d0aa6 0xa1e24984fb0d16 0x38ca147c6211bd1 0x11140b2429f8792) (w 0xaba0b2c6a70bae 0xa9e1d282a71c8a 0x1e42049cc790125 0x242157c385070e)) (q (w 0x2f941234301934e 0xd0e667840a8617 0x1b5424083c31019 0x354a1a2c4a50952) (w 0x12e6df869d0096 0x134429182850369 0x4d438e8376836b 0x12c0db436d8a56))) (q (q (w 0x3ee07d8fd88097 0x5c40b680f71fb1 0x26b46c9827681ef 0x7cc14d4171844e) (w 0x89c0b889ad05be 0xe145a44085810a 0x12e0a5804a82e3 0x83e1078f37048d)) (q (w 0xa6e08c8cc916bd 0x165a16fcd0b0019 0x4f426543799ca6 0x2b7c69a413d801a) (w 0x2e4205437b905e 0x36e06d8d8a873b 0xd061a08a7d036d 0x3a4578818d074d)))) (q (q (q (w 0x1eec20388cd19a6 0x101c4b543a78f52 0xc6a1d7c543119a 0x238c1dac40307d2) (w 0x3f1a1e3c57307c2 0xf2657883e90636 0xe1c09082eb19c5 0x2f62d080bc87af)) (q (w 0x17942ec43e58be2 0x35e21fac5a11472 0xff40c843f99472 0xa541cf41918a4a) (w 0x1754682851d0d8e 0xe7e51c8d96852b 0x106e51c8edf0c65 0x12c2210c3c118d9))) (q (q (w 0x3e0c7b944259b72 0xd2c7f8813a885f 0xd5435485e71472 0x1ee03d80828277) (w 0x73404780fb1d05 0x3ed2047c4d706aa 0x74c017880901fe 0xbe0838c4509ae)) (q (w 0xb1203ac55d00e9 0xb64113809b0846 0x71c488842b04ee 0x3ee0e38feb012e) (w 0x2bc2059c0b30855 0x14ec2a08de102e2 0x1abc735845d173a 0x14ec11d41719542))))) (q (q (q (q (w 0x2a8422e8b9d05b3 0x2cc1ba417182e2 0x8ec41240b384ee 0x35c357853b148a) (w 0x2e421bac3eb08ba 0x20c41744238a7e 0x32215c05100ce 0x193c3394431801e)) (q (w 0x9c4171860b0112 0xfbe1f7800c84e3 0x34ec2f2822518c5 0x14c439d80ef1112) (w 0x123429884b51c32 0x13740708887111a 0x255a222c2eb0626 0x5644e54447891a))) (q (q (w 0x13f422388c3162e 0x123452684b10782 0x14c4458444781c2 0x123407084470962) (w 0x321c7b384b0888f 0x212442785e50b42 0x220c24684471096 0xbac18980e1088a)) (q (w 0x2ac5548cac888b 0x22f44608bdb08ba 0x123407084b50782 0xbac18988c11526) (w 0x34b469b819a8157 0x170c2e084ad07aa 0x1a9c2f285a101b6 0x2ac45640db891a)))) (q (q (q (w 0x26840ec832b01b6 0x1b2c175831301c2 0xe946a140db89ba 0x37c16389170337) (w 0xf5645b88bb1156 0xc4c4d0801701b6 0xf9477640db85d6 0x212c428884907cb)) (q (w 0x17942d08c86888f 0x2ae24680ab0893 0x2c5c48b80591cf1 0xf0405588a51152) (w 0x3844d081d91032 0x1122055c2eb0626 0x2ac44f88ad091a 0x38440c8d110dc6))) (q (q (w 0x111c06d82eb0626 0x1c8c22289a103b2 0x1c8c222844707aa 0x268418981d9002e) (w 0xa9441640ab85d6 0x2ac0908e930672 0x38c4d080170b4a 0x22aa06dc2eb0626)) (q (w 0x5c05588bb0e82 0x36c17583131342 0x2c946d1872c8157 0xb1c1d280db8f22) (w 0x223c1eac2eb01be 0x38c4d080171116 0x3da2222c2eb0626 0x142428085a90faa))))))))) (q (q (q (q (q (q (q (q (w 0xbac47d8eed0d5e 0x79c22244479342 0x210444280ab1342 0xe6406f819a8157) (w 0xc54140888b058e 0x3e0c1ea419b85d6 0xf5607180e908ba 0x66e0cd84459116)) (q (w 0x223a224c9250b61 0x38220cdc8850336 0xe343c1826d043a 0x3cbc08c87ab0e56) (w 0x21a10ec2811d02 0x33e415780879ea6 0xa0410e86af070a 0xbac61783151bf2))) (q (q (w 0x66e0cd844504db 0x1c3424882a1176d 0x66c462845d058e 0x21e04387908337) (w 0xa9a0cdc19b1109 0x1f4a150c2eb0922 0x1e5428485011cf6 0x1abc1c28c1d0be6)) (q (w 0x2ac0cd8840854f 0x227400b87408157 0x23644d083131122 0xa8401e419b85d6) (w 0x117416383d50072 0xbac22488a51122 0x540cd8373002a 0x120466640398156)))) (q (q (q (w 0x352c25384570a6e 0x329c0078c9d053e 0x2824136889f0502 0x22cc4de801f11b2) (w 0xbac01c88af1126 0x2112007c0ab09be 0x211c421801f0052 0x322a007c0ab001e)) (q (w 0x117406f86211e96 0x38c4d080170aa2 0x1d92014c2eb0626 0x14ec4788175164a) (w 0x1adc80983a306e2 0xc4c07189a1002e 0xa4445403985d6 0x117406f842e8053))) (q (q (w 0x2ae175855102e2 0x37e5928f1918a1 0xa601480ab1115 0x223a055c01510b5) (w 0xa0c27340298052 0xc4c00b80e31916 0x2520b8c2eb1342 0x188458f82eb0aa2)) (q (w 0x33647ce824882eb 0x70c7ac85f30da6 0x5d43578aa11e8a 0x1e443e281710822) (w 0x188458f87950ee2 0x1e4433c82eb0aa2 0x2c7c1f582eb0aa2 0x9f477141758c42))))) (q (q (q (q (w 0x2c7c0b881750337 0x22bc45986210aa2 0x210400782eb0052 0x574736812c801f) (w 0xbbc5078dc50a7e 0xf32014c7590626 0x2c5c0de817185aa 0xa40718dc51e32)) (q (w 0x1e6459689530fa6 0x1e543cb873112d6 0xb5433140298f22 0x37a459f85ad1a2a) (w 0x1cac3e5879b08ba 0xdce036888c8543 0xc4400b82a11cf1 0x122a1eac31301c6))) (q (q (w 0x1dd42cf86891c86 0x390c5fc442f83da 0x16ac331868905aa 0x10c68a83c50b5a) (w 0x10bc1ea8059162e 0xc44189801701c6 0xa435b82ed1ca2 0x150437d43d588ba)) (q (w 0x14241d344458c4e 0x14fc77b83731e02 0xa435b844507aa 0x116c20143a788ba) (w 0xc4400b87371cf2 0x358a1eac31301c6 0xf5402c8b170b5a 0x150434086af0622)))) (q (q (q (w 0x2f247928d710a76 0xe9e22e83a70c52 0x2234224c5311551 0x57c228c883002a) (w 0xdcc60b80590086 0xc5c34080e9148a 0x189c7cf86bf0622 0xe9e22e83a71e96)) (q (w 0x7b41f887c90ee9 0x2c5a229c16100c2 0x37a2232c0610036 0x1f243ce81bd02e2) (w 0x1dd43bf877908a6 0x126421781ed000a 0x18a422e8883002a 0x1618a84650c4e))) (q (q (w 0xfc416a87a10fa1 0x3b3418e85f50cc6 0x189c314845d0582 0x2c5c06683ac82e3) (w 0x2e0c6f442c182ba 0x1f5c3cf87cd05aa 0x55c0678e1b0fa6 0xa840b881bd0582)) (q (w 0x1194313862908ba 0xd9c5968005062a 0x3dcc35b836306ca 0x39b41d38f8306e6) (w 0x37a2002c62908ba 0x1f345968e97147a 0x1abc1c282af12d6 0x3e0c3148627000a)))))) (q (q (q (q (q (w 0x37a2002c45d074e 0x7b420b87750f92 0x16b476440cf96a6 0xc5423280cf08b6) (w 0x3c9429d85410d02 0x3e0c1b98f731792 0x33e63f8d7108ba 0x1abc4948f2512d5)) (q (w 0x1463f80cf02e3 0x1622e83a71f06 0x3714331879d05a9 0xc7478c841900ce) (w 0xdcc228845d1396 0x38c076845d1f06 0x189c31483a7000a 0x2cb47a68944819f))) (q (q (w 0xe14157896b1b8a 0x18a431380cf0d5e 0x38c22e83a71f06 0x105c6f44005800a) (w 0x1ecc2a08c4f0f92 0x3dcc1c68bc90f56 0x5c422e8f8306e6 0x3e0c0028d7118fe)) (q (w 0x3c445845d074e 0x14ec1ea4005911e 0x1adc1768a591e16 0x18847a58f270052) (w 0x3482014c45d07d6 0xa463f8f7312d6 0x11743108f271e96 0x3c002888f1116)))) (q (q (q (w 0x32b2002c841110a 0x3e0358b9b01be 0x32b2014c0390ea1 0x15045b840cf994a) (w 0x272c78c80ed0a76 0x37e0358b29195a 0x5c60a586691b7d 0x2cb43e8894f0079)) (q (w 0x39b43138b7107e2 0x16c24c8aa902f2 0x159c65f8e65082a 0x1ac58b81710a6e) (w 0x37c195803b08ba 0x1a740b7406d80da 0x8c4214820681bf 0x32fc466850112d6))) (q (q (w 0x11746be803b162e 0x2b24357806b1e9a 0x3efc29b824082f3 0xe3c57880951602) (w 0x16c24685310892 0x2c5c1e0888d1466 0x3c22e803b00d6 0x1f1412442318732)) (q (w 0xa41c282af056e 0x8c43578f4d1f76 0x2c5c1758399001e 0x1b2007c03b00d6) (w 0x22345198def0b6e 0x2224007886f06be 0x14dc0b888828053 0x5a47a6817904ae))))) (q (q (q (q (w 0x3c43780290d5e 0x140358b171112 0x3c640768c52801f 0x1ac5948cad1396) (w 0x3e007888e8053 0x15f4288844d1ca9 0x1fc440f8c510af6 0x3c64076831b164a)) (q (w 0x1ac5948b9b0e52 0x2ba036c2eb1df6 0x3c44540af8086 0x28c35a8b70801f) (w 0xf8c22e8a59197e 0x18846b884171c96 0x2c12051c06b162e 0x25145a982ed18fe))) (q (q (w 0x3d2c20b80a30a76 0x35c58b86211ae2 0x223c1f1806b08ba 0x25ac1b183748147) (w 0x392c6908aa1173a 0x223c22e8d7d01ae 0x222c002800f0146 0x3cb421980ae800b)) (q (w 0x224c298838f0782 0x2ca40af80e101da 0x3e75d8a8f00d6 0x409c46c8fc913d9) (w 0x1444240a385d6 0xc3c7e88732800b 0x35e5e086d90f2a 0x5a61658f31057d)))) (q (q (q (w 0x5c63c6876d0385 0x29140768179831a 0x8c603586af02d2 0x2102124c5671a19) (w 0x17cc11f4005800a 0x1e546f08de91e0e 0x14fc28387c50f9a 0x15fc6288c4f0a76)) (q (w 0x1abc22e8f77195a 0x126402b87f4847f 0x14446804704af 0x228c01388728543) (w 0x32b429b86cb00ae 0x32b47bb83c6804f 0x345215fc9cb0a02 0xafc43742c1897e))) (q (q (w 0x9e00282a1004e 0x64a15fc0571105 0xbac16381211b42 0x15cc4378bc108ba) (w 0xa8401382bf0de6 0xf5c1e44027800a 0x21bc65f85010a12 0xa8437982bf004e)) (q (w 0x51c5804027800a 0x2224319841b11da 0x15c26e80470776 0x14dc01386cb000a) (w 0xa844e584fd195a 0x190c64f800c8327 0x28b469581470282 0x11c29b87250836))))))) (q (q (q (q (q (q (w 0x23b20a0c3bb0d96 0xff431980fb1602 0x2e412c841c81f7 0x31f405b89150d36) (w 0x327c006814702de 0x3ec4df856b0116 0x1f7c1fe882f02aa 0x28e40a08cbf09fa)) (q (w 0x137402383bb1112 0xa84365800500ae 0x64c0de81bb004e 0x2a5c45f40279116) (w 0x1c341c083cc8117 0x383418d83390556 0xbac2de81211d26 0x229c43e83e907c2))) (q (q (w 0x2de0358b1708ba 0x38432184b31441 0x12fc1ef815d1952 0xf0402385370a72) (w 0xe7205cc06b162e 0x2c040a3816f1e0a 0x2e465f84fd096e 0x229c05b83bb07fa)) (q (w 0x6ec28c808b04ae 0x137402386f30052 0x2c5c1e0800500ae 0x36a014c02700d6) (w 0x22e17587510536 0x2de0c68a851781 0x35f42de83990115 0xaec439408b88ba)))) (q (q (q (w 0x37c580408b8116 0x12ca05cc4b7095e 0x190c0688a211602 0x168405c8ca90ad6) (w 0xaec45188a10776 0x201405b808b0656 0x1bcc58b83c10052 0x15c26e80470932)) (q (w 0x9e013806b000a 0x18bc1c580e311e9 0xa627b8b291eee 0x100c1f481e11f6d) (w 0x15cc284850119a6 0x22e014806b07c2 0x2232013c0271115 0x2e644180b78066))) (q (q (w 0x1402b83e71105 0x4b47894005804e 0x31c46e340278006 0xbac2d881210e52) (w 0x285c1528fbc81a3 0x16c40908e9301c6 0x16002888481b7 0xfa477d80e30189)) (q (w 0x210206fc2eb1d3a 0x1e4c3314005800a 0x3a245e08da10bf2 0x3cc1f4824b0ae6) (w 0x3ee22e82eb0732 0x3f8c679832d1341 0x16f418289970246 0x11746be82eb0732))))) (q (q (q (q (w 0x5062808c3c825b 0x1db443685f90f4d 0x64e1f0876b0ffa 0x57c0718059182d) (w 0x2a6a125cf1302b6 0x2bc0b042578d4e 0x2be22783f70496 0x2362125cfe10009)) (q (w 0x223c0768ca704da 0x2c444429b9102 0x2204009829a8017 0x4e12580050016) (w 0x92e7298f8b0815 0x17941fa8b5b0b7d 0x220a14dc6a90b42 0x1c140e140138026))) (q (q (w 0x15bc05189b10ed6 0x2c44080ed1652 0x4c44180051fc2 0x57408b8cc48027) (w 0x1ac2688de701c2 0x3ccc04340a38d4e 0x2914394829319f2 0x149447e42a18d5e)) (q (w 0x1b2c38f84d10392 0x327418481c28577 0x30bc3ca80870ee2 0x1abc67c8917031a) (w 0x54c4168a16858f 0x33e416380e901c6 0xe1c04342c78d5e 0x220a182caf1185e)))) (q (q (q (w 0xa8400542bb8576 0x2a150c013000a 0x2df40b08061194e 0xaec150889d01da) (w 0x1b22030c0050026 0x3c947368ac91922 0x1abc5228461053e 0x2a150c0ed031a)) (q (w 0x142b78061058e 0x186441888f0026 0x220426885251295 0xaee59480e101da) (w 0x2372072c18d01c9 0x285c19b8ec10422 0x3bec07280e302a6 0x286c06b430985d6))) (q (q (w 0x3c4c0ae80e101c6 0x132a18ec48d00d6 0xc2412b831d022e 0x1ac3578169148a) (w 0x14268848d0576 0x352a12bc01300c2 0x13442928f63050a 0x134440282571176)) (q (w 0x95e002801300c2 0x12118c2a10461 0x5a452283090016 0x1392150c06b0d5e) (w 0x1142868245061a 0x1e543ee872d0fde 0x35c071806b0f22 0x38c0358f4d148a)))))) (q (q (q (q (q (w 0x409c15b88d8863b 0x3ae215bc0ed031a 0x3f9c58a86d105de 0x1042278b47167e) (w 0x2de452981e11c8a 0x2ccc05381710596 0x3b40c6822916fa 0x230444e8ea5056e)) (q (w 0x15bc15d82570542 0x1840358013000a 0xf040578f2c8083 0x3cfc0ec85f10b8a) (w 0x228418e85a11e0e 0x57c07680e31e1e 0x228c03584f71652 0x5c65228170815f))) (q (q (w 0x194c01a8d911241 0xf6c796800d1592 0x22842d085c50782 0x3c1c79f8b0903b2) (w 0x2e2c0b8838505da 0x1f7c0bc80e101c6 0x29c11888910376 0x5a4057830910e6)) (q (w 0x228c03586af148a 0x2bc11888910a4a 0x10445486af02d2 0x142b7806100d6) (w 0x2e044bf40138026 0x9347bf844f08ae 0x2b1c18b40359e4e 0xa1467740419a32)))) (q (q (q (w 0x379c45c88390a4a 0x112c230804101c2 0x18847a58d510336 0x25ac37e406189a2) (w 0x7ec189868105da 0x15bc01a862102ea 0x22046f38e40806b 0x384076856f02ea)) (q (w 0x3b44404035806a 0x66c0308041015f 0x144418621006a 0x8841a340358026) (w 0xd601a888e8083 0x5d44b583f71e4d 0x2914690818d02c2 0x3d6411d40618d5e))) (q (q (w 0x57a0b8c6210d5e 0x3c9c1f583f7167e 0x5c44d9838512d6 0x18407480e302ea) (w 0x1abc5228aa11a42 0x1d5401381ec80c3 0xc543b6876b0eee 0x118434283eb0386)) (q (w 0x5d44b58f271efa 0x17cc3578a451a42 0x63403086211e8a 0x11841f580c4804f) (w 0x26cc1c2896b1e4e 0x9c07480e302e2 0x1abc522806102ea 0x15bc4478d211542))))) (q (q (q (q (w 0x9e0098005006a 0x1864418de71101 0x35a062c18d12d5 0x3a4071817109c6) (w 0x1abc5228169018a 0x1ac6908aa11c96 0x4c0138035111e 0x209c1254013857e)) (q (w 0xdcc0094027812e 0x1e147cd872c806b 0x4c1f38034818b 0x23ec7aa8eec806b) (w 0x8da0b8c3e1003e 0x19c7928f4d1692 0x9a0bac6af08c2 0x5544ad873f028e))) (q (q (w 0x20bc38f85250fbe 0xe0c0ba886f16ea 0xf8475b83af02e2 0x634365801f0ade) (w 0x7c44085b1111e 0x70c7b08a52804f 0x3143b787910e92 0x3a747c3815d0236)) (q (w 0x1ac0a3cb290452 0xf9c0c6856f004e 0x9e0098005006a 0x1ac07183e90189) (w 0x34616380d0818b 0x20a41d7811f1e65 0x38420b8c6af148a 0x17e44fb41759e9a)))) (q (q (q (w 0x371479987d70f22 0x5d43578a4500b2 0xf8435780d102e2 0xbb43f284e481a3) (w 0x35c0ba831d16ba 0xf8407180e9003e 0x1ac7a68169148a 0x3cec6f041718d5e)) (q (w 0x5c42f98f0f121a 0x34403581691e9a 0xf8435780e301d2 0x2f841f08e7681a3) (w 0x17e40c14171803e 0x5d470886b308ae 0x24320bac3e100d6 0x2c4c4a2817989c6))) (q (q (w 0x60e7878be1070a 0x142b780d1111d 0xf9c0098027006a 0xf0414d40278026) (w 0x20bc443846119b2 0xf841668ee681a3 0x20bc2308ab10cb6 0x21bc06885f3128e)) (q (w 0x66e2d8818d1112 0x1cfa0f6c8d50625 0x14942ae83bb11ce 0x17cc0f6838303aa) (w 0x22244378cd7110e 0x4c00285b10336 0xd401380470de6 0x3cfc3668ab08337)))))))) (q (q (q (q (q (w 0xfa42f989470e66 0x21bc444882f01a2 0x36c43740d181b6 0x2fc0598c8c81b7) (w 0xeec3ef8e5302aa 0x14942ae82e707fa 0x11c070803303aa 0x38c06880db1112)) (q (w 0x9c002819b01d2 0x51a023c0350026 0x1f82059c06b031a 0x26cc260868919a2) (w 0xc340ba86b1090a 0x1ac5bc8e9b061e 0x57a05fc0e301d2 0x346035812101be))) (q (q (w 0x3141b887b90751 0x35c1c282ed09d2 0x5d41ff86b1063a 0x3a41f0806b003e) (w 0x34416582d101c6 0x31605980bf05a6 0x2c240f185f30305 0x2fc16882cb018a)) (q (w 0xf8405980e901c6 0x142b7804700d6 0xd400980270de6 0x141f38012800b) (w 0x90400640059116 0x9e47783088027 0x25ac4668ecf1251 0x2f0440882f6806b)))) (q (q (q (w 0x3a741f48ee90636 0x1e4425f8406808f 0xc341068d908167 0x15145bc8247061e) (w 0x38c0358407170a 0x2d7440740bf8d5e 0xd479f82f70832 0x3a4023806b01ae)) (q (w 0x8d405f86af01c6 0x12f413a40bf80d6 0x63ee80010d12 0xabc3c282eb0ece) (w 0x1be419b40c595e2 0x31440981ab121a 0xd645788cf9055e 0x2102068c6af05d6))) (q (q (w 0x2abc4554005800a 0x8740de8df91162 0x2bc4175806702c2 0x35e49181d9185e) (w 0x1a9c06dc1bd1afd 0x38243d840df891a 0xb9412f82091356 0xa040ec80d7105e)) (q (w 0x35e2f38af11246 0x19c44280df1105 0x269c0ca840a81bf 0x220c446827316ea) (w 0x35c07080df105e 0x51e002888906b6 0x58645680151145 0x5d644980151121))))) (q (q (q (w 0x5d4076835b01ad 0x21bc002814702c2 0x51e51988a681af 0x25c20b0c0d71fc2) (w 0x272444384a9196a 0x1c7455781839102 0x248c0ec8af10706 0x269c0bb4195911a)) (q (w 0x3b444d81778a56 0x51c0b08889032a 0x12a20b0c0d7000a 0xc1c27e819913ba) (w 0x1e2409a887101da 0x584439887d10f2 0x1432880d70ade 0x230402b88a281af))) (q (q (w 0x35c099814682c3 0x51e180882e81af 0x30440af419581be 0x22340ca88888337) (w 0x22120cac0d7000a 0x6564418195002a 0x3b477c83830305 0xddc0c1c8811392)) (q (w 0x28e4548871d10ca 0x13c444680050bce 0x220c06b81951112 0x9dc71a8da881af) (w 0x16845a183b11952 0x1958606 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,65968902621338124667729684127048597509),(2,16107372597),(3,220453289377796),(5,8855450583504444506166),(7,626465363487869004073526362137),(9,8523395679382683140228),(10,968390474627194920),(14,8412152194057900466201),(15,712789),(16,127008962437172),(17,65288783404191010264350866),(19,2576175521298269061663915866529800),(20,37782510923149768753676313),(21,164643277076354404632065895226710651935256398306590764),(22,8117540287062052216884),(23,1013427026428895377),(25,16980287575),(26,314474553042879618548479934508),(27,2089172),(28,38386973711363192876605465),(29,572019281592967209),(30,4575076286196907098132),(31,314474553042857119792132169769),(32,74355948497810652570968104),(35,37783064325473080357232665),(36,574460400068223070638363279400),(37,69521425950588290358050857),(38,7969822193993922060423),(39,30527369432344319551021076),(41,9408758316381741719697),(42,5172611201923062654970348990144564),(43,2089175),(45,118211727859765),(47,9408924968811555815614),(48,1139534410715676756),(54,21104009729205792276721938581437022233),(56,79723788034088),(57,84121834545192),(58,140203907621047),(59,79723788017704),(60,84121834528808),(61,1085487367232561192),(62,360325355799781397),(63,69219120722232883017269396),(64,14942245535912384790553),(65,1085487366695616552),(66,5132043908648479122925895566794792),(67,16948833462204113462208488191410880516),(69,2535553769544355632464811247607833),(70,64987400675171622221717520),(71,1013427026428895272),(72,72845824380588575295676456),(73,66498447197159077107204240),(74,4575053769298483200020),(76,8560118009300697546791),(77,65894131807253458274287751),(81,76473081499815477065883673),(83,8855477549019665997841),(85,116554742538280),(87,116551789518869),(88,4686035995257410584622),(89,119688342177840796591816727),(90,309518863434048459936100737077),(91,14295203927),(92,14363041916),(94,1062976521021718568),(95,21104030011615395891642989569345003541),(96,572025878461775924),(98,20771662140680950387602844635439104020),(99,1751951388109856789),(100,9408924972111030395086),(101,1112490274037334068),(103,609131486839352852613479792665),(104,2576175538829501420657744336453652),(105,8892253978218906919048),(106,70126147164345635039248436),(107,45943756397300633156517913),(108,72846340952472484526268456),(109,74356870952060639091236872),(110,59380406648917),(111,8523404685474103762961),(114,2535437389880744603344391999913988),(115,9076626847213527859350),(119,1031446924644491461),(121,36264914493380496962117746860115997359175792525316),(122,9335011868083422134313),(123,7969822190145161576488),(124,9076626847212118368308),(125,1405117107468304213576655970871203022506303512),(126,10000425012),(127,123709555384467),(128,117107988783156),(129,227806658857729833640933883910),(130,10268876852),(132,6936804518167793008680),(133,8449599696438547390597),(134,117108257234996),(135,10000310324),(136,1108007568553951286),(137,14295408692),(138,117107988668468),(147,8191286718313780134033),(148,9335119980317231210641),(149,6789090952341408071825),(150,20937876514616649996771352924802850840),(151,14698602679),(152,9335083922380335226932),(153,1761406),(154,1139543211977138389),(157,8892371075657509290024),(158,74356907868128915645153412),(160,563012082338586711),(163,76473450389659853458309136),(166,968374534258720808),(170,80274080735272),(176,126452293746774),(178,574474002033395903087248875673),(180,4686022496002326732808),(183,1040435979809603719),(184,37782658537656748597764104),(186,8265096155427519242280),(187,139104395993303),(188,34155881065300962478047236),(191,1031443076219510932),(193,9445872501803568242713),(195,562980193548214313),(196,84023517582453021866131474),(197,9335137987017414467729),(198,68723436593172),(200,1148550411231936725),(201,5861928374128333954884496123363369),(202,74357830277400644682424360),(204,9335137995816192155860),(205,25993897514203421066985476),(208,119989651124386389173518340),(209,959370086669647924),(210,118211795673241),(211,52232909922324),(212,69822255308792517060386856),(213,1787976884513071108),(214,968391031631585332),(218,9335137994716412043477),(224,247604632505741808273891450901),(247,9408924968811891458263),(248,14610384318460303433760),(249,95118829854760),(250,138553498247253),(251,90718635196456),(252,125905154768936),(253,4686031501553253597228),(254,138000320208948),(255,125905692565556),(256,125905155432500),(257,138553499222109),(258,1026915284114505769),(259,30226466282644251840389124),(263,572013780679335944),(267,18740600954530314533937159),(268,255041339906525182220868722709),(271,1085485721589309585),(272,100617059360808),(273,96218475716648),(274,127005338427432),(275,6457081081462711713832),(276,562979093499682836),(277,127004801294376),(278,968374537145409671),(281,1148541614467752086),(282,4686035973815725793288),(284,101717039816745),(285,3800434644935629807637),(286,1085487370991141009),(287,21104030014091276007066705870251720736),(288,1040453574143393927),(292,1108003719927685255),(295,101716033871912),(296,15101255704),(297,37782510954677715259981856),(298,1842018978516606982),(300,128105521225768),(301,128105520898088),(302,563005484463267876),(304,8560081975006121230376),(305,314474552710833739215743172652),(306,8892371076208741384232),(307,8560118009300698333224),(308,72846230033291969760231464),(310,2576118589959404057190878809366548),(311,220455974060076),(312,5192925804921125558695574080061585),(314,88859811125191751070040070),(319,4686035973815725793318),(323,1013431976647647382),(324,110621398517234025747955790),(325,68727664771117),(327,807175293178304811211892047940),(329,247727118711201797),(330,76170517976495792168534069),(331,1148550411634614312),(332,138554371768461),(335,46734613094405),(339,2576175538829464572208891725987884),(340,4612194980714175127593),(341,53332421566486),(343,1783494176009527342),(344,633902378396466153429483135184),(345,15053052131385275007054),(346,77078097870500594793824422),(348,9076626847213594787892),(350,21103705443539299784353635982117109780),(351,2089046),(352,436901396495933457),(353,5192928279894509769247105644683286),(359,56627600588807),(364,314467903397437900574878277653),(365,132503030849576),(366,110621398472192531379150926),(367,972895730904744068),(368,132503030833192),(370,132503030603816),(371,1148544910317723688),(378,8117414167029421744180),(379,110016861775403971802210345),(380,12282388532),(381,12550823988),(382,65289853261297492416692264),(383,53327991832593),(385,1085494519158989007),(386,20771256383536552227191100363944132612),(389,277316099921608229407858753544),(396,103916265316404),(397,1842001386330562566),(399,1148513572759175208),(400,846777896962129972),(401,846777896961998900),(402,828760198978109492),(403,846774597487591476),(404,846777896022474804),(414,12819292332),(416,4665503911648129457602633107906601),(417,8449590688689537269908),(418,2535603291679657148182740796276756),(422,101166680678452),(423,609138438975003851867305590934),(424,101717106917416),(425,101717107744820),(426,101717107744808),(427,55531914567716),(429,101717040627765),(430,101717040627753),(431,101715026550825),(436,8214690364031415881901383115702304),(437,51132458631176),(438,9335137994716412043304),(439,55616048501530842670792756),(441,684615319927054389),(444,77379554490088415019925649),(445,8855085735856715866153),(446,69272856854552),(447,27808430148951558582378502),(455,990910129817288852),(456,12685107252),(457,74357239914028594581651601),(458,1080947483116642342),(459,9076816018191838306356),(460,508960087898234885),(461,9335065899184054960180),(463,72846340961463739788476456),(472,9076883578784056729640),(473,623994323872435739228702670888),(474,27204041026120537826598933),(479,76774980719648480066453646),(487,382851053470777349),(492,170159960874955659905719694355698410659865),(498,69823915430190760080146472),(503,8412688192238989131908),(508,9408924972660920082472),(510,17114554581),(513,224306412503116),(514,38388006963241044042039381),(516,1031427681109983284),(519,27808430162463454560198676),(520,14646962521644095184916),(527,1040449721154461736),(528,1112516666678607941),(529,38387195238940656766492694),(530,65289853518002667821711440),(533,1085487359648276489),(534,572025878931587117),(535,11145087458782325215402816682407229950603907186692),(536,9798991877),(538,508967237408383021),(539,69827377635407),(541,314474553042879639991171342361),(542,74357203047562045128589464),(543,4685936913316292403225),(544,140203907670116),(545,7637744768020833730696),(546,572024230469443663),(547,21104029984379203501141716811253194770),(561,508966138030661649),(562,508960086690045957),(572,130857454854310),(573,69823915254531130474790952),(575,75324130361361),(583,117112150016204),(587,70126147164364874680680500),(597,74355948493304302285168775),(605,4685981958108659130390),(611,122060287959190),(621,76473007717344430653481012),(626,53882311630898),(628,3542193743102302847003),(629,14757823148216879308818),(630,418881500093194260),(632,123709488275639),(633,563017030140862524),(634,10000318516),(635,238713322386694149),(636,990895282383364229),(649,70126220505415531538866201),(650,77380661308244186030014624),(654,986405429000274068),(670,3099219650765100589062),(676,10847144930335655264275),(679,9445818456958974992544),(680,572013781216280623),(690,1135039063399112893),(694,118781573913544846685339688),(704,9335178524913900683425),(706,1148545463831945391),(707,1013427024415604872),(710,8117490733720175542417),(713,72846340749789057327202344),(716,1085494519158907076),(719,213861857525859),(721,9224480048822248685746),(724,37782953708079925550268453),(728,30830818381368988665061396),(749,1026939476591665204),(751,959349193935314996),(754,128108608659496),(755,132506789404712),(756,132506789388328),(757,128108541542441),(758,131957033582633),(759,131957033566249),(769,5302157320),(782,572025878663061551),(786,508963389318815791),(799,584377824689692690899568074804),(811,77077913330979720786182196),(815,4575224928077240451148),(819,55531511914532),(827,574473395282612384192801513524),(847,9408830365177337749556),(860,846779546632224820),(861,1139511871801598004),(863,29139474259987),(866,20605326101997283227819880855571382316),(877,12282159236),(879,9482766002593492795444),(880,9335083923479846879284),(881,1031444175731146949),(888,8302007711854148780084),(898,125901665017873),(900,70126146885093315647807548),(904,1153061708313116862),(915,213856219611140),(916,30238717452295),(917,216055242866692),(918,218254266122244),(920,213858904293420),(921,222652312633348),(922,68725181653069),(923,224851335888900),(926,77380587498732847335899188),(930,33853944789819433645621292),(931,76774980719650129333895310),(934,6567824606745649446964),(935,3252501),(937,7231862348606625349765),(940,3252503),(941,1044961018638082147),(942,1153060608666992819),(944,4685981958111276490793),(947,309515234996215998633901981700),(952,3318049),(953,3350817),(956,3252517),(959,3350821),(962,3252519),(966,216057927548972),(967,3099363781346339233798),(968,217707194990636),(970,222105241501740),(971,224854020571180),(979,216060075294796),(982,3320765255822310834192),(992,1040432681274671254),(995,2662693),(996,3187015),(998,3252551),(1001,222657145061452),(1002,14647120165776485146642),(1003,217709342736460),(1004,16624648652234798334525444),(1005,27204004159657834113449988),(1006,218259904036963),(1007,14295687315),(1009,216060880781411),(1010,222108194734179),(1011,37936372719652),(1013,79172421058601),(1014,558508482442772561),(1018,16980295764),(1019,3318111),(1020,140754468642868),(1024,3285359),(1028,100615582834820),(1030,33853944789827131569438764),(1033,55528894136325),(1041,38387527302855832113430532),(1042,18135842856281025699545094),(1044,69825095983126),(1048,1085493414545752104),(1050,1031422182813761588),(1054,563012082607030340),(1067,8560320698773867495464),(1068,51682885427219),(1069,1753300),(1071,990910679573217332),(1072,454892702577008665),(1073,9445872499604612448308),(1075,4685981960860659916841),(1076,250091091976681944363867111428),(1087,140203907670245),(1098,70126220505421030774726681),(1125,1139531663681945745),(1126,69827377741886),(1131,626468994618899092284591743001),(1141,9076870067984167673991),(1143,571987392802971689),(1144,34088551882774),(1147,563009333827764284),(1149,69827377725500),(1151,10268893316),(1154,8302025742199402209332),(1156,138003206561942),(1157,3542202753600629358668),(1158,4169419075903608242180),(1159,8892344050210917417096),(1160,17114325164),(1161,10805780576),(1163,572025875844210733),(1164,1139511322648936488),(1166,101708449775640),(1167,77075810226494035533922327),(1168,69827377872990),(1169,30240126828564),(1171,101708315557912),(1172,69827377872958),(1176,1112492474402766900),(1182,1139548159443697773),(1184,9445872508951536042172),(1185,101715093651496),(1186,3320765255823988736044),(1192,307042983687550624507871477797),(1194,1153060609606778932),(1196,21104030014089462360109902238228889646),(1198,33854018585804027250196524),(1200,8191178623127905370262),(1203,102815344263220),(1204,141303419248764),(1205,283758665985802284),(1207,56631627382820),(1215,572019281996005438),(1216,9335133494965008302268),(1217,127008694264021),(1218,7932928714642998607924),(1222,7969822190145161461893),(1224,562979093835259945),(1225,33854018585810625662386222),(1228,2140029502323630850052),(1229,76171182117838041390874820),(1231,118761685901465),(1232,32989040255012),(1233,534854476883373738474619723829),(1234,103912238432364),(1235,16980336855),(1238,16980091054),(1239,968378385771675814),(1241,68725852823612),(1242,9076626847211917049908),(1244,15053106167432971141196),(1247,17114587340),(1248,69827377856604),(1249,54431530385428),(1250,53332018831392),(1252,15301517381),(1255,833265998501306502),(1256,140204578291884),(1259,55531511914578),(1260,130300517498972),(1263,68727664648261),(1265,1842018980529963033),(1268,123709488275508),(1269,247725470450524196),(1270,382836208453320729),(1271,1031425482019938356),(1272,65289853261284845751672892),(1275,572024230469533743),(1276,12685000756),(1279,33539064520726),(1280,1148548762098712766),(1283,828760199582089268),(1291,30240126844950),(1294,1040457422299242536),(1296,1148555359906676919),(1297,2576175541549400078894363406999606),(1298,454892702174330888),(1299,454896551404675113),(1301,16948752297899146146178560586592354308),(1303,5645158596301002547241),(1304,454892702174330905),(1306,382819713698390024),(1308,127005875298344),(1309,127004800630824),(1312,27203967239144241109311494),(1314,563017031214342189),(1316,1148519072331514009),(1321,26391030841369),(1323,8892267488468502978696),(1324,572024230469492830),(1330,950363987329343654),(1332,125350030491668),(1333,60480052568102),(1335,1085498367584018647),(1338,572019281996062758),(1340,77380661380305078804144288),(1341,9445746394417134698656),(1343,563017031214735420),(1344,16980090932),(1347,8560320698774942154901),(1348,62126970511368),(1349,77379554494590914934702240),(1350,309518863470797812551794163720),(1358,968391031027605556),(1359,122604070346814),(1360,572025879736934494),(1361,9445881514501657313446),(1363,1148545463832297638),(1365,1022418281489924148),(1366,1085494519158988966),(1367,1139543212379906212),(1368,62129655119889),(1370,8191210148874247389329),(1372,29017724939481407440912404),(1374,76473819184913245789143092),(1375,8523251547150365376687),(1376,68010194893611054184792209),(1380,8523849807),(1381,1884247),(1382,9076838540037728886919),(1384,8892344033168151609384),(1387,132503634845841),(1394,10268876933),(1396,959370087005102132),(1400,32989040254996),(1403,4686036006804967399511),(1405,9408924968811891458255),(1406,1013427026496004244),(1407,66498890031595289398247476),(1408,14295408774),(1409,648580471500079129),(1412,4612194980714644938793),(1415,846777896961876020),(1416,34156213048129349400985616),(1418,3136320334185749331972),(1419,62128917086216),(1421,56826302378620841930293300),(1422,31131979875570177766735876),(1423,69826370822199),(1424,571990141984759834),(1425,1139515171947372722),(1426,1787959290313760772),(1427,558479892791304238),(1428,22542136057876),(1429,4685981958111746252841),(1430,69825498669118),(1431,959370085729984564),(1432,1139540462862303411),(1433,68727060734029),(1434,68726725288027),(1436,68173345226776),(1439,3173083187703512612868),(1440,140199410892852),(1441,1085494519158644776),(1442,563012082606972948),(1443,414377900196921350),(1445,14429610036),(1446,53198897996225465208152199),(1455,34088551653395),(1456,53332421550148),(1457,572010485097603104),(1458,69827377356839),(1460,307042983466207710022134759492),(1466,1318928),(1467,1139548160517644476),(1468,26391030824985),(1474,69827176046639),(1479,98531217821735767085752359),(1484,8892375605650314944687),(1487,563012082607079492),(1489,572025879736918076),(1490,2576175538828874190838386907365422),(1491,274751466596843564),(1492,4612172457768168833068),(1501,15302434957),(1502,68916889244808477129572404),(1503,572024229395554336),(1504,68725651234869),(1506,88255274414892394825711620),(1512,68726255132717),(1513,382828510462550021),(1514,4612149944720048955417),(1516,65289853423427077526134885),(1517,53330877554705),(1520,68726255362056),(1522,4132331908230449299472),(1523,486444287844851717),(1524,314470621930798349222781698064),(1529,1824004580007124998),(1531,572024229395554366),(1536,59380540940324),(1537,463901000940683289),(1538,68726255427661),(1543,1085494519158661255),(1548,454893802491289620),(1549,1148555359436914863),(1550,572025879736918108),(1554,563017030543646797),(1556,68725584339012),(1557,633901773564526818120230674457),(1558,55531578957860),(1559,30238247649287),(1560,96114288681857373186736174),(1561,9408839364679943987252),(1562,1139540462862303419),(1568,8412688192243149996164),(1570,123709353918617),(1571,1013430326977044532),(1572,8043753310768959438996),(1575,1824027674583752780),(1576,1783495277937418316),(1578,14967038156),(1580,631422266376505425373113540633),(1581,563012082606932016),(1585,8560329703775374983318),(1586,6788964824610383765556),(1588,1139543212245655604),(1589,7859159753297231028276),(1591,220690127113060369),(1592,1769943792292634630),(1597,959367887646474292),(1600,6510207008),(1601,65287897906426778783727761),(1602,68726255534157),(1604,56628540227591),(1605,2089231806845254059076751080964100),(1606,936845489315389576),(1608,37782363340203724858834988),(1611,454914145603756037),(1613,3800484189477118459908),(1614,37936842579973),(1615,981903480318443653),(1619,252569994295902161458660843524),(1620,14832804046),(1621,9335043396577402855492),(1622,62128917299232),(1623,77380144799408472895103136),(1624,572013784303329327),(1625,7969822190145161560199),(1627,77077913267912831046582324),(1628,990912328840544404),(1629,1085494519158644788),(1630,9408879933363292528692),(1631,62128917299292),(1632,1085497268072390820),(1634,1108004270019092630),(1641,28413077566733106960080900),(1643,127008962437160),(1644,62126970576913),(1645,172884213550892417266390405701732030316568),(1646,1031425481684066356),(1647,972895731307700359),(1648,55531511914516),(1653,1040432131183337622),(1655,8302034751048126169233),(1656,8301967182757513920662),(1657,4648854256392002174998),(1658,9445881521099398504670),(1659,441397847553171511),(1660,572024226576769071),(1662,1143996227424780312),(1663,1153061708514320574),(1664,48854727042712331440346837525182193668),(1668,8449622214436684669076),(1669,118761685901447),(1670,1108007568553951367),(1671,9335137996365948010660),(1672,120411020501140),(1673,8322211924),(1674,53327991848977),(1675,508960090515251217),(1676,29140346839060),(1677,139102651064473),(1678,1153060607593439420),(1680,572025879736934462),(1681,7859236316688711581841),(1682,436871705521192977),(1687,255033179546553311831286497284),(1688,8302025743848535875744),(1689,1013428677710069908),(1692,8892253978219376681096),(1693,14429642884),(1698,990910129816936500),(1700,1108005919353659542),(1701,122060287959172),(1702,132506252427473),(1704,572019281996062765),(1708,508929300431577105),(1709,959367336950964276),(1710,1139548160517439581),(1711,8449437548705657290792),(1715,4685756755037546512428),(1717,1148550408010080308),(1719,2576175537620538721078412552167479),(1725,38386715538020300621275180),(1726,563012081197359145),(1728,1139540462862188716),(1734,314474552969038610054706028588),(1738,563017029805056045),(1740,9335097462319832473640),(1741,1013431976378949785),(1743,16617114660564635238629881849370001412),(1745,30239925387271),(1746,232759024621528839717696741380),(1748,8892371100950639321294),(1750,828762948495523990),(1752,563003285842878544),(1755,8117414157132810461236),(1757,27204004159657838140555282),(1758,563017030140936269),(1761,572025879535558743),(1762,218254735982601),(1766,53330877685777),(1768,1130524467044843668),(1769,436895898266837017),(1770,563012082741321796),(1771,9335178533711067709628),(1772,9076798001585446117414),(1775,69827176439887),(1781,508960090381033489),(1782,15101255833),(1783,14429642806),(1784,69825498677327),(1785,633901773527669423098173849748),(1787,968375087236694163),(1788,454892702778163205),(1789,463893304023654407),(1790,55529901105197),(1792,140754468692020),(1793,21104030014087648602418576122127507497),(1795,27203708975708465048772612),(1796,33539064520742),(1799,3320805788220366635047),(1803,747680009971744820),(1809,47832447107091),(1810,563017029335531597),(1813,14228693133),(1815,65289927187891973176582196),(1816,423386197419933721),(1819,9445818463007429484711),(1820,563012082338611285),(1821,139104060399804),(1822,1139548160517742780),(1824,9297717512285738139702),(1829,4685936895723972141081),(1830,572017629976780822),(1831,314469716712371345072197058604),(1833,123709689569425),(1836,534845108999723981187220381749),(1837,999917878961709188),(1842,16980353230),(1843,495452587550883862),(1847,314466089934835922396606816260),(1850,9076622339214444511284),(1851,3542193746401240399948),(1853,572024230469533775),(1857,7969822202790015082632),(1860,1783478785128718412),(1862,309510702520629220342969499668),(1863,8117526774614707970100),(1864,1108016365720846375),(1867,572025878663061566),(1869,454892702644117512),(1870,391843406902665236),(1873,463901001410486280),(1881,9445881521099197178046),(1883,572025875709927444),(1886,314474553005990655443782287404),(1890,38388006967750691788636218),(1891,123627312153226566145671193),(1896,14610393316862055637047),(1898,10773132750418941878293),(1899,55531914371117),(1900,972895731307700377),(1904,68726725238869),(1906,1148550411701772327),(1909,4612194981816908029993),(1910,69827377856572),(1913,70126147029240944149037108),(1914,572010485164728400),(1917,238718270792998917),(1919,2089231806845364757556692634509333),(1921,7933059319581545537686),(1923,68723436593188),(1924,1787985132931104774),(1925,572024229798355023),(1928,68726255476821),(1929,29138736037893),(1931,454917444138770437),(1933,454917444944371744),(1935,3542180229004751282192),(1936,2951785325157102559250),(1937,562996686625349657),(1938,572024230469304367),(1940,563017030879060045),(1941,572019280452378672),(1942,43985028849689),(1943,1751930493294796804),(1947,69825900978223),(1948,70126220757660545743331415),(1949,68726725271643),(1950,563012082338209833),(1951,68726724976693),(1952,689131016531525672),(1954,572025879736991852),(1957,62129789599789),(1958,563017031214538760),(1959,38388006891177951707627582),(1963,74357719596934541949083656),(1964,563017031214809165),(1970,8892362092100639424552),(1974,9076766458802043297844),(1977,558479892791279660),(1979,68725986926624),(1980,1130506872912248884),(1981,123709353820313),(1982,56631426015279),(1983,4686031508153813434415),(1985,62127776178221),(1986,207992666979528472166138044437),(1990,105784551419031454325784596),(1993,38085775490320789081276492),(1994,37936372719621),(1996,8449577176787116400692),(1998,3800457171732007165972),(1999,62127776047141),(2002,69827377684559),(2004,1736791),(2006,1148550411634614455),(2009,68725584339004),(2014,215417586800046681877540683794),(2018,72846303851798961427906600),(2022,9408920468511067455663),(2025,72846562344935913623519272),(2027,132503634845736),(2028,84122438541352),(2029,37480242588286357860892692),(2030,1819484489450373164),(2032,123709488275558),(2034,20937876514619975096159613612529664041),(2035,1783494178157273166),(2036,33853944789828779494457388),(2038,441397847553171506),(2043,7584186447),(2046,15089684372816524361732),(2057,69825297080375),(2059,16980353120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35a0f6c54d0815 0x82455640d786e6 0x1ac55781d9048a 0x54c4ff8b26841b) (w 0x221c60c8a271d36 0x23bc035865100da 0x9f44cc406d90de 0x1afc074815313fe)) (q (w 0x21845138e9b0422 0x21d451881e31832 0x14036800f1156 0x28aa007c0d700d6) (w 0x1afc518806b09ee 0x183c598406d83c6 0x14c43e0834b0316 0x6f41af8def105e))) (q (q (w 0x221c518820900da 0xcac002820d0d4e 0x834007888500b6 0x220c44480d7000a) (w 0x28c1068182801f 0x222400788830e3a 0x4cc44680d7000a 0x3c4c411400f9106)) (q (w 0x3e1b9800e80db 0xa24318853b1b19 0x28e3578f77177e 0x3a40718577085d) (w 0x1abc57889a111f6 0xb7206bc91705d6 0x4ce3ea84eb0802 0x4cc00180e30609)))) (q (q (q (w 0xabc13787dd0d12 0x205405180d7070a 0x33e448b82eb0ada 0x31c420840038d5e) (w 0x28c3948815102e 0x28e3578cf9122e 0x4640a9826d088d 0xe8c022808681af)) (q (w 0x35c78988f1142e 0x126400140458146 0x33e448b8499008a 0x30bc08140038d5e) (w 0x5d407689ed0a0e 0x652001c9170006 0x138c7a740458d4e 0x2f041d190130bfa))) (q (q (w 0x204c18240879e7e 0x3c001888481af 0x16a2001c0050ca2 0xc43741039b76) (w 0x7cc03b8fc48007 0x20bc170841f001a 0x37bc06f839f0fbe 0x4ce44185e70656)) (q (w 0x3adc6f88ce10689 0x4cc0ba80ed0a0e 0x221435786511112 0xe00780050006) (w 0x1ac11a80270145 0x21847838034804f 0x28e035823503c6 0x14328802710dd))))) (q (q (q (q (w 0x9e4428003001e 0x1abc5c28b65048d 0xfe01f8bc08267 0x1ac0998235006a) (w 0x7642f88cc082eb 0xd44558f071e7e 0x1ac09982350146 0x5d63288175115a)) (q (w 0x9c002800f0656 0x10dc1f840038006 0x3b46538c2f053e 0x245c2b687cb1102) (w 0x9e00786af19f2 0x9c04380af01ad 0xc3578cf90ade 0x220c0018fe1001e))) (q (q (w 0x37bc631402790de 0x155c2f3832b1476 0xc00288831112 0x3b40724027804e) (w 0x21e1758efb1102 0x21c4388f230069 0x4cc11a86511fc2 0xc00780051106)) (q (w 0x1a22001c02700d6 0xbdc403859f018e 0xd4176818d1782 0x4cc11a86af0146) (w 0x3c002865100d6 0xe001832b004e 0x33e40718fbd142d 0x21bc35785b10242)))) (q (q (q (w 0xd2013c003001e 0x3ce201aceb7031a 0x22244428a3b0bce 0x1400180878656) (w 0x1cb405940a3804e 0xe7c5a188871026 0x179c08b811f0236 0x3232057c18d1d6e)) (q (w 0x19c417847305ca 0x1f7c057815d00a2 0x2be25c885b1112 0x187c1d08117069d) (w 0x1aa449088cd00da 0x102c20683b480db 0x151414a84790c72 0x72403685370a86))) (q (q (w 0x216c2f380af01c2 0xcac05188891476 0x12e400786cb004e 0x9e00286510006) (w 0x1b6328804702e9 0x1ac09980bf0069 0x9c036856f008e 0x143288003001e)) (q (w 0x9e15f888e8007 0x9a01ac06701b5 0x15c459406d8006 0x1a6462440a3913e) (w 0x175c070856b0ac6 0x179c01b85b118b2 0x21ba057c6370d42 0x22242f380af07f2)))))) (q (q (q (q (q (w 0x1b425c800509ba 0x2bc14b8888815f 0x2be0018005111e 0x2a32059c55d0321) (w 0x110400240bf83c6 0x22c0de8bc1017e 0x223c442806b0052 0xc03680471112)) (q (w 0x1400780af0ca2 0x230403a88788053 0x223c7d6886e8117 0x194402380290116) (w 0x2bc001800f000a 0x1044768400380da 0x13942bd400f812a 0xc6c396840318a2))) (q (q (w 0x320478d800f01c6 0x167464485510526 0x1f6c67b400f85d6 0xc4c4098b5f165a) (w 0xa61758095007a 0x322c0f38ed71341 0x38c0a988f10746 0x3c644802901d2)) (q (w 0x3e17585510b3a 0x38240ec8fd70131 0x254189892306c2 0x19047e9402985d6) (w 0x20bc22582e51196 0x1fc1e08bdb07f6 0x10ac01480e1096a 0x269c29885e90c0e)))) (q (q (q (w 0x3c446835b110e 0x1400a8499091a 0xc17585510656 0x51a007c8851106) (w 0x5424686ab006a 0x14441888d10de 0x30aa007c885001e 0x2202014c56f202e)) (q (w 0x25a44468029026a 0xc002800f1106 0xe1401c400f804e 0xe61758efe8053) (w 0x3214344848904c5 0x3c4c69787670b3a 0x154448b86af0072 0x1d144e0403d85d6))) (q (q (w 0x37e41fd84550aee 0xf45928157193a 0x15443c880390822 0xa6014891705d6) (w 0x270449085cb09c9 0x11643e987451e76 0x32746fc83fb07c6 0x104459281570386)) (q (w 0x1e543c8803d0ee2 0x245c1758551031a 0x106431584e8807b 0x3cfc5e08b1f1642) (w 0xf40768039070a 0x1e541f587328073 0x3ddc4ef807c807b 0xb64490404788aa))))) (q (q (q (q (w 0x1b635780470c5a 0x2f0428081030169 0x1f61768f071e7e 0x11c6ca85010475) (w 0x1b403e803d0d5e 0x38c07480ed1e16 0xe2023c6af008e 0xbac2a889170052)) (q (w 0x20bc09780908053 0x21bc441801505fe 0x3e3201cc6510052 0x24a446687f70c56) (w 0xc4a036c96b0f2a 0x3647be83830d0a 0xa7431689611252 0x72444385e900da))) (q (q (w 0x155c278888117aa 0xa443788831bde 0x221475b818d0ca2 0x13c444240398072) (w 0xe407680471102 0x1944441802910de 0x9c0078003000a 0xa63fa888c801f)) (q (w 0x3e00183e7001d 0xbb479b8d191ee5 0x78477d8b79062e 0x3dcc2e58fec8073) (w 0x33418981db03f6 0xe459f82ef0d7e 0x1ac1078e4b02ba 0x1744494403987d6)))) (q (q (q (w 0x8a45f2896b048e 0x83c7258039031a 0x2de2023c2ff00d6 0x151a036c1db1a32) (w 0x10c412407d8d6a 0xffc3a28f3a8087 0x1bf43fb862b0a8e 0x1abc3ca896b0dfe)) (q (w 0x11c0218039070a 0x574725820f009e 0x12a01cc06d00d6 0xe401340438aae) (w 0x3c00180050ca2 0x392c035819a8073 0x13e58e830a808f 0x1bec036c4eb0d11))) (q (q (w 0xb5c12385d10b9e 0xfac63880070f36 0x13c35b82ed01da 0x1ac07480e3041e) (w 0x38c0748047037a 0x38c074803c800f 0x39040308884807b 0x194400380ed01c2)) (q (w 0xfac39340079c96 0x1c5e082f7100e 0x38c0748651007a 0x30c2003c06b041e) (w 0xc443db86810ba2 0x37ec122827d18e2 0x1c13581db16f2 0x9c035820f1c96))))))) (q (q (q (q (q (q (w 0x3c00180050072 0xe420800307ce 0x7a43c883e90341 0x33e4491818d018a) (w 0x46cf40058d5e 0xbac491818d0f22 0x33e42b687830a92 0x2b2414440018d5e)) (q (w 0x3e1419b40078d5e 0x3e17583a31e0e 0x370c01f83e112b9 0x15c46240398c3a) (w 0x3434006403d914a 0x11e01b889c807f 0xa9a027c5091371 0x1abc5228b090552))) (q (q (w 0x26443408a4480ff 0x2460a184c68117 0xa04ac2b119e9 0x26644288831bda) (w 0x3dc40480791319 0xa057c00306aa 0x156404a40b58272 0x202409d409588ce)) (q (w 0x244c74140bf8006 0x247409d880900f2 0xc44284d702a2 0x12e442d888b10de) (w 0x12fc13a40c58132 0x1e0c40a800707d2 0x1abc67c82eb0f1a 0x544002800f122e)))) (q (q (q (w 0x26448b8003003e 0x264019888d018a 0x1604c84b910b6 0x1e437808f0005) (w 0x33e4015400f910a 0x1abc2928c45020e 0x221c44689171346 0xc0e682eb09ae)) (q (w 0x3c04c88850066 0x26400f8881000a 0xae0838002800b 0x1400f8007008d) (w 0x223a003c099110a 0x2eec0ce408f852e 0x14946228107018b 0x22344d1838303a6))) (q (q (w 0x222c00184d7110e 0x11c0198007011e 0x264442801f000a 0x1e50e80be800b) (w 0x3f62047c3c11511 0x4070816b01fe 0x223448b81cd11fe 0xcc2d2800710de)) (q (w 0x221426b8005143a 0x20ba000c0030132 0x39644cd8051011e 0x3440708d0902d6) (w 0x23fc0e685a10bca 0x466b800f1116 0x264019888509ae 0x22340018005143a))))) (q (q (q (q (w 0x322000c0990066 0x223c003c71b012a 0x335c437400f8bca 0x734001408f800a) (w 0x5ac23f882e812b 0x2a9a05fc0031cb2 0x2fc08b8a170412 0xac684899b0782)) (q (w 0x16842f2888f1116 0xc0078cd709ae 0xcc000808f012a 0x22040028099110a) (w 0x64448099003e 0x544188853d0625 0x2dc01340058006 0x3ec07981f0801f))) (q (q (w 0x4001815108ba 0x1d3c3c28d00811f 0xbac0928004812b 0xc0a88da4800b) (w 0xbac1898311002e 0xeac2848bc0817f 0x285c15280bf1d12 0x2543dc800511e2)) (q (w 0x5441888313002e 0x1600082eb0006 0x5e0008399011d 0x12fc2bc83e1009d) (w 0x494417873708be 0x33cc1fe807b0246 0x141c382eb0006 0x5c445888f0002)))) (q (q (q (w 0x172424c8027001e 0x117c02e83fa800b 0x1ee1fe807a80bb 0x327403d805d105d) (w 0x223c00b888b000a 0x126401380010006 0x21ba002c00f0b92 0x24744478a3b1492)) (q (w 0x160018151000a 0x117c77a8ac9009d 0xc0a88253037e 0x18743ca87710f2e) (w 0x5e29f9013122e 0x140008033111a 0x6a4437407b8b92 0x172400080050a7e))) (q (q (w 0xc0a8807b123a 0x1a9c09c8cc4800b 0x14001888309a6 0x1400a885b000b) (w 0xf9c44485c90002 0x14dc21240019106 0x20bc7ec845f0122 0x71409c8e5902d6)) (q (w 0x123400184d30056 0xac69940058002 0x2214246800309a6 0x2640558001000a) (w 0x52002c0010972 0x40018005034a 0x2bc26a8884802b 0x540018005038a)))))) (q (q (q (q (q (w 0x71478140018002 0x405a82390006 0x134c02d400580b6 0x160028884802b) (w 0x16c0028ed90005 0x540014005910a 0xc6f68885000a 0x5624c8029000b)) (q (w 0x5c014c0051105 0x1745464017802a 0x33cc0d58c9d0022 0x30644f58f07055e) (w 0x21fc44381e3144e 0x223c0c382eb1116 0x5c01483e71112 0x54409680150002))) (q (q (w 0x400b80290006 0xa008c499002a 0x21ba00bc001145e 0x2bf400140118022) (w 0x221400082390056 0x140470740118022 0xf9c01c827f1b2a 0x36f430e86af0002)) (q (w 0x1eb411f402b8a7e 0x14fc57b84451b7a 0xc0a886af0c3a 0xe600081410116) (w 0x1db40c983ed0f4d 0x32fc6568509037e 0x1174000800302a2 0x1442d405b8282)))) (q (q (q (w 0x119c69840118022 0x74c68484b1091e 0x17626b8525020e 0x1ee28e8d230815) (w 0x102a045cd110dc5 0x1c6c53c8caf0a2a 0x1a742558586811f 0x12c4404800d0d1e)) (q (w 0x41c26b83db01fe 0x2462928003188a 0x4419586af0055 0x256447802b8052) (w 0x222204cc3e70051 0x26404a80ab90fe 0x25644280151116 0x404cc705105d))) (q (q (w 0x32a43718dd0815f 0x4dc1dd81270e1e 0x74408382950e4a 0x14dc44786a50006) (w 0x2a400a803900b6 0x4404a8651015e 0x5601488850066 0x3a6c51282c91c1d)) (q (w 0x117c03483c51b62 0xcac41788871b9a 0x223400080290022 0x32a201cc0290066) (w 0x224171819d0886 0x16c19e805280b7 0xe0c5468d2300a2 0x78c00b888f1e0e))))) (q (q (q (q (w 0x223444588870056 0x41c019801f0022 0x74405480010052 0xc44280150072) (w 0x3c1c7fb8fe48057 0x1fc2f982a91dd6 0x221c22e800103c6 0xcc00a802b111a)) (q (w 0x164200ac029110a 0x2bec233888f153e 0x135c048808b0742 0x1494622810703a6) (w 0x540088003111a 0x312015c0290066 0x7c44380170706 0x26444540178052))) (q (q (w 0x149400b802b005e 0x440008107188a 0x216c001801503a6 0x346c4464001800a) (w 0xbf4065813c8007 0x134c08681f91286 0x160008f99091a 0x1fe2001c0030171)) (q (w 0x2a045bb40118e46 0x41cb40158002 0x87c0978342802f 0xae41a8b408053) (w 0x17a468786930029 0x5600081f90c0e 0x42017c0031081 0x218a008c0010ade)))) (q (q (q (w 0xe64f480010e46 0x5400080570022 0x1c41344015911a 0x14e00082db0446) (w 0x223401980151105 0x419580f4802b 0x12ec737876080b7 0xf6c077801280ff)) (q (w 0x44c0144013891a 0xa601a882f0002 0x16c246886f0d56 0x223400a802f0006) (w 0xc02b80108007 0x6d44424003911a 0xe2008c88d0006 0x133a00ac00100ae))) (q (q (w 0x123407780130286 0x54446402f8d4e 0xe05c80110006 0x4644180051081) (w 0x2b2a00ac0011061 0x250c194838307ca 0x40fc8003021a 0x3dea008c0111082)) (q (w 0x131a01cc0011286 0x6b402dc13918aa 0x246000888309a6 0x177a04ac9e91159) (w 0x3cf44c940998002 0x2c428083e1128a 0xf9c1d183a51b7a 0x1abc29f8e971242)))))))) (q (q (q (q (q (q (q (w 0x20ba054c0010006 0x222c2cb870508d2 0x7342ad805d0e3e 0x135c6238d090816) (w 0x43404880a9110a 0x4437980030d96 0x264a008c8410002 0x15942e1405d87c2)) (q (w 0xc36585e5017a 0x220a048c00103f2 0x5404880051596 0x4340fc8aab0652) (w 0x8f2002c0011286 0x22a2054ccb701a6 0x135c0e989e9011e 0x311c20584670002))) (q (q (w 0x394c677408f8002 0x3403780a8815f 0x35ac02a88ff0132 0x41fe81c5021a) (w 0x19141de8eb280ab 0x1b8c65489f91ba2 0x1be00083fd00f6 0x223c03dc3e70155)) (q (w 0x1a7a055c0270153 0x15fc2b584fd1f9a 0x4340e881bf00de 0x64c000882f0ade) (w 0x117438281411112 0x1c94447888b07ce 0xc365856f0156 0x1be0088005004e)))) (q (q (q (w 0x2bfc34e8acd0055 0x102c29289050216 0x311c08684d71a12 0xae00086a10b42) (w 0x156438280af106d 0x20ea055c8c1117a 0x1c140e68a8b06f2 0xc36588c50e3e)) (q (w 0x43426b8d09188e 0xac44240af8002 0x102c1f380ab015e 0x311c08684d71a12) (w 0x9c03788850152 0x160008011000a 0x2102008ce910675 0x32f40a74005800a))) (q (q (w 0x27460d81b71ef2 0x1494619869f077a 0x40e7855d0226 0xcdc1058fdc8057) (w 0x2cbc009406f8676 0x2f6a009c09110ae 0x1d4a01ac0350842 0x14c00683db00ee)) (q (w 0x259c0e3827104ee 0x17a40fc81131696 0x1bcc41780538002 0x7e424685e9006a) (w 0xc36587210002 0x172444586f3000a 0x222203bc883110a 0x220c4458077008a))))) (q (q (q (q (w 0x1b2c390805280ef 0xf402280570006 0x15c01a883b00ee 0x17a40518005091a) (w 0x40fc8077007a 0x34543c782fe806b 0x220a01ec00117b6 0xf45884035806a)) (q (w 0x348431083eb0746 0x116357845d1e4a 0x22242d085e50025 0xc0fc8499008a) (w 0x220c44280010ca2 0x4e0138005006a 0xd609084230875 0x222a029c003110a))) (q (q (w 0x14c03bc88f00f6 0x2252029c0050026 0xb0a03dcacb0bca 0x22242d085e50c86) (w 0x1ec44783e7137e 0x44c688817f0816 0x48400186cb0e4a 0x12e4002815109ba)) (q (w 0x14c32880130002 0x27a44414013910a 0x1ee000801300a7 0x68a04ecc0f04ed) (w 0x2cbc006809d05f6 0x2d0c2f88eed0706 0xf9c44480bd143a 0x27600081f90006)))) (q (q (q (w 0x27444780071595 0x4c03d888b0bd2 0x14e0008052800f 0x20ba03dcfe11105) (w 0xa34115826102aa 0xf0430d849719b2 0x24442b8427165e 0x1b2c2d085e5017a)) (q (w 0x432881f90006 0x4c00380531596 0x1f8c0364007800a 0x233431888151002) (w 0x5843578ac91252 0xccc19882130416 0x2ca40af80c30382 0x2fa2009c00100d6))) (q (q (w 0x300c751820f04f6 0x2224029c06b0426 0xc00981bd00db 0xf4a048c5a50932) (w 0x6c4ef8bc50f8e 0x3a8c02980ad1e5a 0x1abc03582131806 0x27a4451401b8002)) (q (w 0x4c04888850036 0x42d284990006 0x32a465c4053804e 0xc0c6d4802f0226) (w 0x2212017c8830002 0xbc02940919306 0x4e00d8012805f 0x1fa00dc02f1115)))))) (q (q (q (q (q (w 0x2224017cc0308ca 0x6c03586af1e9a 0x1d6c2e940538006 0x300c31081d91e8a) (w 0x14c04a407f8426 0x4001801b00fe 0x19442f6807f1146 0x14003801b0006)) (q (w 0x85c7848c5080a7 0x447d80c10162 0x13c809879680ff 0x11746be807f0ae6) (w 0x3d340b48ac9019e 0x1a9c048806b0d5e 0x1724001801b091a 0x1400380531106))) (q (q (w 0x277c1b5401b804e 0xe9405880539cee 0x126444585e30a26 0x1fe00080030d5e) (w 0x203420989df1e59 0x24635789c10516 0x2b2401a807f1111 0x484414843f00d6)) (q (w 0x1174701407f8006 0x57c7a68f1f1d2e 0x1fc7d2806b0e0a 0x48400386af1052) (w 0x1fe00180050036 0x1de03f80770035 0x81c27e85f91751 0xf0400c84b70596)))) (q (q (q (w 0x2c5c26e8d7d07b2 0x12642b782ab08ba 0x1ac09084b902a2 0x3a7407083e107ce) (w 0x6c03b88850002 0x16940018005000e 0x223c015882e8033 0x6444485a106ba)) (q (w 0x1fc25c81510656 0x6c03b870507ce 0x1ba002c005000e 0x2d2c16f400784f2) (w 0x2a747cc84d30116 0x4441883f021a 0x640d288408033 0x21ba00cc0051106))) (q (q (w 0x84565401b800a 0x6400d802b8002 0x41a98f7a8033 0x14ec04840779082) (w 0x1fe0008ac90182 0x27a435580291109 0x6c0008883091a 0x14dc08840198032)) (q (w 0x222c24686ab1542 0x6401388831112 0x1400d80210006 0x3fa477640038002) (w 0xac001400591f6 0x149442f40038036 0x357431f40198002 0x1a4c540801b8002))))) (q (q (q (q (w 0x2702014c6071a1e 0x4384802b8cee 0xf0c2418f208117 0xd1440687351c4a) (w 0x8f452b40958a76 0x4140e588cb0b1a 0x9da04ec0011502 0x32ec31d8319186a)) (q (w 0xc0cc8a6f155e 0x1aea051c0010c0e 0x59420540a98002 0x1cf42c68d1d0b72) (w 0x380454081051302 0xfa055c0010b42 0x1a2c34a85670402 0x1d743758e65064e))) (q (q (w 0x4145408b4b1302 0xac27940ad8002 0x5600a88408057 0x37c44e0828b0129) (w 0x16944408203080a 0xc44686af0ade 0x27441740958002 0x84c122805100d2)) (q (w 0xc9c05181d91112 0x2cc40828e3b0dbe 0x13f454089410dde 0x232057c0010c0e) (w 0xe841e081c51b9a 0xcd42e28e650a66 0xba434d8b310426 0x181c66083271112)))) (q (q (q (w 0x23600081051502 0x9145a380630fb1 0x18e0008213059e 0x29bc0cc8f791bad) (w 0x76403188890146 0x22045408105011a 0x443780af0006 0x21bc04a80af1be2)) (q (w 0x21040138651002a 0x3c940588d20802b 0x80c1d986af1112 0x1174493856f111a) (w 0x1aec00080031116 0x18e00081f9124e 0x1bc3ac80c30311 0x14ec15e89451af6))) (q (q (w 0x35f46f88c4f18a2 0x80c5998e391382 0xec22e856f111a 0x222201dc0271102) (w 0x3de432d80ab0c42 0x260437681050be2 0x1c8c44584fd1502 0x42b78003006e)) (q (w 0x196c1e1828e811b 0x1dac2f887a70f92 0x220c0df80ad0eda 0x1c8c4458881004e) (w 0x32fc29d8003006e 0xec0468df10afe 0x18c22e8705105e 0x9c437856f1116))))))) (q (q (q (q (q (q (w 0x210444180150006 0xee0018fa8802b 0x7e40144015802a 0x10f2014c0010bd2) (w 0x1a2c308840b0ace 0x2a044aa89811a3a 0x18e0008003134e 0x2232046c0031101)) (q (w 0x23428380298052 0x4357802a812b 0x7e42f480950052 0x80a014c001011a) (w 0x56a015c0030ade 0x2565e98bbf1c0e 0xe841628b4d035d 0x15cc46b86ff0c3e))) (q (q (w 0x20bc5ba8ad7012a 0x346c08d250142 0x2d2c0ff80e11a76 0xd741908323161e) (w 0x2cc435686c11106 0xac3038a810dde 0x54427e84ff0a0a 0xa400a808d003e)) (q (w 0x1fc446402b8002 0xa401586510b4a 0x1a7401f4095802a 0xca419189310402) (w 0x14dc2a0840f01c2 0x45a5857b0afe 0x6f4106806c807f 0x220c1ae8a81007e)))) (q (q (q (w 0x23400f865102a2 0x2540158029002a 0xc01b888f0002 0x3e5423d402990de) (w 0x222432a837f0e5a 0x348449482170fae 0x11146b38b5f165a 0x270435785fb0bf2)) (q (w 0x7d4446888b11f6 0xc01b856f111e 0x5404680290002 0x216c39180628057) (w 0x15bc27e803f8006 0x18e001803702a2 0x342c27a80850019 0x39945a5815509be))) (q (q (w 0x37ac01f882f16ea 0x5442b7885b1116 0x18c0008003006e 0x2d8c4f1840280db) (w 0xa46e9806c810b 0x2560158015011a 0x1de43e68b8f1789 0x37c4017829f18a2)) (q (w 0x254035845d197e 0x18c445801f0b4a 0xa4046802b00da 0xdc4478001002a) (w 0x18fa00ac86f0006 0x1ae2014c00113b2 0x3bca015c0010722 0x99c006810f004a))))) (q (q (q (q (w 0x2d2c0158fd70092 0x20ba015c00103f2 0xf04614402f85ca 0x18e00083248093) (w 0xc8a036c0010699 0x419340958002 0x28e00083288143 0x402055c0010225)) (q (w 0x408a40ad8002 0x2d600080f0815f 0x7aa05cc0010711 0x417c40bd8002) (w 0x31600082fa817f 0x802063c00103fd 0x454040c98002 0x33600089268197))) (q (q (w 0x27e2067c0011369 0x454e40d18002 0x35e0008a0681a7 0x2d2a06cc0010571) (w 0x458d40db8002 0x3960008bbc81c7 0x72074c0010bb5 0x463d401d8002)) (q (w 0x3be0008b0e81db 0x3372078c00113dd 0x46a240f38002 0x3de0008c6881eb) (w 0x1fe207dc0011c5d 0x474740ff8002 0x40e0008e748203 0x2af2083c00118c9)))) (q (q (q (w 0x470b410b8002 0x44e0008b388223 0xdba08ac0010e99 0x41be411b8002) (w 0x48e0008656823f 0x2d02092c001123d 0x45d341278002 0x4be00089e8825b)) (q (w 0x31aa099c0011751 0x46b341358002 0x4ee00084da826f 0x30206ac00101a9) (w 0x437040c18002 0x860008020827b 0x26120a0c0010735 0x405841438002))) (q (q (w 0x51e0008d5a8163 0x311a0a9c0011975 0x407e41578002 0x56e000890481fb) (w 0x4120b0c00106a5 0x408641058002 0xb6000802c821b 0x36da087c001021d)) (q (w 0x434f41658002 0x5ae000821682d3 0x7e20bac00110ad 0x44a1417f8002) (w 0x61e0008f788307 0xd420c4c00103ed 0x47b6418b8002 0x6460008d5e831b)))))) (q (q (q (q (q (w 0x4220c9c00115d1 0x437841098002 0x666000831e832b 0x246207cc00101f1) (w 0x42c9419b8002 0x68e0008f648343 0x5320d4c0011da9 0x40fe414d8002)) (q (w 0x6d60008408835f 0x20d2098c0010261 0x417a41b78002 0x70600081c0837f) (w 0x9a20d6c0010359 0x5444240018002 0x7460828c828397 0x37b40edc00310b5))) (q (q (w 0x396a0f0c8410396 0x135427c858d03da 0x12920f1cac1020a 0x4dc00241e789da) (w 0x70474640058746 0xcd419d868705e2 0x17c44d280a083d3 0x1a3434885c1150e)) (q (w 0xf8c64841eb8006 0x3ecc1c1802883db 0x29040ae40298a06 0xbc00041f19592) (w 0xccc0f8805100ce 0x1abc01482090436 0x5fc2f4808b0a16 0x33c4304840a8003)))) (q (q (q (w 0x9e42cd82770b82 0xa1c0f6868902f6 0x5fc08b832f0366 0x7241d085570bd2) (w 0x3f9c6e281f0805f 0xce431583eb05e6 0x46ec802f1cce 0x142c357802903d6)) (q (w 0x2340bf85e90116 0xe8c2ab836d111a 0x12e400a8f4f074a 0x22c28586af0052) (w 0x2234046817f0bd2 0x60f081cb06da 0x3440498e2b121d 0x93c4e781a30c12))) (q (q (w 0x54c66083b10456 0x7244448aad0b42 0x17a40bf80030056 0x7ac04584fd0002) (w 0x2342f4817f0d5e 0x9c0e5836d111a 0x3dc44640018972 0x4a015c1cb0053)) (q (w 0x7a2009c5c90b4a 0x3a8c107827b000a 0x84c0358c031592 0x425c85a50026) (w 0x242a000c02b03c2 0x102c20685990092 0x18ec4908277002e 0x1a9c5648a6f0c3e))))) (q (q (q (q (w 0x22242d081530606 0x404684b9002a 0x76c25c80270056 0x1a4454380a08003) (w 0x5d2002c0030d1a 0x5040508e2b0d36 0x4e065817f0006 0x140c48589931241)) (q (w 0x222a00bc0b10a16 0x142c04840018002 0x4437402b87fe 0x1a0c0f3890a8003) (w 0x1d842e981a70872 0x84c25d81c10c42 0x21046f681ca805f 0x22e21a86c48093))) (q (q (w 0x1fec3958255079d 0x10e448585470fe6 0x25fc08e867f0d6a 0x188472686fd16be) (w 0x34ec34c84ce8123 0x14009810f150e 0x5fc00180cb0392 0x160e5888d0aae)) (q (w 0x3f6c2f882550565 0x1ad41f180cb1c7a 0x18841f586ad0cfe 0xf0c66c8b108027) (w 0x3234417409388ae 0x9647a5844b08c2 0x2fcc051879504b6 0x1fb404540f781c2)))) (q (q (q (w 0x3dc0d38f9d1572 0x24c25c80cb01b6 0x22341f5801314b2 0x220404883a5000a) (w 0x5fc0e580150b4a 0x40018621163e 0x1432002c4b90092 0x4dc05887e91366)) (q (w 0x547a285fb0e62 0x1abc7ac8921163e 0x469083a50c42 0x2fcc0f68f9c8027) (w 0x3d142fd879507d6 0xe943108921163e 0x400280131a42 0x2ac40e140058092))) (q (q (w 0x2e9413e877313c6 0x189c7628d7b0806 0x2222009c3a50746 0x25c3a34005800a) (w 0x9dc06281148117 0x20bc0e78d99044e 0x2a1c0248cd9111a 0xf740128e2b0782)) (q (w 0xc0bf85c1084e 0x17940ba80010396 0x9da012c0050b42 0x35ec19a4091818a) (w 0x220428585031cf6 0x435780031382 0x3542ee82e90412 0x94365861b04f2))))))))) (q (q (q (q (q (q (q (q (w 0x17040ba85f1084e 0x168435385e5150e 0x1944001817f000a 0xbc44440058002) (w 0xc2d280491102 0x1425c8001002a 0x352c6a4813a804b 0x168409c8557133e)) (q (w 0x252017c4d50d4e 0x6c43a380bb030a 0x90404b81490d3a 0x155c4d381b51ca6) (w 0x24e2278f2a8093 0x94446802f1081 0x70c040402f8396 0xb2c3ca40818ee2))) (q (q (w 0xcc40af40bb85a2 0x1dbc35a81c30d12 0x115c3968b150fae 0x82c3ca8f9f03ba) (w 0x24c5bc8a530422 0x24e040806b0176 0x12205dc1191469 0x2234065882f06ba)) (q (w 0xbc0a8870516ea 0x1400086f3004a 0x1f94049402f8396 0x19547ab40498102) (w 0x23347a7861f1e76 0x24e3578f4d1252 0x20bc53d81390725 0x210426a81cd0e3e)))) (q (q (q (w 0x194437986cb0d4e 0x1ac05d8048818b 0x2e63d980b88093 0x1ac04983a30091) (w 0x1a9c0468705018a 0x169401285c90b42 0x72c00284b9002a 0x3ea44418001005e)) (q (w 0xdc44740018006 0x78a000c0010006 0x26a002c1d709aa 0x59400681490116) (w 0x269c065852b1ca6 0x73c2ab80db02aa 0x6000886e802b 0x2fc07980fd0019))) (q (q (w 0x534000818b0322 0xd02012c1db0002 0x2c8c13b402f839e 0x2fc06d800d045a) (w 0x4010802e8093 0x43c050402f804a 0x22e00080bf0192 0x40c0b080f101cd)) (q (w 0x220c355814b1082 0x122049c0010076 0x4c2024c0cb067a 0x384692882f05c6) (w 0x32c0458049027a 0x24c0128001017e 0x2234101807e8093 0xc2d2888b0092))))) (q (q (q (q (w 0x221401288830126 0x3434a82488093 0xfc04586eb1cca 0x54406d80cb0252) (w 0x1c8c00086ab0126 0xd8c62780b8807f 0x2a8447d828b1eb2 0x223410186af1a42)) (q (w 0x1944310837b007e 0x1bcc00188850092 0x401088891106 0xa4445403f804a) (w 0x3840158ab88053 0xcf446681b71592 0x16940e480430742 0x15bc0128093017e))) (q (q (w 0x84441803f0052 0x6a014c08d0002 0x26b406386130d5a 0xe841db833d0dfa) (w 0x1c1441781cf0086 0x188432880250bda 0x6e00080211112 0xd24104802f0729)) (q (w 0x223469083a1135e 0x155c01486510036 0x220c6f786ab007e 0x8405f832b1112) (w 0x9404681510002 0xc01b888f0126 0x5f404140018076 0x52404b80710362)))) (q (q (q (w 0x134c02d4003838e 0x22044418841035a 0x3ddc1b487948037 0x965ba80e48043) (w 0x2204065803d0a62 0x220424687290002 0x1cb400184308053 0x2cb446687d70a6e)) (q (w 0x392001c0db16be 0x8427e85ff134a 0xc1d183a50162 0x3ddc01e882f16ea) (w 0x2efc440848d0e52 0x221c014888d0d5e 0x14c407240218002 0xa014c0010196))) (q (q (w 0x270447d85fd02d6 0x23345fb85730516 0x35bc47b40038d5e 0x3941e083831592) (w 0x13f42848501071e 0x223400183a50162 0x6f4055882f0052 0x7424680210376)) (q (w 0x21bc44088831116 0x2214000801b110e 0x2bc0c480628007 0x2b40a280ce8037) (w 0x62c0a6801b001a 0x2102010c6ab017e 0x6940108029803a 0xc44088851106)))))) (q (q (q (q (q (w 0x14c444640038002 0x3d427e8887107a 0x442080d30782 0xe0c06f80248057) (w 0x307453f888909fa 0x123444386af008a 0x221400e88831102 0x3fc44640258002)) (q (w 0x2204441802b004a 0xc328872310de 0xa444240038de6 0x400181a50042) (w 0x20a001c8831102 0x295c1df402182aa 0x962358567013e 0x76427e893d0b69))) (q (q (w 0x32c05480e3030e 0x30147a74029820a 0xa4446402b9e22 0x221406689c9020e) (w 0xa60008841110e 0x32c40e8cab0511 0x141c10187d316d2 0x27142bd8c8109fa)) (q (w 0x221c4428499195a 0xa2c66d402f8002 0x80c3578c050946 0x221c4428499111a) (w 0x1c8c6f9403b8002 0x40658105013a 0x1c8c3ae80a0807b 0x199c01285f103b2)))) (q (q (q (w 0xf427e8e6501ba 0x59c01d80cb134e 0x3734417812b03a2 0x71409c80db1392) (w 0x221c37981050052 0x2104001888510de 0x2c5453440258002 0x32ac0ac80591bbe)) (q (w 0x15dc065829f07f6 0x126427e82030a0a 0x44e48885110e 0x32fc06089508053) (w 0x15e406e86671be2 0x27245b0802f0052 0xa60008887110a 0x150428285730109))) (q (q (w 0x3cbc6d18726805f 0x2f434384830eea 0x37433389d70506 0x74014802f192e) (w 0x221c4378885004a 0xcf2012c0010006 0x36c1a4800d00da 0x62c35580bf0296)) (q (w 0x7600e8029829a 0x444381070225 0x74195884102c2 0x40128003110a) (w 0xe944ae40039106 0x3ff200ec8cd1242 0x70c0328d590176 0x100c3eb87731d8e))))) (q (q (q (q (w 0xf444e18f16804b 0xee09f80ce805f 0xa01ec001110d 0x2234019803f9f52) (w 0x3af405840438006 0x248465883a3085a 0x1674001853f119a 0x12601e8043008b)) (q (w 0x9940d0809101d9 0x58c04c40598bce 0x1e403983ef001a 0x4086805980b2) (w 0x2104445803f1112 0x344a01fc049019a 0xfc01a8049803e 0x8846d640358006))) (q (q (w 0x6c36d80ed0316 0xf9c043401b817e 0xd4437888b0006 0xfe0ec80a0806b) (w 0x1abc6de804500b9 0x233415680b10a02 0xc443853f1242 0x2992022c0010086)) (q (w 0x4042f585f11c6e 0x81455f8eed0062 0x51c06b80ed0706 0x21bc05f81610326) (w 0xab405884fd008a 0x43446689210742 0xd429f888b1082 0x10c36587210006)))) (q (q (q (w 0x25ba018c0010de6 0x334c1e0899303ca 0x2ac26e84b707c2 0x13f42808509055a) (w 0x221c06088cd1242 0x14fc25c803102a2 0x40218003006a 0xc600184b910b6)) (q (w 0x310201ac0d70409 0x11747c140458d3a 0x2e8c59a8a2280b7 0x17cc357853f1cf6) (w 0x3bb402d813680bb 0x221c2f9853f119a 0x401880430006 0x16c02e803c80b7))) (q (q (w 0x221402180310006 0xc66bd806e8007 0x25644ef8dfd0259 0x3ec6598f408087) (w 0x60c0e98105032a 0x1e447f405b89aa 0x168a02ec16d02e6 0x5146fb810b1472)) (q (w 0x66c077800d092a 0x2fc355818b029a 0x5dc44640658002 0xe8c13140718006) (w 0x3094001856f1e9e 0x1ce2ce842d0d5e 0xc03cc12f1101 0x1ee03d888080ff))))))) (q (q (q (q (q (q (w 0xe945648073002d 0xc2b7802b1e22 0x5e038807f007a 0x1944d68def01b1) (w 0x223443786ab0316 0x5c014886e80cb 0xe842e4804a8053 0x72401582890aae)) (q (w 0x1e9c3f988150a8e 0x21bc0148f111592 0x1abc00b80030ade 0x1fc01e8071180a) (w 0x65a00bc88b1106 0x34413b840b0302 0x22433a863b0c72 0x179c5688d390532))) (q (q (w 0x40ea82e508e6 0x12e2fe8f288053 0x73426b810d00b9 0x210425c800310b6) (w 0x1c6066801700bb 0x1440338029105d 0x144c1d280b100a6 0xf9c1f088890bce)) (q (w 0x1fd42b780ab0a4a 0x1abc001801f0972 0x2dc014c1211052 0x5c25c885b10de) (w 0x5a028c0710316 0x6c43740298052 0x14402488810052 0x6e0388017003e)))) (q (q (q (w 0x5a014c049002d 0x393c776405187ce 0x5c096801d11f6 0x404c25f8336803b) (w 0x5c00e83a305e2 0x34401f8242803b 0x7414e820b170a 0xf84420815b0d3a)) (q (w 0x1abc00185250156 0x16d200ec051002e 0x17fc0ef8bd10fce 0xf400d886f003a) (w 0x216c00180770052 0x81200ec0170972 0xfe0df80a10522 0xf845f087d30061))) (q (q (w 0xf4090882900d6 0x3e9473b4031802e 0xc40ef828b185a 0x1abc001801f0ade) (w 0x5c01e81211052 0xfc0ce403190de 0x20a201fc0010156 0x23ec6758e77022e)) (q (w 0x222401f838301a2 0x15bc0e480510a4a 0x2f8405f8003003e 0xf400b806b1592) (w 0xa400e885b0062 0x5e00d80170972 0x6e072869d007d 0x76000803500c5))))) (q (q (q (q (w 0x25200bc0171115 0x17dc2da40298156 0x1604026403183be 0x2b940068d9b1212) (w 0xec07c8143135a 0x1354355813f031a 0x2102006c1610006 0x210201ac00300b6)) (q (w 0x10e403e400d801a 0xc2b7897f0dfa 0x31ba01dc0170c42 0x1e6c16a80790432) (w 0x6a40ae404d8f1a 0x19841f983f712de 0x18844418035009a 0x167431287310eea))) (q (q (w 0xc01e80171aa2 0x1e543fb803b0666 0x35442ce8625163e 0x5c310803d14d6) (w 0x54417403b90de 0x223403d89c919b2 0xc00b8883006a 0x5601d80010de6)) (q (w 0x5a01ac32b00c9 0xd400a403b94ea 0x2cac43740159106 0xd601e8017002a) (w 0x1e52026c2510005 0x405c0408cab1efe 0xc4446856f0196 0xc600b8003007a)))) (q (q (q (w 0xc4071865f2025 0x29c30184570196 0xd744e4806b1e5a 0x1944446888900f6) (w 0x5c01a804d02a2 0x220c00a856f007a 0xc643780010006 0x2c02006c00d1119)) (q (w 0x220403084d119be 0x32c05040359106 0xd5c64d81d901c2 0x2fc44680351e2e) (w 0xf401d82150b3a 0x2c00a80310006 0x54419580170ca2 0xc4418031001a))) (q (q (w 0x3ec01180a2801b 0x210426a81d3020a 0xaa00ac003019a 0x3b8402580150026) (w 0x3d14776838300f2 0x15bc443886f0be6 0x3400b86af0006 0x143f540138002)) (q (w 0x220400b88411392 0x160008003025e 0x2d46bd80c300dd 0x2d1412e8be703be) (w 0x3b847f387d30e9e 0x21bc09788810096 0x1abc2f98e7b0006 0x4c01e8c1d1746)))))) (q (q (q (q (q (w 0xba011c017001a 0x12c770802501d6 0xc2b7886f00f6 0x1abc2f98e7b10ce) (w 0xf40118017001a 0x54400a40138026 0x5c32880030016 0x17cc77683830656)) (q (w 0x5440024015802e 0x5c32880030016 0xe0c31080150656 0x27047768f4509fa) (w 0x5c006803d0be6 0x124002c8830026 0x14066805c8017 0x7c2b78042801b))) (q (q (w 0x1abc4fb8e7b0006 0x5c002800b0be6 0x3bb4090882913fe 0x1400580170be6) (w 0x3601e800d10de 0x7c44081c90035 0x2e8c1c180050006 0x5c0058c1d09fa)) (q (w 0x36006803d0002 0x216c0c580bf0051 0xf42f98eed0706 0x2c00284b9002e) (w 0x64c4204013801a 0x76458140159102 0x2ac01f80a103aa 0x216c05f80170006)))) (q (q (q (w 0x3400f84b9002a 0x307427e8ba30706 0x2c0028013007a 0x4240224003802e) (w 0x160008183026a 0x62c05f83b90081 0x2fc076400b8d4a 0x162005c00b0316)) (q (w 0x401b810d0306 0x4e1738168801b 0x316429b8ee51c61 0xc44740158bce) (w 0x3454010882e802f 0x137409080e91a22 0x21040068aca803f 0x3644580571106))) (q (q (w 0x2ac0068151003d 0x220c437888b0ade 0x36000801700ae 0x13c1e5877f0179) (w 0x17cc1f68dd51802 0xef41128aa2803f 0xb0468b40218332 0x4c010882f1082)) (q (w 0x4cc27e801f1112 0x316c5e882a30156 0x17cc22e865b0c3e 0x402b8883110e) (w 0x220c05b87f50e4a 0x11c00686510ade 0x36001801700ae 0x21041f380151111))))) (q (q (q (q (w 0x2214445803910de 0x11c00b80571106 0x33ca009c003001a 0x23dc5cf8dfd0d0a) (w 0x3e4a00ac0030be6 0xf2c48683e1078a 0x1200ac121002a 0x1608684d717b2)) (q (w 0x210200fc17902e1 0x2dc2f98005002a 0x2214441886f110e 0x5c02b800d008e) (w 0x2c00080030026 0x160018017008e 0x5c0028499006d 0x2e0018046800b))) (q (q (w 0x141d080071221 0xfbc4758c40800f 0x400d400d8002 0x11400e4013800a) (w 0x6e200ac0050002 0x49c04a80a5031e 0x53c2b589110246 0x240168c9f00da)) (q (w 0x3a40558d11002a 0x15c26e835d0002 0xb12004c00502a2 0x2e64052822f0cde) (w 0x288450081af13a2 0xfbc64f856b19fe 0x5bc31b80ab07fa 0x5600083bb017e)))) (q (q (q (w 0x216410485370569 0x21a40d580071c46 0x36c41e587d70fa6 0x117c6e68be107c2) (w 0x1a8431b882f00d2 0xf9c420888900aa 0x144438033111a 0x15c44288830002)) (q (w 0x5c004801710de 0x1c195811e800f 0x5444440098006 0x137402b888307ce) (w 0x1c004815100ae 0x222c0018047002e 0x22a40d6808e800f 0x161a004c00310a2))) (q (q (w 0x327c31d8117001a 0x14dc2ad80d10982 0x1644009868f08fa 0x353426b85250032) (w 0xf9c46081cd02ae 0x214467e80090006 0x260018007113a 0x1c00480b30015)) (q (w 0x1a4c1d080108013 0x18dc3508cf50e22 0x14840cf805e8017 0x8cc26881ef0a9e) (w 0x484005400d8e36 0x1c6c565855d10de 0x5c023800d1106 0x260018009000e)))))))) (q (q (q (q (w 0x1c0048075002d 0x1ab475940079116 0x29fc3928889077a 0x13f4009838301a2) (w 0x118c328813316ea 0x187c62d82cb1afa 0xf9c2f9845d0cb6 0x11c019888d000e)) (q (w 0x15c4418885110e 0x140008003002e 0x74c1c180128013 0x149442084d713e2) (w 0x22340008887000e 0x220c00480470066 0x2e001801700ae 0x36001800f008d))) (q (q (w 0x46a007c003004d 0x3a740558be7003e 0x544437835d0242 0x2c035800f0ade) (w 0x11c004803d0be6 0xc002800d000e 0xe5455a80d0801b 0x82419f80130aba)) (q (w 0x45c09281110392 0x5c19581510ca2 0x3c003800b0a4a 0x140048047001a) (w 0x161444440118006 0x6ec00983e701a2 0x5c292801102be 0x2c32885ef00d6)))) (q (w 0x3c004800d000e 0xc0008005008e 0xdc00b40018932 0x2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h33 h35 h36 h44 h52 h58 h59 h60 h64 h78 h79 h96 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u99 := (R u35 Z1765 35)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,(R u1 Z3 1),(R u1 Z3 1)⟩,Z929,(R u37 Z1879 37),(R Z2776 u53 53)⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R (R Z4068 u32 32) u96 96),(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u21 Z1081 21),(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨Z495,(R u121 Z1277 121),Z2332,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z654 78),Z1496,Z2465,Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,Z967,(R u101 Z1934 101),Z2811⟩,⟨⟨(R u79 Z343 79),Z4125,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1131 21),Z2135,(R u121 Z3036 121)⟩,⟨Z522,(R Z1336 u122 122),Z2366,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u79 Z757 79),Z1553,(R u121 Z2516 121),Z3551⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3925 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1001,(R u101 Z1987 101),Z2842⟩,⟨⟨Z406,Z4153,Z406,Z406⟩,(R u85 Z1170 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨(R u79 Z550 79),Z1375,Z2390,Z3378⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),Z1712,(R Z2589 u122 122),Z3613⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4039,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1038,(R u36 Z2030 36),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z459,Z1221,Z2276,Z3192⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1447,(R u79 Z2421 79),Z3441⟩,⟨Z897,(R u36 (R u35 Z1770 35) 36),(R Z2646 u99 99),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,(R u101 Z1895 101),Z2791⟩,⟨⟨(R u78 Z287 78),(R (R Z4072 u32 32) u96 96),(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1103 85),(R u57 Z2083 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z499,Z1293,Z2343,Z3257⟩,⟨(R u78 Z704 78),(R (R Z1521 u14 14) u32 32),Z2473,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3872,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,(R u101 Z1938 101),Z2815⟩,⟨⟨Z353,Z4132,Z353,Z353⟩,(R u21 Z1142 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3040 121)⟩,⟨(R Z534 u15 15),(R Z1340 u122 122),(R u78 Z2370 78),Z3318⟩,⟨(R u79 Z764 79),(R (R Z1576 u15 15) u32 32),Z2548,Z3560⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3932,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z2009 u99 99),Z2852⟩,⟨(R u1 Z417 1),Z1188,Z2219,(R Z3155 u117 117)⟩,⟨(R u79 Z556 79),Z1390,(R Z2406 u15 15),Z3388⟩,⟨(R u79 (R u78 Z807 78) 79),(R u36 Z1727 36),Z2594,Z3642⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4046,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1044 21),Z2046,Z2893⟩,⟨Z473,Z1235,(R u37 Z2285 37),(R Z3205 u122 122)⟩,⟨Z612,(R u21 Z1456 21),(R u79 Z2427 79),Z3449⟩,⟨Z903,(R u36 (R u35 Z1774 35) 36),Z2686,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,Z944,(R u37 Z1907 37),Z2796⟩,⟨⟨(R u78 Z293 78),Z4114,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1108 85),(R u121 Z2100 121),(R u121 Z2938 121)⟩,⟨(R u78 Z503 78),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2354 u14 14),Z3261⟩,⟨(R u78 Z709 78),(R u78 Z1532 78),Z2483,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3908,(R u65 Z71 65),(R u65 Z71 65)⟩,Z981,Z1958,(R Z2829 u53 53)⟩,⟨⟨(R Z377 u136 136),Z4139,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1156 85),(R Z2166 u122 122),(R u57 Z3111 57)⟩,⟨Z541,Z1355,(R u78 Z2374 78),Z3323⟩,⟨(R u79 Z772 79),(R u79 Z1591 79),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3602⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,Z1024,Z2019,Z2859⟩,⟨(R u65 Z434 65),Z1195,Z2250,Z3168⟩,⟨Z565,Z1422,(R u79 Z2412 79),Z3417⟩,⟨(R u78 Z814 78),Z1732,(R u35 Z2613 35),Z3651⟩⟩,⟨⟨⟨Z173,Z4054,Z173,Z173⟩,(R u85 Z1060 85),Z2053,Z2906⟩,⟨(R Z480 u14 14),(R u57 Z1248 57),(R u101 Z2307 101),(R Z3210 u122 122)⟩,⟨Z616,(R Z1470 u157 157),Z2437,Z3473⟩,⟨Z920,(R u35 (R Z1791 u33 33) 35),Z2753,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3822,(R u1 Z44 1),(R u1 Z44 1)⟩,Z954,(R u37 Z1913 37),(R Z2802 u117 117)⟩,⟨⟨Z332,Z4120,Z332,Z332⟩,(R u85 Z1112 85),Z2117,(R u121 Z2942 121)⟩,⟨Z515,Z1325,(R u78 Z2359 78),Z3293⟩,⟨(R u78 Z721 78),Z1544,Z2487,Z3545⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3916,(R u1 Z91 1),(R u1 Z91 1)⟩,Z989,(R u37 (R u35 Z1969 35) 37),Z2838⟩,⟨⟨Z402,Z4146,Z402,Z402⟩,(R u85 Z1166 85),Z2170,(R u57 Z3124 57)⟩,⟨(R u79 Z545 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2383,Z3328⟩,⟨(R u79 Z776 79),Z1597,Z2580,Z3609⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4025,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1033,(R u36 Z2024 36),Z2875⟩,⟨(R u65 Z447 65),Z1214,(R (R Z2270 u100 100) u124 124),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z576,(R (R Z1442 u96 96) u124 124),Z2416,Z3425⟩,⟨Z883,Z1757,Z2642,Z3666⟩⟩,⟨⟨⟨Z181,Z4058,Z181,Z181⟩,Z1076,(R Z2062 u100 100),Z2910⟩,⟨Z488,(R u121 Z1265 121),(R u101 Z2322 101),Z3231⟩,⟨(R u79 (R u78 Z645 78) 79),(R u85 Z1487 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3491⟩,⟨Z924,(R u36 Z1831 36),Z2767,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z930 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2777 u53 53)⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R Z4069 u32 32) u96 96),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u21 Z1083 21),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨(R u78 Z496 78),(R u121 Z1280 121),Z2335,Z3246⟩,⟨(R u79 Z660 79),Z1500,Z2467,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,Z968,(R u101 Z1935 101),Z2812⟩,⟨⟨(R u79 Z344 79),Z4126,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1133 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨Z528,(R Z1337 u122 122),Z2367,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u79 Z761 79),Z1566,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3553⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3929,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1988 101),Z2849⟩,⟨⟨(R u1 Z408 1),Z4163,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1171 85),Z2200,(R u121 Z3143 121)⟩,⟨(R u79 Z551 79),Z1384,Z2394,Z3380⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 Z1723 36),(R Z2591 u122 122),Z3632⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4041,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1039,Z2031,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z462,Z1224,(R u37 Z2278 37),Z3193⟩,⟨Z600,(R u21 Z1449 21),(R u79 Z2424 79),Z3443⟩,⟨Z898,(R u36 (R u35 Z1771 35) 36),Z2674,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,Z941,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2792⟩,⟨⟨(R u78 Z288 78),(R (R Z4075 u32 32) u96 96),(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1104 85),(R Z2086 u33 33),(R u121 Z2935 121)⟩,⟨Z500,Z1294,Z2346,Z3258⟩,⟨(R u78 Z705 78),(R (R Z1523 u14 14) u32 32),Z2478,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,(R u101 Z1939 101),Z2823⟩,⟨⟨Z370,Z4133,Z370,Z370⟩,(R u21 Z1143 21),Z2152,(R u121 Z3041 121)⟩,⟨(R Z537 u15 15),Z1341,(R u78 Z2371 78),Z3319⟩,⟨(R u79 Z766 79),(R (R Z1577 u15 15) u32 32),Z2551,Z3598⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3933,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1019,Z2011,(R Z2855 u117 117)⟩,⟨(R u1 Z420 1),Z1189,(R Z2220 u99 99),Z3158⟩,⟨(R u79 Z557 79),Z1391,(R Z2408 u15 15),Z3412⟩,⟨(R u79 Z808 79),(R u36 Z1728 36),(R u35 Z2606 35),Z3644⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4048,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1046 21),Z2047,Z2895⟩,⟨Z474,(R u57 Z1239 57),(R u37 Z2287 37),(R Z3206 u122 122)⟩,⟨Z613,(R u21 Z1458 21),(R u79 Z2428 79),Z3469⟩,⟨(R Z904 u17 17),(R u36 (R u35 Z1775 35) 36),(R (R Z2697 u100 100) u124 124),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,Z945,(R u37 Z1908 37),Z2797⟩,⟨⟨(R Z296 u69 69),Z4115,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1109 85),(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨(R u78 Z504 78),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2355 u14 14),Z3262⟩,⟨(R u78 Z718 78),Z1533,Z2484,Z3522⟩⟩,⟨⟨⟨Z87,Z3909,Z87,Z87⟩,Z982,(R u37 (R u35 Z1959 35) 37),(R Z2830 u53 53)⟩,⟨⟨Z382,Z4140,Z382,Z382⟩,(R u85 Z1157 85),(R Z2167 u122 122),(R u57 Z3112 57)⟩,⟨Z542,Z1358,(R u78 Z2375 78),Z3325⟩,⟨(R u79 Z773 79),Z1592,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3603⟩⟩,⟨⟨⟨Z147,Z4017,Z147,Z147⟩,Z1026,Z2020,Z2862⟩,⟨(R u65 Z437 65),Z1201,Z2253,Z3178⟩,⟨Z566,Z1423,Z2413,Z3420⟩,⟨(R u78 Z816 78),(R Z1737 u33 33),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3661⟩⟩,⟨⟨⟨Z175,Z4055,Z175,Z175⟩,(R u85 Z1062 85),Z2057,Z2907⟩,⟨(R Z481 u14 14),(R u57 Z1251 57),(R u101 Z2311 101),Z3211⟩,⟨Z617,(R u85 Z1475 85),Z2439,Z3475⟩,⟨Z921,(R u36 (R u35 Z1819 35) 36),Z2764,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,Z956,(R u37 Z1914 37),(R Z2803 u117 117)⟩,⟨⟨Z333,Z4122,Z333,Z333⟩,Z1128,Z2122,(R u121 Z2943 121)⟩,⟨Z516,Z1326,Z2361,Z3298⟩,⟨(R u78 Z722 78),(R u78 Z1545 78),Z2488,Z3546⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3917,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,Z990,(R u37 (R u35 Z1970 35) 37),Z2839⟩,⟨⟨Z403,Z4147,Z403,Z403⟩,(R u85 Z1167 85),Z2183,(R Z3129 u53 53)⟩,⟨Z546,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2385,Z3351⟩,⟨Z777,(R u79 Z1598 79),Z2583,Z3610⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4032,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1035,Z2025,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z449 65),Z1215,(R (R Z2273 u100 100) u124 124),(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1443 u96 96) u124 124),(R u79 Z2417 79),Z3427⟩,⟨Z894,Z1758,(R Z2643 u99 99),Z3668⟩⟩,⟨⟨⟨Z184,Z4061,Z184,Z184⟩,(R u21 Z1077 21),(R Z2063 u100 100),Z2911⟩,⟨Z489,(R u121 Z1268 121),Z2325,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u85 Z1488 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3493⟩,⟨Z925,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2768,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3774,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z932 u81 81),(R u101 Z1889 101),(R Z2778 u53 53)⟩,⟨⟨(R u78 Z284 78),(R (R Z4070 u32 32) u96 96),(R u78 Z284 78),(R u78 Z284 78)⟩,(R u21 Z1085 21),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨(R u78 Z497 78),(R Z1282 u81 81),Z2340,Z3251⟩,⟨(R u78 Z702 78),Z1507,Z2468,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,(R u101 Z1936 101),Z2813⟩,⟨⟨(R u79 Z346 79),Z4129,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1140 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3038 121)⟩,⟨Z532,(R Z1338 u122 122),(R u78 Z2368 78),(R (R Z3316 u96 96) u124 124)⟩,⟨(R u79 Z762 79),Z1571,Z2541,Z3557⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3930,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1998 101),Z2850⟩,⟨⟨(R u1 Z414 1),Z4164,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1180,(R Z2217 u99 99),(R u121 Z3144 121)⟩,⟨Z554,Z1388,Z2399,Z3384⟩,⟨(R u79 (R u78 Z804 78) 79),(R u36 Z1724 36),(R Z2592 u122 122),Z3635⟩⟩,⟨⟨⟨Z158,Z4042,Z158,Z158⟩,Z1040,Z2035,Z2887⟩,⟨Z463,Z1227,(R u37 Z2281 37),Z3199⟩,⟨Z601,(R u21 Z1452 21),Z2425,Z3445⟩,⟨Z899,(R u36 (R u35 Z1772 35) 36),Z2677,Z3703⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3814,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z942,Z1905,Z2793⟩,⟨⟨(R u78 Z290 78),(R (R Z4077 u32 32) u96 96),(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1106 85),(R u121 Z2093 121),(R u121 Z2936 121)⟩,⟨Z501,Z1296,(R Z2351 u14 14),Z3259⟩,⟨(R u78 Z706 78),(R (R Z1524 u14 14) u32 32),Z2480,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3902,(R u65 Z69 65),(R u65 Z69 65)⟩,Z979,(R u101 Z1941 101),Z2824⟩,⟨⟨Z373,Z4134,Z373,Z373⟩,(R u21 Z1144 21),Z2154,Z3105⟩,⟨(R Z538 u15 15),Z1352,Z2372,Z3321⟩,⟨(R u79 Z767 79),(R (R Z1578 u15 15) u32 32),Z2560,Z3599⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3936,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1020,(R u36 Z2016 36),(R Z2856 u117 117)⟩,⟨(R u1 Z421 1),Z1192,(R Z2221 u99 99),Z3166⟩,⟨Z558,Z1392,Z2409,Z3413⟩,⟨(R u79 Z810 79),Z1729,Z2607,Z3645⟩⟩,⟨⟨⟨Z162,Z4049,Z162,Z162⟩,(R u21 Z1050 21),Z2051,Z2897⟩,⟨Z475,(R u57 Z1242 57),(R u37 Z2290 37),(R Z3207 u122 122)⟩,⟨Z614,(R u21 Z1461 21),Z2429,Z3470⟩,⟨(R Z906 u17 17),(R u35 Z1782 35),(R (R Z2698 u100 100) u124 124),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,Z946,(R u37 Z1910 37),Z2798⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4116,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1110 85),(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨Z505,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2356,Z3263⟩,⟨(R u78 Z719 78),(R u78 Z1536 78),Z2485,Z3524⟩⟩,⟨⟨⟨Z88,Z3910,Z88,Z88⟩,(R Z983 u81 81),(R u37 Z1960 37),(R Z2832 u53 53)⟩,⟨⟨Z400,Z4141,Z400,Z400⟩,(R u85 Z1158 85),(R Z2168 u122 122),(R u57 Z3117 57)⟩,⟨(R u79 Z543 79),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2376,Z3326⟩,⟨(R u79 Z774 79),(R u79 Z1595 79),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3604⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4018,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1029,(R u36 Z2022 36),Z2863⟩,⟨(R u65 Z441 65),(R Z1203 u32 32),Z2256,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z567,Z1428,Z2414,Z3422⟩,⟨(R u78 Z818 78),Z1755,Z2627,Z3663⟩⟩,⟨⟨⟨Z178,Z4056,Z178,Z178⟩,(R u85 Z1066 85),(R Z2058 u100 100),Z2908⟩,⟨(R Z484 u14 14),(R u57 Z1254 57),(R u101 Z2313 101),Z3225⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u85 Z1481 85),Z2444,Z3488⟩,⟨Z922,(R u36 (R u35 Z1822 35) 36),Z2765,Z3754⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3824,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z959 u17 17),(R u101 Z1932 101),(R Z2804 u117 117)⟩,⟨⟨(R u79 Z334 79),Z4123,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1129,Z2124,(R u121 Z2944 121)⟩,⟨Z520,Z1328,(R u78 Z2362 78),Z3304⟩,⟨(R u78 Z723 78),(R u78 Z1546 78),(R u57 Z2490 57),Z3547⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3923,(R u1 Z99 1),(R u1 Z99 1)⟩,Z992,(R u37 Z1972 37),Z2840⟩,⟨⟨Z404,Z4150,Z404,Z404⟩,(R u85 Z1168 85),(R u35 Z2185 35),(R u121 Z3132 121)⟩,⟨Z547,Z1369,Z2387,Z3372⟩,⟨Z795,(R u79 Z1599 79),Z2586,Z3611⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4034,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1036,(R u36 Z2028 36),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z450 65),Z1218,(R (R Z2274 u100 100) u124 124),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1445 u96 96) u124 124),(R u79 Z2418 79),Z3428⟩,⟨Z895,(R (R Z1760 u97 97) u100 100),(R Z2644 u99 99),Z3670⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4063,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 Z1078 21),Z2064,(R u57 Z2923 57)⟩,⟨(R u78 Z491 78),(R u121 Z1271 121),Z2329,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u85 Z1490 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3495⟩,⟨Z926,(R u37 Z1873 37),Z2770,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3810,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z934 u81 81),(R u101 Z1891 101),Z2790⟩,⟨⟨Z285,(R (R Z4071 u32 32) u96 96),Z285,Z285⟩,(R Z1102 u150 150),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨(R u78 Z498 78),Z1288,Z2341,Z3252⟩,⟨(R u78 Z703 78),Z1518,Z2471,Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3871,(R u65 Z66 65),(R u65 Z66 65)⟩,Z970,(R u101 Z1937 101),Z2814⟩,⟨⟨(R Z349 u69 69),Z4131,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1141 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨(R Z533 u15 15),(R Z1339 u122 122),Z2369,Z3317⟩,⟨(R u79 Z763 79),(R (R Z1574 u15 15) u32 32),Z2547,Z3559⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3931,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z2000 101),Z2851⟩,⟨⟨(R u1 Z415 1),Z4167,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1182,(R Z2218 u99 99),(R u121 Z3150 121)⟩,⟨(R u79 Z555 79),Z1389,(R Z2404 u15 15),Z3385⟩,⟨(R u79 (R u78 Z805 78) 79),(R u36 Z1726 36),(R Z2593 u122 122),Z3639⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4043,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1041,Z2045,Z2888⟩,⟨Z469,(R Z1230 u96 96),(R u37 Z2284 37),Z3200⟩,⟨Z611,(R u21 Z1455 21),(R u79 Z2426 79),Z3446⟩,⟨Z901,(R u36 (R u35 Z1773 35) 36),Z2680,Z3706⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z35,Z35⟩,Z943,(R u37 Z1906 37),Z2794⟩,⟨⟨(R u78 Z291 78),(R (R Z4078 u32 32) u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1107 85),(R u121 Z2096 121),(R u121 Z2937 121)⟩,⟨(R u78 Z502 78),Z1305,(R Z2353 u14 14),Z3260⟩,⟨(R u78 Z707 78),(R (R Z1526 u14 14) u32 32),Z2482,Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3903 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,Z980,Z1957,(R Z2827 u53 53)⟩,⟨⟨(R Z375 u136 136),Z4137,(R Z375 u136 136),(R Z375 u136 136)⟩,(R Z1154 u151 151),(R Z2164 u122 122),(R u57 Z3106 57)⟩,⟨(R u79 Z539 79),Z1353,(R u78 Z2373 78),Z3322⟩,⟨(R u79 Z771 79),(R Z1579 u15 15),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3601⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3938,(R Z139 u99 99),(R Z139 u99 99)⟩,Z1023,(R u36 Z2017 36),(R Z2858 u117 117)⟩,⟨(R Z429 u137 137),Z1194,(R Z2222 u99 99),Z3167⟩,⟨Z562,Z1393,Z2411,Z3415⟩,⟨(R u79 Z812 79),Z1730,(R u35 Z2610 35),Z3649⟩⟩,⟨⟨⟨Z172,(R (R Z4050 u32 32) u96 96),Z172,Z172⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2052,Z2903⟩,⟨Z479,(R u57 Z1245 57),(R Z2299 u173 173),(R Z3209 u122 122)⟩,⟨Z615,(R u21 Z1462 21),Z2435,Z3471⟩,⟨(R Z908 u17 17),(R u35 Z1785 35),(R (R Z2699 u100 100) u124 124),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,Z953,(R u37 Z1911 37),Z2799⟩,⟨⟨(R u79 Z331 79),Z4117,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1111 85),(R Z2112 u97 97),(R u121 Z2941 121)⟩,⟨Z512,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2358,Z3292⟩,⟨(R u78 Z720 78),(R u78 Z1543 78),Z2486,Z3525⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3911,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z985 u81 81),(R u37 Z1961 37),Z2837⟩,⟨⟨Z401,Z4144,Z401,Z401⟩,(R u85 Z1159 85),(R Z2169 u122 122),(R u57 Z3118 57)⟩,⟨(R u79 Z544 79),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2382,Z3327⟩,⟨(R u79 Z775 79),(R u79 Z1596 79),Z2579,Z3608⟩⟩,⟨⟨⟨Z149,(R (R Z4019 u32 32) u96 96),Z149,Z149⟩,Z1030,(R u36 Z2023 36),Z2869⟩,⟨(R u65 Z443 65),(R Z1206 u32 32),Z2262,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z570,Z1434,(R u79 Z2415 79),Z3424⟩,⟨Z821,Z1756,(R Z2641 u99 99),Z3665⟩⟩,⟨⟨⟨Z179,Z4057,Z179,Z179⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2059 u100 100),Z2909⟩,⟨(R u78 Z486 78),(R Z1256 u17 17),(R u101 Z2320 101),Z3227⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u85 Z1482 85),Z2450,Z3489⟩,⟨Z923,(R u36 (R u35 Z1825 35) 36),Z2766,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z962 u17 17),(R u101 Z1933 101),Z2806⟩,⟨⟨(R u79 Z335 79),Z4124,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1130 21),Z2126,(R (R u121 Z2945 121) u122 122)⟩,⟨Z521,Z1331,(R u78 Z2365 78),(R (R Z3312 u96 96) u124 124)⟩,⟨(R u79 Z756 79),(R Z1548 u96 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3550⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3924,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,Z995,(R u101 Z1986 101),Z2841⟩,⟨⟨Z405,Z4152,Z405,Z405⟩,(R u85 Z1169 85),(R u35 Z2188 35),(R u121 Z3137 121)⟩,⟨Z548,Z1372,Z2388,Z3373⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R Z1601 u96 96),(R Z2588 u122 122),Z3612⟩⟩,⟨⟨⟨Z155,(R (R Z4035 u32 32) u96 96),Z155,Z155⟩,Z1037,(R u36 Z2029 36),(R (R Z2882 u52 52) u184 184)⟩,⟨Z455,Z1220,(R (R Z2275 u100 100) u124 124),Z3188⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1446 u96 96) u124 124),Z2420,Z3430⟩,⟨Z896,(R (R Z1761 u97 97) u100 100),(R Z2645 u99 99),Z3689⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4064,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u21 Z1080 21),(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨(R u78 Z492 78),(R u121 Z1274 121),Z2330,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z650 78),(R u85 Z1493 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3496⟩,⟨Z927,(R u37 Z1875 37),Z2771,Z3767⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
