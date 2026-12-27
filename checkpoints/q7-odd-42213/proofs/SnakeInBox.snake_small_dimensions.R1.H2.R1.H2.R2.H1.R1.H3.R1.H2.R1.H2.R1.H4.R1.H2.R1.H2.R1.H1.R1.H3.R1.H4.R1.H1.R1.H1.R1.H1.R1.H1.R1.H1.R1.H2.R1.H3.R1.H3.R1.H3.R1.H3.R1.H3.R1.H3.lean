import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2755311 : Store4 := (node (node (node (node (node (lf 57349) (lf 9002857884217955877012) (lf 69825364451415) (lf 15033172008)) (node (lf 7674638247921714299016) (lf 2089151) (lf 13429720636300764741676) (lf 15033262176)) (node (lf 14966595735) (lf 5436448781) (lf 140204511707358) (lf 14966595735)) (node (lf 128655344124076) (lf 9003002017000365523092) (lf 3342663) (lf 128655344124076))) (node (node (lf 1089541) (lf 12819341499) (lf 140202699579599) (lf 15772057652)) (node (lf 172051) (lf 565315) (lf 1007699) (lf 172051)) (node (lf 53330676293649) (lf 7449862223) (lf 3293449) (lf 53330676293649)) (node (lf 1433647) (lf 15101272279) (lf 3293535) (lf 1433647))) (node (node (lf 2617319431) (lf 4094074925) (lf 1013431976714764448) (lf 14362001475)) (node (lf 116560313360530) (lf 1630279) (lf 2056315) (lf 116560313360530)) (node (lf 55528894275589) (lf 123709085573265) (lf 3326245) (lf 55528894275589)) (node (lf 35737416605713) (lf 9224371956933029675162) (lf 9664004112) (lf 35737416605713))) (node (node (lf 9731907719) (lf 11732696719620923932718) (lf 60480052543526) (lf 123159530176596)) (node (lf 2147663880) (lf 972891882010476680) (lf 68727664771132) (lf 2147663880)) (node (lf 26940786647049) (lf 14698586323) (lf 3195187) (lf 26940786647049)) (node (lf 1482931) (lf 8389369941) (lf 1597475) (lf 1482931)))) (node (node (node (lf 155655) (lf 104465954128022) (lf 123710025195735) (lf 1925160)) (node (lf 1543675923) (lf 35738221944865) (lf 1957999) (lf 876644)) (node (lf 999903581619536014) (lf 14832771277) (lf 1148555359906676926) (lf 999903581619536014)) (node (lf 7315267629) (lf 51682885648454) (lf 3260747) (lf 7315267629))) (node (node (lf 4630585349) (lf 35738222026805) (lf 9371954918371161194702) (lf 13087801408)) (node (lf 172037) (lf 1614019) (lf 679987) (lf 172037)) (node (lf 123708011454609) (lf 14966972615) (lf 3293453) (lf 123708011454609)) (node (lf 4228243495) (lf 6376104027) (lf 3309933) (lf 4228243495))) (node (node (lf 4764917767) (lf 106115557187765) (lf 6913040483) (lf 819267)) (node (lf 5838659591) (lf 12027736546106338197510) (lf 8523833435) (lf 5838659591)) (node (lf 11544076420) (lf 1843409) (lf 3260711) (lf 11544076420)) (node (lf 106114751783057) (lf 6510321755) (lf 13087408144) (lf 106114751783057))) (node (node (lf 112709673787525) (lf 140200686117051) (lf 893035) (lf 15772319828)) (node (lf 14698373275) (lf 745539) (lf 1139548161054703804) (lf 14698373275)) (node (lf 26391030824968) (lf 1744981) (lf 3211583) (lf 26391030824968)) (node (lf 1466515) (lf 139103053766869) (lf 819235) (lf 1466515)))) (node (node (node (lf 548883) (lf 12953526453) (lf 140202833862871) (lf 12080144436)) (node (lf 3422740499) (lf 35738154827808) (lf 13503584176538449985582) (lf 876646)) (node (lf 532513) (lf 8707854109071898083468) (lf 3227907) (lf 532513)) (node (lf 11879686309) (lf 118211661586583) (lf 3211601) (lf 11879686309))) (node (node (lf 10000343173) (lf 68723570860085) (lf 53332622934096) (lf 12885721152)) (node (lf 5704425477) (lf 1613893) (lf 2007219) (lf 5704425477)) (node (lf 811043) (lf 53331750412305) (lf 3227927) (lf 811043)) (node (lf 12819243183) (lf 6376087635) (lf 3244399) (lf 12819243183))) (node (node (lf 13356032135) (lf 139101174472885) (lf 55531981545509) (lf 876611)) (node (lf 14429642899) (lf 118211393151111) (lf 16980598971) (lf 14429642899)) (node (lf 56627600613383) (lf 1728595) (lf 3244331) (lf 56627600613383)) (node (lf 12953460909) (lf 53332555767885) (lf 9664512016) (lf 12953460909))) (node (node (lf 1215997189231337478) (lf 12953575599) (lf 1941739) (lf 14362116182)) (node (lf 6241394709) (lf 1679555) (lf 2089087) (lf 6241394709)) (node (lf 385059) (lf 50583239802900) (lf 3195205) (lf 385059)) (node (lf 32988906012708) (lf 139103053717709) (lf 16912449571) (lf 32988906012708)))) (node (node (node (lf 1597573) (lf 4094124083) (lf 17114603743) (lf 123157382692916)) (node (lf 10403094675) (lf 869299194305052832) (lf 1144045712696787118) (lf 16913358972)) (node (lf 6510092321) (lf 7449747535) (lf 3318163) (lf 6510092321)) (node (lf 11611185293) (lf 999917878962077846) (lf 3342673) (lf 11611185293))) (node (node (lf 13221666949) (lf 68723839311925) (lf 123710025212065) (lf 138551351017536)) (node (lf 117110136283283) (lf 11953868503918561476612) (lf 1126034062429536434) (lf 117110136283283)) (node (lf 29139809902597) (lf 15101206735) (lf 3277083) (lf 29139809902597)) (node (lf 1450033) (lf 14967087323) (lf 3252619) (lf 1450033))) (node (node (lf 1140924421) (lf 1564735) (lf 55531914428452) (lf 16913031292)) (node (lf 14429642887) (lf 1712327) (lf 68727732019293) (lf 14429642887)) (node (lf 11678310534) (lf 6107619411) (lf 3178801) (lf 11678310534)) (node (lf 3959857203) (lf 6510321741) (lf 327715) (lf 3959857203))) (node (node (lf 13892968591) (lf 17114325179) (lf 1941613) (lf 138552827412566)) (node (lf 6241624077) (lf 1679437) (lf 69827176546398) (lf 6241624077)) (node (lf 10994736881380318609442) (lf 9003002018649834406084) (lf 3162439) (lf 10994736881380318609442)) (node (lf 6936804533563976614036) (lf 69825498701915) (lf 548904) (lf 6936804533563976614036))))) (node (node (node (node (lf 155653) (lf 9002857885867424645268) (lf 69825364418639) (lf 819240)) (node (lf 7674638256168252850312) (lf 17114325167) (lf 13429788191944845393964) (lf 15772418144)) (node (lf 14966595727) (lf 6241755205) (lf 140204511707326) (lf 14966595727)) (node (lf 1417261) (lf 9003002018649834291348) (lf 3162443) (lf 1417261))) (node (node (lf 872488965) (lf 12685107355) (lf 14967038159) (lf 138550545711156)) (node (lf 3556941843) (lf 581699) (lf 1007667) (lf 3556941843)) (node (lf 12953329809) (lf 7449731087) (lf 3326217) (lf 12953329809)) (node (lf 3288719399) (lf 15101272277) (lf 3318163) (lf 3288719399))) (node (node (lf 4764803079) (lf 68723570810925) (lf 1013431976714698912) (lf 14362894422)) (node (lf 116560313360516) (lf 56630687948871) (lf 8523849851) (lf 116560313360516)) (node (lf 88255274378863047984037892) (lf 15101206733) (lf 3162407) (lf 88255274378863047984037892)) (node (lf 35737416572945) (lf 1810525) (lf 98965710602256) (lf 35737416572945))) (node (node (lf 9731907717) (lf 1432213954964701230) (lf 495452590436827174) (lf 14227898452)) (node (lf 2147647496) (lf 630851) (lf 68726725247036) (lf 2147647496)) (node (lf 26391030841380) (lf 14295916691) (lf 3227955) (lf 26391030841380)) (node (lf 12550840499) (lf 8389369933) (lf 14227767331) (lf 12550840499)))) (node (node (node (lf 286727) (lf 101167016493206) (lf 140202833862875) (lf 16912449576)) (node (lf 3422724115) (lf 35738289143856) (lf 69826438291535) (lf 1925220)) (node (lf 999903581216882830) (lf 14832738501) (lf 3162371) (lf 999903581216882830)) (node (lf 4094009381) (lf 51682885648406) (lf 3293515) (lf 4094009381))) (node (node (lf 2483200005) (lf 4362575931) (lf 1843297) (lf 116561118134336)) (node (lf 434197) (lf 1630403) (lf 67076786634802) (lf 434197)) (node (lf 303139) (lf 16040845519) (lf 3326221) (lf 303139)) (node (lf 7449468967) (lf 6241869907) (lf 3342701) (lf 7449468967))) (node (node (lf 4765048839) (lf 139101174472891) (lf 15705333954) (lf 1597540)) (node (lf 1252047976952643590) (lf 12027736550504384708614) (lf 8523833403) (lf 1252047976952643590)) (node (lf 12080947332) (lf 15101206673) (lf 3326247) (lf 12080947332)) (node (lf 12953460911) (lf 68725718605909) (lf 116557896908816) (lf 12953460911))) (node (node (lf 112711552868493) (lf 12953575599) (lf 909419) (lf 138552693194836)) (node (lf 119859250946194) (lf 876635) (lf 1139548161054572732) (lf 119859250946194)) (node (lf 368675) (lf 51132995624981) (lf 3277119) (lf 368675)) (node (lf 1482805) (lf 123709890928845) (lf 835619) (lf 1482805)))) (node (node (node (lf 9518817198302440767492) (lf 12886417588) (lf 15101321431) (lf 13087703092)) (node (lf 5570224147) (lf 7121298999747529801888) (lf 17114718415) (lf 16912449638)) (node (lf 794657) (lf 1695823) (lf 3252619) (lf 794657)) (node (lf 12685025453) (lf 999917878962176198) (lf 3244369) (lf 12685025453))) (node (node (lf 10000375941) (lf 8389107771) (lf 53332622934048) (lf 12885737536)) (node (lf 5704687637) (lf 55531042086981) (lf 2056403) (lf 5704687637)) (node (lf 1351717) (lf 53331750395921) (lf 3277079) (lf 1351717)) (node (lf 12819226791) (lf 8255168603) (lf 3285391) (lf 12819226791))) (node (node (lf 1122313) (lf 139101174472877) (lf 59930162274341) (lf 1925187)) (node (lf 1237127) (lf 963883583311200390) (lf 17114816731) (lf 1237127)) (node (lf 10846892702916925472774) (lf 5839167571) (lf 3260715) (lf 10846892702916925472774)) (node (lf 11879686289) (lf 68725987057749) (lf 15771762704) (lf 11879686289))) (node (node (lf 9731956871) (lf 140200686117039) (lf 1958123) (lf 14362132566)) (node (lf 6241624097) (lf 1695939) (lf 69827243663455) (lf 6241624097)) (node (lf 483375) (lf 46734747664404) (lf 3227973) (lf 483375)) (node (lf 32988906012692) (lf 1008927827197329612) (lf 17046683683) (lf 32988906012692)))) (node (node (node (lf 1597575) (lf 4228341811) (lf 140202699612375) (lf 12080414772)) (node (lf 14161240211) (lf 869299194036617376) (lf 1941681) (lf 17046683755)) (node (lf 4362346513) (lf 6375989319) (lf 3326211) (lf 4362346513)) (node (lf 15906218149) (lf 999917328870719638) (lf 3162451) (lf 15906218149))) (node (node (lf 13221798021) (lf 4362575917) (lf 123709890961569) (lf 139650862661696)) (node (lf 117110136283269) (lf 11953940561512599404548) (lf 16980549845) (lf 117110136283269)) (node (lf 55528894308389) (lf 1712335) (lf 3293467) (lf 55528894308389)) (node (lf 35737416622121) (lf 16846151899) (lf 3187075) (lf 35737416622121))) (node (node (lf 2751537157) (lf 69823350956091) (lf 59380406452260) (lf 17046683715)) (node (lf 2214780949) (lf 1777863) (lf 68726792364093) (lf 2214780949)) (node (lf 26940786663461) (lf 5839151123) (lf 3211569) (lf 26940786663461)) (node (lf 3557187603) (lf 8389402717) (lf 12080021539) (lf 3557187603))) (node (node (lf 1187857) (lf 17114325179) (lf 68726792429645) (lf 139652339056726)) (node (lf 270233571573268492) (lf 5436448837) (lf 69827176546366) (lf 270233571573268492)) (node (lf 1433773) (lf 8117540287063797563540) (lf 3211591) (lf 1433773)) (node (lf 9002857885867424759972) (lf 53332690001999) (lf 1597480) (lf 9002857885867424759972))))) (node (node (node (node (lf 286725) (lf 12416606359) (lf 12913153249393756520526) (lf 835624)) (node (lf 7674638256168252833928) (lf 1581121) (lf 16980484301) (lf 138553498501216)) (node (lf 14966841487) (lf 7315497029) (lf 140204511576254) (lf 14966841487)) (node (lf 3288703013) (lf 1761367) (lf 3195211) (lf 3288703013))) (node (node (lf 1409359877) (lf 9224227824150620029082) (lf 17114587351) (lf 139650057355316)) (node (lf 5704425491) (lf 680003) (lf 811091) (lf 5704425491)) (node (lf 15100813457) (lf 4058707078566841466894) (lf 3195149) (lf 15100813457)) (node (lf 4228259887) (lf 123159866687700) (lf 3178861) (lf 4228259887))) (node (node (lf 1543626759) (lf 8389107765) (lf 1013431976446263456) (lf 15033172035)) (node (lf 1237015) (lf 56630687883271) (lf 8389615707) (lf 1237015)) (node (lf 88255274414894044026257412) (lf 1712333) (lf 3211559) (lf 88255274414894044026257412)) (node (lf 11215841098488869093392) (lf 53332555817045) (lf 105562780467216) (lf 11215841098488869093392))) (node (node (lf 79174032212100) (lf 12953575611) (lf 56631426072614) (lf 14227914836)) (node (lf 6107127827) (lf 876621) (lf 139105067180253) (lf 6107127827)) (node (lf 22542538801160) (lf 14698602707) (lf 3277107) (lf 22542538801160)) (node (lf 12148170899) (lf 123709890978005) (lf 14362001443) (lf 12148170899)))) (node (node (node (lf 548871) (lf 104465954029718) (lf 15101321435) (lf 17046683688)) (node (lf 5570207763) (lf 35738289143840) (lf 69826438291503) (lf 16912449636)) (node (lf 1318945) (lf 15906480325) (lf 3187075) (lf 1318945)) (node (lf 7315234853) (lf 47834259308566) (lf 3342667) (lf 7315234853))) (node (node (lf 4630683653) (lf 68723839311931) (lf 53332690051153) (lf 117660629778496)) (node (lf 696341) (lf 1728707) (lf 2056437) (lf 696341)) (node (lf 319523) (lf 8781650092566125265038) (lf 3293455) (lf 319523)) (node (lf 7449600047) (lf 8255152219) (lf 3162479) (lf 7449600047))) (node (node (lf 11208417415) (lf 139100906021045) (lf 59930162520133) (lf 835651)) (node (lf 1237139) (lf 14430101703) (lf 17114833147) (lf 1237139)) (node (lf 1368103) (lf 1712273) (lf 3162411) (lf 1368103)) (node (lf 11879702673) (lf 6241869909) (lf 117657408552976) (lf 11879702673))) (node (node (lf 94567664820356) (lf 1581247) (lf 876643) (lf 139652204838996)) (node (lf 4093911067) (lf 12175328519692063703106) (lf 1139548160517701820) (lf 4093911067)) (node (lf 483373) (lf 51132995510293) (lf 3350935) (lf 483373)) (node (lf 33538661834773) (lf 139103322218709) (lf 876579) (lf 33538661834773)))) (node (node (node (lf 1106053) (lf 1531963) (lf 140202833862863) (lf 116560312827956)) (node (lf 3025491222364862709779) (lf 869299194305118384) (lf 17114718383) (lf 17046683750)) (node (lf 4362346513) (lf 5436465223) (lf 3260675) (lf 4362346513)) (node (lf 15906250925) (lf 999917878962176150) (lf 3260753) (lf 15906250925))) (node (node (lf 11074117765) (lf 35738221977645) (lf 53332622835744) (lf 12885778496)) (node (lf 5704687637) (lf 46734412128261) (lf 2056371) (lf 5704687637)) (node (lf 29140078370853) (lf 1513254010252525584) (lf 3293463) (lf 29140078370853)) (node (lf 11745419407) (lf 6376087579) (lf 3309935) (lf 11745419407))) (node (node (lf 1140924423) (lf 139100905971885) (lf 59380406698052) (lf 1597547)) (node (lf 14429642887) (lf 14564253893) (lf 17114816699) (lf 14429642887)) (node (lf 10847144907794593103878) (lf 6107603027) (lf 3309867) (lf 10847144907794593103878)) (node (lf 12953460881) (lf 6510321749) (lf 138548129792016) (lf 12953460881))) (node (node (lf 11745239183) (lf 17114341567) (lf 1925347) (lf 14362173526)) (node (lf 6241296397) (lf 1794243) (lf 69827243663423) (lf 6241296397)) (node (lf 876591) (lf 50583239688212) (lf 3293509) (lf 876591)) (node (lf 29140413874196) (lf 1826911) (lf 12080021544) (lf 29140413874196)))) (node (node (node (lf 1597587) (lf 4228341787) (lf 14967070935) (lf 12080431156)) (node (lf 7748434236364146507923) (lf 869298094524989600) (lf 130857723101360) (lf 17047576702)) (node (lf 6509830161) (lf 7449731143) (lf 3350935) (lf 6509830161)) (node (lf 15906349229) (lf 123709622509781) (lf 3195219) (lf 15906349229))) (node (node (lf 1105927) (lf 68723839311917) (lf 1013431976714764496) (lf 14227767363)) (node (lf 98966046916740) (lf 14295867589) (lf 16980549813) (lf 98966046916740)) (node (lf 55528088969221) (lf 14027448465) (lf 3178789) (lf 55528088969221)) (node (lf 26941189333009) (lf 14967070875) (lf 3219847) (lf 26941189333009))) (node (node (lf 2751602697) (lf 69823350956079) (lf 61029808136231) (lf 17047249022)) (node (lf 2147663892) (lf 1630345) (lf 68727664902236) (lf 2147663892)) (node (lf 22542605918217) (lf 102157552558725185994768402) (lf 3309873) (lf 22542605918217)) (node (lf 3959840787) (lf 68725718556749) (lf 12885426211) (lf 3959840787))) (node (node (lf 2951623176328392572936) (lf 1564847) (lf 68726792429613) (lf 15033204832)) (node (lf 414348759649124364) (lf 6241787981) (lf 69827176415294) (lf 414348759649124364)) (node (lf 1532077) (lf 9003002018649834406036) (lf 3227975) (lf 1532077)) (node (lf 9002857885867424759956) (lf 69825498701911) (lf 14227767336) (lf 9002857885867424759956))))) (node (node (node (node (lf 548869) (lf 104465954128038) (lf 12913288357382577635406) (lf 876584)) (node (lf 1204243) (lf 35738356260913) (lf 16980484269) (lf 139653010145376)) (node (lf 855771900466610318) (lf 7315628109) (lf 140203706269886) (lf 855771900466610318)) (node (lf 4094042157) (lf 52232641372183) (lf 3244363) (lf 4094042157))) (node (node (lf 2483101701) (lf 1548349) (lf 17114587343) (lf 12885450816)) (node (lf 46732801122323) (lf 811075) (lf 811059) (lf 46732801122323)) (node (lf 15101075617) (lf 14966989007) (lf 3244301) (lf 15101075617)) (node (lf 7449485359) (lf 1794139) (lf 3195245) (lf 7449485359))) (node (node (lf 2617434119) (lf 8389107757) (lf 1013430876934635680) (lf 15033983072)) (node (lf 5838659603) (lf 12027664488512300269574) (lf 8389615675) (lf 5838659603)) (node (lf 99517413499013) (lf 15101206733) (lf 3227943) (lf 99517413499013)) (node (lf 11215908654132681342992) (lf 68725987057755) (lf 9664225296) (lf 11215908654132681342992))) (node (node (lf 9887797121270329483268) (lf 12953575611) (lf 60480052314150) (lf 14227955796)) (node (lf 1270064576834265106) (lf 876623) (lf 1139548161054703836) (lf 1270064576834265106)) (node (lf 26391030841352) (lf 14430134419) (lf 3309875) (lf 26391030841352)) (node (lf 1532083) (lf 139103322218715) (lf 15033172003) (lf 1532083)))) (node (node (node (lf 286739) (lf 104465551376534) (lf 123710025162959) (lf 105565196386356)) (node (lf 1812127763) (lf 35738289045536) (lf 13503516619794991923246) (lf 17046683748)) (node (lf 270353) (lf 14832738445) (lf 3195139) (lf 270353)) (node (lf 7315365933) (lf 51682885550102) (lf 3178833) (lf 7315365933))) (node (node (lf 4630814725) (lf 4094124085) (lf 53332690051105) (lf 123158187999296)) (node (lf 3556941829) (lf 1859779) (lf 2007251) (lf 3556941829)) (node (lf 417827) (lf 1712209) (lf 3162391) (lf 417827)) (node (lf 11879702695) (lf 6241869851) (lf 3211631) (lf 11879702695))) (node (node (lf 13355901063) (lf 106115557138605) (lf 59930162520101) (lf 1597542)) (node (lf 14429642899) (lf 14430036103) (lf 16980599003) (lf 14429642899)) (node (lf 56628003282983) (lf 15101206673) (lf 3195179) (lf 56628003282983)) (node (lf 106114751766673) (lf 8389369947) (lf 9664495632) (lf 106114751766673))) (node (node (lf 112159850864772) (lf 17114341567) (lf 1007723) (lf 123159664394326)) (node (lf 6241624091) (lf 1695949) (lf 1139544861982818492) (lf 6241624091)) (node (lf 876589) (lf 50583239802948) (lf 3178821) (lf 876589)) (node (lf 33538661720085) (lf 139103322218701) (lf 1925155) (lf 33538661720085)))) (node (node (node (lf 1204357) (lf 4228358203) (lf 15101321423) (lf 117659824472116)) (node (lf 10134659219) (lf 869299194305118368) (lf 16040714415) (lf 16912449643)) (node (lf 6509830161) (lf 6376005711) (lf 3293443) (lf 6509830161)) (node (lf 12684992677) (lf 972895731106496662) (lf 3293521) (lf 12684992677))) (node (node (lf 11074183301) (lf 4362575925) (lf 53332488618016) (lf 15772155968)) (node (lf 46732801122309) (lf 55531042021381) (lf 1728691) (lf 46732801122309)) (node (lf 55528357437477) (lf 1513262256791060496) (lf 3326231) (lf 55528357437477)) (node (lf 16040452263) (lf 4501428942933745877018) (lf 3342703) (lf 16040452263))) (node (node (lf 2751537159) (lf 864795044787683500) (lf 59380406698020) (lf 16912449603)) (node (lf 1761431) (lf 1630405) (lf 2072701) (lf 1761431)) (node (lf 11745419399) (lf 5704933395) (lf 3326251) (lf 11745419399)) (node (lf 1466419) (lf 68725987057741) (lf 139647641436176) (lf 1466419))) (node (node (lf 13892722831) (lf 1564859) (lf 2056427) (lf 15772336214)) (node (lf 6241624085) (lf 1053962173398220994) (lf 69826438225983) (lf 6241624085)) (node (lf 876603) (lf 134704470204565) (lf 3342661) (lf 876603)) (node (lf 32988905898004) (lf 53332690034775) (lf 12885426216) (lf 32988905898004)))) (node (node (node (lf 106662426886276) (lf 8254906427) (lf 17114587355) (lf 12080472116)) (node (lf 1220629) (lf 1597507) (lf 1007715) (lf 139654889193596)) (node (lf 6510092321) (lf 5302181903) (lf 3211529) (lf 6510092321)) (node (lf 8707709976289488437388) (lf 14564384981) (lf 3211615) (lf 8707709976289488437388))) (node (node (lf 1543577607) (lf 8389140541) (lf 8302034753247350751392) (lf 14228676692)) (node (lf 116558232961156) (lf 14295801989) (lf 16443416757) (lf 116558232961156)) (node (lf 55528894341157) (lf 15101206735) (lf 3227941) (lf 55528894341157)) (node (lf 35737416605737) (lf 14698569883) (lf 9663963152) (lf 35737416605737))) (node (node (lf 9740061023700435124228) (lf 1432179870104240174) (lf 60480052543558) (lf 117661971955796)) (node (lf 1476558856) (lf 1777873) (lf 68727664902204) (lf 1476558856)) (node (lf 26940786663433) (lf 14430150867) (lf 3326257) (lf 26940786663433)) (node (lf 11289668610479358230546) (lf 6241820749) (lf 548899) (lf 11289668610479358230546))) (node (node (lf 6493974569610265067656) (lf 17114325167) (lf 68726792233005) (lf 15033221216)) (node (lf 414364153214566412) (lf 7315529805) (lf 69826371108926) (lf 414364153214566412)) (node (lf 1532079) (lf 9002984002601856041108) (lf 3293511) (lf 1532079)) (node (lf 9002839869819446395028) (lf 69825498701903) (lf 14362001448) (lf 9002839869819446395028))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e60fc84b10405 0x13f2350c1e10411 0xd4c1c546a38986 0x1374250836e8d4b) (w 0x9a413981808d4f 0x13bc25684ec84d3 0x13b605981f284e7 0x13be20b840d05ed)) (q (w 0xdee1c184af06f5 0xe0e25d84cd09cd 0xe62354c35306e1 0xdfa355c40f059a) (w 0x7ca356c0bb057e 0x16cc2a446af8156 0x1a1409386388a93 0x99c13881808d63))) (q (q (w 0x9c6224845e84cf 0x1612359c4cd09d5 0xd2421e46b58b7a 0x1ae625e86b28d6f) (w 0x9d428246bb84a2 0x1afe14082088d7b 0x104c1ca46c18c76 0x1b1625084f88d87)) (q (w 0xaf41bc46c78712 0x1b2e26684e88d93 0xdea366c2cf0731 0x146429a46cf857a) (w 0x13ac25d86628a33 0x12f425d86148a6b 0x15542d1858a8da3 0x602369c17905da)))) (q (q (q (w 0x92c1298473092a 0xc7c19186c68dab 0x12f412884ea863f 0xf0c11384ea8647) (w 0x155a363c0fd01f6 0x11622abc1790a3a 0x96414746d7894e 0x14c62dc85308db3)) (q (w 0x60229bc51d0a6d 0xb3c1cb46db8322 0x9e613c81808dbb 0x13f236fc47904e5) (w 0x12dc10546e18992 0x1b9626783c08dc7 0xdca373c3ef0879 0x15540bc46e98952))) (q (q (w 0x1bae11b81f28aab 0x1382376c13b03ed 0x70c2e546ef8986 0x10a61de84288de3) (w 0xe22379c4a309c1 0x8dc14846f587fa 0x1be626685008def 0x154437dc5b90a21)) (q (w 0x9540c046fd8026 0x1bec2c3424d849a 0x161a37dc2ed0026 0x127c22b46ff8b72) (w 0x1c0e09d84588e03 0x137228dc51d0a35 0x129422a451d88f2 0x130c28e470586de))))) (q (q (q (q (w 0x9dc0cb81808a3b 0x78435081ff03fa 0x1c2609d81628e0f 0xdc2385c4a506e5) (w 0x1382386c3d5016a 0x47c219470f8472 0x135626a81808e23 0x4a389c4c309b9)) (q (w 0xdc2288c5130a22 0x6bc14a45138952 0x144c0fa47158366 0x1c5e13682088a27) (w 0x38238cc22709c1 0x155c2db471b80ba 0x1c7e06280dc8e3b 0x7ea390c30509b9))) (q (q (w 0x96427d472383c2 0x1bf637e81788e4b 0x8e405984a303e5 0x15440bc470f8e1e) (w 0x1c9e24f84548aa3 0x6022c3c58705d9 0x128427042498492 0x1cae37481f48e53)) (q (w 0x7d20cbc19703f9 0x2b41ba472d8166 0x143428580128e5f 0x14361ea83708a17) (w 0x10ca398c3d50d51 0x44c219473387aa 0x1cde13785028e6b 0x135239cc2810a11)))) (q (q (q (w 0x2b41b844d588ee 0x1cf61fa84328e77 0x372112c1e70449 0x1334281473f813e) (w 0x1d0e05680dc8e83 0x6b4247825b0e39 0x14f238ec4f909fa 0x2bc07147458b76)) (q (w 0x1d2637981f28e8f 0x10ca3a5c23903e5 0xff4306474d87b6 0x43421a474f8bfe) (w 0x1d4e05a87308ea3 0xe523aac3d309c1 0x70c148475786be 0xbb435a859e8eb3))) (q (q (w 0x92235ac4070b3f 0x4342214249849e 0x104c21f475b8786 0x1d7e158837a8ebb) (w 0xa423b0c35f06fd 0x1d9611f87638222 0x7d43b3c4a708ad 0x1aa61f086a88ed3)) (q (w 0x6440fd476b815a 0x6560ca84e9096a 0x20a3b6c1cb0535 0xf841b8476f80ea) (w 0xe841a482e08ee3 0x1dd61ce87608ee7 0x5e40a287450a99 0x1dde1b383968e8b)))))) (q (q (q (q (q (w 0x1a64124477981a2 0x1064282477b84a2 0x1dfe0e8829c8efb 0x16442b8c5bd0ae1) (w 0x1b0606286c08f03 0x5f40f1814903f5 0x13c028820a8f07 0x122c24686d2809f)) (q (w 0x8240d981588f0b 0x922371c4b70dc6 0x93c3bf47878396 0x1e261a184468eff) (w 0x1884277478b87de 0x74413344ef8c26 0x11123c6c297053a 0x103c222478f8826))) (q (q (w 0x3141054791867e 0xf0c1bd4793829a 0xa740e782668f2b 0x9bc10341cf852e) (w 0x1e661ce87568f2f 0x1b6a3cdc2b108b1 0x7f410181e30362 0x9a43b64203853a)) (q (w 0x146e28d80128db7 0x9223cec4110731 0x1e7e14e829b04d6 0x81a13cc27f04f1) (w 0x133413f8503036e 0x1a840d9820a84ff 0x112423041b383c2 0x65e0cb81fe8f43)))) (q (q (q (w 0x11923d1c4110729 0x6cc38347a58892 0x1a8613786a08e0f 0x7fa3d3c0770659) (w 0xfb41be47a98292 0x604135876c8f57 0x6023b6c2530496 0x8323d6c2530496)) (q (w 0x130c27d47af84da 0x141424a84d48f63 0x8fc34947b38a0e 0xbb437f85728f6b) (w 0x1e1c3c646ff8576 0x9ec28247878f3e 0x13a226ac4d50302 0x7f410184b508e2))) (q (q (w 0x522101c251052e 0x12620ccc0350332 0xaac169449988e6 0xabe157844a85a7) (w 0x1a82225c3a10d55 0x11a424146a18422 0x120623484808907 0x5520a9c12d02a5)) (q (w 0x4bc0ef4155825a 0xd76152835c83bf 0xb1a15dc2a10575 0xa8c16542c78546) (w 0xb2615182c88597 0xae2248c46b0921 0x11ac24742b98542 0x50e0958142891f))))) (q (q (q (q (w 0x6520a2c12b0289 0x100c18f419584aa 0x1aae2358784863f 0x4a28bc5170025) (w 0x1454009450f8a1e 0x14562a681788027 0x5e22a6c54f02f1 0x158c0ef41798aa6)) (q (w 0x154e2b281de8a9f 0x77a2b0c56103bd 0x160c17641df8ace 0x15962c282ec8ac7) (w 0xbb22b3c58905d9 0x163417645838b16 0x16162ce835c85db 0x14ba1aec59b06b9))) (q (q (w 0x16ec2a1452f8b76 0x15e62dd85788a87 0x14522c4c5bb0b59 0x16ec2b145158b76) (w 0xd762dd835c8ac7 0x169a292c5bd0a49 0x16f4287458b8b7a 0x15362de854c8a1f)) (q (w 0x15922b0c5bd0ac1 0x16f42c245658b7a 0x14fe2dc853e8b0b 0x15ca2a3c5b90a8d) (w 0x16e42be45738b72 0x153e2dc854e8afb 0x4a2c6c5b30b29 0x16cc0bc40138b66)))) (q (q (q (w 0x159e2d9856682f3 0x14a2290c5a30a41 0x168c29645298b46 0x14ee2d1853a8a5b) (w 0x15fa2bac5a30ae9 0x168c2cb457f8b46 0x165e2d185a08b2b 0x160a28bc5a30a2d)) (q (w 0x15b42a045838b46 0x152e2b6854a8a83 0x14aa291c56d0a45 0x15b42af452b8ada) (w 0xbce179801e8abf 0x7a156c2ad003d 0x178400f42a98552 0x166e32a801e8adb))) (q (q (w 0x7a14fc29f003d 0xbc400f42ab8556 0xbd617a801e85e3 0x7a2cec5fb003d) (w 0x18fc00f45a18c96 0x169e314801e8b47 0x7a2d6c659003d 0x190c00f45b38cba)) (q (w 0x16ee327801e8b73 0x7a2dec647003d 0x172400f45e18c26 0x7600e82f6803f) (w 0xbda00cc01905ed 0x12f40ca401b8036 0xbde09d8768832b 0x7c22e4c13b08b5))))))) (q (q (q (q (q (q (w 0x1bf22fdc13b0dae 0x4e4309c1db03b2 0x6a314c1f703e6 0x1b4a31fc40b082a) (w 0x11642348189060a 0xcfc21e464388ae 0x724135829a8c8f 0xe020e4c1cf0f5a)) (q (w 0xe7c1bf41cf8562 0x192e11382908537 0x78c327c03703f5 0x6c40c086558f06) (w 0x80c14e8297032a 0xa762b782b88407 0x196622b849f09b9 0x19761ab83550df5))) (q (q (w 0x38a36bc3d50e5d 0x15c32e472f815a 0x1ba637481f28ed3 0x53e0a781510df9) (w 0x80a37ec4cd0a09 0x522101c251097a 0x7ec0fe80370336 0x66e13984eb096a)) (q (w 0x81c099814d02c5 0x7f20fdc1e10e46 0x1b820f1c1e30caa 0x2a4071465587f2) (w 0x4b409581628dc3 0x276067809c8f07 0x14ca3c2c1230b9d 0x1da23cfc0cb0026)))) (q (q (q (w 0x2b4071837100b6 0x8440fd476987aa 0x35c38b41fb84da 0x1c7a38bc1e10422) (w 0xfe4219471f821a 0x3723dcc3c50f6f 0x1bf23c9c1630f26 0x114425547bb884a)) (q (w 0x1ef6108872288a3 0x8023dfc3c30865 0x1f0e04f87c18266 0x134427547c583c2) (w 0x1f2613a86fc8f8f 0xf243db47cb884a 0xb3c05c82a88f6f 0x115c09e82b88f9b))) (q (q (w 0x27c3c947cf88aa 0x84439181fd0266 0x127c3e7479383c2 0x1f4e05080fc8fa3) (w 0xa7a3eac0bb0b4d 0x1b223ebc0b90176 0x28428b46c987e2 0x6c00e85a68fb3)) (q (w 0x6c2d947db8032 0xa623eec69d0032 0x84414947df84ea 0x1f8610882088527) (w 0xa4a3f1c7170c61 0x115c2f4429384da 0x1c8a3f2c12b0262 0x192422c82110266))))) (q (q (q (q (w 0x1b323f3c2a1054e 0xf4c21b46cd81aa 0x11bc26f86968fd3 0x11bc26e47eb88d2) (w 0x1fbe1cf837c8fdb 0x1bbc27084c50d69 0x155410b84fa8fe3 0x1b723f9c5830d6a)) (q (w 0x16c15c46dd81aa 0x13823fac16908b6 0x1fe611987f7898e 0x13ea356c4bf0d59) (w 0xdba3fdc1a5034e 0x13fa3fec2a50542 0x142a3ffc1a5034e 0x3840b2812d008e))) (q (q (w 0x17405880a508a6 0xd5419a837106de 0x16942d485630b2a 0x10cc17f83170906) (w 0x44c23487fd086e 0x122424e48018312 0x121c13486fc9007 0x27c07148058d96)) (q (w 0x78409981610402 0x5dc0ba846d0c86 0x1f02403c5910aca 0x146c023816503c2) (w 0x18d404f80a505da 0x1740e180e301c2 0x8023e0c807066a 0x11c0b2480783c2)))) (q (q (q (w 0x3fa404c05701c2 0x15940b78067015a 0x3fe19a85910a4a 0x3fa0b7c05d0e5d) (w 0x5bc3fe87c1044e 0x1f0614086fc81ff 0x1c5c07f82eb0ed1 0x44c21b8433062e)) (q (w 0xacc3f287fd097a 0x202e4008705056e 0x10dc21983170ed1 0xacc40586970226) (w 0x1ff440087e50e0a 0x120c2c5855a9003 0x202e0c482ff038e 0x20362b185a50905))) (q (q (w 0x203e234818905fe 0x2032408c05b02c9 0x204e0c4880d88d2 0x127c224848f09f1) (w 0x71c0b681850c86 0x20562b2855b0b5e 0x205e0e385150ab1 0x206619a85630b1d)) (q (w 0x15c42b282a70f9d 0x120a40dc3350b22 0x146c2bb481d8312 0x207e150802d0572) (w 0x20860f0821103f9 0x207440d846d0f9d 0xcd42c885710b16 0xd7c1cf83949037)))))) (q (q (q (q (q (w 0x314412c6651047 0x116c224816101c2 0x206c17d82ff08aa 0x20a60628822904f) (w 0x1740e180e10c56 0xc5c1fa83f9104e 0x208c3e0866c904f 0x20b61fa882b81ae)) (q (w 0x20b2417c02d01c5 0x10dc4008717104e 0xbb2413c1130866 0x115c065846d0a6e) (w 0x11b422b45379012 0x20c62a78550905b 0x6dc12648338436 0x123c27d41b788e6))) (q (q (w 0x20de06b8822906b 0x9bc14a824f0f65 0x3442d648398422 0x208c356883b81b2) (w 0xfd441ec35f073e 0x44c21988270cd6 0x157c17648019002 0x61c234847b038e)) (q (w 0xfe41ff84dd0ff6 0x12aa413c4c30dde 0x194415388170432 0x1fec0c382a50bbe) (w 0x209e26186ef104e 0x20643f6c4690fd9 0x11ec1fc8437062e 0x123a41fc4c309ba)))) (q (q (q (w 0x1243f9844f08ca 0x32c0058809008e 0x17407180e1014a 0x1bbc0c387fb107e) (w 0x160c2da85670a66 0x137423d83f90ffa 0x1fb421b83170986 0x15442a784aa8fe7)) (q (w 0xa942ef8011054e 0x1fb4413883f045a 0x1bbc0c384c30ff6 0x2c11986d2904f) (w 0x2242b385330196 0x189c25f87e68467 0x38c07082330c7a 0x7ac413805d0386))) (q (q (w 0xfe421b83170fda 0x1bbc0c382270ff6 0x1fcc26184dd08f6 0x123c22484aa8467) (w 0x4b409581648a67 0x1fce0c384e28fcf 0x1fb43b4482788fa 0x20fe3fe8437062e)) (q (w 0x210623d82b30e09 0x165419a483f907e 0x5c40e3855d1087 0x10dc18b8827107e) (w 0x210c2aa483f9082 0x1fb43f8822d1087 0x1fda422c7fd062e 0x211421b47f7845a))))) (q (q (q (q (w 0x124423185ea908b 0x163c2bc8589058e 0x4b40058131066a 0x209c41f81bb108a) (w 0x5bc4208437062e 0x1fb43fc881688c7 0x1584255458f904e 0x113c19a8591107f)) (q (w 0x38c07081650112 0x19c3e9484583d6 0xcd42c885250a1e 0x2114292c05b00ae) (w 0x13141d883b509ba 0x1f4e18b87ed0d6a 0x924422c1230fbd 0x194c31385c70cb6))) (q (q (w 0x13722e3c4370fa6 0x1c9e23d82fb0e4e 0x6840b981a30b8d 0x1c9c41381b90b1e) (w 0x15722c7c113086e 0x11640e382b90aea 0x14095813102e2 0x10dc39388270b1e)) (q (w 0x1fb4421455d8226 0x1fdc21b8727062e 0x171e3c083348b1f 0x4ac09884590572) (w 0x15740dd858f000a 0x10dc3938317104e 0x113c255455d8226 0x2a428888090aa6)))) (q (q (q (w 0xba426283b109ba 0x5e42a88597080e 0x1fb40f587f90aaa 0x38c07087e70112) (w 0x118c2ae805d037a 0x44c21b83170466 0x18ea0dec801104e 0x6f439a42e9884a)) (q (w 0x1260248464837b 0x101e0d381a30f41 0x113e02d80b101c5 0x19722aec44908ad) (w 0x1ff41b883750566 0x8443bd81f88b2f 0x12f412888048f03 0x2006190845e8fa7))) (q (q (w 0x16c41748058636 0x384044851a904f 0x20be0b0813d01c6 0x210e25e82511041) (w 0x122423c0370291 0x10942824049808e 0x18e431d84cd0502 0x212e17d82b89093)) (q (w 0x1f92426c4250d3d 0x1152427c1711016 0x20bc40848518892 0x20462d285ab0a16) (w 0x18dc25e824d0401 0x1e060f087810c72 0x84425e82510e45 0x214e34b8635105f)))))))) (q (q (q (q (q (q (q (w 0x1e06071809f0f01 0x71c2ad83d90ac9 0x58442987810342 0x203242ac133030a) (w 0x190c22b816d060e 0xc0c183845a90af 0x5b412f84fa90b3 0x16d43fd81c7091e)) (q (w 0x160c24f856b0abe 0x115c236856705da 0x215442c88130aba 0x159e1ff83a9085e) (w 0x1e7c02280f500f9 0x14da022c089027a 0x22402288591026 0x17407080e30fce))) (q (q (w 0x10b41d483ff0ace 0x2341ae4045885e 0x83a03ec36b0756 0x3d60f0808d81ae) (w 0x13e441983190a65 0x2242c4807d09fa 0x38407185590996 0x58442981c7102e)) (q (w 0x1ffc0f58133030a 0xf142b8884a80fb 0xc6424788150b5e 0x127c236882709f2) (w 0x1f42ae845708b6 0xbf43ff880b109e 0xd7c3f7407d886a 0x12f40b7862b06bb)))) (q (q (q (w 0x1e040d982110c72 0x38c04f80e1018a 0x127c42b41b380ba 0x83c12c865509fa) (w 0x6cc0998165029a 0xcc407087e7018a 0x44c21a807d00ba 0xf0c0f080450ffe)) (q (w 0xdb422a4045837a 0x12d4275407d8f9e 0x14bc06541b38402 0x94436f42018b4a) (w 0xa9c32b862708aa 0x6f41e180450542 0xdae1838812808b 0x1b4a216c36d1049))) (q (q (w 0x10b422a846d07b2 0xa3427b825b0f42 0x31404f8807044e 0x5840ad80e101c6) (w 0x6fc0dd811f0266 0xffc1d483f5097a 0x96c2d78834885b 0x127c23686d30aca)) (q (w 0x14ce42c84570aba 0xffc1b587e5085a 0x6fc0dd81bd0752 0x155c2d5442d808a) (w 0x1566234881d0a6f 0x159e237846b09f1 0x1f43c0c49f09f1 0x15dc1e486d30632))))) (q (q (q (q (w 0xa3412d85590aae 0x38c04f8807044e 0x6ec099812b02c2 0x47c21a82fd037e) (w 0x96c32a47cf8ace 0x1c723f3c55906d6 0x1f9c22b855d093e 0x156422b47e78ace)) (q (w 0x13fc27c825b093e 0x1f9e17e87e70632 0xae41b680cb01b9 0x16942d4852f0aea) (w 0x4c43f28459103a 0x20243f38005001e 0x10b421a82fd0f9e 0x6ec08f81bd097a))) (q (q (w 0x1f2007c045037e 0x132c27d848f0892 0x1b4c2d7857304b6 0xd7203ec5650b0e) (w 0xf44216c66b097e 0x584071809f00fa 0xea41ff836b0a66 0x6fc0dd811f0786)) (q (w 0x13f21b5c5f10d2e 0x1e022b9c25b0996 0x156436984550632 0x19ac3dc836d0ae6) (w 0x5843e780e3097e 0xdac21a82fd0fce 0x6f400786970be2 0x1140df81bb023e)))) (q (q (q (w 0x207410080e0801f 0xb8c22c845502c2 0x3400882a1054e 0x3e022811f001e) (w 0x207a022c3a90d69 0xb2c192420186da 0xdae38b88488597 0x6ca1b6c30708a9)) (q (w 0x12fc33541b3897a 0x80605082008fff 0x1221b5c00f06d5 0xd7c1c040498892) (w 0x1a540db8740902b 0x89c1468259041e 0x12434981e10366 0x4cc1e180c50f3e))) (q (q (w 0x38c044809f027a 0x6f408f816101c2 0x215a0d9c36b001e 0x21641d4804508da) (w 0x20740508810808b 0x3740af820108b6 0x80642c880901c2 0x212c23683c50ac9)) (q (w 0x162c40e845b08ae 0x216419a85910ae2 0x20462ae81548ae3 0x143c2d58545103a) (w 0x59407180890a36 0x1142b88434902f 0x964113828c808b 0x1a5426686fd09d6)))))) (q (q (q (q (q (w 0xc6c3d28693097a 0x83a2b8c3c307ea 0xa3412c8741036e 0x1a5426684eb044e) (w 0x1e940f08693097a 0x1142b88435062a 0x20241e1881702be 0x6ec10080c510b2)) (q (w 0x552022c11f0386 0x207422485a50a86 0x209c0b2845b08b2 0x202442c804500b6) (w 0x47c00781bd0366 0x139a022c36b0376 0x6ce25e84cd08f2 0x6de2f885f30fca))) (q (q (w 0x195c32d81b308a9 0x6dc02282a1054e 0x3e0de83c3001e 0xffc21a831909f1) (w 0x6ce234882c808b 0x6de23e818709bd 0x1f82100c25b0519 0x1c040db436b83c2)) (q (w 0xf6c00741b788fa 0x2e42d0400f837a 0xe5c356837d059e 0x6f6062835f073e) (w 0xd7c06e809f0fdd 0x12f41e181bd08b7 0x9cc2438148837b 0x9444178843006e)))) (q (q (q (w 0x20243e180e28a87 0xf54331457180ae 0xf6c089868d037a 0xe7c35641bd801e) (w 0xd7c06c80d10b42 0x1f0e33188230e03 0x1f86052809306e1 0x1f843cf80570e5d)) (q (w 0x47c22786490bd2 0xfd43e1811f0e86 0x1f0e3f1811f0866 0x6400e801b0b41) (w 0x3c0de87c28fc7 0x6f60c487f2801f 0x63c0b188091021 0x15ac2a68549026e))) (q (q (w 0x1123e1c7830ad2 0xf642c184830fa2 0x15542b785a50792 0x1f0c13187830a2a) (w 0x1f0e1478291042e 0x1fd40aa854b0aed 0x58c42c88090aba 0xa443e18137031e)) (q (w 0x4f402d81688f87 0xac41cf83788fa3 0x199c22a84bd06be 0x1fbe234846d0d2e) (w 0x1fce426883d0cd5 0x12f434a84cd0d8d 0x1e8407b80ef0fe6 0x6b412e81a901f2))))) (q (q (q (q (w 0x120a077c291051e 0xb8c22a823b0a6e 0x3bc3e182a1054e 0x1e0c1e183db0fde) (w 0xf54148828f042e 0x12f43ff40ef801e 0xde43e6839681ef 0xd7c1cf86ad06fa)) (q (w 0x3dc1b580f98c56 0x18ac15f88148a6f 0x36406888430b4e 0x18aa216c0f7085a) (w 0x2ec2d646c78faa 0x31439f842c8f9b 0x1b1c21645378a6e 0x3dc07c80d901a2))) (q (q (w 0x1e4a07cc3db0786 0x3dc29b826b0ef6 0x3c1ed83c301f2 0x1f140b440ef81de) (w 0xf5407740f981c6 0x96427e40ef8226 0x58c0a680f4885b 0xa3c12c88070266)) (q (w 0x27c41480dc81eb 0x3d621983f501ea 0xe64211841d0035 0xaf415482cf01aa) (w 0x1ab41be83790172 0xd7c07a8637073e 0x3141fa839881eb 0xb3c29bc0dd0866)))) (q (q (q (w 0xdf404f80b90b4e 0x89c148839f0d5a 0x23207ac35f01ea 0xbb2363c259029a) (w 0xfe407e85570602 0x1e7c415808f04ba 0x4cc403809f01ba 0xc5c2b886c702c6)) (q (w 0x10dc21981e107ea 0x8fc335828f0fa2 0xa44113823b0456 0x178c31e86670c56) (w 0x18dc3ed40f581ea 0x3bc00780f48d8f 0x1f1611f829081eb 0x3d425f80f70c56))) (q (q (w 0x9443c940f5801e 0x3d638b80f48f27 0xcd405285110b25 0x1ff402b805d0b2e) (w 0x3e411387f08fab 0xbec17f87048fb7 0x14442c983348e0b 0x38c1ab805700ba)) (q (w 0xc5c38280ad06e2 0x113c3fe84370866 0x3bc00787ef8f06 0x137207ac0f50fe7) (w 0x161c1b783b308a6 0x1f8402385110cba 0x1f54070816902ce 0xc5c3fe844f0fda))))))) (q (q (q (q (q (q (w 0x3d608980f48767 0x1492229c1d50bad 0x1fc42b28247076a 0x3c3c187c50c4e) (w 0x17419a85910fda 0x10dc21983170e4e 0x14c4065424781de 0xa3c3fb81a90aa2)) (q (w 0x59c02387ed0f06 0x11e07080e30112 0x18ac31384bf0fb5 0x5a409b87ed008e) (w 0x10dc3938433062e 0x11e077800f048e 0x91e42582fb0b8d 0x1544224854702a9))) (q (q (w 0x58c0d984590352 0x1662298c28f0f06 0xc0403383350a56 0x4c17183348603) (w 0xed407385390b1a 0x37418080fd011e 0x14c40998807013e 0x15c02e82470476)) (q (w 0xa3c113821701f2 0xc5c3e887830522 0x3f607b84370866 0xe6406780d505e5) (w 0xe7c36386ad059a 0x18e41af83f107d2 0x10cc1fa80fd0c56 0x11c07780f5001e)))) (q (q (q (w 0x124c37c40478e2e 0x95424386ca819f 0x1fcc02340d5897a 0x3be25e8792808f) (w 0x1f12023c113008d 0x1ae434680f5823e 0x91e08f8291044e 0x314171c14d041d)) (q (w 0x3e407081670962 0x7415540f984b2 0x3d437e868c8603 0x91c1e1843307ea) (w 0x3c08f828f04b2 0x1d1207ac0470c62 0x16c0a681630316 0x78406b80f9041e))) (q (q (w 0x85c07a868f04ba 0xa44113828f04b2 0x3c0f58631023e 0x3d602385e90d12) (w 0x3e617d82ff0d4d 0x10dc21983170ed2 0x19242f4868907a6 0x116c06286a0848f)) (q (w 0x1a341238663097e 0x1c0435043b58d76 0x1a32123c2470cc6 0x10cc1fa82470fa6) (w 0x91e34583b50786 0xf6c377822703f5 0x16a424041fb897e 0x3e40c783b58b06))))) (q (q (q (q (w 0xf4c21b86ef09ba 0x198a22dc4c30f72 0x130c022845b03f6 0x91c34786490d12) (w 0x91e2db848e83f7 0x44c0fd80ef0d19 0x3e007804701ea 0x125414682590e81)) (q (w 0x19e435c824d044e 0x11e316867707b6 0x1ae437c84950499 0x6ec0df858e81df) (w 0x3d63e284330386 0x10cc1fa80ef0cf2 0x18b42f28677008e 0x7ee1168200808f))) (q (q (w 0x8060dd81bf0aa9 0xa3c11e825d0da5 0x7ec100829108b7 0xf5c1e380450b06) (w 0x1f3c3f3452b8986 0x14c60df81bb086a 0x14cc0b0807d01c5 0xffc0df81bb1026)) (q (w 0x1f629585310752 0x1f4147825d0f85 0x19042f2852b07b2 0x12fc1b4862d0cea) (w 0x14ae12e828e80fb 0x1fdc393823308b5 0x19d432085e50dde 0x10cc1fc8437062e)))) (q (q (q (w 0x19ca22dc00f0ce2 0x206c17d84550892 0x3f4298c1c3101e 0x10dc18b83f908b6) (w 0x11c33d807d0866 0x19c4316864106d2 0x3bc33c4047801e 0x1fbc21983f508c6)) (q (w 0x19c433b84f107aa 0x1f600780470cbe 0x1c140e183171031 0xf543f78433086e) (w 0x197c03e867b0f72 0x18b433a8641008e 0x3d2023c00f0ce2 0x1bf203ec62d0bca))) (q (q (w 0x19e406a867704f2 0xf0c21983f500fa 0x1f60078671008e 0x10dc18b86410a61) (w 0x18b41e1843307f2 0xf0c1b480fd06d2 0x1c1407f40ef8c5a 0x3bc32f844f0fde)) (q (w 0x116c1fc8679097a 0x10dc18b807d0cf6 0x18b402383c30866 0x11e00786710bca) (w 0xf0c35d83db0cf1 0x20e40e887b280fb 0x10cc1fa80ef84de 0xecc32f407d80fa)))))) (q (q (q (q (q (w 0x6400d85b881eb 0x149207ec677003a 0x38c06e808f00ba 0x20842b8809f0a22) (w 0x89c32085e503c2 0x161c3e880f5097e 0xfe4119872708fa 0x10cc21b86ef09ba)) (q (w 0x1794261804507b6 0x1f433d86750c82 0x1f60078671008e 0x3d6108826d0529) (w 0x20bc07a8195108d 0x94410880ff9086 0x3c023807d0cf2 0x15ac131400f8226))) (q (q (w 0x2e40cb87a8808f 0x1f635684bf03ca 0x133406a82790a09 0x7960a68164832f) (w 0x1162119c2690f65 0xbfc26e43b38892 0x754091829888b7 0x149618b843288c7)) (q (w 0x604126848709d1 0xffc1fc85828a63 0xffc1fc85868a67 0x15c61e184368a73) (w 0x163634e801d0fb9 0x10ca2c7c4250cd9 0xccc21b459187a6 0x7440e581808b33)))) (q (q (q (w 0x11dc280869c8b8f 0x7542e946a788e6 0xb3416783008e03 0x1d1611f828c8603) (w 0xaba356c35f0d59 0x2e41bf42af88ea 0xe461c886e288eb 0xaaa0fec64f03f9)) (q (w 0xd7c16782d708ea 0x130c27c464f8d5a 0x12141f883828dc7 0x125414185028ed3) (w 0x1f0e11e82908f27 0xa3a3e2c0ad0ee1 0x201421a47cf880e 0x1f5602582c68fa7))) (q (q (w 0x120415d85750b51 0x149629284368fb7 0x1f7618c831508bd 0x70414847d38fa6) (w 0xadc05883748fcf 0x1fc624484608fdf 0x1384260849f0a12 0x1fce11c84de8a13)) (q (w 0x1cca3fac5a50901 0xce422247fd8232 0x1db43c647ff882e 0x1dfc13482968edb) (w 0x142c2b782ba84d3 0xaee1af8396852f 0xc923c6c04d02b1 0xd403f431f863e))))) (q (q (q (q (w 0x1fe38b874e806b 0x9ca192c1af02b1 0x4a40e4474f87da 0x8f40de82908393) (w 0xe841a48444837b 0xea41d88370900b 0xa9405983728763 0x2b41b948078542)) (q (w 0x203e15082a51013 0xdf2408c4c30955 0x37240ac3790072 0x2ac06e48178226) (w 0x141a412c1131037 0xe8421e4827892a 0xd3c22148298692 0xa9415186f49057))) (q (q (w 0x124c20a8506905b 0x1bae05a86ea906b 0x20e615382a10e05 0x141a41ec38d0c81) (w 0x1eaa423c493084e 0x8dc14647ab8976 0x2136403863c9097 0xca61ca8329072d)) (q (w 0x1aba427c82d0c89 0x70c14746af848a 0x2156092844490a7 0xe5a168c2d10731) (w 0xd7c14d4857809a 0x1b2625d86c88537 0xa3242cc35f073e 0x201242dc23f0222)))) (q (q (q (w 0x174071485d8822 0x45608a829090bf 0x1272430c4170889 0x134c1e041b18362) (w 0xa9440843c18816 0x12cc2734811854e 0x215620c885490c7 0x1c3a432c23903e1)) (q (w 0xd941ca470f87a6 0x12ac0eb820e90cf 0xa9c152825909ea 0xfb425d837890d3) (w 0x21b620a80ce90d7 0x12ac06d821f0519 0x153411481d903e6 0x6ac09f81530a8a))) (q (q (w 0x19343d2845f08b2 0xa8c1c686491072 0x3432885df054a 0x87e32082a70542) (w 0x130427987390cb5 0x20c2279c48907ea 0x177c419828d0432 0x98a39cc0110ca2)) (q (w 0x54c0df828f10d2 0x154c2b085490ad2 0x44006873902da 0x18f2006c1ab029a) (w 0x36c32283730746 0x13cc255800d023e 0xa94151845f08ca 0xe2406282a70542))))))))) (q (q (q (q (q (q (q (q (w 0x190415282a3071a 0xa04107400d843e 0xe7c006864c82db 0x34404863c801b) (w 0x1162006c2a1054a 0x20f210fc2a70542 0x55c10680c501b2 0x7fc12487d704d6)) (q (w 0x84410f81330e46 0x194c15181e1097e 0x203c31e8649054a 0x184441c85f8841b) (w 0x343138649041a 0x6400e85a2801b 0xbb2106c6690036 0x54a10fc3070752))) (q (q (w 0x98e22f84650356 0x1d02153c33d0f4d 0x8840c0433d84f2 0x88627584e7033a) (w 0x372279c61303e5 0xac43b945498222 0x59416085e700a6 0x17642f58465001e)) (q (w 0xd4c2f285e908b2 0x4ac097812d0956 0xb1a2b0c4c30262 0x1194245856306b2) (w 0x15bc2bc85eb08c2 0x1f9422c847b0572 0x4bc09684ab0bd2 0x4c4095800b000a)))) (q (q (q (w 0x158426185ed0bbe 0x15bc2c484908017 0x1e943d082b90586 0x1f942f5845908f6) (w 0x4ac002812d0bd2 0x1de2002c1710262 0x158625f839f0c9e 0xe7c2b086dd0ad9)) (q (w 0x2c00285e506be 0xe7c35645618bc6 0x179400580048adb 0x162b085e30ada) (w 0x11822b0c1190e99 0x15e62f584791006 0x70c2df834d0fca 0x17742c4c7830372))) (q (q (w 0x4c409682110bb2 0x4c409685888bbf 0x4343a145898bb2 0x177c00285ef0f0e) (w 0x16242ee86a1018a 0x17aa002c00b0be6 0x4b406a833d0fe2 0x142f881310bde)) (q (w 0x16543e983348017 0x10d424185a90bd6 0x1740b58131023e 0x5ae095812d02ca) (w 0x17bc3b6880b0ea1 0x8442ee85f102e2 0x174182816b0bba 0x59422c845707fa))))) (q (q (q (q (w 0x17cc2f4800f0f06 0x4ac09685d90016 0x592005c0050262 0x16fc095812d00ba) (w 0x8442ec85ef0392 0x2c2f380050be2 0x17a42bc8456800b 0xd3c098812b025a)) (q (w 0x1e0c0dc81c30b7e 0x142ee800b0bce 0x11e422b40058bb2 0x4b606b839a8017) (w 0x1b141c5413187ea 0x5c611f84de82d7 0x13e22bcc4850d95 0x1f22c4c4c307fa))) (q (q (w 0x43c071407d86c6 0x1766086873c8b7f 0x9a43bf86db0491 0x4ac05581f484d3) (w 0x1609780050bb6 0x1d7a095c2270dbd 0x12543d6412f813e 0x177619384468bb7)) (q (w 0x111a2efc3fd0e21 0x1bd22f1c3490746 0x179602283150942 0x87a2f3c1d51089) (w 0xf74420421f88d2 0x17ae10887868bd3 0x14c20cdc4bd0335 0x6140db4531897a)))) (q (q (q (w 0x17b60898732836f 0x5e06080170185 0x1c9a060c2fd0e09 0xf7407c40c385fa) (w 0xf7604b877681f3 0xf461e283d105d9 0x1f622f7c4490e05 0x5922f8c0050152)) (q (w 0xa5a2f9c15100ae 0xc341394297800a 0x184e1a58446861b 0x193e1ad80c70719) (w 0x1f8a329c3490885 0x95413946698d16 0xfbc3344255890e 0x8843d946ad87ce))) (q (q (w 0x102c37c8495033a 0x1acc27384850cd2 0x1334345886d0d5a 0xd241d1843c833b) (w 0x384044881e8443 0xe2a356c00501c6 0xb0c37d46c5818e 0x143528389018e)) (q (w 0x6400e801e8db7 0x110200fc5d30036 0xe7443545dd8bba 0x1bd605982f68dbf) (w 0x13e237dc11b0fcd 0xb22381c4c90802 0x100c36947058b02 0x13b2388c0050802)))))) (q (q (q (q (q (w 0xbf421944ed83b2 0x1438e42fd886a 0x1aae00286aa8e3b 0x53a314c0050c51) (w 0x14321414f800a 0x142e002850a8c87 0x143a009c0050025 0x1432e450f800a)) (q (w 0x146e002851a8cbb 0x145a288c0050a21 0x142aa4517800a 0x155e00285568aab) (w 0x14522a8c0050aa1 0x142a64515800a 0x5e600281788a9b 0x1e7a2cbc0050b2d))) (q (q (w 0x143694723800a 0x1c9e00288328da7 0x207a100c0050401 0x142ac4739800a) (w 0x1600284f28ab3 0x17fa279c5170aa9 0x120a39ec6710276 0x11242f78457060a)) (q (w 0x6c2de47438276 0x1d36341801d0032 0xe523a8c51b05d9 0xc323afc36701a2) (w 0x4ec0fa430b8616 0x176e2ed8740861b 0x26e04d83bf01d5 0x128c26181f30c49)))) (q (q (q (w 0x5e402340eb89c2 0xfec1fb8586808f 0xf8405a8748877f 0xdec01882e08edb) (w 0x2ec1c04031857e 0x4ec2894773897e 0x1dfe28a856e8eef 0x11c423b84bd09d1)) (q (w 0x1c0602e87008f07 0x81a3c3c3d5086d 0x11cc39b479f829a 0x28c39c447788ee) (w 0x18840f0879e8e6f 0x1e7e0b481670276 0x1e7c380c7010c11 0x1a2c304826d0372))) (q (q (w 0x4ec10886208f3f 0x18240dc870102d2 0x822345c79f0d16 0x81a380c2070f1a) (w 0x1e360f0836b0f1a 0x1c123cfc0ab03ed 0x155c12347058a36 0xe404c82aa848f)) (q (w 0x18843c186988073 0xa4437b8227047e 0x26634586370372 0x1b7a310c11f051d) (w 0xd7c40a469986be 0xe0236fc3ed0976 0x63c22b47838f36 0x76c0a7479b8316))))) (q (q (q (q (w 0xa043be47a783b2 0x18dc08880988faf 0x14442b40998d16 0x1a2e209839280a3) (w 0x7c23ecc4c309bd 0xd441b847e38276 0x1cde05987368fcb 0x1f9e08983db086d)) (q (w 0xfd41fe83990ced 0x4740708435018a 0xd3430485d300ba 0x127419782d905be) (w 0xb6604c847108e6 0x18dc23b869d0d06 0x11c4239849d0692 0x5343d042df8132))) (q (q (w 0x1826108878c88ef 0x13e231bc1d903e1 0x10fa33bc3ff0916 0x169234ec413073a) (w 0x145c10047f18a2a 0x4dc0df81689007 0x1241c382629017 0x564107480f8892)) (q (w 0x31c05280de903f 0x4f415b84589063 0x54416287a49067 0x20f620182ec82a3) (w 0x46c341834f0ba5 0xd2424e45d3823e 0x210604c847108e6 0x10d41fa82d90d4d)))) (q (q (q (w 0xcbc2e988410d06 0x2642388473093a 0x12ec1ae409985be 0xb7e1d0875c85b3) (w 0xd76071805b0a2d 0x11c606380c90a35 0x1cd2239c22704e5 0x96c2aa45d387b6)) (q (w 0x127c230468384ba 0x16661eb85988d4f 0x1d760d481ad08c1 0x214a420c1170e65) (w 0x12a438641218242 0x32406f46eb8dd6 0x8ec341484580ae 0x10643e048538522))) (q (q (w 0x21a6017816890af 0x11c428d82c50719 0xacc1b6836e90d7 0xdbe2a984aa86db) (w 0x12422a9c46f02ee 0x21be3d087a5063a 0x16dc40e855d02b6 0x15ca438c4070b56)) (q (w 0x122c2aa82ed0802 0x15740ad87a108d6 0x145c2d58871103a 0x5440dd81bf10d6) (w 0xeb61d684aa903b 0x200636d82c31001 0x11c4009855305da 0x4441e680dd018e))))))) (q (q (q (q (q (q (w 0xa840f5844902a2 0xdcc15b83710606 0xc74371486b86a6 0x207a438c4030712) (w 0x20ac03a8073020a 0x1742e881250106 0x7841a4811101c6 0xdc41e1886b0cfe)) (q (w 0x46c02f407386a6 0x143c2a2880e820b 0x37402480c70db6 0x181c3028111079a) (w 0xdc418182a100e6 0x1ce1a98373056e 0xec418d88130ab9 0x20c4352838d02c2))) (q (q (w 0xc0c150881d018e 0xd4c1b982b706e2 0x154c4008586901f 0x4e1a980130a22) (w 0x190c26c81dd0955 0xe340b0831b0aba 0x4c06388310d4a 0x11240a8880f0796)) (q (w 0xadc1b883030542 0xf2e0dd835306e6 0x1cc24d864b04e5 0x1dc4071869300a6) (w 0xd4c1b883c30222 0x15cc401407390d6 0x1a9434a80c70192 0x20ac34883f50832)))) (q (q (q (w 0xf2c2e8867f024a 0xf0c0f580730386 0xdcc15b83710542 0x444071407386a6) (w 0x126e09284468797 0x1cc403980c50a91 0x31c064801280e7 0xa8408883cd01ba)) (q (w 0xd4c1b883730606 0xd4c1b982b70892 0x106441544d983d6 0x1cc26c86048aa7) (w 0xc541e2858680e7 0x10d41c482fd0866 0x2b403943c586a6 0x136623e84de80e7))) (q (q (w 0x2b41a983cd06e1 0x20cc1b680130ba3 0x31c0f583530892 0xdaa325c6a50192) (w 0x215c31d436b84da 0x200e1b588018c5e 0x97c0d0824d09d5 0x132c04c84bd09fe)) (q (w 0xf5440184f90982 0xdc41e180c500e6 0x1c1418e850f0ad2 0x31c0648373056e) (w 0xd4c1c4864b0d4a 0x1aa41b586388997 0x31403984cb09ff 0x68c0aa44cb8d4a))))) (q (q (q (q (w 0x132a0aac16502d2 0x20ac31744cb815a 0xdc05f464b8b8a 0x192c05fc843105e) (w 0x1a12407c3c306d2 0x203c3b885d51056 0x37402e810d085e 0x4c04380c71062)) (q (w 0x7ac1b883b10786 0x54426583f500e6 0xd4c224836d1066 0x11c41e84013815a) (w 0xdc421783fb01ba 0x15c06f408786a6 0x20021b6c4710a36 0x2416443d18806))) (q (q (w 0x11c41b6857b071a 0xf44400c2ed0aca 0xc0c1d88635010e 0xf461a9837106e6) (w 0x203e0d98133105d 0x100c1c680c51005 0x203c40080870636 0xdc418183b107a2)) (q (w 0xf461a98373056e 0xc6c1c680c509fd 0x1aa434b44ff86a6 0x200c27f88009007) (w 0xec418182b707a2 0xf461a9837106e6 0x15c1c6804b02c9 0x2b41e844ff8192)))) (q (q (q (w 0x4e03984cb0026 0xd4c00982a11011 0xf46062836a8027 0x182a265c2510335) (w 0xdc41e184cb0d52 0x4c2fb821106a6 0xa5a009c0ad00e6 0xa8c0648073818e)) (q (w 0x200e18183891003 0xd4c4018111089d 0x5b60f0816c9013 0x131c26f480f8d3e) (w 0xdcc4048630903b 0x2b4352835306e2 0x8443d748098026 0xbc3d7c165029a))) (q (q (w 0xdc41b988030052 0x2b41a986a5018a 0xa5a404c0131012 0x20c6063881f8542) (w 0xfd4088810f0c95 0x113c217810d0786 0xdcc42283031062 0x20241a983710026)) (q (w 0x5b60b6863a8c97 0xa401787af0c95 0x211400980c51062 0xd4c1b883730606) (w 0x16c34486fe8c97 0x192c1c680df0636 0xdcc1d882a10606 0x2024009835306e2)))))) (q (q (q (q (q (w 0x1ebe17d84368c97 0xa5a325c0ad0c95 0x3241e582978052 0x17e400986a5018e) (w 0xd4c1b883730606 0xa437f48098c96 0x21ae1c680df0636 0x21c217802901c5)) (q (w 0x21e1a9837306e2 0x215c238883d0c19 0x1dc4071860b0052 0x21ac04386010222) (w 0x17e400988090762 0xdc41b983030c0e 0x21aa217c64b06a6 0xdcc18186a50762))) (q (q (w 0xf443b8c35306e2 0x181c2fc842f0bee 0x4e056864b0026 0x11a423787f30c69) (w 0x804429828e87a3 0x186442b8624885f 0x8dc0fb464b8c46 0x7da429c13b1013)) (q (w 0x1b6c30e487381e6 0x1a94064861f079a 0xdc418183890546 0x120a43ac35306e6) (w 0x4ec43bc1f7031e 0x11c42d588750dea 0xc0c35283890546 0x200c1a9837106e6)))) (q (q (q (w 0xd4c1b883730d4a 0x186a401c0ad0d52 0x9b4107487590e6 0xadc017887490f3) (w 0x2c4227837106e6 0x200e00983531006 0x211430f883110d5 0x76c25548318542)) (q (w 0x1dc414b846f08da 0x2114039486b81be 0x2114418886b0542 0xdcc18182a10762) (w 0x192a039c35306e2 0x20c630f8471107a 0x174086882b0b85 0x186441880df01ba))) (q (q (w 0xa841e183b107ea 0xd4c1b883730606 0xdb42d584829063 0x1cb40fb81db0f36) (w 0x20c437a813b089a 0xdc41b983030542 0x4c354807306a6 0x145c0ef40739006)) (q (w 0x1ce056807283bf 0x2c41b982b70c35 0xdb6039801306a6 0x84c36086350e21) (w 0x764144818710f2 0xdb439681f703ae 0x5940b4814d0346 0x37c181802f018a))))) (q (q (q (q (w 0x16c227837106e6 0x200c03980070162 0xf12003c01306a6 0x2c4288861f01b6) (w 0xa8c06380c90e62 0x1c3435283530712 0x47c21b407386a6 0x187c056808681b7)) (q (w 0x1c00980730c22 0x1e1a980070e1a 0x1ce11a813f03ed 0x1afc30581d70e95) (w 0xc0c400408790ae 0x174436d860482cb 0x3241b883030c0e 0x17d40598373056e))) (q (q (w 0x17e400986a506a6 0xbc43941d7800e 0x75c14b80e302ca 0x1a941c480c70192) (w 0xdc41b983030bf2 0x4c1a985f50166 0x10c0824165800e 0x11c41c680df01ba)) (q (w 0x31404341058a46 0xc6c201838d0c1a 0x17e415b810505da 0xdc41b983030c0e) (w 0x5941d8860106a6 0x17d405985f70426 0x1d1a082c0070026 0xbb423880290222)))) (q (q (q (w 0x314043860d0806 0x17dc10981050ee2 0xdcc18186070bf2 0xec4300835306e2) (w 0x1c2fa80b302ca 0x49c32940878026 0x18040b283f5010e 0x17d405983710786)) (q (w 0x1d4c0098353000e 0x1e00380130bea 0x21a2009c23d09b1 0x10b410440878052) (w 0xac0b441058982 0x21dc17b4025804a 0x215c347402b8276 0x26419e41658cfa))) (q (q (w 0x82604c827883af 0x118213cc2310c6d 0x9040fb4289829e 0x65c34d433d826a) (w 0xdb603380fa86a7 0x183a1a9c09906a5 0x6021e2c6250f92 0x26413341818132)) (q (w 0x10b604c870684cf 0x17aa124c0990491 0x2643d6444d8132 0x93604c824c89b3) (w 0x6226ac09909a9 0x26410140198132 0x6e04c801a8407 0x18fa00ec0990039)))))))) (q (q (q (q (q (q (q (w 0x2640cb45238132 0x14c604c8530832f 0x171a119c0990465 0x26413445c78132) (w 0xc0604c830084d3 0x176a0e4c0990391 0x1fb434b40998132 0x176e00c85e08ba3)) (q (w 0x12aa0efc1df0955 0x6a43d8408b8116 0x128c26f41ab8356 0xf161e2862289bf) (w 0x16b22f5c1251055 0x6c2dd4637803a 0x113231fc019003a 0x6c2ed46a5824e))) (q (q (w 0x8243d946a9803a 0x6400e859c8d7f 0x13563c984d48b3b 0x934360c283104d) (w 0x7c625181f08db7 0x18de00c801b0c6d 0x1bd611482350aa9 0x1382383c0b30c31)) (q (w 0x125412641f183e2 0x1b6e36d86b88e1b 0x60202ac05501c1 0x1b1a13ec27d04ee) (w 0x1d32396c41f084e 0x1672398c41f084e 0x34c2de459d8036 0x2c428d474b819a)))) (q (q (q (w 0x6141484753814a 0x123e0d6848e830b 0xa2a3b8c49f09f9 0x171c14c47938ff6) (w 0x2006161838e8f5b 0x143239dc3c30e75 0xfbc354450d815a 0x9743c9480387ce)) (q (w 0x200620188008f27 0x16b2418c02f0dd1 0x1202066c0cd01a6 0x43406e40d38fe2) (w 0x20f609f86d28fe3 0x1d4616282c30ea1 0x7cc0fa82350285 0x21ae243818090d3))) (q (q (w 0x1722439c02703ed 0x17ea43ac27308f2 0x10ec0cd4877844e 0x217a0cdc2510406) (w 0x47438d443b823a 0x81c38a87008e37 0x1c5619e86288e03 0x4ae0fb812b05ed)) (q (w 0x3d243cc05d0b7d 0x6564178149032a 0x652133c267040d 0x65610881e103fa) (w 0x784137827f0f19 0x9bc04c427f8422 0x1e361fe85ec8133 0x623b7c1cd0edd))))) (q (q (q (q (w 0x12142c6487b881a 0x21fe24a81d690fb 0x1aaa440c1db03e9 0x220e27e84f904b6) (w 0xce619c84170879 0x46e02e811b01c5 0x1672398c7310f81 0x15c0704885883e)) (q (w 0x222620f863e910f 0x154a36fc39d0dbd 0xa9432e4553824a 0x222e21281968cbb) (w 0x1c122acc1890ab1 0xa8c14b47058546 0x1cc642b8730852f 0x1d42150c2a10dfd))) (q (q (w 0x12d408246ff8546 0x1c762b3871c820b 0x1db214bc043052d 0x9ec2984751848a) (w 0x10f2141c4cd0506 0x21aa3b6c40d07ce 0x21ae275827309a2 0x176a386c70d03ad)) (q (w 0x10542058523003a 0x9343e381808a47 0x4ec09545db897a 0x1f1e06380dc8257) (w 0x12446c0c901b9 0x1ce03981f70282 0x223e1f483f10b39 0x7da448c03706f5)))) (q (q (q (w 0x1f02449c29102c2 0xc74382489587ea 0x14ae0dd852a8e0b 0xfb41d1834b0935) (w 0x184a24dc6870bae 0x4442fb46138746 0xf9c1f7820c912f 0x42419380829133)) (q (w 0xf0c39a407780ee 0x226e20f86a88107 0x155244ec55908ad 0xeda44fc22b0476) (w 0xede20083590992 0x4fe0fb813f0009 0x1b22450c02908b1 0x83a431c48510c6))) (q (q (w 0x7640f948a383ce 0x8d40c281f6914b 0x8d61d187aa830b 0xa8e15182a50711) (w 0x882152c3510715 0x15c38248a787ea 0x1c16070838f02d6 0x2062443c0c9110d)) (q (w 0xe2c0b5831d06b2 0x5ae1fe838f0e36 0xa34454c25b0401 0xfc435448ab8522) (w 0x1d9c3f148ad87d2 0x139c33e84790276 0x17ec04f81ce8ecf 0x7da0e7c4bb0256)))))) (q (q (q (q (q (w 0x4be09d85fb025e 0x22be0fb81db0e71 0x107c35986d50a0d 0x1da425d859d111e) (w 0x19a236ac275108e 0x1da425d86b307d2 0x22c609d855c911f 0x1c52459c4a50711)) (q (w 0x2ac06e80ab0192 0x9b423185d6916b 0x18fa45bc0ab0876 0xfa423c813b0aba) (w 0x26435986cb111e 0x9d442387690976 0x44c45a488f8daa 0x1a6c11384d90342))) (q (q (w 0x12943c148b98cb6 0x10a4084478386a2 0x1d603a8077020e 0x1aa40c0841f0d81) (w 0x211c12882530496 0x9fc354407784ea 0x211c03b86b307d2 0x1de13a84bb0ed2)) (q (w 0x1b1c083c27b108d 0x9440ca41098a62 0x121c0c9849c832b 0x22c433f4193864e) (w 0x1864125c6010cfa 0x2ac422871484a7 0x73c259876684eb 0xac42e4427b8976)))) (q (q (q (w 0x12cc23c838104ff 0x89c2758273064f 0x12ec095809f04f6 0x3b401486ac84f7) (w 0x16941db80e50a16 0x1d0c0a88305101a 0x191433f82530bde 0x19f409d879f0482)) (q (w 0x139a072c6190c02 0x1f8c25984a70016 0x4ec1f684bb039e 0x1d3c19384ea8017) (w 0x4ac04f800b044e 0x9d2005c3ed0976 0x1a2411384d90342 0x1da439840ed8c92))) (q (q (w 0x75c0c986f8839f 0x88c12b41938926 0xd841f6860d0782 0x2c0ce868e8447) (w 0x67624384bb0446 0x88e334800b0b39 0x906347800b0c19 0x12140ce822310da)) (q (w 0xfb41c18240833b 0x354386419d833a 0x1d3424981d68483 0x35412086b907d2) (w 0x7f40a442418ed2 0x9440f0882f0422 0x1eac086873e84a7 0x95e1f683a30bc6))))) (q (q (q (q (w 0xfb412a887f0bb5 0xc9e453838a84eb 0x42e03c84170215 0xc9c062827d10fa) (w 0xd441b0809b09ce 0x5fc1f684bb0966 0x38c02e849a864f 0x176c1938235013e)) (q (w 0x9d431d860d0222 0xcb211ac3ed04aa 0xe341fa82c100f2 0x9f408540798716) (w 0xcfc24b8079018a 0x26c27384850d8e 0x12ec259835106c2 0x21aa03cc17f07da))) (q (q (w 0x3540eb409b89b2 0xfa41f8874c81ab 0xe8c1a1843c8217 0xc9e055812a84fb) (w 0x1272196c00b0c1d 0x9542ed433f8932 0x89c45787e28687 0x115c18284790d96)) (q (w 0x112409d81510bde 0x90430c4361800e 0x80427f85168483 0x12a40ec81db005a) (w 0x6cc3f185fb03ee 0x109c44441b38276 0x14c4083863e876f 0xedc36d86c107d2)))) (q (q (q (w 0x41e3b484cd0c3a 0x19a41f4841f0db5 0xa0e30d8283108e 0xede31d88b9116d) (w 0x46411b81b30ded 0x18ec0ca86248367 0x6542fb43c18976 0x10da1f8c4bb0bea)) (q (w 0x160c217442787b2 0x2a423844298f6e 0x10d42f28428885f 0x15cc08c842985fa) (w 0x227c148449787fa 0x17dc36a860c8933 0x206402c851a8937 0x38c3e3888d05da))) (q (q (w 0x10d417e87b70156 0x181422487d307fa 0x126c2fa86070bf2 0x7ac1f8449b8226) (w 0xf0c43a43f18936 0x1c17e84330e72 0xd8444786328937 0x1ce443b45318976)) (q (w 0xe2c27f80890936 0xf0c095809f0f06 0x12ec00382fd0866 0x114c14c449b8276) (w 0x43445c811d04da 0x114e298863b0936 0x114c1fa87c1076d 0xf0403b860e876f))))))) (q (q (q (q (q (q (w 0x1b6a1dbc3f1076e 0x114e3b486bb0e5a 0xfa439686c10211 0x1dc3b484cd08a6) (w 0xedc0f583c103d6 0xff4089849a8213 0xbb4217843a876f 0x1edc1e0c7d31032)) (q (w 0x20b40b5861d0892 0xff421a82fd0ace 0xfa412a825287d3 0xff425d84330786) (w 0xede1f883b70226 0x5ac31984490781 0x20b417e84350f6e 0xedc1f883fd0ace))) (q (q (w 0x1da084c1090226 0x1de318868f111e 0xa643c280ab0875 0x26c0e5826b01da) (w 0xff425d84330786 0x1dc31886030226 0x186c25d819480ef 0x1de084863100ee)) (q (w 0x12ec12083610cfd 0x392076c67d0c02 0x9ec1e1810b0626 0x180400384d703d6) (w 0x1dc07686870cfa 0x3940ca861881cb 0x1de03b862f0976 0xa043e088471109)))) (q (q (q (w 0x126a072c60d0ed2 0x20e40d940ed823e 0x1f02084c07701ca 0x3520b5c1931136) (w 0x15740ad87a10912 0xe0c23c8291020e 0x12ec275816b044e 0x35608f8769099a)) (q (w 0xf0c08c88950865 0x9c434a40d581aa 0x1d62083c319062a 0x41c2c18819113e) (w 0x10d421982fd0792 0x68408c865b0d36 0x56e0ad87a0820f 0xa4440986950aba))) (q (q (w 0x160c2d7889f0922 0x68432d869b0aca 0x1154224869482d7 0xf6421b82fb05fe) (w 0x41c1fd83f702d6 0x1d7444f41078232 0x20640e181210522 0x1152090c1190b06)) (q (w 0x112409082fb05fe 0x10dc1fd83f70d2a 0x41c1a183c30866 0x1a6c32d86250232) (w 0x135c08480e501aa 0x1f4c41e40d580ee 0x156430284490aba 0x1edc146829104ba))))) (q (q (q (q (w 0x159c41684d7046e 0x47c1fe82fd0ae6 0x1bea072c3fd01da 0x179440c86d30476) (w 0xf0c1a181a101db 0x1edc21a843305fa 0x159c41685f50232 0x202a083c3fd0ae6)) (q (w 0x20b4214410980b6 0x41c1fe85730ace 0x1dc06a811f01ca 0xa440dd88b481ab) (w 0x180c3248689046e 0x1da4141807701aa 0x39603b80d5023e 0x1edc14881c31031))) (q (q (w 0x10d417e85e5046e 0x47c30186490d12 0x1edc076410787fa 0xff42b9843505fa) (w 0x192434483430342 0x1efc083861b023e 0x47c072868f07fa 0x73c06ac07701aa)) (q (w 0x17c43e3835c81cb 0x41e100849881db 0x40a880c90e09 0x15cc08380ed0012) (w 0x13dc0ad86428003 0x1124148828d04b6 0xe1c0ae87a48013 0x11e406e80e30aba)))) (q (q (q (w 0x89c44f82730be2 0x100420181510012 0xafc3b940ed8002 0x684076867e820f) (w 0x191413d86190686 0x1dc33e86010d02 0x3b606a80e50d0e 0x9c42f8838701b9)) (q (w 0x584321412182a2 0x17c427b80e3051e 0x24115889f0242 0x100433f844902a2) (w 0x42c189852b0002 0x1804340864501da 0x39434380770cfa 0x2603b811101aa))) (q (q (w 0x15aa03bc3fd0e69 0x10ac00440d582f2 0x38c01180fa81cb 0x3c40fb40238152) (w 0x22bc2fd40a981e6 0x11c2076c13b0fc6 0x16c37040f180b6 0x48602d874681e7)) (q (w 0x1a6a0adc5e50869 0xff40ad416b8ace 0x8ec0df829082b7 0x65624784f88327) (w 0x6ce05780a30a35 0x22820e5c333084d 0x18d20a0c7470282 0x6415641cf8f92)))))) (q (q (q (q (q (w 0x142c32885148477 0x76c06481430a7a 0x6140fb81a503b2 0xa4414681f301ba) (w 0x38a0a1c2370156 0x2ac0a1824190e6 0xcb43184143846e 0xfd4152825684f7)) (q (w 0x22a212bc3ed0442 0x38c14682910be2 0x1f1c28b42838222 0x96c10082a58be2) (w 0x806088828d0522 0x676306819d0d65 0xbee2e1800b0b9d 0x9ea196c1270bed))) (q (q (w 0xfb42f1832d024e 0x1b24363427b8012 0xd0c03c83390eda 0x12ec13d825504a6) (w 0x241d1834907da 0xfb425d819c80f3 0x1214111419d8bea 0x41419c876d09ce)) (q (w 0x6741098257018a 0xd241d184bb0bea 0xa141f6822107ea 0x192c0058164833b) (w 0x49417d400b89ae 0x13ac11382910386 0x95c062800b020a 0x39425d819d0426)))) (q (q (q (w 0x8841fa85e3021a 0x218a005c28507da 0x4161d183ed0976 0x59619c876d0b39) (w 0xce43b680010cd1 0x8d429582a302d6 0x2c13a810502ca 0x4341fa8079050a)) (q (w 0xe8c1a485e30442 0x6072800907da 0x178a004c5f1113d 0x444425400b824e) (w 0x324162838e80f3 0x5961ad86c481cb 0x1ca0a1c1110285 0x8dc40d825d0192))) (q (q (w 0x1ce08880790156 0x38203cc2650449 0x5ae08882830192 0x181a0cec0d70ce9) (w 0x88e234855d0276 0x187c0f084770415 0x11ac0ce86890446 0xf6c2e8419d8d22)) (q (w 0x2bc41f42238d2e 0x2243a9850f0b0a 0x5dc237871b0876 0x5de328846d05d6) (w 0xfd43e483530425 0x54c0bb8335086a 0x16042be854b0b26 0x118402582c70af6))))) (w 0xb940ba82e708be 0x1a6c111846d08d6 0xa9c19d0d22 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16980287575),(2,2150098844208105591415719610859524),(3,712789),(4,32038969482772916761436166),(5,123709823819969),(6,1777731),(7,99512312578089),(9,563017030409134125),(11,14228553877),(12,119860593524869),(13,119860593524871),(14,119860593524883),(15,981897982155816976),(17,32987496529925),(18,26391030702085),(21,110016824832366882230444052),(24,8117540287063663362181),(26,53198824209243672341971077),(28,896324638145159302),(34,572024229395554336),(35,4649056922773817245740),(36,56631627014151),(39,109413756452999),(40,972895731106242695),(42,17593662578695),(57,38387305937419498271809589),(58,42207532655818064223487422742362464392),(59,69825498677335),(60,1126006022332702874),(62,972894629849899155),(63,9371815283684847378472),(65,14831853662),(67,37936372719621),(69,549493036112060435),(70,118210252128422),(76,140204712665277),(77,1139544860908855470),(78,7933045805483725848723),(84,51130847756321),(95,1139527266910773394),(96,55531042119757),(97,68726255394893),(102,138548599619708),(103,140204712902863),(105,32947139744644019507281964),(106,1436706559140151340),(109,53332488618049),(114,56631157776391),(117,9371756706103030153236),(118,30528476340580330452099078),(119,140202632290485),(120,15089828501748629823497),(121,2751725573),(122,106115490029744),(123,134702322122836),(124,68725181653069),(126,981902380337037398),(127,1139516821214789813),(130,139103322153165),(131,990909030104211589),(132,454899299512557573),(133,9335061429123894853728),(138,35738154827793),(141,35736879530001),(144,29139809861637),(149,9335043348743948935188),(150,122060220809414),(151,66498890031566697129222185),(152,118211594469471),(159,2150185501824502583400235148558340),(160,454917441991213061),(161,450407795855368232),(162,10773348927599370608644),(167,2150190453584585897409895756611588),(168,463926292795170823),(169,567512383431032864),(170,10847144905045612494854),(173,572010484829118496),(178,6308945939),(181,314468809722737119636530470920),(182,7084364967106554347584),(183,46731995906065),(184,68727664902209),(188,1806001728584532012),(192,12483674284),(194,292763115857379348),(201,35737148137504),(202,110621398517228527652814911),(203,140204712902837),(204,1351821),(205,9335065930523156611253),(213,69827377356839),(216,1071986467646464175),(217,1842008535035191302),(219,68726255132717),(222,563000535318634528),(228,1139534413736378513),(229,53331481591825),(231,1148557008099434560),(235,140204713033900),(239,2474696632678618259810439525351428),(241,1098981675722277045),(242,91811972677640),(248,563000534983155748),(252,846777897163456660),(253,572025876515348512),(254,9002857885867424759941),(256,2576128489248662484062457617760260),(257,1139516820946329760),(260,17114325164),(262,981901280825409620),(271,15053034108739421585474),(272,123709958095061),(273,16912310369),(281,140202632290476),(285,8043730788922128744582),(288,270245116848013317),(291,33551602663459632861003820),(292,106115557138606),(293,123152550854709),(294,139100905971886),(305,10847149439983603220486),(307,869295895099048102),(308,1148524020201070752),(312,60480052568134),(313,139104060407996),(316,68723436593188),(318,1013431976714739917),(319,887268506998317097),(324,18279035132505849540092631231546671108),(329,869298094323663008),(331,3689691127350883926025),(333,1098996520874180756),(334,1747442840008957956),(335,80273342496835),(336,32040223973969267557703684),(338,14942254549158349291524),(339,1071978770998018193),(340,108311694327940),(341,109411205955716),(342,116008275722372),(343,227),(348,1459212463857246212),(349,972895731307823254),(355,1468220762757849094),(356,1468229558850871302),(357,6612337908430164117279736797970438),(360,8191327264457945694343),(361,117661570228358),(364,1139531666433941652),(367,1013430876867526816),(369,104465551245351),(372,1004420927289540672),(374,15053020595190753755202),(376,112709740839044),(377,113809252466820),(378,120406322233476),(379,486444288650321940),(382,53332622811168),(384,981902929958592644),(389,139101979844796),(390,454892702778335252),(399,38387453479846891496267846),(401,1139548159443738805),(402,11879637126),(403,1139531658782220329),(404,972895731106570390),(406,123705863176232),(412,123709823844559),(414,29140078370836),(415,9372008953319546814638),(417,139102986346670),(437,12953493654),(438,5435873958800129803247055141994500),(439,120897083408414749952999442),(445,990910679573102740),(456,968389931717558406),(470,441403896880578610),(472,52232909922324),(473,56631627382820),(474,269902968788186869195566759980),(479,119687567288493311217205314),(482,8191165085937522180148),(485,4362240008),(488,105561505751093),(494,972895730300788883),(515,56631627227183),(534,1098979476296089748),(541,53329065574417),(549,123709488226454),(550,12953493664),(551,46731995906053),(552,4501460462632102674469),(557,563017029805285453),(561,106115624304785),(568,1842020080779714564),(569,139104060407869),(570,73752444949314404689027219),(576,1639370194458083372),(577,1639378441399271468),(584,1648386740299874350),(587,38387305919405099762327593),(613,1139531664957309109),(618,140204511576236),(620,139101174472878),(623,68726724984883),(630,46733271195701),(631,1013432525396541492),(633,262463237744553761983627837444),(639,391858250309730311),(644,631416522428858306711823810598),(645,1751936540138848260),(646,6510256210),(647,1769950938648330244),(648,1787965337157812228),(649,414377898519330836),(650,1751958533056086060),(651,1823994134176776196),(652,3318039),(653,1842008532686258180),(654,130300651741276),(656,3318025),(657,9408852910117267865652),(658,53332488609824),(660,3318029),(661,571992889958408224),(662,3318031),(663,3186967),(665,122408425186410819356295234),(666,9335178522162772082772),(667,65289927250907729248911380),(668,119688342092277903713206338),(669,3318043),(671,3252517),(672,3350821),(673,139102986444981),(675,3252519),(676,4362256404),(678,1769972931565568044),(679,1787960941393371154),(680,1783483730447679532),(681,140202833838225),(682,1819512527466643500),(683,1842030525603495980),(684,4575283464424686755886),(686,59380540940324),(687,3350833),(688,68725987065921),(689,14352044320389790793794),(690,14499618272979467206722),(694,118211795656837),(696,121502545084448),(697,69825297129531),(698,3318085),(700,1148557009576632508),(702,3252551),(703,3318087),(705,14942340130748496445506),(707,14610298737421724516418),(708,572025879535558743),(709,3219821),(710,1144034165945630846),(711,1004420928631717972),(712,563003286044188704),(714,3318097),(715,262473817100029646078455365636),(716,563003284902903825),(717,80273342496875),(718,119860593524776),(719,12950091770787864870978),(720,80273342496868),(721,954843394345042004),(723,864771401797632064),(726,1134987379439861884),(729,1143994578694602878),(732,963850593599782998),(733,80273342496870),(734,1008886589873487968),(735,1342316552),(739,12953534641),(745,8389402718),(748,122606351818844),(750,1013430876934627488),(751,572010485164728385),(752,810728206269186100),(753,123709823819936),(755,140200686092433),(756,68726255427661),(757,123709958094993),(758,6510329941),(759,463926291520200745),(760,222655533981702),(761,56627600588807),(765,454900949786730537),(772,106115624247470),(777,1013430876732915857),(784,53330676531248),(788,2150098844208105591415721020260358),(795,1135026966690889852),(801,2048766033420227578026672261546020),(803,1013431976714764495),(807,5839044627),(809,123709958095008),(810,69825498669118),(812,563009333827960868),(814,32039670540121858879045636),(827,572024229798355023),(833,14905541226988472623148),(837,1013428677844287686),(844,1139534415213011140),(846,8302025743299115614368),(848,140200686035094),(849,69827377741886),(850,15101075637),(851,67627347927078),(852,981897982156111924),(853,314470321470415540720478142508),(854,3099395315890183536646),(855,8389042226),(856,1134995625105686592),(858,311992929939422362203222278210),(859,123709958095064),(862,140204511576257),(863,17114579116),(865,1013428677844287638),(870,122060287959175),(871,990910679573176468),(872,139104663273524),(873,262470492037476332793191841836),(875,6510256196),(876,105007722922016),(878,118761685926023),(879,1139534415213011077),(881,69827377872990),(882,9335052421375286984858),(883,9335065933273479381197),(884,382843355748802580),(885,53332018733109),(886,454896551270359060),(887,69827377725500),(888,7822068051783042080809),(889,68725651243059),(890,14905446628856040955950),(892,140204713033950),(893,35738154803217),(894,140204712902846),(895,262474421489161483201370275844),(896,869299194305118386),(897,69826371084375),(899,1008905279020638229),(900,454892702644117542),(901,54431530385428),(903,563003285440045109),(904,2576128491667288936085707345477676),(905,69827377856604),(906,262463237818372264576912883718),(907,14429986997),(908,103912238432348),(909,53329065590801),(910,38387896237737305700835372),(911,10805764116),(912,563017029805252677),(913,3173137230899041058820),(914,105011884277870),(915,32038858743756181790359570),(916,68725651431484),(917,382843355278901268),(919,5704515592),(921,53332622876704),(922,6510329948),(923,342311508388257798),(924,3099395315889445421062),(925,14831755346),(926,117653515968549),(928,140204713033918),(930,68723839320096),(932,563000534983155732),(933,123155436830816),(934,1008926177124515936),(936,8389304373),(938,563017030140862524),(939,999917878962200726),(941,1013431975908450337),(942,56631426015279),(943,122060287959187),(944,9002984003701568995476),(945,4362567728),(946,8389140528),(948,140204712829133),(949,8389320789),(951,936844940499099784),(952,69825632911422),(954,9003024536098215329940),(955,3726656680787848798228),(956,118761685827731),(957,869298644079460476),(958,140204511600830),(959,1463728156904374316),(960,69826371149918),(961,73752592523232903128834084),(963,53332018855968),(964,1013430876934611104),(965,1139534415280054432),(966,69825498636373),(967,1013428677844271264),(968,1013428677844263072),(969,572024227247915055),(970,972894630654935133),(971,1148524020201046182),(972,1013431976379195542),(973,55531914371117),(974,9408852906269715513494),(975,4026966052),(976,60480052568102),(977,9408852906269715611798),(978,56631627399206),(979,2150190453584401461496005454520324),(980,73751264213560905404940420),(982,869299194305134752),(983,436899746557763616),(984,69827377872958),(985,140202632265900),(986,138545310736445),(988,572010485097603104),(989,140204712845502),(990,1098984424568430756),(991,121502545199136),(992,17114833118),(993,562985690770808864),(994,8389304402),(995,47830903455763),(997,140204712845505),(998,76170185763930494244798588),(999,3800484178484821090336),(1000,55528558764037),(1001,463924644199129120),(1002,1468220762757849127),(1003,17114808545),(1004,69827377856572),(1005,4021840609817492029444),(1006,56631426162767),(1007,1148524020469465248),(1008,50583239319571),(1009,454896551270432809),(1010,116004651442196),(1011,8389402704),(1012,563003285440167968),(1013,16912310332),(1014,8389484636),(1015,55531511914501),(1016,10804707348),(1017,563017030878896181),(1018,1747456585514975276),(1019,68725651284027),(1020,8389361723),(1021,69827176046639),(1022,53332622876737),(1023,123709555335328),(1024,572013783364001814),(1025,9335065932723052249140),(1026,123709958054048),(1027,5704802357),(1028,35737684967444),(1030,37480722203628425615786028),(1031,9297974255951700541564),(1032,69827377520690),(1034,9003002018649834406021),(1035,6509740052),(1036,32039854998555396720312336),(1037,3557031958),(1038,68726724984891),(1039,3689691126247949647876),(1040,1098984424568430740),(1041,122060220833942),(1042,6509994006),(1043,140202632265903),(1044,123709958095063),(1045,1013431976714305681),(1046,69825498636355),(1048,3136216737647807332357),(1049,454917444138770437),(1050,140202833731774),(1051,14899929301),(1052,55529833930793),(1053,1135025313731870844),(1056,53332622876689),(1057,139101174407316),(1058,47831507435527),(1060,968379481457655872),(1062,14227628085),(1063,123153825849411),(1064,59380540940356),(1065,454899300049428500),(1066,1148541614534819985),(1067,17114833121),(1068,139102651064525),(1069,8389140542),(1070,140202833797280),(1071,22542136016913),(1072,1013428677374501024),(1074,562985691106394148),(1075,999919528296767638),(1076,722987208486467894123423760388),(1078,140204712927439),(1079,13503584172140067668006),(1080,572025877991931983),(1084,2751627281),(1085,1013432525530955909),(1088,29139474219027),(1089,2576168108166656024956687278940204),(1091,47831507533831),(1093,140204712845493),(1096,8117540287062857785477),(1097,19647258416739891621822473),(1099,12885229601),(1100,9335065932723455115348),(1102,307039658735623721469522329636),(1103,1819512527936528430),(1105,104466155356310),(1106,32989308690452),(1109,122106193731489567527477280),(1110,9335047913926496256052),(1113,54432134520902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755311,get4 s2755311 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755311 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54c08f8425039d 0x54e33a869b0446 0x117a0bac3a10d01 0x1e74160846d08d6) (w 0x54c06b868102ea 0x54e348869b0cea 0x5d6236846b08c1 0x1e620bbc725041d)) (q (w 0x5340bb419d81ae 0x11ac237869102ea 0x1a220bac0d703c2 0x181c30f846905ee) (w 0x54c0ba861f0156 0xf9421f41758cea 0xc5c4594177881a 0xf9c35b41cf8fba))) (q (q (w 0x18ac000862c8447 0x88c1d1865e844b 0x43c41585ca846b 0xf9c3294253821a) (w 0x8dc449814284ab 0x954093862b00e6 0x94c07188570cda 0x199c31e86150156)) (q (w 0x1ce1f382350002 0x4942e5805d0bf9 0x5ac2fe41438002 0x89c0a188570cda) (w 0x13ac000863d0cce 0x133c1f384d701ee 0x1cc19182250ca6 0xe8411a84cf07ce)))) (q (q (q (w 0xfc07140738446 0x10241d0822281ef 0x185400386168287 0x89620586bc82d7) (w 0x8d6055812b0ce1 0x133c1f383230c2e 0x1ce206807284a7 0x94e0a182530bfd)) (q (w 0x94e129800700e5 0x6e43e887a70e11 0x199413682270532 0x2ac0fb81f5067a) (w 0x17f4333863d0276 0x84410142558002 0x9d6000861484af 0x198a13dc3ed0bc5))) (q (q (w 0x95c13a827b04aa 0x1d7c05f4255824e 0x66c1f684390cbe 0x95410882570996) (w 0x66e1668392817f 0x8d630b82350bfd 0x1b7418087790551 0xe7434c86df10b2)) (q (w 0xfb411a825306be 0x95e1938662846b 0xae4402810d01e5 0x2ac01585a90aea) (w 0xc342538459060a 0x103c055813b05ee 0x198c30a82571132 0x135c11a865f0bfa))))) (q (q (q (q (w 0x191a015c255017e 0x210c30b40bf881e 0x8d6003809f0166 0x80c2e6810d10bd) (w 0x8d42ff82110392 0x144a0e4c02b000e 0x185c39e82350786 0x4ac01580070392)) (q (w 0x185c11a85ff0ce2 0x72601580070392 0x66e20783a10335 0x7a101c0ad10f1) (w 0xf0c3f2401f90be 0x66e1d080bf0336 0x7e0cd801f0b39 0x217c2e7812b0b85))) (q (q (w 0x7c1f78543065a 0xa140868129015a 0x7e01581c904a6 0x1a2a015c3a10f21) (w 0x7400c8301055a 0x7c3c5802b0036 0x7e0e483a104a6 0x3f607e80070419)) (q (w 0x20120cdc4090445 0x112a0e4c413024e 0xaa2015c02b0e3e 0x1f0a106c0d901a2) (w 0x104437e4223837e 0x38c01f8596846b 0x1972129c7ef01ba 0xdd41b8803f0052)))) (q (q (q (w 0x119212ac0dd01c6 0x12407080410086 0xd9c0f4809c8087 0x276003862c8093) (w 0x7da12bc1e70b8d 0x4ec13ac0ab048a 0x1c000866084f7 0x185c000816a8507)) (q (w 0x15740c481628547 0x167c2024137826e 0xb9e01687a685cb 0xdc2175c31b0da5) (w 0x29e05382fb86ae 0xdc2191c3eb0f11 0xc6c3c043338e52 0x14cc341433588c2))) (q (q (w 0x11843ea845e86a7 0xd862bb82b886bb 0xb7a1b3c3e50881 0x2c428b42df8696) (w 0x12fc1bc4383814a 0x1a840268796870f 0x143a1c7c1e10422 0x1d743e743b78146)) (q (w 0x1bcc3f143c18892 0xfc61e086d287d3 0x1ffa202c3b30d29 0xec4484427824e) (w 0xfac1f280188853 0x9140f8442f8852 0x114e1c2800e8873 0x18341c2800f0295)))))) (q (q (q (q (q (w 0x12ec21c869e88ab 0x4cc214837f0786 0xe7c01b803b06be 0x183422a84530c4a) (w 0x103c1ca40378cda 0x10a61ce835f085e 0x16342d9840f05a1 0xdfc1f583e50172)) (q (w 0x10a40a584bf070e 0x10120a5c39d06be 0x52c158868f0266 0x19b406b80370d0e) (w 0x52e1fa85d2806f 0x20604081030109 0x11d2081c4050d1d 0x62414842b1897e))) (q (q (w 0x28439c42d1831e 0x434226440581ba 0x15740a8847b080a 0x31409986950206) (w 0x19b4000869f0c1a 0x40e34780370cf6 0x434f813304e9 0x40c202c6250cf6)) (q (w 0x1012081c0370cda 0xdc336810306d6 0xac61b182b08207 0x1a7a10fc557043d) (w 0x1540e24405847e 0x153428b855b0192 0xa4414681a50aaa 0x6a410d877e80ab)))) (q (q (q (w 0x58c14587d10572 0x14540ee850a8193 0xf2a0e2c2b90ade 0x1a6c0e2805b005a) (w 0xdc33d84ff0cb6 0x12a4081863b0266 0x116434d80c90376 0x4cc081863b094e)) (q (w 0x11f423d860d047e 0x19ec33680010d3e 0xb6081863b006e 0x1a3a02dc111051d) (w 0x1a7c2518171005a 0xdc33d866d0002 0x1012016c1030c76 0x19ec081863b0002))) (q (q (w 0x18ec3b1866d006e 0x1e0c27f40c98206 0x5c62c5850f0902 0x214224805302a9) (w 0x12043c181990956 0x5c42a285f10b52 0x149c1b68133013e 0x28404a41558a22)) (q (w 0x221c0aa80c706b6 0xf6c3438125069e 0x207410e83c3060e 0x175c02387f7098e) (w 0x18340e181bf01e6 0x6e425f865b0d36 0x8fc088828d034a 0x1a7c09988650c4a))))) (q (q (q (q (w 0x18ec01680c90002 0x19b401b867b0206 0xde0f185c6805b 0x219a04ac23f0229) (w 0x2e41be40c98812 0x10da081c4bf06c6 0x6208ac3d301f2 0xe5c0aac301059a)) (q (w 0xd7c42c8823083a 0x3442f0417181ae 0x4a40b785c281a3 0x95c14a416f821a) (w 0x1de1ed80768333 0x185a0dfc71908c5 0x7163128007084a 0xc5c0eec0ad04a9))) (q (q (w 0xa6408685910fd2 0x187c1e984e1044e 0x18640b7880483c7 0x124c35482f903c6) (w 0xf1428384c109a6 0xa1413781c50d7a 0x5be31280070c2e 0x5bc0e881c50465)) (q (w 0x994451416f8c4a 0x14cc1988430838b 0x12042d285a90ac6 0x10dc089861883c7) (w 0x186421583c3065e 0x36e06d860e843b 0x1fa210ec3490439 0x44412a4257823e)))) (q (q (q (w 0x17d2132c61f015a 0x200c2f585c30236 0x104c05682650626 0xad439142658546) (w 0x99401f83750fc2 0x184408880dd01c6 0x99605682a3070a 0x996132801f0c1d)) (q (w 0xad620e84230d51 0x50e15181430c31 0x2052180c34b10a9 0x200c21e432f915a) (w 0xa8c30c83490742 0xe601c86e48663 0xb3419881170395 0xe40aa41cb8546))) (q (q (w 0x1b441af885906f2 0xe615182cf0c2a 0x5e01c8369002d 0xd2e30a83d503b9) (w 0xcc430f801705b2 0x185200bc2a3059a 0x187c1e188ad03ba 0x5c1cf834a83bb)) (q (w 0x45c30f81cb03ba 0x122c16683f50662 0x189200bc2a30c3a 0xfd424480170df2) (w 0x1874160861b04e2 0xe7c01c82d8802f 0x1ccc21986150786 0xa8c1668331022e))))))) (q (q (q (q (q (q (w 0x186442086148073 0xe415a841310b2 0x5e2e182a3002e 0x55401cc0d710cd) (w 0x127424282db022f 0x122400b834d03aa 0x1874160861b04e2 0x121408b41cb8546)) (q (w 0x79c04641178546 0x7340e9818104ee 0x47c40c878683a7 0xe7c1d386150566) (w 0x121408b885102aa 0x1ec30f861108f2 0x72c307848b002e 0x9c424486f90c4a))) (q (q (w 0xb0430d82cd0662 0xa8a08bc2a30c3a 0x1ee440c40398072 0x2141e1810d086e) (w 0x216403486150622 0x178401c815505f2 0xb6c16e82d70ebe 0x187c30881d3022e)) (q (w 0x5c1a6807b059e 0x122c2248465029a 0x9c424486f90c4a 0xb0430d82cd0662) (w 0x74a01cc2a30c3a 0xa8c16781cd02b2 0x121415a4069802e 0xb041388489093a)))) (q (q (q (w 0xd3430d82a30c3a 0x5e0348039002e 0x186417784130661 0xf0c13240398546) (w 0x2fc30c83ed0c2a 0xe840a180390d52 0x197201cc2a30c32 0x1f4c13887a10096)) (q (w 0x15c4060850d0fde 0x187c1e188ad0c2a 0x112437c84890072 0xa34239861b0c3a) (w 0x135430784870232 0xe437e82590f96 0x109431284cd0546 0x342025c2a30c4a))) (q (q (w 0x1074034c3990d9a 0x2162f6803880f7 0x1854368835f065d 0x1852042c2a3010a) (w 0x1ec35488590bda 0xe400b82a3010a 0x216089803880f7 0x1ec1cf86150e66)) (q (w 0x4c203dc0390546 0xa8c00b807b06ca 0x3461ea82528183 0x1aa442c8615015a) (w 0x1ec1ff80850182 0x186c151861f0096 0x44c068404b8072 0xa8a03dc61f015a))))) (q (q (q (q (w 0x1a2042c0170262 0x1ec30a839f0062 0x170c08e84330786 0xc4c00b861b054e) (w 0xe4151804b0676 0x159408982fc802f 0x127c264835d0af6 0x5c24484f90c3a)) (q (w 0xc4c1c2861f0c22 0xa8c02580cf0c4a 0xa8c21180850072 0x1ec30d40178096) (w 0xa8c1af86150626 0x5e00b804b0072 0xe624984210df1 0x1102025c19509f9))) (q (q (w 0x20a034c445043a 0xfac354407b87ea 0xee403d8619081e 0x1ec36782b480f7) (w 0x20e06b839480f7 0x20a03dc07b06be 0x1864089843307ea 0x20e1af83c307d6)) (q (w 0x18641af814b0729 0x30600b8622810b 0x2161af86c3010a 0x1fc404183470d39) (w 0x1ec04280c5013e 0x20c40b86188107 0x1ec04f8085018a 0x37406287568107)))) (q (q (q (w 0xad403d809f0226 0x103c354407b8106 0x1864041819d0812 0x61c147407b80f6) (w 0x1ee1cf807a8107 0xfc2042c5d30c45 0x96428240cf836e 0x101c02184f281a3)) (q (w 0x2bc1db41178892 0x50e18a81ce8263 0xae20c3c0ab0c2d 0xc0c40f41958052) (w 0x18f20dbc37306e2 0x18aa0e5c6570002 0x6ec02341cd847e 0x17f400385fe839f))) (q (q (w 0xf941f5859c83a7 0x2560e1809483bb 0x138c0d282ff0da5 0x6f43fb8291051a) (w 0x79e05585be8387 0x87607988870a21 0x6b635181ad0dc5 0x672085c3ed0215)) (q (w 0xfac13e419d8826 0x896269822484cb 0x91a13bc12505bd 0x28c440424788d6) (w 0x70e3f681c284fb 0x1bea0f3c05d03cd 0x106435f42a7847a 0x19f42f7867e856b)))))) (q (q (q (q (q (w 0x13141d484e0859f 0xb6e003866285af 0x18aa133c21104cd 0x4332409d813a) (w 0xc5c37142dd800e 0x42fe42df8632 0x10341b342ff8c16 0x13e0278390862b)) (q (w 0xc66269841f0a09 0x38a197c77b0f79 0x70a078c0dd01e2 0xf6c3114331847e) (w 0xc8c277434b802e 0x5ac09383a300d2 0x1e6c3ec434d8392 0xff40d6434f88fa))) (q (q (w 0xd96212883686c7 0x1a6191852300d1 0x65214ec5630539 0x1ce435680f10aee) (w 0xb443ec4367910e 0xde642d860e86db 0x1c4a0b7c4f102dd 0x19dc08a81bd076a)) (q (w 0x130c08f83d30f72 0x112402181de837b 0xd5430d861d0c22 0x1ad405880a5098a) (w 0x45418b87f704aa 0x47c2c8825707a6 0x188c00386110c3e 0x189421282810dfa)))) (q (q (q (w 0x1e8a052c36902d6 0x18643be84b30742 0x35c3128281014a 0xe52052c36902d6) (w 0x18641b4816b0742 0x12dc109804e83bf 0xe62027c36902d6 0x104c0ef804f0742)) (q (w 0x5ac06b82850c32 0x19dc067404f86d2 0x130c0de85e903f6 0x33e060811f0f72) (w 0x13c308861f0c42 0x33a0b5c0a50c3a 0x13c30e86110c3e 0x8f41a940cf814a))) (q (q (w 0x33c14880c10b22 0x47c05286110c3e 0x302052c16b009e 0x13c08f80a5022a) (w 0x6243888882809f 0xde43b2825b04ba 0x130c14286110c3e 0x1bbc3ec83cf07c6)) (q (w 0x188c30b861d047e 0x13c30a807b0546 0x184419880da814b 0xa1400b8623023e) (w 0xd9430b83f707f6 0x186402786150c4a 0x30630c80a50696 0x47c060834b0865))))) (q (q (q (q (w 0x70c21b40c18c32 0x36e1ed823f019f 0xa32034c10d00d1 0x138403484c101a2) (w 0xe8c11083c3047e 0x67430a40698c46 0x1852068c0c1009e 0x294312804f00d2)) (q (w 0x106406882a30182 0x13e06080a50c4a 0x1a61eb845b0861 0x22428883bf0e45) (w 0x1c6c21d84490086 0x10cc2fa861b01e6 0x5c311859907b6 0x43430e86110c3e))) (q (q (w 0x13c30781230b86 0x130438c87de8113 0x189411986bd03a2 0x13c30783f507fa) (w 0xd2c00b86230112 0x212044c34b0e6a 0x10c32e4085802e 0xd7435582190956)) (q (w 0x78c2be84490fde 0x13840c788190a72 0xfe41ff84c30e26 0x2963f480f907a6) (w 0x294312816f0be9 0x1ec30a80850226 0x184430f80890c2e 0x188c027860f0c3a)))) (q (q (q (w 0xd343074017802e 0x5e00b8619009e 0xda027c11901b5 0x5a01bc251097a) (w 0xc0c390407b84a2 0xf840568332810b 0x1ac421d85d48113 0x5240c882930246)) (q (w 0x27c197860b050a 0x78425f81fd1042 0x99a052c2110492 0x48c01a40c183c2) (w 0x1d2068c0cd006b 0x175403e81230746 0x16b4066860b00ba 0x1d6029826b0422))) (q (q (w 0x17403a80350ba9 0x182c09981e500a6 0xd60d781b502ae 0x1a8203ac0b90f99) (w 0x6bc0da803501a2 0x79402e85d500a6 0x55c03a81ff0266 0x182c10884bf03c2)) (q (w 0xe14052817b0182 0xec3ba8684806b 0x20ec03a81ff001e 0x19e40f084bf01b2) (w 0x1441ce86848077 0x82c2168075001e 0xd433c835f0076 0x182c25f821103c2)))))))) (q (q (q (q (q (q (q (w 0x115c1828366806b 0x416d403b88b2 0x19e4003866a80a3 0x296226801680eb) (w 0xdea05cc3050fb5 0x3061e184db04fe 0x10da066c3eb0d9d 0x149412940d1862e)) (q (w 0x9141ed86f281b3 0xe7c0b840f98d5e 0x142c18387f4822b 0x3ac19e87d90276) (w 0x2ac1228275108a 0x84400b40eb802e 0x55e20886be8293 0xbda0b5c1990e01))) (q (q (w 0x5be306868f0156 0x172a0b8c0ab002d 0x914376405d80ba 0x5c400385fd0cc6) (w 0x1d4432f418f83d6 0x72403a818f0323 0x1a9400b418f803e 0xfac005418f831e)) (q (w 0x20d400c418f831e 0xc20ccc26f044a 0xd2400c83e505a6 0xe8c21383a3002a) (w 0x11143ff887a8063 0x2cc28941af824e 0x6be1a481ae836b 0x6f633d80070cd9)))) (q (q (q (w 0x5c35781db01d5 0x64400385fd01d7 0x34093844d002e 0xc403a81af037a) (w 0x840e4818f0332 0x4e4075400d803e 0x1c31e85fd04ea 0x6f400f80750322)) (q (w 0xc6093844d002e 0x3f2075c3e10a39 0xc41378225106a 0xb8418080648063) (w 0x7415481918556 0x9bc11288350036 0x9b40df41998692 0x19409486130786))) (q (q (w 0x130c15482ab05c2 0x6c31b858d003a 0xe8c0cc8349003e 0x49c1d187fe80cb) (w 0x2a032c03100ca 0x34018806507ca 0xe8c066400d8392 0x19607780168063)) (q (w 0x5a006c18f0019 0x15a412f40cd8e2e 0x6360c681f68253 0x1a820c7c2430fb2) (w 0x3be13480ef0202 0x3c03f41998422 0x13c400b873507fa 0xd403a41af87b6))))) (q (q (q (q (w 0x5c0d78717006b 0x6fe38b866e835f 0x138415f80bb0f29 0x130c113876b0cc2) (w 0x12fc00386608387 0x8440e181fc83bf 0x19820e1c1df03c2 0x70c2de876b00fa)) (q (w 0x25c3d4407d8422 0x99c02682110b7a 0xa7422c409783c2 0xf8c1e784491002) (w 0x19f437781330cfe 0x7f405d822703fe 0xe941b480970042 0x8441c281df00fa))) (q (q (w 0x13406286810c8a 0x860df81e104ce 0xcc33080eb033d 0x51c0fe81f9097e) (w 0x840e8824f0e96 0xdac00b81e10422 0x5c00681af0d0a 0xce19282948043)) (q (w 0x13610880ef0d0d 0x16bc2b2847f0a99 0x1184232831d0922 0x13843fc849f098a) (w 0x1a7c34a83db09c6 0x6840cc869b0cb6 0x89c026814d0492 0x1f60f0824f04ce)))) (q (q (q (w 0x19b401684bf0f79 0x1c007860c805b 0x3403e804d005a 0xe3c0198796805b) (w 0x8403e802d04de 0x5c0f08211001a 0x8412880fe8043 0xe6a010c0170422)) (q (w 0x1c1c289402d82aa 0x4ec0da404d83d6 0x13942e3849c80fb 0xe4c25c832b09a2) (w 0xcec19482cd040a 0xd7c1cf809b0216 0xf0c09540978976 0x25c3308707009a))) (q (q (w 0x7ac300867d0276 0x25e16e8672809b 0x1cda05dc2830cdd 0x17cc2ae843b060a) (w 0x19c439e85cd0bde 0x9f401d40eb8bfe 0x172c224813b023a 0x1c02882ff0396)) (q (w 0x25c05d80eb0002 0x32c06f403b89ae 0xae40ca8003015e 0x16942d4852f0aea) (w 0xc14076879b0906 0x4ec2f785f30aba 0x37e2fe86630892 0x4ec09583c30369)))))) (q (q (q (q (q (w 0x3ae059843b0b9e 0x170408e83d501b1 0x37c05980eb0c06 0x209206fc17509ae) (w 0xdc401783570e46 0xc441e1851306ea 0x201c1a284850616 0x108c257802c81df)) (q (w 0x3bc1f9801b0136 0x56400a803d00da 0x5f403c81c501d2 0xb608a80d7070a) (w 0x67c00a830f00dd 0x144c107813302b2 0x9cc27483c30962 0xb42e38181090e))) (q (q (w 0xcfa00ac0d708c6 0xfcc27282ef068a 0x1344267809b0b8e 0x2b400a402d895a) (w 0x118c01d816b009a 0x37c3324015855e 0x13408a802d002a 0x118c01d838502d6)) (q (w 0x9b41578021001a 0x19c40c382f6802b 0x1982016c1eb0bfe 0xf6300867d00fa) (w 0x180a026c0eb00b9 0x38c02685fd01b2 0x4540b8803d009b 0x48c01d838502ea)))) (q (q (q (w 0x840f5800d0786 0x540bf87ad021a 0x5c4026403b84da 0x5d40168463022a) (w 0x4340f5843307fa 0xec139847902de 0x9b400a817f0f5a 0x1f4c14e403d8042)) (q (w 0xf541ec83c9005e 0x180c2ae844910a2 0xbe30385f90c0a 0x1b740aa83dd0b41) (w 0x133c1cf82d9102a 0x14d433184ad0966 0xc9c028802d07aa 0x434010803d005e))) (q (q (w 0x9b400a817f0f5a 0xec139848508f2 0x11e4010800d0496 0x1c5200ac03b04e6) (w 0x2ac40d80e3007e 0x1a2433e86030226 0x4ec3cf402d8c92 0x10c0a0813e805f)) (q (w 0x181422481130156 0xee01786070bf2 0xb401d802f0c01 0xb626c81a1044e) (w 0xb2017c0510ce1 0x560108015001a 0x652016c1e70b99 0xee2ae83b3060a))))) (q (q (q (q (w 0x13b201ec54d0251 0x1bd4455404d8452 0x302028c5170a56 0x4ec32c82f7013e) (w 0x4bc1e183e880bb 0x3e007801680db 0x3a037c23900d9 0xb5c06d40798e1e)) (q (w 0x26e11f860a80fb 0x8fc31640c18bee 0x36e20e874c81b3 0x154a06fc4130ce1) (w 0x222c00b40e98786 0xc8c3ff859c81d7 0x3be142832d062a 0x1f2c2ff800103a5))) (q (q (w 0x3fc1ed860a81ff 0x182c07c80648217 0x44c21980ff07ea 0x12cc1bf40ff8216) (w 0x3fc306410b895a 0x111c20a81dc81ff 0x17fa08ec3a3088a 0x4742fe800710ba)) (q (w 0x3fc300832d0692 0x3ba07fc2850c1a 0x17fc00385fd0746 0x1ebc12a411d8392) (w 0x181c05686d707aa 0x4a607c86008247 0x182a08ec021023a 0x3fc278811d002a)))) (q (q (q (w 0x1fe03f8016823b 0x302097c36d0d05 0xd1c373413389ae 0x12540d88502827f) (w 0x51e11c87488283 0x199a0acc2810631 0x6120b5c6970002 0x2f20b7c1110156)) (q (w 0x12f400b40bd83d6 0x5f60f0801682e3 0x5a0bfc1eb0425 0x93400b41878d42) (w 0x65e0cb8016832b 0x5a07ac0f5002d 0x182400b41998ada 0x6864078016833f))) (q (q (w 0x5a0b6c16d002d 0x40c00b41af8686 0x6c61c380168207 0x5a0dfc2b1002d) (w 0xd400b41c3871e 0x41e0838016806b 0x1caa00bc037002d 0x7da014c029004e)) (q (w 0xb9201bc0b71062 0x2843e341c58762 0x74e20c822083a3 0x2541e182770b95) (w 0xecc33141df8dde 0x134c20d850083c3 0x18e4006868483c7 0x16ac122848283cb))))))) (q (q (q (q (q (q (w 0x1c2404380410a36 0x1e6c0ed864102d2 0x129c22c830503ee 0x17fc17b813b061a) (w 0x11602286d28083 0x5a626c80f90cf1 0x2ac071815f0081 0xa6408686710f42)) (q (w 0x1224339819f02d2 0x67a020c5ff04de 0x1d0433c826f01f2 0x67a020c26f0082) (w 0x9bc02081d5005a 0x19ba016c5ff0cde 0x3401688270296 0x12540eb867904de))) (q (q (w 0x18b4006802d02f6 0x10cc1fd807c805b 0x1062ff86010182 0x1f610e80a101e1) (w 0x3c60ae87a703e9 0x4642fc80410c15 0x182c1ed86010bee 0x6243b240418856)) (q (w 0x1f6418385f91106 0xbfa0a5c4c309c2 0x5ee42d8169800e 0x8c27083af0295) (w 0x130c26b809b0222 0x4c341851702d2 0x181c27b81650c06 0xb140b484c30bf2)))) (q (q (q (w 0xb4410f417b82f6 0x26c08884e10fb2 0x130c26b85f90c0e 0x100c04dc25b04ba) (w 0x52a0cfc1690dc6 0x5ec1c483590266 0x5a4142819f09ee 0xa32099c16910b6)) (q (w 0x494430412f825e 0x26c38e414b8682 0x26e0b484c30266 0x96404d88350c19) (w 0x4742fb885b054e 0x6742ff81690626 0x8a04dc14b0b82 0x7040fd805501ce))) (q (q (w 0x74409782910a76 0xe9c0bb81250b82 0x3040b485f90c0e 0x17dc0ce85ff0002) (w 0x7cc0d8402381de 0x160c43884a906a2 0x130c270812f079e 0xbe401882bd013e)) (q (w 0x17e430380230b3a 0x30404d81dd02d2 0x17dc0ce85ff0002 0x225a011c34901de) (w 0x1832011c02301de 0x26c0ee802303a6 0x1dc0b440238746 0x102018c0230c02))))) (q (q (q (q (w 0x41c2803101fe 0x4a2018c0230c02 0x7ec02240418046 0xa441eb83c70312) (w 0x1bbc3f9811f0f26 0x174a022c4c30472 0x180407f84f100fe 0x1582020c0410046)) (q (w 0x131421b804f062e 0x1561ed804f89c2 0x1042fb811f0182 0x135c01186010bf2) (w 0x8c08a860a8047 0x2292011c0310bfe 0x4742fb40318452 0x17f406080888083))) (q (q (w 0xa3203fc60b0046 0x68c35340838106 0xf54068409b8ff6 0x30601185fd0246) (w 0x34601180070bf9 0x17f408f80c10e65 0x104c37340c18046 0x112c03f819b0b3a)) (q (w 0x2b408880dd018a 0x17fc1d080230bfa 0x4742fb834901a2 0x8c06086008047) (w 0x146c1b040238082 0x14609080508083 0xb7c2458403063d 0x1462f9805080ff)))) (q (q (q (w 0xe065800300bd 0x36a060c02d0cf5 0xc8412340d18846 0x5bc0d2800481b7) (w 0x374148803f051a 0x16055823701c6 0x2142073c5490c71 0x1442077c47b010a)) (q (w 0x4b207fc7d102ca 0x8ec00c811d8556 0xefc03e82ec8247 0x4b605e829a8253) (w 0xf0c21983f50245 0xab415480bd0702 0x44c17882f505e6 0x4be00780228247))) (q (q (w 0x48c2d6801f0b7a 0x16e400f85bd0976 0x16b2091c5ad0002 0xf0c29b41338002) (w 0xaac3b081b1013e 0x16f4156811f0976 0xaa409185a70d32 0xe7c09985b90b5a)) (q (w 0x16e409681330b72 0x16b415484bb0266 0x6d409d8022813f 0xf0c04f85a30b42) (w 0x168409580228247 0x16b404f85a30166 0x1c0e541238246 0x4ce003816a825b)))))) (q (q (q (q (q (w 0xc8a068c41301a1 0x11a4069414b8746 0x26e0d3809a81a7 0x1fa0b4c4c30f25) (w 0x2c4014407f8586 0x10e22480428053 0x3f202ec05d00d9 0x27c17982f5023a)) (q (w 0x342036c2ad05e2 0x168c003806d025e 0x27c17982f501fa 0x1d44036c12305e2) (w 0x2c607c806c813f 0x91437784190b65 0x2f41bd83c300da 0x1af42d940d18552))) (q (q (w 0x42c12283c30dde 0x1b406880bd06f6 0xf0c0a340d18552 0x1b405e837b0156) (w 0xe8c06885a70552 0x3460c7803c817b 0x2c605e80b10b79 0x168a05ec0070b71)) (q (w 0x168a04fc0b1013e 0x169a058c19d0e5e 0x11940af800d0eca 0xb0401185a10892) (w 0xd241d082e10b76 0x2c4029806d0552 0x72408885a68163 0x27c06640b18162)))) (q (q (q (w 0xc5c16b80ce81fb 0xa7c219823f086e 0x169c08f806d07b6 0x3f405880cf8b7a) (w 0x64205ec0bd01fb 0x8406783a30692 0x168c04f82a90b66 0x5941b740bd817a)) (q (w 0x3bc2c1871106b2 0x1554261844900fe 0x7ec00985bb02f2 0x842d381110a56) (w 0x16e404f859b053e 0x1b4261802301fa 0x1a32036c5a1017a 0x1b64046409f8f42))) (q (q (w 0x18e40bf817d0222 0x8dc1208004811b 0x1a5c002c1110156 0xbec28b40bd8cae) (w 0xb541ca40cf8706 0x122c13840ef8736 0x42e209865e81fb 0x16f2020c7d10081)) (q (w 0x12208ec199037e 0xeec1de84b906ee 0xaec15781e902aa 0xaf410680ef0b7a) (w 0x4741af86dd057e 0x2292024c35f0dba 0xc6c1c540ef8462 0x1d74175411d871a))))) (q (q (q (q (w 0x1aac27d82710dc6 0x392091c4c30892 0x4ec33e40e587fa 0x2ac0fb802302ab) (w 0x5ae010822702bf 0x5f40e18033040d 0x57a019c26f0292 0x1a140b58033048a)) (q (w 0x1a1407580ba82bf 0x654184814082d7 0x1334242857909ce 0xb9c429414182e2) (w 0x19f416787e30f42 0x8dc33f86810c8a 0x78c24486bf0306 0x20220b7c0bb0836))) (q (q (w 0x1da433080b502aa 0x2ec01c816f0e9a 0xe6342862f02d6 0xf5428941558046) (w 0x1a34007813b016a 0x76418640b5800e 0x74058416b8ab2 0xfbc1f380190036)) (q (w 0x5be00f862a8163 0x5c61f2840b0885 0x7400d801900d9 0x6e18a84170033) (w 0x5c422284150031 0x761d1814b0692 0x6e191801b0889 0xeb20a0c1410031)))) (q (q (q (w 0x734027414b8756 0x982027c63d07b6 0x21b405840d581aa 0x20d418c801882e3) (w 0x5ee3e5868482f3 0x19c20bfc4f11091 0x215c03a4189800e 0x18ac08c804e8323)) (q (w 0x10c1638262809f 0x8fc04441958892 0x6661e182768113 0xdc406283510f45) (w 0x19aa073c0ad01ce 0xc14406404f809e 0x18f42ae81e105a2 0x68e07c866a833f))) (q (q (w 0x1d520a0c86d0281 0x2e20d8c231098e 0x21c39540b98276 0x1a3205bc139016e) (w 0x6a438481890f76 0x2cc08f8185008e 0x9642788155009a 0x8c142800702ea)) (q (w 0x19bc0758684809b 0x1c011804d001e 0x1c0bf802c809b 0x5ec3e580b481d7) (w 0x1c026802d1092 0x1d44026c02309e2 0x5563b2804c8273 0x5ee03285d90149))))))))) (q (q (q (q (q (q (q (w 0x4e4097c385025d 0x4e4003802c8273 0x57c317413982aa 0x135c0aa813902ff) (w 0x941ba404d809a 0x2341034025810e 0x1224349809f029a 0x10442828507096a)) (q (w 0xa140268259046a 0x1382043c04d0322 0x20a2046c2910eb6 0x16ac24084dd0786) (w 0x59c01381450a82 0x8b402381a902c6 0x8c278808d0472 0x1304043800702ea))) (q (q (w 0x134c00c834705f2 0x96441a84110a0a 0x1e843da4027809a 0x23411680470352) (w 0xd1c26b800702ea 0x134c2448019004e 0x104428285070982 0x964026883509e2)) (q (w 0x3640464027810e 0x5e43eb83470982 0x13400382590832 0x9e0438027050a) (w 0x18c2043c00d0c71 0x1340138139801a 0x1e840198632828b 0x85c06a81a90e12)))) (q (q (q (w 0x5141f084e1044e 0x12240ba802309e2 0x141c04385050982 0xb412c82350822) (w 0x9e0268027000e 0xad2019c4110f65 0x9e02680270306 0x2d4342404d80b6)) (q (w 0x119202dc7bb0046 0x12842528085052e 0x14240f7837106ea 0x53c384816302ce) (w 0xf4c05380b70362 0x1c0ba8023025e 0x16c31786330c4e 0x1d440bd4085809a))) (q (q (w 0x135c042815f07a6 0x18e2042c42500b6 0x9b407540b584de 0x2161408084816f) (w 0x21401686210cdd 0xe2042c007004e 0xa14145823d0c42 0x9e04280270046)) (q (w 0xb405bc0b700b5 0x90c0f840d5800e 0x8c09a80d507a6 0x57c26b805a81d7) (w 0x1c016862f0412 0x58c0c5850880b7 0xba4319816d029a 0x8c278817b01ae))))) (q (q (q (q (w 0x16c06a80eb07a6 0x60c0138007005a 0x21a013c281010a 0x20a202dc4110dfa) (w 0x16a042c41102e2 0x1d4402dc085016a 0xbec2528288810b 0x1f143fc80ad004a)) (q (w 0x5d4313863307c2 0x1224019818300b6 0x1c01684110a0e 0x194013804d0046) (w 0x1340168411010a 0x961408027000e 0x129c0ec82b31139 0x9e09d87e30bf6))) (q (q (w 0x8c01c86eb001d 0xce0448285000e 0x1c0118751001d 0xcc05b84d702fe) (w 0x1ff41fa81968067 0x1c01680750dd6 0xcc016866f00f2 0x1a32019c023000e)) (q (w 0x19c401984110f82 0x8dc0134039800e 0xf0c07340278376 0x9c0cb83a11052) (w 0xe40128023050a 0xcc0c880330822 0x1c02d802c804f 0x224013c0270066)))) (q (q (q (w 0x113c1ab81168073 0xf0c39d86310ff2 0x18cc42e8829021a 0x55c00681830c4e) (w 0x1044013802502ea 0xcc0038039005a 0x1f0402740258046 0x9e0128661050a)) (q (w 0xb601284f10b1e 0x3b40cf81ed0295 0x544224813b0256 0xbf41e181430cc6) (w 0x19ac0118433086a 0xce1fa8119004a 0x125408887bf035d 0x19ac14087410066))) (q (q (w 0x15841fa80250cca 0x197c330802707ea 0x19aa013c02d004a 0xb6013802510ae) (w 0xf0c04685530de1 0x13040bc84e1068e 0x8e420c87d70502 0x940118027005a)) (q (w 0x5042058196805b 0x138407485ca8067 0x1f5c26081cd012a 0xcc3358023050a) (w 0x9e0128027005a 0x179c055843b0b95 0x9c31581a30132 0x61a016c0250046)))))) (q (q (q (q (q (w 0xb403280a50202 0x94013862b0cc2 0xce006862a805b 0x960128027005a) (w 0x9e08c823f00a9 0x342016c3650049 0x2fc00c403981de 0x1542026c13f0336)) (q (w 0x62027c2310486 0x1561d0844b0192 0x100435181ad0079 0xd241d1801a80b7) (w 0xa3437d86828037 0x1d619c801880cb 0x18a2028c27d00a1 0x25c349407982d2))) (q (q (w 0x21e00f862c810b 0x19e2046c16f0cd5 0x434f4087810e 0x7ca04bc385037a) (w 0x36c3d8409989be 0x19e201ec03d0d46 0x1f62052c69f005a 0x12a05ac24308fa)) (q (w 0x12025c5b10a72 0x3bc01e40b7909a 0x162434040bf831e 0xb431640c988d6) (w 0xb434340d18c76 0x36e07c80d58cde 0x39e04d825d0c41 0x18f2074c1750009)))) (q (q (q (w 0x201c075c641033a 0x54c00240ed8c8a 0x1904016865a8203 0x4ae14186848233) (w 0x266121818d0131 0x130c3fd81ab0e11 0x76411781f2825f 0x3de07b80dc826b)) (q (w 0x1982043c0870cdd 0x7c3434141811a 0x7e0528087005a 0x37407180f70005) (w 0x1a4c00a86328007 0x51600a862c8287 0x18aa0a9c4131009 0x29c3914155802a))) (q (q (w 0x38c01f83d50052 0xa60558113104a 0xb40a1403f82aa 0xe140ba864d000a) (w 0x51627881448287 0x72042c1430109 0x54313401d8d62 0x2134016803e8287)) (q (w 0x3040a2803f822a 0x940aa403f807e 0xfe01f80070002 0x6520a2c13302e9) (w 0x76c43484490fa6 0x151c00180cb00b2 0x148428c857f0a7e 0x38c07b85550aa2))))) (q (q (q (q (w 0x47c018818501ba 0xc637a80648007 0xfc0a28115016d 0x384018805e80b3) (w 0x4c439185170a3e 0x2bc05186710086 0x190408f80e70006 0x21401f80b70002)) (q (w 0x19d2001c14500b2 0x6f2018c0050266 0x1904018405f804a 0x164001805f0002) (w 0x5140024003807e 0x14409d802e80bf 0x1902028c145023e 0x21402c8051025a))) (q (q (w 0x402001c003007e 0x462018c031070a 0xfc0018031025a 0x540a9862e8007) (w 0x40464031821a 0xfe05d8087000e 0x13c40ce80150c5d 0xa8419a8466802b)) (q (w 0xdcc1e683df0d56 0x1182028c093014e 0x145c2528555091a 0x4840788051036e) (w 0xcf440d80e301ee 0x13c401880b3026a 0xfc00a8141028a 0x45c38440318046)))) (q (q (q (w 0xc3413e80a90f4e 0x4ec22488330eee 0x2cc19e81350062 0xfc00a8141028a) (w 0x5627881430046 0xe1400a801f01a1 0x214001805f007e 0x5409680ec802b)) (q (w 0x26c0b540038006 0x157418280410e72 0x4ec2f785f304fa 0x21432b80230d1a) (w 0x1e3401440158006 0x560018657002a 0x1a5c32b800503c9 0x9200ac003002a))) (q (q (w 0x1c2200ec685003a 0x27c2a8868d034e 0x31c090814f043a 0xcf44128113026a) (w 0x8c05586970cae 0xc00a80a5010a 0x7c05e801c803f 0xe00180150d3e)) (q (w 0x1bba00ac0250cd9 0x1444176804f078e 0x1a401c80af0366 0xff402281650d46) (w 0x20b433b80c906c6 0x7621584c301ca 0x3a200fc19d0c55 0x1bc338402981d6))))))) (q (q (q (q (q (q (w 0x6a018c3a3033a 0xc4316801b824e 0xc60ce80030046 0x197a014c7510051) (w 0xa6014862b0392 0x1f6401b80b90dd1 0xde059809903ee 0xa401b82450005)) (q (w 0xa600180230062 0x8c07c827b0cf9 0xa601480318006 0xf402d847b0245) (w 0x4bc05a805d04f2 0x1e201bc13b00de 0x1409c40398472 0x192201bc3a3006e))) (q (q (w 0x2a01bc0371072 0xdc1e887ed0786 0x211404c80388017 0x21340028032806f) (w 0xa400580070cce 0xf2002c0030046 0x4bc17b847b0246 0x2fa005c0ef0132)) (q (w 0x2c33e8363003a 0x264077803700b6 0x1442780ab0192 0x1601180030052) (w 0xa0413288350031 0x1732005c41902b2 0x6741d1867b10aa 0x6640a3401d8692)))) (q (q (q (w 0x7401281bd0bae 0x724060401d8236 0xc055801d01a2 0xc06d80050046) (w 0x79c2e7401d800a 0x9ec1d1868f0602 0x8c0018007002a 0xe0188005003a)) (q (w 0x1c4a002c0d700a9 0xb44069401d87c6 0xa637787d907c6 0xc1cf819d0091) (w 0x184031806c8063 0xde00181488067 0x1ea01cc00302f9 0xc066403d8006))) (q (q (w 0x116001854e8083 0x1c9a024c00301e9 0xc007404f8006 0x14600181a0801f) (w 0x40a02cc003035d 0xc01a405d8006 0x860018020806b 0x5a02fc003020d)) (q (w 0x9433d40038006 0x1860078022802f 0x18433080310cdd 0x18e030862e8063) (w 0xd5c048845106e5 0x15c1c1851101ba 0x115a02bc16702c6 0x15640b082870ee2))))) (q (q (q (q (w 0xcdc16540658ae6 0x53402b84f50f42 0x1941478259041e 0xf7c2c1806701f6) (w 0x33c0478071079a 0x14a4296857f0b2a 0x15cc2aa85510e46 0x14ac22781750072)) (q (w 0x38c08d80890326 0x44406e80c501ee 0xc6c07e867e80af 0x1c8c17d83df038a) (w 0x2b406e80f700ae 0x19f43228023089e 0xc40ba811100c2 0x1c2c419403180c6))) (q (q (w 0x840184057856e 0x13a030c0770063 0x52c1c4845d026e 0xff41ac86550e06) (w 0x8742c340638892 0x1442032c11f05fa 0x18c02582470212 0xbf403284c90e06)) (q (w 0x5942b9815b0bbe 0x1a5c32b852b110e 0x408f83fd0d1a 0x431c404b8062) (w 0x8c018804b00c7 0x199c31e84968097 0x8c003804b0c56 0x122025c0610062)))) (q (q (q (w 0xdc01a803d0006 0x184018804b070a 0xbe017868c8007 0xde001812b0061) (w 0x1f4425583590c85 0xf628b8045027a 0x31c1ad808b01b9 0x1914224807f007a)) (q (w 0x14ac2a88555110e 0x1a0433e84c30026 0xc317811103f6 0x474164403d8062) (w 0x221c063835b0c9e 0x15fc01e821d008b 0x8c29585550aa2 0x19f4009811103f6))) (q (q (w 0xdc26186810c8a 0x8401880030c5e 0x2c406f804c8007 0xc1d080ad0056) (w 0xc0ce86630ce2 0xba015c68d0ce2 0xa2015c02b070a 0xac08881fb047e)) (q (w 0x4e4015823f02d2 0x4fc00240298006 0x674335810b000b 0x1752015c0030742) (w 0x10c07e85970332 0xb0434980ad0406 0x104c06b844f0732 0xc600183a10222)))))) (q (q (q (q (q (w 0xc420983a10009 0x5d4001802b0046 0x8fc0ef40058052 0x8c0448003033a) (w 0x80c2e24005800a 0x7243c781250046 0xe840ce8005011a 0xa015c0030692)) (q (w 0x7e0028041003e 0x1f143fc83550245 0x18cc224834f07c2 0x1431385e902ea) (w 0x1600f80290056 0x1600281c90005 0xfb408283a300e9 0x16200fc65f00e6))) (q (q (w 0x4943f0876f0786 0x3dc2e6872300a6 0x80c02b80dd01c6 0x1904011801f015a) (w 0xc1a486790222 0x19ca00fc0050052 0x1bbc1f183cf0246 0xa40fd801301b2)) (q (w 0x130c08886750c82 0x34002862d003e 0xd403140058006 0xe14215808d007e) (w 0x11ec00e401f800e 0x243e38116803b 0x20c14780f30456 0x221c0968133051a)))) (q (q (q (w 0xa9434140098222 0x4cc004819301e6 0x4442958887025a 0x145a004c0050052) (w 0x80444f857f008a 0x4b4099800901e6 0x14088852b110e 0x4402788108013)) (q (w 0x216c07987eb0402 0x14ac44384d7047e 0xa426180130222 0x260118009000a) (w 0x24002801f0005 0x11241a781228023 0x6e00d86348027 0x10fc0e383f501fd))) (q (q (w 0x1f41e1810d021e 0x161c0b987f90abe 0x74001801305da 0x11241a7807f02a2) (w 0x16a009c029000a 0xd3c00983cf0ff2 0x18cc00280290892 0x6c31383490746)) (q (w 0x272009c003001a 0x240088013001a 0x8c00283850006 0x18ea002c86f0007) (w 0x4010869f004e 0x8c001865b001e 0x1dbc03581808013 0x10fc01980190102))))) (q (q (q (q (w 0x5dc1e1805d0bba 0x11c09282150ff2 0x1d940d285d70372 0x4441118745012a) (w 0x1a6c04b800d0c76 0x67433d83490746 0x2434380230006 0xfdc09440098006)) (q (w 0x1f9c2e980c3062e 0x161e08004801b 0x1442db814d0d26 0x47c07980c508e2) (w 0x8c016802f001e 0x57401d40118006 0x15dc3498023000a 0x2842f8851b0b6a))) (q (q (w 0x3cc00880dd01c2 0x221c004802d005e 0x8c0078001023e 0x73c3a24001804e) (w 0x88c1ed87f90eca 0x47c0008651025a 0x60118003001e 0x18c431a81130019)) (q (w 0x84000862700c6 0x1e92000c023001e 0x17c37f874b05c6 0x1124255835106b6) (w 0xf0c1e783e30cfe 0x11c263821b0ff2 0x3cc3b282590376 0x18bc08882230e8a)))) (q (q (q (w 0x19f434080d50256 0xc01c80210002 0x2c00440018046 0x600180150002) (w 0x8c001800f01a9 0x261b48000800b 0x1600080070009 0x29402a8413027d)) (q (w 0x2b42a48089018a 0x400180070742 0x18ec0038017000a 0x1600180090002) (w 0x1600280090049 0x40038041002d 0x480050006 0x0))) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h44 h58 h59 h64 h76 h78 h79 h81 h91 h100 h116 h120 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2685 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755311 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1339,Z2394,(R Z4025 u84 84)⟩,⟨Z402,(R u91 (R u79 Z1598 79) 91),(R Z2776 u56 56),Z4135⟩,⟨(R u79 Z757 79),(R u37 Z1909 37),(R (R Z3258 u123 123) u128 128),(R u79 Z757 79)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2168,Z3651,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z35,(R u85 Z1475 85),Z2425,Z4045⟩,⟨(R u14 (R u12 Z460 12) 14),(R u37 (R u1 Z1666 1) 37),(R u57 Z2924 57),(R u14 (R u12 Z460 12) 14)⟩,⟨Z797,(R u37 Z1972 37),Z3357,Z797⟩,⟨Z1129,(R u100 Z2254 100),Z3755,Z1129⟩⟩,⟨⟨(R u1 Z91 1),(R u14 Z1517 14),(R Z2484 u128 128),Z4083⟩,⟨(R (R Z508 u76 76) u78 78),Z1765,Z3105,(R (R Z508 u76 76) u78 78)⟩,⟨Z903,Z2046,Z3496,Z903⟩,⟨Z1196,Z2325,(R Z3900 u84 84),Z1196⟩⟩,⟨⟨(R u100 Z174 100),(R Z1575 u27 27),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4115⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u100 Z1866 100),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z1001,(R u121 Z2096 121),Z3555,Z1001⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u14 Z2348 14),Z3990,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R (R u91 Z1390 91) u123 123),Z2409,(R Z4029 u84 84)⟩,⟨(R u1 Z408 1),Z1620,Z2806,(R Z4142 u114 114)⟩,⟨(R u79 Z775 79),(R u101 Z1933 101),(R Z3263 u123 123),(R u79 Z775 79)⟩,⟨(R u21 Z1080 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3666,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z39 1),Z1501,Z2429,Z4066⟩,⟨(R u14 (R u12 Z470 12) 14),(R u101 (R u65 Z1692 65) 101),(R u57 Z2928 57),(R u14 (R u12 Z470 12) 14)⟩,⟨Z823,(R u101 Z1995 101),Z3378,Z823⟩,⟨(R u21 Z1140 21),(R u37 Z2278 37),Z3816,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1527,(R u57 Z2490 57),(R Z4087 u114 114)⟩,⟨(R u12 Z521 12),(R Z1788 u36 36),(R u57 Z3117 57),(R u12 Z521 12)⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R u120 (R u100 Z2054 100) 120),Z3503,(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨Z1216,(R u14 Z2333 14),Z3905,Z1216⟩⟩,⟨⟨Z286,Z1583,(R u37 (R u21 Z2710 21) 37),Z4119⟩,⟨(R u79 Z660 79),(R u37 Z1882 37),(R Z3206 u128 128),(R u79 Z660 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2117,Z3608,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2361,(R Z4001 u114 114),(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u91 Z1421 91),Z2414,Z4036⟩,⟨(R u1 Z420 1),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2830 u56 56),(R Z4148 u115 115)⟩,⟨(R u14 (R u12 Z789 12) 14),Z1957,Z3321,(R u14 (R u12 Z789 12) 14)⟩,⟨(R u85 Z1103 85),Z2211,Z3690,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z63 65),Z1507,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4071 u114 114)⟩,⟨(R u12 Z474 12),Z1712,(R u121 Z2934 121),(R u12 Z474 12)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2020,Z3425,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1157 85),(R u37 Z2287 37),Z3821,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1539,Z2551,Z4091⟩,⟨(R u91 Z554 91),Z1809,(R u121 Z3138 121),(R u91 Z554 91)⟩,⟨Z946,Z2064,Z3521,Z946⟩,⟨(R u120 Z1223 120),Z2340,(R Z3911 u115 115),(R u120 Z1223 120)⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R u79 Z1587 79),(R u101 (R u85 Z2736 85) 101),(R Z4125 u114 114)⟩,⟨(R u14 Z684 14),(R u101 Z1890 101),Z3211,(R u14 Z684 14)⟩,⟨(R u21 Z1049 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3633,(R u21 Z1049 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2372,Z4013,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1452 21),(R u79 Z2418 79),Z4041⟩,⟨(R u65 Z437 65),(R Z1656 u128 128),(R Z2858 u115 115),Z4159⟩,⟨(R u14 Z793 14),(R u37 Z1961 37),Z3326,(R u14 Z793 14)⟩,⟨(R u85 Z1108 85),(R Z2221 u123 123),Z3696,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1513,Z2465,Z4077⟩,⟨Z495,(R Z1734 u36 36),(R (R u121 Z2945 121) u123 123),Z495⟩,⟨Z897,(R u100 Z2042 100),Z3446,Z897⟩,⟨Z1182,(R u101 Z2304 101),Z3854,Z1182⟩⟩,⟨⟨(R u12 Z152 12),Z1553,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4100⟩,⟨(R u91 Z558 91),(R u116 (R u100 Z1850 100) 116),Z3166,(R u91 Z558 91)⟩,⟨(R (R (R Z985 u81 81) u84 84) u115 115),(R u57 Z2076 57),Z3545,(R (R (R Z985 u81 81) u84 84) u115 115)⟩,⟨(R u57 Z1242 57),(R u14 Z2344 14),(R Z3981 u84 84),(R u57 Z1242 57)⟩⟩,⟨⟨(R u79 Z346 79),(R u91 Z1592 91),Z2753,Z4131⟩,⟨(R u14 Z691 14),Z1905,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u14 Z691 14)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2164,Z3642,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1335,Z2385,(R Z4020 u84 84),Z1335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1340,Z2399,(R (R Z4026 u84 84) u114 114)⟩,⟨Z404,(R u79 Z1599 79),(R Z2777 u56 56),Z4136⟩,⟨(R u79 Z759 79),(R u37 Z1910 37),(R (R Z3259 u123 123) u128 128),(R u79 Z759 79)⟩,⟨Z1076,Z2169,Z3661,Z1076⟩⟩,⟨⟨(R u1 Z36 1),(R u85 Z1481 85),(R u79 Z2426 79),Z4048⟩,⟨(R u12 Z462 12),(R u37 (R u1 Z1672 1) 37),(R u57 Z2925 57),(R u12 Z462 12)⟩,⟨(R u79 Z811 79),(R u37 Z1974 37),Z3359,(R u79 Z811 79)⟩,⟨(R u21 Z1130 21),(R u100 Z2260 100),Z3756,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1518,(R Z2485 u128 128),Z4084⟩,⟨(R (R Z511 u76 76) u78 78),Z1782,(R u57 Z3106 57),(R (R Z511 u76 76) u78 78)⟩,⟨Z906,(R u100 Z2048 100),Z3498,Z906⟩,⟨Z1199,Z2329,Z3901,Z1199⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1579 u15 15) u27 27),(R (R Z2617 u52 52) u179 179),(R Z4116 u114 114)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u37 Z1874 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u121 Z2100 121),Z3557,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1268 121),(R u14 Z2349 14),Z3995,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R (R u91 Z1391 91) u123 123),Z2411,(R Z4032 u84 84)⟩,⟨(R u1 Z414 1),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2823,(R Z4143 u114 114)⟩,⟨(R u79 Z776 79),(R u101 Z1936 101),Z3317,(R u79 Z776 79)⟩,⟨(R u21 Z1081 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3668,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z43 1),(R u14 Z1503 14),Z2435,Z4068⟩,⟨(R u14 (R u12 Z471 12) 14),(R u101 (R u65 Z1698 65) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1998 101),Z3380,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1142 21),(R u37 Z2281 37),Z3817,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1530,(R (R (R Z2537 u81 81) u114 114) u115 115),(R Z4088 u114 114)⟩,⟨(R (R Z538 u15 15) u27 27),(R Z1789 u36 36),(R u57 Z3118 57),(R (R Z538 u15 15) u27 27)⟩,⟨(R (R (R Z933 u81 81) u84 84) u114 114),(R u100 Z2055 100),Z3506,(R (R (R Z933 u81 81) u84 84) u114 114)⟩,⟨(R u120 Z1217 120),Z2335,Z3907,(R u120 Z1217 120)⟩⟩,⟨⟨Z289,(R u91 Z1584 91),(R u37 (R u21 Z2716 21) 37),Z4122⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1885 37),(R Z3207 u128 128),(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1045 21),Z2124,Z3610,(R u21 Z1045 21)⟩,⟨Z1288,Z2366,(R Z4003 u115 115),Z1288⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1446 u76 76) u84 84) u124 124),(R u79 Z2415 79),Z4037⟩,⟨(R u1 Z421 1),Z1653,(R u120 Z2840 120),(R Z4152 u115 115)⟩,⟨(R u14 (R u12 Z790 12) 14),Z1958,Z3322,(R u14 (R u12 Z790 12) 14)⟩,⟨(R u85 Z1104 85),(R Z2217 u123 123),Z3691,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z66 65),(R u14 Z1510 14),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4072 u115 115)⟩,⟨(R u12 Z475 12),Z1729,(R u121 Z2940 121),(R u12 Z475 12)⟩,⟨Z883,Z2026,Z3427,Z883⟩,⟨(R u85 Z1166 85),(R u37 Z2290 37),Z3823,(R u85 Z1166 85)⟩⟩,⟨⟨Z141,Z1541,Z2560,Z4092⟩,⟨(R u91 (R u79 Z555 79) 91),(R Z1817 u115 115),(R u121 Z3143 121),(R u91 (R u79 Z555 79) 91)⟩,⟨(R Z957 u27 27),(R u57 Z2067 57),Z3522,(R Z957 u27 27)⟩,⟨(R u120 Z1224 120),Z2341,Z3913,(R u120 Z1224 120)⟩⟩,⟨⟨(R u79 Z331 79),Z1588,(R u101 (R u85 Z2742 85) 101),(R Z4126 u115 115)⟩,⟨(R u14 Z687 14),(R u101 Z1894 101),Z3225,(R u14 Z687 14)⟩,⟨(R u21 Z1050 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3635,(R u21 Z1050 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2377 u78 78),Z4015,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1458 21),Z2420,(R Z4042 u114 114)⟩,⟨(R u65 Z450 65),(R Z1657 u128 128),(R u120 (R u116 Z2898 116) 120),Z4160⟩,⟨(R u12 Z794 12),(R u37 Z1969 37),Z3327,(R u12 Z794 12)⟩,⟨(R u85 Z1109 85),(R Z2222 u123 123),Z3697,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u14 Z1514 14),Z2474,Z4078⟩,⟨Z505,(R Z1735 u36 36),(R u121 Z2978 121),Z505⟩,⟨Z898,(R u120 (R u100 Z2043 100) 120),Z3447,Z898⟩,⟨Z1187,(R u101 Z2316 101),Z3866,Z1187⟩⟩,⟨⟨(R u12 Z155 12),Z1557,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4101⟩,⟨(R u12 Z566 12),(R u116 (R u100 Z1852 100) 116),Z3178,(R u12 Z566 12)⟩,⟨Z990,(R u57 Z2080 57),Z3546,Z990⟩,⟨(R u57 Z1245 57),(R u14 Z2345 14),Z3983,(R u57 Z1245 57)⟩⟩,⟨⟨Z353,(R u79 Z1595 79),Z2770,Z4132⟩,⟨(R (R u14 Z692 14) u142 142),(R u37 Z1906 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R u14 Z692 14) u142 142)⟩,⟨(R u85 Z1060 85),Z2165,Z3644,(R u85 Z1060 85)⟩,⟨Z1336,Z2387,(R Z4021 u84 84),Z1336⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u91 Z1370 91),(R Z2404 u15 15),(R (R Z4027 u84 84) u115 115)⟩,⟨Z405,Z1606,(R u120 Z2793 120),Z4139⟩,⟨(R u79 Z770 79),(R u37 Z1911 37),(R (R Z3260 u123 123) u128 128),(R u79 Z770 79)⟩,⟨(R u21 Z1077 21),Z2170,Z3663,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z37 1),Z1496,(R u79 Z2427 79),Z4049⟩,⟨(R u12 Z463 12),(R u37 (R u1 Z1677 1) 37),(R u57 Z2926 57),(R u12 Z463 12)⟩,⟨(R u79 Z812 79),(R Z1983 u167 167),Z3373,(R u79 Z812 79)⟩,⟨(R u21 Z1131 21),(R (R Z2272 u76 76) u124 124),Z3810,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z99 1),(R u14 Z1519 14),(R Z2486 u128 128),Z4085⟩,⟨Z512,Z1785,(R u57 Z3111 57),Z512⟩,⟨Z908,(R u120 (R u100 Z2049 100) 120),Z3500,Z908⟩,⟨(R Z1205 u56 56),Z2330,Z3903,(R Z1205 u56 56)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R u91 Z1580 91),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4117 u115 115)⟩,⟨(R u14 Z625 14),(R u37 Z1876 37),Z3192,(R u14 Z625 14)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u121 Z2102 121),Z3559,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1271 121),Z2356,Z3997,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R (R u91 Z1392 91) u123 123),(R u79 Z2412 79),(R Z4033 u84 84)⟩,⟨(R u1 Z415 1),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2824,(R Z4146 u114 114)⟩,⟨Z777,(R u101 Z1937 101),Z3318,Z777⟩,⟨(R u21 Z1083 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3670,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z44 1),Z1504,Z2437,Z4069⟩,⟨(R u14 (R u12 Z472 12) 14),(R u101 (R u65 Z1703 65) 101),(R u121 Z2931 121),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2009,Z3388,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1144 21),(R u37 Z2284 37),Z3818,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1533,Z2547,(R Z4089 u115 115)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u100 Z1796 100),(R u121 Z3132 121),(R u91 (R u79 Z550 79) 91)⟩,⟨Z936,(R u120 (R u100 Z2056 100) 120),Z3517,Z936⟩,⟨(R u120 Z1218 120),(R u14 Z2336 14),Z3908,(R u120 Z1218 120)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R u91 (R u79 Z1585 79) 91),(R u37 (R u21 Z2719 21) 37),Z4123⟩,⟨(R u14 Z674 14),(R u37 (R Z1888 u5 5) 37),(R Z3208 u128 128),(R u14 Z674 14)⟩,⟨(R u21 Z1046 21),Z2135,Z3613,(R u21 Z1046 21)⟩,⟨Z1294,Z2367,Z4005,Z1294⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1447,Z2416,Z4039⟩,⟨(R Z429 u137 137),(R Z1654 u128 128),(R u120 Z2841 120),(R Z4153 u115 115)⟩,⟨(R u14 Z791 14),(R u37 Z1959 37),Z3323,(R u14 Z791 14)⟩,⟨(R u85 Z1106 85),(R Z2219 u123 123),Z3692,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1511,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4073⟩,⟨(R u14 Z478 14),Z1730,(R u121 Z2941 121),(R u14 Z478 14)⟩,⟨Z894,(R (R Z2034 u36 36) u56 56),Z3428,Z894⟩,⟨(R u85 Z1167 85),(R u37 Z2291 37),Z3824,(R u85 Z1167 85)⟩⟩,⟨⟨(R u12 Z146 12),Z1544,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4093⟩,⟨(R u79 Z556 79),(R u100 Z1846 100),(R u121 Z3144 121),(R u79 Z556 79)⟩,⟨(R Z962 u27 27),(R u57 Z2070 57),Z3524,(R Z962 u27 27)⟩,⟨(R u120 Z1228 120),(R u14 Z2342 14),Z3916,(R u120 Z1228 120)⟩⟩,⟨⟨(R u79 Z334 79),(R u79 Z1589 79),(R u101 (R u85 Z2745 85) 101),Z4127⟩,⟨(R u14 Z689 14),(R u101 Z1898 101),Z3226,(R u14 Z689 14)⟩,⟨(R u21 Z1052 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3639,(R u21 Z1052 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2382,(R Z4017 u84 84),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1461 21),(R u79 Z2421 79),(R Z4043 u115 115)⟩,⟨Z455,(R Z1658 u128 128),(R (R u120 Z2909 120) u128 128),Z4161⟩,⟨(R u12 Z795 12),(R u37 Z1970 37),Z3328,(R u12 Z795 12)⟩,⟨(R u85 Z1111 85),Z2250,Z3699,(R u85 Z1111 85)⟩⟩,⟨⟨Z88,Z1515,(R Z2482 u128 128),Z4081⟩,⟨(R (R Z506 u76 76) u78 78),(R u100 Z1749 100),(R u121 Z2979 121),(R (R Z506 u76 76) u78 78)⟩,⟨Z899,(R u100 Z2044 100),Z3488,Z899⟩,⟨Z1188,(R u101 Z2317 101),Z3868,Z1188⟩⟩,⟨⟨(R u12 Z158 12),Z1562,Z2613,Z4102⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u116 (R u100 Z1854 100) 116),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z992,Z2086,Z3550,Z992⟩,⟨(R u57 Z1254 57),Z2346,Z3987,(R u57 Z1254 57)⟩⟩,⟨⟨(R Z375 u136 136),(R u91 (R u79 Z1596 79) 91),Z2771,(R Z4133 u114 114)⟩,⟨(R (R u14 Z693 14) u142 142),(R u37 Z1907 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R u14 Z693 14) u142 142)⟩,⟨(R u85 Z1062 85),Z2166,Z3645,(R u85 Z1062 85)⟩,⟨Z1337,Z2388,(R Z4023 u84 84),Z1337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R u91 Z1389 91) u123 123),(R Z2408 u15 15),(R Z4028 u84 84)⟩,⟨Z406,Z1608,(R u120 Z2794 120),Z4140⟩,⟨(R u79 Z771 79),(R u37 Z1913 37),(R (R Z3262 u123 123) u128 128),(R u79 Z771 79)⟩,⟨(R u21 Z1078 21),Z2188,Z3665,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z38 1),Z1500,(R u79 Z2428 79),Z4065⟩,⟨Z469,(R u37 (R u1 Z1678 1) 37),(R u57 Z2927 57),Z469⟩,⟨(R u79 Z813 79),(R u101 Z1986 101),Z3375,(R u79 Z813 79)⟩,⟨(R u21 Z1133 21),Z2276,Z3811,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u14 Z1520 14),(R Z2487 u128 128),Z4086⟩,⟨(R u12 Z516 12),(R Z1787 u36 36),(R u57 Z3112 57),(R u12 Z516 12)⟩,⟨Z926,(R u120 Z2051 120),Z3501,Z926⟩,⟨(R Z1206 u56 56),Z2332,Z3904,(R Z1206 u56 56)⟩⟩,⟨⟨(R Z270 u5 5),(R u79 Z1582 79),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4118⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 Z1880 37),(R Z3205 u128 128),(R (R Z644 u5 5) u15 15)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u121 Z2106 121),Z3560,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2358,Z3999,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R (R u91 Z1393 91) u123 123),Z2413,Z4035⟩,⟨(R u1 Z417 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2829 u56 56),(R Z4147 u114 114)⟩,⟨(R u14 (R u12 Z788 12) 14),(R u101 Z1940 101),Z3319,(R u14 (R u12 Z788 12) 14)⟩,⟨(R u21 Z1085 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3689,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u14 Z1506 14),Z2439,Z4070⟩,⟨(R u12 Z473 12),(R u101 (R u65 Z1704 65) 101),(R u121 Z2933 121),(R u12 Z473 12)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2011,Z3422,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1156 85),(R u37 Z2285 37),Z3820,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1537,Z2548,(R Z4090 u115 115)⟩,⟨(R u79 Z551 79),(R u100 Z1800 100),(R u121 Z3137 121),(R u79 Z551 79)⟩,⟨Z943,(R u120 Z2057 120),Z3519,Z943⟩,⟨Z1222,(R u14 Z2339 14),(R Z3910 u114 114),Z1222⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u91 Z1586 91),(R u37 (R u21 Z2720 21) 37),Z4124⟩,⟨(R u14 Z681 14),(R u101 Z1889 101),(R Z3210 u128 128),(R u14 Z681 14)⟩,⟨(R u21 Z1048 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3632,(R u21 Z1048 21)⟩,⟨Z1305,Z2369,Z4006,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1449 21),(R u79 Z2417 79),Z4040⟩,⟨(R u65 Z434 65),(R Z1655 u128 128),(R u120 Z2842 120),Z4158⟩,⟨(R u14 Z792 14),(R u37 Z1960 37),Z3325,(R u14 Z792 14)⟩,⟨(R u85 Z1107 85),(R Z2220 u123 123),Z3694,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u14 Z1512 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4074⟩,⟨Z479,Z1732,(R u121 Z2944 121),Z479⟩,⟨Z896,(R (R Z2037 u36 36) u56 56),Z3430,Z896⟩,⟨(R u85 Z1168 85),(R Z2299 u173 173),Z3825,(R u85 Z1168 85)⟩⟩,⟨⟨(R u12 Z149 12),(R Z1547 u78 78),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4099⟩,⟨(R u91 (R u79 Z557 79) 91),(R u116 (R u100 Z1847 100) 116),Z3158,(R u91 (R u79 Z557 79) 91)⟩,⟨(R u91 Z979 91),(R u57 Z2074 57),Z3525,(R u91 Z979 91)⟩,⟨Z1235,Z2343,Z3917,Z1235⟩⟩,⟨⟨(R u79 Z335 79),(R u91 (R u79 Z1591 79) 91),(R u101 (R u85 Z2746 85) 101),Z4128⟩,⟨(R u14 Z690 14),(R u101 (R Z1904 u69 69) 101),Z3231,(R u14 Z690 14)⟩,⟨(R u21 Z1057 21),Z2163,Z3641,(R u21 Z1057 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2383,(R Z4019 u84 84),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 Z1462 21),(R u79 Z2424 79),Z4044⟩,⟨Z459,Z1659,(R u57 Z2923 57),Z4167⟩,⟨(R u12 Z796 12),(R u37 Z1971 37),Z3352,(R u12 Z796 12)⟩,⟨Z1128,(R u100 Z2251 100),Z3752,Z1128⟩⟩,⟨⟨(R u1 Z90 1),(R u14 Z1516 14),Z2483,Z4082⟩,⟨(R (R Z507 u76 76) u78 78),(R u100 Z1753 100),(R u121 Z2982 121),(R (R Z507 u76 76) u78 78)⟩,⟨Z901,(R u120 Z2045 120),Z3491,Z901⟩,⟨Z1193,(R u101 Z2320 101),Z3898,Z1193⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1574 u15 15) u27 27),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4114⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u116 (R u100 Z1861 100) 116),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z995,(R u121 Z2093 121),Z3551,Z995⟩,⟨(R Z1256 u27 27),(R u14 Z2347 14),Z3989,(R Z1256 u27 27)⟩⟩,⟨⟨Z400,(R u91 Z1597 91),Z2773,(R Z4134 u115 115)⟩,⟨(R (R u14 Z697 14) u142 142),(R u37 Z1908 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R u14 Z697 14) u142 142)⟩,⟨(R u85 Z1066 85),Z2167,Z3649,(R u85 Z1066 85)⟩,⟨Z1338,Z2390,(R Z4024 u84 84),Z1338⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
