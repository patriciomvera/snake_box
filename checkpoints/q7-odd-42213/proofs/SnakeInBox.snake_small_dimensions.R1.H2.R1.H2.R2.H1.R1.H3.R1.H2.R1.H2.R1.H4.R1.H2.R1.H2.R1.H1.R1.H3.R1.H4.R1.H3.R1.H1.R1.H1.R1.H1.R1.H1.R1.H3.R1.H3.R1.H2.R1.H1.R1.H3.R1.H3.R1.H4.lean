import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2752834 : Store4 := (node (node (node (node (node (lf 57349) (lf 8781505959783715618958) (lf 16980287693) (lf 3473729)) (node (lf 11745239183) (lf 4094074909) (lf 127008828350631) (lf 3482023)) (node (lf 12819112087) (lf 118211393151111) (lf 811091) (lf 14362632278)) (node (lf 1333088032240467976) (lf 1728595) (lf 17249050873) (lf 15435915366))) (node (node (lf 2483200005) (lf 434227) (lf 17114587343) (lf 3244363)) (node (lf 12013756563) (lf 851282596235411612) (lf 909419) (lf 3391869)) (node (lf 1335331) (lf 1679555) (lf 3080313) (lf 116559507521576)) (node (lf 8560118009301034107016) (lf 1531270608053633044) (lf 3383707) (lf 8560118009301034107016))) (node (node (lf 4765048839) (lf 846777897163571364) (lf 1712289) (lf 3539287)) (node (lf 99516339626131) (lf 21475344444) (lf 139104127590605) (lf 98965710602256)) (node (lf 55528894275589) (lf 15906480325) (lf 16980599003) (lf 136351522422836)) (node (lf 3288703013) (lf 118211661586583) (lf 3309863) (lf 3288703013))) (node (node (lf 73733) (lf 4094124083) (lf 128108474179749) (lf 3359079)) (node (lf 10537361555) (lf 11953940565911115702276) (lf 140203773255855) (lf 117658213859356)) (node (lf 3154452519) (lf 14966989007) (lf 69827243663455) (lf 136353669906516)) (node (lf 4228259887) (lf 1827035) (lf 3424565) (lf 4228259887)))) (node (node (node (lf 1204357) (lf 401455) (lf 1826911) (lf 3178821)) (node (lf 13892968591) (lf 8389107741) (lf 1044962122311188646) (lf 3539315)) (node (lf 12819030159) (lf 1035941177349128326) (lf 2056419) (lf 15436374118)) (node (lf 101716705222823) (lf 6107619411) (lf 3195139) (lf 139653412798566))) (node (node (lf 10000343173) (lf 12550840499) (lf 17114587355) (lf 3277139)) (node (lf 1946329107) (lf 8523341883) (lf 1958123) (lf 3506557)) (node (lf 811043) (lf 1794255) (lf 140754200363224) (lf 11275165736)) (node (lf 876591) (lf 14295916693) (lf 3408153) (lf 876591))) (node (node (lf 10134610055) (lf 846777897163456660) (lf 1153043564894748832) (lf 3277151)) (node (lf 117110136283269) (lf 1614019) (lf 1957999) (lf 125353990062096)) (node (lf 99517413531813) (lf 15906480269) (lf 9372081034554964132026) (lf 14362894422)) (node (lf 7315234853) (lf 999917878962077846) (lf 3457321) (lf 7315234853))) (node (node (lf 335881) (lf 12819325107) (lf 1062975421309026468) (lf 3506535)) (node (lf 1286173) (lf 954875284410613892) (lf 7449976913) (lf 15771861020)) (node (lf 3154436103) (lf 16040714439) (lf 1720444884832075838) (lf 126458199326806)) (node (lf 7449468967) (lf 1794261) (lf 3359031) (lf 7449468967)))) (node (node (node (lf 1335431) (lf 3288670225) (lf 1576329145188302926) (lf 3375433)) (node (lf 7674638247921714299016) (lf 95509714816837451367415836) (lf 128108608659625) (lf 3424633)) (node (lf 999903581619568790) (lf 5436383241) (lf 1859763) (lf 16643981347)) (node (lf 101716168319113) (lf 14295916691) (lf 3293443) (lf 16913358972))) (node (node (lf 13221601413) (lf 1482805) (lf 17114587343) (lf 3473749)) (node (lf 3557007381) (lf 8523341883) (lf 8389501029) (lf 3408255)) (node (lf 1859747) (lf 1679437) (lf 2056315) (lf 139649252048936)) (node (lf 1925293) (lf 972894631594852500) (lf 3522841) (lf 1925293))) (node (node (lf 13356032135) (lf 20804157478) (lf 15504023779) (lf 3162467)) (node (lf 14429642887) (lf 1613893) (lf 8523735119) (lf 138548129792016)) (node (lf 125905424130181) (lf 7449747535) (lf 1711436586065690684) (lf 16644595832)) (node (lf 15906250925) (lf 16711885015) (lf 3195179) (lf 15906250925))) (node (node (lf 86321394720901) (lf 9224227824150620029082) (lf 61029808136231) (lf 3162479)) (node (lf 10537361549) (lf 6912860231) (lf 202317522370640) (lf 11274616867)) (node (lf 127005338443943) (lf 16040714383) (lf 1153061709118554334) (lf 138552827412566)) (node (lf 11879702695) (lf 14698586269) (lf 3506487) (lf 11879702695)))) (node (node (node (lf 873787397950718084) (lf 97318524493969) (lf 1827035) (lf 3490121)) (node (lf 10109185075051814354963) (lf 103915996946589) (lf 136355080093864) (lf 3539321)) (node (lf 10805813393) (lf 180325276221448) (lf 3080313) (lf 17046683683)) (node (lf 6789194545579406164104) (lf 8043744303020015894674) (lf 3449251) (lf 139654620758136))) (node (node (lf 7231862348606289805445) (lf 1387137825643986964) (lf 1777873) (lf 3408215)) (node (lf 5704687637) (lf 139650796044462) (lf 8389500973) (lf 3539327)) (node (lf 29139809902597) (lf 14027432133) (lf 8523833435) (lf 125356405981236)) (node (lf 1532067) (lf 188022797295698) (lf 3309861) (lf 1532067))) (node (node (lf 73735) (lf 12416614568) (lf 1603340847750594628) (lf 3391845)) (node (lf 18790645768) (lf 6778691653) (lf 110621361574202983892762670) (lf 92369446043676)) (node (lf 125906229436549) (lf 7449862223) (lf 16980599021) (lf 125358553464916)) (node (lf 15906349229) (lf 6376087635) (lf 3326251) (lf 15906349229))) (node (node (lf 918828892453707908) (lf 8389107771) (lf 1612349146650951718) (lf 3375473)) (node (lf 10537312397) (lf 56630687948871) (lf 202317387923504) (lf 1597603)) (node (lf 1035923583015338118) (lf 663629) (lf 1148555359906676926) (lf 15772450916)) (node (lf 12819226791) (lf 1745053) (lf 3350935) (lf 12819226791))))) (node (node (node (node (lf 155655) (lf 1450033) (lf 14295867549) (lf 3506497)) (node (lf 13892722831) (lf 8389107765) (lf 131407143297191) (lf 3539313)) (node (lf 10403111055) (lf 127007486173319) (lf 811059) (lf 15301640227)) (node (lf 1333091880732508168) (lf 5839167571) (lf 141304291885304) (lf 15772467302))) (node (node (lf 4630683653) (lf 3959857203) (lf 1827023) (lf 3293515)) (node (lf 14161240211) (lf 1135011022429847708) (lf 876643) (lf 3416479)) (node (lf 303139) (lf 1794253) (lf 141303956185305) (lf 117659019165736)) (node (lf 385069) (lf 1531270608053633044) (lf 3358995) (lf 385069))) (node (node (lf 10134560903) (lf 846777897163571348) (lf 2105505) (lf 3391835)) (node (lf 117110136283283) (lf 175926021685296) (lf 139104127590573) (lf 13087408144)) (node (lf 88253503491431971867082756) (lf 13758931085) (lf 17114816731) (lf 138550545711156)) (node (lf 4094042157) (lf 999917878962176198) (lf 3375401) (lf 4094042157))) (node (node (lf 2751602697) (lf 4094124059) (lf 1062977070778040516) (lf 3408231)) (node (lf 12550643867) (lf 125908377247941) (lf 1144045712696983726) (lf 125354795368476)) (node (lf 2751782919) (lf 16040730831) (lf 69827243532351) (lf 138552693194836)) (node (lf 7449485359) (lf 2056411) (lf 3473717) (lf 7449485359)))) (node (node (node (lf 1335429) (lf 3288703017) (lf 69825364451415) (lf 3342661)) (node (lf 114908697043081) (lf 68723570810925) (lf 1071984270166769830) (lf 3252619)) (node (lf 14966841495) (lf 5436399685) (lf 2056403) (lf 1925155)) (node (lf 101716168335497) (lf 5839151123) (lf 3227907) (lf 16643981419))) (node (node (lf 11074084997) (lf 12148170899) (lf 140202699579599) (lf 3375445)) (node (lf 3556941843) (lf 516143) (lf 1925347) (lf 3539325)) (node (lf 1351843) (lf 1925327) (lf 140754200363192) (lf 15771959336)) (node (lf 10994736881380318609442) (lf 14564368581) (lf 3424537) (lf 10994736881380318609442))) (node (node (lf 13355835527) (lf 4228276263) (lf 1859683) (lf 3318163)) (node (lf 810733704834072708) (lf 1630403) (lf 8523735143) (lf 126453501706256)) (node (lf 125905692598437) (lf 1695823) (lf 2072701) (lf 15302418532)) (node (lf 7315365933) (lf 999917328870719638) (lf 3506473) (lf 7315365933))) (node (node (lf 92918464454791) (lf 12819325083) (lf 1062977070777794724) (lf 3539303)) (node (lf 86322065875085) (lf 1026932878448541828) (lf 7449976881) (lf 136349911810076)) (node (lf 6912598055) (lf 13893165199) (lf 1720444884831944766) (lf 14362173526)) (node (lf 4228243471) (lf 2072795) (lf 3408183) (lf 4228243471)))) (node (node (node (lf 1597575) (lf 401449) (lf 1576329145188270158) (lf 3408201)) (node (lf 7674638256168252850316) (lf 103916399665309) (lf 136904835915945) (lf 3449251)) (node (lf 999903581619568782) (lf 180325276237892) (lf 1728691) (lf 16644333688)) (node (lf 128105521160357) (lf 14698602707) (lf 3326211) (lf 17046683755))) (node (node (lf 11074183301) (lf 33538661720085) (lf 1827033) (lf 3490133)) (node (lf 5704491029) (lf 8523341871) (lf 7315693645) (lf 3441023)) (node (lf 1351717) (lf 5436448837) (lf 8523849851) (lf 13087703092)) (node (lf 1433763) (lf 1761367) (lf 3293467) (lf 1433763))) (node (node (lf 7305658333200028598407) (lf 20804255782) (lf 8634112179769926238370) (lf 3309923)) (node (lf 117657878806662) (lf 5704884293) (lf 8523735087) (lf 139647641436176)) (node (lf 99517413499013) (lf 6375989319) (lf 208915598884924) (lf 16913031292)) (node (lf 12684992677) (lf 16711885013) (lf 3244331) (lf 12684992677))) (node (node (lf 95117487743109) (lf 1548349) (lf 1612349146651181126) (lf 3211631)) (node (lf 12684861595) (lf 6912925767) (lf 202317522370608) (lf 11275624488)) (node (lf 127004935774343) (lf 8781650092566125265038) (lf 1153061709118554302) (lf 139652339056726)) (node (lf 12819243183) (lf 16980336797) (lf 3522871) (lf 12819243183)))) (node (node (node (lf 1089541) (lf 97318390276241) (lf 14967038159) (lf 3539273)) (node (lf 10134659219) (lf 139100905971885) (lf 136355080077480) (lf 3187075)) (node (lf 1319069) (lf 745551) (lf 3080313) (lf 17046986878)) (node (lf 8560118009301034123428) (lf 1744981) (lf 3482023) (lf 139654889193596))) (node (node (lf 1105927) (lf 1387141674136010772) (lf 2105561) (lf 3424599)) (node (lf 46732801187861) (lf 4228358193) (lf 68726792429645) (lf 85771570872336)) (node (lf 55528894308389) (lf 1712333) (lf 8523833403) (lf 126455917625396)) (node (lf 1925307) (lf 188022327492678) (lf 3326245) (lf 1925307))) (node (node (lf 2751537159) (lf 16644513960) (lf 1603340847750594596) (lf 3424613)) (node (lf 2293768) (lf 5704818693) (lf 140203773452495) (lf 98966515908636)) (node (lf 6641602578041397330052) (lf 7449731087) (lf 17249050861) (lf 126458065109076)) (node (lf 15906218125) (lf 8255168603) (lf 3457327) (lf 15906218125))) (node (node (lf 9731956871) (lf 68723570860085) (lf 131407277777123) (lf 3408241)) (node (lf 12684861589) (lf 56630687883271) (lf 1007715) (lf 14227767331)) (node (lf 1384489) (lf 663569) (lf 141304359002361) (lf 136354743648356)) (node (lf 16040452263) (lf 2072781) (lf 3375425) (lf 16040452263))))) (node (node (node (node (lf 1161947396767268868) (lf 3288719401) (lf 16980287645) (lf 3522881)) (node (lf 11745222791) (lf 4094009373) (lf 1071984270166999238) (lf 3359091)) (node (lf 12819062935) (lf 127008023044231) (lf 679987) (lf 15302156388)) (node (lf 1333091880732491784) (lf 6107603027) (lf 3162371) (lf 136354877866086))) (node (node (lf 4630814725) (lf 483379) (lf 2089183) (lf 3342667)) (node (lf 7748434236364146507923) (lf 1564735) (lf 1007723) (lf 3441021)) (node (lf 319523) (lf 1925325) (lf 141303956185273) (lf 125355600674856)) (node (lf 483373) (lf 186922681532436) (lf 3277077) (lf 483373))) (node (node (lf 11208302727) (lf 828761849185206420) (lf 17248755921) (lf 3211615)) (node (lf 99516339626117) (lf 21475344432) (lf 130307497500845) (lf 116557896908816)) (node (lf 88255274378863047984037892) (lf 1941709) (lf 17114816699) (lf 139650057355316)) (node (lf 7315267629) (lf 999917878962176150) (lf 3408169) (lf 7315267629))) (node (node (lf 139273) (lf 94905178124558541550665754) (lf 1062977070778040484) (lf 3424615)) (node (lf 14698127515) (lf 125907840311429) (lf 1076488969238724782) (lf 126454307012636)) (node (lf 6912548903) (lf 14027448463) (lf 69826438225983) (lf 139652204838996)) (node (lf 4228243495) (lf 16846151899) (lf 3506485) (lf 4228243495)))) (node (node (node (lf 1597573) (lf 3288703017) (lf 69825364418639) (lf 3211591)) (node (lf 6493974569610265067656) (lf 68723570810909) (lf 1071983720075411622) (lf 3375481)) (node (lf 855771900466610318) (lf 4765294601) (lf 2056371) (lf 1335403)) (node (lf 101716705222821) (lf 12470404365078758055954) (lf 3252619) (lf 16644923512))) (node (node (lf 13221568645) (lf 12550824083) (lf 14967038159) (lf 3391829)) (node (lf 5704425491) (lf 1040447) (lf 2056427) (lf 3359103)) (node (lf 1368227) (lf 1794243) (lf 140754200232120) (lf 136350717116456)) (node (lf 1433773) (lf 119311307415701) (lf 3473689) (lf 1433773))) (node (node (lf 11208417415) (lf 170428463464486) (lf 6913040483) (lf 3342687)) (node (lf 954848892909928580) (lf 1728707) (lf 7449927759) (lf 9664552976)) (node (lf 99517145063557) (lf 5436465223) (lf 68727732019261) (lf 15436636262)) (node (lf 11879686309) (lf 14564384981) (lf 3522857) (lf 11879686309))) (node (node (lf 92918464454789) (lf 12550824091) (lf 1892455) (lf 3309933)) (node (lf 103914386186389) (lf 1630279) (lf 7449747505) (lf 138548935098396)) (node (lf 6912532487) (lf 16040845519) (lf 1720444884026638398) (lf 15772336214)) (node (lf 7449600047) (lf 1794205) (lf 3424567) (lf 7449600047)))) (node (node (node (lf 1335443) (lf 3288670225) (lf 14967070935) (lf 3424585)) (node (lf 7674638256168252850312) (lf 139100906021045) (lf 136904835899561) (lf 3473785)) (node (lf 999903581619536014) (lf 180324605132808) (lf 137454121795762) (lf 16912449571)) (node (lf 128105521225897) (lf 14430134419) (lf 3350935) (lf 17047576702))) (node (node (lf 13221666949) (lf 1387141674136125476) (lf 2105567) (lf 3539285)) (node (lf 3556941829) (lf 17114325179) (lf 7315693613) (lf 3473791)) (node (lf 29140078370853) (lf 7315529805) (lf 8389615707) (lf 116560312827956)) (node (lf 1532079) (lf 52232641470535) (lf 3178789) (lf 1532079))) (node (node (lf 1122313) (lf 170428463464486) (lf 1876069) (lf 3342691)) (node (lf 18790645768) (lf 6778626117) (lf 7449731119) (lf 10469269532)) (node (lf 125906229502117) (lf 7449731143) (lf 1711436586065690684) (lf 17047249022)) (node (lf 11611185293) (lf 136354006221012) (lf 3260715) (lf 11611185293))) (node (node (lf 95118293082253) (lf 4094124085) (lf 1612349146651181094) (lf 3285391)) (node (lf 88521223348365) (lf 5839052807) (lf 1657385143260282928) (lf 12080021539)) (node (lf 127005338427527) (lf 1712209) (lf 1153061709118423230) (lf 126459138850916)) (node (lf 11879702671) (lf 1745101) (lf 3359035) (lf 11879702671)))) (node (node (node (lf 1409359877) (lf 97318457409704) (lf 17114587351) (lf 3162443)) (node (lf 10403094675) (lf 139100905971869) (lf 1925227) (lf 3219847)) (node (lf 1319057) (lf 1486246157188972620) (lf 3080313) (lf 98967321215016)) (node (lf 8560081976655523119240) (lf 186922681647172) (lf 3514795) (lf 8560081976655523119240))) (node (node (lf 2617319431) (lf 101716973740197) (lf 1777825) (lf 3473751)) (node (lf 46732801122309) (lf 175926021685296) (lf 68726792429613) (lf 10939924496)) (node (lf 55528088969221) (lf 15906513101) (lf 8255135803) (lf 12080472116)) (node (lf 1053944579064430754) (lf 188022797295686) (lf 3211559) (lf 1053944579064430754))) (node (node (lf 1140924421) (lf 1531963) (lf 1603336999258325028) (lf 3457381)) (node (lf 18790645768) (lf 6778560517) (lf 140203773452463) (lf 13087506460)) (node (lf 8412490009117514285188) (lf 100949364644900102929432590) (lf 1153060609606910140) (lf 14227955796)) (node (lf 1433647) (lf 6376087579) (lf 3375413) (lf 1433647))) (node (node (lf 96216999387271) (lf 68723570860061) (lf 131407277777095) (lf 3441009)) (node (lf 12684861581) (lf 12027736550504854511622) (lf 1007699) (lf 14228414548)) (node (lf 26940786663461) (lf 14027448465) (lf 17249067261) (lf 138553766936676)) (node (lf 16040583343) (lf 1679517) (lf 3408193) (lf 16040583343))))) (node (node (node (node (lf 1106053) (lf 3288719401) (lf 1135026967093543068) (lf 3547567)) (node (lf 13892706439) (lf 8389107757) (lf 1071984270166999206) (lf 3391859)) (node (lf 12819062927) (lf 963883583311200390) (lf 1666398938913718322) (lf 15435874339)) (node (lf 101716168335525) (lf 5704933395) (lf 3187075) (lf 138553901154406))) (node (node (lf 9463472261) (lf 417811) (lf 140202699612375) (lf 3359055)) (node (lf 1220629) (lf 516155) (lf 1941739) (lf 3473789)) (node (lf 417827) (lf 1695939) (lf 136904835801273) (lf 126455112319016)) (node (lf 483375) (lf 14295916741) (lf 3375385) (lf 483375))) (node (node (lf 13355786375) (lf 846776247694688404) (lf 17248755873) (lf 3244383)) (node (lf 117110136348821) (lf 21475328048) (lf 1135037413930401964) (lf 117657408552976)) (node (lf 88255274414894044026257412) (lf 1679501) (lf 16846119099) (lf 14228676692)) (node (lf 4094009381) (lf 972895731106496662) (lf 3424553) (lf 4094009381))) (node (node (lf 2751602697) (lf 12819341499) (lf 1044961022799544484) (lf 3457383)) (node (lf 981886983818403986) (lf 125908377182341) (lf 1144045712696787118) (lf 10469859356)) (node (lf 56627600613383) (lf 14966972615) (lf 1720444884832075870) (lf 125358687682646)) (node (lf 3154436111) (lf 14698569883) (lf 3522869) (lf 3154436111)))) (node (node (node (lf 1204359) (lf 401453) (lf 1576312102422495310) (lf 3342663)) (node (lf 7674566190327676371080) (lf 68723570745373) (lf 136904835916005) (lf 3408249)) (node (lf 999887088542466190) (lf 5436399625) (lf 1859795) (lf 1925283)) (node (lf 128104984289445) (lf 14430150867) (lf 3260675) (lf 16912449643))) (node (node (lf 11074117765) (lf 837768498751226002) (lf 17114587351) (lf 3424597)) (node (lf 1946329093) (lf 8523341871) (lf 1941613) (lf 3383707)) (node (lf 1466531) (lf 1053962173398220994) (lf 136904768684216) (lf 138549740404776)) (node (lf 1417379) (lf 14295802005) (lf 3490073) (lf 1417379))) (node (node (lf 13355901063) (lf 20804255794) (lf 13060772241828668530722) (lf 3514795)) (node (lf 14429642899) (lf 1859779) (lf 7449927727) (lf 136349106503696)) (node (lf 125906229469349) (lf 6376005711) (lf 208915598884972) (lf 1597547)) (node (lf 12685025453) (lf 136903762043093) (lf 3162411) (lf 12685025453))) (node (node (lf 92368171745412) (lf 16845856923) (lf 56631493189671) (lf 3342701)) (node (lf 10537361557) (lf 5839118407) (lf 7315529777) (lf 139648446742556)) (node (lf 88859811084653856798556166) (lf 14966972559) (lf 141304358985951) (lf 136353804124246)) (node (lf 91277957943850287122137102) (lf 16980336853) (lf 3473719) (lf 91277957943850287122137102)))) (node (node (node (lf 1597587) (lf 401425) (lf 17114587355) (lf 3457353)) (node (lf 7674638256168252833928) (lf 139100906021021) (lf 128108541542568) (lf 3506553)) (node (lf 999903581216882830) (lf 180325276237832) (lf 2039929) (lf 16912769148)) (node (lf 128105521160329) (lf 14698569875) (lf 3416479) (lf 138555109113976))) (node (node (lf 13221798021) (lf 1387141674136125460) (lf 17248805081) (lf 3359063)) (node (lf 5704425477) (lf 17114325167) (lf 8389501005) (lf 3506559)) (node (lf 55528357437477) (lf 7315497029) (lf 8389615675) (lf 117659824472116)) (node (lf 1925295) (lf 1540282755446358086) (lf 3227941) (lf 1925295))) (node (node (lf 2751537159) (lf 136901614280873) (lf 59930162274341) (lf 3375461)) (node (lf 2293780) (lf 5167947781) (lf 69826438291503) (lf 10940022812)) (node (lf 125905692565637) (lf 5302181903) (lf 208915598770236) (lf 117661971955796)) (node (lf 15906218149) (lf 1794139) (lf 3309867) (lf 15906218149))) (node (node (lf 112710479126669) (lf 4094124061) (lf 1612345298024710182) (lf 3342703)) (node (lf 103914386137229) (lf 6912794631) (lf 202317522141232) (lf 12080930868)) (node (lf 783718705347707014) (lf 663631) (lf 1153061708313116862) (lf 15301697636)) (node (lf 16040468655) (lf 2072789) (lf 3277117) (lf 16040468655)))) (node (node (node (lf 2483101701) (lf 1466419) (lf 1827031) (lf 3195211)) (node (lf 12013723795) (lf 139100905906333) (lf 893035) (lf 3375485)) (node (lf 10805813393) (lf 1695949) (lf 3080313) (lf 13087604776)) (node (lf 8560118005452542083208) (lf 186922681647124) (lf 3547567) (lf 8560118005452542083208))) (node (node (lf 4764803079) (lf 99517816152213) (lf 2105553) (lf 3490135)) (node (lf 83418980840616371454885892) (lf 175926021685296) (lf 110016824868412175078228012) (lf 92368640737296)) (node (lf 55528894341157) (lf 1679557) (lf 17114833147) (lf 15772057652)) (node (lf 1417261) (lf 122610110881991) (lf 3227943) (lf 1417261))) (node (node (lf 2751537157) (lf 4228358203) (lf 1603340847750348836) (lf 3539301)) (node (lf 1270064576834273307) (lf 55531042086981) (lf 131407143362735) (lf 116558702215196)) (node (lf 1368103) (lf 14027448519) (lf 2089087) (lf 15772319828)) (node (lf 3288719399) (lf 12765696389844703002650) (lf 3391797) (lf 3288719399))) (node (node (lf 113809185431687) (lf 4094074925) (lf 128108608413863) (lf 3457393)) (node (lf 6936696433977169445004) (lf 127008023109831) (lf 1007667) (lf 14362001443)) (node (lf 1333091880732508196) (lf 14027432081) (lf 17249067257) (lf 139653278580836)) (node (lf 16040452239) (lf 2072733) (lf 3440961) (lf 16040452239))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3140a982990491 0x3140a6824882a7 0x1e7e299856a8f3b 0xe723d0c3830771) (w 0x18c43d1c54f09fa 0x19742cc859b0d4a 0x12c416c845f0cb6 0x1e9627e856a8b37)) (q (w 0x108c08a804f06e5 0x19623d3c1f303ee 0x1eae33d87a98d46 0x8843d6c0b9046d) (w 0x1ec621583c28f5f 0x18443d9c6af0c6d 0x11dc28182508f6b 0x1ee635785e88f6f))) (q (q (w 0x35c12787bb8b4e 0x1efe05c87bd8442 0x121a3e0c6a30d41 0x132c2b447c38a22) (w 0x1f1e28585708f8b 0x93a3e4c7b30b4d 0x17c43e5c56b09fe 0x18fc2cc859d0d66)) (q (w 0x14141dc47cd8c76 0x1f46110824e8f9f 0x1ab23e9c383073d 0x1f5e34f87d58d5e) (w 0x153c3ecc7c10cf5 0x2c411b47db89e2 0x14143efc2810fbb 0x1f8e22684728fc3)))) (q (q (q (w 0x147435686af0d19 0x18dc357862a8fcb 0x1fa635185fc8fcf 0x141a3f5c69d0c3d) (w 0x1782342c5a10d0a 0x10bc1e247ed8d26 0x1cd43a2838f0fdf 0x1a0431e47f18e6e)) (q (w 0x1ee42ee47f38cce 0x1fde280845c8feb 0x14723fcc6a30c59 0x177a3fdc5990d22) (w 0x1a4c31747fd8fd2 0x200620f83c48fff 0xedc401c4fd0acd 0x201e29f855c900b))) (q (q (w 0x5240a787790379 0xab42b548098256 0x203635785fa9017 0x932407c7b90bf5) (w 0x8e20f3c1eb03ce 0x1abc33c41eb8442 0x188a409c6611023 0x6ac18e85d70c96)) (q (w 0x205e1158242902b 0xd5e1ab835b1009 0xd6e0d585950bb1 0x17662ef86a30d1d) (w 0x20660f588058a3a 0x177a40dc1cd0379 0x1d4400c481d8d46 0x193c2f247518e26))))) (q (q (q (q (w 0x19743408630903f 0x1174411c3a11043 0x203640686ac904b 0x14aa413c64f0c65) (w 0x1a4c348482984ae 0x20b628d882b8bfe 0x1fe4347482f858a 0x20ce35786609063)) (q (w 0x14141d048358cae 0x175e2eb81aa906f 0x15a4408c8110d59 0x20ee41885189073) (w 0xee241ec80d0f89 0x203c160483f8f4a 0x16842f48250901f 0x1fb63f686a49083))) (q (q (w 0x1a4c3524843846e 0x211e3f68552908b 0xb1a424c213058d 0x15bc2a4484b8406) (w 0xf960db81b507ca 0x17ec2d085e904a5 0x932426c2c50adf 0x1fa4350484f855a)) (q (w 0x17fa428c2c10fd3 0xb1c429c5c70d26 0x215e1a084c690ab 0x18ea42cc5470a29) (w 0x216e359863b8d26 0x1a4c30a485d876e 0x218629f857090bf 0x1acc2f6c6930bd9)))) (q (q (q (w 0x2196345858a90c7 0x131a433c0050ba6 0x21a6231846703ae 0x131c0e881d70341) (w 0xa6e14d81bc83af 0xa6a435c6930b8d 0x21943104295852a 0x21a214dc31d000a)) (q (w 0x88411a486585ce 0x21be27d845a90db 0x21c631686a30c25 0x932439c2ad0589) (w 0x88412648758a06 0xa5c14f81bc90ef 0x43c13582b8852f 0x16542c9429f822a))) (q (q (w 0x119c0e888568b27 0x95c0a784650342 0x215e28084588b2b 0x165c3168659073a) (w 0x1966327863e8c5b 0x30440b48798be2 0x153a40bc79d0032 0xab443b487b8a66)) (q (w 0x15062a0851490fb 0xeda43fc283046d 0x21442a943b78706 0x8dc3fe82c090a3) (w 0x2e411082830ffb 0x15dc1df85289103 0x220e1e78528877f 0x17ec2d085e910ed)))))) (q (q (q (q (q (w 0x242442c2830582 0xa2436086db00ea 0x17ec06d82c100ca 0x94c2f485a10b4e) (w 0xd9c1834885910a 0x7c40c48176910f 0x7c644385768313 0x1542443c5450379)) (q (w 0xa0c16388898fd2 0x215642a81829117 0x942446c2130305 0x167c30d488f90f2) (w 0x224e25c85509123 0x193c30c48958506 0x154244cc5cb112f 0x167c2d8489b89d6))) (q (q (w 0x222a44ec0dd0b63 0xc5a445c2130962 0xb641d2489f80d2 0x228e16c839c9143) (w 0x1a92452c0b30db5 0x153c1d288a78ffe 0x119423384af05a2 0x154c27e839e9153)) (q (w 0x167435286331157 0x16762f085e50b32 0x162e2c6858b0009 0x14142cc862f073d) (w 0x16742a982370d4a 0x16662d480dc8b1b 0x153a2c6c2830b19 0x1a406e45e18962)))) (q (q (q (w 0x18ce03485988c5f 0x442456c4b108b1 0x9cc2a948af81c6 0x21661c988589163) (w 0x1ce2459c0690629 0x2e42c648b585b2 0x22de19b854e8b1b 0x173245cc0a70749)) (q (w 0x167c2f948bb8b3e 0x22f605c81ea8be7 0x6aa2cfc59f0bcd 0x2cc06e45e790ce) (w 0x13fc2ce823690cf 0x16362c682830172 0x1414128459d8e3a 0x174e2e981aa917f))) (q (q (w 0x153c460c8a7073d 0x231627d84589187 0x6f2310c6210639 0x155a149c2990526) (w 0x1a0433f48c78fd2 0x232616c83128cff 0x16a2465c05501b9 0x184a466c5df0d46)) (q (w 0x1ea42e248cf8f52 0x234e015806e91a3 0x8e20e9c1d30485 0x1a0430b48d58172) (w 0x229246bc5ad0c2f 0x28411748a58172 0x236646b80dc8143 0x202a46dc2ad0f7d))))) (q (q (q (q (w 0x17a4356884f09fe 0x17fc16248dd8b42 0x9c6071827091bf 0x238603480650d7d) (w 0x1eee12987bb01b5 0x12471c7f90b51 0x205a2c2c5870b0a 0x169c06d458784ae)) (q (w 0x168631b85a1102f 0x1722472c7b30bb9 0x23a62d688e78d02 0x1f2606b87c90775) (w 0x223c1dd48eb8706 0x2352476c221111f 0x12b444348d58b3e 0x23be47180d6910f))) (q (q (w 0x22c412148f1873e 0x16ae34985aa91e7 0x23de06b88f58bfe 0x23aa47cc0a701ad) (w 0x14fc2b948fb8166 0x626096818891fb 0xc1a47fc2a504a5 0x233411c49018596)) (q (w 0x241603080dc9207 0xf12483c22104a1 0x4b40bb4909871e 0xeea486c0511217) (w 0xb9c233490f917e 0x17a431b890e9223 0x244e03480da8bd3 0x245616388f501b5)))) (q (q (q (w 0x245e29982ad10a1 0x4b40b882930b0d 0x165c350854e8b0f 0x246e14185509233) (w 0x24a48ec0b501b9 0x13fc2a9491f80ea 0x165c2ef86a1046e 0x1a8642085dc8b2f)) (q (w 0x35c2d7881f046d 0x2486140881f8162 0x35a491c8d701b5 0xad42bc49258b52) (w 0x12c41448556924f 0x24ae35785c29253 0x145204ec09d021d 0x1912137c26f04da))) (q (q (w 0x249a3f5c31d0fd6 0x84416349278a8a 0x24be43c83ba925b 0x2044279425584aa) (w 0x14cc40549318ace 0x7e41df81f09017 0x144165812d02ee 0xefe1c188ec83e3)) (q (w 0xdac2bb82a51109 0xb2c183836706be 0x23b41c18762910b 0x22143a1877107a6) (w 0x57c29f88870a52 0x221602882ed025a 0x2214476c4250ae1 0x7c441481710316))))))) (q (q (q (q (q (q (w 0x144241847f0312 0x7c642185508313 0x11fc0c483d10a51 0x1d920c4c47f0a56) (w 0xf441e98773077e 0x22321dfc2ed0a52 0x1dcc2f486af0b86 0x1cc4294806907a2)) (q (w 0xbb41df87451052 0x62623f818902be 0x172434085ad01b9 0xc7c43443bf8306) (w 0xf4418a830705a2 0x2152183c2cb05da 0xfe4377448380d2 0x17a605887650b93))) (q (q (w 0x1e6c14182370f5e 0x1a8411081890b02 0x1192350c22102be 0x221623388558682) (w 0xb640c188990629 0x24ce176889980d2 0x171c34986a50aad 0x84c0af80690306)) (q (w 0x6242c0879b0962 0x11fc29782570e62 0x1d9249ac6a10e8a 0x1bbc499893787f2) (w 0x1e6c0af89350512 0x95c39882130b02 0x1a843a2847f0a5e 0x84c24149338312)))) (q (q (q (w 0x136425784f28907 0xc5c168837708c6 0x193c33e8619062a 0x60c2e385cb0d26) (w 0x174434e867300d2 0x120c13c82870356 0x77410989330efe 0x14bc12b81770e62)) (q (w 0xbb4236812d02be 0x1c643c9848100a2 0x1d140c485810f36 0xc1a241c47f0d42) (w 0x60c3bf85cd1122 0xbb410980691132 0xc1e1e987650f2a 0x1cc42c388fb0ddd))) (q (q (w 0xf4c3b98765060e 0x1a843a2848307a2 0x14416582ed02be 0x16043ca848108fe) (w 0x229c1ce43078312 0xb1a23fc2d90aae 0xe3c1d8448191ee 0x161e14482c68907)) (q (w 0x171e2ef86a31249 0x6260c4857f060d 0x154a183c6af0cad 0x14ba2e6c7d3114e) (w 0x1a41df45df879e 0x18660348182877f 0x11ca339c83909e5 0x1f4a350c3bb0a02))))) (q (q (q (q (w 0xf4c29648398166 0x22661e8852c9123 0x159a47bc37b062d 0xc1c35648fb8996) (w 0x24ce34986b28d5b 0x24d624784510911 0xc6249cc4dd0379 0x211432d493b90e2)) (q (w 0x24fe20d83c2927b 0x25061c984150785 0x250e3d087e7073d 0x11a24a2c4250ae9) (w 0x23042a9494785a2 0xeea4a4c5331183 0x2cc4a4494b8fe6 0x253e0998248929b))) (q (q (w 0xc524a8c36909cd 0x140423b48cf919e 0x25563da831492a7 0x13cc4abc6930cf9) (w 0xeea4acc4750cca 0xbcc3e9895b8fce 0x12c44ac495d8706 0x11da4acc44d0996)) (q (w 0x18fc281864f0cd2 0x257e27d84728c7f 0x9561dd863f04a9 0xe8e1d188a70aa9) (w 0x116231fc6930cb5 0x24cc332465b9042 0x199e34086669267 0x19824b0c41f0891)))) (q (q (q (w 0x12c42a846619256 0x258e176848c9257 0x19724b2c31108bd 0x123c297465d8d02) (w 0x18564ab861492cf 0x154c422c8450d21 0x25ae29989698a32 0x1a324a9c9530775)) (q (w 0xbcc28c83bd0f66 0x25be3f2879e92db 0x922484c3cd1211 0x253a4b8c0290056) (w 0x20c41cf494f814e 0x1340bb48318a32 0x132c3ad417783f2 0x1d6c1c1876892e7))) (q (q (w 0x1174183863692eb 0x113417982d90776 0x18de0f9881a860f 0x13e240dc0470911) (w 0x9024bbc54f0fb2 0xdec18c49798a22 0x25f6288824492f7 0x25da2c9c5930009)) (q (w 0x10741e4497f8a66 0x260e0e884689303 0x1b4a4c2c0670631 0xbcc12a4987842a) (w 0x262e0da82a29313 0x15b24c6c1590489 0x185418b498f901a 0x26461bd84cb09ee)))))) (q (q (q (q (q (w 0x9124c9c44d08e9 0x255c34841d383a6 0x255e25888888d23 0xb0c302c6070c09) (w 0x13e2303c6b90587 0x113423b499586f6 0x14cc2a9499785e6 0x266e1c1894c9333)) (q (w 0x1992499c9330ad9 0xe0c4a146658d26 0x250e0e884648d27 0x1b924cec5330ad1) (w 0x15d24cfc7870512 0x13fc298824f054a 0x268e28484689343 0x221c0de82b50ae9))) (q (q (w 0x269e16c877c934b 0xbe01781d502b9 0xba0bbc12d02ed 0x4bc117402f8256) (w 0x15262568548845f 0x138a272c4a909c9 0xb2c18444e38952 0x114e16784528613)) (q (w 0xba21ccc2cd0731 0xb2417542e98592 0x5e6096817885d7 0x131a273c4a909cd) (w 0x4ac0ae44c7894e 0x56e095815a82bb 0x18da050c26d0141 0x12a44a8426d8256)))) (q (q (q (w 0x12fe24f84be8c6f 0x50a0b7c12502dd 0x128426c41438246 0x113e251844e89b3) (w 0x51a0a2c1230289 0x160444841478246 0x75e25381d692a3 0x1e9a1abc40d06ad)) (q (w 0x164400241f583ea 0x16262c480048b23 0x262002c58f0009 0x173c0d540998b46) (w 0x168e2e881aa8b1f 0x7ba0d5c5d50355 0x17d413241ef8bb6 0x173e30e831c84cb))) (q (q (w 0xc722e8c61f0639 0x189418e45d58c46 0xd76313835c863b 0xf7a1c6c6290719) (w 0x195422743df8c86 0x17d6329844e8bb7 0x141a227c651089d 0x1a24283461d8d0e)) (q (w 0x26635780988a0f 0xd72132c6af04c9 0x1a8c1ef435d8d5e 0x1876351861c87bf) (w 0x16ba0f7c68103dd 0x1a6c33845af8c9e 0x163e34d858e8c3f 0x113a2e7c69b0b9d))))) (q (q (q (q (w 0x1a742c4444f8d36 0x168e34e85a28b13 0x16da2e8c69d0ba1 0x1a2c2df45b78d16) (w 0x1633a80048b7f 0x16ca0d5c6750355 0x192c2c845b38c96 0x175632585d48b23)) (q (w 0x622ddc5f90b75 0xb3400c4327864e 0xb261648018859b 0x622fcc74f0031) (w 0xb3c00c42cb8596 0xc861908018859f 0x62196c32d0031 0x1d2c00c46238e3e))) (q (q (w 0x189e3a380188c4b 0x62314c7530031 0x1d2400c46438eaa 0x193e3a680188c97) (w 0x62328c7330031 0x1b7400c46538d86 0x5e00b832e8033 0xcba32ac6f9065d)) (q (w 0x4c197400d801a 0xcbe38786548027 0x282229c13108a5 0x1c342fc40a1825e) (w 0xb3e09882ce8bf3 0x17d22edc1290bb5 0x4a422745f58252 0x188e3798622889f)))) (q (q (q (w 0x189a312c7050c49 0x1c5c31446278dfa 0x190e38d86428c53 0x193a325c7010c95) (w 0x1bdc328464f8e12 0x194e35e86528ca3 0x165200cc6d70031 0x20b41634595892a)) (q (w 0xa0414186ec8cab 0x4c00b87508ce3 0x116a33ac78d001a 0xb1c27d85fd0f52) (w 0x1a0609d84b11116 0x1ae4343c5f3049d 0x105c21080128d13 0x146c2ec82368d17))) (q (q (w 0x91234dc2210bb3 0xb0234ec14f0456 0x2652351c51d1056 0x1cea357c2170962) (w 0xbd42c546bd85e6 0x1b0e1dc83bd0716 0x1dfa36ec4cb0e75 0x85c41746f985b2)) (q (w 0xa0c14486da8e13 0x1c7e3e687a08e1f 0xdec28c869109f1 0x84c14186808d23) (w 0x1cce10f824e8d03 0x9023a3c375012d 0x13ec2a740338066 0x1d263d487c108b6)))))))) (q (q (q (q (q (q (q (w 0xa6e1c383850535 0xe923a5c0b30749 0x1d3e06e874d91c6 0x20743fc8837046d) (w 0x1d561e7852c8ea7 0x9c23d3c53f0ae9 0x10242b8482d8452 0x8942f3488b8992)) (q (w 0x26560bd825a8bcf 0x26a624f84a109e5 0x26ae092812302fd 0x2924d6c5b10d05) (w 0x3841158395019e 0x16c406d49af8182 0x175433684be9363 0x26ce05680d68cdb))) (q (q (w 0x1a524dac227049d 0x26e629089b791ce 0x26ee3fc80a70741 0x93a4dec42f0f4d) (w 0x10bc2bc49bf8a0a 0x270e03489b09383 0xa4614881ab0bed 0x16922fbc07b0229)) (q (w 0x59423b4005800a 0x271e30a8318938b 0x11ca4e4c0a90b21 0x9324e5c44d0996) (w 0xb6418c49cd89fe 0x58c12849cf80d2 0x34009864293a3 0x3442fb49d38f2a)))) (q (q (q (w 0x275622d87028bef 0x1f2a4ebc1230252 0x15443c747cb8faa 0x24aa4ecc49f094a) (w 0x1d8c3ac89db8a66 0x277e29b855293bb 0x3443a8427d84fa 0x78c2b449e1819e)) (q (w 0x29c06e49e383c2 0x279e12d824893cb 0x7840ef89cd13c5 0x27a6011845e939b) (w 0xa524f5c4a308b5 0x27b609684a903f6 0x27be09281230301 0x18b24f8c1c30aad))) (q (q (w 0x277a4f9c4bb05be 0x23142a749f584f2 0x27e625d833313ef 0x264a002c005017d) (w 0x3724fdc1e303be 0x1a524fec05f016e 0x16c434c49ff8cba 0x147c501c0db1403)) (q (w 0x281e281824e940b 0x27a2504c44d08b1 0x140c22c49e9827a 0x283650085209417) (w 0x270e29089c30d31 0x15424f5c49f13d5 0xdc16448c5918a 0x28460538246941f))))) (q (q (q (q (w 0x1892509c05701b5 0x285600680170026 0x6124f8c1c513e1 0x61202fc13d00be) (w 0x61250bc0dd11d2 0x4ac50749b99372 0x127c2518458941f 0x286e29d85689433)) (q (w 0xcce19983350f45 0x175a0bbc1770795 0x192a50ec2050416 0x1db400b800d0026) (w 0xb144298182943f 0x288e0b082ab1443 0xb02512c5090af1 0xe141ce4a278c0a))) (q (q (w 0x28ae47a80dc9453 0x1f2a4c7c98f0589 0x1f2e16285fb0f72 0xc62330c6610305) (w 0xc52516c5ad0c2e 0x24f422c4a2f85ba 0xec419f82ea9463 0x28d600480c31467)) (q (w 0xe7251bc2d10629 0x3417547f78fee 0x28ee1d8833f1473 0xb0251ec5f30cd5) (w 0x8145114a3f9112 0x1e5400b89d2840b 0x288e3d48a1893a7 0x36a520c57b100d)))) (q (q (q (w 0x290e0c188e991d2 0x1e52522c57b0f4d 0x902523c4ad0ae2 0x291a524c12f0256) (w 0x14341224a478952 0x293630682fc9497 0x62527c5130485 0x1162528c0c70192)) (q (w 0xbc07f4a538f52 0x1ee41274a55848e 0xb0427f8a578bf6 0x296e06182ca94b3) (w 0xa1c25c88c7058d 0x29460618a5094bb 0xb2c0978541065d 0x7ec4854a5f859e))) (q (q (w 0x237a530c489090a 0x12ac22948df8b56 0x1f2e15687ca88a7 0x90a531c1651441) (w 0x7f427240338066 0x299e3d3886114cb 0x20f6299883d0589 0x13ca534c3e30a91)) (q (w 0x19fc22d899302fa 0x29b61ca82cc94d7 0x159a399c5f30e65 0x26c43414a6f8a66) (w 0x29ce040809294e3 0x23a53ac07b0119 0xd8c2734a7781e2 0x29ee30782fc94f3)))))) (q (q (q (q (q (w 0xb1253ec05901b5 0x12ec22c49fb93f6 0x16417e4a7f85aa 0x932540c3190626) (w 0x942541c2ab02d6 0x2a162eb859102da 0x2a1e1a8834d08e5 0x9e04a80270125)) (q (w 0x50a544c4270785 0x13f44b44a8b8392 0x6260c48486951b 0xc22547c55f090a) (w 0x2a4e23e8a9186d2 0xfa404d800d0595 0x2a5602783b107ea 0x1f6e26585330fb5))) (q (q (w 0x24c254bc61d0d61 0x14b2498c4cb0a66 0x15fc2964a998b02 0x12c429986729537) (w 0xdec4e386ae8ce7 0x2a7625888c4938f 0xe8e27d85010745 0x155422c84fd1045)) (q (w 0x2a4c2b843a38746 0x208e17989908aab 0x206a4c8c2d90629 0x11f4272481b808a) (w 0xbc42394a9f86d2 0x132c2b64aa1899a 0x2a9649e85569547 0x57612281d302b9)))) (q (q (q (w 0x14620e9c4b112fd 0x1144231497f8d1a 0x3043114aa7891e 0x1d2e16c874a9553) (w 0x159a555c48f0a55 0xd5c1ae4aad89a2 0x1f543d984d105de 0xd763f9847286af)) (q (w 0x11344564aaf877a 0x2ace3f984769563 0x208a408c81109e1 0x1944bd482380ca) (w 0x1ecc41986a092f7 0x2ad630883168d43 0x263255bc06511ed 0x215c1d04ab9818a))) (q (q (w 0x2aee226845a90af 0xb1a554c0c51551 0x15a255ec28713e2 0x179a55fc5330fca) (w 0x94c12789b502d6 0x2b061ec839e8bcf 0x1a32561c9ff0a31 0x2b1e28e8ac58f72)) (q (w 0x114428a4ac9849e 0x2b3611082369597 0x245a3a6c74d01ad 0x1fe41ce4acf8512) (w 0x2b4e249830895a3 0x924121822b141d 0x226e44d856895ab 0x91a3ffc7ff0739))))) (q (q (q (q (w 0x294c34748b19162 0x10842bb4ad78a3a 0x1474568868e95b3 0x2b7605d823695b7) (w 0x27fe28f89ff08b9 0xeea56fc4250aed 0xadc4a24ae18f66 0x1122571c5810a7e)) (q (w 0xd9c1e34ae586fa 0xf3c1e243c7878a 0x294e529863895cf 0x2002574c6ad08b1) (w 0xcfc1d8480187a2 0x178c32e845c95d7 0x295e52b82c095db 0x14a2577c2ad0ad1))) (q (q (w 0x21ac30c4af1891e 0x14a2579c2c50bfe 0x1a43304af58afe 0x2bde08e84488cc3) (w 0x2be61e1804f0789 0x2bee06883010791 0x2bf61c783cf15f1 0x12140ba836d09cd)) (q (w 0x3441e54aff8912 0x260457f83c89603 0xc14244804d07a2 0x11643d584f095ff) (w 0xc543da83ba8f57 0x2c0e156824e8f6b 0x19406d4b058442 0x15c45328574960f)))) (q (q (q (w 0x2c262f9884e94cb 0x13fc5644b0b8cd6 0x2c3610f85149593 0x2be2587c1f50129) (w 0x76c2634b118a16 0x2c4e228846683b7 0x15da58ac2ad057d 0x1f7a58bc36106c6)) (q (w 0xa343ee47df8442 0xbfc1c7893e8fbb 0x224e14388929633 0x13da58dc42515ed) (w 0x131a58ec21706f6 0xe4c57c4b1f83b2 0x2c8e249852e9643 0x155a592c21309ed))) (q (q (w 0xa0c11a4b278506 0x2a962588aa49653 0xf0a471c8e301b1 0x5cc0cf4b2b8612) (w 0x2cbe1c983c4965b 0x15c2598c57b0a59 0xa741234b33883a 0xeb61d68466966b)) (q (w 0x94259bc0b901ad 0x5c3134b398f9e 0x2cee3af8013001a 0x29b2416c2b51059) (w 0x29b61e483c5060a 0x205259ec1f709cd 0x14a259fc2b10566 0xdc0ad4b4187a6))))))) (q (q (q (q (q (q (w 0x2b5e2588ad69687 0x2725a2c4b70a9d 0x9ac073409d8136 0x2d1e2be894484d7) (w 0x1ecc3dc87cf049d 0x2d2e2f986349693 0x512544c3931511 0x174c2c885b713a2)) (q (w 0xdc42724b4d8bae 0x1041dd4b4f83fe 0x1a342f987b304a2 0x14cc2834b518d32) (w 0x15fc2f987150e32 0x49c09282510b02 0x11725a9c3830252 0x49c5944b5585b2))) (q (q (w 0x283406b4b298246 0xc1e1c18306941b 0x27ba5abc4cb0e0d 0x2424f7c06911d2) (w 0x11da07ac09501ea 0x2d66094812505e6 0x12c44d588d113ad 0x123c37887030426)) (q (w 0xa2435149d78926 0x147450080dc96b7 0x2d763a4868e9403 0x1c1a5afc30d0749) (w 0x200c1dc4b5996b2 0x1c64563884e9007 0x147c5628250958f 0x2d860938125158b)))) (q (q (q (w 0x16042be8ac70e21 0x942563c127024a 0x1bea5b1c127024a 0xffc5a086d510ce) (w 0x4940c085cb0b5e 0x14ac12b86f10246 0x1a45b08711158e 0x2b1c29582570de2)) (q (w 0x2752433cb610e22 0x269452084af0986 0x1c642128ae3052a 0x1c2c0908127109e) (w 0x2d843888ac70252 0x170c3dc85c50f52 0x48c09280690302 0xe0c4a886fa8243))) (q (q (w 0xbcc33486590776 0x1c0c38386ff132e 0x95c24a84931132 0x1c4443381210de2) (w 0x4860928ac716c2 0x244a094c4950a55 0x1c0e12885f10b5e 0x1c42383c9ef0de1)) (q (w 0x24cc23a470b96c2 0x1c1e12b87068e23 0x84c4d588410b85 0xab4431856890cf) (w 0x49c0928533109e 0xba2431c1210e2a 0x265e01689338682 0x1bc24d5c5f304a1))))) (q (q (q (q (w 0xf4454d46f190ce 0x2d5a4eac70710cf 0x218c1e8852f13ae 0x48438a89d50e32) (w 0x275c5ac47078e0e 0x218e2bf852a8e33 0x14bc1e98b530df5 0x17bc33387190a56)) (q (w 0x1bfc090871516c6 0x95c37841218e0e 0x1c2c09381250242 0x12c45ae851a8243) (w 0x1bc61b48900824b 0x207459446ff890e 0x2d8a383c1210dea 0x2d8a383c7070bd6))) (q (q (w 0x1bd409188bd0fea 0x16045a0470b8242 0xa0420286d48e33 0x2d8c2f5881d046a) (w 0x48437a8123024e 0x1c1c38a870b0df6 0x48e40282348243 0x1452093c03705d1)) (q (w 0x9bc05080e50a92 0x76e1a481da84df 0x19b236ac38f15cd 0x83c52e466d893e) (w 0xd5e20683568deb 0xd5a1c8c3911469 0x2bc4e4435786ee 0x8844d540af8242)))) (q (q (q (w 0x1c1e0a082388df7 0x2182385c93b0739 0x1ecc59c47158afa 0xe2c1dd47f58f72) (w 0x8e24d5c2f31277 0x21d423a423995da 0x7860f181e110eb 0x78e01b846105d5)) (q (w 0x1134230c2f308e5 0x27563bc8a149393 0x10424ebc5011061 0xeea4f7c5d10c8a) (w 0x12cc22c4a1585e6 0x296a51ac50105aa 0x255c1634a418192 0x296e113825092af))) (q (q (w 0x1f043fc88b70739 0x297626e8578916f 0x24e2437c86f1255 0x218249cc48d0952) (w 0x10741e54ac78af6 0x77c0f484f695cf 0x2ab627e8aac83bf 0xf221c6c3d90719)) (q (w 0x29b21ecc043008e 0x54004841f019e 0xcdc25a881495db 0xcde090845d08b6) (w 0x159e29c840b0acd 0x2052594cac90ad1 0x2ce6090840b081a 0x1eb2161c2c30d55)))))) (q (q (q (q (q (w 0xdf400642238446 0x18b434747ad86fe 0x4842c24b538a3a 0x162609085888b0b) (w 0x164a14dc1210535 0x4842c545938242 0x164609085908b17 0xd6a2ebc1210bad)) (q (w 0x4842e9435b8242 0x163e090858e8ba7 0x6aa2d1c1210b45 0x48436141ab8242) (w 0x205609088148d87 0xa4250ec1211439 0x48400242918242 0x2a160908a84800b))) (q (q (w 0x2cfa2f3c1210bcd 0x4845a64b3f8242 0x124c24a87748243 0x205416a8458969b) (w 0x16442e0816e96af 0x2d762c885d696b3 0x1ae25b0c0b90ff9 0x16442dc4a27944e)) (q (w 0xf4454c4b63828a 0x2d9e2c9831c96cb 0x9445b4c50308e9 0x1a342f98b6b9066) (w 0x2c436f4b6d8d32 0x233c22c4b6f8172 0x29b418483c8919f 0x8dc0108b6296e3)))) (q (q (q (w 0xa0456e4b63846a 0x2dce1698b6695bb 0x5fc5bac86b0d65 0x14cc26581650ad2) (w 0x258e0af896282ff 0x2dde25384ad0ab9 0x118c093c12708c9 0x2de625584a7064a)) (q (w 0x18625bdc15f0919 0x12ac254889f12c6 0x2df60af848692c7 0x12125bfc13b0309) (w 0x12a4028c48700a2 0xc145804b818956 0x147c4db81829603 0x2e0e0b28876936f))) (q (q (w 0x19ca5c2c5330f89 0x12e440a4b878996 0x132c33084789713 0x2e2e28184608cc3) (w 0x60a5c6c5730f29 0x217c4b14b8f82ca 0x13e4341867d1176 0x2e46176848a92c7)) (q (w 0x118a5c9c4b109e5 0x6c45a1c4651686 0x20ba5cac4ab094e 0x12c14f4b97855a) (w 0x22ec30c4b99809e 0x2bde20f8af69737 0x1e325cec2d91165 0x20242324b97972e))))) (q (q (q (q (w 0x129c0dd81b70ef2 0x26fc1dd4b9f8956 0x1ecc34c85f3137f 0x15e43ca4ba18d1a) (w 0x12b415282ad1747 0xf444804ba58952 0x1f1427d8460974f 0x2eae11983a49753)) (q (w 0x1e525d6c2ab1029 0x27025d7c2ad1382 0x15e24e0c4a9095a 0xa945d74bb1884a) (w 0x116a5d7c4a9095a 0x2cca5d9c1c70396 0x23b2599c4a9095a 0x2ed625484ad0afe))) (q (q (w 0x174a4a9c2fb12a5 0x14d42a74bb78b6e 0x12a41528ade9773 0x1d7c1c188a29777) (w 0x1a40c24bbd87ee 0x19de1ad8676977f 0xb1a5e0c4cf1029 0x129c2324bc38466)) (q (w 0x10cc2944bc58956 0x242a563c4a9158e 0x35a485c4871702 0x1d7c3748bc78166) (w 0x17fc2d583f707fe 0xab45bb82730582 0x2b1e3c88ac70f2a 0x12ac0db84a91215)))) (q (q (q (w 0x203e40787d09217 0x12b415282ad1719 0xa0c4078b8d8952 0x2b1e56382570e7e) (w 0x23b25e4c21315e5 0x2f22476c4a9095a 0x242c3c18bcb82ca 0x14ac5c68ac70e56)) (q (w 0x1caa5c6c581158f 0x17cc3e84bcd8426 0x2f3e1568b850d72 0x24ac15f8b9f1799) (w 0x121c0af887c979b 0x2b1a5e8c4ab0952 0x2e9c2424ac78afe 0x12ac19584a91702))) (q (q (w 0x272441a84589703 0x2e043c184cb089a 0xf443b684b105b2 0x2e343c883d30ebe) (w 0x20d62978ac70f2a 0x20d43bc83d316f1 0x84c5c348358a5e 0x242c39582ad0f06)) (q (w 0x20d45c6879104ae 0x1e0a5bccac70f2a 0x17cc5e88b81979e 0x1cfc141892b0d56) (w 0x2b1c3ca853316f2 0x5fa5bccb8d0f22 0x1cac15687830426 0x2e343c882571216))))))))) (q (q (q (q (q (q (q (q (w 0x4cc5638795106a 0x5fe5bc8779178a 0x2e540c384871701 0x1de45e2817f0e7e) (w 0x20d4563879516f2 0x12ac2548b8d0f22 0xf4c3a5875e82ff 0x29aa41ac6e9104e)) (q (w 0x1a9435388330c7e 0x2cc2485c44d0d3e 0x124c1958a650866 0x2ef2219c4ad02fe) (w 0x132c4e486630ff2 0x29ac44c876c94d7 0x124c3c184330f2a 0x10ce0bf84950ef2))) (q (q (w 0x24ac27982bb0f89 0x199c3e086790d6a 0x132c25886631066 0xb6457448998a66) (w 0x1d54156875f170a 0x132c44c89c90eda 0x1e4425888ed0f2a 0x12543bc844d0866)) (q (w 0x10ce0bf84930f06 0x10ca535c5351029 0x10ca563c72b0afe 0x13c2219c72b0b02) (w 0x1ea433f84590616 0xab45c286b10d6a 0x1e4425888991396 0x2b1c3ca84cb0866)))) (q (q (q (w 0x12543c18779089a 0x10ce0bf872b0926 0x258a563c21f0499 0x5ec22a84970962) (w 0x12d4259881492c7 0x1f2e3e5879495d3 0x2cc621982131536 0xffc16388350c05)) (q (w 0x10cc1098b7704e6 0x1f2a41ac17f0a46 0x84c598852311da 0x2ce23e5c43302fe) (w 0x255c13c8287040a 0x8164b1853306f2 0x127454c879100d2 0x1f2c219821302fe))) (q (q (w 0x23b63bc8a9b0f2a 0x26d402f8a130b21 0x1ee443585ab0bae 0x19cc2fd85ff09a6) (w 0x9e41438baf058a 0x2d943c8853312ae 0x2a6c3ca88ed0eda 0x1de42198213093a)) (q (w 0x20d4102879091db 0xf44523876d00d2 0x5fc24e88ed0a46 0x1f2c20484330426) (w 0x15fc53242058ef2 0x1982291c32b095a 0x10cc10982f302ca 0x123c3c185230f2a))))) (q (q (q (q (w 0x5fc3e58409040a 0x1e44156883c8cc3 0x84c330876d16ca 0x148c3ca87830866) (w 0x10240bf8205091e 0x28ac16342058f96 0x1f343e786888867 0x228a291c2ad1016)) (q (w 0x23ea330c54f114e 0x22644e547cb90ba 0x140433284608f9b 0x132c47d87cb0d66) (w 0x2ed43ca47cb85e6 0x20d63fc874a8f9f 0x1ba4163875f0bfa 0x2ddc1ff827307ee))) (q (q (w 0x21760bf82050a4a 0x1d2a476c2ad14c5 0x1d7a4abc5e5104e 0xab4110840516c2) (w 0x6c412b873f0542 0x2ddc13987cf0376 0x6c60bf82050a4a 0x6c4395821310b9)) (q (w 0x1e0c03488ec8543 0x84c1508779091e 0x1f3c0bf81b10e56 0x1e0c5e7873e8363) (w 0x8140bf849304ae 0x8160d887910f9e 0x162a150c2c31255 0x1ee443589b500be)))) (q (q (q (w 0x28842fd85ff02c6 0x9e414385d3058a 0xab433984d30542 0x1274247877900d2) (w 0x6c43c8853302fe 0x81439582130f9e 0x2e145ba861882ff 0x217610982ad02ca)) (q (w 0x1e0a303c6071709 0x814395817f10ba 0x5fe3e781b10f22 0xe820d8c04b0611) (w 0x4cc234420585b2 0x117454584588f9f 0x164c30582e092c7 0x2e416c87528c17))) (q (q (w 0x291e16c8a289443 0x82e09b820b0309 0x286a531c0ad01b1 0x5fc5cb4a8b8552) (w 0x21ca598c72b0426 0x1a643028b758426 0x134427b4b778a42 0x2e06034831896f3)) (q (w 0x162a5c6c3ff0dd1 0x13e25cac5d302c6 0x84c15f4b978426 0x12a42568bb0976b) (w 0x2cc45d8c795054a 0x148434c8605058a 0x1cac109817f0f1a 0x14dc13d85508e57)))))) (q (q (q (q (q (w 0x1e542be8bba9663 0x2d243464bbb855a 0x2eec0bf878d0a3a 0x15f45994bbb8f22) (w 0x1f54564856a977b 0x5fc3c6851d0d1a 0x1db45de8795175e 0x2ec22b5c7911776)) (q (w 0x1a345a4856b0a46 0x2ec60bf878d0a3a 0x1db25ddc53311f5 0x2f325decbb1175e) (w 0x24ac39f87790922 0x2e7a5e2c72b0f5e 0x1cfc2f087790922 0x18143958bc50506))) (q (q (w 0x1a3c3e086990b3e 0x2e7e0bf878d0a3a 0x1de45e2c2d915ad 0x9340af84870922) (w 0x12a45cf84ff09f6 0x147434c85f30956 0x936395817f0f1a 0x12b41c78b0d049d)) (q (w 0x4144c04b0d8956 0x1c07f83090876 0xc941748031006a 0x46c4e08b330656) (w 0xcae2268bc4864b 0x1de63bc880908d1 0x1cfc37483250656 0xb0413982830512)))) (q (q (q (w 0x181439584ab094e 0x2c343af824d0f06 0x1e3428e86990be6 0xc960db81bb02fe) (w 0xcae143820f057d 0x1e7c192c3250f29 0x15ac28e868d0faa 0x5fc3c68bb10eda)) (q (w 0x2cc5c6456b977a 0x1a642d8879101ae 0x1ba60bf878d0a42 0x1d7a3cac2f50b15) (w 0x1ba63c886e907ee 0x20523c8c2ad0d45 0xf448748098412 0xb443bc4981807e))) (q (q (w 0x6dc5dc8a290962 0x1cac25584a70376 0x27c42eb41b78dd2 0x13e429b8ac903da) (w 0xccc25b88b709e2 0x26042c8858b0c42 0x2dc1dd80db06a6 0x17cc2b5849d015a)) (q (w 0x1a343d986990b62 0x6dc1c186950cfe 0x1a3c3fc87c10e7e 0x5fc3c686e90a42) (w 0x148434c85b101ae 0x6de0bf878d0eda 0x8940ddc5a30b79 0xa94160449d82de))))) (q (q (q (q (w 0x12ae2048ba4894f 0xb044da82890009 0x36c00e89810956 0x17cc302856b01ae) (w 0x1a343d986990b62 0x5fc3c686e90a42 0x1ba20dbc76d036e 0x2e8c0bf878d12d6)) (q (w 0x12b414182c1054a 0x18142b584090952 0x1e3437485210d32 0x2afa0dbc1b702fe) (w 0x9343af44a98996 0x9365d786e9161a 0x9343c18b850649 0x1a6434685f30faa))) (q (q (w 0x1e343748baf0a36 0x5ba0bfc1b702fe 0xaa42eb41b78376 0x257c3e2424d855e) (w 0xc961c188b6855f 0x11d2255c15f04a5 0x5f443b44ad89f6 0x5b44a9456b857e)) (q (w 0x7940f684748dd3 0x1cae16d83a483db 0x13da39fc30d0739 0x18923afc359069e) (w 0x154a3b6c0c50182 0x15f43d347798512 0x1b941ff87868f07 0x21de25e85508f1b)))) (q (q (q (w 0x6024a9c7f90409 0x15e02b83bb0082 0x18ba0c0c5370aa1 0x984342495f8b62) (w 0xeec18680d89383 0x94a4f8c3830742 0x246a586cb2908e2 0x1a62599c49f094a)) (q (w 0x1d0a5c6c51f12be 0x2e8e4528b9f87fe 0x103429983250639 0x2e410243258816) (w 0x21de1438876974b 0x6020bec17d1325 0xbbc5b3499384f2 0x840c24b6785b6))) (q (q (w 0x128c3424baf803a 0xd542784bb1894a 0x1ec0294bbd869a 0x60c0f484f480a7) (w 0xffc3714bc5840e 0x2f4627f854e979b 0x2d9e16982f516cd 0x2f4e17a805b0629)) (q (w 0x1f3a5eac4c302b5 0xd3c18947cf895e 0x6f60bf81bc869f 0x1652432c17f10c9) (w 0x5fc14b459582fe 0xa4e0bf8292852f 0x9b2434c17f10d1 0x5fc14a426d82fe))))))) (q (q (q (q (q (q (w 0x26960bf89a4852b 0x4a006c17f0019 0x5fc00b401382fe 0x1a2e0bf868a802f) (w 0x28e251dc17f1475 0x5fc54a4a3982fe 0x5fe0bf87ac952b 0x1a123d6c2250d09)) (q (w 0x7240a346858496 0x1eb629b87ac97af 0x175a5ecc00d0ca1 0xc3c27c4bdb8556) (w 0x2f7659f89ee861f 0x18a250cc2d91431 0x6ac3244bdf802e 0x5c009864e8c93))) (q (q (w 0x14242b84be1801a 0x2d461108b5097c7 0x28521a7c353069d 0x4c5ec4be58fce) (w 0x9125f3c01717b3 0x188a5f4c12f0256 0x6f25f5c00d002e 0x13fc11a4bed856e)) (q (w 0xeec3fc873e97df 0x1a642d880db0706 0x1464347868d0f66 0x2fc62488b128e7f) (w 0x2f7e006801317bd 0x1b625f9c0b90e85 0xbd41dd4bf58512 0x2fe605c873897ef)))) (q (q (q (w 0x15da52ec2b714b9 0x12c422f4bfb8992 0x2fc60a78bf097fb 0x5125ffc0810119) (w 0x4c00c4c018b6a 0xf7a601c00d002e 0x4fc11a43df8a6a 0xdfc5ef4c0584fe)) (q (w 0x4c5f54c0786fa 0x302626784f697d7 0xaac417c209105d 0x30360f2816e9817) (w 0x44252dca5b136a 0x2dca607c1130092 0x2dc2c94b7385b6 0x7f408a4c11815a))) (q (q (w 0x305626985689827 0x8d2589c14f1625 0x134c2794c178392 0x306e2df86209833) (w 0x122260ec1c70289 0x307e24986ff8dfe 0x30862448637090d 0x2cc3754c238926)) (q (w 0x1f8c3f98a14984b 0x28523f9c73b0d7a 0x294e258844d14a6 0x14ba613c49510c5) (w 0x2cc3774c29892a 0x1df44d3845c9857 0x14cc14488c0985b 0xb6403289c69183))))) (q (q (q (q (w 0x30be5a78112938f 0x24aa618c4930a55 0x19436747d98fb2 0x30d602180d29867) (w 0x19641d08bf71821 0x17ac2f887f9064a 0x29c4124c378706 0x30e612082430266)) (q (w 0x9cc61dc4b108fd 0xe8261fc383187b 0x29c02a8c4191c6 0x30e2621c249033e) (w 0x93c10f8503187e 0xe0c16c8523186e 0xdfc33a4c39855a 0x9cc23f4c4586fa))) (q (q (w 0xeec101830e88ff 0x1ecc33f819901b2 0x18c402680430b62 0xe8406986350c56) (w 0x4cc12480a70136 0xe0c2588c3d0b36 0x20b2187c2d90766 0x281a416c1bd110e)) (q (w 0x197408a8459054a 0x18d4318807b0be6 0x29c06083a10ea2 0x4cc61e879d0492) (w 0x12c44e3859b0d9e 0xb641c1811b084a 0xe823cec73f0f32 0x311e1c18c3d91de)))) (q (q (q (w 0xc3e61c830f0f39 0x30ea3cecab30775 0x30944784ab38706 0x2aca61dc3831873) (w 0xc3c39f86eb0512 0x2ace05388f0861f 0xe0c624c3ff1871 0x313639f87971897)) (q (w 0x2f961c18be51145 0x662187c30f1899 0x7ec0fb8115186a 0x143452e8579169e) (w 0xadc0a7869d048a 0x3b460787508d3b 0x109434e80c1018a 0x1c4c149811b056e))) (q (q (w 0x16bc32c89f081db 0x1a762f585f10ff2 0x3ec35587330489 0x9cc3cc82ad1332) (w 0x53c1d980ed1876 0x2acc12440ed9876 0x1dec0a7838301da 0x2ad2076c30f0e7e)) (q (w 0x93a07dc35705de 0x7cc08a430f8d3a 0x3b60768c4c8e27 0x1cce24984dd151d) (w 0x27da416c2931059 0x18c4413865d0d52 0x131a559c8a30962 0x24cc2324ab58682)))))) (q (q (q (q (q (w 0x11642748312981f 0x1a0a626c9c9186b 0x2cb43ba4c4f8c0a 0x1a1c3554b2d969a) (w 0x3146299892b055a 0x252c4e54c538f0e 0x9cc10f8c5305e6 0x93a4a5c249048a)) (q (w 0x18c461b865d1416 0x12c415683a10a46 0x282e1c1878705b2 0xb64179895b0741) (w 0x252a4adca0b0706 0x29c4ad494b8706 0xab45c2494b9296 0xbcc1dd86590d6e))) (q (q (w 0xe0c4a5877d0eea 0x252e1568a568cb3 0x9241228273043e 0x1540af819e92b7) (w 0x17cc15680d904a6 0xb641d086350b62 0x29c07684930706 0x154a4adc65912b6)) (q (w 0x93c2f58a0b8f82 0x9241228273043e 0x7dc2454c538a66 0x9040cd80470526) (w 0x1db410f815f165a 0x1a74371824f04a6 0xab462980a71182 0x124c4ad877d0e0a)))) (q (q (q (w 0x3b41c1865908da 0x230661f82488cb3 0x30f24adc5b101ad 0xb641c188c1014e) (w 0x185c3338c4c9183 0x285431c863d0f52 0x23043c3844d05e6 0x942460c38305b2)) (q (w 0x87c0af83a11696 0x9241208c43014e 0x1e6c37c84b108fe 0xe0c460849310c6) (w 0x2306152894488ff 0x91410f850d049e 0x2cb405388ea965b 0x285417986410be6))) (q (q (w 0x1dfc2bf8863169a 0x3b41c1865908fe 0x18c432e8a9c88ff 0xb641d088270d52) (w 0x2a76608831c8cb3 0x19ec12981df02dd 0x117c32f87a90be6 0x170418e84b306f2)) (q (w 0x30442c882ef0816 0xe0c5fb83bb0f42 0x2dc056830705b2 0x93c2818c2c965b) (w 0x190431c85f30f52 0x18d428186869697 0x2cb41d088250d0f 0x218c3cd82ad1696))))) (q (q (q (q (w 0x166c18387870926 0x3b40bd838305b2 0x1f12183c47f0266 0x2552596ca1510b6) (w 0x2d645fb82f500b2 0x87c121829303ba 0xe0c61b8253049e 0x27d40b48b389697)) (q (w 0x17cc3e0832b04a6 0xeec32086390c0a 0x2d2c1698b6716e6 0x148c206840b165a) (w 0x2b405b86e3055a 0x5ec1c180a70166 0x134c5ac41698a66 0x3645fb856900c2))) (q (q (w 0x18ac2d887b30faa 0x22743204b4b8c6a 0x2d9c5b983bb00b2 0x94c4da8b4b0742) (w 0x148c34e840d0816 0x14cc0bd8383055a 0x179a0b4c16912ba 0x227612a832b02da)) (q (w 0x25144d0850d11e5 0x2dc44e82a5084a 0x17cc30282f3014e 0x285431c87c10c82) (w 0x2d3417988eb0706 0x5a43bf857f10c6 0x4ac07683070efa 0x2cc623416988fe)))) (q (q (q (w 0x94c27f8b4a860f 0x17cc15689b5049e 0xc1c3c6447f8c6a 0x160461882d90a96) (w 0x22760b480ed17ca 0x2f32479c1c109e5 0x25743ba4b4b8166 0x2d2e5a585811862)) (q (w 0xbcc3e584fb155d 0x22745a547cb8996 0x11920b4c0ed02d2 0x11445898595132e) (w 0x2ad22cac14f092a 0x119c232889d83b2 0x53c24a897d0492 0x119401a8932932f))) (q (q (w 0x25243c4403588ce 0x24ce05383830f0e 0x11dc0af88cb033d 0x190431e85b10cce) (w 0xe0c49982f30776 0x25e413980a7029e 0x309c4cb80350896 0xe6c2ca814f092a)) (q (w 0x5a424a88290b02 0x5b412a40ed81da 0x2a5c50d416985f6 0x15a212ac53b044a) (w 0x1f5429dc24f09fe 0x5240de45958be6 0xa4c12182490452 0x24ce4c080da9197)))))))) (q (q (q (q (q (q (q (w 0x44a4a4c2ed0775 0x5ac23a499781c2 0x12dc5c44475899e 0x124c529873a952f) (w 0x148c61b825294a7 0x67c0af8aaf855a 0x1af44aa8a14833f 0xff400b4ab58e76)) (q (w 0x4cc2cd4b4b87da 0x294c4318745033e 0xe0c39f87410e86 0x10ec591419f81da) (w 0x67c02a8ab51862 0x1cfc3a08739116a 0xc9202ac38301da 0x5a403086390b26))) (q (q (w 0xe0c39d8ab5142a 0xab42918c37136a 0x13c0258c12833f 0x24d46118c1f090e) (w 0x57c08d819f08a2 0xecc1838aaf0db6 0x1d142918409092a 0x3b439f8741184e)) (q (w 0x2dcc2f989b48097 0xe0c50a81690c82 0x5c4273848482d3 0x296a183cc1f1202) (w 0xec5b98c110d3a 0x1144434831f060e 0xc742df81690e76 0x12c16882d30c42)))) (q (q (q (w 0xab4291840d0816 0x12543a1817b0766 0x1cfc3a08c270e8a 0xe72025c0ed00aa) (w 0x30d43f940558cb6 0xe0c39c88b5089a 0x185c09486bd0e76 0xeec31c863d0f52)) (q (w 0xe0c2c08c310d7a 0x1cfc07687410096 0x3b60ef8b588097 0xe0c0efc2d91565) (w 0x13e41a884f2860f 0xc1c6248796864b 0x95c39f877b0706 0x1f9c5fb43518096))) (q (q (w 0x11722cdc3831146 0x15232dc39d0d0e 0x1682343c5eb140e 0x94a2d0cbf700b2) (w 0x17cc33f85e701da 0x1c2c31a863100b2 0x3b605b80ad073a 0x85c2f3c8df01b5)) (q (w 0x6fc07647e780ca 0x11941ba82d1098e 0x124422884491626 0x2cb42c187850236) (w 0x5ec1c1855f0a66 0x1fce39f854b029e 0x237e0cb81950129 0x14442638299048d))))) (q (q (q (q (w 0x2ee2529c46708d6 0x1aa44f782c509de 0x18d441383790c0a 0x3b637a839d01da) (w 0x237c07682d114a5 0x1f9c367837d0106 0x152c0a7817b0236 0x1fcc1a580a704ae)) (q (w 0xe0c1f683fd0cea 0x3b612b873f0812 0x13fc24884511151 0x1a744ae824f0f0a) (w 0x1cfc61d814f01da 0xe6c12b83b307aa 0x175c2d0859081db 0x2b405b85a18dea))) (q (q (w 0xa9c15588f10706 0x22c2076c38301da 0x16823f9c21f09fe 0x27d43f9824f0556) (w 0x2b405b85f30f82 0x1a4c3208639014e 0x53c1c180ed0f42 0x1cfc1ff8c2481db)) (q (w 0x114401a82468d27 0xa743c2821f0922 0x1a7461c895d049e 0x1a4c0a783830736) (w 0x2d1a349c73f0f2e 0xa9415687990a7e 0x1a4e39f87970d26 0x15e23d0c2090589)))) (q (q (q (w 0x3b434947f389c2 0x3b6025825706a2 0xd465fb82f512a9 0x304418e82ef0f69) (w 0x50a349c38306a2 0x94c32d816f0346 0x17cc32e85b90b82 0x166c31a86310b22)) (q (w 0xe0c16c8be51146 0x166e08d84488347 0x5ec05680b70345 0x170651680da8347) (w 0x1ce41c181a311e1 0xc1c3a141a381da 0xab43a28425148a 0x1d0439c81a3054a))) (q (q (w 0x25220d1c0ed0e7e 0x21a232dc9350f66 0x14fc4a248b185d2 0x18ac0af865a91bf) (w 0xe0c1ce8aaf033e 0x30420cfc73f0e82 0x61c4618c1f0076 0x11445538467095e)) (q (w 0xb4c0b4831d0e76 0xe0c299819f05a2 0x10343a081a3092a 0x12c076871f0816) (w 0xc5a025c3b30e7e 0xffc452419f8c2e 0x3b40258ba28cb7 0x5a423f839e8097)))))) (q (q (q (q (q (w 0x1c7c205840d0706 0x12c3a6804b02f6 0xbb449a86bc8097 0x1ecc12983bb02be) (w 0x5a631a862b0be6 0x1af4264835d1429 0x112c22885710e76 0xff4434435d8a12)) (q (w 0x5a42a5839d05a2 0xd745cf84950706 0x15fc1c188a5084a 0xe7c39f87410e8a) (w 0x1d041c1804b02d2 0x12e0d180ed0e7e 0xaac15383830b41 0x15fc4a2853f0e86))) (q (q (w 0x2b41568745054a 0x1cfc3a0804b016e 0x1ccc4d2416981da 0x2574454873b0296) (w 0x14c429f874302d2 0x15fc4a284250a12 0x12c15282ad0e8a 0x1d0437b81a3092a)) (q (w 0x20a2025c0ed0e7e 0x136c38a40ed892a 0x68e16c805482d3 0xff41f68b4b17b1) (w 0x36c03286c086bb 0x199c5c5824e88ff 0x2854320863d0be6 0x202c42d83b68b43)))) (q (q (q (w 0x30621dbc40d05de 0x16406c47338412 0x22a6264848a90b7 0x15a415f84eb1235) (w 0x167c3ea85fd0d56 0x13ae11b85dd103a 0x15e2461c4db1201 0x6724a4c115169e)) (q (w 0x27c24a1c14b1286 0x17943d985af104e 0x1d4a4aac7af0bba 0x2e44aa4753804a) (w 0xa9c5d649558506 0x28b60e884c693e3 0x942529c3991595 0xad44574aaf82be))) (q (q (w 0x19410b8432915f 0xe0c05c88f09567 0xbb44544ab58096 0x2c4e2f5824e9153) (w 0x93c12885bd1819 0x2d1e04081bc965b 0x2d3610d82190379 0x13e25c4cbb70289)) (q (w 0x2d725c5c5d70412 0x2f6a5cfc2a70556 0x130c4034ba3854e 0x2b744668b36900f) (w 0x17cc5824bad8442 0x57c176888e97b3 0xa7a5edc487090a 0x304e26f836d06e2))))) (q (q (q (q (w 0x1e9a60cc50308e5 0x15ce29f857306da 0x2e22378c6f114c1 0x201c4d24b89838e) (w 0x1e9e3d382b7052a 0x119a042c0850379 0x1222403c46317aa 0x30743d749a5809a)) (q (w 0x1fe44514bd5917a 0x22a60af88a8983b 0x23f25f6c2b517d9 0x125c57a44e589ca) (w 0xcd619a866c91fb 0x2c22336c2ed14c1 0x1c4638886b90a06 0x14aa611c0070de1))) (q (q (w 0x1f4a613c48f04b2 0x15cc27247d3904e 0xffc5d686d889cb 0x201e1748806975b) (w 0x1a42194c2d800e 0xe0c471839e8867 0x88456e48e380d2 0x30de05c88e2986b)) (q (w 0x2eb206fc3dd01bd 0x1a46204bad986e 0x30ee16c83831873 0x160461d8c270e71) (w 0x309e32d8bad0e3a 0x309c32d895d0e75 0x13345e0465b975a 0x2f0609a8234975b)))) (q (q (q (w 0x1f1a613c3ff0dd5 0xf9c1cc4c3d89b6 0x16c0c140a38146 0x232e5f488ca87cf) (w 0x2a5a609c4db1825 0x127c5744a97893e 0x2eb62508bac95d3 0x296a0f0c16b03c1)) (q (w 0xddc07d4a5b8006 0x956158825481f7 0x23c2158c9eb066d 0x10943d343378706) (w 0x27ae026810e8f4f 0x1c4626587111545 0x2dca5cdcb9b0c35 0x22ec3d989b500ae))) (q (q (w 0xe0c34186790be6 0x26d45fb8b7280af 0x6142e187b90f66 0x4cc02b8b970622) (w 0xb442318467095e 0x12a02bc2130706 0x1e4c55a4c3f8e7a 0x310e03280dc9883)) (q (w 0x1362623ca3d08ed 0x14e440a46778cee 0x1e74281888e9893 0x18e03185e68f3b) (w 0xde45c08ad10c25 0x1b5a02bc0570d26 0xadc3f946938166 0x136c54744318862))))))) (q (q (q (q (q (q (w 0x1a1a3f9c451091e 0xb642ae8c1d095e 0x58411285d28d0f 0x1714129824f0416) (w 0x16c1a84a8f8bd6 0x162c60e8a8e80b7 0x1b9c37182d900b6 0x2dc05980ad00d2)) (q (w 0x16e1ff82ad0706 0x16c1a8c0b30db1 0xcdc1ff8c2b07fe 0x26260b2898880b7) (w 0x1c7c07d840b00ad 0x26243728451091e 0xe0c05986e700d2 0xffc6158351055a))) (q (q (w 0x1a1a02bc05b066e 0x251457182a5052a 0x2cc371853f0b02 0x16e1ff86930706) (w 0x16c1ff86930f4d 0xcdc32d80570b02 0x16e389829e80af 0x1f1202bc0571895)) (q (w 0x16ac499465b895a 0x17ec2ff87b90f66 0x2e461f80568d0f 0x2cc3724337866e) (w 0xb6451186628e27 0x12843c087771392 0x16040768c31156a 0x15e02b833704ae)))) (q (q (q (w 0x3b6107820906b5 0x15e39f80571895 0x285a19bc1e916b1 0x28da38fc0690276) (w 0x1842c8498985da 0x40c0bf808e9447 0x20c08a410381ca 0xfec59d4a378846)) (q (w 0x7cc0de4a8f87d6 0x30c61bc84f0983b 0x1941bd819f0b59 0x124c38c419f9886) (w 0x30fe1ff86de8e33 0x46c0814c4b87ee 0xa142eb410380e2 0x12cc6184c4d84ee))) (q (q (w 0x1882618c567063a 0xee43618389146a 0x14745ec869898a7 0x13245c88ba097b3) (w 0x12ac3ea8b290a3a 0x2e464bf84ab8f72 0x16f41c58bb10b45 0x71c12f816f16b2)) (q (w 0x2b340f2801f1302 0x1ecc3e8825101b2 0x1a342f985b10b3e 0x88440c851d0d32) (w 0x200e4548802803f 0x2c12454c37d1675 0x35c2d38c558f72 0x31662c088de98af))))) (q (q (q (q (w 0xa941fb87610eca 0x35c2d387b90fa2 0x315e5068c5700ae 0x315c3a087190e69) (w 0x1d8238cc057141a 0x1d6262bc05707ee 0x1c8424782130e3e 0x315c2c089510a56)) (q (w 0x15c506871904b2 0x1d0412c89508e3f 0x1c7c02b8735141a 0x124c12c47198e32) (w 0x2f0e5e181848e3f 0xcbc00980170591 0xb8262bc2e705c6 0x4d409042e18c12))) (q (q (w 0x16bc06d41218276 0x23a647481848c13 0x16bc47386031785 0x84c03480db0b5a) (w 0x1c640588c4a9787 0xfdc39a471980ae 0x317638c805718b7 0x23a090c2210241)) (q (w 0xbae1758031005a 0x23a62fc38b0771 0x12bc4a34c6180f6 0x318e1408c4a928f) (w 0x319606b88cd1599 0x147a40fc221103d 0x16a406d4b6d96da 0x248e491831698cf)))) (q (q (q (w 0x311a490c2211241 0x223e44782510a02 0x223a557caaf0911 0x45a3cec79d0a0a) (w 0x1172044c0890846 0x2b3208bc13d05ba 0x8945ae413d8162 0x594179879c911f)) (q (w 0x1a841528bfa988f 0x240e481862e97f7 0x5a2634c32f0599 0x21c1b941698842) (w 0x31b617988b298d7 0x1bda637c0a90b15 0x83c5d14a499492 0x1f8a638c2c70582))) (q (q (w 0x126217cc4cd05f2 0x4cc234846b08a2 0x13e40c282d1095e 0x19e10a8067130a) (w 0x82410acc4d18e1 0x23fe0af88fe8933 0x31c462682ab0f41 0x26161778c528f43)) (q (w 0x1b6a557c2ed155d 0xed42394c53880a 0x9422c43b58a02 0x59c012860a98e7) (w 0x227c30c818506f2 0x182e0578c4c82cf 0x1f5459485630d09 0xab45868ba08ac7)))))) (q (q (q (q (q (w 0x1a343ea86990be6 0x28be0308a2e8d0b 0x85606b80af0429 0x132c41987d51751) (w 0x1a842b283bc961b 0x14843468ba10f66 0xb5c03083149753 0x10444f786450b12)) (q (w 0xef41c484a106b2 0x20cc37483bb0d42 0xb5e3d989ab05e6 0xd6634b88970d1a) (w 0x148434286458a42 0xa465d982908d0b 0x12aa374c9850779 0x24142c844ab855a))) (q (q (w 0x12ac4bf4905815e 0x26163e5873092ff 0x14141da8a3d049d 0x31d66238784947b) (w 0xb0263bc23118b9 0xab42f34c79989a 0x1cc22f3c21300d2 0x84c48a4c7b855a)) (q (w 0x8e4282882498fb 0x2bd211cc13b05b2 0x211428d482587a2 0xe3c1e683c2908b) (w 0x128c250847298ff 0x89454b85508947 0x2e560b08b949903 0x13ae299822109d5)))) (q (q (q (w 0x2aec4e4813f1759 0x18e431e87a90cce 0x60427e85350776 0x29fc17984b10aa2) (w 0x9424e4c69f0cae 0x88405580b5172a 0x121c48684849907 0x299e2be8a66921b)) (q (w 0x321606d80590429 0x1a643028c878b62 0x85c1634c898a32 0xae60fe82b89917) (w 0x323609781310a29 0x323e39a80570e6d 0x32461fb80570c4d 0x2822649c7a91411))) (q (q (w 0x15c37e4c9585b2 0x2cea64cc701192f 0xc2264dca1f00ae 0x2b9264ec35f0026) (w 0xbfc2424ae58836 0xa3409e4c9f89b6 0x36c00e80d6827b 0x5b417d879c9943)) (q (w 0xa1c13c8b3885f7 0x26d465085929947 0x17ec2ff87b90b56 0x2af44fa85d2994b) (w 0x1e0e20e8782957b 0x329e228848f0909 0x1ea4332817d08b5 0x132c49886b10d66))))) (q (q (q (q (w 0x5f6258844d1776 0x11da498c28b1781 0x11de06d803d007e 0x36c112803d16b9) (w 0x20bc12782531942 0x1a642f989b50b62 0x1f944e6482f8a3a 0xb2c16683c28fcb)) (q (w 0xab43c18642939b 0x14cc1504b5d854a 0x2b0c4624bbb855a 0x19a3fdc7fb0d4a) (w 0x19bc25f406786f6 0x123c23344bf86b6 0x14dc29a8a968cdf 0x272622689c89587))) (q (q (w 0x1ecc350888b0779 0x75e01681d69117 0x28525e0c2210ff9 0x169c40e87b30fc2) (w 0x1f8605880d70b52 0x1c72091c2830245 0x32a639a88b51702 0x32ae11c85010409)) (q (w 0xcba656c3f7191d 0x2d9464c4caf87da 0x15ec2724c9992a2 0x29ae0c08a6a89cb) (w 0x32ba658c38f1919 0x4437f4caf87fa 0x32c237fc131025a 0x1fac2074cb18a7e)))) (q (q (q (w 0x32ce20e87148fd7 0xcba65ac2ad1651 0x115c2ab4cb78676 0x2a1c178831288af) (w 0x32e61c9832e950f 0x11e60b682f708f1 0xe7a65dc35f0611 0xa0c5244cbd951a)) (q (w 0x4ac4424cbf84e6 0x221623284c70262 0x297a47cc8f9048d 0x5424682ff1972) (w 0x4c409680110016 0x32e6623862294bf 0x44005801504ae 0x325e1fb8c969983))) (q (q (w 0x4c409581af1109 0x32e06583b0910b 0x330e37b8a51048d 0x1e8a655c0b91955) (w 0x1bda662c2d3096e 0x29c05c8693166a 0x285a349c12b025e 0x139438d4a178426)) (q (w 0x13960d982a5055a 0x1b5a472c8e50775 0x331e0588b3587f2 0x18da664c41d1211) (w 0x24d42438ccb95ea 0x332c2444ccd891e 0x6cc098812d090e 0x32dc4b04ccb87a2)))))))))) (q (q (q (q (q (q (w 0x15c41e285430202 0x15fc20e85770f8e 0x14044a94cb787a2 0xb6445988cf0c26) (w 0x91c0538a510dfa 0x4ac09782730512 0xa84467c0690022 0x32dc38d82ad0a66)) (q (w 0x84c25886810dee 0x1c5c1fd8a5e8543 0xbb454982ff0542 0x189466584930c46) (w 0x4c40d983d1199a 0x440058015025a 0xe0434988f08543 0x106c63f83c30dfa))) (q (q (w 0xcba349c1b309ce 0xfac34984db07f6 0x4b4098848d07a2 0xa2408d86d6865f) (w 0x27941234693858e 0x4ac097855704e6 0x16c434086f70962 0x2e4c341867b0f82)) (q (w 0x1c5c03482130992 0x188c150848d065e 0x33343128ccb0926 0x6cc098812d07a2) (w 0xa86008800b002a 0x8546098caf0dad 0x18640b081630d26 0x18142d888bb01a6)))) (q (q (q (w 0x188c1098b930d06 0x189426482a10e1a 0x4b409881b3199a 0x307c008800b002a) (w 0x4409681310542 0xcbc64b8716865f 0x912197c2a10e02 0x13cc37b867b1376)) (q (w 0x1c5c16c84b10d02 0x15c1c182130c4a 0x1bf4311848f0a4e 0xcbc1e98c1f0dfe) (w 0x4b4095812f0992 0x4400580150262 0x194a197c2a10e02 0x9144e382a301ea))) (q (q (w 0xf4c29386fd1492 0xdac0dc812b025e 0x1bc246890106be 0x1bdc0d781b3043a) (w 0x1c0464b87170d02 0x188c24786250542 0x4c419784870926 0x54008800b025a)) (q (w 0xe0c16c87b481eb 0x31c15145278e02 0x4bc0d78a49048a 0x254e37b81b90256) (w 0x149422488c70d25 0x3d4293862712a6 0x12c434086f7119e 0xd9c38b821300d2))))) (q (q (q (q (w 0xd7c3128c970c46 0x123c24982ed1202 0x1c041978487091a 0x54098812d0542) (w 0x1c6a07ac0110016 0x84c0b2895911fa 0xf4c4a982570c46 0x2c00a80f50c9e)) (q (w 0x8c438b84550022 0xf446608700825b 0xa8c06682468543 0x2c0978015035e) (w 0x23f2197c1b90256 0x5944ac871b0542 0x115412b86230426 0x2c00a80f50c9e))) (q (q (w 0x1f6427942a18022 0xd9e25884cb0a66 0x218c380804b092d 0x149e118870d10ce) (w 0x1a4e352863f1929 0x149c38d85331256 0x4b437e82a1197e 0x5407a864f08aa)) (q (w 0x1c5c25880110016 0x3d45e7864e825b 0xa86008800b002a 0x1ebc2f1865d1929) (w 0x2c00a864f0506 0x222c4e445278022 0x32341c7870105e6 0x12c429386270506)))) (q (q (q (w 0x1c6c2bf80f50c9e 0x54008800b0542 0x167c66382368543 0xa84298892b0d56) (w 0x3d411085270c4e 0x2c00a82830962 0x1c5c09686510022 0x4b6008800b002a)) (q (w 0x194414180b90865 0x2c37e82130e2e 0x25a150c0150022 0xce617483430672) (w 0x131c0ed833d012d 0x149e08f833908d2 0x21ac3ecc1650c31 0x193c49688c78bfe))) (q (q (w 0x149c329821301ea 0x1bc31182a1065e 0x6cc4428495043a 0x4ac098812d0e0a) (w 0x440058015035e 0x29c0b283be80df 0xa840378273048e 0x3d4327812b025e)) (q (w 0x221424a86230426 0x2c00a812d0e0a 0xa24661406f8022 0x4409782730506) (w 0x231c16341b38256 0x188c10980f50c9e 0x1bc0d98885092a 0x5438b812d0e0a)))))) (w 0xfdc037c0110016 0x25b 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389360799403214108672004),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,4464571480832016187412),(19,7674638256168252850309),(23,125355601207437),(25,846777897163571333),(26,8560320698774942154901),(37,761166616981053492),(40,1071984270166999175),(41,7305658333200229924999),(42,3984951637365402255428),(43,16979255381),(45,9371945885879246176398),(47,1333121018260430853),(49,34088082022417),(51,911223011752837792167079780369),(55,16913473699),(66,837764099563708551),(68,932349588215644310),(76,15237379927543069704211),(78,999887088206897294),(80,12081062043),(81,117661972979867),(87,222653050953734),(101,534854480019694073211467743364),(111,1270067325613342747),(118,224857241894961),(122,16711999651),(125,69824827482120),(129,5792975780109901430917),(139,1603336999258103813),(144,6287809437951726278513988089298948),(145,563016477431971876),(146,68727597735972),(147,71335183677961896250147013),(148,1153058409173942441),(150,16711852195),(158,169333179719709),(161,10773132750418941878276),(162,10773348923201055662084),(163,10773348927599370608644),(169,828761848849604741),(173,810742502202318980),(174,68915560935102388437680260),(179,446499648925451108525249122385554298781704),(180,140204712976591),(183,10847144907794660253702),(187,67103316034428400521511079),(188,126455515504774),(190,4686036001307275018281),(191,119860794368133),(192,1711436585125773371),(196,75264413966151874183225470),(207,4697784337),(209,486444291670581330),(213,1806001728584532012),(216,126457663250575),(219,262474118076930293647676858374),(221,1328620168083259436),(222,102266259734690),(233,572025878931439664),(235,623993417214851918167220232325),(237,16913375373),(239,68726255427666),(240,1612459097813557295),(241,128106796458149),(243,170427658133519),(245,169328347742228),(246,1612345298024652847),(247,128452426897000134244352014),(248,37783433354932895502188564),(250,7674777877104563585159),(258,1531279404348096532),(261,1333121018059104264),(266,11807177273346980290566),(273,1387155418501308469),(279,102266662445202),(284,3726683702385613021204),(294,1819524075560099884),(298,572017632392921147),(306,124826092160020613624643610),(309,981889732597473426),(310,105015844151461),(311,76776087722471078795387035),(312,9224227824150620029085),(318,208915598368797),(328,59153161093693426472634461220579426332),(329,851279847053607069),(330,1139514621721690274),(331,1139514621251829917),(333,32039670540121858879045636),(335,9371945884229978734734),(343,115465624213971494951764030),(344,881443836964103230413219414052),(348,139654017310906),(353,209461126332464),(356,887298196832829572),(357,896305396087570564),(358,950348591616016516),(359,124804368744580),(363,1860166974467530839),(368,14315123807345938309124),(372,116561924366468),(373,68916446482411162749247630),(380,1612345298226176079),(381,6912925703),(387,68726255444053),(388,126457663250566),(391,391859900986572820),(398,1837526928123871308),(400,923326993851793540),(402,202317387915312),(403,932334193106534532),(405,175930249560109),(406,986377388634980484),(409,14021056788617746849869),(410,37480722248671019294900268),(411,33551454810262423126196228),(412,64080337249461892902092932),(423,180326282944580),(424,756690505009790997),(427,227057674674255),(428,207266398396503),(429,1842030525603495980),(430,113261778542644),(435,4686036001307274739760),(454,14757823148216879308818),(456,1026939476591943827),(460,981902380739747986),(465,940872212773703596302479622164),(470,70126147164367078200475797),(474,13208364209366274596947),(475,572025877991956559),(479,26391030841364),(483,972895731106570390),(492,999917878961578119),(495,15385147559110341443610),(498,1157563659545469103),(499,1333091880732508167),(536,140204511453359),(537,32988570394644),(551,213861857525859),(553,15436906723),(555,14020088501502648746021),(560,1612349146651181143),(570,196819494387759),(571,1612442605139542023),(572,196819964190727),(575,153943708663860),(576,4026925076),(577,972895731307806868),(588,1819630178432065565),(590,262474117818675876615743135750),(593,196819762864198),(595,21476401212),(596,572025880273805374),(597,15238055566999756415063),(598,1612356293946564646),(607,307042076882518952194490089516),(611,138554371571884),(620,13503584176538181550126),(625,139654017630382),(626,1139547610358767679),(627,139654017433774),(629,4686035978764534849556),(643,1945622115810689074),(657,69827377741911),(659,343042679592034824588960474498658957590660),(669,1720545490481561662),(672,1139534965237235890),(676,1144052860663316666),(682,77380661420841873899577478),(689,1022576860309104387222141550631),(691,1720444884026613847),(693,96725502829752199701405733),(695,21542453286),(697,1153061709319626942),(706,213856219611140),(707,175930249445405),(708,216055242866692),(709,218254266122244),(710,8389304373),(711,1751958533056086060),(712,222652312633348),(713,224851335888900),(714,1950285696326287422),(715,1878069768117198868),(716,27917451272),(717,1153043564894748829),(718,810740300292726824),(719,3547445),(720,495452589698727998),(721,1769972931565568044),(725,3449113),(727,3514649),(728,3547417),(729,3318043),(731,3252517),(733,3350821),(735,3252519),(736,5369266184),(739,2531348),(740,139652271947804),(742,4612235505416387657748),(743,1751958535203831884),(744,1769972933713313868),(745,1783483730447679532),(746,1824016129241759820),(747,1819512527466643500),(748,544968543817842708),(749,224307217989731),(751,1121523864994226360),(752,208915598884965),(755,1040425),(756,1143983580222234645),(758,3449143),(761,3547447),(762,222108194734179),(763,8191322747111268819079),(764,80273342496875),(770,3547457),(771,4686036001304657494064),(772,3514376),(773,3910984488494408310790),(778,3023177),(779,3481929),(780,162730942472230),(782,1878068121400131634),(783,3187055),(784,1783483732595425356),(785,756685010740740136),(786,1026900988382969956),(787,954843394345042004),(788,1134987379439861884),(790,1878060425020088388),(791,18790817812),(793,27917623316),(795,139654017376430),(797,3449175),(799,3449189),(801,1143994578694602878),(802,69277353566295),(804,1580821747216007212),(805,963850593599782998),(807,1035908187637710950),(808,810728206269186100),(809,657604719426961424),(810,8120664112),(812,4612140928724499922964),(813,115465624213971494951698470),(814,3481957),(816,4612235516962333696082),(818,3449191),(819,3481959),(822,8560329705971243860039),(823,9187519006130528878756),(824,138548934582325),(825,4686036005155565453360),(826,1117012568181407864),(827,311994441502579288907440308268),(831,3481969),(832,68726255165481),(834,8121016407),(835,21542658055),(836,25703202866),(837,140202699489415),(840,66527701630993),(841,1715930838569099349),(845,66524480446484),(846,170979897286676),(848,1860047126156468294),(849,8120680508),(854,3137893),(855,202318528946193),(862,1035926876180766772),(865,1788117074863382532),(874,1121518367436087446),(878,1035926878865449012),(884,107607015996085506029576196),(888,72241878051680067519840390),(890,1024045),(892,1144039658134085701),(893,29058572326),(895,127558852722851),(897,3355779110),(899,11363649242107861958661),(900,8120680465),(901,382851053672497160),(903,98966516506685),(904,572013783833624614),(905,1035913683047981077),(906,140204713033950),(908,1139537711398051893),(911,1121524415823552692),(917,186922681139205),(921,202318663221295),(927,8120885333),(931,6493974569610130817105),(932,1878069771338817572),(933,186923755413533),(934,5704810516),(935,46733807747080),(936,1116972980930379896),(937,126033652911562739270451205),(938,1153058408234655928),(943,202316515500080),(950,8412530535465772695652),(956,208915598884893),(961,140204712845502),(966,126452159528988),(968,8523817020),(970,1787976885586771972),(974,56630687875110),(975,1720444885033271358),(976,222122824515613),(977,14021056788619290386500),(978,1720444882952806462),(979,9445881522747860230306),(980,3416421),(981,4058770140507771895876),(982,1860055372158091323),(983,169330495422517),(984,9408812373322977894598),(985,3383639),(986,391858252256149512),(987,1612459097813729318),(988,3383607),(989,4161060872),(990,4161183764),(991,5704761397),(992,3416445),(993,1071984270166614182),(994,1720444884832018494),(995,1153061708313116883),(996,47834259308564),(997,69825901346903),(998,572025879065829446),(999,1031448572636012581),(1000,20804255797),(1001,235851083325460),(1002,3383679),(1003,3137917),(1004,162734633517097),(1005,572025879401390160),(1006,1387177408264028189),(1007,20669964317),(1008,56630687735837),(1009,1612349146651205702),(1010,1396185711593791535),(1011,507921),(1012,3121473),(1013,3911137635074820390988),(1014,3121461),(1015,1148536666665402518),(1016,65288635762665729982890036),(1017,1148554809681158351),(1018,227055460081702),(1019,13135613059885548732452),(1020,3416405),(1021,4612231013362706186300),(1022,279256165802983444),(1023,231452902572100),(1024,136903627784342),(1025,7748727289708029807475262499643431),(1026,2531449),(1027,5132024103121443089840328007811204),(1028,32039854985043497118474284),(1029,210015244755038),(1030,3137857),(1031,4161241141),(1032,210563859578960),(1033,3023207),(1034,32039854985043497118449708),(1035,3375112),(1036,66524010545172),(1037,1044962122310688903),(1038,3416373),(1039,4026966045),(1040,2924885),(1041,572013783363747857),(1042,140204444549335),(1043,3514709),(1044,1153058409375244457),(1045,3088705),(1046,9408654724793481052317),(1047,66527567527980),(1048,66526158405652),(1049,3383655),(1050,229254953082909),(1051,1531270607113969684),(1052,186922815889437),(1053,2793593),(1054,572025879065509936),(1055,14094852773211955454014),(1056,27716370470),(1057,1715904446934171668),(1058,3121273),(1059,169882936098876),(1060,21475328041),(1061,21476286524),(1062,4161142822),(1063,170432825540646),(1064,68727664525372),(1065,2629929),(1066,8560320698774472663204),(1067,107606942218116409841975316),(1068,1017933926738911410),(1069,18790645767),(1070,69827377815593),(1071,3449161),(1072,1153061709319880926),(1073,140204444549304),(1074,76170886956420413016080517),(1075,140204444410040),(1076,9298203974172413624516),(1077,3449129),(1078,169328817643556),(1079,114861087508179586625536036),(1080,2793801),(1081,21475876912),(1082,13209264933140576059430),(1083,1711436586065633325),(1084,2810167),(1085,208915733127276),(1086,170432825565222),(1087,1387177408264028180),(1088,68725181497397),(1089,1153058409375523029),(1090,138554036232355),(1091,1148555905367113890),(1092,1445724208050831420),(1093,124831036756731552424714310),(1094,162730472685576),(1095,32038415994872964826841092),(1096,140754200207544),(1097,208915598884909),(1098,1711436586065240109),(1099,3514697),(1100,1616862093603823717),(1101,945901042652929931544545951793),(1102,138554371514557),(1103,180325276237865),(1104,186923755413524),(1105,186923755413586),(1106,98966516178965),(1107,3121493),(1108,8043735294171023548500),(1109,14021056788617746677780),(1110,1603350193599430724),(1111,9408839379524223475862),(1112,76170886956420412948971652),(1113,180324605132841),(1114,1026919676791791668),(1115,15385147574503101579341),(1116,186926976639044),(1117,3547433),(1118,169330495365156),(1119,20804427814),(1120,140754603163711),(1121,9408915964910768808070),(1122,114861087508179586625601596),(1124,1477236208819634246),(1125,6789217066326523355284),(1126,2531609),(1128,2924841),(1129,92370050818182),(1130,1950105371452784676),(1131,2695449),(1132,22078980104),(1133,8523522101),(1134,227057674731558),(1135,140754603188414),(1136,11275468809),(1137,47834460397588),(1138,169880385634374),(1139,3481897),(1140,26391030824968),(1141,47834460635156),(1142,572013780746444808),(1143,2793492),(1144,5704925204),(1145,1657385143259996197),(1146,2629913),(1147,180324604715016),(1148,1261111261904912548),(1149,1720444884832018526),(1151,20805312679),(1152,117661570228358),(1153,238718270793089044),(1154,1824111782659244038),(1155,20804182054),(1156,122060220833942),(1157,14056914439506230026281),(1158,8781695141208057561256),(1159,1540401502702059558),(1160,8560320698775009263749),(1161,2293801),(1162,4026925064),(1163,8523849788),(1164,229256563998828),(1165,1711436586065690677),(1166,153935184723973),(1167,62870636653085369849487502),(1168,434205),(1169,5369282568),(1170,3407892),(1171,140203706269883),(1172,208915598712861),(1173,1711436586065633340),(1175,170979897262150),(1176,11363757328498919055401),(1177,1540401515654209543),(1178,1121523316177813670),(1179,139648513851476),(1180,631419243840446821342454792354),(1181,188022327394323),(1182,3121509),(1183,972895731106570438),(1184,120411020517574),(1185,70126147164342885991891080),(1186,140754603163838),(1187,1031448570488528965),(1188,77078245408419437501218966),(1189,8523317298),(1190,4686035991410395021341),(1191,846777897162416149),(1192,139104932765880),(1194,68725315903541),(1195,169881325183005),(1197,3547156),(1198,56630687997972),(1199,29058474004),(1200,1153040266292756640),(1201,881501563282706316697627066372),(1202,13134568224771730079753),(1203,1121523316177961144),(1204,68727665008700),(1205,69827377963068),(1206,66527366463575),(1207,572025880273731646),(1208,846777897163235461),(1209,1035944471051493460),(1210,1035945576267300947),(1211,563017030879019056),(1212,1022420481855627428),(1213,22012264465),(1214,1022418282630906004),(1215,1044962115666780247),(1216,1540401502701559815),(1217,8449626707038779580580),(1218,9371702650813008240680),(1219,1143993478645424169),(1220,180333263233032),(1221,1135011021691650204),(1222,8449437547608159715461),(1223,572017632124321840),(1224,1477236208819552264),(1225,208915598770235),(1226,16644513833),(1227,8191210140627708829838),(1228,208915733127228),(1229,4686035992510107975709),(1230,1720444885033402430),(1231,1135033560404377661),(1232,1396256639087788155),(1233,1130533264211607716),(1234,8560329705973257265287),(1235,1135032458745126981),(1236,24696938544),(1237,188023401275411),(1238,3023129),(1239,118209647976595),(1240,3547144),(1241,18791178259),(1242,20804255763),(1243,544961945942671368),(1244,544961945942654984),(1246,1153061709319692478),(1247,1540401502702059582),(1248,15237560097920202022971),(1249,991273),(1250,1612345298024710185),(1251,68726255427601),(1253,1612358492500041798),(1254,67103352950414751847989380),(1255,1477236208819634217),(1256,170427658084359),(1257,1144034165945630846),(1258,1026940575633997924),(1259,66527097954324),(1260,208924121587772),(1261,1711437685778587708),(1262,114857251049340193007632444),(1263,208915598377019),(1264,1117010915222388856),(1265,1720444884831576111),(1267,9150431836806961201300),(1268,13134568224769045602309),(1269,8191106557836077940871),(1270,1139542110049312935),(1271,4649056940368151035980),(1272,3911115110478942560300),(1273,1878069770868924493),(1274,25502392379),(1275,14021128846213328445508),(1276,14021128846212858519629),(1277,13209309965288424849455),(1278,153937332477957),(1279,544991086826258468),(1280,8120336392),(1281,3088392),(1282,991240),(1283,20804558910),(1284,1603340847884836932),(1285,229256563998780),(1286,991252),(1287,108312969494662),(1288,846776247694688277),(1289,18790817799),(1290,188023401275474),(1291,22542404452360),(1292,195720251220053),(1293,1720444884026376251),(1294,1819512527466668073),(1295,981902380337037398),(1296,1878056575655444533),(1297,222652312657926),(1298,1148548762098712766),(1299,25703202876),(1300,186923084324932),(1301,21542109192),(1302,138554371571889),(1303,180326685523973),(1304,1715930838434857028),(1305,8412688192243149996164),(1306,195719848419405),(1307,932349587208978577),(1308,1026940575633998021),(1309,68916815471344631917691028),(1310,4058747619210361987134),(1311,563017030878871612),(1312,7859209291242790887558),(1313,26391030841352),(1314,1148557009912316094),(1315,186923755462741),(1316,103366442377268),(1317,1130504673687797908),(1318,14462706768234515324934),(1319,950362887817699476),(1320,959366236432547868),(1321,619039843558363570424115511442),(1322,4624854909797813294788254985568404),(1323,4161241138),(1324,8254898236),(1325,1396277519539568659),(1326,1148555359436914863),(1328,8560329705973257404550),(1329,153937332297736),(1330,9445881521098660233422),(1331,1148557008637247694),(1332,139654890217658),(1333,63140865405549854994128037565457350700),(1334,69823657410009289765077124),(1335,1720444885033402462),(1336,3022856),(1337,7674638264415596716172),(1338,6493974569610130817159),(1339,62870046285214667521507464),(1340,139654017458350),(1341,15053002578593220976646),(1342,2293767),(1343,1603350193599430733),(1344,99143944944950097314693188),(1345,170431214927919),(1346,6287809451552326234636451158573060),(1347,13209345994085242626116),(1348,1148538315999994054),(1349,210015244632123),(1350,68727597588540),(1351,139102449680468),(1352,131407076188294),(1353,131407277514886),(1354,534854480019739119655786397847),(1355,4612176960270029504558),(1356,139104932790456),(1357,140204444418232),(1358,32039855016569795229425670),(1359,131407277514926),(1360,196819494387791),(1361,1720444883556876350),(1362,196271214993468),(1363,1121526065091354820),(1364,6678478045741919027240),(1365,1153058409308528824),(1366,1720444882952806479),(1367,11438026287822232150066),(1368,1603350193733673028),(1369,4026695697),(1370,92915846799445),(1371,22012280849),(1372,8449437547608159789189),(1373,1603340847884836900),(1374,14611532850166615588910),(1375,572025880273862718),(1376,1531276106215890964),(1377,563017580701925422),(1378,8120582182),(1379,170436315299878),(1380,8255381566),(1381,1126026915805282482),(1382,169328817643540),(1383,8523849757),(1384,229253879316548),(1385,9187528000683587739782),(1386,7268863942938726662278),(1387,563016480653590596),(1388,1153061708312993982),(1389,66526158405700),(1390,1387155418031472669),(1391,140754603065534),(1392,227054990278726),(1393,140204713124015),(1394,9445705861470195286161),(1395,1148536116573946006),(1396,4021845121114304888878),(1397,972894631594926228),(1398,127008090284179),(1399,210015244730478),(1400,1153058409308528856),(1401,34088082022438),(1402,140204444549336),(1403,1153040266292756625),(1404,999917878962176135),(1405,999917878962151559),(1406,1121518367436087431),(1407,9187523510829668032647),(1408,1040453574143393927),(1409,20804788274),(1410,20804788277),(1411,2293777),(1412,238052790648870),(1413,197370860421158),(1414,1860056472005304382),(1415,515045624710964332880672653447),(1416,1130525566757953671),(1417,27917795378),(1418,175930383761456),(1419,1153061706366836926),(1420,1040450275608535247),(1421,1153061706836607121),(1422,24696963089),(1423,138554371571901),(1424,999919528296767623),(1425,1121523315305283753),(1426,202317522141225),(1427,208915598770229),(1428,1720444884764966974),(1429,69521425955105635693084806),(1430,14463643525751222108166),(1431,999919528296767638),(1432,1711436585125765173),(1433,208915598762037),(1434,14295523356),(1435,18791178293),(1436,314468810017979606455237853228),(1437,981901280825409620),(1438,139654017433777),(1439,38387305887874955239481388),(1440,140754200363221),(1441,71335183677961894102401192),(1442,208915598884941),(1443,837764099563724943),(1444,227055460081726),(1445,13825712275),(1446,837766848812695697),(1447,16040902799),(1448,1697904893777846279),(1449,544994935318421572),(1450,1603336999258464292),(1451,59152836575139768046038293449271525420),(1452,30829305680793252013326340),(1453,68727597416477),(1454,9335020855490260271167),(1455,1531270607315042313),(1456,382840057213919282),(1457,6247229764068414440926157362839558),(1458,139104932782264),(1459,32039855025580842439712786),(1460,1612349146650796070),(1461,1860157077789138982),(1462,66527836299302),(1463,116558701961237),(1464,549710667369995814319500083332),(1465,32039855016569794759639046),(1466,21475876905),(1467,8523817001),(1468,1657394487230062640),(1469,1071983720075411495),(1470,1071984270166999079),(1471,10920927384338698674184),(1472,180325276221481),(1473,1396172513494868009),(1474,1720444885033345086),(1475,4686036001307274756144),(1476,262473513724754995070386872324),(1477,122115085071162836116783148),(1478,8120508436),(1479,1333122117772058632),(1480,8560329651542263783486),(1481,1657393389731881008),(1482,32038674240281149647765508),(1483,202317387923497),(1484,9371945897974813687943),(1485,180872884330534),(1486,1477236208819552297),(1487,3910993494593413103620),(1488,207263780880446),(1489,222108462866476),(1490,1531279404348096565),(1491,1121515618052923526),(1492,572023680042459206),(1493,12544168813478311010341),(1494,4095641104608263618604),(1495,1333091880732368901),(1496,227056332455986),(1497,1603336999258267693),(1498,175926021685289),(1499,1319612968828518444),(1500,208915598770267),(1501,572025878931275824),(1502,202317387915335),(1503,162730942472228),(1504,34088887427092),(1505,3557105685),(1506,111232096363470263503101960),(1507,18791178269),(1508,4161085478),(1509,6912720937),(1510,139103522553884),(1511,69827377815605),(1512,208915598770227),(1513,1477228511097069575),(1514,93098061459272188368846852),(1515,10773389486384832880644),(1516,8523817013),(1517,71939646596776401702633522),(1518,32040039506528530462138412),(1519,1135026966690889852),(1520,1035947774888738918),(1521,1153061708313157854),(1522,56631627538517),(1523,981897982156111924),(1524,101167217795220),(1525,981897982156013608),(1526,140200551743650),(1527,1387176309222187044),(1528,1040457421158785193),(1529,1135006070466060309),(1530,756690507694317608),(1531,188022327492615),(1532,1026919677798555669),(1533,1022615853111018776673693253695),(1534,1603350193599184932),(1535,6494042131851214160008),(1536,14315123785353289572356),(1537,981897982155915292),(1538,1387164214124494893),(1539,1135026966891733116),(1540,1657381293090275375),(1541,991279),(1542,10847144917140509089798),(1543,70126147164364328347664516),(1544,224855832305670),(1545,1076487318427402390),(1546,1720444884831682607),(1547,11363685274753373192237),(1548,1612349146650951731),(1549,1328620170231005260),(1550,860289795288826018),(1551,75264155684703894810968198),(1552,9371990951566763212966),(1553,72241878051680067519840389),(1554,1116978477548609557),(1555,139104864895004),(1556,1121522215793655977),(1557,1144000075715485717),(1558,5132024103121443089840328007811207),(1559,8818579617206003564698),(1560,8276169015705756936495347660415054),(1561,136349106503689),(1562,169330495365149),(1563,47834460495913),(1564,382851052866969620),(1565,454911396824817684),(1566,9445881510652762808527),(1567,139102448680988),(1568,1144007222541082709),(1569,18790645777),(1570,1117012568382251128),(1571,6912925737),(1572,314473948358500805854194155564),(1573,16979230748),(1574,1819512527667970077),(1575,3023169),(1576,572025878931275826),(1577,1139527815793115164),(1578,27717001269),(1579,1031444175731146949),(1580,140204713124030),(1581,139100301197364),(1582,139103724535895),(1583,188022797295635),(1584,7674566190327542120583),(1585,139093858558005),(1586,4026966036),(1587,3407880),(1588,65894242622850078675615876),(1589,8781650092566125265031),(1590,1477237308465381417),(1591,1787944996394024964),(1592,222122824515644),(1593,13134568224772870938629),(1594,1117019159478853673),(1595,139103723774005),(1596,14906410421716353663005),(1597,139649251532840),(1598,4026867720),(1599,122060220833990),(1600,940872213290162886921618350126),(1601,93695661991115305863421973),(1602,1441305819500363805),(1603,1950234567625785373),(1604,66527567396893),(1605,21475328017),(1607,1139528367697461300),(1608,1139490979067232343),(1609,1878060425154437188),(1610,1603340847884836949),(1612,139104932528291),(1613,9335034403677772824780),(1614,1035947775090065607),(1615,9408884439714182652111),(1616,2293765),(1617,314474552821487180410968842286),(1618,224871670333446),(1619,1121527164602982598),(1620,99140329878559292205432884),(1621,1531279404347858985),(1622,139102583685172),(1624,1148557007630540963),(1625,140204713033943),(1626,210015244722286),(1628,6198763607988143710295),(1629,126457864577158),(1630,12544348986602074636308),(1634,1711554783766814797),(1635,117108927537173),(1636,140202162692246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752834,get4 s2752834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xffc00c828116c1 0x1bf407a84e50442 0x44328806f025a 0x1ba0d9c0150016) (w 0x15bc15e421d87fe 0x874066824704e6 0x188c27281650426 0x326409681b304ae)) (q (w 0x5407a864f00de 0x4ac008800b025e 0x9cc5ae86a280df 0x1bc5068750819b) (w 0x29c00880150016 0x334095812f048e 0x1bc3a88c910c96 0xa8c00580150022))) (q (q (w 0x23e2066c1af0372 0x1a642d8812b025e 0x1bc3a880cd0a36 0x33600880150016) (w 0x149a07aca8d1061 0x4b612d8197032a 0xb643fd41958ca6 0x1bc3a881978962)) (q (w 0x6ce00880150016 0x6bc26383fd0199 0x4ac16884690a96 0x154427e83a10262) (w 0x1fe40d987050f82 0x1d4437e85210d1e 0x4400a800b00de 0xf45118ba28373)))) (q (q (q (w 0x1c3406c8251049e 0x141434c85b10be6 0x1fe416883a1070e 0x1bc3a885210d1e) (w 0x11a400880150016 0x4ac0dc84af0972 0x1bf40d987050262 0x2fa464581948373)) (q (w 0x1c1444281b9014e 0x148434c86050366 0x334098812b035e 0x1bc3a8854b0dfa) (w 0x65600880150016 0x16c40968c430ca5 0x91c05385210d32 0x4bc0d788851492))) (q (q (w 0x33411881310256 0x2c03787510a96 0x6541398011002a 0x8142808ad6825b) (w 0x148434787f905b2 0x54005806f0ea2 0x4ac0978a110022 0x2c00a862504e6)) (q (w 0x1bf40ca812d0022 0x4ac1ff87168257 0x33606683f9019a 0x14cc156889b1629) (w 0x4f459a86268257 0x324438b82830f5e 0x167c00580150022 0x334328851d0d32))))) (q (q (q (q (w 0x54005806f0ea2 0xffc36b412d8022 0x2b3414182810e2e 0x2e429086990b3e) (w 0x194403787510dfa 0x4400a800b019a 0x167c6638acc825f 0x1bc3a885210d32)) (q (w 0x4bc65887170506 0x334328812d0c96 0x4b600a800b0022 0x19440968bd90e35) (w 0x2c0378751019a 0xf0a005c011002a 0x1234327401187a2 0xa1c5d1406f82be))) (q (q (w 0xa943c1862918e2 0x1642c886050bf2 0x146434c85b101b6 0x1d4450680ad016e) (w 0x31fc31382cd0022 0x33600582cb083a 0x174c1ff82790c51 0xb14160820f0412)) (q (w 0x36c02c858b019a 0x1a6460186050b62 0x146405980ad016e 0x31fc3a88627141a) (w 0xcb42fc841d0022 0xb3419083270596 0x14743a840cd8016 0x4be05c8a0c825b)))) (q (q (q (w 0x1ba098c30b08b1 0x263c46e8aa30992 0x1f5400582cb059e 0x1be15682c50bf6) (w 0x65606685e70c85 0x26d41278059111d 0x16ac2f680db1942 0xb2c2048010835f)) (q (w 0x12120d9c00b059a 0x2a8c264864f0926 0x2c16582cf0ada 0x6e40d786b28373) (w 0x6cc037820f0412 0x17e415681950c46 0x4b4037c0cd0c86 0xb14107882e825b))) (q (q (w 0xab409686990c0a 0x1d4406686430bf2 0x2dc2c8406f80de 0x2a5c2a740cd815a) (w 0x12140fd84e6825b 0x107400841958912 0x6e603a80fe8367 0x2254145813f17dd)) (q (w 0x124c431819483f7 0xc9c12b82cb059e 0xf4c54d421d8016 0x12c31382570543) (w 0xc84193806f143e 0x2c11885f9065a 0x275424a8868857b 0x132c350869f0bc2)))))) (q (q (q (q (q (w 0x18a415e86430a66 0x87432782f3059e 0xc9c0378a1f0592 0x2544005832d0642) (w 0x17e4025862704ae 0xc9c0378a1f0462 0x876005832d0642 0x16a431287c11251)) (q (w 0x193c530862f091e 0x18a40538a511972 0xb3c1e983f70762 0xb3410e86230596) (w 0xc9c0378a1f0592 0xaf6005832d0642 0x2752197cc470c9d 0x11a625784b1154e))) (q (q (w 0x123c31283830cc1 0x87416582cf14c2 0xb2464d862908d2 0x1bc50f82bd0c4e) (w 0x2c1968321064e 0x139427d805489cb 0x2984247862505b2 0xb2c16482cf08d2)) (q (w 0x18a450f8383043a 0xc84196806f1936 0xaf4313800b064e 0x287c10e8623065e) (w 0xcb4190832700de 0x2ad4311421d8016 0x15c31485f90d02 0xc84193806f143e)))) (q (q (q (w 0x21a215ec00b065a 0x7344c1432f891e 0x18141418848839b 0x193c3118a150c82) (w 0xb3c434848f092a 0x87432883830592 0x1bc50f80570c52 0x2c1968321064e)) (q (w 0xb3c15e8624859f 0x32a15ec21d0ca2 0xaf431383d307f2 0x2c16482cd043a) (w 0x176427f89688197 0xfe400c828d0162 0x87626584608033 0x18a439f80190c4d))) (q (q (w 0xc9c0378a1f1922 0x1d44005832d0642 0xbcc5d440198196 0x287c0658751051b) (w 0xcb4190832700de 0x178431242bd8016 0x14cc15e864f17e2 0x146434787c10592)) (q (w 0x1bc50f8c910c52 0x2c1968321064e 0x178215ec0cb0ea2 0x18a428c868f0f82) (w 0xc9c0378a1f1922 0x32c3a8832d0642 0x2c1648bf10c4a 0xbbc60d816e859b))))) (q (q (q (q (w 0x2fdc1dd825103ca 0x13f429a8a7f1592 0x189416684ff09f6 0xb242fc864f17e2) (w 0x1a3c3d486990be6 0x18a428c868d0f66 0xc9c0378a1f1922 0x1d44005832d0642)) (q (w 0xaf41ac86230196 0x146431180190ca2 0xc84193806f143e 0x32c3a8800b065a) (w 0x32c4e187508033 0x106c57c40198032 0xaf620a8af88197 0x852166c4fd0775))) (q (q (w 0x68a167c6050b62 0x68e2a784fd09f6 0x207456e80bb106d 0x2ac2c440bb8ff2) (w 0x26d43e880048643 0x11340f689fa864f 0xe0c47287ae83db 0x155c3f48848865b)) (q (w 0xec2234c28908c3 0x9240f1caeb03c6 0xdf41bf89d289cb 0x1fe43d487f68a4f) (w 0xbcc57086568adb 0x17664a8879a8adf 0x1dcc2b7845b0962 0x28cc2268381071e)))) (q (q (q (w 0x95c59187890efe 0xbcc16685e08adf 0x14c42f045f98f66 0x17e43b9838f0a2a) (w 0x116c32b865d0d4e 0x113409985d90962 0x15bc11f8b230f12 0x95c0998b2308a6)) (q (w 0xf4c0a7877f029a 0x8fe3cc87450eca 0x4cc034821311d1 0x311c3c4456f8e62) (w 0x8fe11f856e8bf3 0x15be1fc84690ddd 0x285a313c2211205 0x1cc403481331786))) (q (q (w 0x25c1b2808c8c53 0x2d040c988908c97 0xfe41a380788c9f 0x1e608e843f012e) (w 0x1e40ea843f012d 0x17f464586d3023a 0x6440c6886d103a 0x16043cd82830266)) (q (w 0x13fc49540798c9e 0x19742cf86a7046a 0x7562588abb0cbe 0x17742f1861705ad) (w 0x12542ef877310da 0x2c8c3c481d50efe 0x2c9a11ac28307a6 0x1dfc2cf84b10d56))))))) (q (q (q (q (q (q (w 0x8d403c815110da 0x4cc2c0879b0506 0x1d943cc86290c9e 0x3443214079847e) (w 0x16446384235819e 0x10541fa89d2847f 0x2e3403c43478836 0x177e053814f0e62)) (q (w 0x4cc05388190e89 0x32722efc0790bbe 0x18a622483e907ea 0x190e242836d0785) (w 0xe3c1d880370469 0xf222efc7650bbe 0x24221b6c36906da 0xd1e3b285df068e))) (q (q (w 0x1f4412881e51509 0x1d941e683468bbf 0x193e4d28a60868f 0xfc620183f10019) (w 0x27fa201c2ff127d 0x194e3bf8789089a 0x4cc1fb81250f35 0x1e41a3877f0eca)) (q (w 0x72c0e28654824b 0x1b5e02c8a04868f 0xa3e14784b90aad 0x1d1237ec9c300f1) (w 0x1d24593877f029e 0x362386c7c10266 0x94c020830d000a 0x16c42f98ba1136a)))) (q (q (q (w 0x26ac52d471b8d32 0x168c36b85910b7a 0xb7438d82ab1746 0x1a343d986990be6) (w 0xaac0dd8c0c8e37 0x93c1288bf70377 0x117423685030a02 0x11763bf87930ca6)) (q (w 0x27c2329c2890e35 0xeec29a8ac905de 0x11743298a8d12d2 0x53c3bf84bd0976) (w 0x17cc09987930462 0x1a343d987a90d32 0x1cc438687c113ea 0x1e6c28e868f0dfa))) (q (q (w 0x1d94092877307ee 0x884091412580f2 0x1174092874488bb 0x1e43b283f70f36) (w 0x24cc60640798266 0xa9c12885a30b7a 0x2cba092c24f0556 0x11443374415882a)) (q (w 0x11440c48ca688bb 0x88405887fc8313 0xd8419d8be6897b 0xab4303436187c2) (w 0x181e1f48be687c3 0x194e1bf837d17cd 0x213a337c4c915bd 0x1bf6265816516d2))))) (q (q (q (q (w 0x1982386c57f1879 0x1a9431f84590a02 0x22d438dc5330bc2 0x28fa3a4c7390962) (w 0x12c39a47f794b2 0x1ff65f1848c8ff7 0x169c0b5821518a5 0x222c3ce82fb0bf6)) (q (w 0x15ec29f873d0d7a 0x1cea418c46d0e86 0x20c63a1883118ba 0x220c41bc49504b1) (w 0x22163a1857b0eaa 0x9a41e380cf045d 0x10041f7851517ce 0x14fc12c849308a6))) (q (q (w 0x1d0c2bd87551106 0xf1e442838f079e 0x15cc213840117cd 0x1d0c2bd83c7148a) (w 0xf1c4188736878f 0xfbe0808448878f 0x299c1b1840186da 0x32cc41282590926)) (q (w 0x15ec1e8841d1532 0x26f43a183c7191e 0x1d0c2bd83c7191e 0xab40b28710878f) (w 0x15ce156874488a7 0x29b406880cf1399 0x17cc33288748e23 0x1b043298af69063)))) (q (q (q (w 0xf441f582ad0fce 0xf1c3a287430b02 0x11221e3c743195a 0x106c06580111976) (w 0x20dc29440cb87a2 0x2b941fe8be6906f 0x161a43ac11f07da 0x221636d870f1112)) (q (w 0x1b6a444c17b04b1 0x18142c3888b87f2 0x1abc10b87350d06 0x2682447c3c7138e) (w 0x17ec3a287b9083a 0x12c4442858706ce 0x24aa1b3c70f0db6 0x1f045508a7f14d6))) (q (q (w 0x17ec2fe88330f52 0x194a442c44d0962 0x1d1458d89450a86 0x221416082a5055a) (w 0x1c3c1b3820f0412 0x1cec44786c110ea 0x1cf4444871d0926 0x1d2a1b3c739078e)) (q (w 0x1c3c45283a3114e 0x271c36088750db6 0xd9c4418735116a 0x20dc1e387390962) (w 0x185630a8b9686cf 0x1cec35986650df9 0x2e1435c85f30e3a 0x20de39d83c7055a)))))) (q (q (q (q (q (w 0x142c5888a930365 0xf4c3fd873690eb 0x1f8a3fdc73d07a2 0x1a94419863f0262) (w 0x75a098c44d0d3e 0x54423284670682 0x220e030831883af 0xf0a442c2251729)) (q (w 0x15d42858529153e 0x1ae441886b29113 0x39408948318ad2 0x83610684f8911f) (w 0x228c2f085011461 0x224639c88b50962 0x3fa44dc0a304dd 0xfd45f348c781c6))) (q (q (w 0x33c32848cf87d2 0x2116422887a8ca3 0x239603080590b15 0xffc39a88a51419) (w 0x162459648f987ee 0x227c02c8505070e 0x1fe444b80d9073e 0x1a3c34b85f30b62)) (q (w 0x1cd4452851f0d32 0x2f9c17683e907da 0x6c23684030786 0x281247ec6f70e22) (w 0x194c360890380ca 0xdd421c88fd0726 0x11fa47ec33b06c2 0x1cfc39a83e90ca6)))) (q (q (q (w 0x1cdc28c86990b62 0x25aa47ec8fd08ff 0x24b63a289298e1e 0x275a499cc2f0af1) (w 0x24fe1768473114a 0x2eb449f8a891259 0x1b6c662827d051e 0xf5c1f483ed0e6a)) (q (w 0x20cc34787c10ff2 0x23f439d85190d1a 0x1ec247cc8f90e86 0x1b7458e47b18f8e) (w 0xd8c36087b10e8a 0x23e45f38653193a 0x19fc19d8361087e 0x23e647e85190d2a))) (q (q (w 0x23e247ec38f0785 0x25da23fc47f0872 0x1cec57887390962 0x194c36082171046) (w 0x14cc21c843f06ea 0x208e23f8741078e 0x1cd438788a50b99 0x14cc41183e907da)) (q (w 0x173623f8741078e 0x1cdc411c3670a59 0x10fc23f87410b9a 0x12c41d145cd8872) (w 0x1af45788739116a 0xe7c41386a911d6 0x1cd438788a50706 0x10fc1e383e907da))))) (q (q (q (q (w 0x23e623f87410872 0x2c5c36082a50fcd 0xcec47c8be70ca6 0x194e2e68745087e) (w 0x23e61b1835f0f61 0x2a242b88a9315e9 0x23e45f383e31642 0x17343a286530e6e)) (q (w 0xcec1b0843f0872 0x29921b0c47f0e82 0xf3c47e447f95e2 0x194e2588b968b9b) (w 0x132c41987d5055d 0x20ec4528cbc855f 0x11ca41dc28901d2 0xbb423948fd975a))) (q (q (w 0x24b61c085010786 0xe8249fc41d14cd 0x860a382db0042 0xe724a2c2fd0629) (w 0x19ea4a9c0b70536 0xd9c3aa49599926 0x2a5419f860686cf 0x100c20f80110daa)) (q (w 0x93a303c38f0dee 0x1acc2f986651832 0xbb41568aef0d72 0xf1c299838f0022) (w 0x181e303873b0dba 0x181a4bbc7a91561 0xb2a1b3c367086a 0x173457e86d50136)))) (q (q (q (w 0xb2e06886508137 0x178222fc1c708bd 0x24a43a145e18a66 0xfe41b3874107ee) (w 0x1e440e182c486cf 0x18140e1c2ad105e 0x1cf4303c5210d32 0xd9c1e787410ca3)) (q (w 0x1e4603d809286cf 0x1c72494c54314c9 0x1f044624983969a 0x7f427348c58f52) (w 0x132c4ac84f2931f 0xc41a182e892b3 0xb6425888568063 0x67242bc7a90ff2))) (q (q (w 0x2d419049a5945a 0x99c0e78c1c8643 0x1234228849a839f 0xbb40c1815f0916) (w 0x5ec5c0831509da 0x13245bd426780d2 0x122e1098b250306 0x1b8224dc8e101b1)) (q (w 0xa2436f48e18162 0x11940ec82469377 0x244416449bd82aa 0x56400c42c988ce) (w 0xe4c2a042c98592 0x272606280388a83 0x31f2219c2890865 0x151449c49cd80d2)))))))) (q (q (q (q (q (q (q (w 0x223644687228a8b 0x279606080c50031 0x27c639080570e45 0x27ee3b080570edd) (w 0xd0e1a48343154d 0xd2631b81b50a91 0x27fe3998bb91029 0xf7a508c2d916a5)) (q (w 0xfd45f543df870a 0x27e46514a1787d2 0x14cc329892b09a6 0x1a642f989808ca7) (w 0x20ba4c0c68d0f66 0x123c0c4482f850a 0x90c11580188313 0x2fda511c24902b2))) (q (q (w 0x942516c24f0a0a 0x812518c24f181a 0x16e42c280cd070e 0x161602c80610b6a) (w 0x11c439d84510915 0xc5c5928ca905da 0x84c30c806902f6 0x99c238873a8917)) (q (w 0x1f3c39c42678992 0x14f44e082be88e3 0x163c26c83850552 0x16d430f844f0b9e) (w 0x21220a3c73d028e 0x13cc0f48147038e 0x1a3439d845108e2 0x186434a867f0c0a)))) (q (q (q (w 0x84c34c88bb177e 0xb4c16889910e72 0xc5c1bb831505b6 0x1a42908697112e) (w 0x1a6445d8069171e 0x99a0a3c2130a42 0x99e27984f90616 0xe82227c4e90915)) (q (w 0x183c2e88c11070a 0x2e3c17e44718c1a 0xde41bb830b08e2 0x104133844f09ee) (w 0x225c33f8619028e 0x1a5c34a88bb0ff2 0x84c29086990d1e 0x145c1cd873f0e7a))) (q (q (w 0x254c1d2414780d2 0x2e1420983de84cf 0x174a131c25f04c6 0x11cc28182631506) (w 0x17cc39f873d09d2 0x1a343ea88330d32 0x1a3c3e08bb90972 0x82460442638a32)) (q (w 0x98c1efcabd05fb 0x1cf418d85350aa6 0x1a3c3e086990c0a 0x162c28c86950cfe) (w 0x2dc0568c110c9a 0xc741bb83de84c7 0x1a64302873d04c6 0x1fe466286950cfe))))) (q (q (q (q (w 0x304428c868f0f82 0x98e05b80ad0b16 0xa1c15f81c50aa1 0xfa41fa86748637) (w 0xafc3f4899887bf 0x94a209c2ad0512 0x44a227c383125e 0xfdc547447181c6)) (q (w 0x122e08e8a3688e7 0x1c3215ec3930579 0x10ac47c44d98842 0x12fe24f84be8a7b) (w 0x1ec22e8c2ff0c85 0x14242a2460d8856 0x15b616c856c8a8b 0x19a031c21100c5))) (q (q (w 0x23fc243406782f6 0x3400c42118aee 0x190e07280e10c3f 0x11445f8814f181d) (w 0x1ec654b887a8e1b 0x154a3e7c1ad1315 0x15c3ac47e98a6a 0x304406b48498ece)) (q (w 0x116a47cc0db00b2 0x234c12348ff8382 0x97c127492f93ca 0xab4418425f84c2) (w 0x254e20e8af884c3 0x262e1568a2715dd 0x1f441dc835317b9 0x27063dc87b30776)))) (q (q (q (w 0x2e52513c2571645 0x89427f824b0636 0xfdc3ad424b844e 0x2b043f54a3780ae) (w 0xdcc0fe84e29493 0x138e0688301022a 0x294658883090021 0xab4127824b04a5)) (q (w 0x3fc0e781128497 0x1e5a52cc09d01c2 0x140c10e4a5f8e7e 0x1dc4533c24f043b) (w 0x1acc2f98665083e 0x2c8c3c38aa30d72 0x29ae20483d3055a 0x2b4c2bb81010195))) (q (q (w 0x1fbc0088af91526 0x124c1e8841d0afe 0x288449240cb904a 0x32c1c787630172) (w 0x219c12c84950efa 0x1efa065c231104a 0x15d43b18a6d854a 0x10742bf850b071e)) (q (w 0xda45368576951b 0xff45ef4a6d883a 0x19c42bf8a6d07da 0x107454680110196) (w 0x2a361fc876294db 0x32e065867114da 0xfba536c53d0891 0x2a4c5ef85770a7a)))))) (q (q (q (q (q (w 0x1b5457e83f507d2 0x10742bf83d10b9a 0x142c52843ef904a 0x269c578847f0dab) (w 0x15fc1e880690e9e 0x219c12b872f083a 0x11fe1f78763078e 0x6cc28581010ae9)) (q (w 0x10742bf83d10792 0x209423e8a648367 0x15fc20e8571063e 0x4042bb447d8366) (w 0x2c4441287ef1526 0xf440d9847d0a16 0x166a0d9c41d0afe 0xf441f68bdf0a7a))) (q (q (w 0x101a23ec41d0afe 0x11fa1f7c47d07de 0xfa43b180b30196 0x11f437683ef0652) (w 0xcee19d84488197 0x15fc20e80cb0366 0x1e3c55a40cb87a2 0x1dc43b1872f0367)) (q (w 0xab451e85a087df 0x132c3b8847d8f96 0x2c8c3c38a9b0f36 0x17cc35a853a88ff) (w 0x14ee156866b0cce 0x1cbc1f783d308fd 0x11f6265847c87df 0x44176853b0fc5)))) (q (q (q (w 0x32c3cd84cb14d6 0x1df45918787071e 0xfbc1e8852f092a 0x2e944b140118e5e) (w 0xddc02c85850536 0x28bc46483150966 0x1fe43d48897192a 0x11343f186630cd2)) (q (w 0x32541ed8ae888ff 0x197423a8aef1546 0x18ac31888330faa 0x11342658255040a) (w 0x1a2457743db855a 0x11d6156850509fa 0x175c10784b512b1 0x33437688cb03ba))) (q (q (w 0xf6c05380b317e6 0xbc417b847504aa 0x443b189a708fe 0x32c3cd84cb0f1e) (w 0x14bc24a877d089a 0xfbc1e88b230f0e 0x19c452b40118e5e 0x95c3a1822107f2)) (q (w 0x44065879b055a 0x1efc3b142558e5e 0xab412b874304aa 0x1cbc00880cb0f36) (w 0xf6e10b887284ab 0x295c59b8a8d0ce1 0x4412b87430442 0x2c142f885af0e5e))))) (q (q (q (q (w 0x4415682570e86 0x6cc3b843ef8e5e 0x1bb20d9c72f04aa 0x1e1c3f0847587f2) (w 0x6cc3b18b410926 0x1d0c1f7879b0afe 0x4412a877104ae 0x2d2440b40118e5e)) (q (w 0x10943cd82ad00d2 0x1df20d9c0110812 0x1bb455380b31876 0xff419f83450ec6) (w 0x44623878707ea 0xe0c451877c84ab 0x45c49a877c87df 0xc741dd859305da))) (q (q (w 0x102c20685030a0a 0x1ecc5a489b5049e 0x57c0b187a90f72 0x36c3dd85a90b4e) (w 0x311c3c380690f1e 0x11fe30a89ce822f 0x45a297c0690b81 0x14ee00882ad06f2)) (q (w 0xb5415681170021 0x1df4228832e822f 0x14ec29782d1022e 0x4462382550f0e) (w 0x1ed4003866c822f 0xcbe43482d105d2 0x4dc2e287a916a9 0x140c1128b950416)))) (q (q (q (w 0xfba297c24f04a6 0xfbe2f587f908aa 0x6fc29dc4dd110d 0xa945d185750aee) (w 0x1e1c29782f50b22 0x30ec3da80b7015a 0xb641f78c4700d2 0x6cc00887170f1e)) (q (w 0xe0c08b879b0afe 0x123c12a832e87df 0x311c034878708a2 0xe0c1cd801102f6) (w 0x2f7a197c3ef0efa 0x82c5ca43ef87ea 0xfba297c21300be 0x1bf43c3840307d2))) (q (q (w 0xb142fd87b91066 0x84c08b8771071e 0x45e156801107a6 0x26d412782250a5d) (w 0x150c26d8bde87df 0xfbc15285750aee 0x1ee4473877d0c32 0x84c2d385ad15e2)) (q (w 0x311c12a80db0f0e 0x15fc06587710366 0x1e3c03481170f36 0x304a08bc3d30022) (w 0x244c00841b38c9e 0x180c5ba42558b5e 0x1dc4065879b04aa 0x4408b8763065e))))))) (q (q (q (q (q (q (w 0x18d428188d48023 0x2e409d8cab0472 0x17cc41987b68197 0x2aba08bc6990d1a) (w 0x15aa09dc49108a2 0x15c211cc5f30c0a 0x4452f42558a1a 0xfbe13f8bb6865f)) (q (w 0x298418f80071161 0x24ca0cac451032a 0x23aa297c54301ca 0x2dca2a1c69d155e) (w 0xe941cf8385070e 0x166e0578a0c8ad7 0x166603488570b31 0x185603482d90e9d))) (q (q (w 0x197650e8b950c31 0x18143b58ba31769 0x33403488bb0416 0x199c13c865c8ccf) (w 0x22ec105876b019a 0x284c05b80ad00d2 0x16c403480dd0b62 0x2cc1ff86e08cbb)) (q (w 0x19743b8895f0ccf 0x1dc433386148cbb 0x19a61ff87708ccf 0x2a72335c5990ccd) (w 0x19b622682f714fe 0x2232338cc1114f5 0x140c12885ef11ce 0x19c4020806902f6)))) (q (q (q (w 0x197c31a8a470cda 0x273c1a6876b0cce 0x19ac32e861b1166 0x197432f88ad05b2) (w 0x161a32ec2d90cce 0xb0c0c04667842e 0x82a0c0c2790552 0x19fc5fe84f90622)) (q (w 0x1a9435388bb0c7e 0x12c444981370d56 0x51c3a042a98a66 0xb0e3a18c5b078e) (w 0x1782335c4691115 0x19b628d868f0f82 0x1cd416184b10cd5 0x19f442f89ce8cd7))) (q (q (w 0x1a2616184b109f2 0x1a9e16184b10c59 0x123414d844b00a9 0x57c17680410992) (w 0x17c30c88b31726 0x12c42e286130cf6 0xddc35380558426 0x1cf445a868906f2)) (q (w 0x19ac10982c308aa 0x2d142ea466b8e76 0x242c1268bb906a6 0x272c36e8b8702fa) (w 0x12c439e85330552 0x84c161866b08da 0x5f633582c31132 0x1cd43a0857f1681))))) (q (q (q (q (w 0x197c34c8c950a32 0x93445d87d8849b 0x84c0be8745092e 0xb0c258866b08da) (w 0x19820bec17b08aa 0x15fc555424d8976 0x44a154c17d0e72 0x226c31b81ff03fa)) (q (w 0x57c1e98935090e 0x1b6c2288967091e 0x84c567873915e6 0x9642a583b302fa) (w 0xab4623873b02f6 0xf1c3a285230812 0xab403186c1023a 0x311c39d82a90e8a))) (q (q (w 0x295a0bec17b04b2 0x2fa154c279044a 0x35c01e803f089e 0x6000800301b6) (w 0x169c3dc87b31459 0xa240d585a50002 0xcac16282c10412 0x1af2000c2a90d0e)) (q (w 0x174c2df816f08da 0xb1428282090776 0x180c129824f0656 0x169c2d787b90f66) (w 0x2fe1e382a90e7a 0x174c2df82f302dd 0x12c19342c38412 0xb0c16285fb0f72)))) (q (q (q (w 0x328406b82a90e3a 0x5f439e8001017e 0xb0e1e382870512 0x113e3dc87b3137d) (w 0x5bc4d588791369 0x8242e985bf0b16 0xb0c22785fb058a 0x405f8ca10552)) (q (w 0xf1c143817d0e7a 0x3341fc873482df 0x5bc42682090bae 0x35c154870f050e) (w 0x5f439e8001017e 0x1fa418e40bf878e 0x113c3e084b706a6 0x17f46528a3f1692))) (q (q (w 0x295c16084ff0bf6 0xf1c39e8001017e 0x24d44c4845c8003 0x60c5df815f0266) (w 0x2fe034885f10d6 0x30543cf8b451945 0x17fc35286b3057e 0x2bd42b9416f8a66)) (q (w 0x24aa25dc4950587 0x1b6c38782cf0d56 0xbec460853107f2 0x1f343a2857f0556) (w 0x12c39a83c70d7a 0x43fd84bb0e72 0x2025c73d0e76 0x1fec02584930586)))))) (q (q (q (q (q (w 0x40be871c8003 0x12e066839e8003 0x1f4a0bec37b1245 0xf4441142c39822) (w 0x1d122b9c0010e6e 0x16962b9857f106e 0x1694330c25912cd 0x1696000873707a2)) (q (w 0x9bc35283810ffd 0x12bc58f80ff0a9e 0x1194168803105ca 0x1c440a8803508ba) (w 0xf4424a854b0236 0x20f439d426f88a2 0x104c20f86db04de 0x1cd41e385330dee))) (q (q (w 0xf442d284bb06ce 0x15fc3a280010e6e 0x3342eb466b8ae6 0x24b44fa839f0d13) (w 0x5b43fc87c10cca 0x2e1441886b10d66 0x107c137873b0dba 0xf1c299873d0dee)) (q (w 0x15fc3a283670e6a 0xf442d284bb0ae6 0x83c10480010e6e 0x1c3c48b426f8cd6) (w 0x15cc2bf874504de 0x1cd41e38749078e 0x15cc2bf874506ce 0x1552000c0010e6e)))) (q (q (q (w 0x1a4c0d1426f8a4a 0x28c050851486cf 0x28e47c831c8143 0x1b0400089030e81) (w 0x13e40e38964878f 0x71e10784b5058e 0x1842c2850112c5 0x1b6a102c0dd040a)) (q (w 0x113414844bb9076 0x9f41c288fc8523 0x22941cf89d7051e 0x331434688330db6) (w 0x146434787f90f82 0x163a13ec0010e82 0x12e410645158556 0x1160228178841b))) (q (q (w 0x225c34682d70e75 0x1d0439b851d0d2e 0x71c39c41798002 0x89c49d81250276) (w 0x1a410a871d000a 0x281465086d71816 0x1d0439f873d141a 0x1cdc0bc82d70002)) (q (w 0x1a642d885f30c0a 0x1a343d9868f0f52 0x1a5433f8697112e 0x49600087410a3a) (w 0x36209dc3291251 0x16c4452827d16be 0x146c34787f90d32 0x98a0bcc0010e82))))) (q (q (q (q (w 0x1642b58267061a 0x71e00087410e7a 0xc2c06682fd0bad 0x98a13ec73d05ee) (w 0x1d0428d811702da 0x9f413342638002 0x71c06c826305ee 0x5e41fe8be70696)) (q (w 0x25a42a7825f0972 0x1cf41e68735198a 0x1f043fc85b10e76 0x268434a867f0d1e) (w 0x1d0428d86990be6 0x49420e813b0002 0xd843a28b1b0e8a 0x1d141b08b1a81b3))) (q (q (w 0x425d874082f3 0x1f1c2488176838f 0xbfc108848d0aee 0x71a0bbc45109b6) (w 0x1cd4448817706ba 0x1fe44d08179079a 0x147434c868f0be6 0x1d043a28125083a)) (q (w 0xe206cc0d90002 0xb2c038806d02a2 0x1cec13182ed0792 0x10740a3871d0922) (w 0x2b6c168843b024a 0x1fe41cf88a5014e 0x43a0851d0d1e 0x22d4434874501b2)))) (q (q (q (w 0xe7c16888a507fa 0x152c1c0850f15b6 0x1d0428e868f0ff2 0x249c4c140398002) (w 0x20c1b48147004e 0x1bdc1fe83ed17ce 0x49420e80010e82 0x35a0a3c11d0e8a)) (q (w 0xf0c1658147114a 0x49420e80390fde 0xd8428e86990b62 0x10ec00087410e8a) (w 0x80c013403981b2 0xb2c36d80830b0e 0x1cd43f883f9119e 0x4941d9843b0072))) (q (q (w 0x147434c8605023a 0x43a0836101b2 0x20bc3514039878e 0x1b6c00087410e7a) (w 0xe43a18783054a 0x1d0c1ff8745024a 0x1f5465a40398072 0xe206cc51f0d1a)) (q (w 0x600087410ca2 0x287a01cc36b0361 0x1d5a092c3eb07f6 0xb7422c41478cba) (w 0x25e41d6824882ef 0xfdc39f875882f3 0x71e40287ae8363 0x84620c842313a9))))))))) (q (q (q (q (q (q (q (q (w 0x2c3a045c08b06e5 0x1894009804306fa 0x22e023808a84c7 0x9c2133c0770421) (w 0x18942a3822d01fa 0x20403d89d5037a 0x1dc03a87050106 0x98c0de422d80e2)) (q (w 0x11c408a80e501c2 0x464382822d0226 0x99c038807700ea 0x22c1be8094845b) (w 0x2fb40de82b903e6 0xb0c18e408b8e0a 0x15a435886b7116e 0xdf420583730992))) (q (q (w 0xe0c3be85330a46 0xa7c068876700ae 0xd2c04581b51732 0x2fb43bf82a50eee) (w 0x2752045c03b0e0a 0x4b20f9c07707da 0x1f4c12786a9044a 0x22c0f9412d8d3a)) (q (w 0x99c1fc87590232 0x2952045c075045a 0x1ddc55a809f01fa 0x1d9c5fc80710c4a) (w 0x15a40f4812c813f 0x1a7412987d30d6e 0x148c205840d013e 0x1d9c02b877d0a66)))) (q (q (q (w 0x274070810f019e 0x1d6408c808b0c4a 0xa94133807107f2 0x1d41168bed0efe) (w 0x3e4052408b8e0a 0x6f4312839704d2 0x20403d810713aa 0x8b404581090106)) (q (w 0x1c1403a807700e2 0x2760418b4a8117 0x27e2cf823910d9 0xff408c8211021d) (w 0x2d2a04ec0e1013a 0x42c52c809306fa 0x464382809d0212 0x108c089409d8116))) (q (q (w 0x38408c8b4b0106 0x2ab459f409d813a 0xf4412d40a58f4a 0x1dd207cc24907b2) (w 0x1d9c60980fd988e 0x9b42c6800101f2 0x1c940e780ef01c6 0x1ac08a810f06e6)) (q (w 0x8443828043008e 0x20c1be8093011e 0x46c1f683fd13aa 0x304c12a892e81df) (w 0x4542bf8775039e 0x1c94069805b188e 0x24c52c862500da 0xdf404787050422))))) (q (q (q (q (w 0xff44ea80830236 0x3e61d9808b07da 0x1dec07c858d0001 0x3e61ff877d0e7e) (w 0x1dfc2e8885d0ee9 0x14942bf85110a26 0x96c1e88961125e 0x1df408980f312e2)) (q (w 0x1894036872507fe 0x1c14108809314b2 0x20c08d837d011e 0x22c1f683fd13aa) (w 0x2004289892e820f 0x3fc4b8810504b6 0x16340008107039e 0xa403680f90ece))) (q (q (w 0x23c1ff877d0c4a 0x22c1be809314b2 0x8441f689d50106 0x3bc382811b07fa) (w 0xa61ff877d0116 0x2212077c0710121 0xcbc3b140f9844e 0x109c09d41058ee2)) (q (w 0x5ac0f081ee820f 0x42615981e709ae 0x432085c2210bbd 0x1d92086c11106de) (w 0x1b7a096c7730e7e 0x1d6a0e7c6e10e7e 0x20520f0c7690e7e 0x2e43ad41e79662)))) (q (q (q (w 0x7ce51b876883df 0x15020d8c1b10ecd 0x5645a14211845e 0x21a426382e908ca) (w 0x6b40ba8901063e 0x11444868487090a 0x7fc0278114844f 0xda431b898f174e)) (q (w 0x8e6247870c845b 0x88a12ac8710749 0xd14553422384ea 0x123c228886505ce) (w 0x99e2638b4284c7 0x246a136c2e50019 0x229c0d1427189fe 0x136c17f860c8347))) (q (q (w 0xf24287864e84eb 0x9f617f841b0806 0xd6a14fc23104b1 0x13f40f842c3850e) (w 0x8da0f8c2830a0a 0x7c432c427184e2 0x7c625882830172 0x68e25881a30e95)) (q (w 0xb2e36f80570dc1 0x21ba17ec2310b39 0xd1625887a90f82 0xd761fe83ed0019) (w 0x32e39880cb0efd 0xcba1b0cc410ee5 0xe0602b836f860e 0x1be21cbc2131725)))))) (q (q (q (q (q (w 0x1ed409982d108ba 0x1cc41098069030a 0xeec32088bb06c2 0x20521d6c7730706) (w 0x2f5c5dc43338666 0x2d9c2dc83c7977e 0x2dc05680cd143a 0x238c451839d13ea)) (q (w 0x16b43fc87c111ce 0xcbc1c187930b52 0x8c406d82f500ae 0x1dcc1b0873100d2) (w 0x30dc3b943ad875a 0xd8439883ad0002 0xeb6110887e86c3 0xf660bd84550195))) (q (q (w 0x298417688d90629 0xb441a088b1000e 0x22f4099845d08ca 0x5ec1cd80b900d2) (w 0x1dfc24784510a96 0xdec27a441987b2 0xac04889870da6 0xd0419e845d02b6)) (q (w 0x99c5a18343095e 0x18dc0d681f703fe 0x10642f1867f032a 0x114424781890992) (w 0xe6c2a583d90efe 0x842015c17b0462 0x130440389d30012 0x6b40da84df1686)))) (q (q (q (w 0xc7c616415b88a2 0x114431b84e714c2 0x123c0c4815b0423 0x1e6c06583610736) (w 0xae118817b0056 0x42065c5810a51 0xd841e880cb0b1a 0xae01587310926)) (q (w 0x2bca0adcab30da5 0x175409b8b951746 0x1f045238bfd1326 0xde402a87f90f52) (w 0x11fc05b80ad06ee 0x1dfc37c84b10b32 0x24a09bc2130f26 0x1b4c08f8aa70062))) (q (q (w 0x7fc3778375095e 0x161c27b84f3163a 0x2cf42ff867d0c6e 0x2fc0ca827d0992) (w 0x1e6c09b848f0312 0x289c39882130736 0xd84015800107a2 0xffc6158614826f)) (q (w 0x4dc2c08af10efe 0xd841e88a270e62 0x91a015c02b0002 0x319209bc22b0186) (w 0x100c51d41ff8506 0xe9c1d7826787d2 0xcf601587650756 0xa0c25888430aad))))) (q (q (q (q (w 0x462e82210f36 0xac3b283ab144e 0x1ea43e089f68687 0xa242e443618962) (w 0xd8431943d98f36 0xd0c39883f70f36 0xb443bf833d0ee6 0x118219ec02b0eca)) (q (w 0xac3b2873107b2 0x2440ad43438f36 0xdc41a1818b07b2 0x29e431b84e7126a) (w 0x76c26381ad03a2 0x259c23284af0ab6 0xcf4228848f0312 0xac3b283ab00f2))) (q (q (w 0x161c2e44091867e 0x1d9410983610bfa 0x1e6a0adc2d10056 0x56e398815b07ee) (w 0x14a457884930efe 0x1d941d580910317 0x2c437740918056 0xac2f4433d87f2)) (q (w 0x289c0ad433f8122 0x1d941d5833f0002 0x20adc77f0056 0x156c1a18a27067a) (w 0x11442478465095e 0x1d941d5807902b6 0xeac0c580910056 0x2bca048c02b0eca)))) (q (q (q (w 0x12c42b7415b82c2 0x1d941fb879b0317 0x124c5a0433f8efe 0x11743b2833f0e62) (w 0x24601580790122 0x219fc2891399 0xcfc3988a27103e 0x2442c0879b0512)) (q (w 0xf4c01587650b92 0xaa2015c02b0eca 0x75c11c4091854e 0x20220ebc49308a2) (w 0x83c2ab89f5096e 0xaa621787108473 0x19da0f3c89503cd 0x94a1a1c2ad0556))) (q (q (w 0x24321b8c24f01f2 0x2b621d5c1ad09ce 0x313c35743d989b6 0xb6446244198cce) (w 0x2ecc5ab44238962 0x1d6456e86e288c3 0x5c0378c9a8977 0xfec1fb800d0026)) (q (w 0x136c1af87fc80df 0x1fcc26f82108983 0x115c1a24211891e 0x115e3e084b1118a) (w 0x117226bc09d0031 0x27445cf44df90aa 0x27e11085f3013e 0x2a242138b2104dd))))))) (q (q (q (q (q (q (w 0x109e16c872084df 0x139e04082b70225 0x139c41682930371 0x20b2060c0c101c2) (w 0x6e627380ff00ea 0x1f041278c151901 0x17ec2fe87b90faa 0x13d61568533057e)) (q (w 0x1aea2a0c2891335 0xa245da45478b0e 0x1f042f087250dc6 0x153e35c86b10c0a) (w 0x155629982ad15de 0x31a22adc4c907f2 0x2fd4397456f801a 0x28cc289815c8ae7))) (q (q (w 0x153e156854e82bb 0x167620485859016 0x1324246815f1791 0x14cc156854f0ad2) (w 0x12c451f448d8606 0x17463928c7b0b4b 0x328a27ac21309e9 0x4c37384d30662)) (q (w 0x148c24682890ad2 0xcc629982ad0a9e 0xcc619882890dc1 0x13922a7c5730ba1) (w 0x31aa1d7c3a7075e 0x4c181848d08f6 0x11ee00880c90032 0xebc23d8a4f0761)))) (q (q (q (w 0x10fc1fa83e90a4a 0x14cc2a78391086a 0xfe4008857f0056 0xebe1398a2707ee) (w 0xdac047819f0d75 0x2984469828905da 0x91c01783310ade 0x144c287838f0752)) (q (w 0x9cc1fc83f507d2 0x15542648c6a805f 0x32400c80130606 0x1f0c0af8702833f) (w 0x91c2ad8331843e 0x67c51983b1006e 0xfd41f483af005e 0xe4421a8443087e))) (q (q (w 0x15fc01585330a9e 0x289c1fb83f90022 0xcc4123402f84e6 0xde56a8a0f0a4a) (w 0x6d40fc80e70111 0xcc292890d090e 0xdc1d885130a1e 0xe4400c800d144e)) (q (w 0x14cc2a780d30ab6 0xfe4008857f0056 0x29c1398a2707ee 0xfa41fa8391005e) (w 0xce1c78266801b 0x1494287855b00a1 0x34003815d1466 0x289c01780a70066))))) (q (q (q (q (w 0x15fc01583f70022 0x442bf802b122e 0x6d4534400d87ee 0x1bc4115890d1596) (w 0xbe24784510032 0xbc02883030365 0x21a41d38c570806 0x34228848f04c6)) (q (w 0xfa4513857f0886 0xaa006c3f707ea 0x4426484db0aaa 0x18c364402f95e2) (w 0xab410981d30067 0x31aa01bc37506fa 0x14cc2a780370b3a 0xbc57880110056))) (q (q (w 0xd944f540518606 0x31ac13584410982 0xc0c028868b07b2 0x9cc4284051805e) (w 0xa942868531048e 0x13641ec857103c6 0x289c01785290022 0x2bc41c880190192)) (q (w 0x19fc32986e0805f 0x180420987a90f82 0xcc25088730bfa 0xab42aa85850426) (w 0x153c01b8449023a 0x289c017802b0a66 0xaa017caf10022 0xbc20484210b0a)))) (q (q (q (w 0xfd41f48a2700a2 0xe441fb801107f2 0x187a017c00d15e2 0x2c6401740138026) (w 0x3457883910026 0x3600083f507d2 0xc72017c05f06e1 0xde445d86a9078e)) (q (w 0xe743858635104e 0x2dc60880cd0b72 0xbbc17a8c3900d2 0xce1c180690f6a) (w 0x15fc21289a11125 0x92c30c802b172a 0x84c30185f10b96 0x182435489f5006f))) (q (q (w 0xcc16d88e3015a 0x1a41c087770426 0x1462478057065e 0x18e5e981631735) (w 0x27e45dc865313dd 0x1aac5c08c5f072e 0x186c320865f0d06 0xe2c3da82ef1362)) (q (w 0x1a4258833f000a 0x17a031c21300c6 0x84c03189e911a2 0xddc1a140638962) (w 0x17c5c0839706e2 0x185c33f8993050e 0x1f0446287b911ce 0x18bc2d485a70b5a)))))) (q (q (q (q (q (w 0x12c4109846d00c6 0x26d43af834280c7 0xdc374820b072e 0x1ecc473867f1326) (w 0x16bc3d487c10f72 0x11b42d485a70b5a 0x36c258821300d2 0x1d74034806305ba)) (q (w 0x182c62540378eb2 0x290c48a816302c2 0x291401540638eba 0x10241b882a5055a) (w 0x239c105805f0dd2 0x16b43d487b90f66 0x18c31785a90b4e 0x18e10980370022))) (q (q (w 0x1a4028875d0eb2 0xdc2028c48f001a 0xfac03740898bda 0x15dc26e888880df) (w 0xff423486de81cf 0x5763ac8b3b0962 0x77c1b085051625 0x2cc219419f85b2)) (q (w 0x67c4ea83fd0dc6 0x9ba0aec21302ba 0x1bc008815d07c6 0x15fc13a8a9b091e) (w 0x2d2c1f6801282bb 0x5720d9c3fd033f 0x15fc20e80e7054a 0x51e0a3876681cf)))) (q (q (q (w 0x152009c0170025 0x13441bc85e10f82 0x12c4339847f0942 0x5e10982d9055a) (w 0x39c02ac5e70055 0x1c6a073c48f028e 0x144073415d8962 0x1fe41d24051801a)) (q (w 0x1c842478725084e 0x340008a2700a2 0x74e1ff801081cf 0x109c1ff83610021) (w 0x289c2478725001a 0xc4a0f1c0510002 0x19ec3098377177a 0xc741c281de83f3))) (q (q (w 0x12c40fc8a8106f2 0x23e40e9860f0c26 0x1ca423681e30b52 0x1c9400684270e42) (w 0x4513848f00a2 0x39c49241d38766 0x3439081d306a2 0x39e0008a2700a2)) (q (w 0x39c39189f106dd 0x123c02887210e4a 0x1460008a27001a 0x11441138c231161) (w 0x39c183872481cf 0xac2a086d907fa 0x1c84391832f15ea 0xff436f41d393e2))))) (q (q (q (q (w 0x1d5c01b833f01ce 0x32c0828a2703a6 0xde0288001001a 0x2fc26486b315dd) (w 0x84c0828533044e 0xcc1698b38817f 0x9e40b080bf0eee 0x13d400b8af3050e)) (q (w 0xab451381d30426 0x414291840b076e 0xac01b800d0196 0x5e028800115ea) (w 0x74c00b80bf028d 0xac0658a27001a 0x5e028800115ea 0xde0ac826d08b9))) (q (q (w 0x2b2c1f283491219 0x645b8822b072a 0x14a40058415006e 0x114457f8a2704fa) (w 0x15240da890c817f 0x8ac1918acb0692 0x65422880191162 0xc8c1d584c6836b)) (q (w 0x6d40ac803708ca 0x9f457f80bf0782 0x289c2288af5032a 0x14cc02a854e806f) (w 0x6cc51380110056 0xdc5138af504fa 0x40068051002e 0x3602885290b02)))) (q (q (q (w 0x5e247845109bd 0x2b2c29d83490329 0xe6400b8155047a 0x3c37f80e70646) (w 0x123c22882570de2 0xfac2ac8a52806f 0xba422e8aa7047a 0x3c003803707f6)) (q (w 0x95c24784510de2 0x6241568bc8801f 0x1144243815f13e2 0x123c12b800f044e) (w 0x8b4113400f8002 0x111c21b81d7032a 0x3c55588630b02 0xf44247800d0002))) (q (q (w 0x124c414400f801a 0x1461e8800c806f 0x215c5fe8273129d 0x15616c87a90846) (w 0x95c431815d0055 0x197416c87230926 0x1c8a05fc001060e 0x160402b865d006e)) (q (w 0xde00080bf0022 0x93c5fb8c150939 0x18e4358832b04a6 0xab429985fd0bd6) (w 0x1adc05387d2817f 0xd6c0ee8c151196 0xc742fa861d044a 0x1f0445b88930baa)))))))) (q (q (q (q (q (q (w 0xedc20586e3017e 0x14cc15685230a82 0x124c12b88630056 0x1ddc000846d02f6) (w 0x39e1c18057065e 0xab40b788930111 0x84c02b832f0a66 0x187460885da8113)) (q (w 0xdc40b180f90d3a 0x23a20b7c38315e6 0xa9c2e985b70042 0x11b4449816f0556) (w 0x1f0403483830eee 0x84c02b832f0ff2 0x15c426d81b28043 0x15fc21280210a62))) (q (q (w 0xcc16d80890056 0x39c39287770426 0x1fe441c86e30f82 0x319c3b38057065e) (w 0x1d9c073872500d2 0x86028800f006e 0x1d5c3ae806900c5 0x224c0a140338eb2)) (q (w 0x2fc18e87c10b76 0x140c2828a7f08b6 0x12c40bb84b10a66 0x141405f87a90a06) (w 0x28d42258bda806f 0x2bbc4ff84610992 0x277444989930e66 0x1ea43e0867f0d72)))) (q (q (q (w 0x93c2f585ef0be6 0x12c4206840b006e 0x4429982ad0a46 0x20a443185810056) (w 0xcc390849304ae 0x843ae87570eb2 0x4236800f00a2 0x136c2158860801f)) (q (w 0x17f42d48c848043 0x341e9800e8067 0x3e16c815c801b 0x93c1b884b917a1) (w 0x6f426e802a806f 0x146264825d1516 0x12f2031cb050019 0x2e445040898502))) (q (q (w 0x1c643b383d30eae 0x17ac3fc800d0462 0x5a4092406380c6 0x1c64031802b017f) (w 0x241a031c00d0462 0x2a9a073c36916fa 0x49e2478451024e 0x24d424281870421)) (q (w 0x22f42ee87b901ce 0x1d5c24784510266 0x39e00682310e32 0x2b2c11782690219) (w 0x24003839901a6 0x284073845d05d2 0x10f409281270ab2 0x160455583eb07f6))))) (q (q (q (q (w 0x114400682310e32 0x18e1e883d300c6 0x18448e88cd0e0d 0x1c7c2964061816a) (w 0x18c00682310a52 0x171c3ee40638b02 0x28e2050c0b10442 0x2a541f483f518ae)) (q (w 0x100c0058c7f1212 0x32058c41f071e 0xf4405840e79242 0x4340f886de821b) (w 0x2202086c00d0dc6 0x16943ac4125855a 0x14cc14182ad024a 0x49600680630022))) (q (q (w 0xac2bf82750365 0x4408683d1024a 0x2c61e880b100c6 0x114457f8aed0031) (w 0x1aaa086c48f07a2 0x26942a8815f1612 0x5c232802d095e 0xa0c086815108ba)) (q (w 0x114400680630442 0x123c412802b0a66 0x2c41e8896704b2 0x18c00682310022) (w 0x16343b840b181ce 0x2c43ab800d00c6 0x4961568a3e821b 0x39c37083f90219)))) (q (q (q (w 0x1fb456640b18162 0x10442040e78aa2 0x16406d89230b4e 0x7ec5988b8a821b) (w 0x17bc40e87c10cfe 0x32093c4b10bd6 0x29f45ac415d8506 0x2ac2f985b104a2)) (q (w 0x5744ec80e70d56 0x88423684a50352 0x23120b7c00d00c6 0x28c42f581270622) (w 0x16419085910b7a 0x18425880db01ae 0x14d44e041778442 0x7ec49582d509fa))) (q (q (w 0x169c40e87c1118a 0x5da0c3c4b10b52 0x1a040c380d70156 0x1ee40dd825082ef) (w 0x2ac3de80d70b4e 0x79a001c2210006 0x4341668a3506ee 0x2ee45ac82f517ee)) (q (w 0x1ecc3e8825103ca 0x169c3d487c10f72 0x88403084b10b52 0x1ea44b2410d8d02) (w 0x16f451885eb024e 0x16411983210b22 0xc08680db01ae 0x5bc0bb828b04f6)))))) (w 0x88423680610d02 0xe258800d0162 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,136904700829797),(2,25389360799403214108672004),(5,163),(6,16711999540),(7,69827377799253),(8,16913473660),(9,14631420108),(11,1121523316177871012),(12,9798992004),(15,4464571480832016187412),(16,9445881522747994726607),(19,7674638256168252850309),(20,1026907036434858069),(21,139654688727166),(23,767612288778751894273256685609),(24,14228693133),(25,228705532493853),(26,8560320698774942154901),(27,114859390407723703217758212),(28,15436669071),(34,126455515504777),(37,1824144771766697990),(40,115461603328233109619753019),(41,7305658333200229924999),(42,15385413319319393968213),(43,16979255381),(45,9371945885879246176398),(47,1333121018260430853),(49,16980582631),(51,111233277801860082050605073),(55,2072782),(60,139649050722388),(66,837764099563708551),(68,4161183773),(69,1026907036435193956),(72,1024059),(76,15237379927543069704211),(77,75263823593770421912248452),(78,1026907036569444452),(79,1072088112769207109553175543812),(80,8389042205),(81,10330654112321578319948),(82,945824577319936425974219505708),(87,222653050953734),(88,16711999574),(93,1878047778421514269),(95,1148557008704290902),(96,631416522096983577911708770449),(101,139104932921560),(102,222656809050118),(108,8523817070),(111,1270067325613342747),(115,4612235516959581970452),(118,224857241894961),(119,62870636581019528467644549),(122,563016479579537428),(124,3910939451399428431876),(125,69824827482120),(126,1035953265332379689),(129,5792975780109901430917),(130,138552828133500),(131,1153061707776221399),(132,128461577598996836237328431),(133,767554864691446075213152927748),(139,207264854622246),(144,6287809437951726278513988089298948),(145,563016477431971876),(146,572025880340955196),(148,1153058409173942441),(149,14095024016102882517052),(150,1144031967324389497),(151,8120868917),(152,14056914439506230026321),(155,959370086870974611),(157,1153061707776245979),(158,169333179719709),(161,10773132750418941878276),(162,10773348923201055662084),(163,1026938377012428841),(169,828761848849604741),(173,34088082071593),(174,136904700829757),(179,446499648925451108525249122385554298781704),(180,140204712976591),(183,75264155229782054168494084),(188,574473397238435683150463410340),(190,4697759752),(191,119860794368133),(192,572025879401029680),(197,9371905325442704121897),(203,563016480653484092),(207,13826097309),(209,68726255427613),(213,1806001728584532012),(215,1896073721400377388),(216,1139536064412590180),(217,1687709),(219,262474118076930293647676858374),(220,42373645526096368761749253812720402577),(222,102266259734690),(225,175930384261226),(227,66526158225461),(230,1031448572636569773),(231,963886878959804444),(234,4612149944718371233828),(237,16913375373),(239,68726255427666),(240,1035945576267456614),(245,169328347742228),(246,1612464595372122159),(247,1035944469373296661),(248,68726255427637),(249,139103657705574),(250,7674777877104563585159),(252,228705666981956),(253,14020912673430744506413),(255,8389042196),(258,7221379702755242727682439632977940),(262,1657393387718156329),(266,11807177273346980290566),(270,1612358492499927091),(273,169330495414325),(282,1144032512986611838),(284,114852565026839242744496177),(287,11806393621721171148804),(294,4612235513112969232461),(298,180875367579668),(303,20804247611),(304,572024230268166182),(306,124826092160020613624643610),(312,114859316620748507757060116),(326,69827109380183),(327,208915598254109),(328,59153161093694031046224732977424089116),(329,851279847053607069),(330,1139514621721690274),(331,1139514621251829917),(333,32039670540121858879045636),(335,12416516149),(336,140204444393656),(340,9408879927867479441540),(343,1860056472005165118),(344,881443836964103230413219414052),(348,139654017310906),(350,120411020517511),(353,15089999660526044921902),(356,574473397570477072627467960454),(357,1139528367697264668),(358,188024743452742),(359,1950116915854942214),(363,1860166974467530839),(368,14315123807345938309124),(372,116561924366468),(373,68916446482411162749247630),(380,1612345298226176079),(381,6912925703),(382,756673462579666984),(388,126457663250566),(391,391859900986572820),(397,14020966716627682312237),(398,1837526928123871308),(400,216057591799814),(402,202317387915312),(403,93694850352376715713495044),(405,175930249560109),(406,391859901523525685),(407,138546787311701),(409,517285692445210994337682371364176338993196),(410,37480722248671019294900268),(411,33551454810262423126196228),(412,64080337249461892902092932),(413,1153043564894724256),(414,1144031411796615189),(415,8388943901),(417,33551602663459633196646444),(418,1878069770868719652),(419,8121065517),(423,180326282944580),(424,756690505009790997),(427,227057674674255),(428,207266398396503),(429,1842030525603495980),(430,13825712261),(432,229256563826756),(435,563009333962252373),(438,1076479072627450006),(440,11437458741348236861444),(454,14757823148216879308818),(465,940872212773703596302479622164),(470,169333179719700),(474,13208364209366274596947),(479,26391030841364),(493,21475876881),(495,136353737719928),(496,572025879065493552),(499,1333091880732508167),(503,10810269442293295915054),(504,117111814070405),(512,633897541623163939299553566911),(513,1040450275608510671),(524,68726254968849),(529,1878069770868924476),(531,954855486757838888),(536,140204511453359),(551,227054990180414),(553,69825901346857),(555,229256563826748),(559,13134568224770857869357),(560,59152836575139768046038293449472950318),(568,8191210155471317213326),(569,16980230228),(570,138552760303644),(571,1612442605139542023),(572,196819964190727),(574,8523669591),(576,4026925076),(577,972895731307806868),(581,113812205387921),(588,1819630178432065565),(589,153942903357460),(593,196819762864198),(595,21476401212),(596,572025880273805374),(597,15238055566999756415063),(598,1612356293946564646),(605,93095700780472947628744754),(607,37480722248663321169739820),(611,138554371571884),(619,8412422442476639387748),(625,5152301558848911588035202412298375),(627,9408839372927153684625),(629,4686035978764534849556),(643,1945622115810689074),(650,1751958533391728684),(657,69827377741911),(659,1144034166146474110),(663,77077507502626042832748701),(670,9445881502405955821775),(673,70126220951271896192008212),(674,77078282306397989200248994),(675,11806618847889209032720),(689,1022576860309104387222141550631),(691,1720444884026613847),(693,12544263398417475207174),(694,229254953082916),(697,1134999475543580712),(707,175930249445405),(708,216055242866692),(709,218254266122244),(710,8389304373),(711,1751958533056086060),(712,222652312633348),(713,224851335888900),(714,1950285696326287422),(715,1878069768117198868),(716,563005484463104020),(717,222659225034758),(719,3547445),(720,495452589698727998),(721,1769972931565568044),(725,3449113),(727,3514649),(728,3547417),(729,3318043),(731,3252517),(735,3252519),(736,5369266184),(740,139652271947804),(742,1121518367436087494),(743,1751958535203831884),(745,1783483730447679532),(747,1819512527466643500),(748,9372067502862004895868),(749,224307217989731),(752,208915733127269),(761,3547447),(763,8191322747111268819079),(764,1144040757645729833),(770,3547457),(771,8523817066),(773,3910984488494408310790),(779,3481929),(780,162730942472230),(782,1878068121400131634),(784,1783483732595425356),(785,756685010740740136),(787,29139809894420),(788,77379738957528052402806944),(790,1878060425020088388),(791,18790817812),(797,3449175),(799,3449189),(801,927853683961716870),(802,69277353566295),(804,1580821747216007212),(805,7637744768020833730696),(810,8120664112),(813,115465624213971494951698470),(814,963825851366547497),(816,9187519006129857659048),(818,3449191),(819,175930249289745),(820,117658281279574),(822,69827377963109),(823,140754602672239),(824,30830781623002576042762246),(825,4686036005155565453360),(826,1117012568181407864),(827,311994441502579288907440308268),(831,3481969),(832,68726255165481),(834,8121016407),(835,21542658055),(836,32039670427514273861378054),(840,66527701630993),(845,66524480446484),(846,170979897286676),(848,1860047126156468294),(849,8120680508),(854,3137893),(855,202318528946193),(865,1788117074863382532),(874,75869282695316662652690638),(875,991239),(884,107607015996085506029576196),(890,1024045),(892,1144039658134085701),(893,29058572326),(900,8120680465),(905,1035913683047981077),(906,140204713033950),(917,186922681139205),(927,8120885333),(931,6493974569610130817105),(933,186923755413533),(934,5704810516),(936,1116972980930379896),(937,126033652911562739270451205),(938,1153058408234655928),(943,202316515500080),(950,8412530535465772695652),(956,208915598884893),(961,140204712845502),(966,126452159528988),(968,7674638256168252833927),(970,1787976885586771972),(974,56630687875110),(976,222122824515613),(977,14021056788619290386500),(979,9445881522747860230306),(980,3416421),(981,4058770140507771895876),(982,1860055372158091323),(983,169330495422517),(984,114852638899383930502725678),(985,3383639),(988,3383607),(992,3416445),(994,1720444884832018494),(996,47834259308564),(998,572025879065829446),(999,138551150108828),(1000,20804255797),(1002,3383679),(1003,3137917),(1005,572025879401390160),(1006,1387177408264028189),(1007,20669964317),(1010,1396185711593791535),(1011,507921),(1012,208915598630972),(1013,3911137635074820390988),(1018,227055460081702),(1019,68726725001276),(1020,3416405),(1025,7748727289708029807475262499643431),(1029,210015244755038),(1030,3137857),(1031,4161241141),(1032,210563859578960),(1033,3023207),(1034,32039854985043497118449708),(1036,66524010545172),(1037,1044962122310688903),(1038,3416373),(1040,2924885),(1042,140204444549335),(1043,3514709),(1045,3088705),(1046,9408654724793481052317),(1048,4686022494356817559590),(1049,3383655),(1050,229254953082909),(1055,14094852773211955454014),(1058,69827377963116),(1059,169882936098876),(1060,1139536064413335652),(1061,21476286524),(1062,4161142822),(1063,170432825540646),(1065,2629929),(1067,1878069770868924436),(1068,1017933926738911410),(1069,18790645767),(1070,69827377815593),(1071,3449161),(1075,140204444410040),(1077,3449129),(1078,169328817643556),(1081,21475876912),(1082,631425289318279795305568993495),(1083,1711436586065633325),(1085,208915733127276),(1086,170432825565222),(1089,180325276221445),(1095,8191340761509778399374),(1097,208915598884909),(1098,1711436586065240109),(1099,3514697),(1102,138554371514557),(1103,180325276237865),(1104,186923755413524),(1106,98966516178965),(1108,8043735294171023548500),(1109,14021056788617746677780),(1111,9408839379524223475862),(1113,180324605132841),(1115,15385147574503101579341),(1116,186926976639044),(1117,3547433),(1119,20804427814),(1121,9408915964910768808070),(1122,15385147566807593812028),(1123,6936818032816577216652),(1131,2695449),(1133,8523522101),(1134,227057674731558),(1135,140754603188414),(1136,963856087936049173),(1137,47834460397588),(1138,26642366473),(1139,3481897),(1142,572013780746444808),(1143,2793492),(1144,5704925204),(1145,1657385143259996197),(1146,2629913),(1147,180324604715016),(1149,1720444884832018526),(1151,13134568224772871036973),(1154,1824111782659244038),(1155,20804182054),(1159,1540401502702059558),(1160,8560320698775009263749),(1162,4026925064),(1163,8523849788),(1164,229256563998828),(1165,1711436586065690677),(1167,62870636653085369849487502),(1168,434205),(1169,5369282568),(1173,1711436586065633340),(1174,108207052182773762571952211),(1176,11363757328498919055401),(1179,139648513851476),(1180,631419243840446821342454792354),(1182,3121509),(1183,1148557008637190350),(1184,120411020517574),(1185,70126147164342885991891080),(1186,812187196989031196101783388166),(1187,1031448570488528965),(1188,77078245408419437501218966),(1189,8523317298),(1190,4686035991410395021341),(1192,139104932765880),(1193,1148536666665402503),(1194,68725315903541),(1195,169881325183005),(1196,4685959440113609506864),(1197,3547156),(1198,56630687997972),(1201,881501563282706316697627066372),(1205,69827377963068),(1206,66527366463575),(1207,572025880273731646),(1209,1035944471051493460),(1210,1035945576267300947),(1211,1878069771003273284),(1212,1022420481855627428),(1213,22012264465),(1214,1022418282630906004),(1215,1044962115666780247),(1216,207263780380679),(1218,9371702650813008240680),(1221,69827176546364),(1222,8449437547608159715461),(1224,1477236208819552264),(1225,208915598770235),(1226,16644513833),(1227,8191210140627708829838),(1228,208915733127228),(1229,4686035992510107975709),(1230,1720444885033402430),(1231,1135033560404377661),(1232,1396256639087788155),(1233,1130533264211607716),(1235,1135032458745126981),(1236,24696938544),(1237,188023401275411),(1238,3023129),(1239,118209647976595),(1241,18791178259),(1242,20804255763),(1243,544961945942671368),(1244,544961945942654984),(1245,954848891298807869),(1246,70126147164347284642439316),(1249,991273),(1250,1612345298024710185),(1251,68726255427601),(1252,59244043621148172366184581),(1260,208924121587772),(1261,1711437685778587708),(1262,114857251049340193007632444),(1263,208915598377019),(1264,1117010915222388856),(1265,1720444884831576111),(1266,99516339626118),(1267,9150431836806961201300),(1270,1139542110049312935),(1272,1139528367697362984),(1273,1878069770868924493),(1274,25502392379),(1277,1139547059529613432),(1278,153937332477957),(1280,8120336392),(1281,3088392),(1282,991240),(1283,20804558910),(1284,1603340847884836932),(1285,229256563998780),(1286,991252),(1288,66527702065237),(1290,188023401275474),(1291,117111814160424),(1292,195720251220053),(1293,1720444884026376251),(1296,1878056575655444533),(1297,8449455563656137965702),(1298,1148548762098712766),(1300,186923084324932),(1301,21542109192),(1303,180326685523973),(1304,11438305440068817715206),(1305,8412688192243149996164),(1309,68916815471344631917691028),(1311,563017030878871612),(1312,7859209291242790887558),(1313,26391030841352),(1315,186923755462741),(1316,841831266753547104911782150164),(1317,1130504673687797908),(1318,14462706768234515324934),(1325,1396277519539568659),(1326,1148555359436914863),(1329,153937332297736),(1330,9445881521098660233422),(1331,13209264942486425100350),(1334,77380661294731738014671008),(1335,1720444885033402462),(1336,3022856),(1337,7674638264415596716172),(1338,6493974569610130817159),(1339,62870046285214667521507464),(1343,1603350193599430733),(1344,99143944944950097314693188),(1345,170431214927919),(1346,6287809451552326234636451158573060),(1347,13209345994085242626116),(1349,210015244632123),(1352,131407076188294),(1355,4612176960270029504558),(1356,139104932790456),(1360,196819494387791),(1361,1720444883556876350),(1362,196271214993468),(1364,6678478045741919027240),(1368,1603350193733673028),(1369,4026695697),(1371,22012280849),(1372,8449437547608159789189),(1375,572025880273862718),(1377,563017580701925422),(1378,8120582182),(1379,170436315299878),(1382,169328817643540),(1383,8523849757),(1384,229253879316548),(1389,66526158405700),(1390,1387155418031472669),(1391,140754603065534),(1393,140204713124015),(1394,9445705861470195286161),(1395,1148536116573946006),(1396,4021845121114304888878),(1397,972894631594926228),(1399,210015244730478),(1401,34088082022438),(1402,140204444549336),(1405,999917878962151559),(1406,1121518367436087431),(1408,1040453574143393927),(1409,20804788274),(1411,2293777),(1413,197370860421158),(1414,1860056472005304382),(1416,1130525566757953671),(1421,1153061706836607121),(1422,24696963089),(1423,138554371571901),(1426,202317522141225),(1427,208915598770229),(1428,1720444884764966974),(1429,69521425955105635693084806),(1430,14463643525751222108166),(1432,1711436585125765173),(1433,208915598762037),(1440,140754200363221),(1442,208915598884941),(1443,837764099563724943),(1447,16040902799),(1448,1697904893777846279),(1450,1603336999258464292),(1452,30829305680793252013326340),(1453,68727597416477),(1457,6247229764068414440926157362839558),(1458,139104932782264),(1461,1860157077789138982),(1462,66527836299302),(1463,116558701961237),(1465,32039855016569794759639046),(1466,21475876905),(1467,8523817001),(1468,1657394487230062640),(1471,10920927384338698674184),(1473,1396172513494868009),(1474,1720444885033345086),(1476,262473513724754995070386872324),(1478,8120508436),(1479,1333122117772058632),(1480,8560329651542263783486),(1482,32038674240281149647765508),(1486,1477236208819552297),(1488,207263780880446),(1489,222108462866476),(1492,572023680042459206),(1493,12544168813478311010341),(1495,1333091880732368901),(1496,227056332455986),(1498,175926021685289),(1500,208915598770267),(1501,572025878931275824),(1503,162730942472228),(1504,34088887427092),(1506,111232096363470263503101960),(1507,18791178269),(1509,6912720937),(1510,139103522553884),(1511,69827377815605),(1514,93098061459272188368846852),(1516,8523817013),(1518,32040039506528530462138412),(1520,1035947774888738918),(1522,56631627538517),(1525,981897982156013608),(1526,140200551743650),(1527,1387176309222187044),(1533,1022615853111018776673693253695),(1535,6494042131851214160008),(1536,14315123785353289572356),(1538,1387164214124494893),(1539,1135026966891733116),(1541,991279),(1544,224855832305670),(1546,1720444884831682607),(1547,11363685274753373192237),(1551,75264155684703894810968198),(1552,9371990951566763212966),(1554,1116978477548609557),(1555,139104864895004),(1556,1121522215793655977),(1557,1144000075715485717),(1560,8276169015705756936495347660415054),(1561,136349106503689),(1562,169330495365149),(1567,139102448680988),(1569,18790645777),(1570,1117012568382251128),(1571,6912925737),(1572,314473948358500805854194155564),(1573,16979230748),(1574,1819512527667970077),(1576,572025878931275826),(1578,27717001269),(1580,140204713124030),(1584,7674566190327542120583),(1585,139093858558005),(1586,4026966036),(1590,1477237308465381417),(1591,1787944996394024964),(1592,222122824515644),(1593,13134568224772870938629),(1594,1117019159478853673),(1595,139103723774005),(1596,14906410421716353663005),(1597,139649251532840),(1599,122060220833990),(1601,93695661991115305863421973),(1603,1950234567625785373),(1604,66527567396893),(1605,21475328017),(1610,1603340847884836949),(1615,9408884439714182652111),(1616,2293765),(1617,314474552821487180410968842286),(1618,224871670333446),(1625,140204713033943),(1629,126457864577158),(1634,1711554783766814797),(1636,140202162692246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752834 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3411883d30cc1 0x1c8405c854280c3 0x1c94228848f00c2 0x436058800d0442) (w 0x2b34028828b0b45 0x16a42d3881d0faa 0x250c2de832101ae 0x121c01d881b1462)) (q (w 0x9440af81e5183e 0x34110846d0fa2 0x114424980b10766 0x5c263846480a3) (w 0x2d8c43681bf0266 0x35c02c80ab02ba 0x17c440e85af01b6 0x18c11080510bd6))) (q (q (w 0xc08684930016 0x39a00bc451001a 0x12940b7815d016a 0xaa028c00d093e) (w 0x1d641e98af51296 0x341108c650172 0x14400b82830926 0x5e001800d021a)) (q (w 0x1b0c1c580df0131 0x16cc31381390242 0x1ecc2e985d71906 0x8843dc825102c2) (w 0xe0c030875c8057 0x3411087771762 0x9ec4ef40518162 0x1f7449880510056)))) (q (q (q (w 0x16a42d3881d0f82 0x5c0bd806901b6 0x3405882210006 0x362e782e08007) (w 0xe03180030021 0x5e1458c170aa1 0x15fc2ba88750aed 0x1002015c41d07a2)) (q (w 0x107449f8cb30a7a 0x299418f840680a3 0x95c00040618276 0x2663eb89da80c7) (w 0x2c61ca80cf0789 0x145206fcaf50e61 0x10944c2410d854e 0x18a42e641218812))) (q (q (w 0x4ea093c3d10006 0x1a2209cc003082e 0x35a09dc16b02da 0x11bc2b1415d86a2) (w 0x23ec5d483b516da 0x5be3ea88330996 0x2a2c20682b30f61 0x1f042b38a6f157e)) (q (w 0x147434687d50d1e 0x12d4479845a82ef 0x2340238cba830f 0x11e01c8075123e) (w 0x236390873f0e45 0x93c112813b12b9 0x19042f9879d0656 0x62617983830776))))) (q (q (q (q (w 0xab434c85950d19 0x152c2b98916832b 0x31e06380008353 0x190a0dac22b0001) (w 0x44408a83fd00f6 0xfdc3ae41bb8916 0x7045f741d38f1e 0x9fc1a382c71236)) (q (w 0x75e1bf88a88383 0x202a0f1c0e91895 0x79e28f868d0faa 0x82e31a86ab1155) (w 0x2108c2990001 0x90400041498292 0x8ae1228000844f 0x20a9c1530001))) (q (q (w 0x91c000422d8486 0x8f61248000845f 0x2062c0c50001 0x32400040c38186) (w 0x5360a680008193 0x2114c2290001 0x554000414f829e 0x5660ac800082ab)) (q (w 0x2120c29d0001 0xa5400042438526 0x91e4c68000848b 0x2124c9790001) (w 0x26bc000424b92fa 0x9664f3800084af 0x212ec9ed0001 0x2ae400042639552)))) (q (q (q (w 0x9a6520800084cf 0x2292135c76d0001 0x20b400042318462 0x9be3d3800084db) (w 0x213ac9c90001 0x26f4000427b8592 0x9fe4f2800084fb 0x2149ca230001)) (q (w 0x5e400042959496 0x4de09b800082f3 0x2060c0c10001 0x15400041b98372) (w 0x21cc3f28c788003 0xc3ad4055855a 0x1d4c11d42998ec2 0x1a642cf868f017a))) (q (q (w 0xb1e410874a853b 0xb262ae84af192a 0x1b8446d84050ead 0x2f3c3b882ad0112) (w 0xb561fb87708113 0xb7614c80570ed1 0x1f045dc89f31029 0x46c4cb42e18962)) (q (w 0xc1e12584668607 0x90a161c2790585 0x16420dcc1b909ce 0x752188cb9507ce) (w 0xe8a09fc28b027e 0x9c2145ca09127a 0x362138c81d0f82 0x19b43ba40d98996)))))) (q (q (q (q (q (w 0xc8e3c387850f12 0xef2198c9bb0581 0x1f543d987f51006 0x14743468b910aca) (w 0x15945038460868f 0x79c12fc25f0816 0x12443ac89dd0962 0x1d7426984d1068e)) (q (w 0x1ea434c85f30a96 0x79e28e868f0f82 0x5dc0f389c30e41 0x1a34299816f0eb6) (w 0x27120b7c7570a3a 0x71447f41778a06 0x79e3ae8606838b 0x29b2197c057065d))) (q (q (w 0x73c3754347883a 0xd9641383a48693 0xa0414186690dc1 0xdbe46f877286d7) (w 0x1ee45c1887d054a 0x16041108add0bba 0xdd6001876902ca 0x1f543e28a1b1891)) (q (w 0x824107837706f2 0x32544ac87ab0cae 0xe06265844d05b2 0x12b204cc0991709) (w 0xe1641884ff1616 0xd9a130c16504c1 0x43460043678962 0x154c29a8238821b)))) (q (q (q (w 0x1cbc39485730b0e 0x18141fb83f90db2 0x148434787c10d32 0x1cc211cca170696) (w 0xfc2c9439192d6 0xe560aa822e807f 0x33240158101024d 0x1cc406f841d0afe)) (q (w 0x49e11c872d079e 0x15cc09389170e5d 0x299a093c3f707f2 0x1ae435985f30cca) (w 0x49c3918c7b15de 0x1c9c26585330abe 0xe5e11c872d0006 0x17fc42f82f3156d))) (q (q (w 0x1cb400187270cce 0x1afc09387230472 0xfe436c811d0733 0x11241be83988747) (w 0xfe436c8a170746 0xf4c1cb87310afe 0x421cbc2390e5a 0x8e4396839707ee)) (q (w 0xc0908726872f 0x49c39182390e5a 0x72c15f4127872e 0x310a11cc20f09e6) (w 0x239450043978172 0xe8e1bb84f08733 0xc2202ac90500a9 0xf4415ec941057a))))) (q (q (q (q (w 0xcec1a38bea8613 0xf44001857f020e 0x126c4d68b1c874f 0x132c5f58ae50d7e) (w 0xc39383a70e62 0xc2219dc3d10676 0x24b2184c0030652 0x1de44a6869f1066)) (q (w 0x160439785730a66 0x1cc426583090676 0x1c9c36c83d1074e 0xcee00181270e42) (w 0x15cc105c95b0415 0xcec39189f1065e 0x1c841a881270e42 0x484391433b824e))) (q (q (w 0x48620f80030e4e 0x1cc21d4c0030da9 0xc7c1d48a650352 0xc093854b080e) (w 0x26b406e41a98612 0x1afc1a88065163a 0x132c0938721023a 0xaa06ec0030e4e)) (q (w 0x1cbc06e873100a2 0x10f422185290352 0xd444ae40518006 0x49c39080510e46) (w 0x48419d80030e4e 0x1a642d8815c80a3 0x1c84028872d0a3a 0x144c5734051824e)))) (q (q (q (w 0x3cc07182b9045a 0x43c08a8373014e 0xec06880870ad6 0x10e421e841b0696) (w 0x9cc218839081bb 0x14341148259037a 0x188c123815902a6 0x95c06e826301e7)) (q (w 0x2fac379872904b6 0x1cbc17e83fd07da 0x1fe439f872307fe 0x1c8439685190d1e) (w 0x13842b840dd824e 0x25ac2a987310a62 0x48637982730486 0x29c131803b0ad5))) (q (q (w 0x57609387210e52 0x9640ac82570c45 0x10ec06e83010242 0x1f0439f87230836) (w 0x146434787f902ba 0x2fac1a582fd0e5a 0xffc39783fd07da 0x37602881270e42)) (q (w 0x1bcc12d825701e5 0x1cb4093872105fa 0x1fe40ae80dd15f6 0x1c8c20d85190d1e) (w 0x2fac1a5872d0e7e 0x1cbc17e83fd07da 0x49c390805107fe 0x224c5d1818881bb))))))) (q (q (q (q (q (q (w 0x1f041ce8b730a6a 0x190431c86050ff2 0x25741dd80ad019a 0x1c8c17d82f30706) (w 0xfb45f5834b0e52 0x374001872707fa 0x1c8402883ff0e5e 0x27d409d40f3824e)) (q (w 0x1f0419581218ad6 0x1ac40b686050ff2 0x132c5c288310d72 0x1ca43988c7b0a66) (w 0xe9a0aec1270e42 0xc393815d0236 0x1cbc06e80f30836 0xfb45f5834b07fe))) (q (q (w 0x8ba028c05107fa 0xffc39740dd9172 0x284402887250962 0x14439281270e42) (w 0x576258838081e7 0x209406f872f18f6 0x1c8439483d10196 0x125c3938725024e)) (q (w 0x3cc39680510006 0x3ce0e5845e81bf 0x6263fc8bab0ad9 0x6a618c834d1321) (w 0xeec1c18ad10c71 0x1c9c1c1842705e6 0x1c8439f872d0006 0x1c9406f8723024e)))) (q (q (q (w 0x2cc47840df80a2 0xd4439042478706 0x2ac212cc0df024e 0x155c352863f084e) (w 0x1cb400187270ae6 0x15c19784b1011a 0x1c8402887250766 0xa2a046c0df024e)) (q (w 0x32c39785730962 0x109c24b825907a2 0x49c39080510e4a 0x1c9c046872301be) (w 0x2cc102408d8006 0x1fe43d480bb040b 0x148434c868f0b62 0x1c840288725084e))) (q (q (w 0x1cb406f86d9024e 0xd2c0094051811a 0x2361fd83eb0ad6 0x2ee34782d90311) (w 0x37e33a800317c1 0x175a093ca190eed 0x182c16041898622 0x169c0f186df01ae)) (q (w 0x15c3ae844f0bf6 0xab446f876484b3 0xbec0b58259054a 0x96602b82f30f3a) (w 0x96e15282ad06dd 0x98e1ff82c90595 0x98c16e428b8a7e 0x2d52131c0030a2e))))) (q (q (q (q (w 0x89c09987c50d5a 0x1dcc131850d0a62 0x9643ab825b0516 0x18c4a882dd089a) (w 0x254442480030a2e 0x164305425b80c6 0x36c160887313c6 0x16bc2fd86b901ae)) (q (w 0xab42f887b90be6 0x16c44da805484c7 0x1a6436b86050be6 0x73a15cc519055a) (w 0xb6417ec20507fe 0x1fe434c85b10eae 0xc0628f868f0f52 0x2a402a8b1b0ec9))) (q (q (w 0x312c0eb80d70dae 0x74c58386c507d6 0x17cc2d8830100ae 0xf5428f86990c0a) (w 0x96c1fb884913f6 0x70a02ac17b0a96 0x4b42a5805703a6 0x146434c86050afa)) (q (w 0xbf20e1c58113f6 0x1ea43fc86990b62 0xb644fd85190d1e 0x5ec0e188490eae) (w 0x98a02ac0550b02 0x2ba4618825f0ac2 0x190441f840d0816 0x19f435987a9190e)))) (q (q (q (w 0x8240d7835b0066 0xb04439828504ee 0x328419b41af855a 0x19fc12989b51862) (w 0x1f541ab8b0d0b56 0x18043438ca50f72 0x70e15685fb0bfe 0xb0202ac3f700a9)) (q (w 0x1dec3cc82ad0386 0x20ac0d741c38f16 0x146409681d30596 0x15f40e183f70362) (w 0x6be02b854b0b02 0x70e36b8c0b0429 0xb2c34c86050b62 0x152c1fb851903a6))) (q (q (w 0x25420ebc0570482 0x96414c425b80c6 0x6bc0eb805707ee 0x154120817b04e6) (w 0x2cc477874a835f 0x1dba0ebc25b0eae 0x9140ee81d71912 0x1dac38087670dc2)) (q (w 0x15602a8241035e 0xa5c3d789570dc1 0x1dcc1458ae304e6 0xb742c087570112) (w 0x6be00589fb0006 0xb740d7858104b1 0xfdc42489fb0006 0x2ec51041af80aa)))))) (q (q (q (q (q (w 0xfdc3ab40bb8d1e 0x6c402a851f0176 0x1044c841d7835e 0xa9c085403d807a) (w 0x1f4405581f30083 0x15c2a581d318ee 0x17cc566886d0282 0x147c34c859f180a)) (q (w 0x75c02b8c630442 0x15602a81af0362 0x51c0018c4705b9 0x15402883f713f6) (w 0x5a60b484728217 0x15402889c30215 0x5a42558764835f 0x148434683f70922))) (q (q (w 0x15f456f416980ae 0xab4350812d0992 0x148434683f7054a 0x5a40f982f31742) (w 0x6bc4e180510a42 0x20cc3ea865a82d3 0x7401f41b18996 0x94200ec3190626)) (q (w 0x1dca01fc27d043e 0x12220ebc76500ae 0x1a3a0eec4871186 0x2b6c28e84fd1232) (w 0x1fe43e087a284b3 0x6c42fd887284b7 0xab400187690426 0xdd4137810a84bf)))) (q (q (q (w 0xfdc1ff87570dc2 0x1dcc2bd85170e02 0xc3b4816504be 0xd942f2425f80a2) (w 0xdac23587af05a2 0x130c0a588e10eae 0x42c1ff83f7092a 0x1c045f6825f0a2e)) (q (w 0x4a402a410b98b2 0x15ec085805580c6 0x15412f410b84be 0x4a6408856880ab) (w 0x1dca02ac58100a9 0xc3b4810b0112 0x684028405580aa 0x42e0a780508113))) (q (q (w 0x1420a7c50d0459 0x57c48741a19852 0x97e242848705da 0x1da207ac0b301e9) (w 0x1cfc36242638006 0x1d9a13ec6c70d9e 0xfdc0e7428b8cba 0x74e19781d285bb)) (q (w 0x2bea09cc57f0271 0x266c19742fd885a 0xc460018a648603 0x9ba19bc4a10ced) (w 0x2c13d426f8afa 0xcee250834284f7 0x9c200ac0150181 0xa0c27540c18506))))) (q (q (q (q (w 0xd0e214852e84e3 0x138a0dcc1190371 0x113423b4087810e 0x86e10d8050869b) (w 0x1420a4c14900a1 0x12440284351892a 0x86610c805086af 0x1420c7c18f00a1)) (q (w 0x1ac028406d80da 0x5360a6805080d7 0x1420c9c19300a1 0x5cc028417182e2) (w 0x52e0a5805082e7 0x1420a8c15100a1 0x644028418d831a 0x18e03180508323))) (q (q (w 0x1420cdc19b00a1 0x67402841998332 0x6760bd849680a3 0x119a0bdc17b053d) (w 0xa0c48b429f8216 0xcb6179832c86b7 0x276371809d0d91 0x5a20b7c16f0ec5)) (q (w 0x1b404b43658766 0x82a039c0730436 0xc3c0420b8512 0x107c3ab436b8f16) (w 0x1b3c61988f686df 0x21ac4d5816686e7 0x31b403482f30c76 0x31d43b7416790be)))) (q (q (q (w 0xe4626683a286eb 0x1baa1d1c21914e5 0x11bc48343a7867e 0x5ba1d4c5010776) (w 0xfa4009416f8e7e 0xebe5528ab08757 0xec628d84570d1d 0xd5c22881511221)) (q (w 0xede1738482876b 0x620f4c1e9036d 0x45407080e3010a 0x8c0f540858222) (w 0xd4c1dc4023804a 0xcdc27840e18776 0x1ac53a40e3841a 0x5d418285448223))) (q (q (w 0x86010806e82eb 0x7ae20e89531655 0x1d8c3be80bb0a3d 0x55c17289a2841b) (w 0x2bac1d54157898a 0x52c23242e584d2 0x3b418e414b8986 0x2f401183a481db)) (q (w 0x1a3c3fc86990b3e 0x53411740238a36 0x93c13f8019043e 0xf0a05ec25701a2) (w 0x15dc2858b111522 0x7145d1431d8aea 0x70402082c0838b 0xfbc5ea40418506)))))))) (q (q (q (q (q (q (q (w 0x1e3c0118223038e 0x1a642cf845507fe 0xffc10641c18a42 0x17cc1108a830382) (w 0x2e220e0c5210d32 0x1a6c11180bb0046 0x70411886e71032 0x30d411085f31506)) (q (w 0x1e3429086990b3e 0x148434c859f186a 0x82426a84f68047 0x16d42e7858f06ee) (w 0x30411d81c9028a 0x108c66280b90446 0x1f0414187e90ff2 0x8c5998283053a))) (q (q (w 0x19fc3e086990b3e 0x8e290868f0d2a 0x15aa05dc4a70f05 0x1a3c3fc84bf0722) (w 0x2392060c6950cfe 0xde41cf8319070e 0x16c442d80c105a6 0x225c34787f90d32)) (q (w 0x45a060c5d30d2e 0x304066813b05ee 0x30615582a71746 0x45401380d10031) (w 0x9e08e80810432 0x86c03987910031 0x301c013826d00ea 0x107400582570686)))) (q (q (q (w 0x2f1c3764145823a 0x16c415281450383 0xb040e3c5210d32 0x181464580bb0da2) (w 0x2f320e4c5210d32 0x23464a80b304de 0x13242ae8479095e 0x2c2be853f1966)) (q (w 0x71c34886d0841b 0x148415d80c10396 0x9fc289822e8183 0x86c023811115ce) (w 0x51405e8bed00ea 0x302023c11f0016 0x1ea415382ab0522 0x11a060c5210d1e))) (q (q (w 0x1b440a28bed0292 0x2c07480c10e12 0x148434c82730be6 0x9cc2d8820d0382) (w 0x1ea434688330392 0x148434c868f0ff2 0x1e3c1378126808f 0x1a3c3d4800b008e)) (q (w 0x16404640478a42 0x1e041ff87131402 0x1a3c3fc80470f0e 0x2f1c16e40478a42) (w 0x147c34c83ff0b62 0x11e0118047020a 0x25403b807f0025 0xdf4009407f8f22))))) (q (q (q (q (w 0x1fe03f808d86fe 0x454285803915cd 0x6f2060c41d1292 0x1e4404a807500fa) (w 0xca408382bd088a 0x1f6005806b00fe 0x2560dc806d0205 0x95c20e80d10032)) (q (w 0x46c06880c081d3 0x3a4060410784fe 0xfb40bf807281d3 0x6e60668a0c828b) (w 0x19541078ba30dae 0x1f042a589d90d46 0x3a20e0c5210d1e 0x3a608d800b020e))) (q (q (w 0x1f2083c1450031 0x2fb415a81070436 0x2c08d825701d2 0x26a40dc8ba280fb) (w 0x1a5433f82bb0dae 0x3341cc41458a42 0x302c36b85d70ba6 0x9e40a289b50373)) (q (w 0x148434c85f3050e 0x1b9c03e86cc838f 0xa1c0a28709038e 0x11c01181c10512) (w 0xdf40788c608383 0x10c44781130026 0xa940dd80d30092 0x109400a83fd0d46)))) (q (q (q (w 0x322c0e7827d0236 0x1a64302851701ea 0x7043b581c70a3e 0x8e011873f008e) (w 0x2d40f180410ec5 0x1f7c34d86df0156 0x167c2f986050eba 0x146c34787c10d32)) (q (w 0x30fc3b140418eb6 0x10602082830502 0x1b7c023c6d70429 0x1d7415282ab01d2) (w 0xcc2074c6c50082 0x1b143b180e900fa 0x18142d88c8b0176 0x8c02085210d32))) (q (q (w 0x13cc48284988177 0x312c25789b508f2 0x32cc2ae82a50992 0x1d8c2be853f0f06) (w 0x2c1c07440f18eba 0x148434c85b10c0a 0x1c2403e86c481d3 0x19fc07889bb01d2)) (q (w 0x18142f985b11066 0x148434c868d0d2a 0x1d6c02080bb04e6 0x2a8454b40418046) (w 0x2ee2af82d680fb 0x1d6a074c1690ead 0x1a5c44b868d0176 0x8c02087570a3e)))))) (q (q (q (q (q (w 0xa9433786a08047 0x2ee0af819a8083 0x3d2070c0e10821 0x44426b40f18512) (w 0x464045814d031e 0xc9419984f881eb 0x144406e418f9772 0x12bc235846505a2)) (q (w 0x188425b855681bb 0x9cc06e41c18fd2 0x71e153833a81bb 0x962010c57d0041) (w 0x119423384af05a2 0x25a0e4c4510216 0x72e08c80750436 0x96a0e4c3570391))) (q (q (w 0x93a0f1c4af05a2 0x11641438503028a 0x57c01f414585b2 0x74434c80510be6) (w 0xb403784c70a32 0xd464f834105d2 0xd5c085846508ce 0xfe011812f08a2)) (q (w 0x5cc03580d100a5 0x29741364053860a 0x23c0398b46841b 0x254038806d115e) (w 0x301c029827f0032 0x1b4408f83ed002a 0x225c102897b0dda 0x1a5c2d887f90f52)))) (q (q (q (w 0x1df428c86990d1e 0x8420e803f134e 0xfe0058023025e 0x14410f815f1589) (w 0x764174802d045e 0xd41a084c703a2 0xd5c085846508ce 0x1b22047c02308a2)) (q (w 0x29c1358c4300a6 0x53c0a4820c812b 0x3d42434149847a 0x29743648a25052a) (w 0x322c5f684dd02e2 0x52413982110486 0x1b8a07ac001012a 0x181407a80f10002))) (q (q (w 0x146434786990b62 0x14340c9822e81eb 0x5c452e8a25090e 0x5261368bed09ba) (w 0x6fc4fa89b30371 0x1a6434787c10b62 0x5fc013414f8a32 0x5d464580190d92)) (q (w 0x2fb40a48a5d04e6 0x95c04a814f04da 0x16c420e86e307da 0x49c34c860501e2) (w 0x9e28c868f0f52 0xa1c13c80ad0371 0x49c013842310ae 0x3d428c868f0f52))))) (q (q (q (q (w 0x8401f808f083a 0x9e09780230016 0xfe39f80bf0045 0x41409781c90045) (w 0x5140cb4095807e 0x1a3c3d486990be6 0x2543b384b10a36 0x1cfc013803f020a)) (q (w 0xfe36b823e804f 0x2562df8a5b0b15 0x9c011802101d1 0x13f45a881b6817f) (w 0x7ec49586fb1662 0x1f0434c859f0962 0x3a6141851d0d1e 0x11441ab8c9f0365))) (q (q (w 0x1d642588b2681e3 0x8c36f876301e2 0x167c09e868f0f82 0x2fc3b1851d0d32) (w 0x3a408640f1804e 0x13f400b82210246 0x241c0f28b5916a2 0x1f4400f80b50156)) (q (w 0x2fc3b180f10eae 0x1a3c2f9859f0f82 0x11b4110851d0d32 0x5e013875d0046) (w 0x13cc27882030e8d 0x20410c820081d3 0x20626e8171056e 0x47412b810704d9)))) (q (q (q (w 0xcc4155804681e3 0x20407886df008f 0x16c4302875d00a6 0x19fc35786c50d32) (w 0x23c3ac851b0d2a 0x5c00580210ec6 0x41a047c0270046 0x9b410d80750222)) (q (w 0x20408e8425002a 0x20402383488103 0x2c28b8b070d8a 0x23c00b875d0046) (w 0x1a642d886050ec6 0x5e01380bf0a3a 0x8e2be8347127d 0xd2013c2110729))) (q (q (w 0x9fc14940478492 0x23e11488588103 0x5a05fc2130a8d 0x2ebc39540179386) (w 0xc5c1aa8b2481e3 0x1ba07ac06906ee 0x38a083ccb306da 0x86c48f40e3978a)) (q (w 0x15c4041836317da 0x4360058a650aea 0x1ae035806d0031 0x282a036c7df08e9) (w 0xa942bc85310506 0x1a3c03685f30fa2 0x1c5429086990b3e 0xe3c0f58c7f06d2))))))) (q (q (q (q (q (q (w 0x852036c017079a 0x1e3c376811702d6 0x1a642d886050f0e 0x1b2408e82ea8223) (w 0xd84067801905ce 0xc544bd80590222 0xf3424182d107f2 0x148434b88970d1e)) (q (w 0xda438a806d04d2 0xc7c176803906be 0xf340f5895318fe 0x2c00b838f1992) (w 0x1bb41f882a880b3 0x5a036c00b002e 0xed437140cf87f2 0x2c00b82a90762))) (q (q (w 0x1f7c0368283019e 0xe3c1e6840300de 0x1a642cf801700b2 0x100c172406d8a36) (w 0xe3c1e6895318fe 0x164036806f8016 0x166a02cc9c3002e 0x10bc02c406d8dae)) (q (w 0x12942508aee80b3 0x1d45f680848223 0x49a03ac00b00e2 0x1baa08bc1110d5a) (w 0xd5c23241239242 0x4be1a8852a824f 0x219a09ec19d0195 0x63419c414582f6)))) (q (q (q (w 0x119423181510322 0x142429880e7095e 0x464001810d0a56 0x23d431740e786a2) (w 0x235c4bd410d858a 0x1c400c4149872e 0x1ac08f864b00fe 0x25c03b8012829f)) (q (w 0x1ac08f8c45029e 0x25e10c8bfe80ef 0xf2a08fc4cb0251 0xe4c072810f0072) (w 0x39616d88828073 0x2b32094c2f1081d 0x954072414f908e 0x2c0de415185b6))) (q (q (w 0x5fe005829682eb 0x9120c6c00b0485 0x2c49c41918016 0x65e005826c8327) (w 0x26a0dcc00b04dd 0x2c5f6409b8016 0x2e0058084837b 0x1d82042c3ff0245)) (q (w 0x2143cb83f90b1a 0x231c0ba40858246 0x19a091c09702fe 0xf4404240678cfe) (w 0x7660de800a82ff 0x32a0f2c3510a51 0xffc25d41fb86a2 0x8dc4508c628403))))) (q (q (q (q (w 0x8341ff8b6e841b 0x31542ee862b0402 0x23422442018442 0x524369841f023a) (w 0x1d9418485810df2 0x5fc1fb81fb0402 0x4040834149810a 0xc0a480230f06)) (q (w 0x2c9a011c17f010a 0x1aac5418aa11586 0x167c27d85eb0cc6 0x8841d6814f0b2e) (w 0x1e2419e81078506 0x1f6a0a4c00306b6 0x12c42f084cb0262 0x53e0a480108263))) (q (q (w 0x15fc1a381010639 0xc66481eb083a 0x8c0a78085071e 0x1d6a080c08502fe) (w 0x53e3c48775001e 0x1d920f5c58d0eb5 0xc0f58bcf0b1a 0x21401181fb8022)) (q (w 0x46c1a342018202 0x41c5b7820d8366 0x804001857f03d6 0x21401180110202) (w 0xfd4009402382fe 0x52404241018836 0x41e04283f70022 0x8c042817b1531)))) (q (q (q (w 0x41c04281fb02fe 0x8e0428023028a 0xab45e781ef04e1 0x66c0228088820f) (w 0x81c159815a808b 0x49e22881268113 0x80c10b80770d9d 0xafc406899c80ef)) (q (w 0x4e40468b1a828b 0xfdc16541498afe 0x248404280230022 0x2f0402085dc82b7) (w 0x2e8c193417b959a 0x2ac22b85910bd6 0x4fc0ea814102f6 0x1bbc2bf81e50dc6))) (q (q (w 0xa0c3738bcf05f6 0x1b9417983d30736 0x21401186e10006 0xc19686e4827f) (w 0x1b8409f82830dbe 0x24840ad80850046 0x26640a486ee827f 0x17fc3528c8b017e)) (q (w 0xc372821302ce 0x1a0414183d30736 0x4fc0ad80230dc2 0x1b7a05fc0851242) (w 0x24840ad80bf0b1a 0x15602a8770817f 0x4fe13980a70901 0x21400883ff017d)))))) (q (q (q (q (q (w 0xbe440983908283 0x56e1fc80be8293 0x1dcc2bf842501cd 0x2fc0428003020e) (w 0x2acc36381f10ece 0x1d5c05c81410506 0x17ea05fc02302b6 0x16444078c710082)) (q (w 0x15fc0bd80b50156 0xa0c08382fb0eca 0xc3ad82f30eba 0x2fc0a0815b010a) (w 0x10605f814112aa 0x56c011858d0ead 0xc0f540238282 0x5040ad8023188e))) (q (q (w 0x113a011c0850082 0x2f64011404197f6 0x2fe0f98786810b 0x2cb2073c3f70dd9) (w 0x88400f86d70642 0xddc44f401f8046 0x2d145ee410785de 0xb345508389112a)) (q (w 0x1f441d483bb12da 0x1a3c3e086990be6 0x146434688330f66 0x1e4a0a0c2f30046) (w 0x56e25284a115de 0x2bbc15785390251 0x4a626587d5055a 0x1d920b3ca0d0045)))) (q (q (q (w 0x1e6c0b380b907ee 0x2e449b4085810a 0xd6c05086ef03fe 0x181401f4085810a) (w 0x2d401185190d32 0x1643b582830156 0x8c02c82d4807f 0x167c00b83ad0143)) (q (w 0x21401185190d32 0x5c01f80a08173 0xfe04280b90046 0x20cc17984a30281) (w 0x28601185190d1a 0x3431087950629 0x8c39f8b45001b 0x1a642f9801e8173))) (q (q (w 0x38a00fc0230a32 0x3429b8379096e 0x1f0434c88bb0172 0x1cfc34a867f0d1e) (w 0x1a5c44b810700d2 0xd62006c0230a32 0x4d404f40b98abe 0x22ec1098bbf0466)) (q (w 0x2d40e985190d32 0xfc0b3801f0156 0x21428c80b90046 0xfa04fc023007e) (w 0x2e34011401f803e 0x8cc3f4800c8173 0x1a6445d8bbf16fe 0x8c28c868f0f82))))) (q (q (q (q (w 0x84c05580b500d2 0x1f0400f80b91666 0x2142af85190d1e 0x3604f8023007e) (w 0x3404f80a1007d 0xde400e864c801b 0xd3c51487eb081e 0x1a5c44b868f0ff2)) (q (w 0x1e6c02c8770803b 0x1dac02c8792803f 0x1dfc02c87668047 0x21600b81d6807f) (w 0x27e37780590dc1 0x4b2050c0170ec9 0x3404740ab802e 0xae4376408f82ea))) (q (q (w 0x2d63c7801f07f2 0x36405f835712fd 0x14205cc0b50766 0x9ec06cc1731036) (w 0x131c58f81d1026e 0xd5c093829f0682 0x2e432280bf08a2 0x3405a83b30216)) (q (w 0x44430340b59386 0x2e6290868d0faa 0x1faa05ac3f70169 0x68205fc37907ae) (w 0x1e5a071c00d00c6 0x2d605a81078022 0x290a096c0c9076d 0x4d6109806902ca)))) (q (q (q (w 0x23b205ac3f70169 0x1e5a0a0c0690426 0x18c097416787ee 0x132c130412f801a) (w 0x49c44e846682e7 0x42c05a854b06ae 0x14d4449417b801a 0x8aa0bfc6210ba6)) (q (w 0x12a20cdc1b50186 0x3409641a1855a 0x89417a81e8825b 0x113c18d82530942) (w 0xa341568aef1606 0x1a642f986050a66 0x1a343ea868f0f82 0x31c4cf41b58a3a))) (q (q (w 0x87c257822f024e 0xe34207861d1772 0x13440d5864d0bb6 0x305413982790586) (w 0x2bbc44984a9136a 0x444156812b1016 0x152c1cd84550a66 0x343e080b50216)) (q (w 0x74e0368c708357 0x8c1fc809f0512 0x181434780b50356 0x1a343ea86990be6) (w 0x1ac07441ab8a32 0x12bc0ed84c9026e 0xd5c093825f02f6 0x1aec372811d08a2))))))))) (q (q (q (q (q (q (q (q (w 0x19fc3d9854b07f2 0xb5c2d88b070d2a 0x1a5c44b81b50216 0x147434686990be6) (w 0x47600681ab016a 0x47414489d903a5 0x1f0434c86050a96 0x47605a851d0d1e)) (q (w 0x132c3c2840307bd 0xf341c785331316 0xfe437580b50512 0x1e644f08cc88357) (w 0x1dbc1e6812d0356 0x3643a841ab823a 0xd04263813703a2 0x49c1da817b053e))) (q (q (w 0x66a06cc45106ae 0xfe43754127801a 0x1f42a84137823a 0x13f428083891066) (w 0x24406b87c90b4e 0x175a03ec28905e6 0x1f0403e80af051e 0x1e740b581370066)) (q (w 0x1e2c3c282fb05e6 0x6ac05a811d0122 0x42c05a854b01b2 0x270c06cc00d023a) (w 0x4de1fc83a6823b 0x36605a80d9023a 0x40457e80b10031 0x3641e7812d0612)))) (q (q (q (w 0x11941718b1e8203 0x4b607180d8823b 0xc0808769026a 0x92c08e410181b2) (w 0x3405a854b060e 0x3641e98100823b 0x114301884a8203 0x31c06b87cf0b5e)) (q (w 0x2d42a5811d014e 0x42c0bc82730006 0x3640318351025a 0xfe43724045801a) (w 0x3640018c47067e 0x1160228101016a 0x21ea05ac7b916d5 0x31e006899901ba))) (q (q (w 0x36623381e308c9 0x36411785eb158d 0x3760228035001a 0x3402280470479) (w 0xab40b281b0808f 0x18c1a880468203 0xc42023c00d0216 0x47621782fd1622)) (q (w 0x842096c32f00a9 0x341134135801a 0x5ee006822a82f3 0x8b20a9c00d02a5) (w 0x34117419b801a 0x6d6006823c8357 0x322061c00d0185 0x340a140c9801a))))) (q (q (q (q (w 0x74600682288287 0x5620aac00d02a9 0x341204159801a 0x636006818c83a7) (w 0x95a0c8c00d0321 0x3400241d5801a 0x75e006825c800b 0x65a0edc00d04cd)) (q (w 0x340dc4197801a 0x78e00682748373 0x520f2c00d12c5 0x3413f4015801a) (w 0x6006800083d3 0xc1a062c00d0189 0x3414f41eb801a 0x18e006806283df))) (q (q (w 0x532085c00d0215 0x34102414d801a 0x2f600680bc83e3 0x2020e4c00d0391) (w 0x340374081801a 0x36006802680df 0x1a3c3fc87c1018d 0x9e02281e70a3a)) (q (w 0x30fa063cacf0dd5 0x1e320f3c7630572 0x311c3ab41fb8572 0x8061e880e283ff) (w 0x5e40f485131601 0x1d7c19a4205836a 0x2c9427985390472 0x114c0b985fb0cf2)))) (q (q (q (w 0x84c15681010996 0x2054169839c8203 0x13f429c82f102d6 0x8e43e282af0362) (w 0x1fe434c8605055a 0x2a2c34a867f0d1e 0x146c34687d50996 0x81e0318b648363)) (q (w 0x68408881b103cd 0x114290868d0faa 0x1a343ea8b288223 0x280a0d8c4cb0a42) (w 0x305413c85d311ca 0x1e34299812b0656 0x181415682b9136a 0x1a3c3e086990be6))) (q (q (w 0x1e04290868d0faa 0x309c3cb420f8222 0xe7a108c20f0402 0x1f1427e82110166) (w 0x1143b08785055a 0x1922108c201041e 0x4a433f81090472 0x18c430285f31066)) (q (w 0x13fc10886350c56 0xecc54587c51546 0xab43c284cb0f16 0x1e82084c20f0402) (w 0x11e41ff86eb120a 0x17cc2d88665136a 0x42435c86b30c0a 0x132c3c58797055a)))))) (q (q (q (q (q (w 0x426100820f0f0a 0x4a640a82251605 0xe44189844b128d 0x217c1bb82f11542) (w 0x1ad433f86b30cca 0x88609d856a8423 0x19fc11c82110241 0x5b430287f90f82)) (q (w 0x20c435c86b10d6a 0x132c3c582ad0f8a 0x42402287610a66 0x804085820f0f0a) (w 0x5d40e881aa8213 0x4c05f88dc8243 0xbb417f815f0626 0x13242688485090e))) (q (q (w 0x225c34681950766 0x1a343ea815b0d2e 0x11941a082d10a32 0xd5c0f7855f0216) (w 0x37a05fc10908a2 0x121c17f8171011e 0x482047c46d090a 0x14206fc1d702e2)) (q (w 0x23c06f8c2103ee 0x80405f87970296 0xd04174802d006a 0x157c022810b08ca) (w 0x424228835703de 0x1d8415680dc805b 0x6b4610815f004e 0xb42a584c7163e)))) (q (q (q (w 0xd5c23281ef0682 0x42c100810908a2 0x21ca016c55f008a 0x1e3405980691456) (w 0x11410981410eb6 0x3ac0cd4051805a 0x144c087805b0126 0x234580807b01a2)) (q (w 0x1ee20f83f30102 0x58460a84ff109d 0x2063ea87b9055a 0xf6a047cb770059) (w 0x4cc3678bbf10a6 0x74c102811b00f6 0x84c2af841f132a 0x43203dc003005a))) (q (q (w 0x1d8403d8093984a 0xab4109808f020e 0x144001802d008a 0x1ee1bb8b7880a3) (w 0x331452480b7006d 0x251201bc7f90f82 0xb0c01281630c1e 0xcac0c286190312)) (q (w 0x17f42e28613176a 0x267440584d1006e 0x1ee43ea8081136a 0x14cc0b98213055a) (w 0x3c45ca403780d2 0x18ac1958a630c32 0xdc2fd85a70b86 0xde0348213055a))))) (q (q (q (q (w 0x99409483dd1015 0x17ec26887b90faa 0x6045da8145096e 0x6940d3822504f2) (w 0xdac15683b3006e 0x5cc022808f0532 0xb410980510a66 0x186427680e4805b)) (q (w 0x18d431888bb0c2e 0x175a01bc2db0742 0xda028c5911126 0x2dc1d24037816e) (w 0x5840b1805105b6 0x41409689fa80a3 0x23e10180ba8103 0x26d205dc2630edd))) (q (q (w 0x412056c0ad0d3a 0x73c1ab802707fe 0x1dac08882b903c2 0x9e022810b005a) (w 0x114013836502dd 0xdf40d94027805a 0x46c204844904fa 0x31c29185830fce)) (q (w 0x4141ea855f055a 0x9c05fc76f13f6 0xe12013c02d008a 0x132c1f082ad011e) (w 0x23e03185170176 0x7aa068c47d0531 0x6341d1803101ee 0x1f9c23e86e50d96)))) (q (q (q (w 0xc040858045055a 0x1114082808f01a2 0x4bc0718581088e 0xd44031804704e6) (w 0x42c01380030a2e 0x4a2013c02d008a 0x1f0445b88930fd2 0x17ec2fe84d30f72)) (q (w 0xab42998bb5028a 0x2ddc3b740318426 0x27ea023c027005a 0x5bc05f408f82d2) (w 0xb40228047011e 0x2ec42e8054808f 0x4040f9408f8a2e 0x11c0018455020a))) (q (q (w 0x346022802d004e 0x2e541bc80b702a1 0x2bcc6518279050e 0x84c2918031015a) (w 0x1a407d8089055a 0x311c3ad878112ea 0x11c001808f01a2 0x9e0168045004e)) (q (w 0x352016c0a10ec1 0x175c09d859100ba 0x93c4da84ff1126 0x5b43dc87c10b56) (w 0x17ec2fe85ff02d6 0x24410b82c5109a 0x1dbc00b87728063 0x2e8c06688f0808f))))))) (q (q (q (q (q (q (w 0xe0c19782fb0dea 0x22661580d680bb 0x20c00c805b01dd 0xe429381b3010e) (w 0xe608d81d5083e 0x2f403880970319 0x1b4c0358039046a 0x16e08d81d50e12)) (q (w 0x40c04b818d01fd 0xe40f4801900e2 0x2c1c369806b0bee 0x16c42f9805b054a) (w 0x1a6408d81d5083e 0xffc00f81c90a3a 0x1a642d887730112 0x9c01680170a3a))) (q (q (w 0x25c0cb4039808a 0x1ac04680750396 0x40c273405b8236 0x16c0e589e1032e) (w 0x75420e806b011a 0x1b3a02dc3ed0236 0x1e2c3c2805b0062 0x2e8c14d804a80eb)) (q (w 0xb4c17882f70ff2 0x248c00d85a9050e 0x278406d89150b82 0xdec03a82a50182) (w 0x1dc02d8c330d9e 0x1e140ea811b07da 0xd040cf404b8f16 0xd5c2328467193e)))) (q (q (q (w 0xb4085804b08a2 0xffc08380450ede 0x1d601c80270f32 0x1e640dc820b020d) (w 0x9c0168c250dd6 0xe403a8077808a 0x133411282208073 0xcbc2d0832b049e)) (q (w 0x1814179879d05f6 0x18e43fc86410be6 0x65a03ac383142a 0x1fc00981cb03ea) (w 0x34c024888f011a 0xff403a82a50376 0x185c1b9801500d6 0x285431e84250236))) (q (q (w 0xe0c1d9878505e6 0x3642f540138f16 0x77410f815f04a2 0xba42638007001a) (w 0x119401a84670682 0xd24009845106ae 0x15c197810b048e 0xb439f83b30f32)) (q (w 0x3601c8045004e 0x34097843b01c5 0x19fc2a6818e801b 0x17cc28387f90f82) (w 0x3e42ed85eb0bde 0xcac13c82c306e2 0x4e0b08213057e 0xd6473861700cd))))) (q (q (q (q (w 0xe60aa815903b1 0x7c0e089fd0b15 0x1e24102827303a6 0x26e45c781630266) (w 0x22407a89950c32 0x22ec1d980230426 0x1a5c44b868f0f82 0x16c453186950cfe)) (q (w 0x107c034851b0d32 0x114013802d002e 0x87c0ed4057801a 0xa9406089e104a2) (w 0x18642e187b91796 0x46c3cc89950426 0x15c3c28165004e 0x14340ed4067801a))) (q (q (w 0x4d415b8a5d0016 0xe4102400b831a 0x29740cb400b8016 0x27840ed81530a1a) (w 0x46c03389950016 0x15c3cc841d001a 0x2e02b8077004e 0x9c02280ab06e9)) (q (w 0x16b201cc00b001a 0x64a01acb07006a 0x11c4174807f039a 0x13c0268043111e) (w 0x6ec0698049000e 0x46c00a8451008a 0xc3a003c42507fa 0x5e40da821f014e)))) (q (q (q (w 0xa940de8155026a 0x1dc01a827d000e 0xb43b7800d132a 0x2c05587990072) (w 0x62003c027008a 0x6f4030840702ae 0x2e0dc811d0162 0x162c12882f702ed)) (q (w 0x298c5e582a702fe 0x22fc26784cd006e 0x20cc05a85af198a 0x172c3fc87c10f72) (w 0x1a430c85c50b86 0x1143b283ff0022 0xc3c481650f26 0x9c00680070426))) (q (q (w 0x5461583be802b 0x1d943c481650426 0x340018027008a 0xf441064015800e) (w 0xc022800b0afe 0x107409c857f07a2 0x5400388250056 0x2b7c26480b48017)) (q (w 0x18642e18bcb054a 0x342bf821302ca 0x142013c007002a 0x1ee43fc87c11342) (w 0x176c2fd85fd0f5a 0x238c05b8c110026 0x4e0b18781015a 0xae0348a711639)))))) (q (q (q (q (q (w 0xac365808d14ed 0x44c08a80d30086 0x2b7c2648b4f0606 0xae08d8425054a) (w 0x1b94015801315e5 0x2ec3ad8975067e 0x6e42128011004e 0x145c02284550426)) (q (w 0x542bf81390016 0x1e0038003001a 0x2e08280850101 0x3606180c90031) (w 0x4e16f84b30c59 0x100c00683e91475 0xf341c7841f1602 0x5945264015800e))) (q (q (w 0x9e02f81830b12 0x44015c007035d 0x1c0a08774806b 0x5044cf8bba806f) (w 0x1b9c1c040398426 0x12c414489bb133e 0x1ac418589768087 0x1163e68b85023e)) (q (w 0xab45c287d70ef1 0x12629986e30eea 0xae45e6404d800e 0x13e00387770efa) (w 0x1f540ad81b103f5 0x146156855f0d1a 0xe74514801d0149 0x1fe407983a50026)))) (q (q (q (w 0x1f540ad868f0f52 0x1a8c16c855f0d1a 0x26d4028801503ce 0x56c34c85f3055a) (w 0x13c28d868d0faa 0x185c07240138abe 0x85427781e50b5a 0x1d8416c8381058e)) (q (w 0x21cc2c783f70b6a 0x1bac160828504ee 0x1134083878b07fe 0xe140b6816b0ef6) (w 0x7600382ad0996 0xac45748c731509 0x2a2c27f8539030e 0x19fc4da8aa10f8a))) (q (q (w 0x1ee441987d50f52 0x742fd85fd0c02 0x132c226838502d6 0x1c156878b0ef6) (w 0x16c43fc81f0803b 0x13e16c86990d1e 0x16a2028c85b0429 0x21cc1048051106a)) (q (w 0x5437587610166 0x41c3c5877b07fe 0x1c009801d0f0a 0xb640f88c2680a3) (w 0x1ea42d580150ec2 0x1442fe85ff0ff2 0x41c3bd801d0f0a 0x2e7200ec0070026))))) (q (q (q (q (w 0x1ec3b08163004e 0x19fc4da80150c32 0x18043dc885f10d6 0x1a45ba85fb0bfe) (w 0x7410981410f0a 0x1c009877b055a 0x135c0a681e28027 0x14c045806b05a2)) (q (w 0x1b24371809d1502 0x2ee425884e90646 0xb0c307864d081e 0x1f5444b812b0512) (w 0x134c26886050f82 0x1a3c34686970942 0x146c55f87090d32 0x157c15681a112de))) (q (q (w 0x2ddc00380130a96 0x1d84007877a803b 0x74063800707f2 0x4f4103400f8026) (w 0x1c1e880030022 0x7600381168027 0x9e00383f90091 0xfe400181310dc9)) (q (w 0x12414481248093 0x14cc00180270962 0x1b22013c00f0026 0x18141ed80298052) (w 0x1341568b850d72 0x12600387590eea 0x9cc1e485f30179 0x26402182ed0d72)))) (q (q (q (w 0xa641b787cd170a 0x152c1e885170006 0x10e156800f0026 0x740a782ad02b9) (w 0x4c001855f0086 0x9c0248007001e 0x7600780130006 0x9e00381730ee9)) (q (w 0xb842f585c5005d 0xfe426984d112e6 0xe4339836b050e 0x152c15681411776) (w 0x9c10984b10302 0x14cc28b8003003a 0x1dc2007c00f0026 0x1dba009c00f0056))) (q (q (w 0x1d9c00984b1108a 0x1da200ec007001e 0x12c400e8003008a 0x3c3b380130a66) (w 0x50a007c007055a 0xda009c58f0b6a 0x1c05c877b0006 0x199410e8b02803b)) (q (w 0x2e1435c86b30be6 0x7403189510022 0x1dec00182ad0eea 0x7600380b9001e) (w 0x3c013c3b3035d 0xa2451f402f800e 0x14cc15683f90dd6 0x2e401781070962)))))))) (q (q (q (q (q (q (w 0x267c3fb4037803a 0x41c25882ad0262 0xdc00183f90172 0x2fa00ec01d005e) (w 0x7405c800f0766 0x3c1d98034805f 0xc23e8774806b 0x19ca01bc007001e)) (q (w 0x9e465180ed09a6 0x2e4098836b055a 0x3c291840b081a 0x314411280ec8073) (w 0x103420580391776 0x1d6c4ba8523049a 0xecc01b813106d6 0x14cc00180b9001e))) (q (q (w 0x3e00e802f006a 0x1c3bd8645007d 0x714351401d801e 0x27c2cd8c4d0caa) (w 0x11340f6834d080a 0x1ea434c85b10c0a 0x146c34688330d1e 0x3c00f800f0046)) (q (w 0x1a5c44b868d05ae 0xbe007801d0a36 0x1e6c02783ff013d 0xbc0168017065e) (w 0x7428d868f0f52 0xd60b3802f801e 0x7f437581910591 0x1e0c659857d07fe)))) (q (q (q (w 0x743b78035005a 0xbc3cb87990a7e 0xbc3cb8027001e 0x7145ad4027800e) (w 0x28a017c58700da 0xb416c8a47150e 0x29fc017809f07f2 0x1fe43d48833112e)) (q (w 0x1a3434b86050b62 0x8c28d86990d1e 0x3c013801d089a 0x120c16883ae805f) (w 0x1bac4a98289001a 0x741fc838f079a 0xbc3cc876f004e 0x12c013400d801e))) (q (q (w 0x34016846d0ede 0xd6007802f0f32 0xb6401a8c250e99 0x74017800d005a) (w 0xa1c2ab400d801e 0x4e25889930026 0xc2017c6850019 0x1940be403180ba)) (q (w 0xfe4016403585e6 0x3c00e800d17ca 0x1f40128c6e806f 0xd144628a7f02fe) (w 0xcc0a487a90f82 0xdc37582890962 0xbec3c5844d0122 0x34179879d02d6))))) (q (q (q (q (w 0x36017801d004e 0xb420281c3013d 0x147434c86050b62 0x264200ec00f0f26) (w 0x19462181a90ce2 0x6401d80530da6 0x1be4027809f03aa 0x16c43b9800d0f12)) (q (w 0x1a5c44b868f0f52 0x3c00cc77f0d32 0x6fc0914025800e 0x464038806b036e) (w 0x1b4c15582a7007a 0x87c583824f04a2 0x27c0e980c50356 0x94004814d009e))) (q (q (w 0x16c42f9800d003a 0x1a5c44b868f0f52 0x1dfc3c9851d0d32 0x1e2200ec007001e) (w 0x3c3b9800d002a 0x5400c802c802b 0xd7200cc007001e 0x71c07440258696)) (q (w 0x21dc038806b0962 0x140c27d86d3049e 0x18842db81e5160e 0x291c04f811b004a) (w 0x2400d86f9009e 0x5401689f30032 0x1f0433f801d0f36 0x17cc2d887f90f52)))) (q (q (q (w 0x147434c868f0d2a 0x3c3bf8793001a 0x17240164009800e 0x18142d881c3001e) (w 0x2439f851d0d32 0x27a004c00f0f26 0x70c007801707f2 0x146c34c86050b62)) (q (w 0x5600780090046 0xe2c3238bb901c1 0x328400280950dd2 0x16c42f986d701ae) (w 0x1a3c3e087a90d32 0x12c428e868d0f66 0x39c37186e7001e 0x5c1cd800d019e))) (q (q (w 0x1600380150012 0xc340f287770429 0x94428185050776 0x26040578b590b72) (w 0x36c6058ca10152 0x1814006800501ae 0x1ea434c85b10be6 0x147434687b30d1e)) (q (w 0x1b3a002c007002a 0xffc3cb89c700b6 0x1e643bd83f90532 0x1c002876f001a) (w 0x843cb4009801e 0x1dbc3cc800d0f0a 0xa6200ac00f000a 0x5420e806f0346)))))) (q (q (q (w 0x1dec3b780090dd6 0x3400287850f32 0x155a004c007001e 0x1fdc15580330f82) (w 0x1e2c1fc86eb0512 0xecc0d787970962 0x1c002877b0012 0xecc0ef800a802b)) (q (w 0x3400a82990706 0x1c00280090ef6 0x18c2ec4005801e 0xa8a004c00f000a) (w 0x28cc0e8844300e6 0xf4c031817b036a 0x26a005c007000a 0x23400580c9083e))) (q (q (w 0xc2437784190da6 0x18c1c783f90eaa 0x3c3bf854b000a 0x4fc0bc400b800e) (w 0x86c0ba81d102f6 0x1ac0cc82030432 0xd43ce86d302be 0x24005877305e6)) (w 0x1e243b28079024e 0x3c00280630006 0x1403182a10013 0x17))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1878102208072687701),(1,2040039),(2,2031656),(3,229),(4,17046339624),(5,14294876200),(7,127),(8,16913473660),(9,940872212699916598565285437444),(11,17114497145),(15,1134976383652405334),(20,1026907033414836240),(21,2072790),(22,136353669955668),(24,4612163456618577174545),(32,124831036756716159261925446),(35,1117010369560166486),(42,136903559970902),(44,17114521721),(49,16711622696),(64,963886876812312661),(73,74959156740736694901669929),(101,139104932921560),(126,1035953265332379689),(131,16912449656),(150,136903559970901),(155,1117009813965832233),(163,1026938377012428841),(179,136353737048184),(197,9371905325442704121897),(206,128108541542441),(209,68726255427613),(215,16980410582),(239,68726255427666),(252,228705666981956),(255,963886875402731561),(259,139104932782120),(291,5839167517),(325,1026938368556703785),(332,116556286443604),(359,1950116915854942214),(435,68726389776469),(716,563005484463104020),(764,1144040757645729833),(780,162730942472230),(824,30830781623002576042762246),(961,140204712845502),(974,56630687875110),(1042,140204444549335),(1075,140204444410040),(1113,180324605132841),(1210,1035945576267300947),(1211,1878069771003273284),(1226,16644513833),(1243,544961945942671368),(1249,991273),(1282,991240),(1303,180326685523973),(1440,140754200363221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752834 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x2c3b18207035d 0x116a006c007000a 0x184432b8a2f0026 0x10940b580410d3e) (w 0x219c3ab82f30f3a 0x1d6422684b10afe 0x34005875b0eba 0x1403180030012)) (q (w 0x81c0084009800e 0x2e0048005025a 0xc3c483670efd 0x1b8a006c007001e) (w 0x1d9c12380310052 0xc3bb877510ce 0x219c0064013800e 0x24005800500c6))) (q (q (w 0xd9c4ba81de802b 0x18c0068013002a 0xc004800b0736 0x6745a04005800a) (w 0x1400380030afe 0x2e4e180048013 0x1a640b18161059d 0x101428c89b70dde)) (q (w 0x84c3c9879b0f32 0x36007800500d2 0x1c02c81af003d 0x360068167001e) (w 0xecc0158a05020d 0x360028069001a 0x4e007800b0f31 0xb4006800b026d)))) (q (q (q (w 0x32a005c00f000a 0x36008805507a2 0x34004818b0efd 0x140078003033a) (w 0x20940a34011800e 0x2c001819d0eca 0x440078007000a 0x242fc40118016)) (q (w 0x26002800f0006 0xecc00481ff0531 0x1400585170022 0x19c2005c39b0013) (w 0x1864459816302ca 0x40fc85c50c26 0xecc16c89950b32 0xffc08384b10426))) (q (q (w 0x2400980170ef6 0x60058007000a 0x1e5c3c182a50125 0x400980170426) (w 0x68c0058009000a 0x5c00086eb0ef6 0x1c00580090026 0x2040ef877a8003)) (q (w 0x11c1c18013002e 0x3c00580090002 0x25dc0064001800e 0xb6430c819d0b8a) (w 0x1e243bf83b302ca 0x1c00082130006 0x2e0078009000a 0x2c41280030339))))) (q (q (w 0x2e00380050002 0x1c00480050516 0x400180fc801b 0xe0028007001a) (w 0x2c1c181df0259 0x2400680010006 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h11 h12 h16 h27 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h110 h112 h122 h123
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752834 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1180,(R u110 Z2372 110),Z3617⟩,⟨(R u79 Z334 79),(R u32 Z1512 32),Z2636,Z3830⟩,⟨(R u79 Z756 79),Z1809,(R u57 Z2926 57),Z3998⟩,⟨(R (R Z1013 u28 28) u52 52),Z2064,(R u112 Z3302 112),Z4148⟩⟩,⟨⟨(R u1 Z43 1),(R u57 (R u27 Z1239 27) 57),(R u112 Z2416 112),Z3665⟩,⟨(R u65 Z449 65),(R Z1547 u96 96),(R u37 (R u21 Z2716 21) 37),Z3874⟩,⟨Z830,(R u101 Z1890 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4023⟩,⟨Z1041,(R (R Z2141 u44 44) u58 58),Z3341,Z1041⟩⟩,⟨⟨(R u1 Z104 1),(R Z1336 u122 122),(R u112 (R u110 Z2476 110) 112),Z3724⟩,⟨Z491,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2796,Z3901⟩,⟨Z903,(R u101 Z1937 101),(R u121 Z3137 121),Z4047⟩,⟨(R u21 Z1077 21),Z2211,Z3505,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u21 Z1452 21),Z2583,Z3784⟩,⟨(R u79 Z645 79),(R Z1737 u33 33),Z2852,Z3951⟩,⟨(R u27 Z941 27),(R u101 Z1986 101),Z3225,Z4121⟩,⟨(R u21 Z1131 21),(R u110 (R u101 Z2304 101) 110),Z3566,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u56 (R u32 Z1191 32) 56),Z2382,Z3632⟩,⟨(R u79 Z346 79),(R u32 Z1516 32),(R Z2644 u123 123),Z3841⟩,⟨(R u79 Z767 79),(R Z1814 u100 100),(R u121 Z2939 121),Z4004⟩,⟨Z1020,(R u57 Z2076 57),Z3319,Z4153⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1268 121),(R u79 Z2424 79),Z3703⟩,⟨(R u12 Z460 12),(R u32 Z1557 32),(R u101 (R u85 Z2742 85) 101),Z3878⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1895 101),(R (R Z3099 u122 122) u123 123),Z4028⟩,⟨(R u21 Z1052 21),(R u110 Z2150 110),Z3433,(R u21 Z1052 21)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1340 u122 122),(R u112 Z2486 112),Z3754⟩,⟨Z505,(R u101 (R u65 Z1692 65) 101),Z2806,Z3910⟩,⟨Z920,(R u101 Z1941 101),Z3155,Z4084⟩,⟨(R u21 Z1083 21),(R Z2221 u123 123),Z3512,(R u21 Z1083 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u85 Z1484 85),(R Z2592 u122 122),Z3791⟩,⟨Z671,(R Z1760 u100 100),(R u56 Z2862 56),Z3956⟩,⟨(R u27 Z953 27),(R u101 Z1996 101),(R (R Z3233 u59 59) u64 64),Z4126⟩,⟨(R u21 Z1142 21),(R u112 (R u110 Z2356 110) 112),Z3572,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1199 32),(R (R Z2406 u15 15) u48 48),Z3652⟩,⟨Z402,Z1525,Z2677,Z3860⟩,⟨(R u79 Z773 79),(R u36 Z1831 36),(R u121 Z2943 121),Z4011⟩,⟨Z1029,(R u121 Z2100 121),Z3325,Z4159⟩⟩,⟨⟨(R u65 Z68 65),Z1288,(R u79 Z2428 79),Z3712⟩,⟨(R u12 Z471 12),(R u27 Z1566 27),(R u56 Z2764 56),Z3882⟩,⟨(R u85 (R u65 Z875 65) 85),Z1905,Z3105,Z4033⟩,⟨(R u85 Z1064 85),(R Z2167 u122 122),Z3439,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R u121 Z2516 121),Z3765⟩,⟨(R u79 Z556 79),Z1712,(R u56 Z2814 56),Z3916⟩,⟨Z925,(R u37 Z1961 37),(R (R Z3180 u58 58) u64 64),Z4098⟩,⟨(R u85 Z1106 85),(R u112 Z2255 112),Z3519,(R u85 Z1106 85)⟩⟩,⟨⟨Z284,Z1496,Z2613,Z3818⟩,⟨(R u110 Z706 110),(R u36 Z1771 36),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3981⟩,⟨Z969,(R u101 Z2000 101),(R Z3258 u123 123),Z4131⟩,⟨(R u85 Z1156 85),(R u110 Z2362 110),Z3578,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1214,(R u112 (R u79 Z2412 79) 112),Z3658⟩,⟨(R Z429 u11 11),Z1543,(R (R Z2698 u100 100) u120 120),Z3864⟩,⟨(R u79 Z805 79),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4015⟩,⟨Z1036,Z2112,Z3333,Z4166⟩⟩,⟨⟨Z87,(R (R Z1312 u28 28) u58 58),(R u112 (R u110 Z2472 110) 112),Z3718⟩,⟨(R u12 Z475 12),(R (R Z1601 u91 91) u96 96),(R u56 Z2768 56),Z3886⟩,⟨Z897,(R u101 Z1932 101),(R u57 Z3117 57),Z4042⟩,⟨(R u85 Z1069 85),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3495,(R u85 Z1069 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R (R Z1441 u76 76) u91 91) u96 96),(R (R Z2562 u52 52) u58 58),Z3776⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u36 Z1726 36),Z2832,Z3943⟩,⟨Z929,(R u37 Z1972 37),(R u110 Z3192 110),Z4116⟩,⟨(R u85 Z1111 85),(R u37 Z2287 37),Z3525,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u32 Z1504 32),(R (R Z2619 u52 52) u59 59),Z3826⟩,⟨(R u110 Z715 110),Z1782,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3992⟩,⟨(R Z988 u91 91),(R u56 (R u36 Z2023 36) 56),(R Z3263 u123 123),Z4143⟩,⟨(R u85 Z1166 85),(R u112 (R u110 Z2368 110) 112),Z3613,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1182,(R u110 Z2373 110),Z3618⟩,⟨(R u79 Z335 79),(R u32 Z1513 32),Z2639,Z3832⟩,⟨(R u79 Z761 79),Z1810,(R u57 Z2927 57),Z4001⟩,⟨(R (R Z1014 u28 28) u52 52),(R u57 Z2067 57),(R (R Z3312 u96 96) u120 120),Z4149⟩⟩,⟨⟨(R u1 Z44 1),(R u57 Z1242 57),(R u112 (R u79 Z2417 79) 112),Z3668⟩,⟨(R u65 Z450 65),(R Z1550 u96 96),(R u37 (R u21 Z2719 21) 37),Z3875⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1891 101),Z3095,Z4024⟩,⟨(R u21 Z1044 21),(R (R Z2142 u46 46) u58 58),Z3401,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1337 u122 122),(R u112 (R u110 Z2477 110) 112),Z3735⟩,⟨Z495,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2797,Z3905⟩,⟨Z904,(R u101 Z1938 101),(R u121 Z3143 121),Z4048⟩,⟨(R u21 Z1078 21),(R Z2217 u123 123),Z3508,(R u21 Z1078 21)⟩⟩,⟨⟨(R u12 Z158 12),(R u21 Z1455 21),(R Z2588 u122 122),Z3786⟩,⟨(R u79 Z647 79),Z1755,(R Z2854 u120 120),Z3953⟩,⟨(R u27 Z944 27),(R u101 Z1987 101),Z3227,Z4122⟩,⟨(R u21 Z1133 21),(R u110 (R u101 Z2310 101) 110),Z3568,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1193 32),Z2394,Z3641⟩,⟨Z392,Z1518,(R Z2645 u123 123),Z3854⟩,⟨(R u79 Z769 79),(R u36 Z1819 36),(R u121 Z2940 121),Z4006⟩,⟨Z1023,(R u57 Z2080 57),Z3321,Z4156⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1271 121),Z2425,Z3707⟩,⟨(R u12 Z462 12),(R u32 (R u27 Z1558 27) 32),(R u101 (R u85 Z2745 85) 101),Z3879⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1896 101),(R (R Z3100 u122 122) u123 123),Z4029⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u110 Z2154 110),Z3434,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u27 Z1352 27),Z2488,Z3756⟩,⟨(R Z506 u76 76),(R u101 (R u65 Z1698 65) 101),(R u56 Z2811 56),Z3911⟩,⟨Z922,Z1958,Z3158,Z4088⟩,⟨(R u21 Z1085 21),(R Z2222 u123 123),Z3514,(R u21 Z1085 21)⟩⟩,⟨⟨Z173,(R u85 Z1487 85),(R Z2593 u122 122),Z3792⟩,⟨Z702,(R Z1761 u100 100),(R u56 Z2863 56),Z3958⟩,⟨(R u27 Z954 27),(R u101 Z1997 101),(R (R Z3234 u59 59) u64 64),Z4127⟩,⟨(R u21 Z1143 21),(R u112 (R u110 Z2358 110) 112),Z3574,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u56 (R u32 Z1200 32) 56),(R (R Z2407 u15 15) u48 48),Z3653⟩,⟨Z403,Z1532,Z2682,Z3861⟩,⟨(R u79 Z774 79),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2944 121),Z4012⟩,⟨Z1030,(R u121 Z2102 121),Z3327,Z4160⟩⟩,⟨⟨(R u65 Z69 65),Z1305,(R u112 (R u110 Z2462 110) 112),Z3713⟩,⟨(R u12 Z472 12),(R u27 Z1571 27),(R u56 Z2765 56),Z3883⟩,⟨Z883,(R u37 Z1906 37),(R u57 Z3106 57),Z4037⟩,⟨(R u85 Z1065 85),Z2170,Z3447,(R u85 Z1065 85)⟩⟩,⟨⟨Z139,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2537,Z3773⟩,⟨(R (R Z562 u76 76) u91 91),(R u36 Z1723 36),(R u56 Z2815 56),Z3917⟩,⟨Z926,(R u37 Z1969 37),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4100⟩,⟨(R u85 Z1107 85),(R u112 Z2261 112),Z3521,(R u85 Z1107 85)⟩⟩,⟨⟨Z285,Z1500,(R (R Z2615 u52 52) u59 59),Z3820⟩,⟨(R u110 Z707 110),(R u36 Z1773 36),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3982⟩,⟨Z972,Z2009,(R Z3259 u123 123),Z4132⟩,⟨(R u85 Z1157 85),(R u110 Z2365 110),Z3579,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨Z35,Z1220,(R u112 Z2413 112),Z3660⟩,⟨(R u65 Z434 65),Z1544,(R (R Z2699 u100 100) u120 120),Z3866⟩,⟨(R u112 (R u79 Z807 79) 112),(R u37 Z1879 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4016⟩,⟨Z1037,Z2117,Z3335,Z4167⟩⟩,⟨⟨Z88,(R (R Z1314 u28 28) u58 58),(R u112 (R u110 Z2473 110) 112),Z3719⟩,⟨Z478,(R u32 Z1608 32),Z2770,Z3896⟩,⟨Z898,(R u110 (R u101 Z1933 101) 110),(R u57 Z3118 57),Z4043⟩,⟨(R u85 Z1073 85),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3496,(R u85 Z1073 85)⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R Z2563 u52 52) u58 58),Z3778⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R u36 Z1727 36),Z2849,Z3944⟩,⟨Z930,(R u37 Z1974 37),(R u110 Z3198 110),Z4117⟩,⟨(R u85 Z1112 85),(R u37 Z2290 37),Z3540,(R u85 Z1112 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1507,Z2621,Z3827⟩,⟨(R u110 Z716 110),Z1785,(R u57 Z2923 57),Z3995⟩,⟨Z989,(R u56 (R u36 Z2030 36) 56),Z3291,Z4145⟩,⟨(R u85 Z1168 85),(R u112 (R u110 Z2369 110) 112),Z3614,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u32 Z1187 32),(R u110 Z2374 110),Z3619⟩,⟨(R u79 Z343 79),(R u32 Z1514 32),(R Z2641 u123 123),Z3833⟩,⟨(R u79 Z762 79),Z1811,(R u57 Z2928 57),Z4002⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 Z2070 57),Z3317,Z4151⟩⟩,⟨⟨(R u1 Z45 1),(R u57 (R u27 Z1248 27) 57),(R u112 (R u79 Z2418 79) 112),Z3670⟩,⟨Z455,Z1553,(R u37 (R u21 Z2720 21) 37),Z3876⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1892 101),Z3096,Z4026⟩,⟨(R u21 Z1046 21),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3417,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1338 u122 122),(R u112 Z2478 112),Z3752⟩,⟨Z502,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2798,Z3907⟩,⟨Z906,(R u110 (R u101 Z1939 101) 110),(R u121 Z3144 121),Z4049⟩,⟨(R u21 Z1080 21),(R Z2219 u123 123),Z3509,(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1470,(R Z2589 u122 122),Z3787⟩,⟨(R u79 Z648 79),Z1757,(R Z2855 u120 120),Z3954⟩,⟨(R u27 Z945 27),(R u101 Z1988 101),Z3231,Z4123⟩,⟨(R u21 Z1140 21),(R u101 Z2316 101),Z3569,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 Z1195 56),Z2399,Z3644⟩,⟨Z400,Z1519,(R Z2646 u123 123),Z3858⟩,⟨(R u79 Z771 79),(R u36 Z1822 36),(R u121 Z2941 121),Z4007⟩,⟨Z1026,(R Z2086 u33 33),Z3322,Z4157⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1280 121),(R u79 Z2426 79),Z3708⟩,⟨(R u12 Z463 12),(R u32 (R u27 Z1560 27) 32),(R u101 (R u85 Z2746 85) 101),Z3880⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1898 101),(R (R Z3101 u122 122) u123 123),Z4031⟩,⟨(R u85 Z1060 85),Z2158,Z3436,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u57 Z2490 57),Z3757⟩,⟨(R Z507 u76 76),(R u101 (R u65 Z1703 65) 101),(R u56 Z2812 56),Z3912⟩,⟨Z923,(R u37 Z1959 37),Z3167,Z4090⟩,⟨(R u85 Z1103 85),(R u112 Z2250 112),Z3515,(R u85 Z1103 85)⟩⟩,⟨⟨Z179,(R u85 Z1490 85),Z2594,Z3816⟩,⟨Z703,Z1765,(R u56 Z2869 56),Z3959⟩,⟨(R u27 Z956 27),(R u101 Z1998 101),(R (R Z3236 u59 59) u64 64),Z4128⟩,⟨(R u21 Z1144 21),(R u112 (R u110 Z2359 110) 112),Z3575,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z1201 56),(R u112 Z2409 112),Z3654⟩,⟨Z404,Z1533,Z2688,Z3862⟩,⟨(R u79 Z775 79),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4013⟩,⟨Z1033,(R u121 Z2106 121),Z3328,Z4161⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1310 u28 28) u58 58),(R u112 (R u110 Z2464 110) 112),Z3715⟩,⟨(R u12 Z473 12),(R u79 Z1595 79),(R u56 Z2766 56),Z3884⟩,⟨Z894,(R u37 Z1908 37),(R u57 Z3111 57),Z4039⟩,⟨(R u85 Z1066 85),Z2181,Z3488,(R u85 Z1066 85)⟩⟩,⟨⟨Z141,(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2541,Z3774⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R u36 Z1724 36),(R u56 Z2816 56),Z3941⟩,⟨Z927,(R u37 Z1970 37),(R (R Z3183 u46 46) u58 58),Z4102⟩,⟨(R u85 Z1108 85),(R (R Z2273 u76 76) u100 100),Z3522,(R u85 Z1108 85)⟩⟩,⟨⟨Z287,(R u32 Z1501 32),(R (R Z2616 u52 52) u59 59),Z3823⟩,⟨Z708,(R u36 Z1774 36),(R u56 (R Z2882 u52 52) 56),Z3983⟩,⟨Z981,Z2011,(R Z3260 u123 123),Z4141⟩,⟨(R u85 Z1158 85),(R u112 (R u110 Z2366 110) 112),Z3589,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1230 u96 96) u120 120),(R u112 Z2414 112),Z3661⟩,⟨(R u65 Z437 65),Z1545,Z2700,Z3868⟩,⟨(R u112 (R u79 Z812 79) 112),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4017⟩,⟨Z1038,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3337,Z1038⟩⟩,⟨⟨(R u1 Z91 1),Z1316,(R u112 (R u110 Z2474 110) 112),Z3721⟩,⟨Z479,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2771,Z3899⟩,⟨Z899,(R u101 Z1934 101),(R u57 Z3124 57),Z4044⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3500,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u12 Z152 12),Z1447,(R (R Z2565 u52 52) u58 58),Z3780⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u36 Z1728 36),Z2850,Z3948⟩,⟨Z932,Z1983,(R Z3206 u122 122),Z4118⟩,⟨Z1129,(R u37 Z2291 37),Z3563,Z1129⟩⟩,⟨⟨Z332,Z1510,Z2626,Z3828⟩,⟨(R u110 Z717 110),(R Z1791 u33 33),(R u57 Z2924 57),Z3996⟩,⟨Z990,(R u112 Z2046 112),(R u112 Z3293 112),Z4146⟩,⟨(R u85 Z1170 85),(R u112 (R u110 Z2370 110) 112),Z3615,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 Z1189 56),(R u110 Z2380 110),Z3620⟩,⟨(R u79 Z344 79),(R u32 Z1515 32),(R Z2642 u123 123),Z3835⟩,⟨(R u79 Z764 79),(R Z1813 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4003⟩,⟨Z1017,(R u57 Z2074 57),Z3318,Z4152⟩⟩,⟨⟨(R u65 Z62 65),(R u57 (R u27 Z1251 27) 57),Z2420,Z3680⟩,⟨Z459,(R u32 (R u27 Z1554 27) 32),(R u101 (R u85 Z2736 85) 101),Z3877⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1894 101),Z3098,Z4027⟩,⟨(R u21 Z1050 21),(R u110 Z2148 110),Z3432,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1339 u122 122),(R u112 Z2480 112),Z3753⟩,⟨Z504,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2803 u120 120),Z3908⟩,⟨Z908,(R u110 (R u101 Z1940 101) 110),(R u121 Z3150 121),Z4082⟩,⟨(R u21 Z1081 21),(R Z2220 u123 123),Z3510,(R u21 Z1081 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1475 85),(R Z2591 u122 122),Z3789⟩,⟨(R Z669 u69 69),Z1758,(R Z2856 u120 120),Z3955⟩,⟨Z946,(R u101 Z1995 101),(R (R Z3232 u59 59) u64 64),Z4125⟩,⟨(R u21 Z1141 21),(R u101 Z2320 101),Z3570,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u56 (R u32 Z1197 32) 56),(R (R Z2404 u15 15) u48 48),Z3651⟩,⟨Z401,Z1520,Z2675,Z3859⟩,⟨(R u79 Z772 79),(R u36 Z1825 36),(R u121 Z2942 121),Z4008⟩,⟨Z1028,(R u121 Z2093 121),Z3323,Z4158⟩⟩,⟨⟨(R u65 Z67 65),(R Z1282 u91 91),(R u79 Z2427 79),Z3710⟩,⟨(R u12 Z470 12),(R u32 Z1562 32),Z2753,Z3881⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R Z1904 u69 69) 101),(R (R Z3102 u122 122) u123 123),Z4032⟩,⟨(R u85 Z1061 85),(R u110 Z2161 110),Z3437,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R Z2511 u33 33),Z3763⟩,⟨(R u79 Z551 79),(R u101 (R u65 Z1704 65) 101),(R u56 Z2813 56),Z3915⟩,⟨Z924,(R u37 Z1960 37),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4093⟩,⟨(R u85 Z1104 85),Z2252,Z3517,(R u85 Z1104 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u85 Z1493 85),Z2610,Z3817⟩,⟨(R u110 Z704 110),(R u36 Z1770 36),(R u56 Z2875 56),Z3960⟩,⟨Z959,(R u101 Z1999 101),Z3240,Z4130⟩,⟨Z1154,(R u110 Z2361 110),Z3577,Z1154⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 (R u32 Z1202 32) 56),(R u112 Z2411 112),Z3656⟩,⟨Z405,Z1536,(R (R Z2696 u100 100) u120 120),Z3863⟩,⟨(R u79 Z776 79),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3052,Z4014⟩,⟨Z1035,(R u121 Z2109 121),Z3331,Z4165⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1311 u28 28) u58 58),(R u112 Z2467 112),Z3716⟩,⟨(R u12 Z474 12),(R u79 Z1599 79),(R u56 Z2767 56),Z3885⟩,⟨Z896,(R u37 Z1911 37),(R u57 Z3112 57),Z4040⟩,⟨(R u85 Z1068 85),(R (R Z2191 u44 44) u59 59),Z3491,(R u85 Z1068 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1435,Z2560,Z3775⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R u36 Z1725 36),Z2824,Z3942⟩,⟨Z928,(R u37 Z1971 37),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4114⟩,⟨(R u85 Z1109 85),Z2276,Z3524,(R u85 Z1109 85)⟩⟩,⟨⟨Z288,(R u32 Z1503 32),(R (R Z2618 u52 52) u59 59),Z3825⟩,⟨Z714,(R u36 Z1775 36),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3984⟩,⟨(R Z983 u91 91),(R u56 (R u36 Z2017 36) 56),(R Z3262 u123 123),Z4142⟩,⟨(R u85 Z1159 85),(R u112 (R u110 Z2367 110) 112),Z3602,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1235,(R u112 (R u79 Z2415 79) 112),Z3663⟩,⟨(R u65 Z446 65),Z1546,(R u37 (R u21 Z2710 21) 37),Z3873⟩,⟨(R u112 Z818 112),(R u101 Z1889 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4021⟩,⟨Z1039,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3339,Z1039⟩⟩,⟨⟨(R u1 Z92 1),Z1322,(R u112 (R u110 Z2475 110) 112),Z3722⟩,⟨Z484,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2778,Z3900⟩,⟨Z901,(R u110 (R u101 Z1936 101) 110),(R u121 Z3132 121),Z4045⟩,⟨Z1076,Z2201,Z3501,Z1076⟩⟩,⟨⟨(R u12 Z155 12),(R u21 Z1449 21),(R (R Z2567 u52 52) u58 58),Z3783⟩,⟨(R (R Z642 u5 5) u15 15),Z1729,Z2851,Z3950⟩,⟨Z936,(R u101 Z1985 101),Z3211,Z4119⟩,⟨(R u21 Z1130 21),(R Z2299 u46 46),Z3564,(R u21 Z1130 21)⟩⟩,⟨⟨Z333,(R u32 Z1511 32),Z2630,Z3829⟩,⟨Z718,Z1808,(R u57 Z2925 57),Z3997⟩,⟨(R (R Z1011 u28 28) u52 52),(R u112 Z2052 112),(R u112 Z3296 112),Z4147⟩,⟨(R u85 Z1171 85),(R u112 (R u110 Z2371 110) 112),Z3616,(R u85 Z1171 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
