import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214992950) (lf 57349) (lf 57349)) (lf 12684992677) (lf 7449747535) (lf 1657386792527724592)) (node (node (lf 87420906365063) (lf 13087604776) (lf 87420906365063) (lf 87420906365063)) (lf 1387141674136125460) (lf 1761367) (lf 14020088513050138345532)) (node (node (lf 188425) (lf 117661971955796) (lf 188425) (lf 188425)) (lf 68723570860085) (lf 14967038111) (lf 3195179)) (node (lf 88859811084653856798556166) (lf 56630687883271) (lf 132506789388457) (lf 3293535))) (node (node (node (lf 873787397950718084) (lf 12080889908) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 8781650092566125265038) (lf 2056439)) (node (node (lf 10134659219) (lf 125356405981236) (lf 10134659219) (lf 10134659219)) (lf 34638307581975) (lf 14564384981) (lf 210014909087806)) (node (node (lf 122606218076311) (lf 15301697636) (lf 122606218076311) (lf 122606218076311)) (lf 4228341815) (lf 106993846205060452603936802) (lf 3522869)) (node (lf 1384489) (lf 13356277897) (lf 1925347) (lf 3424615))) (node (node (node (lf 13221666949) (lf 12080021539) (lf 13221666949) (lf 13221666949)) (lf 97318524493969) (lf 16174948497) (lf 16577650871)) (node (node (lf 3556941829) (lf 131953610063926) (lf 3556941829) (lf 3556941829)) (lf 9076653869361651925142) (lf 6376087579) (lf 3514795)) (node (node (lf 29140078370853) (lf 136355548954736) (lf 29140078370853) (lf 29140078370853)) (lf 869299194305118384) (lf 1062977070778040484) (lf 3342661)) (node (lf 101716705222793) (lf 876623) (lf 139104396091597) (lf 3424627))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 1744981) (lf 1024123)) (node (node (lf 47832446984211) (lf 14362001475) (lf 47832446984211) (lf 47832446984211)) (lf 1116998273120780456) (lf 8389369933) (lf 3178789)) (node (lf 125905424130181) (lf 55531042021381) (lf 8781695141208057757862) (lf 3277139)) (node (lf 1532079) (lf 7315529805) (lf 7449927727) (lf 3416479)))) (node (node (node (node (lf 155655) (lf 14228258900) (lf 155655) (lf 155655)) (lf 15906349229) (lf 7449862223) (lf 1085498367919587504)) (node (node (lf 113811198828687) (lf 126455112319016) (lf 113811198828687) (lf 113811198828687)) (lf 103916265447589) (lf 1540282755446358038) (lf 139105067049149)) (node (node (lf 120407194820755) (lf 15772319828) (lf 120407194820755) (lf 120407194820755)) (lf 8389107765) (lf 1004422578034032798) (lf 3326251)) (node (lf 127005338443943) (lf 15503843527) (lf 16712081641) (lf 3195235))) (node (node (node (lf 4630585349) (lf 1597598) (lf 4630585349) (lf 4630585349)) (lf 11745419407) (lf 16174948559) (lf 2056419)) (node (node (lf 10403111059) (lf 131953475846196) (lf 10403111059) (lf 10403111059)) (lf 1396149973036613654) (lf 16711885015) (lf 3162371)) (node (node (lf 999903581552459918) (lf 138553766936676) (lf 999903581552459918) (lf 999903581552459918)) (lf 106115691405471) (lf 59930162520133) (lf 3473719)) (node (lf 26940786647049) (lf 14564335813) (lf 62129722662989) (lf 3178861))) (node (node (node (lf 2617319431) (lf 1572899) (lf 2617319431) (lf 2617319431)) (lf 132503030849681) (lf 5704933395) (lf 3080313)) (node (node (lf 5704687637) (lf 1597632) (lf 5704687637) (lf 5704687637)) (lf 106115288719541) (lf 14832853147) (lf 3227913)) (node (lf 55528088969221) (lf 106115490054320) (lf 1892455) (lf 3293511)) (node (lf 8560118005452542083208) (lf 1679555) (lf 139104127590573) (lf 3252619))) (node (node (node (lf 2751537157) (lf 1335403) (lf 2751537157) (lf 2751537157)) (lf 3959873587) (lf 1531274456545771540) (lf 1007675)) (node (node (lf 118208171532435) (lf 15435874371) (lf 118208171532435) (lf 118208171532435)) (lf 4228341811) (lf 14832804045) (lf 3326245)) (node (lf 6641602578041397330052) (lf 15369609413) (lf 132506789404901) (lf 3424597)) (node (lf 1053944579064430754) (lf 14027432133) (lf 132507191861423) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 1179755) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 14966989007) (lf 1085497268139327664)) (node (node (lf 936828446616682632) (lf 136350717116456) (lf 936828446616682632) (lf 936828446616682632)) (lf 846777897163571364) (lf 122609976533143) (lf 139104999932092)) (node (node (lf 119859250970779) (lf 125358687682646) (lf 119859250970779) (lf 119859250970779)) (lf 139100906021045) (lf 122060556402896) (lf 3227955)) (node (lf 100617059360903) (lf 15503777927) (lf 9150666052579048063144) (lf 3375461))) (node (node (node (lf 9463472261) (lf 15436333158) (lf 9463472261) (lf 9463472261)) (lf 16040452239) (lf 1712333) (lf 1859763)) (node (node (lf 7748434236364146507923) (lf 12214362166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107859607) (lf 16711885013) (lf 3252619)) (node (node (lf 319523) (lf 136354877866086) (lf 319523) (lf 319523)) (lf 105015911309471) (lf 1603340847750594628) (lf 3277119)) (node (lf 1333091880732508168) (lf 972891882010476680) (lf 68726792429645) (lf 3342703))) (node (node (node (lf 4765048839) (lf 1335363) (lf 4765048839) (lf 4765048839)) (lf 106114751766673) (lf 102157552558725185994768402) (lf 136905775456473)) (node (node (lf 98966046916740) (lf 15436611686) (lf 98966046916740) (lf 98966046916740)) (lf 136902151184567) (lf 9224371956933029675162) (lf 3162391)) (node (lf 88253503491431971867082756) (lf 680003) (lf 1612349146651181126) (lf 3244363)) (node (lf 876591) (lf 1794255) (lf 9298240007368015970476) (lf 3449251))) (node (node (node (lf 11342520455) (lf 16643981347) (lf 11342520455) (lf 11342520455)) (lf 12550840499) (lf 121510330785989) (lf 16846119099)) (node (node (lf 118209782210711) (lf 1597547) (lf 118209782210711) (lf 118209782210711)) (lf 16845873339) (lf 1135028616763703500) (lf 3309863)) (node (lf 30239724216359) (lf 15369543813) (lf 136905372803303) (lf 3359063)) (node (lf 7315267629) (lf 15906480325) (lf 1080995317913600174) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 16912613500) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 13893165199) (lf 811091)) (node (node (lf 1204243) (lf 12080144436) (lf 1204243) (lf 1204243)) (lf 846777897163456660) (lf 9076798002144061571222) (lf 8255299647)) (node (node (lf 761877) (lf 131955757547606) (lf 761877) (lf 761877)) (lf 139100905971885) (lf 14899937488) (lf 3391797)) (node (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 876643) (lf 3506533))) (node (node (node (lf 10000375941) (lf 16644292728) (lf 10000375941) (lf 10000375941)) (lf 62125695672361) (lf 14027432081) (lf 16712130775)) (node (node (lf 3556941843) (lf 125356540198966) (lf 3556941843) (lf 3556941843)) (lf 135802505322647) (lf 6241869907) (lf 3326211)) (node (node (lf 1368227) (lf 16643981419) (lf 1368227) (lf 1368227)) (lf 106115691421873) (lf 130307766132933) (lf 3547567)) (node (lf 128105521160359) (lf 1044953874766004360) (lf 110016824868412175078228012) (lf 3457393))) (node (node (node (lf 10134610055) (lf 14362001443) (lf 10134610055) (lf 10134610055)) (lf 132504104607913) (lf 14698602707) (lf 136905708208312)) (node (node (lf 5838659603) (lf 16644571256) (lf 5838659603) (lf 5838659603)) (lf 136901614280873) (lf 8389369947) (lf 3408153)) (node (lf 95119098552453) (lf 1728707) (lf 13208364209366475784230) (lf 3178833)) (node (lf 1417379) (lf 1053962173398220994) (lf 62129856897071) (lf 3187075))) (node (node (node (lf 11342585993) (lf 98967321215016) (lf 11342585993) (lf 11342585993)) (lf 6863008549520194945170) (lf 990910679573217428) (lf 68726792364093)) (node (node (lf 963870386419851410) (lf 16643981379) (lf 963870386419851410) (lf 963870386419851410)) (lf 16845856923) (lf 1576312102422495310) (lf 3424553)) (node (lf 56627600613383) (lf 125908377182341) (lf 136904835915945) (lf 3539287)) (node (lf 11879686309) (lf 15906480269) (lf 62129722499121) (lf 1179683))))) (node (node (node (node (node (lf 155653) (lf 1573008) (lf 155653) (lf 155653)) (lf 11611185293) (lf 6375989319) (lf 132507192107217)) (node (node (lf 96217938927759) (lf 116559507521576) (lf 96217938927759) (lf 96217938927759)) (lf 1387137825643986964) (lf 52232641470535) (lf 14020088513050138345532)) (node (node (lf 172041) (lf 125358553464916) (lf 172041) (lf 172041)) (lf 8389107771) (lf 14966972575) (lf 3244331)) (node (lf 88859811120685952352403462) (lf 12027664488512300269574) (lf 16712016101) (lf 3318163))) (node (node (node (lf 1089541) (lf 12215107638) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 1712209) (lf 2023651)) (node (node (lf 10403094675) (lf 126455917625396) (lf 10403094675) (lf 10403094675)) (lf 1396149973036711974) (lf 14564384981) (lf 210014908956734)) (node (node (lf 855771350710796430) (lf 15772450916) (lf 855771350710796430) (lf 855771350710796430)) (lf 4228309039) (lf 15504023779) (lf 3359031)) (node (lf 26940786663461) (lf 15638077639) (lf 2056427) (lf 3457383))) (node (node (node (lf 13221798021) (lf 12080930868) (lf 13221798021) (lf 13221798021)) (lf 132503030849705) (lf 1728595) (lf 2039929)) (node (node (lf 5704425477) (lf 136351656640566) (lf 5704425477) (lf 5704425477)) (lf 9076626847213796245654) (lf 104576584825608357357961242) (lf 3547567)) (node (node (lf 55528357437477) (lf 138554572243056) (lf 55528357437477) (lf 55528357437477)) (lf 106115624304824) (lf 1044961022799544484) (lf 3162439)) (node (lf 6789194545579406164104) (lf 876635) (lf 139104396091565) (lf 3473779))) (node (node (node (lf 7305658333200028598407) (lf 15436374118) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3691421747) (lf 51132995625029) (lf 8389615707)) (node (node (lf 47832446984199) (lf 14362894422) (lf 47832446984199) (lf 47832446984199)) (lf 1116998273120764072) (lf 14832853205) (lf 3195173)) (node (lf 125906229502117) (lf 11953868503918561476612) (lf 9076843046387410583718) (lf 3342675)) (node (lf 1925295) (lf 6241755205) (lf 110620845065368920025317422) (lf 3441021)))) (node (node (node (node (lf 286727) (lf 14362476630) (lf 286727) (lf 286727)) (lf 15906218125) (lf 7449731087) (lf 8892402629997261095088)) (node (node (lf 927837190414786694) (lf 11275165736) (lf 927837190414786694) (lf 927837190414786694)) (lf 103916265447573) (lf 1540278906820018198) (lf 139104127525053)) (node (node (lf 120409073901723) (lf 131955623329876) (lf 120409073901723) (lf 120409073901723)) (lf 8389107757) (lf 14967087321) (lf 3457327)) (node (lf 100616656707719) (lf 13893165191) (lf 136905372803241) (lf 3228003))) (node (node (node (lf 2483200005) (lf 14228373588) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 14027448465) (lf 2056403)) (node (node (lf 14161207443) (lf 136351522422836) (lf 14161207443) (lf 14161207443)) (lf 101717107957911) (lf 16711885015) (lf 3187075)) (node (node (lf 999903581552427150) (lf 15435915366) (lf 999903581552427150) (lf 999903581552427150)) (lf 106115691372719) (lf 59930162520101) (lf 3506487)) (node (lf 10920688686960707141640) (lf 15637979273) (lf 62129722662957) (lf 3309933))) (node (node (node (lf 4764803079) (lf 1573027) (lf 4764803079) (lf 4764803079)) (lf 106114751766697) (lf 6107619411) (lf 3080313)) (node (node (lf 46732801122309) (lf 14228652116) (lf 46732801122309) (lf 46732801122309)) (lf 101717107974313) (lf 16846151899) (lf 3326217)) (node (lf 29140078338053) (lf 1597507) (lf 61029808365639) (lf 3342663)) (node (lf 8560118009301034123400) (lf 1794253) (lf 130307497500845) (lf 3375481))) (node (node (node (lf 1188972292462395396) (lf 1925283) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 3691405331) (lf 1531270608053633044) (lf 8255135803)) (node (node (lf 118209782145171) (lf 15436636262) (lf 118209782145171) (lf 118209782145171)) (lf 4228341787) (lf 16980353237) (lf 3211559)) (node (lf 8412490009117514285188) (lf 13758931077) (lf 136904835916005) (lf 3473749)) (node (lf 1417261) (lf 14832771277) (lf 131407143362735) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 1925264) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 16040730831) (lf 1007715)) (node (node (lf 936845489248256140) (lf 138549740404776) (lf 936845489248256140) (lf 936845489248256140)) (lf 846777897163571348) (lf 135804653068439) (lf 1139548160517701820)) (node (node (lf 119859250946194) (lf 126458199326806) (lf 119859250946194) (lf 119859250946194)) (lf 106115557138605) (lf 122060556402896) (lf 3277107)) (node (lf 127005875364007) (lf 127008023109831) (lf 1925227) (lf 3391845))) (node (node (node (lf 10000343173) (lf 1294443) (lf 10000343173) (lf 10000343173)) (lf 8781505959783715618958) (lf 16174948557) (lf 1728691)) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (lf 135802102669463) (lf 2040025) (lf 3260675)) (node (node (lf 417827) (lf 138553901154406) (lf 417827) (lf 417827)) (lf 105015642808479) (lf 1603340847750594596) (lf 3309887)) (node (lf 1333091880732491784) (lf 1044949476048404616) (lf 68726792429613) (lf 3375473))) (node (node (node (lf 10134560903) (lf 1597603) (lf 10134560903) (lf 10134560903)) (lf 132504104607917) (lf 14430150867) (lf 136905775325369)) (node (node (lf 116558232961156) (lf 1572971) (lf 116558232961156) (lf 116558232961156)) (lf 136901614297257) (lf 1810525) (lf 3293463)) (node (lf 88255274378863047984037892) (lf 811075) (lf 1612349146651181094) (lf 3293515)) (node (lf 876603) (lf 1925327) (lf 9298226494919463764140) (lf 3473785))) (node (node (node (lf 92918464454789) (lf 16644333688) (lf 92918464454789) (lf 92918464454789)) (lf 12148170899) (lf 117112149942421) (lf 1135045110511911098)) (node (node (lf 118209782145159) (lf 1925315) (lf 118209782145159) (lf 118209782145159)) (lf 12819325083) (lf 1826911) (lf 3326247)) (node (lf 56628003282983) (lf 125908377247941) (lf 16175145191) (lf 3408215)) (node (lf 4094009381) (lf 13758931085) (lf 1076488969238724782) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 1294371) (lf 1597575) (lf 1597575)) (lf 4228243471) (lf 16040845519) (lf 811059)) (node (node (lf 1543675923) (lf 13087703092) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 9076770979996205891734) (lf 8255168575)) (node (node (lf 761917) (lf 136353804124246) (lf 761917) (lf 761917)) (lf 1135012671898730668) (lf 14765719760) (lf 3424565)) (node (lf 8486322024707362447522) (lf 14027382981) (lf 1007723) (lf 3539301))) (node (node (node (lf 11074117765) (lf 16912728188) (lf 11074117765) (lf 11074117765)) (lf 1369121227842879528) (lf 1974481) (lf 16712130743)) (node (node (lf 46732801122323) (lf 126456051843126) (lf 46732801122323) (lf 46732801122323)) (lf 135801968320663) (lf 8255152219) (lf 3350935)) (node (node (lf 1466531) (lf 16644923512) (lf 1466531) (lf 1466531)) (lf 106115691389105) (lf 130307766132901) (lf 3178821)) (node (lf 97318121808009) (lf 647245) (lf 139104396091621) (lf 3482023))) (node (node (node (lf 11208351879) (lf 14362632278) (lf 11208351879) (lf 11208351879)) (lf 132504104607889) (lf 14430134419) (lf 1121531562716496056)) (node (node (lf 3691175943) (lf 16913006716) (lf 3691175943) (lf 3691175943)) (lf 136902151184553) (lf 68725718556749) (lf 3490073)) (node (lf 125905692598437) (lf 1859779) (lf 131407143297191) (lf 3211601)) (node (lf 1532077) (lf 1679437) (lf 7584211023) (lf 3219847))) (node (node (node (lf 756683911430455428) (lf 100066832859176) (lf 756683911430455428) (lf 756683911430455428)) (lf 1482805) (lf 972894631594852500) (lf 1711436586065690716)) (node (node (lf 963870385950048390) (lf 16644595832) (lf 963870385950048390) (lf 963870385950048390)) (lf 9224227824150620029082) (lf 14967070935) (lf 3457321)) (node (lf 56628540203047) (lf 8412670172895966150788) (lf 15638257833) (lf 3359067)) (node (lf 12685025453) (lf 1695823) (lf 1657386792662171728) (lf 1335440))))) (node (node (node (node (node (lf 286725) (lf 1179715) (lf 286725) (lf 286725)) (lf 15906218149) (lf 7449731143) (lf 132507191877809)) (node (node (lf 113810124972175) (lf 117659019165736) (lf 113810124972175) (lf 113810124972175)) (lf 1387141674136010772) (lf 52232641372183) (lf 1711436585126035516)) (node (node (lf 153933104447496) (lf 126458065109076) (lf 153933104447496) (lf 153933104447496)) (lf 4094074925) (lf 122610245099679) (lf 3260715)) (node (lf 100617059377319) (lf 12027736546106338197510) (lf 136904835899561) (lf 3342687))) (node (node (node (lf 1409359877) (lf 1573022) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 184723389923404) (lf 2023635)) (node (node (lf 12013707411) (lf 12080472116) (lf 12013707411) (lf 12013707411)) (lf 1396149973036711958) (lf 136903762043093) (lf 210014103650366)) (node (node (lf 999886538786652302) (lf 131956697071716) (lf 999886538786652302) (lf 999886538786652302)) (lf 1432179320012849198) (lf 8634112179769926238370) (lf 3408183)) (node (lf 22542605918217) (lf 15638143175) (lf 1941613) (lf 3506535))) (node (node (node (lf 7231862348606289805445) (lf 12214255651) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106114751783057) (lf 5839167571) (lf 3080313)) (node (node (lf 5704687637) (lf 138550679928886) (lf 5704687637) (lf 5704687637)) (lf 9076653869361651826838) (lf 14967087323) (lf 3383707)) (node (node (lf 29139809902597) (lf 138555109113976) (lf 29139809902597) (lf 29139809902597)) (lf 106115624304816) (lf 1062975421309026468) (lf 3211591)) (node (lf 8560118009301034123428) (lf 12175328519692063703106) (lf 132507057627309) (lf 3506547))) (node (node (node (lf 1122313) (lf 876579) (lf 1122313) (lf 1122313)) (lf 3959857203) (lf 51132995510293) (lf 8389615675)) (node (node (lf 10256777044238822162438) (lf 15301640259) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 4228358203) (lf 16980353243) (lf 3227941)) (node (lf 125905692565637) (lf 11953940561512599404548) (lf 9076870068535266164902) (lf 3375445)) (node (lf 1532067) (lf 7315497029) (lf 132507192058063) (lf 3473789)))) (node (node (node (node (lf 9518817198302440767492) (lf 15302000740) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 100949364644900102929432590) (lf 1085498367919390896)) (node (node (lf 114910844559503) (lf 15771959336) (lf 114910844559503) (lf 114910844559503)) (lf 101716973625493) (lf 1540282755446259734) (lf 139105000063196)) (node (node (lf 102265185853586) (lf 136353669906516) (lf 102265185853586) (lf 102265185853586)) (lf 106115557187765) (lf 14967087313) (lf 3178801)) (node (lf 127005875314855) (lf 15503909063) (lf 16175145129) (lf 3309923))) (node (node (node (lf 4630683653) (lf 14362591318) (lf 4630683653) (lf 4630683653)) (lf 12819226767) (lf 16174948559) (lf 2056371)) (node (node (lf 12013756563) (lf 138550545711156) (lf 12013756563) (lf 12013756563)) (lf 105015777091751) (lf 1777877) (lf 3195139)) (node (node (lf 1335331) (lf 15772467302) (lf 1335331) (lf 1335331)) (lf 106115691372703) (lf 55531981545509) (lf 3522871)) (node (lf 1333091880732508196) (lf 14564335753) (lf 68727060930637) (lf 3342701))) (node (node (node (lf 2617434119) (lf 548899) (lf 2617434119) (lf 2617434119)) (lf 97318390276241) (lf 5839151123) (lf 3080313)) (node (node (lf 117110136283283) (lf 14362869846) (lf 117110136283283) (lf 117110136283283)) (lf 136901614297269) (lf 14967070875) (lf 3293453)) (node (lf 55528894341157) (lf 565315) (lf 56631493189671) (lf 3162443)) (node (lf 8560118009301034107016) (lf 1925325) (lf 139104127393965) (lf 3408249))) (node (node (node (lf 92918464454791) (lf 16107044899) (lf 92918464454791) (lf 92918464454791)) (lf 92484965266054652776169490) (lf 12544200348022960848916) (lf 16980599003)) (node (node (lf 100615985488007) (lf 876611) (lf 100615985488007) (lf 100615985488007)) (lf 12819341499) (lf 16980353229) (lf 3227943)) (node (lf 8412526040113556504708) (lf 15369674949) (lf 15638257893) (lf 3490133)) (node (lf 3288703013) (lf 15906513101) (lf 1080995317913796814) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 16107307120) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 14966972615) (lf 1007699)) (node (node (lf 936845489248256136) (lf 100067638165556) (lf 936845489248256136) (lf 936845489248256136)) (lf 828761849185206420) (lf 9076798002144061571270) (lf 139104060407996)) (node (node (lf 499739) (lf 14362173526) (lf 499739) (lf 499739)) (lf 139101174472885) (lf 14899970264) (lf 3309875)) (node (lf 127005338427527) (lf 127007486173319) (lf 893035) (lf 3424613))) (node (node (node (lf 11074084997) (lf 1925278) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 14027432081) (lf 1126035161941164210)) (node (node (lf 3556941843) (lf 116560447045686) (lf 3556941843) (lf 3556941843)) (lf 105015642841239) (lf 1794139) (lf 3293443)) (node (node (lf 811043) (lf 16107044971) (lf 811043) (lf 811043)) (lf 864796144299327662) (lf 1603336999258325028) (lf 3326271)) (node (lf 97318121824421) (lf 1044953874094915720) (lf 110016382146554406048989228) (lf 3408241))) (node (node (node (lf 11208302727) (lf 14227767331) (lf 11208302727) (lf 11208302727)) (lf 132503030833297) (lf 14698586323) (lf 136905708339416)) (node (node (lf 1237015) (lf 1925312) (lf 1237015) (lf 1237015)) (lf 106115288703145) (lf 68725718605909) (lf 3326231)) (node (lf 88255274414894044026257412) (lf 1614019) (lf 1612345298024710182) (lf 3342667)) (node (lf 10994736881380318609442) (lf 1794243) (lf 1957999) (lf 3506553))) (node (node (node (lf 9731907717) (lf 16912449571) (lf 9731907717) (lf 9731907717)) (lf 12550856883) (lf 121510330671253) (lf 2072701)) (node (node (lf 819742003734659206) (lf 16107044931) (lf 819742003734659206) (lf 819742003734659206)) (lf 16845889723) (lf 6376087639) (lf 3375401)) (node (lf 30239321546759) (lf 117111747289221) (lf 132506789404841) (lf 3473751)) (node (lf 7315234853) (lf 15906611405) (lf 1974385) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 1335454) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 14966972559) (lf 679987)) (node (node (lf 3422740499) (lf 116560312827956) (lf 3422740499) (lf 3422740499)) (lf 34638307680295) (lf 9076798002144061472918) (lf 7449862207)) (node (node (lf 10478164998019837231116) (lf 138552827412566) (lf 10478164998019837231116) (lf 10478164998019837231116)) (lf 1135011022429913260) (lf 1859683) (lf 3473717)) (node (lf 8486285992611741450374) (lf 14564253893) (lf 1941739) (lf 3359079))) (node (node (node (lf 13221601413) (lf 11274616867) (lf 13221601413) (lf 13221601413)) (lf 1369155862660497452) (lf 1712273) (lf 16577781975)) (node (node (lf 434197) (lf 12214689846) (lf 434197) (lf 434197)) (lf 7010591510958326464662) (lf 6376087635) (lf 3416479)) (node (node (lf 1859747) (lf 16912449643) (lf 1859747) (lf 1859747)) (lf 106115557171377) (lf 128108474179749) (lf 3227973)) (node (lf 128104984289445) (lf 745549) (lf 132507057823949) (lf 3359091))) (node (node (node (lf 11208417415) (lf 15301640227) (lf 11208417415) (lf 11208417415)) (lf 8855234388183685070992) (lf 14698569875) (lf 136904768684216)) (node (node (lf 5838659591) (lf 14227767363) (lf 5838659591) (lf 5838659591)) (lf 864792845495992488) (lf 6241820749) (lf 3522841)) (node (lf 99517145063557) (lf 1613893) (lf 9076870068535266394310) (lf 3244369)) (node (lf 1925293) (lf 5436448837) (lf 7584210991) (lf 3375485))) (node (node (node (lf 1207006484530044932) (lf 12886278184) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 33538661834789) (lf 990909030104334484) (lf 1711436586065690684)) (node (node (lf 963870386419851398) (lf 16912449603) (lf 963870386419851398) (lf 963870386419851398)) (lf 1548349) (lf 14967070879) (lf 3522857)) (node (lf 56628540137479) (lf 1630279) (lf 136905372803301) (lf 3211615)) (node (lf 11879686285) (lf 5436465223) (lf 1657386792662171696) (lf 11275468840))))) (node (node (node (node (node (lf 548869) (lf 1597584) (lf 548869) (lf 548869)) (lf 12684992653) (lf 5302181903) (lf 1085498367919587536)) (node (node (lf 113810124955783) (lf 125355600674856) (lf 113810124955783) (lf 113810124955783)) (lf 99517816152213) (lf 1540282755446358086) (lf 139105067180253)) (node (node (lf 102815008776339) (lf 14227955796) (lf 102815008776339) (lf 102815008776339)) (lf 68723570810925) (lf 122609976598687) (lf 3309867)) (node (lf 96218610196615) (lf 14430101703) (lf 15638241449) (lf 3514795))) (node (node (node (lf 2483101701) (lf 1294403) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 1712335) (lf 2023603)) (node (node (lf 14161191059) (lf 15772057652) (lf 14161191059) (lf 14161191059)) (lf 1396146124410372118) (lf 1777879) (lf 1720442135247568958)) (node (node (lf 999903581552459926) (lf 136354743648356) (lf 999903581552459926) (lf 999903581552459926)) (lf 106115691405495) (lf 1876069) (lf 3424567)) (node (lf 26940786663433) (lf 15637995657) (lf 68727060930661) (lf 3539303))) (node (node (node (lf 1543577607) (lf 12215148598) (lf 1543577607) (lf 1543577607)) (lf 132504104607919) (lf 6107603027) (lf 3080313)) (node (node (lf 3556941829) (lf 1572931) (lf 3556941829) (lf 3556941829)) (lf 9076653868811560468630) (lf 16846135515) (lf 3178761)) (node (lf 55528894308389) (lf 106115624272048) (lf 1062977070777794724) (lf 3227975)) (node (lf 8560081976655523119240) (lf 1695949) (lf 139104127590605) (lf 3539315))) (node (node (node (lf 2751537159) (lf 1925155) (lf 2751537159) (lf 2751537159)) (lf 3557187603) (lf 1531274456545771588) (lf 1007707)) (node (node (lf 100615985488019) (lf 15302418532) (lf 100615985488019) (lf 100615985488019)) (lf 4094124083) (lf 139103053766869) (lf 3309861)) (node (lf 125906229436549) (lf 14295867589) (lf 9076870067985174806694) (lf 3391829)) (node (lf 1925307) (lf 7315628109) (lf 132507192058031) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 15436218470) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 14027448519) (lf 1085498367650955440)) (node (node (lf 792713258540826760) (lf 131952670539816) (lf 792713258540826760) (lf 792713258540826760)) (lf 103915996881045) (lf 12617996332616565440534) (lf 139105000063164)) (node (node (lf 119857371898002) (lf 138552693194836) (lf 119857371898002) (lf 119857371898002)) (lf 139101174472891) (lf 14832836817) (lf 3211569)) (node (lf 127004935774343) (lf 14430036103) (lf 16712016041) (lf 3342691))) (node (node (node (lf 4630814725) (lf 15302115428) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 14027448465) (lf 1859795)) (node (node (lf 14161240211) (lf 12886392886) (lf 14161240211) (lf 14161240211)) (lf 105015777091735) (lf 16711885013) (lf 3227907)) (node (node (lf 303139) (lf 131956831289446) (lf 303139) (lf 303139)) (lf 106115691307167) (lf 59930162274341) (lf 3211583)) (node (lf 1333088032240467976) (lf 1044953874766020804) (lf 68727060930605) (lf 3285391))) (node (node (node (lf 4764917767) (lf 1597475) (lf 4764917767) (lf 4764917767)) (lf 132503030833321) (lf 6107586579) (lf 3080313)) (node (node (lf 117110136283269) (lf 15302393956) (lf 117110136283269) (lf 117110136283269)) (lf 106115288719529) (lf 14698569883) (lf 3490067)) (node (lf 55528894275589) (lf 581699) (lf 61029808136231) (lf 3195211)) (node (lf 385069) (lf 1695939) (lf 8855504637150434525356) (lf 3424633))) (node (node (node (lf 9731907719) (lf 16107462768) (lf 9731907719) (lf 9731907719)) (lf 12282405043) (lf 1531274456545656852) (lf 16980598971)) (node (node (lf 118208171532423) (lf 1925187) (lf 118208171532423) (lf 118208171532423)) (lf 12685107355) (lf 139103053717709) (lf 3260711)) (node (lf 1368103) (lf 14295801989) (lf 128108608659625) (lf 3539285)) (node (lf 4094042157) (lf 14832738501) (lf 1080995317913796782) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 16644178040) (lf 1204359) (lf 1204359)) (lf 3154436111) (lf 16040714439) (lf 1007667)) (node (node (lf 936845489248239752) (lf 12886376500) (lf 936845489248239752) (lf 936845489248239752)) (lf 846776247694688404) (lf 8191327264458147414166) (lf 8255299679)) (node (node (lf 499733) (lf 15772336214) (lf 499733) (lf 499733)) (lf 139101174472877) (lf 14899970256) (lf 3375413)) (node (lf 127005875298439) (lf 127008023044231) (lf 909419) (lf 3457381))) (node (node (node (lf 13221568645) (lf 16107421808) (lf 13221568645) (lf 13221568645)) (lf 62125695688745) (lf 16174948557) (lf 16712130791)) (node (node (lf 5704425491) (lf 117659958689846) (lf 5704425491) (lf 5704425491)) (lf 105015642742935) (lf 6376104027) (lf 3318163)) (node (node (lf 1351843) (lf 16108052592) (lf 1351843) (lf 1351843)) (lf 860289795624386718) (lf 1603340847750348836) (lf 3350935)) (node (lf 128104984289447) (lf 1044953874766020744) (lf 110016824881924623630434348) (lf 3441009))) (node (node (node (lf 13355786375) (lf 14228414548) (lf 13355786375) (lf 13355786375)) (lf 106114751733905) (lf 14295916691) (lf 136905708339384)) (node (node (lf 3691175955) (lf 16107700336) (lf 3691175955) (lf 3691175955)) (lf 136902151184565) (lf 6241869909) (lf 3375385)) (node (lf 99517413531813) (lf 1630403) (lf 1612349146650951718) (lf 3359055)) (node (lf 1433773) (lf 1925339) (lf 7584211047) (lf 3539321))) (node (node (node (lf 11342520453) (lf 16912769148) (lf 11342520453) (lf 11342520453)) (lf 12282388627) (lf 990910679573217476) (lf 68727732019293)) (node (node (lf 963857191810515078) (lf 16107724912) (lf 963857191810515078) (lf 963857191810515078)) (lf 12550824091) (lf 6376054863) (lf 3408169)) (node (lf 56628540153895) (lf 125907840311429) (lf 16712016103) (lf 3490135)) (node (lf 7315365933) (lf 14832738445) (lf 62129856946225) (lf 1294480)))) (node (node (node (node (lf 1597587) (lf 11275583528) (lf 1597587) (lf 1597587)) (lf 91277957943850287122137102) (lf 16040714383) (lf 1666398938913718322)) (node (node (lf 82814444134824463330082835) (lf 117659824472116) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 34638307680279) (lf 9076798001593970114710) (lf 210014909087838)) (node (node (lf 87421577519247) (lf 126459138850916) (lf 87421577519247) (lf 87421577519247)) (lf 1564735) (lf 6913040483) (lf 3506485)) (node (lf 8486322024707295297670) (lf 15637995717) (lf 1958123) (lf 3408231))) (node (node (node (lf 11074183301) (lf 11275624488) (lf 11074183301) (lf 11074183301)) (lf 106114751783081) (lf 16174948497) (lf 16577781943)) (node (node (lf 696341) (lf 15772074038) (lf 696341) (lf 696341)) (lf 9076653869361651925158) (lf 8255168603) (lf 3449251)) (node (node (lf 1351717) (lf 16913358972) (lf 1351717) (lf 1351717)) (lf 869299194305118384) (lf 1062977070778040516) (lf 3293509)) (node (lf 101716168319113) (lf 745551) (lf 132507057823917) (lf 3391859))) (node (node (node (lf 13355901063) (lf 15302156388) (lf 13355901063) (lf 13355901063)) (lf 8855301943827497320592) (lf 8043744303020015894674) (lf 2056315)) (node (node (lf 5838921751) (lf 14228676692) (lf 5838921751) (lf 5838921751)) (lf 1116994424628740264) (lf 8389369941) (lf 3522845)) (node (lf 125906229469349) (lf 55531042086981) (lf 9076870068535266394278) (lf 3342673)) (node (lf 1433763) (lf 6241787981) (lf 7449927759) (lf 3391869))) (node (node (node (lf 112161729912964) (lf 11274838056) (lf 112161729912964) (lf 112161729912964)) (lf 1387141674136125476) (lf 990910679573102740) (lf 1711436586065559612)) (node (node (lf 1543675913) (lf 16913031292) (lf 1543675913) (lf 1543675913)) (lf 4094124085) (lf 14967038159) (lf 3162411)) (node (lf 88858040197222780681601030) (lf 56630687948871) (lf 16175145189) (lf 3244383)) (node (lf 15906250925) (lf 6376005711) (lf 1657386792661942320) (lf 12080775220))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaf615e86270589 0x1a8a162c26f0581 0x111424449478cc2 0x252e30a86a29293) (w 0x1ed44a6c7e10f25 0x25460628280929f 0x1fb43b8495384c6 0x255e3f6872292ab)) (q (w 0xa8a4acc7e10fbd 0x54c0ea832302e2 0x1aac35886e10e06 0x256e00686a90d5e) (w 0x257631386310abd 0xf624afc5d70d41 0x12224b0c50309fa 0x18ac23c49638c3a))) (q (q (w 0x98c15249658d1a 0x25a6222846892cf 0x1f744b5c7ed0fd5 0x125c312849c92db) (w 0x127627f8387092f 0x25be067836f08f5 0x19ec4b8c9590f69 0x2f414049738bf6)) (q (w 0x9dc13a811292eb 0x1bbe3d786ee92ef 0x242c48785bb1205 0xca419781e892f3) (w 0x25ee28f85508653 0x25f646c84b11195 0x19243f587ed0f95 0x1dc43f6876492ff)))) (q (q (q (w 0x26063ed874e8ee3 0x1ef636287bd0c3d 0x1dd24c1c7d10e35 0x1c5a4c2c7a30f76) (w 0x163c32e498792ae 0x1b143f5869e9313 0x26363f087669317 0x263e43e8587119d)) (q (w 0xb024c8c38d0ac5 0x1c6414149938c82 0xe3424d49958d7a 0x2666330869e932f) (w 0x1da24cdc0250505 0x140424c499d8fa2 0x268630a869e933f 0xd9c23b49a3890e))) (q (q (w 0x269e3e6864a934b 0x26ae3b389a98d7a 0x26be22289ad88d6 0x7a24d8c6610d41) (w 0x4dc0ab815f1246 0x26d61c784969367 0x1f724dbc2d91311 0x162432e49b98fda)) (q (w 0x26f631382929377 0x1c624dfc24b03d1 0x270614189a99352 0x85c15149c384c6) (w 0x9641a442178436 0x271639182a28437 0x1eca4e3c2630505 0x272e3ce89c98fda))))) (q (q (q (q (w 0x1b4a4e6c5bb0d29 0x1f843da46b78d6e 0x1c1c3c187528da7 0x19624e7c1d5078a) (w 0x18ec32c49d18c72 0x334139829293a7 0x101c20589a293ab 0x102e2c7865a880f)) (q (w 0x1a424d1c38f0041 0xbf434849d7862a 0x1aec38449d989a6 0x1f843e6470983aa) (w 0x62c15e49db8e32 0x186c29a49dd865a 0x278633781e893bf 0x1b524f1c5d70d49))) (q (q (w 0x7e40f446d58d76 0x279e3f0871893cb 0x23ee43988fb0041 0x1c7a4f4c5c10d29) (w 0x1daa4f5c76d0f0e 0x14d423587970f76 0x27be13b802093db 0x25ca4f8c1850579)) (q (w 0x25ce33085a70bae 0x268a4f9c7870ed9 0x9640e649a386ae 0x4dc09c81c893eb) (w 0x27e62d2869493ef 0x1f324fdc7d10f9d 0x13ec4da49fd931a 0x28060ff81e893ff)))) (q (q (q (w 0x1e44501c7ed0f39 0x281e2dd8606940b 0x282631286330585 0x1342505c6170d45) (w 0x18742354a0d8cda 0x1c1e38381d4941f 0x1a843f5c9c90fd5 0x15ec0c781ca9393)) (q (w 0x284e20b85f29423 0xb0a50ac3f10c0d 0x63431f839113de 0x13141f783d893df) (w 0x285e28c851b082a 0x2866362879d0aa1 0x20a640e88290041 0x211c50dc6410585))) (q (q (w 0x72a50ec1390276 0x1f8a50fc58d04b2 0x1f443f149839306 0x288e4c1867e9443) (w 0x19f2512c6610cfd 0xdb42a14a278cc2 0x28ae33886349453 0x1c9e3f887d10e4d)) (q (w 0x1c0c516c7c90d5d 0x8142e84a2f801a 0x7a2518c53f0a86 0x1f4437c4a338632) (w 0x28ce1888a328df3 0xf140068a2d0ea1 0x28d6131827e945b 0x14ca51bc7c90ea1)))))) (q (q (q (q (q (w 0x9bc14a4a398c26 0x271636289c49477 0xa8a51ec5c70a7d 0x98c1514a3f8c36) (w 0x290e0a385349483 0x4ac09282f30669 0x1ae635d86b8866b 0x14c2058c2730161)) (q (w 0x1d9c3c984670c32 0x9d431a46bb8d7a 0x1dde3c387768f27 0x1d41dc4a458e56) (w 0x3ee05480fa948f 0x7a2524c1470359 0x198433d4a4b84ea 0x293e30c846a949b))) (q (q (w 0x11a2528c66d0c69 0x51c29b4a538192 0x295e17e834494ab 0x296645c85a71181) (w 0x296e30781ff0c0d 0x174a52ec4a50ca9 0xa9a52dc60714b6 0x16bc33e4a45948a)) (q (w 0x1b7636186dc94bf 0x1f8a530c31d0681 0x19ec2378a63933a 0x15042a185a506ba) (w 0x19fc30a846894cb 0x1afc36087e30eda 0x32360c71b0e3e 0x19fa357c6b10d5e)))) (q (q (q (w 0xbf44a946b18612 0x1afc3b484688e37 0x19fc14087e30c3a 0x8841a046bf8d82) (w 0x18742344769844e 0xd12533c2830edb 0x28aa534c2270442 0xf9433d4a2b88b2)) (q (w 0x64c52582c094d7 0x2cc2374a4b8272 0x29be137829094db 0x1cb237ec6c30df9) (w 0xc7c350472d8d86 0x8d42fb833f14e3 0x29d606289c694e7 0x752361c6c30e41))) (q (q (w 0x169433d4a2f945e 0x29e61668a3a94ef 0x752360c6c10501 0x298c23447038e06) (w 0x185433d4a7b8cf6 0x184c2984a7d88d2 0x1d463a883c494ff 0x1ee2540c30d03d1)) (q (w 0x2fc23447b98f76 0x2a1601f82929507 0xa0a543c2010525 0x1d9c2374a89818a) (w 0xb345374a8b8d7a 0x2a3e16682c4951b 0x32548c5c90a81 0x1c5a354c6ab0d52))))) (q (q (q (q (w 0x29d424586ab92aa 0x1bea549c44501be 0xbf419f46fb8f76 0x29142454a95846a) (w 0x4bc0998a88952f 0x233416888b69533 0x2a7613182a69537 0xa9a54fc4b10cb5)) (q (w 0x150a550c48b0c3a 0x1f7c33d4aa386f2 0xa9a552c5a70d7a 0x19fa362c6c50e46) (w 0x2aa61408aa78c2e 0x1af635e87190fbe 0x1c6622b82770c69 0x3ee09480fb0255))) (q (q (w 0x2aae457818d10f9 0x1bd2340c6610d01 0x1b02391c7230fda 0x492360c3090192) (w 0x169c33d4aad8146 0x2ac62298498955f 0x2ace17c82f70c69 0x2ad62d783070cf9)) (q (w 0x26061e289810ef9 0xc6a540c3131501 0x17f255bc1d703c2 0xa0255cc69f0fd6) (w 0xb3432b4abb930e 0x2afe2808512957b 0x2b062a183f10a81 0x1502561c35d08fd)))) (q (q (q (w 0xd41dc4ac58b4a 0x1b0626f86c0958f 0x1afe18484df0d7d 0xa0c564c61b0a65) (w 0x1f4439087951597 0x1c863f487e30e72 0x25a4566ca630cfd 0x2b3e18480c909be)) (q (w 0x17f2568c4a50cb5 0x6407b49c99392 0x18642a84ad3803a 0x9145404ad58916) (w 0x25a256bc3470686 0x2b6e05f8ad989be 0x14ee347853b0521 0x197432c86210c4e))) (q (q (w 0x274625489d095bb 0x1a3c31681f90521 0x2b342344adf83fe 0x1a7a566c66109be) (w 0x137c2344ae18bae 0xed421d859095c7 0x1fc2572c4a70762 0x12bc32c4ae78fa2)) (q (w 0x4400780f695d3 0x2bb6510879495d7 0x2a32577c4ff0929 0x1252542c26f150a) (w 0x126a578c45909f6 0x2bce32080eb08b6 0x2b3257ac6130cf5 0x1dc42344af7817e))))))) (q (q (q (q (q (q (w 0x24fc54047719292 0x175c2ab4af9862a 0x26e64dc879c95f7 0x147c2d385530cfa) (w 0x2bfe2c1865a95fb 0x26142454b018966 0x5ac1484b038aae 0xb0a582c1db04e2)) (q (w 0x17c2583c05f00c2 0x17844e74b09882e 0x137c5124b0b8bbe 0x2c3e30c8554961b) (w 0x272e2fe89cb0aa1 0x196a588c5230abd 0x1eda589c4b30aee 0x1ede3d085fd0fa2))) (q (q (w 0xc8419184f5139d 0x1a7c1ff83e10b5e 0x1fc42ff85fd0d42 0x1e843f687d10f66) (w 0x19840bb85570f3a 0x1edc2a9479d8bae 0x2bf258ac5a70f6f 0x2c5257ec6610bae)) (q (w 0x17f258ac51f0bae 0x175c2a84b17929e 0x2c6e2eb85fc9633 0x13b458ec4310a35) (w 0x298e5318682963f 0x24da3cac7d10f29 0x16943474b218b12 0x2b9e57387a09647)))) (q (q (q (w 0x226c45389611041 0xd24129832892c3 0x1eec3d14b258686 0x2c9e21685188f47) (w 0x1462594c5010a31 0x19f2595c42d09fe 0x1eec3cb4b2d8b4e 0x2cbe11083468f2f)) (q (w 0x2cc61898a810652 0xd0c1a482510651 0x2cd604182329667 0x2a045988329048a) (w 0x7a2598cb330626 0xd24193832b04a6 0x64c15f4b378686 0x19fc51087ce9673))) (q (q (w 0x288633087cf8c8a 0x1f2a587cb0f0915 0x137c5104b3b92aa 0x191459d8488967b) (w 0x13ac0694b3f888a 0x2d0600780170d22 0x251a5a1c32703d1 0x94404a4b4592fe)) (q (w 0x2ac62508ab0968f 0x2d2601980350531 0x111432289fd08d1 0x2d2e2dd868e93fb) (w 0x2d3648585d71209 0x2d3e48284451225 0x27925a8c5d70aa5 0x15c2b149e58446))))) (q (q (q (q (w 0xa6413889e496a7 0x2b8a5aac3490526 0x19143e687e10ece 0x2cec3224767888a) (w 0x2d5e31882909677 0x183a5acc3ed0a35 0x325adc57f0876 0x13ec24b46b98d72)) (q (w 0xbf418f834296bb 0x2d861238a8096bf 0xd241a3832b1501 0x2d960b3829496c7) (w 0x9bc16282270585 0x188433781e916cf 0x2dae28f855296d3 0xb125b6c63f1671))) (q (q (w 0x1f2c3224b6f8c7e 0x2dce1c883b696e3 0xaf2543ca870529 0x17f25bac16f063e) (w 0x4aa369c7df0da6 0x1f7e19982bd0452 0x15525bbc2210579 0xbf459e4b798a3e)) (q (w 0x2df6042842096f7 0xa5423d836d02d5 0x2fc2228acc96ff 0x3f400b80f8959b) (w 0x3f6194834681f3 0x1e825c0c05d057d 0x13ac23c47a18fa2 0x16f41b4853e9707)))) (q (q (q (w 0x2e1e2798514970b 0x2e2618b830f03d1 0xc725c5c0c915c5 0x157218ec1d703c2) (w 0x2ddc1a34b8d8a46 0x11143b84b778656 0x2e3e19682bc8ee3 0x26ea567c661159d)) (q (w 0xdf41d84b918966 0xf1451b873c9727 0x169c2d68a3786ca 0x2d8c5b08b36972b) (w 0xc4c129834896c3 0x2e5e314854496c7 0x16743474b998d1a 0xd0c1498b550c5a))) (q (q (w 0x4e40cd4b55862a 0x9e609d82788337 0x17ca339c5a30ce5 0x167c2f645f38b3e) (w 0xe661ab83988bdb 0x14922f7c59f0bdd 0xd6422f452586b6 0xdee1aa837a88bf)) (q (w 0x66224ec4a70939 0x4e40cf41998272 0x67609c819c833f 0x173a2f8c59f0be1) (w 0x16742e845cf8b3a 0x174e2ce85d28ba3 0x5a20b5c13702d5 0x4dc0b64169826e)))))) (q (q (q (q (q (w 0x284e2cf8a1282db 0x2972547c63b151d 0x18ec55e4a5d8c72 0x2b4631c8ad0957b) (w 0x2c224f2c13713c9 0x16542dc4b098b3e 0x16de2ca85b68b73 0x5fa2dac5950b69)) (q (w 0x4c40c1417f8262 0x60609881808307 0x1142136c13304d9 0xd341b2445186a2) (w 0xe0e1a7838286cb 0x5421c2c34f0709 0xd341b14151825e 0x178e2cb85e286c7))) (q (q (w 0x54a290c5990a41 0x4bc0aa4153825e 0x277607689dc82ab 0x2a12508c0711421) (w 0xb5c4e94a85859a 0x2c4e31b8b1293a7 0x285a56fc31915bd 0x18fc5254a1786aa)) (q (w 0x1afe06486be9497 0x27ba582c1e51609 0x13dc20349ef86ae 0x2e562ca8b94880f) (w 0x256a585c5971615 0x1ad4006495b825e 0x1ab6356800c8d6b 0x27a006c6b30019)))) (q (q (q (w 0x1bfc0ea409f8d9e 0x1b3e38081d48d67 0x87a0eac70503a9 0x1c44136421f8e16) (w 0x1c06389826c8dff 0xf12136c71504d9 0x1d3c1e247058e9a 0x1c463a983c48e17)) (q (w 0x10321e2c7550789 0x1d84228440d8eae 0x11463b184508e27 0x1482261c77b0985) (w 0x1e3c29047158f16 0x1d3e3c485208e9b 0x187a290c78d0a41 0x1f0430f47538f7e))) (q (q (w 0x1d5e3e3861e8eab 0x187a3b0c7c50c3d 0x1fb4206461f8f86 0x130e3f684c2881b) (w 0x87a3a9c7e10ea5 0x1f443aa421f8f76 0x1b6e3c386da8eab 0x1b7a04fc787013d)) (q (w 0x1f6436846df8e72 0x1ce63ec87428da3 0x1c12359c7d90d65 0x1f6c37147058fb2) (w 0x1ab63ed86ac8dc7 0x1c2a367c7db0d9d 0x1f6c3a7470b8fb6 0x1b263e486c88e87))))) (q (q (q (q (w 0x1bb2372c7c90dc9 0x1f2439e46ed8f92 0x1d1e3e487468e7b 0x1c5237fc7c90dfd) (w 0x1ebc00647158f92 0x7563d781d4801b 0x1cfa366c7830d99 0x1e0c3a4473f8f06)) (q (w 0x1d3e3c187808e93 0x1c4235ac7830d69 0x1cdc39a47118f06 0x1ba639b86e88e6b) (w 0x1b2a379c7370de5 0x23cc01046cb8e6e 0xf3e1e780208e6f 0x821acc3590041))) (q (q (w 0x213c010435586aa 0x1dee47880208ec7 0x821a5c34b0041 0xd6c010435786ae) (w 0xf261e4802086b7 0x821eac3d50041 0x239c01047819102 0x1e1e46f80208f07)) (q (w 0x823c4c8c90041 0x23dc010478b91fe 0x1e3e47180208f1b 0x823d7c8b30041) (w 0x226c01047bb91d6 0x8640380208f7f 0xf6200fc01f07b1 0x541ec47c190a6)))) (q (q (q (w 0x6e00d83d8802b 0x1cda1ecc86b0f81 0x4f4292473790d6 0x1d8e09687628a4b) (w 0xd2a3bdc8690ef5 0x4f41ad434b90a2 0x1f0616789dc86b7 0x14823a6c1350e99)) (q (w 0x4d43a14521826a 0x1c5609a87148e87 0x1e0a3c0c83f0f01 0x215c3c3478390be) (w 0x1e2642587888f0f 0x1e323c5c8770f15 0x216c3c7478d90de 0x1ebe42387ae8f1f))) (q (q (w 0x1efa3ddc8630f75 0x1fec01047bf9086 0x1f0e52582bc8043 0x2b2a3e2c34d1729) (w 0x277c13f47c7828e 0xdbc1ac47c9828e 0x13ac23c847f08ae 0x99c1328a2e8fa3)) (q (w 0xa1414081450fb3 0x15fc1b683b88fb7 0x25343e447e18876 0x7c47d47c993ce) (w 0x1fb649d80150036 0x1b0c3ca8ac904fd 0x169c33e87e90fc6 0x18fc2b147fb828e)))))))) (q (q (q (q (q (q (q (w 0x1a42427c18d100f 0x18ac429c5cf0412 0x259423c847f07e2 0x276c140486b89d6) (w 0x226e13188818c8e 0xeda459c2730529 0x273a464c43b0b1a 0x14d42ca81f107ca)) (q (w 0x175c45148df8a66 0x57414a48e39152 0xd62475c26f11cf 0x1a32478ca090316) (w 0x6342af485390a6 0x1c743cb853291e7 0x9fc47fc61311ef 0x276e2d381470ff6))) (q (q (w 0xd0c12282511685 0xcac1a349dd8692 0x27745c4824513bf 0x1fec30b89da9413) (w 0x159c2ea86a08ff7 0x25a4edc6290cbe 0xfc1484a4b8416 0x2b2e58282711593)) (q (w 0xd0c56f822303d2 0xd8a582cb550692 0x2bd42994b438e76 0x28b257ac94d12b2) (w 0x173a5cac449088e 0xa441fa8b9b840a 0x1884313868f0d22 0x26345078280973b)))) (q (q (q (w 0x7fc4f04b9f93ce 0x28ba4f0c6950d22 0x2c125d0c17302f2 0x8140b54b05862a) (w 0x18b41488293007e 0x6b25d1c6950d22 0xa4a5d2c13f02de 0x7a2565c2711596)) (q (w 0x1aba5d3c251048a 0x5dc2a94ba981ae 0x2daa5d5c51f0bae 0x1040694bad82ee) (w 0x16542cb85fc975f 0x4c409781ac9763 0x2ed603788fa9767 0x21cc49d8ba7102d))) (q (q (w 0x2ee605f846a976f 0x2ef61a88bbb869a 0x2efe0a485a91459 0x2f0638887ab0b71) (w 0xa925e1c5db0789 0x2f1e06b8bc584d6 0xb24078832d0581 0x20e45e4c64104de)) (q (w 0x1bec3e94bcb9186 0x27e2327c64f179b 0xb245374bcf89a6 0x1a3c1fa85ce97a3) (w 0x2f5630e82a497a7 0x1a42294c5290f79 0xfcc03f4bd78cde 0x2f661b1853687e7))))) (q (q (q (q (w 0x15525edc5d716d5 0x33c1a54bdd82ee 0x13bc4d24bdf819a 0x141c28287ec89df) (w 0x2f8e28f8b1897c3 0x5400d801f0f11 0x2f9e30b82a297cb 0x11a25f4c175054d)) (q (w 0x19a41924beb89a6 0xcfa5f7c73517db 0xb241604bf18592 0x2fc61968bf097e7) (w 0x17ea231c4630ea5 0x21725fac5950b2e 0x2fde09781350a66 0x20925d4c0db1751))) (q (q (w 0x3bc4da4bf981e2 0x2fee2d38530936b 0xd341a988e511fa 0x166c33e893c97fb) (w 0x19845964bff8b2a 0x300e2cd867a9803 0xc0c602c6650cfd 0x30262d78a4c980f)) (q (w 0x2932605c9591499 0x3bc47d4c0d8b4e 0x84c3504c0f81d2 0xd342334c118422) (w 0x84c3524c1386a2 0x1ea42db4c158422 0x304260bc5950e0a 0x2f9e108820f17ce)))) (q (q (q (w 0x8f611e86b30e19 0x125260cc7050eb1 0x16da60dc63d071a 0xb241494c1d83e2) (w 0xccc59a4c1f84de 0x30862cc8532966b 0x1bfe17486ff0e05 0x300a611c2110545)) (q (w 0xd7c35d4c038b2a 0x13c2aa46bb8b62 0x84c1078b6a984b 0x30a63cb87d2984f) (w 0x30ae28f864b0a66 0x11a4237835f1729 0x10242a84c2d9826 0x307e18a8c1e985f))) (q (q (w 0x1f5a612c04d1849 0xf741b14c318dba 0x30d628f85309867 0x30de164831514dd) (w 0xca261cc2a1035d 0x18b43484c3b8b86 0x30fe18a8297187b 0x31062cd85970d3d)) (q (w 0x14c2621c6690d45 0x30c43264c4587ce 0x311e1c6855c9863 0x1a32624c51d0a65) (w 0x16546104c4b8b4a 0x16cc0f7867c9843 0x2fce1378bf2989b 0x3132627c04306a9)))))) (q (q (q (q (q (w 0x5aa628c5b31472 0xac0d74c538b86 0x7c00d878298ab 0x1a40d94c57802a) (w 0x128c4cb4c598292 0x6941534c5b88a6 0x317e3208bf298bb 0x6ca630c0cf0f15)) (q (w 0x2be2631c64d179a 0x2d1257cc31510ee 0x4dc6274c6589e6 0x319e07882c6989f) (w 0x2f92634c4f3092d 0x18cc24c4be591aa 0x3541be8c6898d7 0x16542cc853098d3))) (q (q (w 0x31be33486a098db 0x192c638c7a30fa5 0x29c62ea8a7098e7 0x16d263ac01f06ad) (w 0x178a3d5c7110f56 0x1d1c3a84c778f62 0x31ee2d2861098f3 0x30ee1a28c3b0c21)) (q (w 0x31f62f381930abd 0x7c00a801b0f1d 0x2a1c5bf4c7f922e 0x2dfe4b78273019a) (w 0x19041c780f30935 0x320e22384669903 0xf7433d8aed0a61 0x321e13482a4990b)))) (q (q (q (w 0x2eb2642c5b11909 0xd12644c2a90d3a 0x10fc61d4c8b84b6 0x10142aa4c3b84b6) (w 0x32360bb851f175a 0x323e25184531835 0x125a648c5d50d3d 0xeda649c0d506fa)) (q (w 0x2b2a64ac573071a 0x1a3a64bc67305e2 0x6c6274c998cde 0x327639687a69937) (w 0x11e24e2c9c50de9 0x2a0264fc453094a 0x2ccc5988ad7045e 0x94c12381e89663))) (q (q (w 0x4ec09b82909943 0x20ac59888089947 0x2052652c8571212 0x2032653c9371662) (w 0x31d2654c9231662 0x1e3263ac387071e 0x32ae49b801f0036 0xd5a656c3dd0a61)) (q (w 0x114c4b74caf819a 0x32ce1b583b89963 0x158c2ae822b0331 0x14962d08524996b) (w 0xde1db8037075d 0x11ea65bc37b075d 0x2b241494cb9819a 0x32ee02983b09593))))) (q (q (q (q (w 0x1d41b584350761 0x327664e82a8886b 0x17f2263c4c70ce5 0x32f62998b6b0346) (w 0x3cc24b4cbf8f72 0x116c1ac4cc1871e 0x2ce61998b389987 0xa42662c475052d)) (q (w 0x189c3478ac918a6 0x175c65e4c538c42 0x104c2f84cbd8a3e 0x332605f8ae2998f) (w 0x2372665c0850fd9 0x1441c14ccd9826 0x33460be82a6999f 0x1c1c38186b51752))) (q (q (w 0x10041fe855099a7 0x254018809299ab 0x33660fa815099af 0x336e1b080c308dd) (w 0xd5a66ec6150f9d 0x13a427180a1002a 0x337e02f847708f6 0x16d2670c0ab08bd)) (q (w 0xdb40b54ce38f52 0x26ee25889ba99cb 0x24c04a803100fd 0x1462673c0830063) (w 0x33ae2818ce9884e 0x49c092822d0115 0x2ae2116c3d109fa 0x1fa55cc5d70cc2)))) (q (q (q (w 0x2540fe803907ee 0x10541cc4ced8122 0x169c33089c899df 0x33c6275847e9393) (w 0x44a679c5bb0d19 0x1545a94cf585de 0x33de2de861096a7 0x2e7267cc7a317c5)) (q (w 0x14f40b54b9d98a6 0x2bb4342453d8086 0x2bb61b78ce48d0b 0x314e354873b06c9) (w 0x33962df81630a81 0x150267dc6370cad 0x3b43c04cfd8a46 0x2bb423f4cff81ce))) (q (q (w 0x18ec5c08a8e9a03 0x1740ce4b8184de 0x18dc2b586569a07 0x341e2ed869e9a0b) (w 0x1542203c4070819 0x3426246840d930a 0x3da5fdc51f17f5 0x26142aa405980b2)) (q (w 0x1fae3f585fa81ef 0x11da4c2c5d715c2 0x12ac32d4d0b88a6 0xec0474d0d8b06) (w 0x12b41b684769a1f 0x34062568d009a23 0x280c56a4d13852a 0xc9c4f24ad592aa))))))) (q (q (q (q (q (q (w 0x345e21185fe9a2b 0x29ba68cc2210339 0x13ac34a4d159a2a 0x347621d86109a37) (w 0x14ca68fcae70d41 0x25fc3504d218a3e 0x32ec24e4d238cc2 0x11d4274801b084e)) (q (w 0x144a65dc38f09c6 0x349e27f8d25884e 0x11a2694c43b0a31 0x122a695c4b7097a) (w 0x34be59d8d2d81be 0x1912698c351069e 0x26b2699cbfd1852 0x34d61a68351018a))) (q (q (w 0x279210dc2d50435 0x27961a4834305e6 0x19243e6898d1771 0x23f25dcc34d06a2) (w 0x255c3e54d378cc2 0xa9469dc6491a73 0x34fe13182809a7b 0x11e26a0c6610ea5)) (q (w 0x15526a1c4770082 0x14526a2c7290f46 0x313a6a3c4c9099a 0x352614c829304e6) (w 0x13346a5c4b30a29 0xd3c6964d4d8992 0x26345de4d4f86a2 0x304a6a8cd4f0ee6)))) (q (q (q (w 0x354446e4c1389be 0x354e4f582809aa3 0x355646e8d351131 0x355e3248d410f99) (w 0x2dc26acc35306a2 0x3244d74d5b8f7a 0x357e69888e09abb 0x2f7c23c8d618942)) (q (w 0x13242678bb911ba 0x10ec25385109ac7 0x23746b085149acb 0x358c44c8d619a6a) (w 0x353447c84c9099a 0x356447e44c99162 0x1a4417e89749a9b 0x191c61485309ab3))) (q (q (w 0x359e1a9834d1ac7 0x359a6b4c4410a2d 0x26346094d6b8b4e 0x35b61c4855c9827) (w 0x35be13882730225 0x122a6b8c63d188d 0x157a6b9c351069e 0x541a54d75836a)) (q (w 0x35e62168d77803e 0x35ee3b286610f79 0x30a63258c290a69 0x2cec2454d7d91ca) (w 0xd4c1a68a429677 0x35fe10281689487 0xd341a880c908d5 0x265e31e89969b03))))) (q (q (q (q (w 0x360e1a9834f17b9 0xa626bcc4371af1 0x8fc07e49e593ca 0xbbc1898a810222) (w 0x2796477885113ca 0x36160af82d50531 0xc542648d6f052d 0xd4c1a68c289adf)) (q (w 0x11ea614c8e5027e 0x15b465a4d8786da 0x23a4291863d071a 0x23843e58a031b06) (w 0x361443f8d310c92 0x22c418a8d6f1852 0x18d455986729853 0x360c47485230c7a))) (q (q (w 0x132432587cb1406 0x357c6b7c87f1162 0x57c1a580af015a 0x35f461488b102ce) (w 0x35f61a9834d027e 0x129c1c6843b006d 0x23d447088e90ae6 0x280c5fe8d2d1b06)) (q (w 0x1f343e5894d12aa 0xa6416a887f0c96 0xd441a7834b19ea 0xb542c681c49b0b) (w 0x23d443f816f04b2 0x280c5fe8d8316f2 0x192c3e687cb129a 0x265a6c4c8e5069e)))) (q (q (q (w 0x357c6c488e9094e 0x36166c280af0152 0x18cc22d8cf5052d 0xa5c1308d569b13) (w 0x23f41a9835119ea 0x355e2648c291afa 0x2b414a82d51add 0x35f46c28d891aae)) (q (w 0x357c45884c91852 0x26b446e4c299162 0xd4461480b317be 0x1a3c47e49ad869a) (w 0x2f444d82fd0612 0xd4413187530cbe 0x1f344a685310b4a 0x23941a683530c8e))) (q (q (w 0x30a64d688991162 0x32da6abcd2f11c1 0x141c6b04cb7806e 0x171c0888113003e) (w 0x23bc348868d05de 0x356a6b0cd3111c2 0x35be1a983510cbe 0x23746b784eb1ac1)) (q (w 0x30a46a682631a6a 0x13244d6889904c6 0x2f444049ad9162 0x26b64d688c69853) (w 0x151a6a6cc730aa1 0x114c6af4d6186da 0x35f65dc88dc9adf 0x350c3158cf50d21)))))) (q (q (q (q (q (w 0x33d61a584af09d6 0x1ef26c2c57711d1 0x36261a983510cbe 0x11aa6c5c2d71591) (w 0xd440628d890eca 0x362646e8263069a 0x9746c6c42f0a31 0x239447085bb0952)) (q (w 0xa0c43f81471a9e 0xd14361895505b6 0x140c3b787650686 0xd341a880c908da) (w 0x1e6a6c7c26309a6 0x33d446e4d918d86 0x22641fa80151b1e 0xbcc6c586910d1e))) (q (q (w 0x78417b82ef05f2 0x231c089810f03b6 0x132445888ef0696 0x126a17bc9ad11f2) (w 0x209a17cc499082a 0x88c5004cf5820e 0x23bc42883430692 0x353c54587729403)) (q (w 0xd3405e84eb11ba 0x12ac17c4a8b89a6 0x226454588e10c72 0x7c67a8a0105ae) (w 0x23bc348868f07ea 0x280646380a9015e 0x2a2e3de87170501 0x362267ac2d70525)))) (q (q (q (w 0x2e0c6c44d8b895e 0x33d667a88991b16 0x33d24cfc4a9133d 0x28c05688c7015e) (w 0x33d63a98724815b 0x1952056c0ad1401 0x36262bb8a018c6e 0x1dca6c5c4af1705)) (q (w 0x362c46e8d4f173e 0x267a6c7c0bd069a 0x22646c788e10c72 0xbbc46383150222) (w 0x2bc05480ad05fa 0x132445882f70146 0x2262056c9ad11f2 0x35e2088c75304c6))) (q (q (w 0x2b9c2a842f791de 0x35e618f8346933f 0x4426c7c2630ea5 0xd443cf88c705ae) (w 0x231a088c66106a6 0x365643f8d9385b6 0x231a088c1111b06 0x2264059887f13ca)) (q (w 0x1e8c131846b1b06 0x1dcc3ba8753131a 0x12bc47088dd090e 0x1624088865d0952) (w 0xd4c1a68351069e 0x1952088c4f30cc2 0x18dc2b889e58966 0x2b6a088c11111d2))))) (q (q (q (q (w 0x34b43b98d97931a 0x12a425788e111ba 0x19526ccc351069e 0x14622b8c6370ae2) (w 0x366e17b81111b32 0x35ca6cccd9911f9 0x23a406f85d7081a 0x19644e8863711c2)) (q (w 0x10366cc8353069e 0x2ff4474856b1401 0x1ef43cf87911b06 0x21fc44c82630ea6) (w 0xd4c1a882db05ae 0x15ae46388fd0cc2 0x366c47a8d99081a 0x23e405688fd0992))) (q (q (w 0x123a056c8b1135a 0x12cc2b5440d81be 0xd441a7840c8993 0x26b62808826881b) (w 0x1ddc2068a0191c2 0xd4c1a882630ec2 0x360a206c4f30cc2 0x35ce43f8bfd140a)) (q (w 0x366624a805f0931 0x146421b842d0035 0x15ac47a4d9b91de 0x366422c89d11b36) (w 0x27422b5c4a90c72 0x13ec08888f50992 0x22c405688fd0ad6 0x1326280810e8223)))) (q (q (q (w 0x16242c78d7311e9 0x18e44d68d988ad7 0x35ce05684a508a6 0x1a3a6cdc3f10b9d) (w 0x18ac22c811305de 0x12a42988d990b4a 0x5c1a9834d11ca 0x25344d685830c72)) (q (w 0xbbe43f8d830f3e 0xd3c67c876b1779 0x162c47a858511ca 0x23742bb88e905de) (w 0x2b445881111ae6 0x18e425486548223 0x114c2528d9885df 0x18e432a49ad8c72))) (q (q (w 0x44608882ee977b 0x17ea67cc5bb0a81 0x23824a7c531129e 0x35ce2578d519aa2) (w 0x44645881111b12 0x36761a9834f1631 0x1894348828b1705 0x13ac32a865d0c42)) (q (w 0x108c27985109b3f 0x368e06f82a69b43 0x3696007801701a1 0x33c431285390ca9) (w 0x103428c496592ca 0x2c6447a440d8876 0x98c30f87a3081a 0x19841a98351069e))))))))) (q (q (q (q (q (q (q (q (w 0xb5c5988804881b 0x2144463840d1132 0x351c00d440d91de 0x103447e8ceb163e) (w 0x23a4259882711de 0x44645880ad0222 0x14fa206c5830ad5 0x128c277456b86da)) (q (w 0x185c69e461f88a6 0xd441318d5a9633 0xc241404d5b86a6 0x36a60688d869b4f) (w 0x18d26d5c0d108f5 0x13342644dad84c2 0x13365ac86948993 0x369a5acc5011369))) (q (q (w 0x351c0874da784c6 0x357a6d7c0ad002e 0x23e46d78121136a 0x36be45880ad0222) (w 0x26d24ffc9ff1abd 0x43c69888e10992 0x23e400b8daf13fe 0x2b645880ad0222)) (q (w 0x348a087c4310a25 0x12b46a841118bae 0x129c6af44c9894e 0x22c426480ac936b) (w 0x13264da88b0815b 0x146a17bc01b05ed 0xdb423f49b58876 0x26d626489b493ff)))) (q (q (q (w 0x23a443f8c731b05 0x357e00d8d769aa3 0xbda6bbc5bb1931 0xfac17bc42d11de) (w 0x23845958d5e9b5f 0x36bc28c84f3090e 0x255466684e309d2 0x191c3e687cb131a)) (q (w 0x13241a888ef069e 0x357a4dac9b509a6 0x161c6a84ccd91de 0x82c2e84d518ada) (w 0x357e27284d08417 0x150a6d7c4571b0d 0x32ec23b4db18a46 0xd3c5ef8d5708a6))) (q (q (w 0x28c265dc35111de 0x33c4274862f1aa2 0xdb465d847f1b0e 0x22c44778bb911ba) (w 0x144a5dcc9b50992 0x35ac47e4d518a06 0x239447a8d6f1706 0x283627d8a0c9aaf)) (q (w 0x13fc6478be311d1 0x1f2c5018a0d0036 0x35ac32388e111fa 0xd9c23a84731a62) (w 0xd3c6ab8bdf1976 0x132445880ad11de 0x26d447a8bb911ca 0x354c23544739afa))))) (q (q (q (q (w 0x26d62398d548993 0x98c3308d5911f9 0x356c3eb86c30cbe 0x22c423988990c92) (w 0x28342758d36941b 0x226445889b51ab6 0x36641ab447388e6 0x11dc315868c936b)) (q (w 0x2ee61f483ed141b 0x1d944aa8d4f1401 0x13a446e80bf08da 0xd341a8851b09a6) (w 0x2f7e0aa81b29403 0x28064588a010a31 0x175c2ac81771b29 0xd4c1a7863711d2))) (q (q (w 0xd4433087530f3e 0x23e22acc26306a6 0x209a65dc4731b26 0x140c4134d3789fa) (w 0x280428c8d37199a 0x355610485d09403 0x22c432a840d1b09 0x103633a847311f2)) (q (w 0x355e666842f1009 0x23746c18c130f3d 0x18dc26888e909c6 0x2b445886210c4a) (w 0x355c206847311f2 0x13946ab440d9402 0x103447e8a010a2a 0x104469b8ccc881b)))) (q (q (q (w 0x1036500840d1827 0x19642068cbb10fd 0x23f265dc47311f2 0x33342ac84d109ca) (w 0x26dc21389891132 0x21fc50080ad1162 0x32ec3128621081a 0x1afa2acc47311f2)) (q (w 0x237444c89b78cc2 0x139427182d911fa 0xbdc2c584d10cba 0x2804056855911ea) (w 0x1894310840d10fe 0x304c23988f91976 0x10e440240ad9402 0x35ca056ca01015a))) (q (q (w 0x11cc47c80ad0952 0xb5c32b40ad9162 0x10361b683ae85ef 0x342a239c5e90c11) (w 0x116424c455986da 0x22c61848a20900b 0x14fa500c2250be5 0x18bc609c5431afe)) (q (w 0x333621d83b89977 0x145a685c18d0391 0xb1a69bc4f30846 0x18cc1604d578c82) (w 0x356e27584769ab3 0x5a26b5c18d0585 0xb2c1494d6f8406 0xb2c0af8a3a9ae7)))))) (q (q (q (q (q (w 0x360e6ce88f49aff 0xec26bec4ad1af9 0x37c4574d8580ea 0x36564b182a69b27) (w 0x6c00a801f0f0d 0xe5c6614db39212 0x330e31e84970932 0xa426dac2250be1)) (q (w 0x26fa6dbc15f04e2 0x18fc15f49bf847e 0x2cee2228b3a9b73 0xee420b80570731) (w 0x11d41bd4dbb875e 0x12dc1e24dbd8082 0x18f462d4dbf87ce 0x1e4e31f879298b7))) (q (q (w 0x37061908323139d 0x5a26e1c4af0ca9 0x14fc1008dc58086 0x1a3431485411b8f) (w 0x213a6e4c5bb139a 0x169c6b14dcb8a46 0x10ae2158b7c9b9b 0x44a556c0a11559)) (q (w 0x10c400d42f385e6 0x258c1524b7d884e 0x25544ab80df1b9f 0x82417681e89ba3) (w 0x32aa6e9c6910d1a 0x70a655c937002a 0xa026eac03f0066 0x9340e347d98fb2)))) (q (q (q (w 0x1512126c07302b2 0x15bc6e545cb8b96 0x269627489a49b97 0x1b940718be902a5) (w 0x2fa638387030d6a 0x255415380510915 0x38c3eb87cb0e5a 0x37661fe83849baf)) (q (w 0x21b26edc4430ea5 0x37760988afd1722 0x377e14980a10ec5 0xcac4244de1950a) (w 0x3796196881a9bc7 0x307c4244de79092 0x2a1418a88489bd3 0x2e046f480a10ec6))) (q (q (w 0x37a61668de7151e 0x21726f5c0ed1035 0x37a443a82cd1bba 0x2a040c9886105fa) (w 0x206a6eec12d10ce 0x37740b3876301ce 0x29e653c884900ba 0x4cc2228d7b15c5)) (q (w 0x3c440d4d7b826a 0x33c42a8d7b10b2 0x29e405980a10ec6 0x378402e8de910ea) (w 0x29e6166826f00ba 0x9bc53c8de5057d 0x29e642482cd0c76 0x21226bdcdeb0ec5))))) (q (q (q (q (w 0x2d9c433812d1502 0x377653c82cd0c76 0x29e45478d150691 0xb3442488671bba) (w 0x2a3e2d3853294f3 0x15b44368b5110c1 0x345609a81310afe 0x34526eec4d31441)) (q (w 0x2b9268ac7cb1406 0x6bc1be806506ba 0x15cc41e88610aaa 0x14d42d3886d0b1a) (w 0x216468a885d17ee 0x25343a98a03088a 0x1f5c3e687cb0dfa 0x4bc09981310c8a))) (q (q (w 0x2b963308871026a 0x177c382844b0705 0x1ce443085530aaa 0xd8c436873b0ae6) (w 0x2fdc29a85b10b4e 0x25343a98a0310ba 0x4c43e687cb1a2a 0x4bc00580050266)) (q (w 0x1984432884d026a 0x29e457288710c8a 0x2e06788e6800b 0x377a39cc4a31961) (w 0x28243fc484d9592 0xb24432c867025a 0x16424800510ea 0x154a572c64d10e1)))) (q (q (q (w 0xb12638c64718e2 0x722658c2cb1bce 0x34566bd815d0066 0x2841658005056e) (w 0x21245408ac89af7 0xafc02e81850ec6 0x4b465880a11af6 0x32c6165826f10ce)) (q (w 0x1405082bb1a29 0x1fe215dccb10596 0x21b412c860b087e 0x154c2d285d50bae) (w 0x1f2c4a68a0317ee 0x4d409886450f9a 0x29e4438815f0c17 0x32c431f8861000a))) (q (q (w 0x2a0419589f09963 0x219c0968cb10522 0x212415d82cb04de 0x4b454082928577) (w 0xaec165826f10ce 0x182c4304cb19092 0x32c419581851b72 0xb2c15d8d7f1092)) (q (w 0x1453c887104de 0x134c576847c8577 0x21d459e88551442 0xbf415d8849183e) (w 0x2c42305ca7910e2 0x376c3054aed8326 0x212460f88750cc2 0x75c0998293052a))))))) (q (q (q (q (q (q (w 0x192c09a87cd04de 0x206a305ca7910e2 0x2c46137863f1672 0xe4019808f0ff1) (w 0x8a411081910ec6 0x2841378de3057e 0x16201cc60b16ce 0x17543fc8233166a)) (q (w 0x280c5d98553046a 0x19343eb87cb0dfa 0x4d409882b90142 0x20f458888610c16) (w 0x21c401c86410576 0x378c15e405994f2 0x10fc436405980b2 0xdf42eb87f90766))) (q (q (w 0x15542a9806506ba 0x263450181af08d6 0x1f5c3e687cb0dfa 0x4bc09884450c96) (w 0x3343b1408f826a 0x6440478855019e 0xe4320885900b2 0x182c0598b1110c2)) (q (w 0x20f40028a7910e2 0xb2442440398576 0x268424440398072 0xdb429a885c80b3) (w 0x215425683b906ba 0x23e09a812f088a 0x23c4328d4110e9 0x253409a8133087a)))) (q (q (q (w 0x1f3400288490592 0x1bf40d787f900ca 0x4bc098864d0fae 0x29e443882bb107a) (w 0x2fcc079884c811f 0x2f440b181e9064e 0x4b442482c91502 0x190401c826f10ce)) (q (w 0x10f425383b88073 0xe442e853506ba 0x1943fc808f10b2 0x1f3437e894d035e) (w 0x4bc098864d0fae 0x1453c8871026a 0x154a002c2bb107a 0x34e415340398f46))) (q (q (w 0x4cc098808f8c96 0xe342aa88608467 0x129c280849706fa 0x37c50188591036) (w 0x192c11987cb01aa 0x1442281350262 0x8ce259865c800b 0x2a4215cca450911)) (q (w 0x128c6c342bb82c6 0x107c2f8443f88a6 0x311a305c12b0462 0x1c9c35047638a46) (w 0x268616b8848909b 0x2b82522c0b314c9 0x2cc440d4a6589e6 0x2124433812d0ff2))))) (q (q (q (q (w 0x4c46d1412d9342 0x4c45a847f98266 0x115c5bf481b826a 0xb541868db690cf) (w 0x4b400288709343 0x141848840800b 0x2104097813304fe 0xa0a096c9e7000a)) (q (w 0x279c0978a79817a 0x2c4609980051082 0x21745fb85a710d9 0x210259ac5850b16) (w 0x4bc099800514f2 0x2d460ac81cc9673 0x1f3442482d115c9 0x368c4224ae5825a))) (q (q (w 0x1c94099813115ca 0x4b44d34ae5825a 0x311e1f6853e96ff 0x18dc40dc81b10c1) (w 0x21c45728b909963 0x32c454f4d1596fe 0x21c4572812d0f3e 0x3454436885516fe)) (q (w 0x2b942bb881a95cb 0x4b43cf8d1510da 0x1b02096cb7f10e2 0x4b400288410266) (w 0x18ec169865a825b 0x29d44c387f89037 0x261e0028841025e 0x2702572c2fd13f1)))) (q (q (q (w 0x2104099812f0192 0x4cc4e04b7f800a 0x4ce0028841025e 0x21d24e0cb7f10e1) (w 0x2704168812d10ca 0x4b44c38844825b 0x2a64420412d9092 0x2c443924865800a)) (q (w 0x2b0a3fcc8450ff2 0x265437b49878166 0x21241688ae8932b 0x1fe431d812d10aa) (w 0x1046208851a825b 0x2104099c0bd0265 0x4b60968871000a 0x1fe621d84ad0a35))) (q (q (w 0x19724e0c63f15d9 0x2a6609688590952 0x195409684ab10b1 0x2b0e09688590c72) (w 0x17dc5d64aed8b12 0x211442e88611a42 0x297416885830aee 0x129431c812f0cb2)) (q (w 0x21b4424812d10b2 0x1c5c5018bb315da 0x2ce438e87970df6 0x2b4416d8848908b) (w 0x211441e812d10b2 0x21d41ae8d5a95a3 0x1e7c4a68b350a6a 0x217443085d70aa6)))))) (q (q (q (q (q (w 0x20f456885850af2 0x4d40978131108a 0x12942298aed10da 0x2a62096c12d10b2) (w 0x211642482db0b1e 0x2fdc43085f70aa5 0x4c40d685830aee 0x2bb44368135025e)) (q (w 0x1e5c37d87171406 0x2b0c422883d0e3a 0x4b44328854825f 0x104c2f9412d825e) (w 0x2902097c6090c22 0x110459441319a76 0x20f621b8610826b 0x13b426648458b82))) (q (q (w 0x1b0c17e827e899b 0x215622085189093 0x1c5a42ccae715c1 0x4cc43846c58d8a) (w 0x160028841025a 0x1c52096c3530a41 0xd4c3a6413386a6 0xd4e1a987428a43)) (q (w 0x36f2105c3f90415 0xb345c0471587de 0x1d362538b588e87 0x1f822acc4a30ab1) (w 0xb2c47547e1895a 0x21761f58bb89083 0x36fa430c4a71a4d 0x12b43e848658b2a)))) (q (q (q (w 0x219e00e88668fa3 0x2d8235dc4db0d75 0x16545e0486d8592 0x21d61ef8c8490e3) (w 0x329a475c85f1951 0x18844ed4a9990de 0x2b0e0f68c5093b7 0x1592568ca871a25)) (q (w 0x367a2b0c5610c46 0x15f46e44565895e 0x224403c881695cf 0x2c460a389c295db) (w 0x190424d8a1d11e1 0x55c61b48f195e6 0x2ce600f8c9a966b 0x1f325accbf9115d))) (q (q (w 0x28ba5b0c64b173e 0x844172809b184a 0xa9c0d6828304fe 0x1cb437e86c31482) (w 0x28be002817704c6 0x28bc0d681ef04fd 0x5dc13186fd0d86 0x8744e281ac945f)) (q (w 0x27165d68177184e 0xb4612809b0d69 0x255c1418535054e 0x1bdc37a89e7129a) (w 0x147c14d80ad04c6 0x2dfe0028177028e 0x98c361899b145d 0x1d5a4cdc29b015a))))) (q (q (q (q (w 0x1ad41b186630892 0xa41f285f7183a 0x1e6c29a853311be 0x6bc0d6804b1336) (w 0x1acc39f87a916fe 0x323414d80ad0e0e 0x271428f81770aaa 0x2eb42cb814704c6)) (q (w 0x113c3ab48df800a 0x2e543ab444f8cd6 0x305c39e866506c6 0x28be00283e50ea2) (w 0x1d5c35484471685 0x237c517866b089e 0x14cc1f285f703e2 0x2b44cd879b0a6a))) (q (q (w 0x2eb42cb8c8d0536 0x15540d7804b035a 0x113e002851f02ee 0xa0a335c5210f79) (w 0x19c0d74757829e 0x14629499b82f2 0x18ec1698656945f 0x27ae4f582849703)) (q (w 0x1a3c26982fd08d2 0x37c3b84bb38d1a 0x2f0629286349773 0x36525fbc3f10d29) (w 0x159260bc95712aa 0x10f428d45658b12 0x11a440184d3183b 0x111405f8773131a)))) (q (q (q (w 0x25242798d28984f 0x22bc06f84b3184e 0x15944658589157a 0x159417788cc8acb) (w 0x36424545658b12 0x364429a4c27889a 0x10ec28b4c518506 0x1ad42ee870698a7)) (q (w 0x185c13382650d3e 0x142d5852f0506 0x1a7c35c8bc2990b 0x1430a844b089a) (w 0xb9417382a29787 0x28fe51f85529937 0x412108c2130422 0x8946634ca781be))) (q (q (w 0x315e4918c569953 0x32c62e183190d29 0x331e21d84ad0a21 0x1222689c04902fd) (w 0xdfc5164d1581b2 0x144a4848701b2 0x32be0678cae945b 0x349e070826b054d)) (q (w 0x263426d8a6b08cd 0x7b40aa4d3992b2 0x191c60b87ca82ab 0x28e45964d4181be) (w 0x1a146904a398b4e 0x5400f80208d0b 0x14526bdc8130036 0xb3c15e44118822)))))))) (q (q (q (q (q (q (q (w 0x8642ff4d91865a 0x18546834d9f841e 0x368e2508d5a9a0f 0x1b0c6dbc94d0f8d) (w 0x36f632587d70f9a 0x7c44384dbf818a 0x1c4a6e4c5fb0bfe 0x9bc6b94713897a)) (q (w 0x14c02b84969ae7 0x14040748cc29bb7 0x273a008c01d0022 0x14d429983e50b56) (w 0xe345784ddf800a 0xdbc6c24de18c7a 0x199c27a869e9b0b 0x2c6658c86a09bc7))) (q (q (w 0x273a6f2c74b0709 0x379e00284f509ee 0x524a8c26512a1 0x1e726f4c439085e) (w 0x14585479d800a 0x1f6e00287da9617 0x2efa5d0c0051741 0x143544bbf800a)) (q (w 0x36002800c8d53 0x2e52356c0050d59 0x1435c4b95800a 0x1abe00286ae8d73) (w 0x1c1a35ac0050d69 0x143844707800a 0x1c0e00287028e13 0x1b3a359c0050d65)))) (q (q (q (w 0x140ea46cf800a 0x30b60028c2c83ab 0x1bfa4e7c005139d 0x1411e46ff800a) (w 0x2ea60028ba8847b 0x3702669c00519a5 0x143ec4dc1800a 0x160028be88fb3)) (q (w 0x2fa635a86f10301 0x206a3b1c56d0ec5 0x15bc2af481b8b1e 0x22126f5c523031a) (w 0x7a26f6c911028e 0x18b433782c3030a 0x1aa43634def8c42 0x1ad437346c780d6))) (q (q (w 0x1bb40bf4df182a6 0x13dc3524df38e06 0x37de35c83c49beb 0x280c153861b0aa5) (w 0x1f2c6fdc72d1bf3 0x21345204dfd8fae 0x37fe0bd85e10646 0x116c32080eb0931)) (q (w 0x380e2dd86109c03 0xa0a5fbc3ef17ed 0x381e1318e05828e 0x37c2704c62d0d19) (w 0x37c613f82810056 0x7fe10481ff0689 0x273c69182191481 0xc0426d84d51b82))))) (q (q (q (q (w 0xffc2fd4e0b860e 0x25ac2ed869f1c1b 0x383e3e987b90f96 0x2aa2708c2cb14dd) (w 0x25644f384df0192 0x35ae31f8d6a9553 0xdbc23f80330761 0x3856165800a9c27)) (q (w 0x1a840d686f90fe1 0x1be633085d702ee 0x385e09f85830a81 0x1674682892d0df2) (w 0x37c15246f98b42 0x20d270cc2631a0b 0x387645f8e1b865a 0xc7c3b7872d1c32))) (q (q (w 0x388625986589c3f 0x245a589c33b1625 0x167c2bd8d7113fa 0x299a711c93b0b42) (w 0x1f5c3e686c3131a 0x22340a3864514cf 0x24fa711c93b1c46 0x134c34a851518ca)) (q (w 0x24ec18f859d1c46 0x388e19c80c91626 0x16742cf843b0c0d 0x35c470f89169c4b) (w 0x389e2cf85a10ada 0x389c235835d0a7d 0x3246b88917088a 0x16842ce859f0ada)))) (q (q (q (w 0x1a3a711ce231246 0x35ea713c59d0b46 0x38a61eb83d3079a 0x15aa6f5c63f1bd5) (w 0x15ae2d0859d0ada 0x38ae409825b126d 0x191c3eb872d1c31 0x386e18f8e1b117e)) (q (w 0x78c13c8011066d 0x319424c4e2d83ce 0x18d471682b51c5f 0x386c63f863d08a6) (w 0xf5c1e983cd0b46 0x24ec13d831f0b42 0x2424713893f1626 0x158215ac3391c46))) (q (q (w 0x150429f81b5073a 0x6d62d0859d0b3e 0x4fc0a385471245 0x15740b7839d035a) (w 0x16842ce859f0abe 0x18fc70c88be9c37 0x1f5c39686fd1c36 0x167c6b889170c96)) (q (w 0x1cea711c31f0b42 0x119461982190d66 0x14dc30085fd0052 0x1ee452481b30f8e) (w 0x1bf4361894d15ea 0xc043eb87cd0fa6 0x169c3fd864d060e 0x1a3c49f4c33828e)))))) (q (q (q (q (q (w 0x15cc62b89371866 0x168c4468e230ada 0x164c1eb83d3079a 0x145a619c93b0b3a) (w 0x22fc269832d0a12 0x31470c842313fa 0x1cb43dc89090c02 0x19143eb87d3095a)) (q (w 0x245c713893f0b4e 0x6d449b8d7118ae 0x8d461982590af6 0xf5c1e983cd0b3e) (w 0xad419c831f0b42 0x23ca0dacb131276 0x95c6bd42b58c7e 0x30ce12d8d7a91e7))) (q (q (w 0x388e1eb83d3079a 0x24da716c1470365 0x341445f4c339866 0x34161488a6f04c2) (w 0x16842cf81bd1ae9 0x157c030855c9aeb 0x313c6ba853d1c63 0x189c319827308f6)) (q (w 0x167c0ee82990526 0x167c718453d8b42 0x34ec1514d758b42 0x3412718c31f02de) (w 0x34161cb89171a76 0xa1c6828e310acd 0x16842cf862704c2 0x95c0b54287863e)))) (q (q (q (w 0xa1c148856b1026 0x1cdc589893b03ba 0x12b429e80cd019e 0x6d4453833b0672) (w 0x65c5838566850f 0x22fc137863f160f 0x33c0668737050e 0x16842cf84ad0a7a)) (q (w 0x6d445383390676 0x16842cf8b06850f 0x245c2228d2e8a7b 0x2c1e484837d072e) (w 0x1bf40d6813f0521 0x6dc446864b0fae 0x8d4583856702de 0x22fc6ba85a10b3e))) (q (q (w 0x14f6453893b0a7a 0xa4c31a80a70e6d 0x2c1e2d085a31592 0x2c1a3b3c0b30ecd) (w 0xcec19c82870a7a 0x14f658981b5114e 0x2c1e3a887470709 0xa4c48b8767127d)) (q (w 0x168c29e863d0d1e 0x24ec19c833b0b3a 0x24240da88a71626 0xe942b34287850e) (w 0xa8c0b7853d8abe 0x167c32587d70e5a 0x984313831f0b42 0x9bc45f8b131276))))) (q (q (q (q (w 0x1d9e0da88a7050e 0x1cb415280d51c5d 0x1d9c18f864b0fae 0x22fc31982610c4e) (w 0xce4347893f04de 0x229c143859d0b46 0x1d9e589893b036a 0x1d9c48b80df1a79)) (q (w 0xa1c130826f117e 0x2c4c49d81b5114e 0x189c56441b5863e 0x1f344c68a52850f) (w 0x29023b3c64b088a 0x175c7154b1382ee 0x6d4496831f1a46 0x341619c8e27127e))) (q (q (w 0x25ac4afc66112bd 0x27262eb89c89a5f 0x6d4496831f046a 0xf341e983d71866) (w 0x34f619c8e27127e 0x19842eb884d1c31 0x26cc31c88a7122e 0x24dc2a08657117e)) (q (w 0x78c12c85851702 0xc7c2d0859d03ce 0x24fc0da892d0676 0x34f449183391c4e) (w 0x6b20dacd051276 0x21362d0859d1c2e 0x389c49f831f0df1 0xea429f46f99c3a)))) (q (q (q (w 0x24dc2be86070cba 0x248c0da888d0df2 0xce4682893b1a7a 0x16742cf82350676) (w 0x31408241b58b42 0x5dc15f88be8753 0x306421246f982de 0x378c27b83e11833)) (q (w 0x175c58d80590bfe 0x412682c8ef0b26 0x18e46864d3d8dba 0x186c37c85529a1b) (w 0x280c320828104c2 0x1f2c63f88bf0d86 0x191c4fe889b0fae 0x229c26980c90bae))) (q (q (w 0xf342d183150d1a 0xbf42ce83d707a6 0xbf42698a249c2f 0x1a7a70ec93f0686) (w 0x175c33085ff1a6e 0x25644b587b91c3a 0x192c3e687cb0fa6 0x24241a18e17127e)) (q (w 0xb451b4d379276 0x11144fe8de308ce 0x385e2eb88ef0b26 0x385c70ec4a718fd) (w 0xffc28c851709a6 0x1a7c2d6842309e6 0x175c3308b1b0bfe 0x26341eb83d3079a))))))) (q (q (q (q (q (q (w 0x1ee43e5896b0f9a 0x242449b864b0fa6 0xcf4713893f1276 0x24dc0da82351a6e) (w 0x151269bc88d1c46 0x16842ce8e1786da 0x168c275868c9c5f 0x12b428c4e318b3a)) (q (w 0x1a7c2ff84f30846 0x1f2c3e9896b0f72 0x198449d89370c8e 0x34dc2eb8e31127e) (w 0x34de7118937046a 0x1a7a719c5af139d 0x25ac153855718d2 0x213437a89571406))) (q (q (w 0x22fc453817704c6 0x274425482d105ae 0x1c8c4264e358bae 0x37c0bb8263054e) (w 0xb4416b88bf114e 0x21362c182328e47 0x198471a89170e46 0x24dc69b888d046a)) (q (w 0x31fa391c9231c46 0xcf44264e2393a2 0x34dc391893f1c4e 0x5dc6a047239246) (w 0x38d60ce82be9a6f 0x2f8a71bc1770361 0x24dc2c883b706fa 0x194409825b087a)))) (q (q (q (w 0x38e639185270a92 0x1be6320826f0df1 0x229c37c8e37117d 0x1be60d981b1028e) (w 0x190c2538c731c71 0x38e432786f89c73 0x31fc44681b5046a 0x1c8c1e683d307ae)) (q (w 0x51c16488a68c9f 0x1bf471b81b3117e 0x8d471c86470fae 0xf5c63f8723111a) (w 0x193e32783cd07a6 0x27140fb83010e0d 0x280c13f853316fe 0x1bdc37a89e7129a))) (q (q (w 0x98c49f8147035a 0x22fc71388a702ee 0x8d4168833d05ae 0x2234391851f0b26) (w 0xc840fb88de8df3 0x279c1318b1304fe 0x14cc37a8a0312ae 0x147c0a386f7129a)) (q (w 0xafc68182c0938b 0x2dfe07888349627 0xf341e983d71c45 0x193e327893b0df2) (w 0x18ec3a1826f1c69 0x24fc57c8e268e87 0x2c546194e2383c6 0x1d0c45f81771c46))))) (q (q (q (q (w 0xf4c1e681e3046a 0x22342a481b507ae 0x169c71547438e46 0x242271ac7231856) (w 0x2cc56c8e39895a 0xafa71dc13f052a 0x340e1378bf31a06 0x4fc71d8c37127d)) (q (w 0xa1c0b54e3b84de 0x38d449f8af9186e 0x78c0ee8d031c76 0x193c2938549036a) (w 0x1c8c32587cd131a 0xaa271dc7431276 0x37c6444e3d8d3a 0x38ec45f81771a6e))) (q (q (w 0x1f5c3e5872d1406 0x24ec327888d0c96 0x30ca644c7230e86 0xf5c1e983cd1756) (w 0x31cc44688bf0e46 0x2422619c7431276 0x288426984df1a86 0x78c14382fd15f2)) (q (w 0x1fe448442878c4a 0x2cb426984df126e 0x24fc17e86611442 0xa1c0b58c370522) (w 0x340c32587cd12b2 0x24ec6448c3304de 0x6d40f181dd0e86 0xa1e39185270a92)))) (q (q (q (w 0x204c12d8d05126d 0xaf406a864f046a 0x25ac3dc81ad02de 0x1f2c3e986fd12aa) (w 0x6d411a864b0fae 0x229c4468723028e 0x18ec710464f850e 0x6b2327c64f1276)) (q (w 0x22fc0bb8743938a 0xa1c45381470c9e 0xa1e4468723046a 0x51c71a8e27127d) (w 0x1be449d833d111a 0x38aa327c723050e 0x22fc49f8177162a 0x193c45382c91c4e))) (q (q (w 0x22343918287067a 0xf4c1e688f3046a 0x3624496428787ae 0x108c28d464f850e) (w 0x1c8e16886588df3 0x1462327c4b30c9d 0x13cc152869d1a2e 0x1ee4696848d0c3a)) (q (w 0x1f2c3e9872d12aa 0x30ce06f86490fae 0x66412b808b01f5 0x3ee0da83d303c6) (w 0x322602d805d0255 0x3ee279883501f6 0x1cb44aa816f1b2a 0xdf43eb87cb0ac2)))))) (q (q (q (q (q (w 0x22fc06f8c330c92 0x16846b88917046a 0x167c0da8287125a 0x193c49d8e25126e) (w 0x315c6e6893e9a07 0xee42b584eb06ba 0x186422280651212 0x1bf44aa84870362)) (q (w 0x14643eb87cb09e6 0x97421e86490a36 0x5bc0c6837d111a 0x340c31f855f0aba) (w 0x77411a8e25126e 0x16846b8891703c6 0x24ec143892d0b3e 0xf341e983d70c9e))) (q (q (w 0x34161be85609a07 0x305a68bc0df182d 0x37c32587cb01f6 0x18fc31e88bf122e) (w 0x3ee2b0855d02de 0x34de06f8b3b1c71 0x2cec45380d517e5 0x12b444689091c36)) (q (w 0x22fc31f855f031a 0x19143eb86fd1a6e 0x8d41be8d71122e 0x24b42cf81b50b42) (w 0x3ec327893b050e 0xa1c49685a11a06 0x193c49d859f036a 0x20d42798c8881f7)))) (q (q (q (w 0x5bc0db8c170332 0x22fc06f81b503c6 0xf340408d7a9677 0x37da644c3d707a6) (w 0x17fc033806907c2 0x223449b81b10bfa 0x3224045825704b6 0x8d469382a90d3a)) (q (w 0x23bc2c983d303c6 0x1ee43eb86fd0e5a 0x193c49d864b0fa6 0x20d427a84f701be) (w 0x242405f8c2c9913 0x1a42b684ad18ae 0x164c1eb83d3079a 0x340e3e6898d125a))) (q (q (w 0x189c14b833d0529 0x2d419080049a6f 0x98c70c81470282 0x2cc0158d37114e) (w 0x340c0d98ca7027e 0x145c0ba817109a6 0x8d412b808d111a 0x1b7439688ef0b26)) (q (w 0xa1c32587d70dfa 0x44a002c64f1276 0x3224002808b002e 0x13dc41a81270256) (w 0xf5c0f381e309e6 0x22e07d81b507a6 0x1f2c4aa89491c71 0x37c327893b0c96))))) (q (q (q (q (w 0x4a40548112811b 0x13cc0f380051913 0x23441a808b09ee 0x6d41eb80fb117e) (w 0x15ec2b9825c800b 0x17f435c88648117 0x1a7403380271a06 0x349c15481b1035a)) (q (w 0x96c002888d126e 0x23427b8e2904ae 0x8d406f8b3b0ace 0x1cb43e588ef0b42) (w 0x1f4c3dc87d70dfa 0xa1c49688bf0c96 0x193c49d80fb0b3e 0xf341e983d71c3a))) (q (q (w 0x23635c8de4800b 0x1607d83a50009 0x134c2758a4d127d 0x2cee2808834836b) (w 0x341c0da8bbf1bbd 0x242430c844b089a 0x122402881710642 0x30cc6a08dd1167e)) (q (w 0x13cc59d891701be 0x315c21e85190a36 0x15b4045888d126e 0x77411a857b0ae6) (w 0xf5c1e983cd03c6 0x25644a688ef0b26 0x1f2c4b589550f9a 0x24ec143892d0c96)))) (q (q (q (w 0x1407d88bf0c9e 0x24fc17e8c00800b 0x229c61b82c914de 0x315c0d68a49027e) (w 0x25642b9856d126e 0x192c3eb87cd0dfa 0x8d40b781b7111a 0x24b41eb83d3079a)) (q (w 0x22e327893b050e 0x2f0c48485a90369 0x123424380dd088a 0x146428d8c5909e6) (w 0xe941d1891718ae 0xf4c1e6838d0ada 0xdf4477859307ae 0x25ac4aa87cd12b2))) (q (q (w 0x8d449b864b0f96 0x18fc2d0808b0ace 0x24ec2cf8287125a 0x24b42b9888d0c9e) (w 0x23cc00280fb050e 0x2f341e683d307ae 0x16327893b0c96 0x22e2a08dc50a7d)) (q (w 0x3ee2d0859d03ba 0x12220dac44d0ea5 0x2c3457c41b781c2 0x11a4484428785fa) (w 0x1040518356874b 0x16842cf82b4879b 0xf4e5ea8d2c856b 0x25543eb872d01be)))))))))) (q (q (q (q (w 0x114c6d143d78f96 0x13ac2298d428c9f 0x1600288d491e7 0x14ca586c02b02a1) (w 0x1d0a59dc1f303ee 0x2e823a1c177028e 0x1d2a5dfc26504ce 0x2c3a5e1c3830d72)) (q (w 0x1c0a071c38101c6 0x2f360a88b0f8dca 0x2f5633184d50cf5 0x1ec2619c6270521) (w 0x12b446447b18e12 0x34de16888d49a07 0x18dc2af8d750331 0x280c5d5892d1a83))) (q (q (w 0x2f40a382850e2e 0x229c07d888d1246 0x16840f18e2305b6 0x167c0028609126e) (w 0xbf469b88bf0b3a 0x35d646a893f1c4e 0x51c6908a0511bd 0x78c2cf8d4091bf)) (q (w 0xc0446f4a058b42 0x237e2d387fb060e 0x281449680fb1246 0xb5c16d88a7111a) (w 0x24dc6ba88d5117e 0x16742cf80050c12 0x195a07dc2331a6e 0x1ad437842338c76)))) (q (q (w 0xd1c70f8968940b 0x12bc2548909122e 0x134c0028659017a 0x229c2d1859d0d1a) (w 0x25a269bce27062a 0x324140871f13e6 0xbf426984eb1212 0x245c2d1859d0d1a)) (w 0x18ec45f82630c72 0x389c18a88a71a6e 0x1a6f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1925297),(5,7859141737249454235781),(6,1805979735667294212),(8,1040450275608092819),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,80274013601924),(24,7674764365755724210318),(27,1044953874766020741),(28,1914090321685004326),(44,14094852763866106617878),(69,71335183677961894102401192),(70,30830486412040401280090116),(71,544965794837348374),(79,129660319644891343849947155),(86,1491011),(88,7748447747163028619411),(113,108211478892374322535776263),(123,1544791303614152742),(124,117659959279767),(125,16712032488),(126,70729281719427358610702495),(135,122060556402893),(136,563016481458937918),(150,222108194734179),(151,8892393620598848618670),(152,544969643463712806),(153,218259904036963),(154,1085486271881797777),(168,10773132750418941878276),(169,10773348923201055662084),(170,10773348927599706152964),(180,810742502202318980),(181,1026915284316102788),(182,1026919682631049348),(191,10846928735012546469894),(192,10847144907794660253702),(193,10847144912193109417990),(204,819750800968704134),(205,1035927981531660455),(206,1035923583082487942),(207,1035927981531652230),(218,15385134050510213890067),(219,12617996332616565317651),(234,1806001728584532012),(255,130305081458861),(261,138554573168781),(264,108210298300736012535848998),(267,1396146124410445839),(269,1085473625686319273),(271,128452426897000134244352014),(278,8080390061297998364806),(281,136904768422071),(286,4132548085960566751276),(294,8560068465856640852101),(310,14905230450026009223186),(316,837769598330101906),(323,14020394794663338688597),(346,1058473471284535465),(348,28412966863738020437475350),(349,9335097462319832539309),(350,855785096552431766),(354,9076653869361651949718),(375,16712007895),(377,119859586490514),(379,1121531562716307637),(380,9076770979996205965462),(398,138551150149807),(404,8633945526239057166495),(410,67102467358087024028598414),(421,80273342496835),(425,216060880781411),(426,887298196832829572),(427,896305396087570564),(428,950348591616016516),(429,124804368744580),(433,1459212463857246212),(434,1459221259950268420),(445,1026937276964839556),(449,1468220762757849094),(450,1468229558850871302),(460,1035945575865442438),(466,12544844432589334396948),(468,1261054628464869384),(482,15053020595190753755202),(484,923326993851793540),(486,7342691439533838475398),(487,932334193106534532),(489,103374594950228149008785430),(490,986377388634980484),(491,1697904892972613687),(492,119860593524899),(505,108313439215748),(515,8377581055865370199753447348756550),(517,1121531561642492073),(518,8560320693277451485382),(520,14765719759),(533,8781650092015765151889),(538,972890232742617221),(543,125908511531156),(551,59488956659663841706005026728650768388),(552,15052948535398095282194),(559,981902380739747986),(561,126035018141782973071532082),(569,8892393620597305114799),(587,999917878962077846),(590,14430101654),(609,124826092304153396034289690),(611,138555311235258),(612,25692699239116721896177684),(614,139102718107836),(631,1139529467276443853),(656,224307217989731),(658,15436906723),(660,124826092371712337643085874),(669,626473226339342499452137414834),(670,9076870067985174962342),(684,125908847091925),(688,1071984270166769830),(690,1139547611097202869),(693,129208120287445),(696,136905372786904),(730,13429734148748914294828),(731,13429788193594314162220),(732,13429788191944442740780),(741,8449626711987856973988),(743,1080994217999302828),(744,1135039063399170220),(745,1135037413527748780),(753,13503521126143398363182),(758,131957436235982),(759,131957436235950),(760,131957436039342),(761,131407076245678),(773,8855513637750068994198),(783,139102651064525),(807,139102651064516),(821,124836643967869845626306610),(825,138555311210682),(832,1711436585126035516),(834,37782916823603376103587876),(852,1751936540138848260),(853,2810165),(854,1769950938648330244),(855,1787965337157812228),(856,1711436586065559605),(857,1751958533056086060),(858,1823994134176776196),(859,3318039),(860,1842008532686258180),(861,1878069770868924493),(862,15385147558008749203476),(863,68727664713781),(864,68725181423666),(865,3547445),(866,1391642524783001622),(867,2435150371610964312068),(868,3252489),(869,3350793),(870,3318029),(871,1769972931565568044),(872,3186967),(873,1715933587817988144),(874,3350807),(877,3514649),(878,3547417),(879,3547421),(881,3219749),(882,3252517),(884,3350821),(886,3252519),(887,3285287),(889,3350823),(892,14765719633),(893,3481897),(894,3547433),(895,262462330902642123870004674578),(896,14757656497436332810258),(897,1783483730447679532),(898,14352044320389790793794),(899,1819512527466643500),(900,1842030525603495980),(901,14499618272979467206722),(904,14942340130748496445506),(905,14757823148216879308818),(906,125359158239381),(908,9224480046622218576019),(909,1387212594783641653),(912,14056905428455328612372),(913,1121531561642565815),(915,3137847),(918,3547447),(922,3350847),(923,129202415255684),(924,118211795656837),(926,3252549),(927,3318085),(929,3800484172986658979881),(931,3252551),(932,3318087),(934,14429708423),(935,3318111),(936,14610298737421724516418),(937,1878068121400131634),(938,1896082519909613618),(939,11363649242107861958661),(944,1927607717301207090),(945,1108016365720871127),(947,544986138285875253),(948,869298094524981415),(950,1531274456545517588),(952,3468402264857574031380),(955,3514711),(957,80273342496875),(960,756685010740740136),(961,1026900988382969956),(963,954843394345042004),(964,105562915258500),(965,1134987379439861884),(966,1080944183911415920),(967,963850593599782998),(969,9224412492627606724791),(970,3449189),(971,3481957),(974,20771479608898944531284343423091736617),(976,3449191),(977,3481959),(981,2271899778577775274351287710793772),(983,819735405523927094),(984,1652879341253935148),(987,34156213174254881468710950),(988,3481969),(989,1035908187637710950),(990,1860053722890649650),(991,810728206269186100),(992,869295344739147911),(993,70730683699002957085638806),(994,37783101318059662709923844),(995,107605761626495690282967060),(996,15385039458423552778281),(999,563017031751532604),(1000,1139527814585942150),(1004,51177427936563469212387987540404125700),(1005,51177427936563469212387987541813526534),(1007,8191183131675536384150),(1008,132506520821896),(1013,1724940787072729168),(1014,1117012568181407864),(1020,16175038677),(1021,4612194980714644938793),(1026,9076798003793396162710),(1027,8560329705973257527462),(1037,136903694672041),(1044,86871217586308),(1054,1085497268139303088),(1056,824258248953725061),(1058,1139543212446818480),(1060,1950162546057429028),(1062,16711983288),(1063,8560329705973257527465),(1065,9335178533160573698252),(1066,132506051084433),(1068,1616859344019447902),(1070,1139529467276435661),(1072,14765711567),(1074,15053034108739421585474),(1075,7969952807730374049939),(1077,9335133490566424862868),(1078,8892384591955963060386),(1080,307042076661112988414421516332),(1082,4612235513113841639501),(1088,544968543817842708),(1101,544968543952085012),(1112,68727597662261),(1113,828761848245551251),(1124,1085486270741029000),(1135,37783101291044110716018729),(1137,1080990366486618164),(1139,6789217068525546537093),(1141,8412584593506855805028),(1144,4381532848454270822085732772905014),(1145,1139529467410686085),(1147,1391671665264181284),(1149,1116972980930379896),(1151,1391679912071176228),(1187,210015110283326),(1188,1540282755446382614),(1189,210013029818430),(1190,3416421),(1191,34156213174253781957345348),(1192,1387155418501308469),(1193,1387155418501275701),(1194,3383639),(1195,3383607),(1196,3416445),(1197,3456759802112509794809503356636015011421011972),(1198,1071984270166614182),(1199,1720443784716410942),(1200,122609238179892),(1201,1540282755446104086),(1202,626472923960273126203630182548),(1203,1396149973036736534),(1204,1531274456680013844),(1205,3383679),(1206,3137917),(1207,972894631594729605),(1208,3121521),(1209,4612194981816908349520),(1210,169328817643570),(1211,119859049816219),(1212,8744711522236567945300),(1213,1612349146651205702),(1214,119309897498708),(1215,3137657),(1216,12950091770787864870978),(1217,3121461),(1218,4501514520123564343376),(1219,990910679572062229),(1220,136903694680233),(1221,227057339318366),(1222,3416405),(1223,128105990357032),(1224,9076843046387410722982),(1225,7932955736791659724950),(1226,1337598229742911508),(1227,1040450275608510614),(1228,210015110414430),(1229,1333122117302255623),(1230,3449173),(1231,1724939137335443526),(1232,1031430430090764457),(1233,968383332164452484),(1234,118761551708365),(1235,3407993),(1236,2531449),(1237,2793593),(1238,1121518367436087431),(1239,544983389372448788),(1240,210015110414398),(1241,6863004042621361627236),(1242,4990022473165680938140083596443780),(1243,8389304373),(1244,3121511),(1245,136905372639416),(1246,1112492474403037332),(1247,8633945523490613698722),(1248,8781695141208258961583),(1249,544965795038658580),(1250,10957829906074121445417),(1251,1387138925356941332),(1252,4612194981816908103728),(1253,34156213174254881468891184),(1254,1139543212245614780),(1255,262470492037476332793191841836),(1256,16711868600),(1257,1121515067424563381),(1258,959370087072440467),(1259,1139548159443738805),(1260,139104998891581),(1261,14094443002827449352254),(1262,70729281737446155904893073),(1263,869295895434625199),(1264,76473192157747075364536482),(1265,1720437186975481918),(1266,16712122600),(1267,3416373),(1268,1139543211641512124),(1269,1535760461839237140),(1270,30528992889958886600376340),(1271,571988448998597585581366231172),(1272,7010591510958125162646),(1273,3514709),(1274,72846340790327503502999688),(1275,1044936279962443912),(1276,139102986403949),(1277,3449209),(1278,544986138285875220),(1279,1031445275444158612),(1280,131407076245681),(1281,3383655),(1282,1328598175166021636),(1283,9335137999664684245200),(1284,76473192036147686804832401),(1285,210013029646387),(1286,9335115471769868869828),(1287,1531270607113969684),(1288,1040432680804884615),(1289,131407076188334),(1290,8892402627796627202245),(1291,1053961074020769989),(1292,1860047126156558406),(1293,7932928714643804045462),(1294,968375085894385718),(1295,8892199939422498898056),(1296,68727597662268),(1297,1391681012522254396),(1298,208915598639164),(1299,208915598770236),(1300,1044961022799683748),(1301,9076816018191838306482),(1302,3813571725788028250200155760373684982306095108),(1303,30225949706249592599789572),(1304,623994323983129723818510745796),(1305,9335106447525834768546),(1306,1387141674270367780),(1307,262473514794756239832709087236),(1308,114861087508182335404605476),(1309,828762948898160788),(1310,9335097462319832735940),(1311,108210298332287599078989862),(1312,1396149973036736550),(1313,1603336997177827369),(1314,4706086072895540253909463344054357),(1315,8560262142083107790981),(1316,10920927384338698674214),(1317,8744693536429454794888),(1318,208915598770268),(1319,1531278304836354068),(1320,9335160511064878760114),(1321,1531274456545771573),(1322,13134568224770857803817),(1323,106115624206397),(1324,8855464076159572877366),(1325,623994626362167588914137268428),(1326,136904768676053),(1327,14020088513050473627693),(1328,623980117481228583114309501100),(1329,12581242475300793319484),(1330,1720497661390233703),(1331,13909259409475521249300),(1332,106115489980583),(1333,14020088513049064480837),(1334,1531305793096949828),(1335,846777897297813668),(1336,210022761488506),(1337,945844527621631437004631547953),(1338,1387155418165714980),(1339,1711498158918287452),(1340,169328347856932),(1341,37783433354950489835978772),(1342,114860497212369227316109332),(1343,1603349094557589572),(1344,8633945525140149616802),(1345,186923151433810),(1346,1121499673590669445),(1347,828761849185280148),(1348,1387155418031472676),(1349,36875853429412795251048468),(1350,1121499673590669476),(1351,13134644792563807830052),(1352,9335097462319832473764),(1353,3210116313280386867236),(1354,869299194035675185),(1355,26297162157928486757777430),(1356,8855306451275885043824),(1357,1121513967375269942),(1358,1396146124611698710),(1359,1121531562716471480),(1360,103374594950228148538884118),(1361,8560320698775009263749),(1362,15385147574504980783196),(1363,1711436584052031539),(1364,1878069769794977845),(1365,1040437078246473768),(1366,999886538451083406),(1367,14020088513050473963612),(1368,1108007568553975958),(1369,1108009767241474203),(1370,14020088513050473570349),(1371,138551351550127),(1372,4612194984565821653040),(1373,1400652473018236948),(1374,136904768413877),(1375,990910679707418783),(1376,1044961022799618212),(1377,14021128846212858257453),(1378,1044961022799282285),(1379,8560262142083107954821),(1380,846777897163571333),(1381,8412562077158187901096),(1382,68725315903548),(1383,68725315903541),(1384,66498779220541854063067284),(1385,117658684211351),(1386,15237506057473788264470),(1387,70729281746453355025416337),(1388,1531292598621872148),(1389,186925366042709),(1390,76473745600617077198487733),(1391,1139511872942645421),(1392,1720442135448969310),(1393,1531292598487629844),(1394,139102985756733),(1395,76473745654667421699965096),(1396,136905708183736),(1397,117658348609669),(1398,136348636741672),(1399,9076770979996205965510),(1400,1108005919353659590),(1401,972895730301067411),(1402,15385147566807594008612),(1403,68725181661244),(1404,869298644079460476),(1405,1612350795918393382),(1406,4612194981816908087334),(1407,1121531562515169464),(1408,136905708314808),(1409,33249260460539738727956502),(1410,626468390451434468412533047458),(1411,262474119257666047147430658054),(1412,131957435981998),(1413,33551491928950896100589612),(1414,10773132750418941878293),(1415,1319612968828518444),(1416,4464566959640202780692),(1417,609136019573626447386241253544),(1418,4612194981816907989030),(1419,1607847196761096240),(1420,14093857468346309992470),(1421,1657386792527913008),(1422,14765719757),(1423,16980312269),(1424,136904970150000),(1425,139104999669869),(1426,72846414577305998371078303),(1427,132506051084495),(1428,118761685909663),(1429,132505648423119),(1430,14020088513050473963580),(1431,869299194036609191),(1432,70729281719430106718658705),(1433,70729281737446154495582353),(1434,9334921796642577686697),(1435,72846414577305998371250338),(1436,8634058124478226407589),(1437,1603336999258267693),(1438,68727597604924),(1439,544987237797502998),(1440,1139548157295894663),(1441,1747442840008957956),(1442,68727597678654),(1443,7674714824508743729288),(1444,846777897163235461),(1445,1139548160853319868),(1446,1080990368634101844),(1447,1035945576267300947),(1448,70124486732196270763475077),(1449,9076843046387410083975),(1450,9334921797192333410452),(1451,1022420481855627428),(1452,118210386124854),(1453,132507124932784),(1454,986407080079966358),(1455,106115220627517),(1456,4464494909193460293652),(1457,1085473625417883821),(1458,8449437547608159715461),(1459,9076626847213997645974),(1460,5132071146352543551689834926194838),(1461,1612349146651205670),(1462,8523251547150365376687),(1463,8523251547150365401238),(1464,3375225),(1465,8560329700476370092167),(1466,828762946816958503),(1467,869295895434616982),(1468,1612345298226036774),(1469,103912238424149),(1470,128657491894407),(1471,129207046168727),(1472,136904768413865),(1473,1139529467276443796),(1474,1085495068914893005),(1475,14765719647),(1476,9335106449725394895010),(1477,1531292598487629877),(1478,9076870068535266418886),(1479,7121271975399778410646),(1480,16712081592),(1481,972891881875767367),(1482,262468981064678267941168398340),(1483,1130533264211607716),(1484,9335115476717939490980),(1485,1080994217999302821),(1486,76473671809121789301661864),(1487,15384967400829514850324),(1488,2150190453584585897409895756611588),(1489,76472970796818191319736488),(1490,1333157309995941929),(1491,8633945523490613641361),(1492,1787965339640979460),(1493,13208377720165559099433),(1494,13208364209366676987945),(1495,116561454211218),(1496,202317723689008),(1497,626473226449374387265144651796),(1498,9150242665829321703544),(1499,1116998822943662200),(1500,3468402264857574301716),(1501,186922681647171),(1502,136904768684247),(1503,2150190453584401461496005454520324),(1504,9224480048822248685746),(1505,25994783133581884581265412),(1506,1396149973036482579),(1507,170428463505427),(1508,968380035039142047),(1509,9150553440594842026038),(1510,262460819671553603842240454660),(1511,139100838273117),(1512,869298094457921700),(1513,76473782543651419803058348),(1514,1711436585126027349),(1515,139102986404027),(1516,881511234947531170359544152068),(1517,1612350795918647334),(1518,13208332681418425950249),(1519,6004316229888901275515296751353860),(1520,9150589481488032718968),(1521,1612350795918647366),(1522,119860593524928),(1523,1720545485649223727),(1524,252559716987521837668862312452),(1525,1531345375045763092),(1526,1432212305697226798),(1527,1842039871787941934),(1528,7121289989799294664863),(1529,9076667383459068944534),(1530,202317723689040),(1531,139101979844796),(1532,118210386387095),(1533,13134644792563942072388),(1534,1603420021110743107),(1535,208924121587772),(1536,1711436585461653564),(1537,208915598762076),(1538,1711436584052031547),(1539,208915598639163),(1540,1711436585461579821),(1541,229256563884124),(1542,1711436585461653596),(1543,9150553421901131186296),(1544,210014908588079),(1545,70126147164355531113824388),(1546,210013029539887),(1547,15237433991081509568534),(1548,3911115112128344326210),(1549,1040453574210543826),(1550,14765719697),(1551,1139516820879220884),(1552,195720251220004),(1553,11437229051170506792998),(1554,1612345298024325127),(1555,188022327394323),(1556,66524480446514),(1557,544994935452770340),(1558,6896281739058667973788143892611076),(1559,13208332681420103868486),(1560,2302073),(1561,1112492474403037348),(1562,1603340847884836932),(1563,1139516820879220900),(1564,89462835188956368241614856),(1565,5132046387553528776555256953954449),(1566,139102986404019),(1567,9335043399330074755220),(1568,25636462686),(1569,210013029646395),(1570,13134536697925876686916),(1571,8560320698774741164228),(1572,1603406269162233892),(1573,139104999932013),(1574,14020088513049668231213),(1575,108312969494662),(1576,30528992813381748808515604),(1577,16175055068),(1578,10920657160112907026437),(1579,1026940575633997924),(1580,1333121018260430853),(1581,127008023158934),(1582,93693780387184392930508809),(1583,7932969250889076744342),(1584,76170185763930494244798588),(1585,544961945942654984),(1586,122603936096318),(1587,74356870862035935812698271),(1588,972895723387936791),(1589,9076798002144061317270),(1590,195720251220036),(1591,210014103388219),(1592,544996034964373542),(1593,2941049),(1594,70730204196258027511496836),(1595,15053047628335000698926),(1596,12064648055249806393410),(1597,1085495067505197165),(1598,74357830281905344559374511),(1599,981902380337037398),(1600,972895731106373767),(1601,1531274456948449348),(1602,34896786059861623617969037133244302518922451664900),(1603,1396149973305188374),(1604,67103426624814251014021262),(1605,1085473625820594321),(1606,13208332683068297371689),(1607,127008492937429),(1608,210022760923230),(1609,999917878961037335),(1610,8892371093803612373128),(1611,76171587928187214358814888),(1612,139104060145851),(1613,1396149423549374502),(1614,1616826354777767958),(1615,1121517267924459668),(1616,8892384591956164354210),(1617,103366442524835),(1618,954869236224139348),(1619,1261055728110698504),(1620,131957436063921),(1621,1080983771162443888),(1622,13134568224772871299149),(1623,7859209291242790887558),(1624,1139543211641315501),(1625,8560262142083711697029),(1626,609136625549358428175966994566),(1627,70126110225840185393381574),(1628,7969952822025031950483),(1629,70126147096801536703266948),(1630,911232080909486138256526188585),(1631,70622499260159227230391533803200593961),(1632,999917878961954951),(1633,69823657410009289765077124),(1634,66801010733996155004666020),(1635,132506051117269),(1636,186925366026322),(1637,74961444515344891086233720),(1638,1085495068042231944),(1639,1468220762757849127),(1640,11437445226701466550279),(1641,421967749342159459622661963987299036446724),(1642,1612345298024800335),(1643,936845489248256133),(1644,10773389459995748507652),(1645,1531279404817883141),(1646,563016480049487932),(1647,4746618701734510618323312587325591),(1648,981902380739747991),(1649,14315177864286972772396),(1650,8892375604550803300525),(1651,62871669684272543810445457),(1652,14899937487),(1653,14497210527),(1654,8154397711225463095432),(1655,1035950524204638342),(1656,1139529467276329108),(1657,1139548160853319900),(1658,1400686560898859058),(1659,8892375604549595537584),(1660,9335137996365948010660),(1661,136904768807096),(1662,1062977070912282788),(1663,6752265023136403062824),(1664,8117526753722108256404),(1665,1085484621473587336),(1666,1071984270166507591),(1667,1720437186371412047),(1668,33249260510085932839911446),(1669,70126220762173494038659208),(1670,136904567349432),(1671,6493997087608401887365),(1672,125908847075538),(1673,10846928735012546469897),(1674,1540282755446358035),(1675,1860038328989442086),(1676,1035925232349929606),(1677,139104060350652),(1678,132506990739632),(1679,197370525368382),(1680,1603340847884836900),(1681,68727597809726),(1682,122060556402895),(1683,1396163716931960851),(1684,16175055064),(1685,1531276106215890964),(1686,1540278906820018231),(1687,1860055373164896318),(1688,66526292500535),(1689,1135032458544029763),(1690,66526158282805),(1691,1139547610694557880),(1692,15385147574503101579341),(1693,2547833),(1694,238045743972360),(1695,1387141674270367764),(1697,990910679573217413),(1698,1400676115538296870),(1699,14698610843),(1700,7268863942938726662278),(1701,16711925980),(1702,544996034964373574),(1703,188022327369783),(1704,990910679237648543),(1705,1535760461839351828),(1706,1135039063399170237),(1707,7932955736241568268438),(1708,9076748448252428738710),(1709,1139529467276443844),(1710,544983389372448821),(1711,9335178523264364986522),(1712,1062977070777933988),(1713,544994935318528068),(1714,132506051117271),(1715,66527702065219),(1716,132506051117201),(1717,8523224525002509721750),(1718,9076870068535266394319),(1719,810740302977540228),(1720,1071984270166999255),(1721,846777347407683732),(1723,1139543212245352635),(1724,106115221553215),(1725,119860593524880),(1726,14563614787),(1727,1031424932129874068),(1728,186922681524277),(1729,196828688343107),(1730,7969952820925654245509),(1731,1031443076219551892),(1733,1139547609218302100),(1734,122060287893649),(1735,15385134050509878386741),(1736,7121267464103569645718),(1737,105565330792471),(1738,103374594981762691779313686),(1739,229256563712085),(1740,9076798002144061571207),(1741,1080994217999245484),(1742,196820165517379),(1743,1657386790648406055),(1744,120960775348305),(1746,12080816263),(1747,1387177408398270484),(1748,69218973125759544209850500),(1749,65289853518029061671239812),(1750,1126035161941164083),(1751,1031443076219043987),(1752,1044962122512498852),(1753,981901280825409620),(1754,131957436039345),(1755,126041880375618785197236244),(1756,8523251547150365376678),(1757,72241878047170970334658756),(1758,4464598510126361813012),(1759,4464598510128509394985),(1760,262470492037476332793527459884),(1761,136905708339413),(1763,584377824689863841435209760933),(1764,61147003104704680988997221355635703874),(1765,1040457421293019305),(1767,103374594981762692249214998),(1768,1860038328989499447),(1769,76473782516625421978943650),(1770,6789194545579406041221),(1771,13909236889828251287559),(1772,1468229559052197894),(1773,999917878961578119),(1774,121504424468540),(1775,484580867991042345405566264820243863289892),(1776,127008291619031),(1777,210014103625815),(1779,262472003526792244406432153644),(1780,1053962173599064197),(1781,1071983720276615337),(1782,8412679160296561352741),(1783,5132071146352543551684886922543254),(1784,51177306242105847302383458256748167174),(1785,262460819745340580137078677510),(1786,1720435536634175550),(1787,262470492037476332790507159556),(1788,124833028351988749761298454),(1789,130881457479341079802462230),(1790,13909340484164552802326),(1791,549495783079452719),(1792,999917878961954963),(1793,9335137996365947863216),(1794,11363649242107862130708),(1795,11363649243207575085076),(1796,139104060407987),(1797,421970906623831867445940860966323330932789),(1798,13577312605488510918735),(1799,1697924137312157775),(1800,846777347407683748),(1801,8117540287063663362181),(1802,7859137233649826865285),(1803,1062975421309165732),(1804,1396163717401862197),(1808,16712122552),(1809,129205569757308),(1811,16980467900),(1814,10920927384338698674184),(1815,129207985938596),(1816,16980467925),(1817,20771479616327491572077834781940203566),(1819,10920936392637465042952),(1822,11437481277489053745174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154a6a0c3090ff5 0x1e846908d758346 0x1e5465f4d89929a 0x1f743f187e51406) (w 0xc7c4af4cbf8a3e 0xd2417e8acc9b47 0x24244e88917000a 0x371669b893f15d2)) (q (w 0x1e446d1c96b1b45 0x183422088129b9b 0x142ce859f126e 0x2bf417e8348926f) (w 0x26244464de5800a 0x22fc49b8de502ee 0x18dc31d8651125a 0x34dc49f80fb1b8a))) (q (q (w 0x1afe35f88a68ca3 0x194469bc5831245 0xb944e7465181f6 0x16ac2d489ce9b8b) (w 0x386e65f867a9bcb 0x19ea328c65111a9 0x51c13f4e1d8236 0x2c8659080fa9c3f)) (q (w 0x24fc3d388491c4d 0x22fc13188df1756 0xb6c446814705a2 0x194632882d7114e) (w 0x3ec32885771259 0x235407d8d371642 0x147c0a38a8e81f7 0x24ec17e8c288ca3)))) (q (q (q (w 0x2ea4381484981f6 0x2c8618f8c64951f 0xa02614c03f02d1 0x33642984c6585fa) (w 0x20439b4cd98a6a 0xc1c5d04d378132 0x9fc01180b50602 0x4fc0b481af0506)) (q (w 0x2234477859303ba 0x2e542344e25914e 0x38ae132827e9c53 0x38d628084a10a25) (w 0x1ea271cc4d51905 0x34dc35c4e3b8d66 0x1940348067012a 0x41269bc00511de))) (q (q (w 0x14d271fc0d9016e 0x2de2720c14906c2 0xf12721c1790702 0x3145b04e4589ee) (w 0x2afe2538abe96c3 0x1a3426984eb0749 0x389c424861d017a 0x168c33a8e23114e)) (q (w 0x46c59643a58b3a 0x25642d38e278cf6 0x23541d2893f0cc2 0x24dc32687cd131a) (w 0x19f2723c0fb1276 0x6ca724c67b0236 0xd7409f89af0206 0x35c429f8541122e))))) (q (q (q (q (w 0x16842ce859f0ada 0x1f5c37e80fb1276 0x242407d893b0c9a 0x2cf449f49af8ad6) (w 0x1f344c688d5074a 0x35c607d893b0c9a 0xb408180c517bd 0x1acc6418d2b0dc2)) (q (w 0x2f7e4778593139e 0x1a403381031c51 0x19e45ef82150362 0x1a7417285fd0b5e) (w 0x1f5c37e88ef0b26 0x1f4c3dc87cd131a 0x3ec49d89370c9a 0x26be4d7892c8207))) (q (q (w 0x22322b5c56b1211 0x26be7238923135e 0xe9449f81031ae1 0x19343e6898d11aa) (w 0x40e1ff80fb1276 0x25c3af803b1a6d 0x6cc0328813084a 0x40c4848e2f027e)) (q (w 0x16b421183ff106a 0x2c6c57085ff12be 0x1bf400289af0bae 0x1f4c3dc87cb12d6) (w 0x23541d2893f0cc2 0x19343eb87cd131a 0x223449b80fb1276 0x3712081ce471246)))) (q (q (q (w 0x19ec33e84d509b6 0x2d1434f85db0bee 0x3ec49d88ef0b26 0x2cf449d48138cc2) (w 0x2fc69549af81f6 0x164c17289cf17bf 0x17dc70e4d3791de 0x19844d78d371a46)) (q (w 0x24fc11b82391026 0x25ac4c688d5074a 0x19343e689590f96 0x35c649b80fb1276) (w 0x245c3b1c63d0ec5 0x19ea6e2c59f09ee 0x35c470ec5ad09b6 0x25ac4ac88131b8a))) (q (q (w 0xe9449f86610f96 0x19343e6898d11aa 0x8dc49180fb1276 0x15ac49689370472) (w 0x26ba2b5c923125a 0x23541d2893f1a6e 0x24ec32687cd131a 0x24dc11c823701f6)) (q (w 0x22fc5e488a69027 0x186c0d181771512 0x100c48b85510aae 0x175c501881309ee) (w 0x25ac570895f106a 0xe9449f86610f96 0x1b0c3e6898d11aa 0x3ec49d864d0fae)))))) (q (q (q (q (q (w 0xa3c5684813926e 0x229c5f882c904de 0x370408c88bf0fb6 0x164c51084d3096e) (w 0x24ec446800511de 0x26be484883501f6 0xc940bb83830aad 0x379c367874b0e5e)) (q (w 0x164c4d782e50e12 0x4fc4cd88d511de 0xa3c5f8499b911a 0x5dc6c38e25117e) (w 0x114c250861b034e 0x100c48b85510aae 0x2424717899b09ee 0x17ec2d688351026))) (q (q (w 0x15ac2eb8ae112be 0x25ac50186fd000a 0x19843e987b90f96 0x263446a83a5127e) (w 0x19343eb86c30f9a 0x391c49180fb1276 0x22340818239046e 0x17e4724428f926e)) (q (w 0x19844ac8103051e 0x263446a83a5127e 0x3ec49d864d0f9a 0x176c2ff4103926e) (w 0x13644e7428f87fe 0x15ae21e8512874b 0x17e638181750d5d 0x198e33184b70cf5)))) (q (q (q (w 0x1ae2409c9630505 0x1aba446c0d901ba 0xc0433e499b80d2 0xd1a4d7c9cf0cca) (w 0x40c0028d37859e 0x22fc52b89529ae3 0x19243eb86c31ae2 0x388c71888a71212)) (q (w 0x24ec002831f11aa 0x1a526b8c93f01f6 0x11a414084d305fa 0x26344b5894b1416) (w 0x1f5c3e687cb0d86 0x229c48480c50c92 0x35c446a8e231c62 0x24fc07d893b0b3a))) (q (q (w 0x37160f789ce9ae3 0x2b8215ac57b0569 0xad44968e258cc2 0x40c32287cb12d6) (w 0x3ec49d89371ae2 0x24b42bd8560856b 0x40c49b859f15c2 0x12241be861502de)) (q (w 0x25544b58c17091a 0x22fc06f86490f96 0x167e07d893b056a 0x3ec49d8b451ae1) (w 0x13542d78dc09c53 0x164c510867d09b6 0x198407d893b11de 0x111c2d683c49c5f))))) (q (q (q (q (w 0xc1c234867b0e12 0xb5445380c51c16 0x164c71782fd067e 0xc7c081800511de) (w 0x25644c687d70e5a 0x24ec49b86490f9a 0xc84191866101f6 0x28842698d429c17)) (q (w 0x229a717c0fb1276 0xbf419f82d50612 0x446cc87371c5e 0x382c48484530942) (w 0x235418f8103000a 0x24b42ed863d0a02 0x1984570869f106a 0x1f2c4b5859f122e))) (q (q (w 0x22fc6b889370c92 0xad607d893b056a 0x2ac406a8dad0549 0x167e2d085a308a6) (w 0x26ce49189b30a89 0x297a15ac2b51c51 0x34dc46a4a5f85fa 0x23526b8c103000a)) (q (w 0x35c66b88835065a 0x1b263a886c900d5 0x229c13188490d1d 0x16742d188d51c46) (w 0x168e6b888bf127e 0x2a82424cba90549 0x37c49fc04b0092 0x35c621e85169543)))) (q (q (q (w 0x320c2d3835d1365 0x79c0f184b70cc6 0xad408185a10b3a 0x1f322cec9370b46) (w 0x168c2d0c64d1b2e 0x26ce07d893b122e 0xbf4491813f1471 0x9bc6b98d7f052a)) (q (w 0x24dc2d181030596 0x1baa51cc959129a 0x297c19f4c838d9e 0x23bc2c9831f1b82) (w 0x168c3308937000a 0x1774028818094bf 0xf5c4af8d230552 0x164c1e286f314be))) (q (q (w 0x168c08181a111de 0x1cb407d893b126e 0x25ac3e689590fae 0xad427a84f70f96) (w 0x20d43e088d494bf 0x28e470a80cd0e6e 0x392239bc10304de 0x168c3308a5f0b5a)) (q (w 0x37c3e68959126e 0x22fc46a810305aa 0x24ec32687cd0e6e 0x229c4d9890901f6) (w 0xcb45304737922e 0x19ec1ef85fa9367 0x1ee43e689590b5a 0x2ad46e04a398fa6))))))) (q (q (q (q (q (q (w 0x13dc27a869d1472 0xad447785930cc2 0x1f344ac89370b46 0x22fc3eb872d1c32) (w 0xb3c4d9883494bf 0x140f381dd11aa 0x9ec2d186750206 0x193439b8a5f0e6e)) (q (w 0x77607d893b122e 0xa1a0f3cbc91069 0x387438541e383c6 0x1a842ed84f90efa) (w 0x16740f1833f063e 0xad400288ef0b26 0x198408182d5126e 0x156449141e38b46))) (q (q (w 0xbf45108b2d09a6 0x24dc002831f067e 0x1f344ac80fb1276 0x24b2002c5a30cc2) (w 0x144af859f0c7a 0xad427981e31212 0x1cb408182d50902 0x1f344ac898d0fae)) (q (w 0x22fc32387cb12d6 0x168c0ee88d503ce 0x1607d893b126e 0x11e2081cc830301) (w 0x19fc14084d30166 0x1435f41e38b46 0x2ac20f3c5a30cc2 0xad4279864116fe)))) (q (q (q (w 0xc240f142879212 0x114c14388bf04c6 0x25640f389090942 0x191c3eb87cd0d86) (w 0x3ec49d85a30cc2 0x1600288a703ba 0xb1a07dc32d1a6d 0x5043ed41dd8c7e)) (q (w 0x1bcc0bf41e3850a 0xa1e0b7855683cf 0x183215ac16f0551 0x184c2a945938882) (w 0x167e2eb8ae10b3b 0x38a2d1c1191135 0x8742a940e382fa 0x10142ff46bf842a))) (q (q (w 0x19c06e81048e6f 0x12c02881b0906b 0x135c38548a7870a 0x111424388a70e8a) (w 0xff439b48a79762 0x1cde2228487114e 0x223435c83810915 0xd7c6228466914f)) (q (w 0x74c38087bc917f 0xdfc61747018b36 0x10144cc48d5945a 0x242627b848711df) (w 0x1abc38088d50ea1 0x280c4aa8445001a 0x235621e83b2801b 0x23ba48bc43b0765))))) (q (q (q (q (w 0x166438049238806 0x349c2cb8df68e03 0x1c2a496c177175a 0x349c3a281a51842) (w 0x2a84496808d070a 0x329c69583e306c2 0x1b74396846908d6 0x1f344a6898d0fae)) (q (w 0x34b42018d4f1406 0x255406f8949088a 0xeca496c64b0f96 0xba450549378b22) (w 0x11a425d87bd04da 0x2cfc06c896b04f6 0x1f344c6851f0f96 0x3405f84450c96))) (q (q (w 0x147c72088bf0d6a 0x26343e5827b088a 0x36432587cd129a 0x1a42136cb3f01ba) (w 0x1a94192820d1466 0x143e5896b1096 0x18fc1968bf28977 0x19a44eb84ba9277)) (q (w 0x11a4269898b0cbe 0x23420286ad0e5e 0x1f344c6846b06c2 0x9b459f80d901ba) (w 0x1f2c4aa8445090e 0x24ec41d44bb8c96 0x24ee49988c511b6 0x23420284bb1332)))) (q (q (q (w 0x1f344c6846b06c2 0x2554222848712d6 0x36406a864b0f96 0x9b61368b3f01ba) (w 0x6bc0d9820f0305 0x9b605f826c8977 0x200c6b4843d126d 0x30dc01f80d2926f)) (q (w 0x35c4400498b983e 0x118449b898b1367 0x35c440c493789a6 0x1941be893715c6) (w 0x26406c8e3f0916 0x34ac269835d001a 0x9ec321846908d6 0x25543eb86dd0a4e))) (q (q (w 0x390c2a4826d09e6 0x22fc72087cb1406 0x1f344c6894d0a3e 0x3249bc4450c96) (w 0x22fc49b80b709ea 0x111428f8e431c82 0x1f344a6898d04f6 0x9b432587cb1406)) (q (w 0x24de0338104801b 0xe124c5c88d0d72 0x262c3a2848b0012 0x13dc1e2870b111a) (w 0x1f5c36e88d30013 0xf8c69587cb12aa 0x2634222846908d6 0x30da52fc64b0f9a)))))) (q (q (q (q (q (w 0x2461088bd027e 0x25343eb86dd14be 0xf8c69587cb12aa 0x1114235836108d2) (w 0x297e32587cd131a 0x1f344c68ad91279 0xd8452f80090c96 0x11a42358d2b07c6)) (q (w 0x26343eb86dd088a 0x192c3e589550f9a 0x122c02881ae8013 0x2252fc0dd00ce) (w 0x26136800d017e 0x24b2006c98d1775 0x1f340068009017e 0x224a004c4450c96))) (q (q (w 0xc545d1400d93ae 0x9b456c889284db 0x149c222846909a6 0xb2432587cd131a) (w 0x2fc004887d10f6 0xd8455086c8925b 0x11ac6538d2b07c6 0x1114696840308d2)) (q (w 0x2fc364c0df1292 0x1b744c68955125a 0x1f5c3e687cb0e5a 0x2443f888b0c96) (w 0x24b606c8a2e8013 0x121c530c34f01ba 0x158a5bfc3e312aa 0xbc0d7856d02de)))) (q (q (q (w 0x18fc2918b7f0052 0x1114243837d11a2 0x37c45788cf12aa 0x1a4c32f869e9747) (w 0x30be2bf8e029777 0x10f42128dc911ae 0x135c38288030eb2 0x233c3e987b90cea)) (q (w 0x8d42a7837f11a6 0xa401781af0366 0x1f5c37e8ba3145e 0x11a41f180dd01b2) (w 0x1f2c4aa8487069e 0x1f344c6844508d6 0x236a622cb3f0c96 0x6bc2a78c451332))) (q (q (w 0x2e8c5178029005e 0x3644b587d70dfa 0x121c1a78b3f01ba 0x11ac1f187cb12aa) (w 0x1f344c6844508d2 0x199433e4ba38c96 0x2405f8ba28ccb 0xc5416483489747)) (q (w 0x230432f8ae0988b 0x311445c85bb13ae 0x6cc2a782351776 0x28bc014802f035e) (w 0x37c4b587d70dfa 0xd3c59f80dd01b2 0xf8c3e58955090e 0x11a4269831508d6))))) (q (q (q (q (w 0x192c3e6898d088a 0x148c31085629777 0x22e445d856d13ae 0x6cc0b78235188a) (w 0x2dfc014802f035e 0x37c3eb86fd1776 0x2554243837d167e 0x11a423584d30f96)) (q (w 0x192c3e6898d088a 0x20ec1648b8e9777 0x5bc56c8b8f918a 0x2dfc014802f035e) (w 0x1bf4234846b1776 0x3543e6898d0fae 0x1f2c2228b3f01be 0x245d180bf0c96))) (q (q (w 0x2eee1a68a2e9747 0x13dc3824c8381b2 0x175c6e44d3791a6 0x35a43ac88d7084a) (w 0x2b8c40184f71a6e 0x134c27987d30f72 0x11ac69583e3069a 0x263422284690012)) (q (w 0x1d665d1864b0f9a 0x1bbc38084f70e15 0xd343ac84bb0dd6 0x1bf401780d901be) (w 0x11a41f18c830052 0x34ac3eb86dd106a 0x9ec00487cb1746 0x1f344c6844508d6)))) (q (q (q (w 0x31144d947018c96 0x8d43808ae3171e 0xbc0d781b302de 0x35406f8c830052) (w 0x2e8c27986fd0012 0x134c3eb86dd106a 0x1114234846b07c6 0x1c0632587cd131a)) (q (w 0x15fc3acc5fb1269 0x10f43ae83b3084a 0x165c49088110e7a 0x1a451b83650b2a) (w 0x4141be840300ca 0xd341f187010916 0x11a42358d2b06ba 0x1f5c36e8009088a))) (q (q (w 0x1f2c4aa87cd131a 0x2e8c32587d30f72 0x1cf611a83448e03 0x6c2380c0bf0e01) (w 0x28ba0aac1af02aa 0xa451b41b18052 0x204624581050806 0x11ac1f189491a56)) (q (w 0x324d9c44508d2 0xcb41628ae30c42 0x37c43d881f0592 0x134c43e89b301aa) (w 0x222c43f844508d2 0x26343eb86dd0012 0x192c3e589550f9a 0xaa2004c0bf0e02)))))))) (q (q (q (q (q (q (q (w 0x19e4142400d8a9e 0x1c066df8147058b 0x2294477c8ef0789 0xc7c35347018e02) (w 0x18fc13086170582 0x51c20288d11512 0x225c45783c5145a 0x1114243834f11a6)) (q (w 0x3544b586c309ae 0x37423483e301be 0x2554243834f1316 0x1b7459f80d90f96) (w 0x2634222846b0fae 0x364517864b0f9a 0x121c1a78b3f01ba 0x11ac1f187cb12aa))) (q (q (w 0x1f344c6844508d2 0x46c1424a378c96 0x1f5c36188971747 0x1f344c6844508d2) (w 0x11ac51b802f0c96 0x192c3e6898d088a 0x28dc0628896946f 0x28de321800905c6)) (q (w 0x1bc622c01f0f7d 0x15cc1d9884500ea 0x13f42fd88a904b6 0x14bc3ff843d0a2e) (w 0x14451835d0976 0x1a7c60a8bec9a6f 0x15cc45485ff0d4a 0x1943ff843d0766)))) (q (q (q (w 0x228c1fd84051a6e 0x135c51683c51bb2 0x1bf44528821115a 0x1f4c3dc896b0fae) (w 0x22343a5837d01be 0x374356872f0dd6 0x121c1a78b3f01b2 0xd7426987cb12aa)) (q (w 0x1114235846907c6 0x34de32587cd131a 0x135c11b8a2d0e6d 0x7dc13285b70e0e) (w 0x51c54482850b2a 0x1b0c37e8d371b7e 0x1eb43e987b90fae 0xd3c06c86b5111a))) (q (q (w 0x3743e58955090e 0x11a423583e3167e 0x192c3e6898d088a 0x11ac59f87cb16fe) (w 0x1f344c6844508d2 0xd3c38045b78c96 0x16dc51784d507c6 0x1b0c234846b07c6)) (q (w 0x25ac3e6898d0fae 0x2cfc44680dd01b2 0x25542228487069e 0x23ba2dbc64b0f96) (w 0x1c06452834f09aa 0x31122dbc0bf0b6d 0x145c20e808109fa 0x1ffc2e3843d0062))))) (q (q (q (q (w 0xd1418b81691732 0x208445088ad065a 0x2e8c39bc005112a 0x12ea477c23509a6) (w 0x1c0437989990a9e 0x2554222848712d6 0x1f5c37e81af0f96 0x10144e7454f8c96)) (q (w 0x1bce1a789991882 0x2a241428265060e 0x83c47784d50a9e 0xd8401781af0366) (w 0x11a4235835d07c6 0x16dc01180c300d2 0x121c06f80dd146e 0x1b0c37e8445167e))) (q (q (w 0x25543e6898d0fae 0x2432587cb12d6 0x99c4c58e448a9f 0x36fc0a38a890b2a) (w 0x229464188108b6f 0x1c061a6883512aa 0x166c2cc82670f79 0x6c608289b30362)) (q (w 0x6c41a688351259 0x34ac41a89550e02 0x11a423583e3069a 0x35c43ff41b1888a) (w 0x111423484d309e6 0x16dc32587cd131a 0xf8c1a68d2b0d86 0x6c4222846908d6)))) (q (q (q (w 0x1f5c36e87cd131a 0x153c004864b0f96 0x16de27a8e448363 0x1cda0d8c0bf0361) (w 0x329c011889715b2 0xd84234835d09a6 0xbc0d982350dba 0x263422280c308d6)) (q (w 0x192c3eb86fd0f9a 0x1c060d880690012 0x12ea39bc8d31bcd 0x1b3c20486eb0aa2) (w 0x6bc0d9820f139e 0xcb40ee892a9023 0x165c45e88330aa2 0x9940f787371022))) (q (q (w 0x2a2414282610c36 0x6cc0b7820f0e02 0xbc06a8485035e 0x34ac653810507c6) (w 0x30c034846908d6 0x153c0d880070002 0x1b0c37e86dd088a 0x280c3e6898d0fae)) (q (w 0x21f4003c64b0f96 0x77626b84688363 0x11140038879018a 0x2432587cd131a) (w 0x2e242b98c3a8a9f 0x1c1c2fd820d111e 0xa144a8814d0a5e 0x20fc445811b0ffa)))))) (q (q (q (q (q (w 0x26644498005018a 0xf144448dd9080a 0x1f5c361854f145a 0x222c3e987b912d6) (w 0x2554243846907c6 0x1ad40d8881f0f96 0x22343a580dd01b2 0x21e4062846b06c2)) (q (w 0x192c3e6898d088a 0x1c43f8009167e 0x1c061f18a608a9f 0x18844f08a69058d) (w 0x1cde0028691068a 0x26645a2821d0de5 0x1cdc44984d5060e 0xa14130826505fa))) (q (q (w 0x153c380802f1512 0x21ec40f81b1065a 0x2cfc24380d501be 0x25ac4aa87d70d86) (w 0xf8c269883f0f96 0x21e4062846908d6 0x192c3e6898d088a 0x1aa0d8c0070012)) (q (w 0x223424581050096 0x1b7427b83c50d96 0xf8c3e589550fae 0x11ac1b08d2b08d2) (w 0x1f344c68445018a 0x222c43f806b8c96 0x6c4003800910f2 0x22340178ba28a9f)))) (q (q (q (w 0x3914062887f0d97 0x6c4695854f1366 0x25543eb86c30dba 0xf8c445887f0f96) (w 0x21e4062846908d6 0x1f344c68445000e 0xeba004c0090c96 0x153e2b981b18876)) (q (w 0x1c1a379c4311955 0xc541a4470184d2 0x23be0b983249023 0x24b62cf8b7513c5) (w 0x158a4c5c00516d1 0x4e40f44a37832e 0xb0416183270656 0x9462a4a61800a))) (q (q (w 0x9401581b295b3 0x166c2cc87bc8057 0xff420285fa96d3 0x1654526893c96eb) (w 0x1cde61e873696ff 0x256a5d1c3211885 0x256e0a382630282 0x1a8a61ec08100c5)) (q (w 0x1ef2621c66905ca 0x8dc3814c45825a 0xc047154c558472 0x11ac1f18a2e9907) (w 0x5144e34a2f88d2 0xee01d8d6e9a6f 0x353e09d8139057d 0x35be0a083050509))))) (q (q (q (q (w 0x19aa04fc0e1013d 0xa9c15281770d36 0x1f344c68b8a8cd7 0x155a6bfc4450c96) (w 0x175c6224d9782ee 0x18a429f46978d2e 0x36b634d87bc988b 0x2f126dfc5690a7d)) (q (w 0x9ac6d680e181c2 0x36b62e48168978b 0x36fa6e4c1770709 0x140f44dbf8a46) (w 0x285e0028a1683d3 0x1f0a194c0050651 0x1451847c3800a 0x2a060028a809463))) (q (q (w 0x2c9252dc00514b5 0x144364b25800a 0x2cde0028b3690db 0x3f2599c0051665) (w 0x145c440fd800a 0x28ce0028a329713 0x5256bc00515ad 0x145824015800a)) (q (w 0x277600289dc960b 0x2e9a4f0c00513c1 0x1400d4ba7800a 0x7e002801e8037) (w 0x2cc261dc0051875 0x146504b31800a 0x337e0028cde9943 0x282263ac00518e9)))) (q (q (q (w 0x146e94a09800a 0x26fe00289be9ba7 0x37a25bec00516f9 0x1459c4dd9800a) (w 0x160028dee9673 0xcfa6f4c29d0f79 0x543df4def846a 0x382e07682bc9c07)) (q (w 0x348a70ac1730359 0x14a270ec219042a 0x25645bf45298cee 0x2dfe26f864b0f9a) (w 0x1eba711cca31609 0x2df4714c015003e 0x38be00f878a9c57 0x10c42138b7d002a))) (q (q (w 0x7c00d87ba9c63 0x6840034e3f802a 0x390e03c83b0800f 0x3f2723c25901f5) (w 0x380a724c25916c6 0x26fa701c01f0036 0x7c3c04e4b861e 0x19bc5e94e4d802a)) (q (w 0x2b7c4df89e11342 0xc54408821b047e 0xd0c19389be8437 0x26fc4ef4e4f8692) (w 0x277e727830f1712 0x22728c04b0915 0x15bc6d84e538596 0x5400d8e2e9b63))))))) (q (q (q (q (q (q (w 0x395628f85349c5f 0x20a272bc58d1a39 0xb0a72cc01d0026 0x7a2569c13915a6) (w 0x26ca127c243049e 0x1e2a364c6c901be 0x224c41d88db0f82 0x396e0af8e108f83)) (q (w 0xcc6199833103d1 0x11aa07dce4b01f5 0xb544574e4b87c6 0xb3c44b4e539ca6) (w 0x2342729ce53112a 0x263c2bd8361145a 0x37c59f498f888a 0x10ec2c6860e9cbb))) (q (q (w 0x393600d8e4c9cbf 0x7a2730c01b1c51 0x2ddc5c44e63864e 0x18c44274e659c9e) (w 0x1f026b5c57b1ad6 0x23141378a6101ce 0x55c0ae8b551076 0x26f614c89bd026e)) (q (w 0x2e3c07388e70f81 0x20ec462818504de 0x239e4de831515f2 0x1b744c689550d91) (w 0x1f5c3e687cb0e5a 0xa6c05686c98c96 0x239e00388e7137b 0x9642c68dbb1cbd)))) (q (q (q (w 0x211c10d88c496ab 0x2fc412b88189ccf 0x21da734c21b1076 0x1f02735c137186e) (w 0x6145c78dd50142 0x39a41868af9137e 0x1c7338e6b0436 0x242d080bf11ce)) (q (w 0x1f0605f8007137a 0xaf407680e70f11 0x35cc51981850666 0x1b22420c84b1082) (w 0x62c70546c9800e 0x284051812691cf 0x55c19888e70f12 0x9bc4258e111592))) (q (q (w 0x37541208802937b 0x61415e80a101a6 0x26f418c8a330662 0x209436488af1082) (w 0x1f04463884b11b6 0x13cc0048461017e 0x3ec72747c18b42 0x2fc364889501f7)) (q (w 0x210c44b88ad1042 0x168400487c11132 0x2b405f86c88b43 0x242d08e530536) (w 0x1ef42a5812c8b43 0x310c33282e90a52 0x4b6330896b0d3e 0xba63de854b160d))))) (q (q (q (q (w 0x1c44399821d0649 0x25ac34f8405069a 0x14a62228955090e 0x4b4294829f05d1) (w 0xd3402784050e22 0x25ac23584870d3e 0x13544c6895912aa 0x2cfc3e687cb09b6)) (q (w 0x19845a2864513fa 0x5bc2cf412d888a 0x280c4b5893b1b22 0x191459f87cb01aa) (w 0x21b410d89431076 0x2416a8e671cd6 0x39742d080bf025a 0xbec0f4429f8b42))) (q (q (w 0xaf43c481850146 0x55c198800511ce 0x9bc4258e111592 0xcc44f840059082) (w 0x35400283191466 0x236c412884b167e 0x394c45780bf025a 0x1684004829f1cba)) (q (w 0x22b407d8820800b 0x394c44a80bf025a 0x1442188971cba 0x732002c0090b42) (w 0x57c4d08587137e 0xa7e1258328825b 0xc5c18789bf01f9 0x136e1958e6285d3)))) (q (q (q (w 0x1a82294cca30435 0x147c45f454b8bba 0x380a2d0c94d131a 0x12332c4fd0a06) (w 0x35fc00246c99aba 0x21062ee85fc8f83 0x1c03586cb1365 0xf8c1e28465000a)) (q (w 0x1b741a684f709ea 0x1f344c687d70d86 0x1b2432587cb12aa 0x1ac05f89fc80d7) (w 0x22fe5c483428d97 0x33cc2c085bb1889 0x32145ba808c91cf 0x23446e588cf06c2))) (q (q (w 0x1b0c1a6800501b2 0x1f4c3dc896b0fae 0x2554243804f06fa 0x2cfc22286450f96) (w 0x245c03c88029277 0xd341ae88d7131e 0x263e222848706fa 0x26f64a18e471075)) (q (w 0x6409c8d911cb1 0x263c16789bd1cca 0x1114243804f01aa 0xf1410a8bee931f) (w 0x278c1bf859f15c2 0xf8c232834d1276 0x121c4b58a030d92 0x111432287cb12aa)))))) (q (q (q (q (q (w 0x1cbc192493b8d96 0x7c433489bd8d9e 0x17fc34f86a5182a 0x2c1c1fe840516ea) (w 0x263c49d82cf125a 0x1ee4243804f09ae 0x3544aa8a0312d6 0x191459f87cb0fa6)) (q (w 0x1f043658007088a 0x24ee36483e3069a 0xa0a4c7c9ef1ad5 0x8540f349ef82a6) (w 0x140c0388e2883cf 0x314c422891709fa 0x220248bc2590b1a 0x169430b869505fa))) (q (q (w 0x25ac2028b750d3e 0x192c3e987b90f96 0x278c0f3859e880b 0x135c2028b07078a) (w 0x1c45789171182 0x11941a6835d09a6 0x1f0446286c907c6 0x208c06e896b1406)) (q (w 0x2554243837d167e 0x1449d864b0f96 0x143b386cb088a 0xc7c6f740098012) (w 0x240358e5c83cf 0x1f344c6844514a6 0x2ec2002c0050c8a 0x2ffc49a82fd1bde)))) (q (q (q (w 0x234c16a821b1c92 0x1ee43508833063e 0x1f2c3e9895912d6 0x166c43486450f9a) (w 0x1c002888b0b2e 0x24aa004c005114a 0x165c0b7818d0aa6 0x324004406b8b32)) (q (w 0x344c0148a04880b 0x15442a98381020a 0x36e415e892b01aa 0x7442cd86a1063e) (w 0x1b7447685990b2e 0x22f4035896b0fae 0x222c32287cb1406 0x1c133840508d6))) (q (q (w 0x166c3a9826104c6 0x19143e6898d0b32 0x1ae00284450012 0x22f403582cf11a5) (w 0x1664222875304c6 0x19143e680071116 0x16002859b0012 0x2e2c26f830914c5)) (q (w 0x3b407388fa800f 0x1ae584855e8013 0xec2202c4b31311 0x20e2232c43106d6) (w 0x1fcc2cf46c9865a 0x1b2e3ba87770f46 0x33ea3b3c5791701 0xe641d947c18af2))))) (q (q (q (q (w 0x23b60ad8a908fe7 0x29ea48bc9711659 0x25c626f893b817e 0x24ea4fec5e70abd) (w 0x21cc72489410b4e 0x198441c88d909be 0x34b249dc005088a 0x140c3f640f781ee)) (q (w 0x426084822c94c7 0x86a116c5e90c19 0x1dc2548c8d910e6 0x2a444a24b3f817e) (w 0x26ca49dc0051276 0x1cac4c686db0eee 0x9cc5d7472b8e4a 0xa645ab82910a8a))) (q (q (w 0x29ec33f85a505fa 0x27cc3f3866108c2 0x111405f84df15c6 0x24ec002892702be) (w 0x16ec2c0854096eb 0x375411381e89703 0x9cc34780d30b92 0xa6414883410c5a)) (q (w 0x236418a89a1137e 0x249c0af887308c2 0x24ec5ba8005128a 0x268653f8aae9277) (w 0x15825bacd2f0fb9 0x30444204b8f844a 0x2fbe69e8778975f 0x24ea5ffc1ed0bf9)))) (q (q (q (w 0xda46aa493b880a 0x5ec2a94c158a82 0x16b471945d98bb2 0x3f41008348990b) (w 0x1420288aa99f7 0x10042fe493b9276 0x15844984d138c02 0xb5416c88d89a5f)) (q (w 0x2fa26aac0051276 0xe045814d5d8092 0x22ac16d88969ad7 0x24ee002893b1aaa) (w 0x35562de83690a8d 0x35ce27284ed1c05 0x1a3c1a185c90651 0x2b3e567893a9aff))) (q (q (w 0x122c27b804b160d 0x1b643b981051292 0x2b3c4a24dd5888a 0x229c7224def800a) (w 0x229e2228dd51292 0x1b02708c5d50ac1 0x27cc4d946c184c6 0x1c5c38f89550db6)) (q (w 0x2e7a4d9c9530db7 0x37c4d94e29805e 0x38ce31185429367 0x67a68fcd1f16d5) (w 0x3b43c54e458442 0x14b42354e4981ce 0x38ee71d85b49c9f 0x146a729c333058d))))))))) (q (q (q (q (q (q (q (q (w 0x19840034e59886e 0x398e2598d289cbb 0x26ca567cacf11b5 0x161432b49b3818a) (w 0x4dc09c81c48caf 0x399e16d84049ccb 0x37da567cdef159e 0x38426f7c38106fe)) (q (w 0x2c3c0a94df786fa 0x1dcc7288104961f 0x342a708c0dd0db2 0x107c0954e518af6) (w 0x39b611f89e09cd3 0x18c413a89fd03d1 0x39be31f8331058e 0x171c1b48c450d19))) (q (q (w 0xb3c07d8838988b 0x1446c8873159e 0x39c66b88816959f 0xc7c52b4e7389e6) (w 0x205c70c895304ae 0x11a43b7872d0d86 0x3142228e7309a6 0x1b0c08d895294af)) (q (w 0x295c4a487710ef2 0x31456788c301be 0x295e00288d91276 0x7045c0884506f5) (w 0x232401b83af037e 0x2e0443748458876 0xca41a14acf826e 0xa7e14f83429703)))) (q (q (q (w 0x1de434886c30e35 0x11143b8848909a6 0x2f14453471b818a 0x2f161b0895712aa) (w 0xa7e174829f0691 0x1c5c4f3835f1789 0x31422289530992 0x2f92174c4f504c6)) (q (w 0x132627684e519d6 0x1c6c27988250a2a 0x163c25986550c42 0xb6c16988af1b26) (w 0x113a5e2c93b080a 0x1c5c1b08d939406 0x147c4e2828318a2 0x256a739c263028e))) (q (q (w 0x88c4f0495b828a 0x122406a892c9ceb 0x24b64aa8a0312d6 0x364a73bc5831171) (w 0x14cc3cd87910dfa 0x364e131851f028e 0xca273ccb1f0b9d 0x39ee408834315be)) (q (w 0x7a433782710a75 0x278229dcca315be 0x914128866f17a6 0x221a128c345174e) (w 0x29d423581a50a5a 0x1b74361898d020a 0x1de43b987770ec2 0x1c6c4a482b90cbe))))) (q (q (q (q (w 0x31422280df04c6 0x186c01c87748a5b 0x5dc06f82b91292 0x1114451889511c6) (w 0x37541af846a8073 0x29d438f89e713e6 0x279c0a38a748ec3 0x38645e9c7250e56)) (q (w 0x1d8273ec0c501be 0x37c0628445028e 0x1b740d281048ec3 0x1b6c15c877914ea) (w 0x111406f82631292 0x2fbc4a44e7f818a 0x41433586d697df 0x29d40a081a50e12))) (q (q (w 0x1b6c1908323054e 0x37c1318e7d0e56 0x2792740c0c5088a 0x3a0473f4e838aee) (w 0xec421e88009cff 0x2fbc684806506fa 0x13f400d83989a13 0x200421e85190762)) (q (w 0x3152742cceb00ca 0x1b0c0d98a8904ca 0x12d47304e878dfa 0x3a147438779145a) (w 0x1abc4118b1f19d6 0xd8468480dd01b2 0x175c4f6835d06be 0x39dc46081470a3e)))) (q (q (q (w 0x1114240852d1176 0x162425980ad018a 0x39cc3b04d098b06 0x38aa742c0c50ec3) (w 0x145428c8ceb09ca 0x3a02715c823163e 0x13cc27a8e2b0ec2 0x31425986551a12)) (q (w 0x39323b0ce83015a 0x133428a8d0989ca 0xba440f82fd19d6 0x14b444384f30a3e) (w 0x37c25986550b06 0x2b43b0888910f6 0xb4471047619d06 0x22fe6a788be9d03))) (q (q (w 0x22fa3b0ce810ec1 0x37ba45fc32d16ee 0x25342d08d271c82 0x147c3d3879f0e5a) (w 0x37c5d68b0309ea 0x238c01c88a102ee 0x16242c188a3112a 0x12cc32c865505ae)) (q (w 0x2b43b084451d06 0xd0c197853a8073 0x2c1440f83151022 0x21e441f82d705ee) (w 0x2f1474087610072 0x14b427a8e848073 0x276423442f79cfe 0x1e6436189f3050a)))))) (q (q (q (q (q (w 0x2ecc2d285330f36 0x22ec45c81470a3e 0x314056844505ee 0x14ee67588228a5b) (w 0x14ec71584fd1cc1 0x1d8658f85a19046 0x14b42938e7f0966 0x18ec05686370c42)) (q (w 0x1a42296cbc50072 0x12cc58f8ceb1a12 0x207c28f82e905fa 0x3932174c0df0e36) (w 0x13b4272865319d6 0x26cc17e86911afe 0x222440f82e9110e 0x2f14296883f10f6))) (q (q (w 0x18ec05686370c42 0xc545ce42e98072 0x35cc28a452d85ae 0x194e58f866519d6) (w 0x14b4332c8210966 0x213416b86648e37 0xba401c8bc50e36 0x1b0c3cb87c68073)) (q (w 0x2c4a174c76f0ed6 0x225238dc2bf0ed2 0xa9a3b5c2d705a2 0x1e6606f826317a6) (w 0x1b0c4a685a50f8d 0x134c3bc87730d2a 0x204622287710912 0x2fbc36d806703c5)))) (q (q (q (w 0x1b0c14249b3818a 0x252417e877913b3 0x2f92581c1471022 0x109c21888530cda) (w 0x13cc41284c90a22 0x132606285271606 0x16ac5b582651741 0x1d941748a030f7a)) (q (w 0x9944774b9d8a3e 0x25ac3de8b6b0d4e 0x1f1a477c51f1406 0x1e44572c28515ca) (w 0x11a426988ef0e2e 0x147c4f68361173a 0x28b2477c5d7028e 0x185c3338a890d56))) (q (q (w 0x1ad4399835f11de 0x51c28f89ed06c2 0x22342db80c5088a 0xd8426480dd01b2) (w 0x16244f688d706be 0x12cc46886550a3e 0x149c0a382f71d06 0x314463887d088a)) (q (w 0x146a17bc039178a 0x134c401843d0966 0x12cc28c44c98ee2 0x13945f28803085e) (w 0x160c4f245b789da 0xe417b88cf0d57 0x13cc2db8d4a85ef 0x132601c80bf0992))))) (q (q (q (q (w 0x37c45782cd1c41 0xe417b88970992 0x1326062879885ef 0x2f9427e8d471abd) (w 0x20942598ceb163e 0xe417b86210c4a 0x41462e8a748073 0x1d4c36b87170e4a)) (q (w 0x222c45e826316d2 0x16642cd82db05a2 0xbde2228e21018a 0x22f441982d1117d) (w 0x38822dbc0d501be 0xbdc452479985ae 0xe446985b70f32 0x154c15086a685ef))) (q (q (w 0x1dcc3cf87ef0912 0x11a42698d4a8b6f 0x2da42db876509e6 0x11141318d8f0192) (w 0x16de2cc85970b36 0x1a3c1028b811065 0x229416b83151866 0x18ec49588bd0b6e)) (q (w 0x234c17b86210c6e 0x158201cc03910d2 0xdec1d942f78bca 0x159444b45b780aa) (w 0x1a9e2f2860e8acb 0x1e6629f8dad0a85 0x22fe1b881670a85 0x1842477c05d0ac5)))) (q (q (q (w 0x32841b48b390852 0x27962a0853f0cda 0x72a59cc2751b71 0x27924fbc9f7137e) (w 0x16ec5a58d770c52 0x2e063fa859e93cb 0x167e501896b0b3d 0x205a5ceca571121)) (q (w 0x1b241a24ba184b6 0x9ec16f8ba10d93 0x1f1a5e2c0390342 0x26344a68469179e) (w 0x16a41744bcf93ce 0x13d42698b0708d2 0x2044245851709ee 0x5bc16380d50242))) (q (q (w 0x19bc13a82fb1492 0x20e440b8bb7087a 0x23e449c82350676 0x24c40d082df0c7e) (w 0x38443b986f71282 0x111413d80c5179e 0x68413d82df0d92 0x2702090c039178a)) (q (w 0xac473446c9844a 0xe2428185630aba 0x20e427684e50fda 0x21cc19d86c913c2) (w 0x68413d82df0c7e 0x158a364c5230ada 0xcac1568bd380d6 0x15b429186c9068a))))))) (q (q (q (q (q (q (w 0x18fc5e28121124e 0x24c40d0827b05be 0x277440b41218072 0xd0c18f8e7d1186) (w 0x1b2643988f91272 0x295a090c0390242 0x4844eec8910072 0x30ec40b41218072)) (q (w 0xe443985731072 0x30ee0ba8b06978b 0x149c4398251102d 0x1a5421e8a4a84a3) (w 0x2fbc2698065102e 0x252525c0df0ee2 0x10f427284ed1996 0x332e03288171ae2))) (q (q (w 0xaa469684dd1875 0x26344ab895508d2 0x332c08286d90dae 0x292c27984f709ea) (w 0xc7c19d88390652 0x111405f8bc504a2 0x24c443988f91272 0x22ac16488c301be)) (q (w 0x242128c0390242 0x13b43f6807f010a 0x91421e89e109ca 0x21cc5f78065102e) (w 0x29a45c746d781be 0x2440548bb49497 0x974042812b0252 0x1fc1c484271496)))) (q (q (q (w 0xd1427284ed0fda 0x19b421387ec8153 0x275c62285170253 0x20e436b84f30152) (w 0xb2446181a1068a 0x2fc15d887313ca 0x2a62b68523117e 0x2a436bc3291071)) (q (w 0x249c2b685230576 0x24c4128803910e6 0x2a601c81211156 0x148c15d86d70685) (w 0xe44398e230ada 0x2b7c5f8883884a3 0x94236bcc3702d6 0x48445589310152))) (q (q (w 0x2a42054c1a10072 0x2a444882d50072 0x2a601c81211156 0x214c09183cb12ed) (w 0x158c2b385730462 0x18b4318848706fa 0x3541e282c709ee 0x13741b08dd5111a)) (q (w 0x11a423584d309ae 0x1c7c4f3895513e6 0x249c0a382850e2e 0x20e447c8939088a) (w 0x48649881930c7e 0x13cc3bc8ccb1a79 0x24e422289b30916 0x13f44bb425191f2))))) (q (q (q (q (w 0x354163812b0246 0x158c118837d04a2 0x149c2b685231382 0x2fc41c820d1156) (w 0xb7c09081930c7e 0x2e2417e8931067a 0x20e419481a11156 0x21cc18b8315017e)) (q (w 0x4845db83468243 0xc3c18b88390652 0x2e7401c80a910e6 0x2edc1a240a98072) (w 0x1a442e4866f09b6 0x1dc449384d30d2a 0x22ac06288731022 0x8c604288168243))) (q (q (w 0x13b43f685030256 0x20e4196873709ca 0xb7c439812101aa 0xe40d088ab0d92) (w 0xdf446a88168243 0xd74082848b00ca 0x2f3c4f686d90ee6 0x1644493851f028e)) (q (w 0x3140d08549088a 0x17bc21542519156 0x2b5440b837d048a 0x13b423487ed0eca) (w 0x152422284d309ca 0x145c2e3812889af 0x94426b86950d22 0x1fb2094c8ab018a)))) (q (q (q (w 0x1cdc27284ed0462 0x175c09480d50256 0xcb41a28ba11282 0xb7c09084f31072) (w 0x22ac0d088730d92 0x5dc26441218072 0x134c12389e08253 0x250405f8bb9068a)) (q (w 0xaa42a9831f0bae 0x1dd430d872d0f46 0x11144a482b90ef2 0x5dc06f803910e6) (w 0xaa434e85528463 0x1dbc3b2872d1406 0x11a42698e7084a3 0x37c222851f04a2))) (q (q (w 0x2792128c4f302ee 0x27e43db42b98afe 0x186c1a2823509ae 0x1cac15482a7063e) (w 0x249c15c89410bae 0x13cc41c80bf04a2 0x24e406f81770462 0x8c601c887311f2)) (q (w 0x9460b184db0685 0x30dc0d088730dae 0xb241378ac90072 0x48401c82311186) (w 0x3ee16780fa8243 0x2e72118cb3509b5 0x48605480390242 0x28b2264cb031365)))))) (q (q (q (q (q (w 0x1c7c4aa89f303ba 0xa141b0835f0e2e 0x111428f814713da 0x135e21d8c2e83bb) (w 0x205c2e3843d19cd 0x134c1ae81691732 0x28bc234846b0046 0x249c0f1871f13e6)) (q (w 0x3645bb833d03ba 0x111426480d501ba 0x4a446181a1062e 0x22ac4398b89041a) (w 0x20e449c88f905fa 0x2eca06cc315017e 0x249c344868b028e 0x111465084d718a6))) (q (q (w 0xc54455830f10e6 0x99c3348a8a8253 0x25543cb88a71bbe 0xd7c38b871d13ce) (w 0x51c4f6828506c2 0x35aa0eec4450a3e 0x77436d81e302f2 0x205a0eec5d7088a)) (q (w 0x77406a812b0106 0x13dc27a81291282 0x20e419480d909e6 0x21cc5c4820d062e) (w 0xbf418a80bf1156 0x2a4090893911f2 0x2a601c89dd0072 0x353a06cce6d0689)))) (q (q (q (w 0x140544121865a 0x4a610681e28153 0x9420eecd771941 0xe2417b4251862a) (w 0x13261b48a3c85ef 0x236226ec4290d4d 0xe601c80a9000a 0x1a54054c5c303d1)) (q (w 0x1a44314866f18fa 0x170c0fd86088d13 0x1a9e2f28d6c8c13 0x37da2f4c5e90c0d) (w 0x15a467e46c982de 0x1b6658b8d208daf 0x354236dc6371d05 0xcc43e14737884e))) (q (q (w 0x1bdc3b98a5e8eeb 0x1dce27e8caa8def 0x394a0c1ca050305 0x8042a247798326) (w 0x9fe0a0827e8f6f 0x117a3bcc63f0ef1 0x1e4c17d80af099e 0xf41f940af84ea)) (q (w 0xfce2538de0807b 0x355222fc4a111e5 0x15cc17b44cf8afe 0x1e4e09e8ace85ef) (w 0x2e52353c5730d4d 0xd3c046435186a2 0x27e135809e811b 0x4b23e1c13b15a5))))) (q (q (q (q (w 0xb5410d412d85aa 0x14a616a85288437 0x33ea084c0170211 0xb3c4ef4811826e) (w 0x229e14d88f0911b 0x321246ac34f160d 0x16546f248f18b2a 0xd3e1a78dee91e7)) (q (w 0x113a108c17b0421 0x30846ef444f828e 0x8244dd85ce9293 0xfc432e85390d22) (w 0x1a34257862508ee 0x25de574862109d6 0x14a204fc44d013d 0xb642024529862a))) (q (q (w 0x27761848aa89367 0xeba422c58d1089 0x13cc73149df86fa 0x13f4272851093cb) (w 0x28b608d846e940b 0x1a4434a866f0151 0x280c37d844e8153 0x28f631d8e80945f)) (q (w 0xb1a1a7c34f0aa9 0x298a2aac6210c5a 0x175c0464a5f89fa 0x7dc2fe4a638bb6) (w 0x10c421380149523 0x2b3e08582fa9553 0xbdc26e82210331 0xe0424742218ae6)))) (q (q (q (w 0x3c1108014891f 0x3dc30d8a9695a7 0x32745d540f781be 0x13f428a4b0382ee) (w 0x18c41604b0789ca 0x371c36b4b178c46 0x2f5c0f44b358a46 0x7c4144b779466)) (q (w 0x2e563148690971f 0x2b925cec4f70119 0x2b960a389e7129a 0x24325d9c9e71b6d) (w 0x19b44294bb58db6 0x1e6401f8cf09773 0x15b41b68a29095a 0x2cd44e64bc58a46))) (q (q (w 0x144a59ac5690b76 0x1bc61e4bcf885e 0x15dc6e18bb497af 0xb444bb4bb58c6e) (w 0x227444a889717df 0x2ed601c8bb4985f 0x11fa2f3c5e70c1d 0xde45518c3b807e)) (q (w 0x31f627587f8987b 0x20e458f8a5f0a29 0xd1412289e0990b 0x13ac2568c84993b) (w 0xe4673c90d1997 0x4a45c44bb5976a 0x4e4161412985fa 0xe445eb4cfb8276)))))))) (q (q (q (q (q (q (w 0x9841634bd7832e 0x3426531805899fb 0xa0426d819319f9 0x18fc17e83171712) (w 0x1f6c18f854a99fb 0x1a3417e82c10cbe 0x172446b8d1b1c12 0x2b940f588cf166a)) (q (w 0x234c41284eb0eea 0x1b0c3e688cb118e 0x33ec3e5896b0fae 0xb8e31f864305c6) (w 0xb8a25dc1450975 0x19243eb86dd106a 0x225c5da80d50072 0x1dd62568c1c85c7))) (q (q (w 0x99c4b18b9d0915 0xe446547db8c3a 0x51c2798812966b 0x2f1421e88cf0a26) (w 0x2cd440184eb095a 0xb8c3e589550d86 0x225c5da86490fae 0x4aa171c8af10fa)) (q (w 0x36ca409c503010a 0x240a59ac4e509da 0xd142e382351c5a 0x1e1a5cec8830d2a) (w 0x2e7467e801d0026 0x35c427e8db317ae 0x20241968813166a 0x227406a81011056)))) (q (q (q (w 0xe7450b41018072 0x25e42fe85d50aba 0x15b42a085430b4a 0x51c0d489030a46) (w 0x2024141843d027e 0x40408280690fb6 0x19d444e8883106a 0x1f5c36186fd0dba)) (q (w 0x1f4c3dc87cb12aa 0x18fc01c85490c92 0x148c2b68a288203 0x27840c9855492f3) (w 0x15525cec3450d22 0x15563488b9d0272 0x33f409d8139058d 0x20ba2aac63f0aaa))) (q (q (w 0x346c2d285c91766 0xc9c40e8b8903d2 0x3542aa832d0656 0x2f144064b9d89d6) (w 0x1f6c14181470eea 0x15245ce810500d2 0x194a3edc83509d6 0x1ffa329c821095a)) (q (w 0x1f6e27587db0eea 0x3542aa832d103d 0x13ac64e87fc973b 0x7b43004c1d907e) (w 0x1f64447842303ea 0x1ff40258d690a2e 0x18744b1848b09e6 0x2e241408285041a))))) (q (q (q (q (w 0x33fc0118c1d05fa 0x222c43f832d0aaa 0x207c2758b9d107e 0x1f6c43c8b9d020a) (w 0x1f5c36186dd0f9a 0x1f4c3dc87cb12aa 0x2ed408084eb0c92 0x2b4094410185c6)) (q (w 0xd22094c8bd108e 0x4a42aac3431cea 0x22d416f883509d6 0x40443d8895108e) (w 0x1f5c36e86c305c6 0x2ed432180390c92 0x4a66da81c68203 0x162111c22303d1))) (q (q (w 0x13bc3f642e38baa 0x23623ecc62b0cda 0x15e46e147db8ece 0x230c45a85798c6e) (w 0x1f6e08080390fb6 0x1d9c439829f1071 0xb6c3e04767859e 0x1f6c3b388c30f83)) (q (w 0x58455147678202 0x105c09447db8a46 0x2574141884f027e 0x4a60c682610c62) (w 0x2576314813d1ba5 0x145c2b086051951 0x194279837d038e 0x187408289630916)))) (q (q (q (w 0x2d4c03b83568c0b 0x18c413b8129109e 0x213a094c63f0276 0x242427c35b06ae) (w 0x47c2e78dd907f2 0x19bc17d86930216 0x20c68781c68217 0x42e08581e90482)) (q (w 0xabc19881591a15 0x47e07680e7109e 0x18220e3c20103d1 0x18fc73782c714e2) (w 0x90406a86048483 0xa141308617027e 0x18fc34482fd0502 0x1ac4ed4241831a))) (q (q (w 0x1de418f8dd312ba 0x4a40c6863f058e 0x1f2c4aa896b0482 0xe446584eb0dba) (w 0x19243eb86c31096 0x212c085880280d7 0x934401410b89d6 0x12c046410b8216)) (q (w 0x99c4b1848b09ee 0x42c17e82810c3a 0x194011811f0fb6 0x3b407381050f12) (w 0x904094806b01aa 0x13ac425818d0a92 0x1b0c36e80391196 0x1f2c4b589550fae)))))) (q (q (q (q (w 0x1d9c44b88250c92 0x1ae080857b0202 0xb3c44681210f85 0x404240863f00d6) (w 0x236256876080d7 0x1ae0358039116a 0xa02080c275058d 0x34141eb410b84ca)) (q (w 0x25ac58c86490baa 0x37c4ab82b501be 0x2fa2090cb71023f 0x2da43674129889a) (w 0x6045f486eb089a 0x9c55081f305ca 0xa9c6538d3f042a 0x1b7436189551c32))) (q (q (w 0x19243eb87cb0e5a 0xa6c05682631386 0x1b2402c424181be 0xe4329889c849b) (w 0x11fc22b80d0856b 0xdb425684eb1a22 0x270c62e824085f7 0x329c15a80df04c6)) (q (w 0x15243eb872d0dba 0x232a1fcc06b0c92 0x4a22bcc8d90af2 0x374460b84890646) (w 0x37c14d80ad12aa 0xe41fc85788253 0xe43e08ce68af3 0x249a2bcc3f90af2)))) (w 0x1c944f38bc51c0a 0x224401c890d04c6 0xc0b 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8120885333),(3,4612235516961259929653),(4,9150409306713055330424),(5,7859141737249454235781),(6,93695846661227923003334678),(8,1040450275608092819),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,80274013601924),(21,1333091880732368901),(24,7674764365755724210318),(27,1044953874766020741),(28,16979255381),(29,98967322140813),(30,13221855373),(44,14094852763866106617878),(53,9335092931772841115668),(69,71335183677961894102401192),(70,139102516592694),(71,544965794837348374),(79,15827698258648691277843),(84,9335137989766126354594),(86,1491011),(87,5071174397523272421231499501068471),(88,7748447747163028619411),(108,76472675527316921807872162),(112,1396163717401862163),(113,13209409044479287418887),(123,3800421137436423675942),(124,117659959279767),(125,9334921796641772290207),(126,7121271971551890391199),(128,9076653871010919268502),(129,262474118076930293647676858374),(132,986375739636080784),(133,1387141674538803220),(135,122060556402893),(136,563016481458937918),(143,124830151204858703735406647),(144,8560329648241446993975),(148,1022569303526504009374862721028),(150,8449478080004202184840),(151,8892393620598848618670),(152,544969643463712806),(153,218259904036963),(154,1085486271881797777),(168,10773132750418941878276),(169,10773348923201055662084),(170,732948758531360015135107252228),(180,810742502202318980),(181,1026915284316102788),(182,1026919682631049348),(191,10846928735012546469894),(192,10847144907794660253702),(193,252559717282696764445979361284),(204,819750800968704134),(205,1035927981531660455),(206,1035923583082487942),(207,1035927981531652230),(216,1085495068042248388),(218,15385134050510213890067),(219,12617996332616565317651),(227,851282595832701090),(234,1806001728584532012),(238,76473450452699253461885090),(241,6247244621162532862840330308976646),(243,869298094524063793),(244,102266259734690),(255,130305081458861),(261,138554573168781),(264,13209264929289064030255),(267,1396146124410445839),(269,1139516820744904866),(271,128452426897000134244352014),(272,8892371088853595127942),(273,860289795288826018),(278,8892393607403165581487),(280,76471679394125893476884642),(281,136904768422071),(286,4132548085960566751276),(288,36573769570976976991485972),(294,7748727289708029658852625431715862),(295,1085469776657326242),(296,626466878002847332019993878690),(310,76472970796820940098805928),(316,837769598330101906),(319,11363464594523139973161),(323,1612380483202375750),(327,1657386791655301168),(335,9334921797191528104095),(346,139100301221940),(348,9335137994714264338594),(349,9335097462319832539309),(350,855785096552431766),(354,93091900287288364071419924),(369,14094852834784606609430),(372,12581165902558564524052),(375,16712007895),(377,119859586490514),(379,132506654990502),(380,9076770979996205965462),(381,1139536614101778564),(398,138551150149807),(404,869299742987010207),(408,860288145685758111),(410,67102467358087024028598414),(421,80273342496835),(423,59485103001838242485684987619474292740),(424,32039670540121858879045636),(425,216060880781411),(426,887298196832829572),(427,896305396087570564),(428,950348591616016516),(429,124804368744580),(433,1459212463857246212),(434,1459221259950268420),(445,1026937276964839556),(449,1468220762757849094),(450,1468229558850871302),(460,1035945575865442438),(466,2535563671855190644037171483623468),(468,1261054628464869384),(482,15053020595190753755202),(484,923326993851793540),(486,7342691439533838475398),(487,932334193106534532),(489,103374594950228149008785430),(490,986377388634980484),(491,1697904892972613687),(492,119860593524899),(505,15503941847),(508,9335092931775123087380),(514,16711614633),(515,8377581055865370199753447348756550),(517,1121531561642492073),(518,8560320693277451485382),(520,14765719759),(533,8781650092015765151889),(538,972890232742617221),(543,125908511531156),(551,7261835529744121302002566739337220),(552,15052948535398095282194),(559,139102651064453),(561,126035018141782973071532082),(562,972890232742543493),(569,8892393620597305114799),(583,103366958029716177836752903),(587,999917878962077846),(590,14430101654),(605,6004321182253595136336352428212229),(609,124826092304153396034289690),(611,138555311235258),(612,1139538264443338957),(614,139102718107836),(615,132506520756388),(619,139104396026032),(621,869299743725289634),(622,1085495069048955056),(631,1139529467276443853),(656,224307217989731),(658,15436906723),(660,139101174407337),(662,76473745681688467896443048),(669,118761148825654),(670,9076870067985174962342),(677,1720442135448633391),(679,1085494518286434500),(682,9335043399330544681122),(684,125908847091925),(688,1071984270166769830),(690,1139547611097202740),(693,122060556402833),(696,136905372786904),(700,9335092931778344312852),(713,1085498367919128721),(718,1612356293946564646),(719,1860048775423967270),(720,1139529466672234550),(721,544986686229504053),(730,13429734148748914294828),(731,4706083592785844875714312574918788),(732,13429788191944442740780),(741,8449626711987856973988),(743,1080994217999302828),(744,1135039063399170220),(745,1135037413527748780),(748,13208377720165357772847),(753,13503521126143398363182),(755,8892375605649106927791),(756,8892393620597372477615),(758,131957436235982),(759,131957436235950),(760,131957436039342),(761,131407076245678),(764,17613609726801645310645872814238875652),(770,423353306315623710924543234516189738082324),(773,8855513637750068994198),(783,139102651064525),(807,139102651064516),(808,107599010140683813456879657),(811,1121531562514907305),(817,1711436585126060123),(818,139104932495412),(821,68629671273067622827868845546506887190),(825,138555311210682),(832,1711436585126035516),(834,37782916823603376103587876),(843,1022660578126969299812276125746),(851,1108018014988288207),(852,1751936540138848260),(853,16712122597),(854,1769950938648330244),(855,1787965337157812228),(856,1711436586065559605),(857,1751958533056086060),(858,1823994134176776196),(859,3318039),(860,1842008532686258180),(861,1878069770868924493),(862,15385147558008749203476),(863,1612345298024652847),(864,68725181440053),(865,3547445),(866,1391642524783001622),(867,2435150371610964312068),(869,1544796801508032550),(870,3318029),(871,1769972931565568044),(872,3186967),(873,1715933587817988144),(874,3350807),(875,1085497268072390820),(876,34156213174254881670037540),(877,2040039),(878,3547417),(879,3547421),(881,3219749),(882,3252517),(884,3350821),(886,3252519),(887,3285287),(889,1080983771363786864),(891,15348082927576656674823),(892,14765719633),(893,3481897),(894,3547433),(895,262462330902642123870004674578),(896,14905446623357811671084),(897,1783483730447679532),(898,14352044320389790793794),(899,1819512527466643500),(900,1842030525603495980),(901,14499618272979467206722),(904,14942340130748496445506),(905,14757823148216879308818),(906,125359158239381),(908,9224480046622218576019),(909,4990042273254063605149242020479144),(912,14056905428455328612372),(913,1121531561642565815),(915,3137847),(917,770030744659466993303550083092),(918,3547447),(922,3350847),(923,120960776265887),(924,118211795656837),(926,106115624304689),(927,3318085),(929,3800484172986658979881),(931,3252551),(932,3318087),(934,14429708423),(935,3318111),(936,14610298737421724516418),(937,1878068121400131634),(938,1896082519909613618),(939,11363649242107861958661),(940,13577884562641187070032),(945,130857387729111),(948,869298094524981415),(949,1121502422502916148),(950,1531274456545517588),(952,3468402264857574031380),(953,8855441571360877568112),(954,14765695121),(955,3514711),(957,80273342496875),(960,756685010740740136),(961,1026900988382969956),(963,954843394345042004),(964,105562915258500),(965,1134987379439861884),(966,1080944183911415920),(967,963850593599782998),(969,1139536611148849264),(970,3449189),(971,3481957),(972,626467786025566774630070681732),(974,20771479608898944531284343423091736617),(976,3449191),(977,3481959),(981,2271899778577775274351287710793772),(983,819735405523927094),(984,1652879341253935148),(987,8707894651363545030829),(988,3481969),(989,1035908187637710950),(990,1860053722890649650),(991,810728206269186100),(994,37783101318059662709923844),(995,107605761626495690282967060),(996,15385039458423552778281),(999,563017031751532604),(1000,1139527814585942150),(1004,76473819473161766634635384),(1005,8560329707623531487365),(1007,8191183131675536384150),(1008,132506520821896),(1013,1724940787072729168),(1014,1117012568181407864),(1017,574473699359187614263772512390),(1020,16175038677),(1021,4612194980714644938793),(1026,9076798003793396162710),(1027,8560329705973257527462),(1032,869295894964773023),(1033,932349587141869713),(1037,136903694672041),(1044,86871217586308),(1050,1261055727171174407),(1054,1085497268139303088),(1056,1657386792527462447),(1058,626470505997935415904483877033),(1060,119997324875349309469900804),(1062,16711983288),(1065,9335178533160573698252),(1066,132506051084433),(1068,1616859344019447902),(1070,1139529467276435661),(1072,14765711567),(1074,15053034108739421585474),(1075,7969952807730374049939),(1077,9335133490566424862868),(1078,1085473625350774946),(1080,307042076661112988414421516332),(1082,4612235513113841639501),(1088,544968543817842708),(1094,1139516820879122594),(1101,544968543952085012),(1107,534855084039827981211637301380),(1112,68727597662261),(1113,828761848245551251),(1119,1044961022799421573),(1124,1085486270741029000),(1130,32040297760945562395926534),(1135,37783101291044110716018729),(1137,1080990366486618164),(1139,9335137994716076343465),(1141,8412584593506855805028),(1142,9335097462319832473769),(1143,74357498236005667501695111),(1144,309519165997544756919495245870),(1145,279807395833728110513388732462),(1147,1391671665264181284),(1149,1116972980930379896),(1151,1391679912071176228),(1156,14094852772111974023247),(1163,13614260143428863828028),(1169,210015110160455),(1174,1022594089789443674375459627090),(1179,1261030437128667143),(1181,92914571714612),(1183,103374594950219899986845703),(1187,210015110283326),(1188,59152937974807478921969944492704645156),(1189,210013029818430),(1190,3416421),(1191,34156213174253781957345348),(1192,1387155418501308469),(1193,1387155418501275701),(1194,3383639),(1195,3383607),(1196,3416445),(1197,51509734935509093791522631834990166022),(1199,1720443784716410942),(1200,122609238179892),(1202,626472923960273126203630182548),(1203,1396149973036736534),(1204,1531274456680013844),(1205,3383679),(1206,3137917),(1207,972894631594729605),(1208,563017030879060050),(1209,4612194981816908349520),(1210,169328817643570),(1211,139104932765880),(1212,127008962683044),(1213,1612349146651205702),(1214,119309897498708),(1215,3137657),(1216,12950091770787864870978),(1217,3121461),(1218,4501514520123564343376),(1219,990910679572062229),(1220,136903694680233),(1221,626473526762809314453939830934),(1222,3416405),(1223,69822255308815611368489092),(1224,9076843046387410722982),(1225,7932955736791659724950),(1226,1337598229742911508),(1227,1040450275608510614),(1228,210015110414430),(1229,14647012054641986838534),(1230,3449173),(1231,1724939137335443526),(1232,940942028867029695485570678852),(1233,968383332164452484),(1234,118761551708365),(1235,3407993),(1236,2531449),(1237,2793593),(1238,1121518367436087431),(1239,517249969098023311461261407400700556984364),(1240,210015110414398),(1241,16711590057),(1242,4990022473165680938140083596443780),(1243,8389304373),(1244,3121511),(1245,136905372639416),(1246,3910993502292410744876),(1247,869296994543542434),(1248,8781695141208258961583),(1249,544965795038658580),(1250,10957829906074121445417),(1251,1387138925356941332),(1252,4612194981816908103728),(1253,34156213174254881468891184),(1254,1139543212245614780),(1255,262470492037476332793191841836),(1256,16711868600),(1257,1121515067424563381),(1258,959370087072440467),(1259,1139548159443738805),(1260,1950091627557322772),(1262,229256563695669),(1263,1044953874766004295),(1264,9335043396581027332258),(1265,1720437186975481918),(1266,16712081503),(1267,3416373),(1268,1139543211641512124),(1269,1535760461839237140),(1270,30528992889958886600376340),(1271,6247705145132758223098010373619716),(1272,7010591510958125162646),(1273,3514709),(1274,72846340790327503502999688),(1275,70124818818631641123307656),(1276,139102986403949),(1277,3449209),(1278,74357830281905344559308966),(1279,1031445275444158612),(1280,131407076245681),(1281,3383655),(1282,1139531116745195679),(1283,9335137999664684245200),(1284,9334921797192467628177),(1285,210013029646387),(1286,9335115471769868869828),(1287,1531270607113969684),(1288,1040432680804884615),(1289,131407076188334),(1290,8892402627796627202245),(1291,118761216073925),(1292,1860047126156558406),(1293,7932928714643804045462),(1294,968375085894385718),(1295,8892199939422498898056),(1296,68727597662268),(1297,1391681012522254396),(1298,208915598639164),(1299,208915598770236),(1300,1044961022799683748),(1301,9076816018191838306482),(1302,1531270607114051604),(1303,8621046651157975999391358970568708),(1304,76171182117838041390874820),(1305,1139514621721690274),(1306,1387141674270367780),(1307,74357498236005667501957255),(1308,13909408048608216727629),(1309,828762948898160788),(1310,16711688375),(1311,108210298332287599078989862),(1312,1396149973036736550),(1313,1603336997177827369),(1314,4706086072895540253909463344054357),(1315,8560262142083107790981),(1316,10920927384338698674214),(1317,70126220825229387655159983),(1318,208915598770268),(1319,1531278304836354068),(1320,9335160511064878760114),(1321,1531274456545771573),(1322,13134568224770857803817),(1323,136350783955029),(1324,8855464076159572877366),(1325,76171219038349435975893196),(1326,136904768676053),(1327,1117015316825890936),(1328,74356059178275094828253334),(1329,4169464099250867585028),(1330,1720497661390233703),(1331,13909259409475521249300),(1332,106115489980583),(1333,14020088513049064480837),(1334,1531305793096949828),(1335,846777897297813668),(1337,945844527621631437004631547953),(1338,1387155418165714980),(1339,1711498158918287452),(1340,169328347856932),(1341,37783433354950489835978772),(1342,114860497212369227316109332),(1343,1603349094557589572),(1344,869298644079460514),(1345,186923151433810),(1346,1121499673590669445),(1347,828761849185280148),(1348,1387155418031472676),(1349,36875853429412795251048468),(1350,1121499673590669476),(1351,262463237744594295481530769412),(1352,13577312605485356417069),(1353,3210116313280386867236),(1354,869299194035675185),(1355,26297162157928486757777430),(1356,8855306451275885043824),(1357,1121513967375269942),(1358,1396146124611698710),(1359,1121531562716471480),(1361,8560320698775009263749),(1362,15385147574504980783196),(1363,1711436584052031539),(1364,14631444613),(1365,1040437078246473768),(1366,999886538451083406),(1367,14020088513050473963612),(1368,1108007568553975958),(1369,1108009767241474203),(1370,14020088513050473570349),(1371,138551351550127),(1372,4612194984565821653040),(1373,1400652473018236948),(1374,136904768413877),(1375,120960709165215),(1376,1044961022799618212),(1377,14021128846212858257453),(1378,1044961022799282285),(1379,8560262142083107954821),(1380,846777897163571333),(1381,8412562077158187901096),(1382,68725315903548),(1383,75565944255605904046964895),(1384,66498779220541854063067284),(1385,72846304009440342756884613),(1386,15237506057473788264470),(1387,7121298997548305105041),(1388,1333088032240345093),(1389,186925366042709),(1390,76473745600617077198487733),(1391,1139511872942645421),(1392,1720442135448969310),(1393,1531292598487629844),(1394,126039851738173835412054036),(1395,76473745654667421699965096),(1396,136905708183736),(1397,117658348609669),(1398,136348636741672),(1399,9076770979996205965510),(1400,1108005919353659590),(1401,972895730301067411),(1402,15385147566807594008612),(1403,68725181661244),(1404,869298644079460476),(1405,1612350795918393382),(1406,4612194981816908087334),(1407,1121531562515169464),(1408,136905708314808),(1409,34155954888290109269286934),(1410,76472970675218802156044450),(1411,139102919524511),(1412,131957435981998),(1413,33551491928950896100589612),(1414,10773132750418941878293),(1415,262473513614020486333089488900),(1416,4464566959640202780692),(1417,609136019573626447386241253544),(1418,4612194981816907989030),(1419,1022421581367271574),(1420,14093857468346309992470),(1421,1657386792527913008),(1422,14765719757),(1423,16980312269),(1424,122608365314169),(1425,139104999669869),(1426,8892199941622528753823),(1427,132506051084495),(1428,118761685909663),(1429,132505648423119),(1430,14020088513050473963580),(1431,869299194036609191),(1432,7121271974299998347409),(1433,7121289990347775271057),(1434,1139532215988371540),(1435,8892199941622528925858),(1436,8523251548799699968166),(1437,1603336999258267693),(1438,68727597604924),(1439,423388948346871830),(1440,1139548157295894663),(1441,1747442840008957956),(1442,68727597678654),(1443,7674714824508743729288),(1444,846777897163235461),(1445,1139548160853319868),(1446,1080990368634101844),(1447,1035945576267300947),(1448,70124486732196270763475077),(1449,9076843046387410083975),(1450,596756620140138458204071272617),(1451,1022420481855627428),(1452,118210386124854),(1453,132507124932784),(1454,986407080079966358),(1455,106115220627517),(1456,544982288719904821),(1457,1085473625417883821),(1458,8449437547608159715461),(1459,9076626847213997645974),(1461,1612349146651205670),(1462,8523251547150365376687),(1463,8523251547150365401238),(1465,8560329700476370092167),(1466,1715940185089040446),(1467,9335043392732535292066),(1468,1612345298226036774),(1469,103912238424149),(1470,14631444615),(1471,1134975833695150165),(1472,15939599230480971186214),(1473,1139529467276443796),(1474,1085495068914893005),(1475,14765719647),(1476,1139516821281816738),(1477,1531292598487629877),(1478,9076870068535266418886),(1479,8043708269821393158276),(1480,16712081592),(1481,972891881875767367),(1482,139103456428220),(1483,1130533264211607716),(1484,9335115476717939490980),(1485,1080994217999302821),(1487,15384967400829514850324),(1488,1117025211692490872),(1489,210013029621815),(1490,1333157309995941929),(1491,869296994543485073),(1492,1787965339640979460),(1493,13208377720165559099433),(1494,13208364209366676987945),(1495,14094969864054763257903),(1496,202317723689008),(1497,15385071001762416369684),(1499,1116998822943662200),(1500,9335133490566693347532),(1501,3689691126247949647876),(1502,136904768684247),(1503,2150190453584401461496005454520324),(1504,9224480048822248685746),(1505,25994783133581884581265412),(1507,170428463505427),(1508,968380035039142047),(1509,9150553440594842026038),(1510,262460819671553603842240454660),(1511,999920078052515985),(1512,869298094457921700),(1513,74357793388417197140197542),(1514,1711436585126027349),(1515,8523220008206863573127),(1516,881511234947531170359544152068),(1517,1612350795918647334),(1518,13208332681418425950249),(1519,186923352809557),(1520,9150589481488032718968),(1521,1612350795918647366),(1522,119860593524928),(1523,1720545485649223727),(1525,1531345375045763092),(1526,1432212305697226798),(1527,1139547609218162871),(1528,7121289989799294664863),(1529,9076667383459068944534),(1530,202317723689040),(1531,139101979844796),(1532,118210386387095),(1533,13134644792563942072388),(1534,1603420021110743107),(1535,13577312605488510509093),(1536,1711436585461653564),(1537,208915598762076),(1538,1711436584052031547),(1539,208915598639163),(1540,1711436585461579821),(1541,229256563884124),(1542,1711436585461653596),(1543,9150553421901131186296),(1544,210014908588079),(1545,70126147164355531113824388),(1546,623994323909329235073576706212),(1547,15237433991081509568534),(1548,3911115112128344326210),(1549,1040453574210543826),(1551,1139516820879220884),(1552,195720251220004),(1553,11437229051170506792998),(1554,1612345298024325127),(1555,188022327394323),(1556,810742502202318997),(1557,544994935452770340),(1558,6896281739058667973788143892611076),(1559,9335173996565932458036),(1560,2302073),(1561,1112492474403037348),(1562,1603340847884836932),(1563,1139516820879220900),(1564,89462835188956368241614856),(1565,8117540287062857785477),(1566,70126147164368727669645445),(1567,9335043399330074755220),(1568,25636462686),(1569,210013029638203),(1570,1139538264443289805),(1571,8560320698774741164228),(1572,1603406269162233892),(1573,139104999932013),(1574,14020088513049668231213),(1575,108312969494662),(1576,30528992813381748808515604),(1577,16175055068),(1578,14610330271413866733609),(1579,1026940575633997924),(1580,1333121018260430853),(1581,127008023158934),(1583,7932969250889076744342),(1584,76170185763930494244798588),(1585,544961945942654984),(1586,1387212592636117012),(1587,74356870862035935812698271),(1588,972895723387936791),(1589,9076798002144061317270),(1590,195720251220036),(1591,210014103388219),(1592,544996034964373542),(1593,2941049),(1594,8043748802220791185540),(1595,15053047628335000698926),(1596,12064648055249806393410),(1597,1085495067505197165),(1598,16980517077),(1599,981902380337037398),(1600,972895731106373767),(1601,1387177408666705956),(1602,1139547059932299384),(1603,1396149973305188374),(1604,67103426624814251014021262),(1605,1085473625820594321),(1606,13208332683068297371689),(1607,127008492937429),(1608,210022760923230),(1609,999917878961037335),(1610,8892371093803612373128),(1611,76171587928187214358814888),(1612,139104060145851),(1613,1396149423549374502),(1615,1121517267924459668),(1616,1085473625552068770),(1617,103366442524835),(1618,954869236224139348),(1619,1261055728110698504),(1621,1080983771162443888),(1622,13134568224772871299149),(1623,7859209291242790887558),(1624,1139543211641315501),(1625,8560262142083711697029),(1626,609136625549358428175966994566),(1627,70126110225840185393381574),(1628,7969952822025031950483),(1629,70126147096801536703266948),(1630,911232080909486138256526188585),(1631,115154353777909426801123369),(1632,999917878961954951),(1633,69823657410009289765077124),(1634,66801010733996155004666020),(1635,132506051117269),(1636,186925366026322),(1637,139104865656952),(1638,1085495068042231944),(1639,1468220762757849127),(1640,11437445226701466550279),(1641,421967749342159459622661963987299036446724),(1642,1612345298024800335),(1643,936845489248256133),(1644,881501563282706316697627066372),(1645,1531279404817883141),(1646,563016480049487932),(1647,534854480019739119655786397847),(1648,981902380739747991),(1649,14315177864286972772396),(1650,8892375604550803300525),(1652,14899937487),(1653,14497210527),(1654,8154397711225463095432),(1655,1035950524204638342),(1656,1139529467276329108),(1657,1139548160853319900),(1658,1400686560898859058),(1659,8892375604549595537584),(1660,9335137996365948010660),(1663,6752265023136403062824),(1664,8117526753722108256404),(1665,1085484621473587336),(1667,1720437186371412047),(1668,63477573662617043647751899495975141380),(1670,136904567349432),(1672,125908847075538),(1673,1657386792527716400),(1674,1540282755446358035),(1675,1860038328989442086),(1676,1035925232349929606),(1677,139104060350652),(1678,132506990739632),(1679,4501501006575768682534),(1680,1603340847884836900),(1681,68727597809726),(1682,122060556402895),(1683,1396163716931960851),(1684,16175055064),(1685,1531276106215890964),(1686,1540278906820018231),(1687,74962182511230070920511590),(1688,66526292500535),(1689,1135032458544029763),(1690,66526158282805),(1691,11363442076524398936069),(1692,15385147574503101579341),(1693,2547833),(1695,1387141674270367764),(1696,563012082606710825),(1697,990910679573217413),(1698,1400676115538296870),(1700,7268863942938726662278),(1702,544996034964373574),(1703,1107989974287311011),(1704,990910679237648543),(1705,1535760461839351828),(1707,7932955736241568268438),(1708,9076748448252428738710),(1709,1139529467276443844),(1710,252559716987521837668862337028),(1712,1062977070777933988),(1713,544994935318528068),(1714,132506051117271),(1715,66527702065219),(1716,132506051117201),(1719,1387137825308483604),(1720,14899970193),(1721,1139532215585505332),(1722,108202919603130168215150629),(1723,1139543212245352635),(1724,106115221553215),(1725,119860593524880),(1726,14563614787),(1728,186922681524277),(1729,196828688343107),(1730,7969952820925654245509),(1731,1031443076219551892),(1732,8539926918379562255679575762018345),(1733,1139547609218302100),(1734,122060287893649),(1736,7121267464103569645718),(1737,32644797613767974375989252),(1738,103374594981762691779313686),(1739,13208364209364596613161),(1740,9076798002144061571207),(1741,1080994217999245484),(1742,196820165517379),(1743,1657386790648406055),(1744,120960775348305),(1745,1860091657854001255),(1746,12080816263),(1747,1387177408398270484),(1748,69218973125759544209850500),(1749,65289853518029061671239812),(1751,1031443076219043987),(1752,1040457421158686884),(1753,981901280825409620),(1754,131957436039345),(1756,8523251547150365376678),(1757,72241878047170970334658756),(1758,4464598510126361813012),(1759,1085497268072390852),(1760,262470492037476332793527459884),(1761,136905708339413),(1762,2150158270771006118243477641109550),(1764,98530332310453589293457414),(1765,1040457421293019305),(1766,1607890078721253479),(1767,103374594981762692249214998),(1768,1860038328989499447),(1771,13909236889828251287559),(1773,999917878961578119),(1774,121504424468540),(1777,210014103625815),(1779,262472003526792244406432153644),(1780,124826092322162295106363431),(1781,1071983720276615337),(1782,8412679160296561352741),(1784,51177306242105847302383458256748167174),(1785,262460819745340580137078677510),(1786,1720435536634175550),(1788,124833028351988749761298454),(1789,130881457479341079802462230),(1790,13909340484164552802326),(1791,549495783079452719),(1792,999917878961954963),(1793,981897982156111924),(1794,11363649242107862130708),(1795,11363649243207575085076),(1797,7010591510957521100935),(1798,13577312605488510918735),(1799,1697924137312157775),(1801,8117540287063663362181),(1802,10920936388789107236900),(1803,1062975421309165732),(1804,1396163717401862197),(1805,2535603291982257610035363467460649),(1806,68727597293607),(1807,11363649245956354228265),(1808,16712122552),(1810,1720443784716410974),(1811,14020088513050474020965),(1812,126033652911562739270451205),(1815,1135026966690889852),(1816,138553096544380),(1817,1112516666678870180),(1818,990910129817387167),(1819,10920936392637465042952),(1820,1531292598890307652),(1821,277331515939669825596911108140),(1822,11437481277489053745174),(1823,1035947774888738918),(1824,13134536697925339521029),(1825,7969930297429825233041),(1826,1035927981732978822),(1827,1085473625350676639),(1828,9297983259302731743356),(1829,12544204851622588293140),(1830,981897982156013608),(1831,102762421355449467036540948),(1832,8523224525001905701000),(1834,1603338098971279396),(1835,132506990280873),(1836,132505916866765),(1837,1031427681043259561),(1838,563009332754137141),(1839,132507124498601),(1840,981897982156128310),(1841,16712081630),(1842,1044936280432255139),(1843,16711688361),(1845,869295345544487036),(1849,31133566480215799031472148),(1851,1121524412534521910),(1852,9335133495515032518828),(1853,76471679380615644350529695),(1857,16712122599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7446c89771195 0xe41fc806b0536 0xc3c5db46098af2 0x386418f8555068e) (w 0xe448684eb0c0a 0xfe414d82df10e6 0x1b6c304806b0af2 0x18dc2bb8dc280d7)) (q (w 0x104442e8e028aab 0x13ac4108b070a36 0x22ac01c889d095e 0x1232035c3f900d6) (w 0x12b44ff43f980a2 0x6c00f83548af3 0xde41b9860587b2 0xde61f085fc86e7))) (q (q (w 0x4a2035c0bd00d5 0x255406f8c1707f2 0x1ae03582b48253 0x17f215ac0df1045) (w 0x12221fcc69d11e6 0x6da304c4f50896 0x5c452041b7889a 0x104c00d46538646)) (q (w 0x1ad434b43e987d2 0x1a5e0a385328d13 0x1b263e489870509 0x1d5a3b0c70918ed) (w 0x115423b4767818e 0x31c227477989ce 0x279c37d87a31c0a 0x23a3e0c7250e52)))) (q (q (q (w 0xd02047c26302ee 0x373a3e1c25905aa 0x1f5c3e5872d12aa 0x37f432547c98c96) (w 0xb540ab8290909f 0x2576662854490bb 0x11f232bc2db0cad 0x5400d835901a2)) (q (w 0x171c1b983d9003e 0x1b0c56c8e0492c7 0x364c690879b0dfa 0x261e0bb8263028e) (w 0x2d2a4edc5891b85 0x19b41b949ff8c52 0x3512473ccf311ce 0x29c654b82a70c32))) (q (q (w 0x29c254bc66d1955 0x14b207bc0f70c3a 0xc5416b865915ba 0x1b0c41a81e28a5b) (w 0x2952538c7d70dba 0x18ac23b4aa186ba 0x2da620d860c95bb 0x2dc62a28c2908f9)) (q (w 0xc3c5c48ca10459 0x2a65c480a8845b 0x23b4127847303d1 0x16042dd86290cde) (w 0x11ce05e8d3e849f 0x4ec18a82d50521 0x93c47348ed826e 0x3de06f80f691cf))))) (q (q (q (q (w 0x3da3e4c31f0f91 0x2a5c42940f782ee 0x249405e8ae4952f 0x2ed62568476973b) (w 0xc544eb8bf70c56 0x1f3454b8b9d1152 0x2e76275888f0c96 0x83405e8a710c95)) (q (w 0x275c17e8b891152 0x223c275866d0d22 0x29c6437893511ea 0xc54314862b16e1) (w 0x171c68d868d062e 0x13ac5388cab06e6 0x20dc256873694e3 0x32240954bb789d6))) (q (q (w 0x20dc28183290112 0xf4418b830f1712 0xe542b3408990de 0x34420cac5eb032a) (w 0x13ac04486910c56 0x230407d88368113 0x57c3168290872b 0x17ae18a82d513ae)) (q (w 0x3425e2c4ad1a49 0x173c68d4be98142 0x214c316831510ba 0x12b4087462d89d6) (w 0x2aee55d8e1890bb 0x356a60ec63b0e45 0x17cc3064c298c56 0x31de2168d5098bb)))) (q (q (q (w 0x362a644c6211b85 0x259625784eb12ca 0x346c34885391851 0x258c5064c2989d6) (w 0xd62506c4eb06e6 0x30a46444c9d87b2 0x30a625784eb0d22 0x322621685030a31)) (q (w 0x8b2654ccb116ed 0xc84383422d885a 0x331613d806a9963 0x1372673c08519d9) (w 0x81c01844dd8ae6 0x9240f442078126 0x1f344a68cbc99f7 0x1f4c3dc87cb1406))) (q (q (w 0x278c5f68ae0997b 0x312e32f8c4a97db 0x24b657086151259 0x6a56ecadd0d21) (w 0x5dc2cf4195832a 0x328e651884299fb 0x1cc2682c177109d 0x312c58d41d583aa)) (q (w 0x1ee43e5896b15c2 0x5e435c4c4b8fa6 0x35bc0d680b9018e 0xf841e288710282) (w 0x175c58d8de30bfe 0x25ac3eb86c30dfa 0x191c3e987b90f96 0x31e2eb8d048173)))))) (q (q (q (q (q (w 0x1cc21fcc4f507f1 0x37c5f6817f0dde 0x278c02c8381042a 0x5fe2eb8be316d6) (w 0x1cc608d81190509 0x167c4f1821517d9 0x8742f149e392d6 0x18bc2a245e38d3e)) (q (w 0x168e08d85a297db 0x1d62682c5d71bc5 0x1ae23acc5950b2e 0x3482685c0c1016a) (w 0x120c2a84d0f84fa 0x25ac49644838c32 0xc5411887c2925b 0x1f0e2c38a288463))) (q (q (w 0x179a692c15f186d 0xd62121cca90486 0xc9c59c45e7802a 0x57c03549f793ee) (w 0x1edc5b84b3992f2 0x2dc66398d968f6f 0x752044c08914e1 0x278c0b986690472)) (q (w 0x25ac2cf8ae11896 0x2e1c0bf41d58f96 0x2554275888f110e 0x19343e5896b1406) (w 0x283439b881e93c7 0xdb43bc8add062a 0x12b4275887d13c6 0x35d414149e398fa)))) (q (q (q (w 0xc9435086170c26 0x78c17f86cf0e5e 0x269a538c0bd106a 0x2edc5ce49a795ca) (w 0x36842ff4b8791ae 0x175c3e987b91896 0x41424281d4973b 0x2e7465e81a70b2a)) (q (w 0x175c5f18bab16d6 0x1f5c36e84eb13c6 0x2cc32687cb1406 0x31f45c384ad10d6) (w 0x69c3ba880c834f 0x15c1d741a789d6 0x1be42fd41d58772 0x175c32687d30f72))) (q (q (w 0x1be404488d68df3 0x18ac256868d0b4a 0x20da044c4eb1a22 0xb1a37cccab0e6e) (w 0x2240d349e381da 0x1cdc418408998fa 0x19b43dd801b034f 0x33c0668add17ee)) (q (w 0x2b94451831513ae 0x13ac444886b0166 0x247c32387cd095a 0x224468808918fa) (w 0x171c0d38e3e970f 0x12b41b687790d1a 0x13ac5c38d110c56 0xd9c56e40898112))))) (q (q (q (q (w 0x37a20d3c62d062a 0x2e1e4b58b190d36 0x104454b84f302fd 0x69a0bfcb1f0a2a) (w 0x5fa0d3c4ad09d6 0x255425684eb0342 0x19143e5896b1406 0x2c1c58f8c5682ff)) (q (w 0x12b40bf882f0e6e 0x5fe63e808909d6 0x2b5254bc44d1a29 0x33ca1c0c0dd0702) (w 0x17d43c984eb11ce 0x2b54150855691cf 0x18bc3e14b9d9406 0xe5446b4bb79a22))) (q (q (w 0x5845db439590de 0x2c1c37c42fb85f6 0x20dc2568587188a 0x2e1a37cc8e709d6) (w 0x2e7402c854d0906 0x386415386f90bae 0x1f5c39680df04c6 0x1f2c4b58a0312aa)) (q (w 0x31142d046f98c96 0x168627584ad0b0e 0x24b427984ad0a29 0x168627585a1059e) (w 0x1e24198818b13c5 0x18cc22b815b02c2 0x20946888bb70c4a 0xe542d0884b115e)))) (q (q (q (w 0x13ac32587cb0df2 0x1a74246415b91ce 0xf5c4aa8ad50663 0xe5606f864d0f96) (w 0x168644b815f176d 0x56c2d085eb05f5 0x56e044817f09d6 0x9020bfc1bf0771)) (q (w 0xbee0d081bf817a 0xbec45d80fb1061 0x14a445140fb90c6 0x23440ad808901f6) (w 0x95c19f408982b6 0x56e035808881f7 0xbee3498b9b052d 0x6563e881951465))) (q (q (w 0x18ac2e78bf708f9 0x30fc4eb8695040a 0x2b4223ec4eb062a 0x2e0c23e863305c2) (w 0x822d0c4ad09d6 0x1dd428d866d16fa 0x17ae25684eb13ae 0x2441d881fd0079)) (q (w 0xe4421e8081012a 0x17ac3c488251006 0x3340678ca700ca 0x190c14d85a10166) (w 0xbea01ec4ad0112 0x11541b3884b032a 0x189431586330c5e 0x13ac5c18cf108fa))))))) (q (q (q (q (q (q (w 0xb240464195895a 0x200a046c4eb04da 0x22bc41280ed17ae 0x334067808d0f12) (w 0x1b7463e803d032a 0x56c044864d0fae 0x236476884a807b 0x90e2bd843b0485)) (q (w 0x1694508828b0d25 0x1ee42fd8db50cda 0x1754211842707d2 0xed42b083b70fa6) (w 0xe440c780710c8a 0x235c06680cf0f12 0x23412181a7032a 0x13ac044857b095a))) (q (q (w 0xeba01ec03d02b6 0x3341ac8b7d0722 0x12b46808d110ef2 0x17240ad816709d6) (w 0x15b409b853f1672 0xf4291897906da 0x1acc386403d8112 0x2365fb85ce8113)) (q (w 0x2d920adc6971241 0x7c3bd4195819e 0x12520d3c01b002a 0x1262121c4530942) (w 0x165c638426d9ab2 0x3c441942fb8b32 0x22f448a849d07d3 0x16862f28b8c88fb)))) (q (q (q (w 0x1c8a2f5c5511255 0x1dea349c4a90c82 0x90c4d68cdf06de 0x12a443484531562) (w 0x165c1c685ea8d2f 0x1f74501837d0b32 0x137c2cd85950cf6 0xfa424b45eb927a)) (q (w 0x1a5c48384a90bd6 0x17ae32084a91c02 0x24f42f58b7f1271 0x241c1f48ab08bd7) (w 0x1e121f4c6410bd6 0xf0427c83250e6a 0x74e1e181d103a6 0x11f445e83e91229))) (q (q (w 0x139427681a68783 0x1a840e98c40834f 0x166c32487cb12d6 0x12a428a41d38b2e) (w 0x69c0e989390787 0x69e48a847d0782 0x20ca0e9c97f1331 0x69e48a81a70a02)) (q (w 0x144a1e0c1710bf1 0x2f3a1f4c4fd09c6 0x1f84494447d8a06 0x2ea415345eb921e) (w 0x98c05a80c10782 0xc8c0bd8d1e8bf3 0xa044c186828d2f 0x1be618480c909be))))) (q (q (q (q (w 0x2c9407e830d1941 0x354c5c5430d96c6 0x89c597470d8192 0x1cd627285148e47) (w 0x2332086c1e50219 0x27c23bcc8cb007a 0x12b448047d1859e 0x35c440448638e6a)) (q (w 0x129c2728863007a 0x129c39a48638e6a 0x43600e810c91cf 0x239a476c3170d29) (w 0xe444f48e789f6 0xf4415497f913a 0xe43c349ad8072 0x13f46b849e3807a))) (q (q (w 0x239c272880b105a 0x27c6504880a91cf 0x215c508ca091011 0x282440b4ad18072) (w 0x2b56568897710e6 0x2b5416884ad1219 0x20e256ac8e70072 0x2b5656a8c1d160e)) (q (w 0x2b5443184fd1359 0x215a473c8e70072 0x2c9642d8ad58072 0x8d462c8bbf1491) (w 0x241419682fd068a 0x26b414282831ade 0x9ec0a380bd00d6 0x1bf4441890711ba)))) (q (q (q (w 0xf432487d70d86 0x22341648b04935b 0x30bc01e88aa960b 0xc5c73c4b2f913a) (w 0x1a4434684ad0ff2 0x28f44864b3989d6 0x2ce44d6c903135a 0x223414d8b05165e)) (q (w 0x2d2c2dd822c9673 0x2e411b8a70845b 0x1b0c501896b1ade 0x191c3eb87cb0dba) (w 0xb4456840b9817a 0x2d3405c8a71921a 0xfec116890b15a3 0x2ce42938675166a))) (q (q (w 0x2234441890711ba 0x1ac482829b165e 0x36cc1fd8ad0845b 0x33cc346890b0b8e) (w 0x1ac5978905045a 0x149c473829b0cea 0x220c48388dd1672 0xb24128422d911a)) (q (w 0x12b42084251986e 0x13ac346896315a3 0x239c59c8251045a 0x18ac2758d10845b) (w 0x2b8427b80b892c7 0x149c33a890b169a 0x1f2c4b5890711ba 0x223444189050c8e)))))) (q (q (q (q (q (w 0x2e614d8251165e 0x29c405c8ca109ad 0x197c128806b12c6 0x26b205cc22d0cde) (w 0x2e45828b2f111a 0x10443ec40b98536 0xf42758a3d095a 0x21ca05cc22d0172)) (q (w 0x2e442b803d17de 0x2845a0878e8173 0xafc15e86210c82 0xd040ee825d0ed2) (w 0x9bc18a816309b6 0x282460f8c37007e 0x2c1433a8e6b0592 0x2e401fc6751cd6))) (q (q (w 0x67462d8808845b 0x3ac53082c303ae 0x202c13b80170c82 0x1252128ca090172) (w 0x3445c147d9870e 0x258e22984a108be 0x28241288a111016 0x215a128c22d0172)) (q (w 0x258e00e885b12c6 0x320463a8af306a9 0x1284327845f0c3e 0x269a4d6c8e708a6) (w 0x244448d89a7817a 0x13ac4d6889f110a 0x269c48149ad85a2 0x10bc2538518934f)))) (q (q (q (w 0x284659a84ff1012 0x220c44e890d134e 0x94416889ad1202 0x94605c822d12c6) (w 0x36ca4d3c4ff19d1 0x239c5088861163e 0x26b605c8901094e 0x13fc1218e011369)) (q (w 0x114c250845f141a 0x10bc40549b58c82 0x20b2508c4eb0a2e 0x239c4da8a3d8a06) (w 0x284647389b51422 0x346c314862b0f6d 0xdcc63f85c70d1a 0x26b427589b51422))) (q (q (w 0x239c116896304a2 0x258c446422d8172 0x8b405c8d2504a3 0x258e42d888c8f6f) (w 0x18b24d6c0b9045a 0x39ac18a823117ee 0x26b432782510cea 0x2e611680b90f6e)) (q (w 0x1a52118c94d1869 0x215c44642518b8e 0x207205cc22d0172 0xa6c4468a1d01e2) (w 0x1674350422d859e 0x1ede20b860c8c5b 0x2e401c822d12c5 0x31460f889e845b))))) (q (q (q (q (w 0xfa446c0390166 0xfe05c8039045a 0xcf619e8c99174d 0x299a47bc8f71c09) (w 0x258e3eb86c30e62 0xd7430e8beb1731 0xd1417e8b9f1102 0x258c09f8ded067a)) (q (w 0x216c32587cd131a 0xb4448d80391016 0x202c4168a09065a 0x227c446822d10b6) (w 0xcf605c8039007e 0x18d458d85231225 0xaac0188687046a 0x2146b88ce10566))) (q (q (w 0x282421785031026 0x1ee4230880b105a 0x216c2e484db0fa6 0x171c63f85bb1232) (w 0x22143e68bb31222 0x169401f889f045a 0xe4473833d111a 0x27c2018c64b0172)) (q (w 0x216c018891b05a2 0x1f62018c0b90072 0xd6201fc4ff094e 0xfc6608e01006e) (w 0x19042538427070e 0x129c4d340b989fe 0xaae2808828845b 0x5463a8359092a)))) (q (q (q (w 0x8b41ec801b003e 0x129c32088e7163e 0x31d42a740318062 0x546558e3f06aa) (w 0xace253801b003e 0xcf663f80391b65 0x1cd2343c4ff1b19 0x10f46bd47d989f6)) (q (w 0x129c3ec88291652 0x239e28080f4911b 0x129c31e8997092a 0x239e473849a92c7) (w 0x6a4d3c3cf1119 0x129c3ec89a7045a 0x269c11683d8934f 0x129c58f84a70fb2))) (q (q (w 0x1f6400f8015134f 0x3c07a49ad894e 0xa423749b5934e 0x3cc075835493e3) (w 0x11ce18484729413 0x2ae43f78d890fe1 0x169c28f8e250bae 0x264e19689929423)) (q (w 0x273a13fc30704fd 0xd6424a4a1d89c2 0xe445a4a7186ae 0x144664ab9916e) (w 0x218a597c779160b 0x1eb42dc486389fa 0x9d465045b98e12 0x2c4e58983471673)))))))) (q (q (q (q (q (q (q (w 0x27d255dc2631575 0x4f42b149f58b16 0x18f41c68b418272 0xf44bf4b6390b6) (w 0x15f4609497f913e 0x25dc4e88b2496ff 0x2e0e12c8e64964b 0x6b25c5c7470e05)) (q (w 0x1bf40a18d2103e2 0x2e363e6894d0fae 0xa8c025809d1785 0x84435f8e370552) (w 0x27637e872d02ee 0x289a108c98109f1 0x260632287cd12b2 0x11a25ccc403139d))) (q (q (w 0x2ee05d8b9b8892 0x4f409b857f1451 0x2c762748b1c9787 0x11a25e7c2fd1bb9) (w 0xc546514bd799ba 0x4dc5604bef9086 0x7642a085d1027a 0x8ea560c13d026e)) (q (w 0xc8463740898112 0x304e00288fa97ef 0x21a44288c790705 0x154c667855090a3) (w 0x307e3a0836290d3 0x302e3268c0b0f99 0x1f344c6895914f9 0x160c5604a7d8c92)))) (q (q (q (w 0xe4177878e9583 0x2fba514ca2910ae 0x2b525f7c27b05ae 0x274432e885b0962) (w 0x1c5c517871c95ab 0x98c53c4a2f84c6 0x15dc0358b6294f3 0x51c5178a78985f)) (q (w 0x163c16d8ad494f3 0x4c00e8a2895ab 0x160c09e81370032 0x1e0453c885f1453) (w 0x1efc61787bb15aa 0x64009801d17de 0x28a65148ac094f3 0x370c1be8a9310ad))) (q (q (w 0x4f431b8b63196a 0x7400c80130f5e 0x1a44e281ae9527 0x237c0bb887714f2) (w 0x1ebc5498a798f76 0xb5c3df814705a2 0x640098e670f02 0x15dc53c4a93803a)) (q (w 0x1efc3d781471526 0x4c3c082d705a2 0x29e6733801d0032 0x1e4431d8da31a9d) (w 0x1e044c386510f5e 0x2c9443b85a71cce 0x29e432e85770f76 0x64009801d0966))))) (q (q (q (q (w 0xbf40bb8afc9527 0x210c4e982910f5e 0x21dc2bb87bb1526 0x1e0453c8b250cba) (w 0x4ec00e84b31cce 0x1e0c09b80190026 0x28a400c8013003a 0xfac28a49d38bea)) (q (w 0x76418d8ca29453 0x245c2fe41e583ca 0xc6e2d385d70cc2 0x13ac68d808d15b9) (w 0x744e98788811b 0xdca48bc0190026 0x193c04687d90822 0xa5c06984a109d6))) (q (q (w 0x7642fa884b15f2 0x19d40ef81370276 0x245c47d89e30f1e 0x23600c801d0026) (w 0x2fc0efc9ab17ad 0x137c17e891711f6 0x4c00e801910ae 0x217a208c08d10ee)) (q (w 0x138c28a464f8ab2 0x193a4e9c4fb1357 0x19843e78b2d09a6 0x191c3e6895905fa) (w 0x23ec046841110ee 0x6400e8013122e 0x2cb470b885e8823 0x19f42d2813d026e)))) (q (q (q (w 0x19143e6895905fa 0x245c47d808d10ee 0x198400e80190026 0x1eea327c08d10ee) (w 0x1e0406f8979018e 0x328c5e882d50f5e 0x1409b878704f6 0x74009891711f6)) (q (w 0x19847134a798032 0x212c53c87830b4e 0x193c32387cd12b2 0x23443b80050f0e) (w 0x74009891711f6 0x2574688464f8032 0x34c2298a4d0b4a 0x4f409b813b052e))) (q (q (w 0x217c009801d10ee 0x193c3c78411181a 0x21dc32287cd12b2 0x6448b88fb011a) (w 0x38d2208c013003a 0x134c26f8787087a 0x1e3c40e80210822 0x4c04688770c9e)) (q (w 0x258a046c019003a 0x16945264411871a 0x77e26f81de8c9f 0x6400e80130f11) (w 0x217c2d28e1692bb 0x1f344ac8b2d0cfa 0x198409e81370c8e 0x278c002878710ee)))))) (q (q (q (q (q (w 0x74009891711f6 0x2343df83090032 0x245c47d89e310ee 0x217e00c801d0026) (w 0x29e627484e307b1 0x11ca024c0490209 0x2a4e32387d70d86 0x245c47d808d0f7e)) (q (w 0x23600c801d0026 0x1e3c04689a710ed 0x6400e801310be 0x3c419682c6811b) (w 0x245e3d788290c82 0x4e442f878f011a 0x4c00e80190276 0x10f455f408d92ba))) (q (q (w 0x18e4254849490bf 0x18f408887ba92bb 0x10f47214ac1892a 0x21a430c846695ab) (w 0x30c35a446787ca 0x100c47940b7816e 0x108c3c185fb17c6 0xd2c1da83b10b0e)) (q (w 0x175c046835706aa 0x2c9603c802095f3 0x1e0450187b915f2 0x193406387cb0fa6) (w 0x2341ab849701aa 0x186c3354af989e6 0x1d242c388690f02 0x315c38387090a7e)))) (q (q (q (w 0x19ec55785a50b5e 0x1f2c39689591406 0x1e2c32387d70f9a 0xefc25e84b7111a) (w 0x129c24b80d515f2 0x1dec1ad84f30d36 0xf3c240835706aa 0xc8404683c907aa)) (q (w 0x23ec32087af0646 0x18f43dd85d70c72 0x19ae4d3878a877f 0x18f43dd896b1c4a) (w 0x22343c543bf877e 0x19341df87ca911b 0x127a1dfc63911f6 0x17c2155c0d50556))) (q (q (w 0x2be62b1855d0456 0xd5c1ac819312c5 0x15ec0cc4bd7811a 0xd5c1e783bf15f2) (w 0x2f5c2fa835b011a 0x3154033899a97af 0x29240d7826704ca 0x20a24cdc1471c0a)) (q (w 0xf545f287bf1792 0x2341e78bd70792 0x11fc28683b097df 0x1943c384a3191e) (w 0x266c0d780b3018a 0x1bf43618bef028e 0x1dec47d86470fae 0x15b43c183550696))))) (q (q (q (q (w 0xd5c1e783bf15f2 0x5bc2fa835b011a 0x14365eb818d0f02 0x14324cdc4a508f5) (w 0xf3c1df8af90aee 0x17d41ad808d06ae 0xaf407888288a1b 0xf241ea8be505a2)) (q (w 0x2341e7850d063e 0x13cc4cc888c97af 0x1f2c4b584a7092a 0x2fbe47d888d8c8e) (w 0x17541e4835917ae 0xf3c1df850d0ace 0x258c1ad808d06ae 0x1436046835706b2))) (q (q (w 0x2fbc4b1c2d713a1 0xf3c5f2835906ae 0xefc04683c907aa 0x2f5e28687bb0bae) (w 0xf3c1ac83571119 0x175c1df808d0792 0x1f32446c50d0f76 0x21a2552c661154a)) (q (w 0x33f43c04bef8e8e 0xc3c34785cf0cae 0x197c31a827903b6 0x13cc712878b15c2) (w 0x2f941ac835b0bea 0x2f5c28687bb077e 0xf541e7888d0fda 0x25ac3d7808d0792)))) (q (q (q (w 0x1fb41ac835712ba 0xf241ea83cf111a 0x12ac2054279811a 0x2f9416d89d08817) (w 0xf541e7888d0fda 0x2e0232bc08d0792 0x1a3e394872d0f46 0x256c2528a890f0d)) (q (w 0x35406d80d70936 0x98c1a5877b054e 0x30be2558a709703 0x2e0461784f30d1d) (w 0x1c5c32b878102ee 0xd5c3d7832104f2 0x14343dd83bf06b2 0x22343f68bd70f7e))) (q (q (w 0x2341e483d5079e 0x2f9444687ed0d26 0x2341e483d5079e 0xf3c3498be484f3) (w 0xefe04683c907aa 0xd5c4ae84a911cd 0xefc31c808d06b2 0x14362508476877f)) (q (w 0xd5c5a284f31581 0x23ec13c808d06b2 0x1e0232bc78b077e 0x15140af813f035a) (w 0x2abc2d285f718ae 0xd541ea835b0cf6 0x137c04683c9079e 0x159c0b784a10f0e))))))) (q (q (q (q (q (q (w 0x257c2ea87bb0c7a 0x1bf44ac896b0d42 0x19143eb87cd0f96 0xd6c3c586610cae) (w 0x23ec13c808d06ae 0x19aa32bc9a7077e 0x18f43dd85d71a46 0x19ae1df88fb04f2)) (q (w 0xaae13182ab0549 0x2d1427984a70929 0xaac3d780310f16 0xf3c5f2835906ae) (w 0x9e404683c907aa 0x1efc3eb872d0cd6 0xefc47d86470cae 0xaae2bb8cb484f3))) (q (q (w 0x36a21dfc5831461 0x23ec0028787095a 0xd541ad85f5077e 0xf3c13c8c7f06b2) (w 0x195e04683d50792 0x1e0a335c43d0041 0x9ec33a86571a82 0x356c25787ec8caf)) (q (w 0x22363c589e3067a 0x31fc1ac83550cae 0xf541e483cf04f2 0x169c6de4657811a) (w 0x34613d80d091cf 0x9ec1ac83551b55 0x31fa4aec4ad011a 0xf5413c878714ae)))) (q (q (q (w 0x12cc04683cf0792 0x269e4ae86570f02 0xf5413c800518fd 0x1e1c04683c9079e) (w 0x2c941da495d92ba 0x269c4ae87ed0b1e 0xd5c1aa86570f02 0x2341e483cf07aa)) (q (w 0x24ec25687868caf 0xf241e7827918fe 0x257632b808d07aa 0xd544ae8ad50041) (w 0xec24aec08d06ae 0x2cc2335c0650cd6 0x20a45f280210592 0x1efc1e483cf07aa))) (q (q (w 0x269e3d7808d0cae 0x11ec059866b194d 0x1b741ab89a7095a 0x143c386470fae) (w 0xf241ac827918fe 0x2341ea8355079e 0x1eec31b82aa8cd7 0x2abc3ee8a031756)) (q (w 0x1e041ab829b0cc2 0x1fb41df878312ba 0xf3c1ea86750cd6 0xd6c04683550792) (w 0x325c31a42ab8bea 0x1ebc31d82cd04de 0x19ac3f683bf0556 0xd641aa835b0bea))))) (q (q (q (q (w 0x2341e483cf07aa 0x19d44ae86570f7e 0x18de25884768557 0x1e1a32bc2d70cb1) (w 0xd64269863709be 0x18de155808d06aa 0x23ec0028bb50f0d 0xd5415584d30c6e)) (q (w 0xf5413c8c7f06b2 0x223404683c9079e 0x9e463f835906aa 0x2341e483cf07aa) (w 0xc2c5d789ce8557 0x2cb427084d90606 0x19ae27f8d988c6f 0x28c2446c4fb1b31))) (q (q (w 0x269e1d7895d988e 0xfb40b480350765 0xece518853f040a 0x19f21f6c5db1331) (w 0x278e38488f10616 0x18da560c4410a35 0x169c3308a4d1c1e 0x1f2c4b587cd12b2)) (q (w 0x387a31bc7d30f72 0x2a9e4f38959154e 0x21aa386c3090e19 0x2872435c4af12ca) (w 0x2876181830b09b2 0x30ea2d0c3930b41 0xdb465d40438086 0x15f42de853e964b)))) (q (q (q (w 0x2c965928d869703 0x2a7a4cdc4531335 0x9d40f44baf8b1e 0x23bc65a4a6194c2) (w 0x18f41c98aee91df 0x13a427180148727 0x147c6284aef8086 0x2f5e2748e58976b)) (q (w 0xa12617c523100d 0x32e261dc0bd0612 0xc041e04c3f88ae 0x28d413f80b50182) (w 0x1cb436182a7138e 0x100c46a427f84c6 0x2ed60a38bb491ab 0x153a622c4fb1009))) (q (q (w 0x33423c4c47871a 0x18740034c4b88ae 0x185437c40078c2e 0x2ef2003c0070e1a) (w 0xa1237cc4ab0b12 0x20f2638c1ef03da 0x160c206483d8b8a 0x31d41c38014881b)) (q (w 0xc6c5af89c898e7 0xc7c5ba867c9393 0x8d41a4834705fa 0x272633085a71392) (w 0x145428d843712c1 0x26941b683be886f 0x1b621dfc6250c46 0x24ec44e4b5f827e)))))) (q (q (q (q (q (w 0x349c2268cf496eb 0x8bc0f44c7584d6 0x2fbe5f7870298f3 0x3652332c6651159) (w 0x1a3e0bb86cb0d1e 0x330c07780e914e1 0x1cb43d08a3e81df 0x145428088208d97)) (q (w 0x35cc34387fe947f 0x2ca44104687947e 0x208409a87fe947f 0x2be605c8af8826b) (w 0x3a0a64bc0370f7d 0x134c28a4c998c72 0x2abe65f84f3155e 0x198425485a71422))) (q (q (w 0x1aac4504ca38cca 0x17d431c88e31946 0x22a2651c8791146 0x274416d8ca3026a) (w 0xfbc21b41358952 0x3dc1be83af196e 0x12cc5c8843b0ed6 0x12cc55740f790f2)) (q (w 0x198445085a71422 0x228c2c488a911c6 0x10de2c188790cca 0xb6c2c289c91141) (w 0x228c2c488a9086e 0x12bc5ba44378cca 0x4d444f82db0cba 0x1dac1194aaf886e)))) (q (q (q (w 0xda45c04b75912a 0x1aac3118e6312c2 0x1ffe21e87fe9703 0x1a3c2798ca38a32) (w 0x12cc06f8b811152 0x228c43c843716ea 0x1a3e5578135113e 0x2c5418f82fd0e79)) (q (w 0x2c0e0bb8b0315fa 0x398a07bc0f7113d 0x22a407b89a512c2 0x195445086251606) (w 0x2dd406f84b30d1e 0x227c21b8aaf10f2 0x3de4518665026a 0x1844307820918f1))) (q (q (w 0x15345c3413585da 0x1a3e6ee8516886f 0x2ac243cc5d503a5 0x17ca557c64101e2) (w 0x3482581c607048e 0x7b62d58b1b03da 0x2dd63f48dfb0fb9 0xd021e0c2690781)) (q (w 0x2c0c3084b399672 0x1fd436587f09607 0x3c413646cb8d42 0x37c59f426d865a) (w 0x12cc2bb865d0ed6 0x26622bbc8ab01ee 0x137c2bb476b8baa 0x22722bbc8ab0cca))))) (q (q (q (q (w 0x22ac07b85770aaa 0x22ac64c80f68aef 0x22ac2598ca281ef 0x3dc44f857709e6) (w 0x15de2198cf681ef 0x40632083270201 0x7761238b8903b9 0x29424c84cb0c69)) (q (w 0x18f42d040a58142 0x1fd62de8dbe8b43 0x2cfe0788641093d 0x1f3a3e1c1610f85) (w 0xfcc7014b8185fa 0x3dc44b4b87884e 0x30966128cd098f3 0x32662ea876311c5))) (q (q (w 0x32e61228083040d 0x1542661c13f1c29 0x110c30c849506fa 0x15b41158562999f) (w 0x17c431e838d0a46 0x129c343422b8bda 0x19d433288ab12fe 0x1a1e53f86a28bdb)) (q (w 0x1a8a2d0c5690b41 0x3ac16145e38bc6 0x164a4bfc64104ee 0x8c43da459384b6) (w 0x1ed63218c788463 0x1a8253fc4e91c05 0x1ffc51f4c798d7e 0x874621832499a3)))) (q (q (q (w 0x1ccc33086a31332 0x5bc5bc47338e22 0x11dc1e684d099bb 0x337e31b8646879b) (w 0x29fa668c4a119a1 0x8bc2f84a7f89c6 0x175c11885fc99c3 0xdbc5048c5a8463)) (q (w 0xcc029878699d3 0x7ec1114cf18142 0xe9c24d41fb85da 0xe9e05e889e8447) (w 0x178c621821d0f61 0x198427a8de3128e 0xdf41438c668bc7 0x3c424c84970c66))) (q (q (w 0x1ec60148362850f 0x23722f5c5eb1285 0x28da621c8fd007a 0x236a67ac63f0722) (w 0x58c2a0820917a2 0x157a67bc56d0a46 0x2bc14982ad19c2 0x2c2680c26f0c7e)) (q (w 0x2c613782930562 0x64c4e0822f058d 0x2e14680422f8c7e 0xb1c20b82ed003e) (w 0x9bc291863f100e 0x29c22d84570c56 0xa4a4e0c45d0156 0xab613782ed055a))))))))) (q (q (q (q (q (q (q (q (w 0xfc42e886a7003d 0xa24680c5430a82 0x18fc0578b6f0622 0x115c31581db0a46) (w 0x2be22e80ab08b6 0x2bc15689c10abd 0x2be291863f014e 0x105c5848b85003d)) (q (w 0x18d433888070abe 0x18fc291826f015e 0xa34680428983c2 0xa2405880a116de) (w 0x19bc178867105ea 0x76c05786351566 0x2be13785230c7e 0x19ec058c4df1195))) (q (q (w 0x236432687cd12b2 0x29c67b86350cbe 0xa5c5e88a8d019a 0xaec2a085a50412) (w 0x18fc0c981e902c6 0x2bc00e826f0a46 0x15042df8ce083b7 0xb1c16181e9051a)) (q (w 0x7413780a1045e 0x157c4038417015e 0xa2631f852303b6 0x58c2a08209052d) (w 0x1324336801e851b 0xe6c1ce8510855b 0x131c1e584cb1462 0x2ac31a82ad0ce6)))) (q (q (q (w 0xa340f489fd045e 0x201c2af84170512 0x18fc00e80af03b6 0x33d2055c26f0a46) (w 0x33d41aa40af8a46 0x58c14685430082 0x76e055826f0a46 0x1e1c3c78abd1825)) (q (w 0x148c45f80ab015e 0x2345e1886e815f 0x150c55183548513 0x65c1ab8167051b) (w 0x2ac291855f0aba 0xab631f80af0512 0x59c161c2ab0f19 0x8bc584428d851a))) (q (q (w 0xa340cb880700be 0xa24055826f0a46 0xeba117c2ad015e 0xd5c29f8603095a) (w 0x8bc67a88bf06da 0x148c0578289055a 0xe5c51b40af8156 0x17942e8422f8c7e)) (q (w 0xa5c2a080150622 0xd540208c4f06ee 0xf3c15940418a46 0x150c0b382790792) (w 0x76c0f48a2b0082 0x158c2ae8b410326 0x2ac137863f0a92 0xe3429180af045e))))) (q (q (q (q (w 0x2344374041815e 0x1062b680408157 0x1512057c45914a1 0x23320c9c16706ee) (w 0x58c2e541db8072 0x2a040b18bd084f3 0xe4442416389b6 0x111438642ad9106)) (q (w 0x242c4a18919058f 0x22ac002889e85e3 0xe448d42f5913a 0x7843394377921a) (w 0x13a472643979612 0x1cb449f439b89c6 0x11763e589550fae 0x91c27987c90689))) (q (q (w 0xc5406f8ca918a6 0x131e01e803910ae 0x2b4c17b83890b6d 0x10b411085730572) (w 0x131c2768b3509ca 0xc5414d88570436 0x232c01e803900d6 0x39ea10dc03d0072)) (q (w 0x17344764221862a 0x131e2bf85408573 0x21bc09e81370b76 0x8744cc413d811a) (w 0x27ac23544cb928e 0x138c27487ec8b6f 0x16c11481988b97 0x15742b084210c7e)))) (q (q (q (w 0x23604687928333 0x2aa2aec56f0fb5 0x140455745cd9706 0x180e19587d08ba3) (w 0x269231ac4e910b9 0xb6c4fa470d895a 0x1e4e07889928f1b 0x15da3e4c4591119)) (q (w 0x12c420645778afe 0x1f462538c46881b 0x58a3edc64118cd 0x23412741638656) (w 0x93e2ca85b8811b 0x4d2077c63d01dd 0x10c45c3413583f6 0x1d862cb87608b73))) (q (q (w 0xaca227c263089d 0x12c41df42b387b2 0x1cce6208732877f 0xa9a403c0c51159) (w 0x1fd242ec2630e56 0x75c2f947f586d2 0x285452d486f8ba6 0x23b600a82c2911b)) (q (w 0xc1c51381f51469 0x1f344ac87d70d86 0xf1433089e2927f 0x26961858a269327) (w 0x16841f983690565 0xace2fa85490fa2 0x102e31c82d90815 0x2ca42808aa901dd)))))) (q (q (q (q (q (w 0xafa4e0c3f3094e 0x232a4f1c2c909b6 0x6b24f5c8d9160a 0xc244ba49f59846) (w 0x15b41b88542942b 0xb9c17282a4946f 0x148c2b6899094a3 0x2e5c5a549918c7a)) (q (w 0x946284a8d8b76 0x28d40d78a2f0052 0x147c1318177138a 0x15f41774025828e) (w 0x34b446a8488945f 0x30c08248d581be 0x28a45944a3580d2 0xf44824a298a02))) (q (q (w 0x4645104aa38072 0xffc4cc4117822e 0x24fc32441198802 0x224c01e88828803) (w 0x85410e8556927f 0x26ae27e89aa955f 0x296c72b841b10dd 0x15c4681840d0382)) (q (w 0x1894386843b095e 0x236a2b8c58b1b86 0x1014449486f85b6 0x4fc11a81c4880b) (w 0x2ace47989490bfa 0x1016449886f0809 0x32da437c4e91c5d 0x1b2a55ec3af07de)))) (q (q (q (w 0x113a569c1770bae 0x6bc39480690f46 0x113e0a389c5054e 0x22b449489c584c6) (w 0x236c31c89630d56 0x1992582c40502ee 0x24a44e286578cae 0x10140bb88db0d56)) (q (w 0x2b5c40c49c58966 0x98c33282d715af 0x21dc15482a7063e 0x1996202817711b6) (w 0x21344a18bab1251 0x1ca43d184051722 0x201c3954b098cca 0x24f42fa83bf121e))) (q (q (w 0x2714582891d11fa 0x199413187c11252 0x236c58482d7115a 0x361c4874b35880a) (w 0x2dfa5a0c0b3100e 0x17ac6c3836d0066 0x1cac4a18929121e 0x1f044948b351682)) (q (w 0x2c2416b88ad04c6 0x271431186250cca 0x23f449e8b05123a 0x12cc46d84050342) (w 0x31147188b28880b 0x37c48e883b0c72 0x1016259840501aa 0x101620286db1265))))) (q (q (q (q (w 0x10144628c1d11b5 0x138c68844058966 0x1dc5a845eb88aa 0x101400289448ccb) (w 0x27160b081cc8e57 0x21723b4c31d0ed1 0x25ba42ec0df02ee 0x24a582c00b0c66)) (q (w 0x11c22e43f787ee 0x127c59f88ee808f 0x116622c863d0a0a 0x148c4bc836d0765) (w 0x11761378a1a8767 0x358a50dc38b076d 0x4fc3424b098a3e 0x169c149829505fa))) (q (q (w 0x1a160c689f68527 0x27de21d84a7147d 0x12b46518bd712c1 0x3dc32189f705ea) (w 0x16cc59d8a2692c3 0x31e24fbc959129a 0x22b251fc51f1616 0x22b259ac8970062)) (q (w 0x1c145a14b3b8bda 0x22644528cde9683 0x226445286369687 0x225c5a180f696a3) (w 0x2a9432540f79676 0x255c4aa83d2954b 0xdd61ba847e87a7 0x33ea5a1c1c11cad)))) (q (q (q (w 0x2d0c666425584aa 0x1c1a5a1c3ef07ea 0x1dc1dc4b7f816e 0x2e1603b8cb29707) (w 0x22a400287f91139 0x296a5c3c7b51156 0x18fc2b986a70a46 0x13a453f85e500d6)) (q (w 0x22744548b870ffe 0x2e1e3da88ab000a 0x32ea5cbc6371141 0x28c41e3870d15de) (w 0x148c4bc836d0ada 0x12b42fa80f71142 0xe5c38c87be9463 0x15746e585eb19ea))) (q (q (w 0x15ec31f85231bd6 0xe5c66f88a0872f 0x22745c385f51462 0x229403588ad000a) (w 0xe5e3da88ab1132 0x20840788d91112d 0x15760c68397113e 0x1b5a38cc9911141)) (q (w 0x16f43df808b02ca 0x116459f8e0308b6 0x148c2b4822f0b42 0x25ac4cc84f31042) (w 0x1ed445586490f96 0x1c642ad85ed115a 0x182a045c5d51142 0xc7c279882101e2))))))) (q (q (q (q (q (q (w 0xc44568d231332 0x192c3e5896b112e 0xe5c44f85d50116 0x1d8c3da855d1156) (w 0x22e1cb889f1142 0x16e45798cc1192d 0x2bcc64b4165894e 0x15840cb84a70b72)) (q (w 0x59427989990baa 0x25ac07b88a90ae6 0x227c325838d0f96 0x22c59a87b51156) (w 0x134c327408b872e 0x65e03b89c482cb 0x43a1cbc961112d 0x43e2568e0314fe))) (q (q (w 0x23c460884250bfd 0x1cdc2698c070cf6 0x2084385875b021e 0x334444f8de309ee) (w 0x226445284ad0bd6 0x1f4c3dc87cd12b2 0x198451c80f71142 0x22a471284f311c6)) (q (w 0xe5c32387cb12d6 0x22c45187b51156 0x3de44b8031115a 0x129c18f82871041) (w 0x13cc07b82f50c82 0x25ac4718e2512be 0x228c32387cb1406 0x22a444b8031115a)))) (q (q (q (w 0x1ed4455808b072e 0xa40178c628117 0xa1e2b683b281ef 0x17d46068c991141) (w 0x26421d9c5ed115a 0x1540cf445982de 0x17fc0f880888ab7 0x137c1d9455d8bf6)) (q (w 0x22a432387cd12b2 0x1ed44558b3b072e 0x22a21d9ccd1113a 0x15822f6c39716a2) (w 0x345a2b0c5d50ada 0x15840b7860b9c7a 0x1f2c1d9889f01be 0x225432387d70e5a))) (q (q (w 0xece3da88ab0116 0x1f5c396860b0f95 0xecc5cb456181be 0x2cec44c88a50c8e) (w 0x1ed445583971152 0x30342b688a08767 0x2afc07784d3006e 0x256442184a70b72)) (q (w 0xe5c45486470f9a 0xbd43da88ab1676 0x2664279882108c2 0x2cec32387cb12d6) (w 0x16e63da88ab0766 0x227c6f385af1349 0x16e4305c89d19a2 0xc8c4ac896b1332))))) (q (q (q (q (w 0x28e43e687cb0642 0x22941d986471a46 0x22a404588951132 0x19843da88ab072e) (w 0x229430543b39676 0x198451c85b99132 0x256469183230642 0x1f2c4b589990f9a)) (q (w 0xe5c47188a90c8e 0x1ed4455808b112a 0x2dc42d780888c17 0x8444918e0f051e) (w 0x2664305800517be 0xc8c4c6896b0f72 0x1f343e587d30642 0x238c3238d231472))) (q (q (w 0x226445283b31146 0xe5c454808b112a 0x2cec33087b51156 0x43c2f58b968767) (w 0x22a444c88a50712 0x191c17a83b3072e 0x1ed44558b4509e6 0x2282087c3b3071a)) (q (w 0x121c2218d110bda 0xe2444f82f514fe 0x25541d9837d071a 0x1ed445586470f96) (w 0x2662087c10f0d3a 0x16e61cb88a90b72 0x16e4230838d05e9 0xc84191895912d6)))) (q (q (q (w 0x348c51c87cd0f96 0x2254330810f0c8e 0x22a43da88ab0116 0x43e59d83b3072e) (w 0x145c17ac0bf17d5 0x13cc44f8cd1113a 0x18643508ae1173a 0x280c4b585510c26)) (q (w 0x19343e687cb131a 0x43c45188e30ffe 0xe5c45483b306fa 0x1ed4455808b112a) (w 0x43e1ec8c728117 0x5c439686fd13e9 0x7760ee84d6872f 0x22a1d9c25b1015))) (q (q (w 0x9ec1d345b99502 0x22dc17e889b0bdb 0x216c0ee460b8062 0x1b0c2f68e0483bb) (w 0x77448886470fae 0xc445b8263110a 0x170c194882c83bb 0x9641a2885b0d2a)) (q (w 0x30b22e1c1dd0c16 0x26340a7896701b6 0x1f5c3e68a670e5a 0xfec06289150c96) (w 0x24440468b4a8bdb 0x1394276833d0bda 0x22dc48085c309a6 0x9641a2831f0062)))))) (q (q (q (q (q (w 0x20b2046c1dd0c16 0x13ac05485c3865e 0x77412c8345011a 0x32a2046c85b0c16) (w 0x3092054c85b0b86 0x30b4234851f0c3a 0xfec26e80bf1226 0x13942768cdb067a)) (q (w 0x24541a280a909a6 0x240418a8031116e 0x1cb44c68a030766 0x191c3eb87cd0f96) (w 0x2d52054cc7d1222 0x13b463f41dd8876 0xc5404544dd89ca 0x182e1f18a6a8bdb))) (q (q (w 0x2a0404583a71a7d 0x213a1d3c2fd10b6 0x1c66325864f8ac2 0x21dc41d8b311031) (w 0x31823dac8c50592 0x10144a247bf819a 0x10f45a383288fff 0x19440c883b0102)) (q (w 0x208643b8c31194e 0x208441d874d1239 0x20ea3dfc0b30f7e 0x1efc43b8a870652) (w 0x140455847bf8f6a 0x35406f883b123a 0x98469d831f054a 0x9863da87bf0c4e)))) (q (q (q (w 0x986130887715ad 0x189e3e4866b0035 0x3392335c02d1681 0x274a2b4c5230ad2) (w 0x26ac43747b58942 0x20642568ceb0eea 0x1448147bf9076 0x26a44a94821807a)) (q (w 0x273c2a587aa9087 0x1eae4a386a10812 0x21be4a58d071b81 0x29c244acd7d11f1) (w 0x2bcc1d88cc100ea 0x18f41c6843d094e 0x226667483b4912f 0xf021bac4e906e9))) (q (q (w 0x350c3c443c184d6 0x1cac487489d9896 0xb5c5c8489f923a 0xb5c54c88369143) (w 0x228604588a10116 0x1014312836d1ab5 0x217450a86ab1216 0x1c943e089e7124a)) (q (w 0x23d449a8177054e 0x37c13180bd0966 0x155403582f090bb 0x9ec131885d125e) (w 0xcb441b42f18902 0xbc460e88c090bb 0x399c44784b31142 0x197416888c085e3))))) (q (q (q (q (w 0x146448583a31ce6 0x12cc57884fb09c6 0x1aac4928e67111e 0x28a441b43a38c72) (w 0x8b425983a31956 0x13ec37943a3817a 0xe8c11685150a36 0xbc448c86db125e)) (q (w 0x1952178c8a10966 0x89c0e343a38b06 0x4d41d68a1f0f1a 0x26241a3834905da) (w 0x162416d82590b9a 0x71e0bb844e826b 0x7c43298c9b0479 0x1d0c3e080250b2a))) (q (q (w 0x960bb8263130e 0x4ba11ec7210cf5 0xcec194832f0b7e 0xbb613182c6825f) (w 0x3332197c3f51605 0x10ec50b8cef00ae 0x113e1688b90875b 0x398424383ef13bd)) (q (w 0xad43b28ceb12aa 0x134c222877108d2 0xcbc73044878a36 0x10ec2c4822d0db6) (w 0x121a197ce63098a 0x146c27488b5017e 0x121c29d8e60890f 0x13cc262832f1536)))) (q (q (q (w 0x10ec7318b910a36 0x113c197c5890966 0x9471f444f85e2 0x223420d8e4d18ae) (w 0x13ac1d683af081a 0x146c26285890aaa 0x9673184b30876 0x20aa243c0c50ee1)) (q (w 0x13cc2438db319d6 0x10ec28d84c509a6 0x9406f8e630966 0x121c4044025826a) (w 0x13a41fa861104b6 0x13cc2c480df004a 0x10ec28d84d31cc6 0xecc30840258966))) (q (q (w 0x10ec28d858907ea 0x33ac41641358966 0x9409a8c7f04b7 0x12cc21d851b098a) (w 0xfd408740259cc6 0x1b6c52e8abd1606 0x1314012822d145e 0x12cc21d8e630a36)) (q (w 0x2284178844f0b12 0x1c944f38a14804b 0x241209ac177054e 0x98c03580df038e) (w 0x2ae444189011206 0x3fc0d741c784f6 0x1bf4361895b138e 0xc8406b80db0e5a)))))))) (q (q (q (q (q (q (w 0x192c098808f0fae 0x24d4447808f82ee 0xbc6497894111ea 0x13ac30f88611955) (w 0x1b0c50a444f8fb2 0x121e4a186490fae 0x295c485453b84c6 0x32aa2aac941007a)) (q (w 0x129c3ec8b1f045a 0xbc617885551232 0x5ec10fcbe7043d 0x155619182170bc2) (w 0x1f6411684cd1955 0xe448544cd894e 0xbc429d45bf807a 0x9fa178c0251282))) (q (q (w 0x113c48c427f828e 0x98c243827b00d6 0x24644e08836889f 0x2ac227890b000a) (w 0x121e002890a889f 0x14ee25384ad1232 0x944a082f1089e 0x19e4550847e85e3)) (q (w 0xd45c9444f89a6 0xbf44aa82971a5a 0x198432487cf0f96 0x11fc65584d3084e) (w 0xdd4319844308aa 0x250c067896f06de 0xdd6002890b0b7e 0x186c30c8dd711a9)))) (q (q (q (w 0x16c472a85350bc6 0x25ac14b8a4d027e 0xc2c4a6895912aa 0x1f3c3e687cb05fa) (w 0x32ac1fd86610c92 0x138c274835d124a 0x312c61f8daf09a6 0xdd416180cd04e6)) (q (w 0x16fc00289431216 0x2504178808b126a 0x3a441b4375804a 0x1c342718cab093a) (w 0x13322e6c45b1896 0x1eb42da44cd862a 0x1554669870919b6 0x11bc234860b0c3a))) (q (q (w 0x1cb44c6895912d6 0x1f2c3e981f70606 0x29f459e87d70f9a 0x2fc26f86610c92) (w 0x242c41b8011125e 0x23d449a80990b9a 0x334a008c4cd1286 0x1124208892f0aaa)) (q (w 0x25ac234861d0886 0x7dc181872d131a 0x1f5c3e687cb0fa6 0x24d43248a7d167a) (w 0xb0c011829b11ea 0x242c4a184df017e 0x441618739099a 0xbc404583751232))))) (q (q (q (q (w 0x20da008c0251282 0xdb41d840998e9a 0x4ac2d88053124a 0x1a846f1831f1b82) (w 0x1f3c52685d50616 0x140c04384d30842 0x2df41fd838b0e6e 0x242c47a89351956)) (q (w 0x256441b8661000a 0x19243e5896b0f9a 0x2052043c5bf1286 0x1c3404383e9087a) (w 0xbc641b80051216 0x21c27984e90a25 0x110c22a848916fa 0x19243e5895505e2))) (q (q (w 0x246406f80051216 0x944a080110132 0x21e1c583ae8023 0x944a0853b0021) (w 0x26613b82c28023 0x2e137800b090d 0xbc6093841d0245 0x51c35483e719c5)) (q (w 0x20d45128d6f144e 0x22c05e83091876 0x2a0426d8b6c86eb 0x6545648a870b22) (w 0xdd4164826f019e 0x1b0c4ac8955184e 0x1f5c3e687cb0dba 0x36141dc837d0c96)))) (q (q (q (w 0x23d4055843d00ea 0x8c0d080311286 0x1448584ad06de 0xb2404544119282) (w 0x104620888148843 0x30ec133814506e9 0x250c47a8455942a 0x25643eb86c30dba)) (q (w 0x6d2243c08b0f9a 0xc424341b584ce 0x2b2c08944879182 0x4ac0918a8109fa) (w 0x3b415e805b0322 0x2ac2938837065a 0x44e16182c90342 0x18603080550761))) (q (q (w 0xaf4029805f0761 0xdb45be805380c2 0x44c49281630bd6 0x2ac16488670586) (w 0x1448584ad0342 0x17c243864880bf 0x17e4a088c10822 0x355c4928a0319b9)) (q (w 0x191c18f85590f96 0x31cc4978b4509d2 0x265c62284f306fa 0x9dc0758e0115e6) (w 0x190425389430156 0x26a461d411388a6 0x250c49281470247 0x64639c808b1282)))))) (q (q (q (q (q (w 0x6442f5870d1955 0xfc64081130586 0x129c018894108a6 0x2f2441b41138c82) (w 0x6444ee808a8323 0xc44a186470f9a 0x44e4a081131216 0x64607980eb0585)) (q (w 0x230402f81131231 0x380459082c080bf 0x229c1c782c304ee 0x250c25386410322) (w 0xcfa089c2cf0062 0x28c4df8479179e 0x28e22b80ab020e 0x28c1788773024d))) (q (q (w 0x20dc22b870d095a 0x250c15e818b0586 0x2174002890b059e 0x28e01881131232) (w 0x20dc07680e70585 0x2052051c88f0146 0x1cdc728839915aa 0x19843e784d30086)) (q (w 0x22c256836f0612 0x2464002800b1216 0xb3c018894301e2 0x273a021c077001e) (w 0x280c4b58a3f1212 0x138430e826512aa 0x1f343e589f709b2 0x192428f8a211102)))) (q (q (q (w 0x2f418489250cc2 0x2c485808b0f86 0x250c47a8935000a 0xcb41678b170062) (w 0x10c6c8818d125e 0x140463587928017 0x2c48c84a70c82 0x1a12005c2cf0086)) (q (w 0x20da021c2cf0af6 0x17c44780a30016 0x9400888c11282 0x2e1433285d28017) (w 0x9642c68d1d032e 0x4621d8031059e 0x317c15e876914c1 0x1c6a02fc4db0c82))) (q (q (w 0xfd42e940a39672 0x15cc1c68036820f 0x2e42f9860e8227 0x90c27840b98876) (w 0xf44093c4ff10c2 0x90e2f98a13078e 0x1832178c013166d 0xce410482438486)) (q (w 0x10ec01884db0656 0x91c58942098c82 0x28c3208209068e 0x10ec08980130c82) (w 0xbc2051c4a70022 0x44c00980a30412 0x1832051c43b094e 0x146c2f9801507ea))))) (q (q (q (q (w 0xcac19d849d188a 0x129c0898641055e 0x7fc08342098876 0xc244c041078062) (w 0x824083851a848f 0x10ec253857f0146 0x4c01880b90486 0x10ec25381130c82)) (q (w 0x41e3b5860c8173 0xd12121c5a5048d 0xb2401880b9063a 0x49a05cc0a30412) (w 0x49e1e383d1070e 0x1b7445883a9121d 0x13a4032864b0fae 0x354248801508ca))) (q (q (w 0x146c08084fb09a6 0x2e46508d190a32 0x44c008800f0026 0x49c05182c90116) (w 0xc4320843b094e 0x28e05e808a8023 0x20aa05cc6c31875 0x94c41e4101800a)) (q (w 0x48e09f81228227 0x1f5c184814713b1 0x1432588831206 0x2402093c27b0146) (w 0x48c2674209936e 0x1fca091c209024e 0x3c2c680770086 0x10ec091836b078e)))) (q (q (w 0x10e0188011113e 0x10c091c86d0115 0x13a43fc40438026 0x3332021c043055f) (w 0x11fc1cc80330ae6 0x10ec00a84e31c26 0xbc61b784ad001e 0x146218ec3890a9d)) (q (w 0x3c19cc43b19de 0x12b41b782f1063a 0x22c1648b48863b 0x20ec51082fd0612) (w 0xec42698ceb0062 0xdbc178831d1c26 0x178c43b095a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8120885333),(3,68726725189685),(4,9150409306713055330424),(5,16107708528),(6,93695846661227923003334678),(8,8892299023563042627705),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,80274013601924),(18,16711688304),(21,1333091880732368901),(24,16980123831),(27,1044953874766020741),(28,16979255381),(29,98967322140813),(30,139102516093015),(31,135254360342735),(32,127008962437301),(33,8892253987566768922745),(35,1697904891965546503),(36,1261029337617039367),(41,65289668987534631526391943),(44,14094852763866106617878),(47,623986766683907920267480154262),(48,972891881876021383),(53,139103724535895),(67,8560262142083846406279),(68,3910970979345934680104),(69,1474612),(70,76473450385145254554288181),(71,36573917216993208154103849),(76,1080964527896445060),(78,4828598636947109028843375716107094123302166532),(79,15827698258648691277843),(81,1474581),(82,609134811717862121814629720211),(84,626470506071713374553565503574),(85,1966243),(86,1491011),(87,9335160511064878801074),(88,116561118470237),(91,1824004582758588422),(92,238052656455716),(93,1531274456545533971),(99,4464621029224144510998),(104,81923415244853),(108,76472675527316921807872162),(112,1396163717401862163),(113,13209409044479287418887),(119,69823657410009289765150852),(123,544973491284549637),(124,117659959279767),(125,7121298999747529744529),(126,7121271971551890391199),(128,116558836736087),(129,262474118076930293647676858374),(131,115461308166804487269228638),(132,986375739636080784),(133,1387141674538803220),(134,10940039323),(135,981902930092851399),(136,563016481458937918),(137,1085495067304009901),(139,8389599253),(140,210015110176847),(143,124830151204858703735406647),(144,8560329648241446993975),(145,1085473625350619188),(147,68916593894194580804001845),(148,124825354434387696456892420),(150,8449478080004202184840),(151,4888635188179965094545521133240479),(152,544969643463712806),(153,218259904036963),(154,37782732139963465796493334),(158,16980418723),(168,10773132750418941878276),(169,10773348923201055662084),(170,732948758531360015135107252228),(173,107602810147447198309589033),(177,8449478085502700003490),(178,208923115888765),(180,810742502202318980),(181,1026915284316102788),(182,1026919682631049348),(191,70125667467944821708365989),(192,10847144907794660253702),(193,252559717282696764445979361284),(200,1080982120351064196),(201,8707894651364148945029),(202,8449568153646822473861),(203,8560320675682782093445),(204,4827787959671130988326630935019688),(205,1035927981531660455),(206,1035923583082487942),(207,1035927981531652230),(211,7181353014),(216,1085495068042248388),(218,15385134050510213914643),(219,1540282755446136851),(223,4464571480832150511656),(227,626466576546281779697438851125),(233,68727597809758),(234,1044953874766004359),(237,139102583783509),(238,72846267106950494580908201),(239,563016479579537428),(241,6247244621162532862840330308976646),(242,1135012671562997812),(243,869298094524063793),(244,102266259734690),(246,13578406981846893895725),(253,105016045478050),(255,130305081458861),(259,7674764372902818226318),(260,963886876879142965),(261,138554573168781),(264,32040039506532928642973762),(267,1396146124410445839),(269,9335137995808943300663),(271,8620969961437783543790998489710606),(272,9334921797192333410463),(273,74357535061933774001586313),(277,1080995317578129614),(278,1761487),(279,8560329705974398378119),(280,4169450606049742061616),(281,136904768422071),(286,309521886043794948979329105940),(288,36573769570976976991485972),(289,130300517490741),(291,68727597793333),(294,7748727289708029658852625431715862),(295,37480722248663321169739820),(296,1139536614571745468),(298,1085469776657268881),(301,118761618792534),(304,76170185817992933575458937),(310,609133602681357527047197876383),(316,8449626711987857039533),(319,8782592875431255397996262580363286),(323,623994323872435739779399057576),(324,15369674915),(326,4868352778273971378819967776604294),(327,1657386791655301168),(329,3732411555168788437774706762621020),(335,9334921797191528104095),(341,80273342496881),(342,1139528367697362984),(343,16174981325),(345,132506655170775),(346,100066162040855),(348,1139531665762689197),(349,9335097462319832539309),(350,855785096552431766),(353,131951194325124),(354,93091900287288364071419924),(355,562997787881807922),(369,14094852834784606609430),(372,12581165902558564524052),(374,562997787881824309),(375,16712007895),(376,596751784326134491001631318137),(377,119859586490514),(378,186931808477266),(379,132506654990502),(380,9076770979996205965462),(381,66527634972710),(390,8892199939423304171679),(397,4612194981816908087344),(404,869299742987010207),(407,1121528811319902262),(408,12618072893809425375254),(410,67102467358087024028598414),(412,8892366590203917820038),(414,9335034403677772824780),(421,80273342496835),(423,59485103001838242485684987619474292740),(424,32039670540121858879045636),(425,216060880781411),(426,887298196832829572),(427,896305396087570564),(428,950348591616016516),(429,124804368744580),(433,1459212463857246212),(434,1459221259950268420),(441,1031444175731146949),(442,517280378677184568945110980951429385175044),(443,1139547059529613432),(444,13577312605486698831920),(445,1026937276964839556),(448,1860047126156468231),(449,1468220762757849094),(450,1468229558850871302),(457,1040450275608510671),(458,544992185599705143),(459,15975128093302922223652),(460,1035945575865442438),(461,995412629463040040),(465,136905708314840),(466,2535563671855190644037171483623468),(467,93095184186088637749444663),(468,1261054628464869384),(470,72846340956982133346975943),(473,1085485170893922390),(479,9298280545262623301845),(480,262463237633895815541051154436),(481,136904097628375),(482,15053020595190753755202),(484,923326993851793540),(486,340319257460493890709275695937201821098118),(487,932334193106534532),(489,15237402456538739040278),(490,986377388634980484),(491,1697904892972613687),(492,119860593524899),(500,986407079945830559),(502,1720443784716337231),(505,15503941847),(507,8154397742013869072526),(508,500914421501820485028089689451089635967022),(512,563016477566214189),(514,16913473660),(515,8377581055865370199753447348756550),(517,136903627546793),(518,1121522215592526022),(528,106115288719412),(533,8781650092015765151889),(538,972890232742617221),(539,68623849726336265778669782494047690774),(543,125908511531156),(551,59155027340310336708069658296381251625),(552,15052948535398095282194),(554,63144577475242256951307492791922630697),(556,127008962699303),(558,7932928714644005372054),(559,139102651064453),(561,126035018141782973071532082),(563,487340848232942649150267219665915321368653),(569,169333179736117),(574,990910679170146449),(577,13208364209366274596947),(583,103366958029716177836752903),(587,999917878962077846),(590,14430101654),(605,6004321182253595136336352428212229),(609,124826092304153396034289690),(611,1085497267938148516),(612,1139538264443338957),(613,210015110283311),(615,132506520756388),(619,139104396026032),(621,869299743725289634),(622,1139532216122589270),(631,1139529467276443853),(646,990910129817403588),(656,224307217989731),(658,15436906723),(660,139101174407337),(662,9335174016364457664680),(670,9076870067985174962342),(677,1720442135448633391),(679,1085494518286434500),(682,128462463042699176935047215),(684,125908847091925),(685,1035927981531652233),(686,911158025127205117360901308456),(688,1697918088252940326),(690,1139547611097202740),(692,1085494519158710445),(693,122060556402833),(696,623997044324437732571468996777),(699,132506520756400),(700,125908847075476),(713,1085498367919267985),(718,1612356293946564646),(719,1860048775423967270),(720,1085494519158989007),(721,66526695055413),(730,13429734148748914294828),(731,25692699239116721896062996),(732,869298643609600052),(737,963876435948593238),(741,1117014217918627960),(743,1080994217999302828),(744,118211795673247),(745,1135037413527748780),(748,13208377720165357772847),(755,65894242622850079749456006),(756,8892393620597372477615),(757,15369724117),(758,139101174472756),(759,131957436235950),(760,131957436039342),(761,131407076245678),(764,65969227100266819955277148344132378645),(769,869295345141883030),(770,981897982156251268),(772,188022595969046),(773,1711436586065436741),(783,139102651064525),(787,9076770979996205940871),(790,14094924821460748320806),(794,14899912909),(795,13909408043659944566850),(807,113945723074663231493816342),(808,107599010140683813456879657),(809,1396146124611772457),(811,9187586552975898673204),(817,1711436585126060123),(818,8560118009301302583429),(821,262470492258846274375257702421),(825,138555311210682),(832,1711436585126035516),(835,115465550341421858787196990),(836,562165247750425886306405890005727933677572),(839,999913474875138108),(841,136903627645111),(843,4501501006575768625199),(851,1108018014988288207),(852,1751936540138848260),(853,16712122597),(854,1769950938648330244),(855,1787965337157812228),(856,1711436586065559605),(857,1751958533056086060),(858,1823994134176776196),(859,3318039),(860,1842008532686258180),(861,1878069770868924493),(862,15385147558008749203476),(863,1612345298024652847),(864,68725181440053),(865,3547445),(866,1391642524783001622),(867,2435150371610964312068),(868,69292256807205571728195901653097193508),(869,4501501006573151379494),(870,3318029),(871,1769972931565568044),(872,3186967),(873,1715933587817988144),(874,3350807),(875,1085497268072390820),(876,34156213174254881670037540),(877,2040039),(878,3547417),(879,3547421),(881,3219749),(882,3252517),(884,3350821),(886,3252519),(887,3285287),(891,15348082927576656674823),(892,16712081623),(893,3481897),(894,3547433),(895,262462330902642123870004674578),(896,14905446623357811671084),(897,1783483730447679532),(898,14352044320389790793794),(899,1819512527466643500),(900,1842030525603495980),(901,14499618272979467206722),(902,14295908557),(904,14942340130748496445506),(905,14757823148216879308818),(906,125359158239381),(908,4464575984431777759254),(912,14056905428455328612372),(913,106115221545127),(915,3137847),(917,138546787311701),(918,3547447),(920,169331032236068),(921,7748189982017836973216184903639094),(922,139103120875736),(923,120960776265887),(924,118211795656837),(926,106115624304689),(927,3318085),(931,3252551),(932,3318087),(934,14429708423),(935,3318111),(936,14610298737421724516418),(937,1878068121400131634),(938,1896082519909613618),(939,11363649242107861958661),(940,202326246514768),(944,33854018585804027250196524),(945,130857387729111),(947,1387164214124494853),(949,210022760947806),(950,1531274456545517588),(952,3468402264857574031380),(954,14765695121),(955,3514711),(956,1139528366354800724),(957,80273342496875),(960,756685010740740136),(961,1026900988382969956),(963,954843394345042004),(964,105562915258500),(965,1134987379439861884),(967,963850593599782998),(969,7932969247590541836447),(970,3449189),(971,3481957),(972,626467786025566774630070681732),(974,20771479608898944531284343423091736617),(976,3449191),(977,3481959),(981,4259612494375747470105333765986047986839797804),(983,819735405523927094),(984,1459212463857246217),(986,14698602709),(987,8892393607403165769904),(988,3481969),(989,1035908187637710950),(990,1860053722890649650),(991,16913178748),(994,37783101318059662709923844),(995,107605761626495690282967060),(996,1108005919353659527),(999,563017031751532604),(1000,132506655056068),(1004,139102919524567),(1005,7932955736241568268447),(1007,8191183131675536384150),(1008,132506520821896),(1013,1724940787072729168),(1014,1117012568181407864),(1018,132506655170765),(1020,16175038677),(1021,4612194980714644938793),(1023,16912449656),(1026,9076798003793396162710),(1027,1135006070466060309),(1032,869295894964773023),(1033,932349587141869713),(1037,136903694672041),(1040,1139536058171293783),(1044,86871217586308),(1050,1261055727171174407),(1054,1085495067303870637),(1056,1657386792527462447),(1057,544982288182992949),(1058,626470505997935415904483877033),(1060,119997324875349309469900804),(1062,16711983288),(1063,4464607518425262374934),(1064,49267047950581860596768774),(1065,9335178533160573698252),(1066,132506051084433),(1068,1616859344019447902),(1071,120960708763793),(1072,14765711567),(1073,1139531112919277652),(1074,15053034108739421585474),(1076,108210888628097960200814670),(1077,1139547611030266004),(1078,1085473625350774946),(1079,63472928973486646975964029054664237100),(1080,307042076661112988414421516332),(1082,4612235513113841639501),(1084,131400029118558),(1088,544968543817842708),(1094,76171219038349435975893189),(1098,16644776003),(1099,69823657405495246186627217),(1100,4706091021635264702560020798390408),(1101,544968543952085012),(1102,66498890031626629372354694),(1103,138552828133500),(1112,68727597662261),(1113,828761848245551251),(1119,1044961022799421573),(1124,1085486270741029000),(1135,37783101291044110716018729),(1139,37783396483985286208233492),(1141,8412584593506855805028),(1142,8855419053362740609158),(1143,609136625549358428175966994583),(1144,309519165997544756919495245870),(1145,279807395833728110513388732462),(1147,267425577478387965482737369108),(1149,1116972980930379896),(1151,1391679912071176228),(1156,14094852772111974023247),(1163,532372554131298492116389363766),(1169,210015110160455),(1174,124828380101250448532160599),(1179,1261030437128667143),(1181,92914571714612),(1183,6198664521646495924264),(1187,210015110283326),(1188,59152937974807478921969944492704645156),(1190,3416421),(1191,34156213174253781957345348),(1192,1387155418501308469),(1193,1387155418501275701),(1194,3383639),(1195,3383607),(1196,3416445),(1197,51509734935509093791522631834990166022),(1198,76171182117838041390915780),(1199,1720443784716410942),(1201,136903627645109),(1202,1139547610292068500),(1203,1396149973036736534),(1204,1531274456680013844),(1205,3383679),(1206,3137917),(1207,972894631594729605),(1208,563017030879060050),(1209,4612194981816908349520),(1210,169328817643570),(1211,139104932765880),(1212,127008962683044),(1213,1612349146651205702),(1214,119309897498708),(1215,968375087236694163),(1216,68727597793340),(1217,3121461),(1218,4501514520123564343376),(1221,626473526762809314453939830934),(1222,3416405),(1223,69822255308815611368489092),(1224,127008962699430),(1225,63140865380790449155214814394584612910),(1226,1337598229742911508),(1227,1040450275608510614),(1228,210015110414430),(1229,1121514519011033236),(1230,3449173),(1231,1724939137335443526),(1232,940942028867029695485570678852),(1233,968383332164452484),(1235,623994323909329235074851848388),(1237,120411020501151),(1238,139102651007180),(1239,517249969098023311461261407400700556984364),(1240,210015110414398),(1241,16711590057),(1242,9335020875283080339602),(1243,8389304373),(1244,3121511),(1245,136905372639416),(1246,3910993502292410744876),(1249,544965795038658580),(1251,1387138925356941332),(1252,7121271943510383976549),(1253,34156213174254881468891184),(1254,1139543212245614780),(1255,262470492037476332793191841836),(1256,16711868600),(1258,959370087072440467),(1259,1139548159443738805),(1261,136905708413141),(1262,229256563695669),(1264,9335043396581027332258),(1265,609124836751527081486377599138),(1266,16712081503),(1267,3416373),(1268,1139543211641512124),(1269,136353804878016),(1270,30528992889958886600376340),(1271,6247705145132758223098010373619716),(1272,12544200348018799616005),(1273,3514709),(1275,1878069770869030957),(1276,139102986403949),(1277,3449209),(1278,74357830281905344559308966),(1279,1139543212245672124),(1280,131407076245681),(1281,3383655),(1282,1139531116745195679),(1283,9335137999664684245200),(1284,7932987261437885997188),(1285,210013029646387),(1286,76473007681314534593249460),(1287,1531270607113969684),(1288,4612194981816908365865),(1289,131407076188334),(1290,169333179719730),(1292,1860047126156558406),(1293,8560262142083845914759),(1294,37782842991578438863134766),(1296,68727597662268),(1297,1391681012522254396),(1299,208915598770236),(1301,9076816018191838306482),(1302,1531270607114051604),(1303,136905372770519),(1305,1139514621721690274),(1306,1261054627659563013),(1307,1040457423171911813),(1308,13909408048608216727629),(1309,828762948898160788),(1310,122609909489750),(1312,1396149973036736550),(1313,1603336997177827369),(1314,4706086072895540253909463344054357),(1315,8560262142083107790981),(1316,10920927384338698674214),(1317,70126220825229387655159983),(1318,208915598770268),(1319,1531278304836354068),(1320,1396149423549374486),(1321,1531274456545771573),(1322,13134568224770857803817),(1324,8855464076159572877366),(1325,76171219038349435975893196),(1326,136904768676053),(1327,1117015316825890936),(1329,4169464099250867585028),(1330,1720497661390233703),(1331,13909259409475521249300),(1332,106115489980583),(1334,1531305793096949828),(1335,846777897297813668),(1337,945844527621631437004631547953),(1338,1387155418165714980),(1339,1711498158918287452),(1340,121510330744995),(1341,37783433354950489835978772),(1342,4612231013362102345748),(1345,186923151433810),(1346,1121499673590669445),(1348,1387155418031472676),(1349,36875853429412795251048468),(1350,9335137994714465665188),(1351,262463237744594295481530769412),(1352,13577312605485356417069),(1353,68727597359157),(1354,869299194035675185),(1355,188022797295635),(1357,1121513967375269942),(1358,1396146124611698710),(1359,1121531562716471480),(1361,1139537157682937943),(1362,563016481458921564),(1363,126035128835757662777286697),(1364,14631444613),(1365,1040437078246473768),(1366,999886538451083406),(1367,1612345296145604655),(1368,1108007568553975958),(1369,2256099848174853617755014588941136196970972809839218475054),(1370,14020088513050473570349),(1371,138551351550127),(1372,1139528367697477686),(1373,3210012724991399206932),(1375,120960709165215),(1376,132505916866705),(1377,14021128846212858257453),(1378,1044961022799282285),(1379,8560262142083107954821),(1380,846777897163571333),(1382,68725315903548),(1383,75565944255605904046964895),(1384,14765695183),(1385,4501514517372033490985),(1388,1333088032240345093),(1389,186925366042709),(1390,9335043411976606220476),(1391,1139511872942645421),(1392,1720442135448969310),(1393,1531292598487629844),(1394,126039851738173835412054036),(1395,76473745654667421699965096),(1396,136905708183736),(1397,117658348609669),(1398,136348636741672),(1399,972894631326163077),(1400,1108005919353659590),(1401,972895730301067411),(1402,15385147566807594008612),(1403,68725181661244),(1404,4990067043843388858165247916564642),(1405,1612350795918393382),(1406,4612194981816908087334),(1407,1121531562515169464),(1408,136905708314808),(1409,72846488539945770031890625),(1410,7969952807730374058117),(1411,139102919524511),(1412,544994935452770372),(1413,33551491928950896100589612),(1414,10773132750418941878293),(1415,262473513614020486333089488900),(1416,4464566959640202780692),(1418,4612194981816907989030),(1420,14093857468346309992470),(1421,1657386792527913008),(1422,14497259725),(1423,16980312269),(1425,139104999669869),(1426,574473397201542190603923783812),(1427,132506051084495),(1428,118761685909663),(1429,132505648423119),(1430,14020088513050473963580),(1431,139102583783545),(1432,7121271974299998347409),(1433,7121289990347775271057),(1438,68727597604924),(1439,8191322758108935544991),(1440,262470492258846274375257702404),(1441,72846340916445887671509161),(1442,68727597678654),(1444,846777897163235461),(1445,1139548160853319868),(1446,1080990368634101844),(1447,1035945576267300947),(1449,9076843046387410083975),(1451,1022420481855627428),(1452,118210386124854),(1453,132507124932784),(1454,986407080079966358),(1455,49872359518719451366989872),(1456,544982288719904821),(1457,127558852304982),(1458,8449437547608159715461),(1459,9076626847213997645974),(1460,8892393615649570152624),(1461,1612349146651205670),(1462,8523251547150365376687),(1463,8523251547150365401238),(1464,4464607518426269147177),(1465,8560329700476370092167),(1466,14056914436754229215254),(1467,9335043392732535292066),(1468,1612345298226036774),(1469,103912238424149),(1470,14631444615),(1471,262468980437398880948345544710),(1472,851249057238032476),(1473,8560262142083107987589),(1474,8560262142083711967365),(1476,1139516821281816738),(1477,1472735356159115308),(1478,13909308957866978517030),(1479,8043708269821393158276),(1480,16712081592),(1482,139103456428220),(1484,2150170653798176453410861072367660),(1485,1531274456545263635),(1486,124825649622825273462874167),(1487,15384967400829514850324),(1488,1117025211692490872),(1489,210013029621815),(1490,1333157309995941929),(1491,869296994543485073),(1492,1787965339640979460),(1493,13208377720165559099433),(1494,13208364209366676987945),(1495,1121531561441165481),(1496,202317723689008),(1497,15385071001762416369684),(1498,31133566403653505653219348),(1499,1031445275242471588),(1500,9335133490566693347532),(1501,3689691126247949647876),(1502,136904768684247),(1503,2150190453584401461496005454520324),(1504,9224480048822248685746),(1506,122060556378319),(1507,170428463505427),(1508,968380035039142047),(1509,9150553440594842026038),(1510,262460819671553603842240454660),(1512,869298094457921700),(1513,74357793388417197140197542),(1514,1711436585126027349),(1515,132505648406733),(1516,881511234947531170359544152068),(1517,1612350795918647334),(1518,13208332681418425950249),(1520,9150589481488032718968),(1521,1612350795918647366),(1522,119860593524928),(1523,1720545485649223727),(1524,98966181159044),(1526,1062975420302393508),(1527,59485184138905808780496886024922054700),(1528,7121289989799294664863),(1529,9076667383459068944534),(1530,202317723689040),(1531,210014103363639),(1532,118210386387095),(1533,13134644792563942072388),(1534,1603420021110743107),(1535,13577312605488510509093),(1536,1711436585461653564),(1537,208915598762076),(1538,1711436584052031547),(1539,208915598639163),(1540,1711436585461579821),(1541,68727597793372),(1542,1711436585461653596),(1543,9150553421901131186296),(1544,210014908588079),(1546,623994323909329235073576706212),(1547,15237433991081509568534),(1548,3911115112128344326210),(1549,1040453574210543826),(1550,136903694753975),(1551,1837514832556367876),(1552,195720251220004),(1554,108210298300759652438523911),(1555,188022327394323),(1556,1139547610292068540),(1557,544994935452770340),(1558,6896281739058667973788143892611076),(1559,8560329707622524969126),(1561,1112492474403037348),(1562,1603340847884836932),(1563,1139516820879220900),(1564,89462835188956368241614856),(1565,169333179719716),(1566,70126147164368727669645445),(1567,972894630655205523),(1568,25636462686),(1569,558512880086581315),(1570,1108005919353659542),(1572,1603406269162233892),(1573,990910679572979859),(1574,14020088513049668231213),(1575,108312969494662),(1577,16175055068),(1578,14610330271413866733609),(1580,1333121018260430853),(1581,127008023158934),(1582,72846488530926476014780590),(1583,7932969250889076744342),(1586,1387212592636117012),(1588,972895723387936791),(1590,195720251220036),(1591,210014103388219),(1592,1387137825576951828),(1593,981902929958592674),(1594,4501446954581060010003),(1595,1085488470972555423),(1597,1085495067505197165),(1598,16980517077),(1599,981902380337037398),(1600,972895731106373767),(1601,1387177408666705956),(1602,1139547059932299384),(1603,1396149973305188374),(1604,132505648357535),(1605,1085473625820594321),(1606,13208332683068297371689),(1607,127008492937429),(1608,210022760923230),(1609,999917878961037335),(1610,8892371093803612373128),(1613,1396149423549374502),(1614,65894242622850078675615876),(1615,1121517267924459668),(1616,1085473625552068770),(1618,954869236224139348),(1619,1261055728110698504),(1620,9335137989765656592546),(1622,13134568224772871299149),(1623,7859209291242790887558),(1624,14905446627756126617644),(1626,609136625549358428175966994566),(1627,70126110225840185393381574),(1628,62871669760841434258464913),(1630,13909353997715435724841),(1631,115154353777909426801123369),(1632,999917878961954951),(1633,10921215642202641129513),(1634,139103723774005),(1635,132506051117269),(1636,186925366026322),(1637,139104865656952),(1638,1085495068042231944),(1639,886439425257565840973453123667),(1641,421967749342159459622661963987299036446724),(1642,1612345298024800335),(1643,936845489248256133),(1644,881501563282706316697627066372),(1647,4612231016111821070402),(1651,66800826311575469116498056),(1653,14497210527),(1654,8154397711225463095432),(1655,1035950524204638342),(1656,954846144130785364),(1657,1139548160853319900),(1658,1044962122311065735),(1660,9335137996365948010660),(1662,15237519568273140015145),(1663,6752265023136403062824),(1666,1720437186975457367),(1667,1720437186371412047),(1668,63477573662617043647751899495975141380),(1669,1842008535035191302),(1670,136904567349432),(1671,107598382906348208862437427),(1672,125908847075538),(1673,1657386792527716400),(1676,1035925232349929606),(1677,139104060350652),(1678,132506990739632),(1680,1603340847884836900),(1681,68727597809726),(1683,1396163716931960851),(1684,16175055064),(1685,1531276106215890964),(1686,1540278906820018231),(1687,74962182511230070920511590),(1688,66526292500535),(1689,1135032458544029763),(1690,66526158282805),(1691,11363442076524398936069),(1692,15385147574503101579341),(1695,1387141674270367764),(1697,990910679573217413),(1700,7268863942938726662278),(1702,544996034964373574),(1707,7932955736241568268438),(1710,252559716987521837668862337028),(1712,1062977070777933988),(1714,132506051117271),(1715,66527702065219),(1716,132506051117201),(1719,1387137825308483604),(1723,1139543212245352635),(1724,106115221553215),(1728,186922681524277),(1729,196828688343107),(1730,7969952820925654245509),(1731,1031443076219551892),(1738,103374594981762691779313686),(1739,13208364209364596613161),(1740,9076798002144061571207),(1741,1080994217999245484),(1742,196820165517379),(1743,1657386790648406055),(1746,12080816263),(1747,1387177408398270484),(1751,1031443076219043987),(1752,1040457421158686884),(1753,981901280825409620),(1756,8523251547150365376678),(1757,72241878047170970334658756),(1758,4464598510126361813012),(1760,262470492037476332793527459884),(1761,136905708339413),(1762,2150158270771006118243477641109550),(1764,98530332310453589293457414),(1766,1607890078721253479),(1768,1860038328989499447),(1773,999917878961578119),(1777,210014103625815),(1779,262472003526792244406432153644),(1782,8412679160296561352741),(1784,51177306242105847302383458256748167174),(1785,262460819745340580137078677510),(1786,1720435536634175550),(1788,124833028351988749761298454),(1791,549495783079452719),(1792,999917878961954963),(1794,11363649242107862130708),(1795,11363649243207575085076),(1797,7010591510957521100935),(1798,13577312605488510918735),(1799,1697924137312157775),(1801,8117540287063663362181),(1804,1396163717401862197),(1805,2535603291982257610035363467460649),(1806,68727597293607),(1808,16712122552),(1810,1720443784716410974),(1812,126033652911562739270451205),(1815,1135026966690889852),(1817,1112516666678870180),(1820,1531292598890307652),(1821,277331515939669825596911108140),(1823,1035947774888738918),(1824,13134536697925339521029),(1826,1035927981732978822),(1827,1085473625350676639),(1828,9297983259302731743356),(1829,12544204851622588293140),(1830,981897982156013608),(1831,102762421355449467036540948),(1834,1603338098971279396),(1835,132506990280873),(1837,1031427681043259561),(1838,563009332754137141),(1839,132507124498601),(1840,981897982156128310),(1841,16712081630),(1843,16711688361),(1849,31133566480215799031472148),(1851,1121524412534521910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7628c84c50a35 0x314533436b8876 0xdac278851a870f 0x174a1b5c0310876) (w 0x163472b8665032e 0x65e01882cf04b2 0x22c50a826706e9 0x22c10480051106)) (q (w 0x1b74361895910da 0x65c32487d70f9a 0xbc444f836b112a 0x4c01180110086) (w 0x10e0058031004a 0x65e42b800510b5 0x256446e84551105 0x1f3400286dd0d86))) (q (q (w 0x227c32482090fae 0x21b40458e470062 0x26dc41542f1832e 0x227c0cb886d0116) (w 0x15fc68e436b8062 0xbc6178836a86eb 0x134c1968b811915 0x77403d87751052)) (q (w 0xd541ab854f0762 0x6c717801f0cc2 0x12b421d803107b2 0x22c440e812283bb) (w 0x1fe426980311076 0xbc40ee84ad19d6 0xbc4256843b063a 0xeba0eec0430016)))) (q (q (q (w 0x3cc0758a0906ae 0x129c594881c85e3 0x129c594882887a3 0x311463943f58876) (w 0x190425380eb15e6 0x1f2424e801a8823 0x115632084a701e6 0xf4422a841107e9)) (q (w 0x10c005843b03ba 0xf4621d83d083bb 0x146a22ac57316c5 0x355c03083ef87de) (w 0x320431980f30876 0x171462e4465894e 0xc9c26d832b1942 0xf1c21d8465064f))) (q (q (w 0xc9e1e3832688cb 0x7842bb86731781 0xf2c018819d1a32 0x10ec22d83271aae) (w 0x11941e4827701d6 0xb3c32083d10a92 0x9dc07583270582 0x10ec2a484650792)) (q (w 0x17a0f0c3d10c82 0xb3c2c6811305e2 0x121e253843b0062 0x20f42e2857318b9) (w 0xc402f81d704a6 0x203a02fc3c70876 0x67468c8229012a 0x116c11183271aae))))) (q (q (q (q (w 0x15cc23283c904ee 0x121c32084a70876 0x90c581422387a2 0xf1c21d80311266) (w 0x17c16482230116 0x1546ab405f87a2 0x3254579863306aa 0x17c1c689970fa2)) (q (w 0x10ec111811309b6 0xf2202ac3d1094e 0x78402a80f301d6 0x404416405587a2) (w 0x49c104405f81da 0xf24073836a8203 0xabc0cb82af00be 0x180c2f98e5e80bf))) (q (q (w 0xf1c1678259131e 0x13cc4b581068227 0x260434787cb0b4a 0x10ec1a282fd0c96) (w 0x402083c031113e 0x41c1298169099e 0xdac196886d0116 0xc444f81970226)) (q (w 0x77402a82af00be 0xa12021c00b0086 0x1561838a2703ea 0xf3a02fc261113d) (w 0x2a8c48941018066 0x44e0728104820f 0x1ec2093c8211221 0x7766158e5507ca)))) (q (q (q (w 0x78614080b51be1 0x1e6a104c4a90fb1 0x2cc22740b98172 0x51c4a68af51766) (w 0x8a62578c1c8447 0x240a121c8ff0d05 0x279c3644253936e 0x134c5534261828e)) (q (w 0xcac5b6426184c2 0xb262228a7a855f 0xc2461d84df0485 0xbc617889968487) (w 0x26820d1c1a3054d 0xc9e2d3894d12b2 0xdae22984a508ed 0xaa21e4cab5135d))) (q (q (w 0xa6c05682a50782 0x51c2d3823c8783 0x113e5a98b7287a3 0x2f92232caa9006d) (w 0x20b2243c431084e 0x2df42f3449181be 0x3272262c431084e 0x7f403f44cd802a)) (q (w 0x23b203fc0950122 0xcf20fec01f0036 0x76c46544cf8cda 0x14ee25488cc83b7) (w 0x19845968a1d1819 0x15de2ed88f08a9f 0x16fe25884ab1201 0x7f2121c7210485)))))) (q (q (q (q (q (w 0xf7430045c58862 0x260c69f45cd94aa 0x178e05e83090cfa 0x22a2f3c5f90e05) (w 0x25b460045f985b2 0x5fa332ce250c07 0xdb45db8baf090e 0x137c46583bf0bd6)) (q (w 0x300433f88cf09a6 0x389418487ef12b2 0x163c36d808b11a2 0x101433084b31cce) (w 0x1e8466a854e82ff 0x1fc434b898512b2 0x389428f85a70fde 0x234446988cf0bae))) (q (q (w 0x19ce330829b015a 0x5fa341cc01123d 0x399c46b84f31366 0x20bc28089108d0b) (w 0x344427788528d1f 0xe446584eb0d93 0x18843128639119a 0x163c73384b30caa)) (q (w 0xeb442246858d0a 0x2ef432a862318fa 0x12cc5c8858b0db6 0x23240e08b5a8de7) (w 0xf1c20a841b196e 0x2d0c302471b8876 0x146c18e83af006e 0x10ec36d82ef075a)))) (q (q (q (w 0x162c2598b910e36 0x174c68e43ad8d0a 0x284c302c22503ae 0x1c6e21d8cb714b6) (w 0x183c44681c11999 0x18142f941c18876 0x1c3403887e10382 0x15c43128cef082a)) (q (w 0x1bcc1d68dc314ba 0x162c36d84b31722 0x24ec46641c18d0a 0xb6406688b2875b) (w 0x116c07484988ae3 0x18165de81da8be7 0x1a162f185a7119d 0x137c1848a231429))) (q (q (w 0x198440d88af04c6 0x163c2598605080a 0x9f423146059cce 0x22c20583ac88c7) (w 0x399c4658e670c0a 0x16bc2d68dc0875b 0x2f42f184f51576 0x22bc46b817f0612)) (q (w 0x2b404588d3119a 0x163c17784b31036 0xfec73386610cea 0xeb427484e303fa) (w 0x67c12f81ca82ff 0xe8455b820100fe 0xf3c23d8d490ae2 0x5fc16c8b05195e))))) (q (q (q (q (w 0x206c733858f0db6 0x109c05586750966 0x138c0fe84190716 0x235a0bfc3ad09d2) (w 0x19840cfc8af0d0a 0x235c14988ce8403 0x22c16c827311a2 0x1c438a83cf0402)) (q (w 0xedc1d7840d006e 0x2ac40d858f0db6 0x2e0c161420189a6 0xe2c0bf845708e2) (w 0x138c0fe84270402 0xeb42598e6709d2 0x34440cf417f8b1e 0xb0c62584570116))) (q (q (w 0x806330807700e2 0xee412fc4570989 0xa4e1b685eb1a22 0x1ee40b78bf71565) (w 0x1f945ba896b0f2a 0xb642a787dd0fc6 0x13dc27a808b0d2e 0x67c06f85d70a3e)) (q (w 0x22bc46b88cf0ce6 0xa4c46888d3119a 0x206c05686db0402 0x19842c782ef0966) (w 0xeb40bf8e670156 0x7f20bfc1c11cc6 0x1cd431a8bc5198e 0xeb40bf840509d6)))) (q (q (q (w 0x286a0bfc4b30382 0x2bc20cfc1fd16fa 0xb5c04541c18c72 0xb662fa80248403) (w 0x26ac5eb8c891c99 0xdcc23b42ef903e 0x10f43fe43738736 0x21321c5c4b30a32)) (q (w 0x3034045888705ae 0x1fbc269895913ba 0x224c2188e250a36 0x140427e82ad1c9a) (w 0x2224441838b09e6 0x33ac16c888f0db6 0x2c7472642d78966 0x12cc67582d71356))) (q (q (w 0x18e4229803e85af 0xe2e1e58bb885b3 0xe2a16bc2d7103d 0x2b24045438b89ce) (w 0x5ec0be8b7e875b 0x220c25682ee82f7 0xb5c4488885000a 0x129c594881e85df)) (q (w 0x2212177c2ef0876 0x370439943cb800a 0x25e444343cf928e 0x22c61d8637027e) (w 0x222c43f8cff17e6 0x1f5c36182ef111e 0x2bba205c32d0c7e 0x1044bc82870712))))))) (q (q (q (q (q (q (w 0x222c43f8637110e 0x12b433a82ef111e 0xb5c44886490816 0x344412f8512850f) (w 0x97212fc5eb095a 0x17bc1be81f90856 0x8345578bf117a2 0xb9418483250116)) (q (w 0x134c1cd87cf05fa 0x1cbc31b888704be 0x13dc27a8a390e16 0x2b844af85d709e6) (w 0x25ac40f82871112 0x21fc32487cb1406 0xbbc447883f1116 0xa6c33082d71122))) (q (q (w 0xa1e66f888684bb 0x190401f839b0ab2 0x21fc12e888508a6 0x2244177888f1116) (w 0x21fc143425d85ae 0xb5c448888f1116 0x30fc5f4849c850f 0x17ac1b6843f06e6)) (q (w 0x12b41778781050e 0x2a4c045428788a6 0xb5c44882870e72 0x207a143c25d10f6) (w 0x213a143c2870e9a 0x2b841ca8483086e 0x25ac50180df0bae 0x13dc191899286e7)))) (q (q (q (w 0x26646918bf71472 0x1f344ac86611bc6 0xe6e32487cb12d6 0x1d241c2833107ad) (w 0x176c2b081810de2 0x19841b9839b0bba 0x19243e5895501be 0x4a434e83d68663)) (q (w 0xcc42b0800100a2 0x19243e583730736 0x97443d8287110a 0x2244445887f0cc2) (w 0x4a6177888f05ae 0x13ac43087d91c99 0x24fc442861f0946 0x224c23082d71122))) (q (q (w 0x20fc57c41298252 0x9761c6864105de 0x129c143c3f308c9 0x129c24d4331871a) (w 0x190417783310322 0x9761c6825d0c5e 0x186c30c8e4f1511 0x1f344c687d70d86)) (q (w 0x2ffc2994331818a 0xf2c44143858b56 0x103632488908817 0x22a139c2730115) (w 0x30442ff4419950a 0x30040f0442b8bba 0x198455a830104ca 0x24f401e890683c3))))) (q (q (q (q (w 0x20ac16a8220886f 0x10fe01e885700d6 0xc5404580a31135 0x341ca40a385fa) (w 0x1cb44b5831f1632 0x20243eb87cb1916 0x3601c80df0c9a 0x1204006821b020d)) (q (w 0x5dc38c400d8146 0x16434d83728147 0x344858b4d1632 0x1f2c4b5895501be) (w 0x76c01c89050c9a 0x5244a4400d8902 0x186c134839594c6 0x2c6427b84f508e3))) (q (q (w 0x37c6e882a501c2 0x1f344a687d70e5a 0x5c432687cb12d6 0x13dc1fc40e182ea) (w 0xfe40db8d0887f3 0xc841a2823518b2 0x1bf406f80e1063e 0x1f2c4b589550fae)) (q (w 0x5c432687d30f72 0x1cf41fc40e182ea 0x123418f832107f3 0x37c0b880e107ae) (w 0x1f4c3dc87cb12aa 0xc8c1fc40e18c9a 0xaa46ca8269063e 0x1cb406f80e1054e)))) (q (q (q (w 0x1ee43e589550fae 0x2374481864d0fa6 0x19bc59140e18072 0x292c2ea81e90bfa) (w 0x109c28183890332 0x218c1a28db3046a 0x47c26482bb063e 0x220c070856d0a46)) (q (w 0x1ee43e5882b10ae 0x2cbc18a864d0fa6 0x3403584810072 0x38601c843e80d7) (w 0x384035821b1215 0xe4240800d165e 0x1ae0fa8b1a801b 0x22a070c1570115))) (q (q (w 0xa5404541578522 0x7d6166808a8333 0x22a10dc3130115 0xa640454291852e) (w 0x336066808a852b 0x22a145c28b0115 0xb5404540cf819e 0x5760ae808a852f)) (q (w 0x22a14cc2cb0115 0x9c4045426f84de 0xaee188808a84e3 0x22a0afc15f0115) (w 0x9ec16f416782ce 0xb3613d82dc8597 0x5b20b4c27b02d1 0xc64045416d84f6)))))) (q (q (q (q (q (w 0xb76537808a85ab 0x22a16fcb490115 0x28cc045431195be 0xc565b3808a8627) (w 0x22a18ccb650115 0x2f2c04543f996ae 0x139e62f808a887f 0x22a2a7cc370115)) (q (w 0x2f24045457197a2 0x18164b7808a8bdf 0x22a30fcbf10115 0x2cc40454635994a) (w 0x1a16475808a8ce7 0x2b9a34dc9d70115 0x1ce404546f384f6 0x1c6651d808a8e2b))) (q (q (w 0x22a390ccaf0115 0x262c04547399866 0x1d0e5b7808a8e7b 0x22a096c12d0115) (w 0x14a404547699cb6 0x1dce13d87988a53 0x22a3bac8bf0115 0x2ddc045452d8a5a)) (q (w 0x1e6613d8a0c8f1b 0x22a3cdcca90115 0x9ec5f4430d861a 0x1f06625808a8f43) (w 0x22a3e1c9630115 0x275404547c9987e 0xee13d803a8fe7 0x22a0b1c1630115)))) (q (q (q (w 0x9ec40342218442 0x64e0c9808a8ffb 0x22a146c28d0115 0x9ec6d2427984f2) (w 0x6560ca808a900f 0x22a020c0410115 0x1174045481593c6 0x206e44e808a88bb)) (q (w 0x2c9202fc05f0115 0x2a4045427b84f6 0x22e2b4808a8153 0x15a61b08a0f0ead) (w 0x207648686db1209 0x1372267c4cf0d21 0x36c49b425b84b6 0x194673880a9043))) (q (q (w 0x19243eb86dd020a 0x49455682f29053 0x3544058813010a 0x20a648080bf1052) (w 0x24c10182730521 0x49419d832905e6 0x28da049c813010a 0x24440b381258a46)) (q (w 0x5dc616807f1226 0x4141538a3500ca 0x202c042809301aa 0x88430e88211052) (w 0x221405f882d08d2 0x216c48a85290bda 0x26343eb86dd0e5a 0x240455c86490f9a))))) (q (q (q (q (w 0x13b427284d30062 0x143c28584dd07f6 0x4943b9409384b6 0x4966d885230ada) (w 0x49c1af821110dd 0x24540468919024a 0xfec3e5896b11c2 0x299c0f9813f09ba)) (q (w 0xd743eb86c312a6 0x324234844708de 0x1f344c684d30126 0xc455c89010c92) (w 0x244c6ff8cd28407 0x1cb447089150406 0x299c01781f304c6 0x1b0c4a982ff08de))) (q (q (w 0x11a422486150fae 0x263426980930192 0xc455c86490f9a 0x28f428b40939202) (w 0x3646f640c9884e 0x216c15c85c70652 0xbf441684cf0d2a 0x324361884314ea)) (q (w 0x240432487d70126 0x2a2064c0311572 0x244a054c5ed139a 0x105420d8cfd0ace) (w 0x109c534851709e6 0x171c2e4833d0f1a 0x22140188ab910b6 0x17b45ca86950a52)))) (q (q (q (w 0x36634d866d0c42 0x13cc34f85d50a79 0x2c7c2188a690a2e 0x2e5434a85cf0f1a) (w 0x1a6c32f86210bda 0x140c21385168407 0xae40ff8337067a 0x2eac489820303ae)) (q (w 0x2a448c80d9024e 0x221434a866d0cde 0x32429485ed0d36 0x1f2c4b58a0310b6) (w 0x24c0188ab90c92 0x147c2eb88688127 0x24c4db889e8153 0x187466440c99202))) (q (q (w 0x1f5c39688b7054a 0x240432487cd131a 0x202a06cc093113e 0xc7c59e82fd01f6) (w 0x24c44f890101b2 0x151206cc0c9052e 0x16941ae815f07f2 0x293423782fd1222)) (q (w 0x245426f8b3d0c6e 0x1f344ac898d11c2 0x102410840fb8c92 0x7fe33086a1128e) (w 0xc3405f80fb1231 0x32414b80d90922 0x22dc049889f10b6 0x137c44f40d99202)))))))) (q (q (q (q (q (q (q (w 0x212207dc9010126 0x11bc30e877f0186 0xef43058d3909f2 0x3322061c959131a) (w 0x30c0ff8203888e 0x1cb445b88e1122a 0x1f3407d898d0fae 0x25ac35089470812)) (q (w 0x198448086490f96 0xd12061c093113e 0x2464061831f0766 0x198407d867f05fa) (w 0x1f344ac8093113e 0xbc61c40c38c92 0x1ad4110ca3500d2 0x332423788210892))) (q (q (w 0x1bf436e88e1017e 0x364442898d0fae 0x7dc48a83210e0e 0x198407d867f149a) (w 0x1f344ac8093113e 0x22dc19189010c92 0x245410187aa84b7 0x25ac0fb866111c2)) (q (w 0x26c1a886888407 0x1f12015c5db0056 0xac2378d2b01ee 0x29441738c9b02ea) (w 0x251c2fb85db0406 0x30342d6825b0d42 0x3ec33f8a4d0186 0x227c47089150cc2)))) (q (q (q (w 0x1bf439688b70126 0x1f344ac898d0fae 0x240432487cb12d6 0xa12015c0d9110a) (w 0x1b0c3e680cb1c52 0x34ac108409b8fae 0x3b4073878e8187 0x221411a8ba481b3)) (q (w 0x1da419f82bd02ae 0x1084137885b02c6 0x13cc48887df0b72 0x244c2eb8e2516d6) (w 0xcb415e874302de 0x1bf4501896b105a 0x216c32487d70f96 0x3242108093113e))) (q (q (w 0x137c34040ed8056 0x84439940f785fa 0x187c11a85fd0bb6 0xa6c470891515d6) (w 0x25ac35d80ed0056 0x2f543e987b90f96 0x19343e6895901ee 0x24c44f80c90b4e)) (q (w 0x20b406c8a271202 0x169c32687cd12b2 0xac0768093113e 0xbf405981de81ef) (w 0x20b2059c3ad0632 0x3dc48880b301b2 0x324137842101da 0xac049889f1202))))) (q (q (q (q (w 0x24644db81228167 0x24c44f802b0166 0x202a015c85b1202 0x1dac2c940b38882) (w 0x19f428b85a509e6 0x1af430b880b09a6 0xc2405980bd142a 0x1f5c3618031123a)) (q (w 0x1f2c4b587cd12b2 0x216c09189190c9a 0x170c1d340b39232 0xd2432487d70d86) (w 0x96405988b7068e 0x285448e40c99232 0x1b0c1318919011a 0x32414b86490fae))) (q (q (w 0x23644280b3116e 0x2a6a059c1eb0781 0x2402064c20112a6 0x2a6c17e895309d6) (w 0x194c54740d98402 0x154a076c263054e 0x1e8c23680f78c32 0x3b43928729131a)) (q (w 0x29d417f81450bae 0x941b689010192 0x5dc470891506ba 0x35bc26986db1226) (w 0x98c05e8e051222 0xb6c44282011536 0x14742c185428193 0x2a3448c85d70aa6)))) (q (q (q (w 0x221454d8177027e 0x1e8c36d891305b6 0x381448882830e52 0x22141008a9b04c6) (w 0x34dc54d40fb85b6 0x77e16d88850402 0x245417f80fb01d9 0x1b6c489817711c2)) (q (w 0x22141008a9b1ade 0xa0407dc1df05b6 0x98c05e80d90192 0x3b2064ca9b0402) (w 0x2f410040d99936 0x11ac614890083bf 0x24642eb85530c32 0xd7436d89130de6))) (q (q (w 0x1ca43d18725131a 0x96e23789008407 0x244406481770405 0x80413181df176a) (w 0xd7416d88851536 0x1c944f386db1226 0x77c39289e718ca 0x80e54d820104c6)) (q (w 0x6bc11c806901d9 0x1c7437d82b9835a 0xbf4190895b050a 0x35c52088e1122a) (w 0x5dc10182a701b6 0x2ed448886f31232 0x2a6c100826303be 0x221436d891306ba)))))) (q (q (q (q (q (w 0x16dc2df42e785b6 0x1c5c50185530c32 0x6ba179c177050a 0xc1406c8069132a) (w 0x14e4310865505e6 0x1a442eb832112b6 0x1bcc48c82e70d2a 0x2ed448888e1122a)) (q (w 0x35c520835d03be 0x98c10182a701b6 0xb6c44281770402 0x36654d86db1226) (w 0x1c7c4f9836d04b5 0x77c5da89110192 0x2a6c100826306ba 0x1b6c48982db110a))) (q (q (w 0x256a064c0d909a6 0xbf407d40d98642 0x279c05e828101f7 0x2a6c10082630e4a) (w 0x3ec14241df8192 0xc844ad80c9017a 0x238448a80d71482 0x98c0ef82a701b6)) (q (w 0xb6c44281770402 0x32654d86db1226 0x1c7437d82b90049 0x35c06d895b0192) (w 0x77c52082a70642 0x80413188e1122a 0xb6c4428a9b02ee 0x334a064c6db1226)))) (q (q (q (w 0x8e411b80690642 0x245401281ad035e 0x290438e86fb11c2 0x1c5c4ab82a701ae) (w 0x22140bb820104c6 0x2a6c36d891305b6 0xa9c06b80db01b2 0x245438b89571482)) (q (w 0x5dc100826311c2 0x244c16d88851536 0x32448e8a150db6 0x32654d820104c6) (w 0x504520832101d9 0xa7c41640d9828a 0x2442076c0c910b6 0x244c4e480fb909a))) (q (q (w 0x51601280c90db6 0x3b44428e7301f5 0x24744bb80bd1202 0x32436d8913028a) (w 0xb946088dc481db 0x260470785fd0cc6 0x1f4c3dc87cd12b2 0x1f2c4b589991a46)) (q (w 0x51633086471472 0x77e00d8015171d 0x80e40e80391225 0x8de0378d8511f5) (w 0x243212dc4270b89 0x249c26984df0ab2 0xa7e3308c010cfe 0x15b41d783910519))))) (q (q (q (q (w 0x361a15cc7c90a46 0x15c390828d0c5e 0x15e3e483af0772 0x11ec146c20b17d9) (w 0x23ec0b380cf008a 0x32e42dc40458f92 0x201c019835685cf 0x15e422b84c5075e)) (q (w 0x17ac688836d0526 0xbce2e888248527 0x51218cc4530e19 0x2bc412d43378b4e) (w 0x24ca19dc4a71c26 0xcec1be838d17c6 0x4432387cb1406 0x25143c589290086))) (q (q (w 0x114c64086410ab2 0x460188229094e 0x1c5412385a7105d 0x17442ac80430556) (w 0x4425384531902 0xa7c4dc8be2867b 0xa7e1c6893106fa 0xa7c0058ac1102d)) (q (w 0x1c541848559124e 0x320419e88fb0022 0x4611484a708a6 0x44709843b0675) (w 0x3204320833d11f6 0x4611484a708a6 0x4400e83190821 0xf3400f401185e6)))) (q (q (q (w 0x34424e8497003a 0x129c3108d430f42 0x126a14fc31908a6 0x189c07a8c45021e) (w 0x1342087c4a7007e 0x127408683d909f6 0x43c31080f506aa 0x12745ae801a81eb)) (q (w 0x1452086c38f094e 0x11dc07a810d0926 0x114c253810f1a86 0x2012008c3190022) (w 0x127400f84fb053e 0x129c00b87c10142 0x1c5401040a18632 0x34207ac85f0e9a))) (q (q (w 0x28400880f51a86 0x129c23c8453094e 0x96472b401188a6 0x138c116801e8143) (w 0x24ba07ac01109d2 0x24cc498891f154a 0x2fdc1c28b8a821f 0x25ac3ca87b90152)) (q (w 0x1f743f187e51406 0x175c28f8c0d0d2e 0x8dc03d40a98cc2 0xec42c38ddb0066) (w 0x249c1b68d87134e 0x230c4a089450152 0xfec22984811272 0xec46ed810080f7))))))) (q (q (q (q (q (q (w 0x114c1b68d870153 0x2a623a80a88203 0x169c005c00b11ad 0x1ec417883b1612) (w 0x11ec1ae80ab0202 0xb0c3a6810f08a6 0x404054847b06de 0xe4c01f86230c82)) (q (w 0x96c63982d909fe 0x114c25380ab03fa 0x13a427184eb09a6 0x212a03dc0f50022) (w 0x129c59540a98142 0x2ca40ef40f580f6 0x13a403d843b01ea 0x46253801109c6))) (q (q (w 0x280c2a886191505 0x19143e687cb131a 0x10ec594407b8bae 0x93424640f5894e) (w 0x4064b58955182e 0x36cc3388271159d 0x179465082cb07b6 0x181c30883431b82)) (q (w 0x19fc2d282fd03ee 0x13d428b84d3149a 0x232c08084f309ee 0x241c2b98121063e) (w 0x37c14d88dd10ae 0x198421d882b0c86 0x193a087c00d121e 0x77e06f890502ee)))) (q (q (q (w 0x1f2c0ef8959021d 0x24040d086490f9a 0x2840b28c52821f 0x397c27982e282cb) (w 0x37c465825902ca 0x25ac4aa87cd12b2 0x3448786490f96 0x1a7408041659202)) (q (w 0x19243e580df0242 0x15b431b89028243 0x241c46e839b0242 0x1f2c3308373120a) (w 0x220a0efc9010c92 0x77c485810f02ca 0xa8c30d8bdc821f 0x1f5c3e5872d1406))) (q (q (w 0x77e22d89b482cb 0xc9c603802f1799 0x8de2d3895915ea 0xf455c80310ef1) (w 0x1744462424d8902 0xa7e487883b123a 0x232c41285d10ef1 0x4445b42cb8062)) (q (w 0xb2c171c8b505b3 0x1efc487429f853e 0x1caa126c29f049a 0x129c24c429f8072) (w 0xb3c3c986330597 0xc6628080f10c82 0xb2e44f85010595 0x2064235835d112d))))) (q (q (q (q (w 0x192c0ce87cd131a 0x110c6ab87fd00b6 0x4ac18c82cb0c66 0x190407884e70a02) (w 0x236c43b883b118a 0x3982165c461113e 0x278427284ed045a 0xc44238b89068a)) (q (w 0x24e14f84610126 0x8b458f873503f9 0x24c1654319894e 0x6e45c24093849a) (w 0x18cc6ab82c1033a 0xd6424384cd071a 0x380440284970932 0x3c4253874d093a))) (q (q (w 0x22bc0ed85010c82 0xb2c049884b104a 0x834191824d08c2 0x2bec4684093863e) (w 0x20920dcc37d071a 0x76e250884b01de 0x76c22f8a9311b5 0x2fe436d88d9115e)) (q (w 0x20920edc63d1562 0x138c5f2424d8a02 0x76c40d42cb89d2 0xe4c1268d990596) (w 0x76e31e84530942 0x125a193c22b0ec5 0x9341c684a717f2 0x1f2c50181b88677)))) (q (q (q (w 0x23440bb88d70c8e 0x5dc0b241b9871a 0x187417a8d6482cb 0x35406382a711ae) (w 0x5dc4128501092e 0x26343eb872d094e 0x44465864b0f9a 0x14046b281b8867b)) (q (w 0x2f7430c882505ea 0x2634501833d06fa 0x232c32587cd0f96 0x180c4af41b98022) (w 0x86410e8130867b 0x15fc1b681b08433 0x6ec20b860e8687 0x8140688169003e))) (q (q (w 0x38cc29f8d87006a 0x15fc1b686230c4a 0x1f8427485eb0876 0xd400f83568377) (w 0xa2429189790d4e 0x17ac27481bb0672 0x6ee00883430fc2 0x201c13d80710fc1)) (q (w 0x6ee2bf81bb001e 0x18bc22b8c3d01a1 0xdb40dd847708fe 0x10a404341bb8afe) (w 0xd5c0d840878036 0x6ec3e4857f0512 0x10cc0ea41b186da 0x18bc3024087810e)))))) (q (q (q (q (q (w 0x21c0d8427b8eea 0x15fc0dd827b06da 0x28a043c4ad0bd6 0x1c409640a381be) (w 0x5bc0bb8d2e825b 0x6ee2f483128363 0x230c11a837d0f39 0x224440a80950762)) (q (w 0x184040806f1262 0x23ec15c812d04f2 0x25041b6828901a2 0x17ac12d893911f2) (w 0x21c25680111236 0x384c2b6839880c3 0x297c030800f187a 0x1894319862f08ae))) (q (q (w 0x11dc23f851308fa 0x96c00884ad06da 0x332c4a280870bd6 0x18640b883911b2) (w 0x95c6c3803b0519 0x335c0228ced0122 0x332c1b6800f00ea 0x17ac12d84ad11b2)) (q (w 0x1842e58085010e 0x36ba007c839102e 0x1fc03782c3155a 0x172c52f8085001e) (w 0x20e440b806109d2 0x21c25685eb04b6 0x25544b58058801f 0x91404183f68077)))) (q (q (q (w 0xaf2022c5b905ce 0x139a02cc1630842 0x5cc0f140618322 0x1fa42ab86c302f2) (w 0x198435e867f0f3e 0x21f203fc3090bae 0xb5c43e40858252 0x103204ac8910123)) (q (w 0x1fc44fd887d05ae 0xbf442141299c4a 0xc434d869110f6 0x21444182d71122) (w 0x1f2c4b58ae10cbe 0x4b616b88910c8e 0x21f20bcc0511be5 0x4a60948893025a))) (q (q (w 0x21f409482ef111d 0x32d4477810c8253 0x132431e838d04ba 0x2142b68523055a) (w 0x224443c8762821b 0x102c08688930db6 0x21f404286db1122 0x1042086c1291112)) (q (w 0xebc3c08cb506d2 0xacc12d8465089e 0x148c41f83f3094e 0x4a61c6863d0ada) (w 0x1b0c06282c5070d 0x100c27c412d8fae 0x10ac6cf859c83c7 0x1f2c4b58a030bae))))) (q (q (q (q (w 0x220a122c7d30f72 0x17ba12ec08509be 0x207c43d861914a6 0x220c19186bf10fa) (w 0x5ec2344279810a 0x100c2ab85510c32 0x2afc12d84b509f2 0x2634240887f064a)) (q (w 0x191c3e58a030f9a 0x1cbc2fa80851106 0x207c44586cf0efa 0x175c4af82e504f2) (w 0x1f2c4b58a03131a 0x2934330867f03ee 0x5ee32387cd12b2 0x223c13dc2ef10f9))) (q (q (w 0x43412e817b051b 0x21a20bdc1291112 0x1a8436786130e8a 0x83c2ce425d98de) (w 0xb9404442ad9822 0x7bc1ff82ad04ba 0x12044458b1b0bf6 0x1ee43e5896b1406)) (q (w 0x27e42eb86470fa6 0x43417e827b111e 0x5ec44981291112 0x1d1443284668573) (w 0xb163678709049e 0x2fdc43d89510bdd 0x1f5c36180851106 0x2c6a16bc7cb12d6)))) (q (q (q (w 0x1b3c162870f0476 0x263443f887d05ae 0x207c3e987b90f9a 0x191c3e58a030bae) (w 0x222c24080851106 0x93c16b887c858b 0xb141dd83ff0bf6 0x207c32387d30f72)) (q (w 0x2afc40f42c58bae 0x17fc2118abe85af 0x1ee42eb881f03e2 0xb5a0f8c6470fa6) (w 0x1ee40f885fb0846 0x7c62eb86470fa6 0x21c425f80930d41 0xab41ff8b1b07c2))) (q (q (w 0x175c0f882c5048a 0x1f2c4b58a0310fe 0xa3432387d30f72 0x222408685270572) (w 0xf2c04a817b0252 0x43604a80851106 0x136520804d12cd 0x333a0bdca6d0521)) (q (w 0x7c62eb861514ca 0x21444180050129 0x1ec69581e2851b 0x9e4383874f017e) (w 0x74c172898d1406 0x348c3e687cb0b5e 0x222c3248c0b1442 0x214441810d09a6))))))))) (q (q (q (q (q (q (q (q (w 0x4a4444888f0bae 0x9ec04a828d110a 0xa34116888480f7 0x43427684e51c9a) (w 0x15a203dc07b1126 0x19e423740858196 0x1f6458f8e4c812b 0x18dc44984a7045a)) (q (w 0x224413d888f0c8e 0x221c14688850122 0x1ee445887f00f6 0x24628080f50631) (w 0x2c7a065c4ed13d1 0x8b44d6410d894e 0xaa086c10d0253 0x36ca006c10d001a))) (q (q (w 0x20ac2648b0719d6 0x71c35585830c46 0x12cc0bf829b0072 0x3b4086800d06ee) (w 0x14b4086800d06ee 0x341bb817f0966 0x195c642400d821a 0x13ac34d86750c42)) (q (w 0x20b2076c00d095a 0x3b401e8c7f0e6e 0xd9c34d866d021a 0x12b427585ed15ba) (w 0x13ac56840ed801a 0x17ac3cc410d801a 0x96c28d41c7895a 0x12b427581e38716)))) (q (q (q (w 0x13ac08681c70ff2 0x155a006c0ed001a 0x36453a40ed9926 0x1fb436d8e3e821b) (w 0x236046891a838f 0x1de213cc00d1199 0x307a13dc039001a 0x14cc01485a90d72)) (q (w 0x21645f140298a6a 0x1cc03688fa851b 0x13dc203406d80f6 0x25ac4aa81190bbe) (w 0x46631d8b0080e7 0x1da403d429185a2 0x35c06d86a88573 0xc8c2008cb081af))) (q (q (w 0x22d400288b6858b 0x22dc01888cc85af 0x2e9c1a3427984f2 0xbbe3f586a085cf) (w 0x1820e6c1cd00f5 0x57c03d406182c6 0x7260e4807a82bf 0x31ba18cc6c3138d)) (q (w 0x10243b042e585ca 0xd0e049854a8673 0x20221a2c6db1225 0xd264058817000a) (w 0x2c221a8c0050f1d 0x281a1acc5b10c16 0x2ae21b7c43b0afe 0x6e21b9c8b7007a))))) (q (q (q (q (w 0x1be447d87bb001a 0x32d20dcc07b0586 0x6e42b9863d071a 0x6e6161835b0536) (w 0xdde27d84ff07b1 0xddc60584d31ac9 0xd541618a2f11f6 0x9a4612438f86d2)) (q (w 0xf1404e88510e12 0x2e346468b791c82 0x131c3c186bb0a3e 0x26344a68a031c72) (w 0x1f5c3e687cb0e5a 0xd2c1ad877b0c96 0x1eec0bb8c4f06ba 0xd5424082c308aa))) (q (q (w 0x21ca04ec0110f0e 0xb0c04e82698df2 0x29e204ec35500f6 0x164c42a8ac10836) (w 0xe4417081e48723 0x191c3eb827f0042 0xd9c25687830ba6 0xb0c32181970512)) (q (w 0x76403d834b0ef6 0x37c33a829b06aa 0x9442540218f1e 0xd54155802110e6) (w 0xfc41c785d28043 0x6e43c5809d0b4a 0xd5204ec35503b2 0xfc405441979096)))) (q (q (q (w 0xd54161801106f6 0x27402188468153 0xd5415580a9032e 0x276161835504d2) (w 0x14442698ac51815 0x15fc3c5837711f6 0x27409e8369145e 0xd6c16184a70876)) (q (w 0x1eba04ec355189e 0xd52054c031001a 0x843d7413d8512 0x9447d80430043) (w 0x1e2c09e85d30142 0x76415582c30152 0x212c1b3809d06aa 0x18ec01040a186aa))) (q (q (w 0x21cc14f86ab02fe 0x1e3c0508787000a 0xfba010c355013a 0x841bd843b0966) (w 0x2843c3800510e6 0xd54161809d0f1e 0x1e24054878a8043 0x2862c6807a813b)) (q (w 0x2aa054c29f1885 0xa7c21b40ab88aa 0x5fe21d825a827b 0xa7a0cbc4a90381) (w 0x41c10141b995b6 0x7662568b1c8383 0xefa101cacd053d 0x9bc40a425b810e)))))) (q (q (q (q (q (w 0x97e144825e84d3 0x1a5a13fc5951c75 0x29c05242898bc2 0x29e1a68b40814b) (w 0xab21a6c34d0cd5 0x17742bb42138426 0x6ee34581ba855b 0x1732039c37f00e5)) (q (w 0x12b414943558b52 0x88e11182608527 0x1ea130c58b00f5 0x56403d424b8496) (w 0x386070807a82b3 0x1ea11fc23f00f5 0x96403d425784ae 0xdde2c2807a84b3))) (q (q (w 0x1ea1bdc58f00f5 0x15bc03d438f8b02 0xe4e2c3807a8723 0x1ea1d3c57500f5) (w 0xb4c03d43b18af6 0xb6e16d807a85a7 0x1ea167c2cf00f5 0x6f403d4297852e)) (q (w 0x1e603c807a837b 0x1ea038c07100f5 0xa6403d415d82ba 0x6160c2807a8533) (w 0x1ea0c3c18700f5 0x63c03d41898312 0x6360c6807a831f 0x1ea0b0c16100f5)))) (q (q (q (w 0x62c03d407780ee 0xece2fc807a8317 0x1ea0e2c1c500f5 0x72c03d41c38386) (w 0x66e0d0819a80f7 0x5aa0cec1a10339 0x6840b4416b8342 0x72e0d082e082d3)) (q (w 0xb32170c1a10b21 0x31041e741a18342 0xefe2ca87aa859b 0xeba1e0c57f0585) (w 0xd5c1e084a702fe 0x5a21e0c3d50042 0x5a629f8543040a 0x81631f818d0ac5))) (q (q (w 0x23ec325812d1855 0xaac0a38789004a 0x4ec48b43cb813a 0x23ec04787890272) (w 0x1e0c1e0877b0696 0x15f40b441398796 0xb0c1e587830272 0x193209cc35b0042)) (q (w 0x2740a38dbd025a 0x1eec36d88fb018a 0x2ac1e0413b8272 0x4e43dd813b0f06) (w 0x169400340ab8902 0x841e081370a8e 0x27416180ab071e 0x14bc04a8b60800f))))) (q (q (q (q (w 0x1f344c680c5025a 0x302c2318980812b 0x25429985310cc2 0x19243e68331129a) (w 0x1e0038783013a 0x12a432e82db0f11 0x23ec16180ab04c2 0x3444cd4007800e)) (q (w 0x25600387870042 0x2ae0c682cf0579 0x2f418484d30d79 0x128401080d108fe) (w 0x1c3c3864b0f9a 0x1e04a88fb013a 0x9204ac8b10139 0x25447d412d8556))) (q (q (w 0x34423f84d3025a 0xd1a010c7890042 0x8204ac259059e 0x1544de4021895a) (w 0x4b60968788826f 0x843c3800706a1 0x8609688fa800f 0xecc32e4007800e)) (q (w 0x4e61fa82c2825b 0x4e43c780050041 0x13cc2568d288277 0x1e1c16180df0202) (w 0x1e3c32487cb0276 0xd5a080c0210272 0x10c14c820503ca 0xd6c15581010f5e)))) (q (q (q (w 0x84003809d0cea 0x3362080c2c3074e 0x10c3c441e5814e 0xd1e65387af0663) (w 0x1c1558b0d004e 0x1e3c32587d70dba 0xd1a1a8c0210272 0xd4472a81dd069a)) (q (w 0x1c14373873b03ca 0xaac3bd834b0e22 0x1f5c36e813b000e 0xd6428f89f7129a) (w 0x1cc3e689590cc2 0x192c3e581010f76 0x8409c878f013a 0x2a5c06f86fe83bb))) (q (q (w 0x1d4c2f08489128e 0x7742258de309ea 0x1c3bd866113ee 0x147c4b589550f9a) (w 0x192c3e581010f76 0x8409c878f013a 0x841558330800f 0x15cc08f41018f5e)) (q (w 0x1eec32587cb0586 0x8409c878f0146 0x15cc090411f800e 0x4e43c780210586) (w 0x138460541dd8f76 0x31645ec41e58b62 0x16cc56181430e76 0x13dc0f28de70e0a))))))) (q (q (q (q (q (q (w 0xc840ee8de303a6 0x404051811f0646 0x25344ac896b000e 0x1f5c3e687cb0dfa) (w 0x2743bd834b0c96 0x4ec01081390f1e 0x4ec3c380870f06 0x43c48740078586)) (q (w 0x27614b805e8043 0x10b428c85031075 0x227c5eb8e2e8203 0x138c5608818821f) (w 0x40644f8101021e 0x30408280270505 0x36e40ac84da821f 0x1ad208fc2cf0392))) (q (q (w 0x126205bc0b71736 0x188c5f0849f073a 0x303c2a3854106d2 0x234a09dc54706e2) (w 0x23da0acc939004a 0xba4234861d0c32 0x2841db41d3828e 0x2404280882a83bb)) (q (w 0xaae229850c83cb 0x672161c2cf057d 0x153454e40818102 0xba630c80df1a5a) (w 0x2932198c0050041 0xf40e0434789c2 0x88a0e0c481198a 0x76c468434b8b4e)))) (q (q (q (w 0x113c01b800683b7 0x15b4291822b0826 0x8ae1c6863d0ec6 0x2d605a82670505) (w 0x12e025804f0209 0x13e1d8838d1131 0xd3606d84030705 0x2bfc02b862312b9)) (q (w 0x1fa1a8c36d0b06 0x9d408f407f86fa 0x92c11f816d03d2 0xec40c6807b0392) (w 0xb4c1bd865a823f 0xb04113819c82db 0x67613b80eb12fe 0x7260e68e450391))) (q (q (w 0x271a113c15f0e31 0x42a016c02f005a 0x100c244410b8602 0xe4461742758916) (w 0xdec54f4357831a 0xafc0fd81c486b3 0x18ec258816c86b7 0x99c5df834e82db)) (q (w 0x16cc26a86771516 0x1e5c4f98d2108d2 0x1c5c38e871f1406 0x27b4142835f06c2) (w 0xa7c222851f028e 0x266435f8b98869f 0x147c58586a112f6 0x103c3db435f8cc2))))) (q (q (q (q (w 0xf065b4849e873b 0x86c2dc818504d1 0xe761ce83c08797 0x6261d3818913f9) (w 0x5400d801f0271 0x22ea09cc4ed09ca 0xc445a43a78062 0x33e21e0c8cb001a)) (q (w 0x5400343cd93fe 0x2f5c00ac01f0036 0x7e04180808037 0x128459587b50035) (w 0x26ac28180148037 0x1454271817e8103 0x1422041c4ad0a32 0xc7452d80810836))) (q (q (w 0xb7218ecbd70a32 0x3cc22e42dd81c2 0xb72079c2990316 0x2afa16ac29905aa) (w 0x18c40bd42dd82fe 0x5ee2a3854106ba 0x7ee15b81fb0385 0x73215bc0050055)) (q (w 0x2c3a03cc25700f2 0x226c4e1810b060e 0xf560d289c2879f 0xf66291856d0991) (w 0x22ba1edcd130849 0x9c451543ef8676 0x9ac22487bc84e3 0x3fc370815484d7)))) (q (q (q (w 0x9fa06bcad901ae 0x7dc33d40ff87ca 0xc0460241f78f9e 0x4c00c800684ff) (w 0x5840e64013803a 0x2a7200cc0770726 0x1e8423c401d9752 0xed41d7807707d6)) (q (w 0x128c229838d18b6 0x864352416186ce 0x149405243b58646 0xe442a040a5802a) (w 0x1b6c00b819c87cb 0x10e400a40178c72 0xd9c052419d885e 0x1e8406882f90ab2))) (q (q (w 0xdac2528c9f1a86 0x29631c86db08a6 0x12a4280817f0a21 0xb6c32e40d18412) (w 0xbbe2eb82ee85f3 0x16bc55a8c710da5 0x243c46f890286d7 0x3401888c287d7)) (q (w 0x137c008890c87eb 0xfde46c83f5128a 0x101e46185d11071 0x102e18487fb124d) (w 0x20aa206c4df1219 0xdec32a440f89be 0x208a208c4a90c72 0x3425485150a02)))))) (q (q (q (q (q (w 0x134c1e144138062 0x140420743c387ee 0x101405283c38786 0x10561fb84d30826) (w 0x34620280d11049 0x29626980a50161 0x150c2d2851d1395 0xee41be80350a8e)) (q (w 0x286201ac371006e 0x65c28e87b306fa 0x108c0bf895d0bfe 0x12a42c18371006a) (w 0x105405280d0806b 0x87a01bc4d307ee 0x29619182171b3e 0x34fa058c5d917dd))) (q (q (w 0x1db470241979446 0x74a10bc9e7131a 0x65c20341d38b4e 0xc2405e80370cc2) (w 0x251210fc3f5128a 0x87c48683f5136e 0x1404136421f91b2 0x311400a426d8c82)) (q (w 0x7a21dcc4a7093a 0x4c19441e98026 0xfde00985b88653 0x3f2203c0131665) (w 0x4c18940fd8026 0x1056009873c8627 0x48a20bc01309b5 0x4c3cd41238026)))) (q (q (q (w 0x3be00980ee8837 0x9a20b1c01302c5 0x4c12a42698026 0x4be009812e84ab) (w 0x19ca178c01305e1 0x4c18644278026 0xa4e0098292861b 0x11202bc01300ad)) (q (w 0x4c02c40458026 0x6ee00981ba80b3 0xb9a214c0131345 0x4c03042e78026) (w 0x7ee00981fa80c3 0x13a1a8c01306a1 0x4c08f404f8026 0xf2e00983ca823f))) (q (q (w 0x20e2009c01306b5 0xe34143435b81ea 0x8f447f8e06850f 0x5dc086423d828e) (w 0x1952086c6c30e5a 0x340d0442f86ee 0x1a4c46844318536 0x104410f44339176)) (q (w 0x10e61fd8c2c886f 0x18e420284310cb1 0x10c621b821f0956 0x1b6c2c181d3123d) (w 0x113e06d838283a7 0xe8c48f85a70479 0x8f636d8905018a 0xe8a1f5c6ab07d5))))) (q (q (q (q (w 0xfaa229c4ab0c72 0x18e4008823d0d82 0x10c433a800b0956 0x8f621b821f006e) (w 0x77a1f5c6db0865 0x5fc1dc803f1652 0x104c3ec84ed0272 0x10142558639115e)) (q (w 0x344116813883bf 0x12ac20281df183a 0x77e06283d081a3 0x441488905123e) (w 0xf4636d88d11176 0x114c52c8e1b1171 0x200c21e8a468827 0x10c62c184ab06e2))) (q (q (w 0xdf4279899f1c49 0x18bc2eb849b0932 0xee41b481690a3a 0x160c16884310322) (w 0x2c25586391a1a 0x232c0ef88ce86d3 0x104c1b480110d26 0x198400583d10bae)) (q (w 0x87c01b823d01a2 0x156c0e64037886e 0x174441840d1838a 0x1be401b41cd9176) (w 0x7c0954037843e 0xfd44a2401f8562 0xdac4e7412b91b2 0xf243f486c30216)))) (q (q (q (w 0x87e007840c83bf 0x77c57e820f0635 0x175c33080bd0612 0xf7c4a741df8b4e) (w 0x23e40ef423d87c6 0x169c28f823d1272 0x13dc14641df8bae 0x1d4a11ec66106fe)) (q (w 0x19943f7894d1a1e 0x77c27a84b91a0a 0x249c2d3851f047a 0x198401b891b043e) (w 0xb3c576811e83bf 0x169c33085e31186 0x1c9c4d8428d924e 0x87c14642b19c32))) (q (q (w 0x4ac46c81df1262 0x6404c41df9282 0x2f4c195823f16da 0x6341d8852319ea) (w 0x87c20540198c7e 0x2664a0812b03be 0x25a20efc4850209 0xac210fc90d018a)) (q (w 0x13dc6f38dc10bba 0xa32158c3070602 0x3c49387fb001e 0xac41f682cc8637) (w 0xc2418d42b1860e 0x6ac03486b8859b 0x9f45e9818d106a 0x230c3de863f04ce)))))))) (q (q (q (q (q (q (w 0x8346088133042a 0x1d441e283bf0562 0x242413f867f139e 0x25ac3f385230ada) (w 0x249c36e86fd12aa 0x16bc3b7876513e6 0x111453d84690b4e 0x23e4166890d018a)) (q (w 0x26401b891b1272 0x24c409586611282 0x3c14689408267 0x25043fd81ab8256) (w 0x856095800f124e 0x30430c86f70d5d 0x1f1c29980b518aa 0xc040d5814706aa))) (q (q (w 0x23e40078927042a 0x24c401b891b1272 0x1e543f486c312b2 0x19ec3f287b90fc6) (w 0x250446c81330b5a 0x30604c812b0cc2 0x30448680c50591 0xdc48d81330b5a)) (q (w 0x4ac33089410132 0x52c61d40c191b2 0xc944de872f0d5a 0x132c17580df01ba) (w 0x130c3048a97128e 0x1f74361895512d6 0x198449c88f90fd2 0xdc48d844b09ea)))) (q (q (q (w 0x251c26589bc81bb 0x2432099c4f512d6 0x374358414b94a6 0x30409586610132) (w 0x21d401780a68183 0x147c4b98bfb1a42 0x118400789270b4e 0x13dc10f86611272)) (q (w 0x25ac4ce87951c4a 0xdc48d87dd0fc6 0x4ac06086610d62 0x52a053c9410132) (w 0x25646068927001e 0x112c68287ef131a 0xdc48d80c1014e 0x2664a0812b0132))) (q (q (w 0x157a053c52307c9 0x306291818d0722 0xc7206ec1b519a5 0x52e21d8087095a) (w 0x2840a582ed1219 0x251401b891b0132 0x251409a88c307ea 0x98c46c893107ea)) (q (w 0xdc48d88c301be 0x52c163890c826b 0x4d46628573128a 0xdc48d88c304c6) (w 0x33ac2e541358132 0xdd20d5c7f9095a 0x16941a789271742 0x24e447c8e5d0612))))) (q (q (q (q (w 0x3141fa89450132 0x25401b891b088a 0x2640d5890d065a 0x16945d08d1c812b) (w 0xfd44a280991cba 0x15cc01b891b088a 0x6ac48680951262 0x20e446c8099026a)) (q (w 0x188431286c8812b 0xdec17c40999b86 0xddc4e488b8826b 0x1b6c45d84af0cba) (w 0x80c45a41ab85b6 0x87e10188ca842b 0x2fdc33e84f711e1 0x25ac3f48e251a0a))) (q (q (w 0x37fc14087170d86 0x9fe33085d704c6 0x13ac04c858303c5 0x9e401c84b30782) (w 0x78e04a8405006e 0x9fa09ac4b30269 0x23440568309017a 0x4d446688af0db6)) (q (w 0x9fe0058095006e 0x22dc06488df01f5 0x1b6c01b8913119a 0x96c1d140fb812a) (w 0x1b0c3f486830966 0x19d436d88bb1a7e 0x1b12146c0bd0612 0x98c0bb8d3f01be)))) (q (q (q (w 0x22e412d8dc28563 0x2e4328425b9cee 0xac412d80b9828e 0xc2433a80bd051a) (w 0x22ec176890484b7 0xa341588214851b 0x96c36d8309017a 0x25413f80fb0016)) (q (w 0x87c46640fb8016 0x25401b816d026a 0x1fc1d7416d8612 0xa4c1b6817f09a6) (w 0x231c25985830bd6 0x2f446986db11a2 0x1fc05c88ce80ff 0x25411486db11a2))) (q (q (w 0x51c121407f82da 0x240414889110b4e 0x25401b80bd119a 0x197210ac07f02da) (w 0x241416884df03a6 0x2f425986db11a2 0x94c148821e83a7 0x85418481d30172)) (q (w 0x2c07d816d00fe 0x247203fc1e3012a 0x1c400340b984f2 0x3244dd40fb80ee) (w 0xdc480807f119a 0x2f5c04040c9812a 0x3f40eb80d082db 0x26dc05c41d39022)))))) (q (q (q (q (q (w 0x52064c0c9006e 0x10ec4128c77140a 0x13ac16d862509de 0xf044bb84af1b86) (w 0x25403f8261080a 0x8566bc8aba83c7 0x145210fc1350129 0xc240cb84d302da)) (q (w 0x22bc41280bd0cc2 0x232c2578dc30c76 0x1fc13081e3043e 0xc2410a416d812a) (w 0x208a0cbc0c5053e 0x65c13086db03a6 0x1fc12c809505b6 0xb6c13082330192))) (q (q (w 0x22ba0cbc09500fe 0x65c064829f05da 0xb4c5c8416d82da 0x5b603f809502da) (w 0x65e679862919f1 0x26ac0408b270029 0x2e420e9c4af17ae 0x17d404a80250342)) (q (w 0x22d20d0c16d00fe 0x78e14f840512ee 0x85604a82290341 0x1fc10a81d31049) (w 0xe41e041d3812a 0x233c184834e8073 0x231c46580c50d56 0x1b6c012815911a2)))) (q (q (q (w 0x18ec0b6807f0bea 0xe444f80950342 0xde0e980370192 0x1fe1d781d50731) (w 0x2b438181030039 0x16a4108401d8536 0x2f9c25f828f1082 0xbfc00e8343076a)) (q (w 0x1f2c4b5829b015a 0x1f5c39687d30f72 0x760f980370c92 0x1cb413182190149) (w 0x1ee43e5896b0fae 0x25601b86490fa6 0x302052c1ef1521 0xca417340c18c7e))) (q (q (w 0x326203830f062e 0x2f401b8a2d16c1 0x41e083893282db 0x234a0d0c3ef11a1) (w 0x74e0d3893d001a 0x32641180c91001 0x2664608828f0421 0x13640ff82ad137a)) (q (w 0x91c458810b0b5a 0x7563308037017a 0x23320f7cd8111b9 0x1ac14242158056) (w 0xf04487406b98e2 0x15440bc85528433 0x175c052806a82f3 0x1bb425d86ae80d7))))) (q (q (q (w 0x87e17289bc814b 0x44402a8aaf1379 0x22e2114c0370216 0x233a119c8bb014e) (w 0x19f42d288d1014e 0xa1430b813f165a 0x348a121c3090502 0x91e4de8b450672)) (q (w 0x185c30d834302f1 0x6fc01b41798bae 0x16542cc815a837f 0xc1c2d98a2682b7) (w 0x348c19c894684a7 0x1b0c02a810b137a 0x25ac3e689590fae 0x96e01b86490f96))) (q (w 0x2312130c38f0799 0xbec047427f86e6 0xc62047c03702ee 0x191c44d87d703e6) (w 0x8bc00341f3806e 0x304470e8a48845f 0x1f2c4b587d70dfa 0xa3633080370c8e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,8120885333),(3,9798992004),(4,9150409306713055330424),(5,1966192),(6,16980123703),(7,136354811519096),(8,1761493),(9,4990047223805073543605530114949160),(10,14631420108),(11,9187446923794593243177),(12,72544072604070234184671272),(13,16174997717),(14,11327897825714887876446534501207883035777821622276),(15,4665503911648129457602633040797737),(16,9298122900026224705591),(18,16711688304),(20,59152937974807478700554955917302505478),(21,963886881442832470),(22,1387146622072692741),(24,16980123831),(26,41875732781496597055259947311569887280),(27,983093),(28,16980279383),(29,1860047125552488470),(30,139102516093015),(31,135254360342735),(32,127008962437172),(33,106115153993840),(34,66800826248541567678816308),(35,1697904891965546503),(36,1261029337617039367),(37,153936392781831),(38,1396149973036736519),(39,69823436044575707520630824),(41,65289668987534631526391943),(42,14020912673427523215380),(43,594281345004101860834147860532),(44,8449478081103512387636),(47,76170222711481077169332276),(48,72543998754043544495751220),(53,111232539107858675455598612),(54,9150242665829321605160),(56,9195020328),(57,1860055372493676623),(59,9195003944),(60,8560158546095391252520),(61,8560118009300832550952),(63,70126184012817579743232196),(64,1004421478455279775),(65,1818837),(66,12545173134338767101957),(67,16175112405),(68,3910970979345934680104),(69,1085494519158644788),(70,9150548936990583865384),(71,463907049194299433),(72,16980304031),(73,68177841610799),(74,508950742049398831),(76,76473745650165471340331221),(77,1697903792789823493),(78,76170222711448091618607144),(79,15827698258648691277843),(80,16175145000),(81,544992185599582249),(82,65968943136628848370025204495675359238),(83,1062976521021718568),(84,68177841807427),(85,8523265061247782141992),(86,1491011),(87,9335160511064878801074),(88,487303127007551872439725255637095915380780),(89,767575114309623100191906381828),(90,169328347742227),(91,122416283436329225825599492),(92,14362312790),(93,1531274456545533971),(96,1071983720276615208),(97,6896281737245057883437319374520340),(99,4464621029224144510998),(100,1139516820946337846),(101,139104395829436),(102,117107988783156),(103,117107988668468),(104,574473698252265859756737200168),(107,6003840850638056921242578800795669),(108,767554863326373502959562833957),(110,2556434542849311841009176983581035989935216990028468420612),(112,95118829191208),(113,13209409044479287418887),(118,886432171481282662989432143895),(119,8523395679932774604932),(121,968374534258720808),(122,16174997663),(123,1612349146651058214),(124,117659959279767),(125,9799016488),(126,869295894964830367),(127,33853944789815585354924076),(128,1135039611745779836),(129,262474118076930293647676858374),(131,1035945570361876582),(132,986375739636080784),(133,1387177408666705940),(134,1072088114355771227175840555049),(135,11364455386441161293829),(136,563016481458937918),(137,693330445517359356725396832262),(139,8389599253),(140,136904567095479),(143,571997214042835696264117919784),(144,8560329648243057811511),(145,132504104656948),(146,9335092958718191763509),(147,1139536064412590180),(148,16980304076),(149,16644014200),(150,1121523865060016168),(151,596757225119624645330263810207),(152,544969643463712806),(153,1022576255292706683253550399532),(154,16711688232),(155,63144577091458477357537259270785318932),(156,139103053734094),(157,5030621959530304079452301425893496),(158,68177841971287),(162,37783396483990237702078530),(165,1135039612819521749),(168,10773132750418941878276),(169,10773348923201055662084),(170,732948758531360015135107252228),(171,846777896962129972),(172,8053981291),(173,1603406818850545705),(174,90718635196456),(175,125905154768936),(176,70126220901801577576570920),(177,1031430430359216180),(178,13909308940825689251881),(179,125905155432500),(180,70126147164355527891656745),(181,1026915284114505769),(182,186922681532469),(188,4259929637874268189947728837650233844595785768),(189,6896603643066257636832965005320244),(191,1786065),(192,10847144907794660253702),(193,252559717282696764445979361284),(194,100617059360808),(195,96218475716648),(196,9076883578784056729640),(197,100616522227752),(198,127005875298344),(199,127004801294376),(200,1080982120351064196),(201,8707894651364148551732),(202,8449568153646620778548),(203,9335137996365947961508),(204,828760198978109492),(205,1035927981531652137),(206,14631444625),(207,72544109448031431428210823),(208,118210385723446),(209,93693780387188791245578262),(211,7181353014),(213,616558521985276792214445801512),(216,614090199131996715687700930599),(218,15385134050510213914643),(219,1540282755446136851),(220,22817726549),(221,626470506219318860588716105780),(222,128104984256552),(223,459414994439020584),(224,1139477233024032821),(225,6789194543930004275240),(226,8560118009300832780328),(227,981897982155620454),(228,574473698252265853157117050920),(229,1116998273120780329),(230,1035946126090223670),(233,8322375766),(234,520012607390291755392791312127748972388396),(236,1745101),(237,118211795746918),(238,8892303535410013863976),(239,10330604571075469803528),(240,7708078258234935679737127974010886),(241,9187307311102673215542),(242,122609774280788),(243,869298094524063793),(244,12483674284),(246,13578406981846893895725),(247,186931204350005),(248,945894397951657019323762663507),(249,30240126902292),(250,136901614297140),(251,14020088513051010760749),(253,472950223541218124266982146088),(254,131956026753228),(255,945823972857008602061629571134),(256,136902151184436),(257,5839167548),(258,8560329705973257527336),(259,7674764372902818226318),(260,139104932815063),(261,138554573168781),(264,32040039506532928642973762),(265,1720571877149515823),(266,117661972242518),(267,126034243351505879311917076),(268,14228095060),(269,106115557072948),(271,945819439385063436266913513516),(272,732945131200575422325730910213),(273,1032507282617142323975400366121),(275,8449437548705657290792),(276,517288686919929516540243262072862164819988),(277,8855477612803086016658),(278,1761487),(279,70126220951342271513641092),(280,4169450606049742061616),(281,71333338710752372277559336),(283,69288544861295685473286328869292703784),(286,4612194981816908308559),(287,106114751782952),(288,36573769570976976991485972),(289,7708078278484886091832757665988628),(290,1697919188838514735),(291,2535600815799799983372226768781356),(293,106114751766568),(294,14967038144),(295,37480722248663321169739820),(296,1139536614571745468),(297,1711436584655953965),(298,132503634845841),(299,106114751537192),(300,132504104607784),(301,309518863655463418820460658708),(302,63477898173746689206588640032519995436),(303,125908981350613),(304,9335137994713928597544),(308,9076667379610039926836),(309,15237560097920403300371),(310,7969961819877632565407),(311,12282388532),(312,9076816018191838306356),(313,12013690932),(314,1540278906820091926),(316,16980295766),(317,1139528361589792823),(319,963870384137904182),(323,1044962121640239237),(324,549495786166476847),(325,103916265185332),(326,563005482315669545),(327,1657386791655301168),(329,1044961022397030453),(330,846777896022474804),(331,106115287646248),(332,101717106917416),(335,8322211925),(341,120960709206212),(343,8523265057949247488175),(345,132506655170775),(346,100066162040855),(347,963886881442832469),(348,1031427681042202664),(349,139100906020916),(350,855785096552431766),(353,74356059205296692592427048),(354,122106120012089807289638965),(357,121510330745024),(359,106115288719400),(362,1139511322648936488),(363,963886880704634934),(364,117110202875958),(366,120960910549151),(367,846777894210412596),(368,9150666052579048063017),(369,100061330178102),(370,210014103380027),(372,103374595022301687643037749),(375,4501514520123564228670),(376,574474001664461021613124935812),(377,118211795746999),(378,186931808477266),(379,132506654990502),(381,66527634972710),(390,1085473625417703476),(392,1139511872674177076),(393,139100905914420),(394,9076626847213594787892),(398,623994626140779629634825920720),(403,1080990919531618510),(404,106115691282591),(407,1121528811319902262),(408,9298122900026224730167),(410,67102467358087024028598414),(411,37783396483990237567819842),(413,127008022986935),(414,4612194981816908103740),(417,14093870985746221768751),(418,136903559790678),(419,208915598770253),(420,136353804877968),(421,1032507282617142326724179435561),(422,12027705025306993025047),(424,623997044287571267672088182836),(425,216060880781411),(427,1040457421293019176),(428,1121531561441165352),(429,136355616841848),(431,520010942143569022035702651878717310582828),(433,1459212463857246212),(434,1459221259950268420),(439,139104396099813),(444,13577312605486698831920),(445,16712015912),(448,1860047126156468231),(449,1468220762757849094),(450,111234309995293603084910637),(451,1697907642758242340),(453,1139542662422683861),(455,132506789388328),(457,15638241320),(458,266401149532720835088236057217120055239665047167975430),(459,15975128093302922223652),(461,309521583996848026154640621623),(462,4990069520931802880668626459164822),(466,2535563671855190644037171483623468),(467,1139537162514776118),(468,1261054628464869384),(470,846777896961876020),(472,15638257704),(473,136901613223976),(476,135254360293526),(479,519972228317351984283084773371408185507884),(481,968390476506792029),(482,15053020595190753755202),(485,9076667382909312073768),(487,419248647688464361852747131187060457766916),(489,15237402456538739040278),(490,36572035423903963441954825),(491,1697904892972613687),(492,139103724937421),(493,111233572125529553848860720),(500,986407079945830559),(501,136903626899510),(505,15503941847),(506,139104865493112),(507,106115557081140),(508,1022420481855488052),(512,563016477566214189),(514,16913473660),(519,116558836768861),(520,16711868456),(522,76473819184913245789143092),(523,106115691372716),(524,1121499673590276148),(525,1139543211641258036),(528,106115288719412),(531,869295893823758388),(532,118210855846020),(533,14094969864054763028527),(535,1121531562515169320),(538,972890232742617221),(540,6896531804458092968044332438306820),(543,9150553440590747844660),(551,12027664488512300179479),(552,15052948535398095282194),(556,127008962699303),(558,7932928714642998607924),(562,1044954974814519429),(568,266401149532720833758764655184288249161033665814347782),(569,169333179736117),(577,13208364209366274596947),(583,103366958029716177836752903),(587,999917878962077846),(613,210015110283311),(619,139104396026032),(656,224307217989731),(658,15436906723),(669,136903761854550),(679,1139516820879081524),(682,128462463042699176935047215),(686,911158025127205117360901308456),(688,1697918088252940326),(690,1139547611097202740),(693,122060556402833),(696,869298094457782324),(718,1612356293946564646),(719,1860048775423967270),(720,1085494519158989007),(721,66526695055413),(730,13429734148748914294828),(744,118211795673247),(748,13208377720165357772847),(755,51509734935509093791522634584239185941),(757,15369724117),(758,139101174472756),(759,968380035038961716),(760,131957436039342),(761,9076798002144061153427),(772,188022595969046),(773,1711436586065436741),(783,7121289989798958981172),(790,14094924821460748320806),(794,954869236223344692),(795,13909408043659944566850),(809,1396146124611772457),(817,1711436585126060123),(818,4612194981816908365884),(834,8412584593505378926644),(835,115465550341421858787196990),(839,125359291662422),(855,1787965337157812228),(857,1751958533056086060),(858,1823994134176776196),(859,3318039),(861,1878069770868924493),(863,1612345298024652847),(865,3547445),(867,2435150371610964312068),(869,4501501006573151379494),(870,3318029),(871,1769972931565568044),(872,3186967),(874,3350807),(875,1085497268072390820),(876,34156213174254881670037540),(877,2040039),(878,3547417),(879,3547421),(881,3219749),(882,3252517),(884,3350821),(887,3285287),(894,3547433),(896,14905446623357811671084),(897,1783483730447679532),(899,1819512527466643500),(900,1842030525603495980),(901,14499618272979467206722),(902,14295908557),(904,14942340130748496445506),(905,14757823148216879308818),(909,623994626140788643431284637900),(913,106115221545127),(918,3547447),(920,169331032236068),(923,120960776265887),(924,1112492474402897972),(927,3318085),(931,3252551),(932,3318087),(934,14429708423),(935,3318111),(936,14610298737421724516418),(937,1878068121400131634),(938,1896082519909613618),(939,11363649242107861958661),(940,202326246514768),(945,130857387729111),(947,1387164214124494853),(952,3468402264857574031380),(954,1044961022799028276),(955,3514711),(970,3449189),(984,1459212463857246217),(988,3481969),(993,136903627644980),(996,972894630654926900),(1000,132506655056068),(1004,139102919524567),(1005,7932955736241568268447),(1017,959370087072161844),(1018,132506655170765),(1023,16912449656),(1033,932349587141869713),(1040,1261038134985129991),(1050,1261055727171174407),(1056,1657386792527462447),(1057,544982288182992949),(1071,120960708763793),(1077,1139547611030266004),(1080,307042076661112988414421516332),(1082,4612235513113841639501),(1088,544968543817842708),(1094,76171219038349435975893189),(1098,16644776003),(1101,544968543952085012),(1103,138552828133500),(1139,37783396483985286208233492),(1144,309519165997544756919495245870),(1145,279807395833728110513388732462),(1156,14094852772111974023247),(1169,210015110160455),(1174,124828380101250448532160599),(1190,3416421),(1194,3383639),(1195,3383607),(1196,3416445),(1198,76171182117838041390915780),(1199,1720443784716410942),(1202,1139547610292068500),(1205,3383679),(1208,563017030879060050),(1209,4612194981816908349520),(1210,169328817643570),(1211,139104932765880),(1212,127008962683044),(1214,119309897498708),(1215,968375087236694163),(1216,68727597793340),(1222,3416405),(1224,127008962699430),(1225,63140865380790449155214814394584612910),(1228,210015110414430),(1238,139102651007180),(1240,210015110414398),(1243,8389304373),(1246,3910993502292410744876),(1249,544965795038658580),(1252,7121271943510383976549),(1254,1139543212245614780),(1255,262470492037476332793191841836),(1256,16711868600),(1261,136905708413141),(1266,16712081503),(1269,136353804878016),(1271,6247705145132758223098010373619716),(1272,12544200348018799616005),(1275,1878069770869030957),(1280,131407076245681),(1281,3383655),(1285,210013029646387),(1288,4612194981816908365865),(1290,169333179719730),(1296,68727597662268),(1299,208915598770236),(1303,136905372770519),(1306,1261054627659563013),(1308,13909408048608216727629),(1312,1396149973036736550),(1313,1603336997177827369),(1314,4706086072895540253909463344054357),(1319,1531278304836354068),(1325,76171219038349435975893196),(1327,1117015316825890936),(1337,945844527621631437004631547953),(1338,1387155418165714980),(1339,1711498158918287452),(1342,4612231013362102345748),(1348,1387155418031472676),(1354,869299194035675185),(1358,1396146124611698710),(1365,1040437078246473768),(1370,14020088513050473570349),(1375,120960709165215),(1379,8560262142083107954821),(1385,4501514517372033490985),(1390,9335043411976606220476),(1392,1720442135448969310),(1393,1531292598487629844),(1394,126039851738173835412054036),(1396,136905708183736),(1401,972895730301067411),(1403,68725181661244),(1406,4612194981816908087334),(1413,33551491928950896100589612),(1416,4464566959640202780692),(1418,4612194981816907989030),(1420,14093857468346309992470),(1421,1657386792527913008),(1428,118761685909663),(1438,68727597604924),(1439,8191322758108935544991),(1442,68727597678654),(1445,1139548160853319868),(1446,1080990368634101844),(1447,1035945576267300947),(1452,118210386124854),(1455,49872359518719451366989872),(1461,1612349146651205670),(1464,4464607518426269147177),(1466,14056914436754229215254),(1469,103912238424149),(1480,16712081592),(1485,1531274456545263635),(1486,124825649622825273462874167),(1487,15384967400829514850324),(1489,210013029621815),(1493,13208377720165559099433),(1494,13208364209366676987945),(1496,202317723689008),(1501,3689691126247949647876),(1504,9224480048822248685746),(1507,170428463505427),(1517,1612350795918647334),(1521,1612350795918647366),(1523,1720545485649223727),(1530,202317723689040),(1531,210014103363639),(1534,1603420021110743107),(1536,1711436585461653564),(1537,208915598762076),(1539,208915598639163),(1540,1711436585461579821),(1541,68727597793372),(1542,1711436585461653596),(1543,9150553421901131186296),(1546,623994323909329235073576706212),(1548,3911115112128344326210),(1549,1040453574210543826),(1552,195720251220004),(1555,188022327394323),(1556,1139547610292068540),(1562,1603340847884836932),(1565,169333179719716),(1568,25636462686),(1572,1603406269162233892),(1574,14020088513049668231213),(1588,972895723387936791),(1590,195720251220036),(1594,4501446954581060010003),(1597,1085495067505197165),(1601,1387177408666705956),(1603,1396149973305188374),(1605,1085473625820594321),(1607,127008492937429),(1608,210022760923230),(1609,999917878961037335),(1619,1261055728110698504),(1622,13134568224772871299149),(1630,13909353997715435724841),(1631,115154353777909426801123369),(1632,999917878961954951),(1633,10921215642202641129513),(1634,139103723774005),(1636,186925366026322),(1641,421967749342159459622661963987299036446724),(1642,1612345298024800335),(1647,4612231016111821070402),(1656,954846144130785364),(1662,15237519568273140015145),(1666,1720437186975457367),(1667,1720437186371412047),(1669,1842008535035191302),(1677,139104060350652),(1678,132506990739632),(1680,1603340847884836900),(1681,68727597809726),(1683,1396163716931960851),(1685,1531276106215890964),(1686,1540278906820018231),(1688,66526292500535),(1689,1135032458544029763),(1690,66526158282805),(1702,544996034964373574),(1710,252559716987521837668862337028),(1712,1062977070777933988),(1714,132506051117271),(1715,66527702065219),(1716,132506051117201),(1719,1387137825308483604),(1723,1139543212245352635),(1729,196828688343107),(1730,7969952820925654245509),(1739,13208364209364596613161),(1741,1080994217999245484),(1742,196820165517379),(1747,1387177408398270484),(1757,72241878047170970334658756),(1760,262470492037476332793527459884),(1764,98530332310453589293457414),(1766,1607890078721253479),(1779,262472003526792244406432153644),(1786,1720435536634175550),(1788,124833028351988749761298454),(1791,549495783079452719),(1792,999917878961954963),(1794,11363649242107862130708),(1797,7010591510957521100935),(1798,13577312605488510918735),(1804,1396163717401862197),(1808,16712122552),(1810,1720443784716410974),(1817,1112516666678870180),(1824,13134536697925339521029),(1828,9297983259302731743356),(1829,12544204851622588293140),(1834,1603338098971279396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695528 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ec45b87631171 0x93c1ed86008523 0x1a641bc855c855b 0xab41de84510ea6) (w 0x8ec23781031482 0x168c0018001005a 0x98c05e89c302a6 0x26343eb86c30e5a)) (q (w 0x19343e987b90f9a 0x1c24290875f006e 0x1c0c37286cf0e1e 0x40138112855b) (w 0xa14140815304ce 0xc44944267817a 0x93c11d85fc8563 0xdc32687d30f72))) (q (q (w 0x1a92127c6cf0e1e 0x24ca163c32509f2 0xac406082c98062 0xef416340c18522) (w 0x3042ea824f0776 0x1b3c3c2872f055a 0x19343e5896b0e12 0x111c3894291806e)) (q (w 0xd4c3a7875309f2 0x60437586f10dde 0x10245e38131009a 0x1f345d1832117ee) (w 0x1f2c4b587d70e5a 0x19a413280370c9a 0x17541728974809b 0xa44132804d0182)))) (q (q (q (w 0x1f2c4b587d70d86 0x842026c0370c9a 0x2542fe828f07c2 0x25ac3eb872d17ce) (w 0x19343e987b90f96 0x43a04ac5dd006e 0xc00080e581ca 0x1e1437186d502a6)) (q (w 0x2f414184f90efa 0x19343eb86c30dba 0x3042f883fb006e 0x185c33386a5012a) (w 0x8342ee83430126 0x1f2c4b585f5009a 0x1d4a026c0370c9a 0xbfc14040c18a56))) (q (q (w 0x12454e413184ca 0x270c44d801d01b6 0x1b7439680bd0ece 0xdc32687d70d86) (w 0xa4089401d84c6 0x1d5c0a780850c36 0x1b0c36e80030002 0x1f344a6898d0fae)) (q (w 0x1802014c0370c9a 0x1f4c3dc83dd0476 0x13e434380370c9a 0x1f344a689cf11e6) (w 0x1c243c287cb12d6 0x2f409886cf0e1e 0xdc32687d70d86 0x1f3406082828093))))) (q (q (q (q (w 0x14d2042c7d70d86 0x474042861b04fa 0x109411d807d0c02 0x1f344a687d70dbe) (w 0x13041b187d30f72 0x1a8c69584bd096e 0xa402483bd0cce 0x1f2c4b587cd131a)) (q (w 0x1b34384875f0e82 0x1b3c38787070d6e 0x1f5c36180bd0262 0x4c44de80370c9a) (w 0x19343eb86c3017a 0x742ed8029806e 0x8ec1474049809a 0x1ee43e5896b0d4a))) (q (q (w 0x26f401b864d0fa6 0xa409886cf0e1e 0xdc32687d70d86 0x7402480bd0053) (w 0x323c0e6401d809a 0x17ec297846b0432 0x12627980b907fe 0x25342d48cad0bf5)) (q (w 0x1f63e987b90f9a 0x1b0c14180490421 0x1ee43e6898d0fae 0x13401b864d0fa6) (w 0x1a9404a807d017a 0x185c30986150cce 0x742ee83430126 0x19343e5896b009a)))) (q (q (q (w 0x116c07d401d806e 0x5fc1268495076e 0xec431e84a707e6 0x12646888cd071a) (w 0xc072401d803a 0x233402188b68007 0x1f607a8830809b 0x26340b6835d0fa1)) (q (w 0x86401b864d0f9a 0x20ea042c07d0022 0x21405c409581ea 0x357200ec01d0016) (w 0x9ac54e83a9021e 0x323c24f890701aa 0x25ac221869f09e6 0x1cb436e86c30ea6))) (q (q (w 0x191c3eb87cd0f96 0x2454131838d0c7a 0x165c2cc892b034e 0xdc00e859b03a2) (w 0x3ec02788dc803b 0x23841c68af31a6a 0x190c05688e9112a 0x341d3404f806e)) (q (w 0x3061ab88b4810b 0x36e46580431169 0x141c28281610029 0x30448140e5991e) (w 0x76027801c8183 0xcb403b8e490155 0x17d400c883b023e 0x6fc13f8043059e)))))) (q (q (q (q (q (w 0xdc240810711b6 0xdc00e81c10227 0x21604288d0803b 0x2f40f9411d9266) (w 0xac4467414f803a 0xd7409281619172 0x4fc0a680c1173e 0x1b0c3e68305050a)) (q (w 0x60601b86490fae 0x6020dfc4170585 0x8120c0c11d071a 0x22d42d5814d1892) (w 0x60406280db0182 0x253408e838d0762 0x4401b86490f9a 0x20ea060c14f003a))) (q (q (w 0x7cc062890f01ca 0x6fc46d40db8762 0x23140c682050c62 0x3041d8838d01b6) (w 0x740f5811d0c7a 0x9dc07d811e8183 0xb3c0df85f50032 0x63401b88cd009a)) (q (w 0x33140f588b70c7e 0x304083801d029e 0x44c48e4019806e 0x36200cc0c10032) (w 0x12044c8816f03a6 0x1f5c396829b015a 0x233a00ec0370c92 0x2c4400e804d801a)))) (q (q (q (w 0x4410c80c514ea 0xdc32487d70d86 0x49200ec019010a 0x11bc45c813f06ba) (w 0x1f344c68217070e 0x2b9445c40c1818a 0x134c11689ad07b2 0x30606287cd0182)) (q (w 0x86406080310675 0x21401b86490022 0x60a00ec01d0032 0x6b405a806900ce) (w 0x1f5c37e86c30366 0x73c01b82390c9a 0x116449440858282 0x31453a8b1101b2))) (q (q (w 0x24f447e8011121e 0x19243eb86c30e5a 0x217c41d40b5806e 0x85c26980c19032) (w 0x2bcc2fa822b1252 0x1f341c684a70086 0x31405a88c50c92 0x24cc01b8011121e)) (q (w 0x7600e88db0032 0x740838cc50171 0xf5465340b5806e 0x1cb406f8a9d0dba) (w 0x36601b86490fae 0xa4a06dc91d017a 0xd0c4de40e58ada 0x24a470286171416))))) (q (q (q (q (w 0xdc28984f301ca 0x39609884ad127a 0xe244098d851c91 0xfa407284e9002a) (w 0x20ec1968819087a 0x1f2c4b587d70d86 0x21444f84ad0c92 0x23f446d827f0086)) (q (w 0xdc08380b501b6 0x6605e8019003a 0x7641180431049 0x2b44638d9d0085) (w 0x2d609e81a6810b 0x46c01680bb19a5 0x4c4421826302da 0x7cc2aa8037018a))) (q (q (w 0x1cb43e980c504c6 0x1f344c687d70d86 0xb632487cb12d6 0x2ee01b80110432) (w 0x26c017811b070d 0x24604888228137 0x1ac12783dd0ab9 0x1f5c36180c50bae)) (q (w 0xdc32487d30f72 0x2c07a801c81b7 0x33541ee8870803b 0x91442086130cce) (w 0x280c06d82130686 0x1ee403587cb12d6 0x19243eb86c30fa6 0x210206dc037018a)))) (q (q (q (w 0x2dac014852f041e 0x1ac0bc8a8901b6 0x12040b6801d0bae 0x25ac50187cd131a) (w 0x2ec3e987b90f96 0x1f5c36180c50262 0xdc00882190c92 0x862014c48103a6)) (q (w 0x2ee05c8005007a 0x440148d350431 0xd92014c0370176 0x26f439f825d0776) (w 0x16741a140db8e0e 0x26c2eb80db02e6 0x2634240816d003a 0x1f2c4b58a030f9a))) (q (q (w 0x4c46b7808f016a 0x2ec0088219018a 0xa432387d70d86 0x1cc410b401d806e) (w 0x1f5c361801d028e 0x86406286470f9a 0xdc01480bb0022 0x5cc049862c803b)) (q (w 0x21400e40298bc2 0xdc32387cb1406 0x4446e401d8032 0x27c363408591c2) (w 0x329c0718115004e 0x1b743ea89c31136 0x1f2c50189550fae 0x26e05e80370c92))))))) (q (q (q (q (q (q (w 0xbf419f82571031 0xcb403581791102 0x26c46282cf0086 0x25ac501893d11fa) (w 0x4c43e987b90f96 0x1f5c41d86c3017a 0x4448e80370c92 0x764040406b91b6)) (q (w 0x77a040c4ad0106 0x16741418551034a 0x1a8435286170c26 0x2f46b78131137a) (w 0x280c3eb86c30dba 0xdc32487cb12d6 0x24f446d80430bae 0x1f2c4b58a030052))) (q (q (w 0x23f404788c50c92 0xdc008891d00d6 0xa600e8019121e 0x20ea016c02d006d) (w 0xb446282cf04da 0x227c253893d11fa 0x227a016c8db08c2 0x11a426984610182)) (q (w 0x31446d804303e2 0x280c3e6898d094e 0x231432087cb12d6 0xdc32487d7021a) (w 0x118444f88fd127a 0x7400c8029005a 0x7608581368033 0x152014c3931ac1)))) (q (q (q (w 0x1f344ac87d70d86 0xb423981d4805b 0x1f4c3dc87cb12d6 0x15632487d70d86) (w 0x1ae01b8019009e 0x99a047c46501dd 0x1ea43d686d10dd2 0x234466409b8b6a)) (q (w 0x26642798d64811b 0x134c26c81ff043a 0x289c510825b07ce 0x1b0c027830908e6) (w 0x25ac3e689590fae 0x23400586490f96 0x6403580370c86 0x1ae07a882a809f))) (q (q (w 0xe0a027c0bd009d 0x1d2415085571246 0xf3c1628001021e 0x1cb43e982630aaa) (w 0x280c3eb86c30dba 0xdc32387cb12d6 0x1b5400181528003 0x1d143a582830dc6)) (q (w 0x12c35f83830c36 0x4114801d1246 0x1f5c36186dd005a 0x4444b587cd12b2) (w 0x36742eb81450b4e 0xdc32387cb1406 0x7bc2e888268003 0xd7c04d4003815a))))) (q (q (q (q (w 0x288451384d909c2 0x1b7401683091b4e 0x25ac50187cd12b2 0x1f5c361810b0f96) (w 0x263400180370c92 0x190c324808d0f9a 0x13c05e8001006e 0x2ac48f40018032)) (q (w 0xb5a001c2330052 0x35400189050156 0x1b940a98027020a 0x19841df8751063e) (w 0x34ca001c5a5027e 0x9e01b88e9014e 0x242401380030485 0x187409f84e10b4a))) (q (q (w 0x30ec5108a271802 0x120433a8309142a 0x25543e689590dba 0x9043e5813312d6) (w 0xb43eb86c30216 0xe01b80050c92 0x9e02180831169 0xbdc25682cb0a25)) (q (w 0x9c4688aab13d6 0x132c27980050876 0x25ac240864304b6 0xdc12086490f96) (w 0x6405e80030016 0x43c06e40038002 0xba46ff84010642 0x98c6988e1901be)))) (q (q (q (w 0x1b0c36e872d0f9a 0x19243e589550fae 0x27ba013c661006e 0x1afc242861b021e) (w 0x1b9468587090452 0x169c3a883c503c2 0x360c0a28a390702 0x34142eb8e25156a)) (q (w 0x1b0c36e85f512be 0x280c3e689590fae 0x1f2c039866112d6 0xa601380370c92) (w 0xb600586750295 0x12e465804305ad 0x13e30585b11869 0x14050802d0095))) (q (q (w 0x2c01380370902 0x6400080030052 0x2afc21187588003 0x29f43e984d30f72) (w 0x3d448380c50c92 0x165401b89150022 0x1404089068007 0xdc00088330006)) (q (w 0x15400540018032 0x9e040882c8007 0x3d400140298022 0x21448389011056) (w 0x644db80bd006e 0x16c41af40038052 0x88c64182470266 0x1b0c0a3828d04a6)))))) (q (q (q (q (q (w 0x280c3e689590fae 0xdc32487cb12d6 0x22e402188ce8053 0xdc014800b010e) (w 0x1a40524029895a 0x257c29081b50d6a 0x7438387090e06 0x1b7441a810b0dfa)) (q (w 0x19843e68959156a 0x1f5c36187cb12d6 0x306200ec0370c92 0x177421584f71472) (w 0x42c099801d0996 0x1f2c4b587d70d86 0x256455a87d30f72 0x198401b86490f9a))) (q (q (w 0xa41a580bd003b 0x12b401b86490f9a 0x15b456381688053 0x367447489790a46) (w 0xdb42f588f502fe 0x12b452188e5010e 0x100419085e680ab 0xa470c80d90ca6)) (q (w 0x280c02a87d70e5a 0x19243e6894d0f96 0x97c0ad4029806e 0x300c62084d309e6) (w 0x1f344ac894d0052 0xdc32487cb12d6 0x19d4010804a8053 0x12e2408037000a)))) (q (q (q (w 0x7601b88e70039 0x15627b8d071211 0x26340f780bd0039 0x1433a8021120e) (w 0xa402587cd0902 0x400180370c92 0x19041dc40018032 0xe34047400381e2)) (q (w 0x140425383b107e6 0x8ac22d803e8033 0x76253863d064e 0x15a014c00104e1) (w 0xdb4256856d12ba 0x247201bc0010a46 0xdc083403f8022 0x17c21088c50146))) (q (q (w 0x236c240809d010e 0x2e201fc001007e 0xfe01f803d0022 0x3446c404b8ffe) (w 0x21601f88d88107 0x40af838f032d 0x25141fa8084811b 0xa2c614403f807e)) (q (w 0x216000896512ee 0x23e00082bb1aed 0xfe0258085007d 0x17ac256817f00ad) (w 0x12e000836d0726 0xa6c05685d70735 0xa940b88700810b 0x21c025409b8552))))) (q (q (q (q (w 0x27e0ed88cc8097 0x349c61382751b91 0x2b43a386af089a 0x2a051c0df0536) (w 0x1d1422740a5810e 0x248c30d86cf054e 0x5142ab85530b5e 0x4442eb83210646)) (q (w 0x2b448a891302ee 0x280c3eb872d0536 0x4432587cb12d6 0xda053c03f014a) (w 0xfc05285f50cea 0x329a053c04b014e 0x19243eb86dd022e 0x2d62d683468157))) (q (q (w 0x2d43a8842517e9 0x19c03480a30eba 0x1cb414d80ad0156 0x1ee43e689590fae) (w 0x15406f86090fa6 0x1f2c4b58955014a 0x29c025803f0c92 0x1c446e0809a8097)) (q (w 0x3a04dc29b015a 0x29616c804b8096 0x301c4c984250855 0x1c2c3ad825f09a6) (w 0x1545708d0509e6 0x22f40568661016a 0x25ac4aa87cd12b2 0x19243e987b90f96)))) (q (q (q (w 0x21c01b88bb1182 0x294025803f0cea 0x12e0408824806f 0x10840ca8053000d) (w 0xdb43e4826f02c6 0x17ac0bf804b0002 0x48a01bc037095a 0xdc007404b8002)) (q (w 0xde000812c801f 0x160c02b85eb02fd 0x14e000800f06da 0xd4202bc9571bf1) (w 0x3c01f86750962 0x25f4029403f8002 0x14e007864308c2 0x3c0298201007d))) (q (q (w 0xa8a007c001010e 0xfe30b859d0d32 0x26344ac8a7702f5 0xfe452240538002) (w 0x21e17e8001052a 0x1a052c29f0171 0x1a037c06f00ea 0x40ab40758be6)) (q (w 0x2f60008198814f 0x1082060c0010401 0x410d40c58002 0x366000829481ab) (w 0xa2a066c0010199 0x406740db8002 0x3760008272819f 0x9ba071c00102a1)))))))) (q (q (q (q (q (q (q (w 0x40b340e58002 0x42e00085ec820f 0xfda086c0010831 0x416f410f8002) (w 0x45600083108227 0xc5208bc0010625 0x41fc411b8002 0x48e000843e823f)) (q (w 0x15c2092c0010a9d 0x430f412d8002 0x4ce00086348263 0xeb209bc0010d09) (w 0x42b241418002 0x52e0008738828f 0x5520a6c0010829 0x43ba414f8002))) (q (q (w 0x54e000841a82a3 0x1fca0aac0010f85 0x40c941578002 0x106000804082b7) (w 0x11720b1c00104d1 0x402f41678002 0x22e000808a80bf 0x7d20b4c0010bdd)) (q (w 0x4213416d8002 0x5e6000830c82e3 0x1120bdc001046d 0x402c40458002) (w 0x60600081ba80b3 0x57a0c1c0010765 0x414b415f8002 0x576000815c8327)))) (q (q (q (w 0x3820cac0010531 0x404e40e18002 0x65e00082b8813b 0x1820ccc001044d) (w 0x416a40618002 0x3ce00080f2834b 0x35a0d6c0010795 0x3040bc40018002)) (q (w 0x52c60a8e3281af 0x6d672584688367 0x21e26f80870cfd 0x98409c842d0301) (w 0x2361c7815f011a 0x7a42de8029038d 0x168431e81890dae 0x57c49885230116))) (q (q (w 0x45411281e88053 0x456047836f09ae 0x2e420c0c27b04f1 0x5e441541898306) (w 0x3c0ddc8cb0326 0x64c0bc883a837f 0xbf402941c191b6 0x14e26f86611442)) (q (w 0x6fc3e6838f02be 0x23604686490382 0x15240e2872301a1 0x2364014819304b2) (w 0x28bc0af838f011a 0xaa463481648053 0x5dc01f896b0d46 0x1f2c50187d70e5a))))) (q (q (q (q (w 0x20ec0068824807f 0x236c0e58114811b 0x344006809481a3 0x7dc07f4095945e) (w 0x2fc26f8a7d08de 0xc8c4c6895900d6 0x191c01f87cd0642 0x1984253800f0a4e)) (q (w 0xa404a82b300fa 0x322c0228d688053 0x28bc1ad403f8882 0xcc410a40298052) (w 0x1dc2022c00f0302 0x37c05f84df13ca 0x232c4f588cd014a 0x5e441c407d801e))) (q (q (w 0x13cc01f40958326 0x2fc26f8771102e 0x37c41c8179025e 0x15fc012891b121a) (w 0x3c006889f008a 0x1f6014854900fa 0x34646886db13d5 0xca452f803f0691)) (q (w 0x24c404587f51072 0x11400780d1004a 0x10ba014c02900fa 0x2a03ec6390952) (w 0x3d441140298052 0x22ba045c0291182 0x22c16b88c3065e 0xa601488c1001e)))) (q (q (q (w 0x3c1c9815101a5 0x18640da82108117 0x2dc42a98d2b0806 0x450185d719fa) (w 0x3322000c177018e 0x1f2c4c68a0301ee 0x1d940dc40c78f9a 0x5dc2eb805701a7)) (q (w 0xbf408f854081ef 0x3fe33d867f0b4a 0x456269885f1005 0x11a41ae8e3303e1) (w 0x129c05f811508de 0x4be014800f0432 0x340c980791031 0xe4c0af808d025e))) (q (q (w 0x25ac50187cd131a 0x47608e86490f96 0x14e00780531195 0xb7407d80e90211) (w 0x134c207874d0392 0x14c0c9807901fe 0x3c32387cd12b2 0x57c1c9811d0cc2)) (q (w 0x20e041894480a7 0x17cc24b83a11c65 0x72403b80fb181e 0x389427988390e9a) (w 0x20c46c8193094e 0xa4498815f0726 0x3fa03bc05300fa 0x137c03b87ef12b2)))))) (q (q (q (q (q (w 0x20c33088d90326 0x3c1c98053121a 0x205a029c07d02be 0x74029407784ae) (w 0x2342029c0290bea 0x74c0008933001a 0x1f343e586fd131a 0x149c10c86490fae)) (q (w 0x120401480ad001e 0x674594408380a6 0x3410484a91006 0x1ffc00688d9104a) (w 0xa42fa801d0106 0x129c64980568107 0x2d340f281771b2e 0x3a65018481120a))) (q (q (w 0x207dc0ed00ad 0x30a07fc17705f6 0x30e6918b450bb6 0x2e6c23782211775) (w 0x137c05a88210186 0x3a407f892b017e 0x17d4056800f0a4e 0x1f5c37e86dd0902)) (q (w 0x1f2c3e68959131a 0xa402980830c96 0x30e01485f5003a 0x3a646581551219) (w 0x3fe46881551261 0x167c02b834d0aad 0x125a084c5d71406 0x4ec2a28c0f073e)))) (q (q (q (w 0x6bc0a7813f0046 0x47631286230a4e 0xd9435a844908d9 0x1d2033c06700d2) (w 0x19c0a7811d0046 0x1b8408486f50eca 0x16942d687410e96 0x19ec38487070d66)) (q (w 0x120405685271812 0x5dc36583230642 0x140425389390cc2 0x20e426f80bf0e9a) (w 0x20c01480530bae 0x8e00780c301d2 0x1f745ba8a0301d9 0x20e425385010046))) (q (q (w 0x30c01485d702ee 0x1bc04b402380a6 0x8d4401820b087a 0x41c1b880350a8e) (w 0x14043a685f3000e 0x12a40aa88250b06 0x17d42eb80230c72 0x8e01480830cea)) (q (w 0x17d4011801d01fd 0x3ea011c0c30052 0x23c44b840359406 0x116011804480a7) (w 0x24341c984b3006d 0x188c0d94037801e 0xe4c0af8183085e 0x64c03c834880cf))))) (q (q (q (q (w 0x23641c9815f001e 0x19a03ac0450046 0x29433a80750966 0xa42fa8045006e) (w 0x30432e40378046 0x12cc2c188cb00cf 0x246a03ac00f121a 0x37c07b4079868a)) (q (w 0x6c204bc91b0107 0xaa44d8837d0baa 0x34c4ab896b07a6 0x1d4052891b01be) (w 0x30e0118045006e 0x255413a860900a5 0x37c2228661015a 0xa403a80a51236))) (q (q (w 0xc8c19080450046 0x24c42b680d30186 0x11403a891b012e 0x14e0148023006e) (w 0x19c466808301a1 0x1d402984b30b06 0x3c0118045006e 0x198404340238052)) (q (w 0x47c06e808a806f 0x231408580d9014e 0x8c45a8193006e 0x22bc1c9815f001e) (w 0x230c32287cd12b2 0x94201bc02300fa 0x42c11689ad0272 0x11601188af118a)))) (q (q (q (w 0x31c59e8173043d 0x1144af81450b5e 0x230c32487cb12d6 0x22ec2eb88af02aa) (w 0xa42fa80ad003a 0xdc45e800f116a 0x8c411401d8046 0x3040b888008053)) (q (w 0xb5c4618029115e 0x760078023003a 0xe3c08b81850025 0x43c0c281c48027) (w 0x232c1c7802384b2 0x6540af800f1216 0x236a014c01d032e 0x3940d688d70026))) (q (q (w 0x740cb819502be 0x227c09288cc8027 0x3c14f80130c82 0x4e014815f003a) (w 0x1f401bcb3d11b1 0x65c17e8641035a 0x4e0098029003a 0x6244f581950045)) (q (w 0x65c0af800f071e 0x2502011c013003a 0x235c00281ad0c76 0xa400980231232) (w 0x7ea009c01d032e 0x46c15f81910066 0x19040ca80e5030a 0x1f401b88da8047))))))) (q (q (q (q (q (q (w 0x6b44658023022e 0x6640af800f0c82 0x740cb82fd032a 0x162009c0130bea) (w 0x8fc0c281c319e2 0x57c00788cb021e 0x740ca8199032e 0xadc101891a8047)) (q (w 0x65c17e800f13d6 0xa60118013003a 0x18ec0d682031199 0xbf400980230052) (w 0xe72009c01d032e 0x2d2c09c862b085a 0x16ec00e8641139a 0x18bc0ad84288047))) (q (q (w 0x126424b8e010b8e 0x3c432084a70006 0x7a001c501003a 0x7e009801d0082) (w 0x72014c00f1055 0x20ea019c8250086 0xde00e88250062 0x3140308b7b0281)) (q (w 0xcc2fa8037104a 0x74072800f042a 0xa2019c0291072 0xa60198839000a) (w 0x3c46581691201 0x107c1034033803a 0x183409c84ed0046 0x200c2208d6904aa)))) (q (q (q (w 0x2d6446d85bb011e 0xa4280801d0536 0xdf46a6402391ae 0x111c3058b3f1616) (w 0xc2c23784430c32 0x2cf426f8ae30606 0x26340118661017e 0xcc32487cd12b2)) (q (w 0x7402088d1118e 0x8e01488cd0a02 0x200a001c0030051 0xc7c3ed82c1003e) (w 0x8c00188db12be 0x23345ac86410a02 0x104072829b11a2 0x19243e5896b003a))) (q (q (w 0x5a410a40038052 0xa400e800f0006 0x2364091891a8007 0xe001801d0536) (w 0xc240800f13d5 0x7c0628132803f 0xc002800f003a 0x3140bc80288047)) (q (w 0x330a014c01d003e 0x24b40968de714e6 0xc2c2d686fd12d6 0x1dbc3b282fd0606) (w 0x25040dc8af712e2 0x31400986610052 0x10449888f9003e 0x12040528939003a))))) (q (q (q (q (w 0x3c011890d088a 0x5b408c40038006 0x1a001c01d0006 0x2f2007c0cd019e) (w 0x70a009c0cf02ba 0x760c9824b01c2 0x1c067815d01b1 0xe5c383401f82ae)) (q (w 0x8e30e86b50a5e 0xa61b08a4f1c81 0xaf2019c1f902d5 0xde0ca81850666) (w 0x1060ca818b1c15 0xf646c803d11b5 0x24a2022c05f1289 0x14e0018927024e))) (q (q (w 0x13202cc0690145 0xc49481610006 0x249407a882e809b 0x20ba02fc0031222) (w 0x554467406182f2 0x110c6644069924e 0x240c040882e80eb 0x17e001805f000a)) (q (w 0x249446780c100c1 0x17e001805f124e 0x25fc0a6818d1781 0x504003845b01d6) (w 0x19040ca80f3034a 0x8ba030c00301ca 0xe341788af30c5e 0x10ec2538573050e)))) (q (q (q (w 0x20e594808c80fb 0x1aa043c43b094e 0x31ec605406b8022 0xd7a045c4df04b2) (w 0x3324603844711a6 0x12428f89f709be 0x25644c680a10116 0x10ec3e5896b1406)) (q (w 0x22e32387cd0d76 0x2e6c23781f70045 0x301c410802914fa 0x1b7405f84df1992) (w 0x25644a6898d0fae 0x1ac04586610f9a 0x8e14d80ad0c8e 0x21c01180f51065))) (q (q (w 0x27c465402380be 0x232c17988ae8053 0x6c02588b480d7 0x46a00dc02300d6) (w 0x654030811716b2 0x18646d88af0c82 0x183432f84f31921 0x54c2e082490d1a)) (q (w 0x200c09c80151aca 0x129c21d87d9045a 0x191c3e5896b11b6 0x42c0658128802b) (w 0x8c00a8043118a 0x301c223835e802b 0x147c4fb84df1992 0x26340d3807d11a2)))))) (q (q (q (q (q (w 0x1f2c4b58a0312b2 0x231c32387cd0d76 0x17c00a8023115e 0x10c41140158036) (w 0x56011801501ea 0x43c00f401b919a 0x6c013802a8047 0x236200ac00b002a)) (q (w 0x541ad401b828e 0x9c0aa8824804f 0xae416802781ea 0x246c01580d71199) (w 0x235a013c027002a 0x246400a894102aa 0x2e740814015804e 0x186434e82a713ee))) (q (q (w 0x123419183210c3a 0x1cb43e683d71a5a 0x19243e589550fae 0x9e00a80df00be) (w 0xdf421d84ad03b9 0x2ac0328047004e 0x27ac45788d3007a 0x64c00a86490902)) (q (w 0x11401e4027832a 0x1424082190176 0x273c6e08c868057 0x208c02f82891066) (w 0x147c027807313ee 0x25644a687d70e5a 0x182405686610f9a 0x17c32487cb12aa)))) (q (q (q (w 0x12c412403d802a 0x1204050802c8087 0x9c01581bb002a 0x2362013c015000a) (w 0xca2013c027012a 0xb601f831f0166 0x86405d84ad0201 0xfe00a80050902)) (q (w 0x5240d787b11ca9 0x1c2438387410d6a 0x12b42b9831c808b 0x120441887f70882) (w 0xad401e80030cea 0x2040218081002a 0x10e0628178807b 0x27ac01082d71056))) (q (q (w 0x1401f8675007a 0x20e4010c0150902 0xb201fc081007b 0x1b7440b84f3146a) (w 0x137c3b787710e5a 0xfc48680bf0372 0x23641fa8945007a 0x9c00a88c301be)) (q (w 0x2362013c0211272 0x84013803d0086 0x3472013c1890043 0x1fc1f8888d1402) (w 0x112016c71b078e 0xc8430e8de7091e 0xa9c0a185b10646 0x1ddc72a8c350552))))) (q (q (q (q (w 0x1e9437a87910e5a 0x2eb402b835d0f4e 0x198463a85d51b76 0x147c0bb80df14b6) (w 0x2344457870d080a 0x940ac86250036 0x17c21d858913b6 0x190c36d80150902)) (q (w 0x12bc23080ad004e 0xb200dc0030042 0x1b6c259843b0b12 0x120400d80390006) (w 0x2e4200ac021002a 0x2c010801502da 0x17fc1fe80b08017 0x17645f185d70112))) (q (q (w 0x13400581ed0a3e 0x1ee43e6894d17ee 0x280c4b581d30fa6 0x2c2eb86470f96) (w 0x23140c980c8802b 0x5600a801b915e 0x8635986e101c5 0x3449980190119)) (q (w 0x6c00a80b90092 0x44c00e40158256 0x64403081ad02c6 0xa6c00585f502ce) (w 0x2a00dc1950c82 0xb240d0402597b6 0x6c0b7818d004a 0x191c14d87cb1406)))) (q (q (q (w 0x2e4026812b002a 0x4e200ac0b90822 0x1a5405f84d30872 0xb8c2d2810b1c82) (w 0x9402888af118a 0x147c6a68bab197a 0x25344c680b90bae 0x1f2c0e98a030f9a)) (q (w 0x13400580150c8e 0x2fc08a84688037 0x9342538c1b0886 0x26344688029011a) (w 0x2e4323801b0f9a 0x2e40088218804b 0x2afc22182f4804f 0x129c1f9817f1836))) (q (q (w 0x24cc013808d0a02 0x263405c8025001a 0x6e00d86470f9a 0x2e400d80911189) (w 0x22bc0bf80828037 0x4ac0aa853b0412 0x6e05c801b0ffe 0xedc579806f1005)) (q (w 0x236c05784a702fe 0x149405c864101ca 0x17d4321854905c2 0x96001837d0016) (w 0x9e01881691075 0x175c28f8d4d004a 0x2c00a80b90036 0x9c0d04015809a))))))))) (q (q (q (q (q (q (q (w 0x2e400d829b002a 0x4ac0b689d0802b 0x5605c801b002a 0x175c46788d3066d) (w 0x41200dc0030016 0x5f415080b713e2 0x240c08484df017e 0x16bc38387490022)) (q (w 0x22e40a28bf70646 0x1f5c36e81111242 0x1f2c4b587cd131a 0x2b400585d70c8e) (w 0x2c6a012c003002a 0x942d38c01152a 0x25643dc801b0326 0xc7c32387cd0fa6))) (q (q (w 0x54056800b0222 0xc00c882e8037 0x6e001801b123e 0x2b400d8cdf0015) (w 0xd741554025802a 0x134c0128c6d120e 0x1f344a685a71816 0x2c00a801b0c8e)) (q (w 0x2c2d38c0b09be 0xd200dc0150036 0x5dc27989030942 0x1f2c2eb8cfd0002) (w 0x1f344c687d70dfa 0xc490800b0c96 0x1a3c03a8c1a8003 0x263425380111206)))) (q (q (q (w 0x247c00a864b0f9a 0x2b445c80030002 0x18da000c0030036 0x2c00a864b015a) (w 0x2afc419401b8002 0x134c00d8bf50846 0x25643dc8001181a 0x5432587cd0fa6)) (q (w 0xc03440018016 0x9620888d88037 0x9e1c28bf70161 0x9a014c0110785) (w 0x25ac3ca87b919aa 0x1f743f187e51406 0x24e40148c0d12e6 0x6c28f85d702aa))) (q (q (w 0x6441c40278016 0x230c01380ff02aa 0x54000802502aa 0x13847068dc08033) (w 0x280c6068c4d0f66 0x2eac65f8b150cc6 0x175c56981771422 0x22bc36d80ff004f)) (q (w 0x2b433088d311b2 0xa6005801b0b4e 0x2c2d38661004d 0x13c421a8816804f) (w 0x20e428080ef157e 0xe3400884a70cea 0x9c07f83f302fe 0xa40aa89391186))))) (q (q (q (q (w 0x400c80ad0036 0x5a44174001802a 0x460018001119e 0x442d38d6719bd) (w 0xa6c0d3800b002a 0x55409140118002 0x1a00cc29b004a 0x300466082fd021a)) (q (w 0x175c5088cbf09e6 0x14ec0b6801707d6 0x6c2d3829b11b2 0x48a00bc0190016) (w 0x400b81550536 0x337a000c011002a 0x4488891511c2 0x4600180150016))) (q (q (w 0x2c48889c90029 0x4448d80c100f2 0x60018001119a 0x236a008c02f0041) (w 0x5601580bb018a 0x400585db1be9 0x1442ee8470802f 0x2c6415482a5002e)) (q (w 0x2740548bc707ae 0x25343eb872d11b6 0x2554304896b0f9a 0x14c00586470f96) (w 0x120405d80df0c86 0x18641ca40178002 0x5d40db8489091a 0x2c2ed85610d3a)))) (q (q (q (w 0x255430487cd129a 0xc8400080df0f96 0x14dc30d81a28033 0x13dc04d83dd0a62) (w 0x17f401d85fb0472 0x44aa86090016 0x27405480188037 0x14c32380bb11b6)) (q (w 0x24c32180010902 0x13dc4794019802e 0xc8400c803b0036 0x1ee430480170126) (w 0x1f4c396894d12aa 0x37c3eb87cd0f96 0x2ec46d8647013a 0x1204029813d0152))) (q (q (w 0x5e00586430002 0x5c13f86430029 0x48200ac0010902 0x21448f839b0762) (w 0x54000800b1242 0xc05688b90006 0x2c31b8014802f 0x1a840c981e68033)) (q (w 0x2c2cb88d31762 0x191a00dc0150cc2 0x6c31b40198032 0x1f2c3e9896b0f72) (w 0x6e4c0864705fa 0x5400580170b4e 0x1643a84017815a 0x15840ba80b50156)))))) (q (q (q (q (q (w 0x37c02a839b0c12 0x1cb405689211172 0x25543e689590fae 0x5c32587cb12d6) (w 0xc00a80010016 0x2ec40d480aa8043 0x253405680191842 0x843e987b90f9a)) (q (w 0x5c00a800b0c96 0x22f431b40178002 0x2b43258021002e 0xda00bc0150016) (w 0x7c003810f01ce 0x4c417832d0082 0x400288cf1206 0xc00b819501ca))) (q (q (w 0x169c6b3801a800f 0x1e00a800b000e 0x50405380330261 0x6600180c501ca) (w 0x13cc256856b1019 0xabc269891f15c2 0x6417e810f1442 0x233c48180c5105e)) (q (w 0x5c0728661000a 0x432587cb12d6 0xc0058007002a 0x25345fe8636800b) (w 0x192c3e680050cea 0x1e001800b002a 0x234c610813f0259 0x1460082fd000e)))) (q (q (q (w 0x192c3e6894d12b2 0x1600a800b002e 0x1cdc0cd80f900c5 0xe7c1d581d7083a) (w 0x2646cd851103fa 0x346c56e817f06ce 0x21ac06d800f0716 0x17d40e586db095e)) (q (w 0x13ac00084810016 0x60c4bb40078006 0xa7c3ff812b0432 0x1b62007c0050002) (w 0x2c2eb82310022 0x21d41d2817a8023 0xc7c4af82ef0fde 0xc2c0088235067e))) (q (q (w 0x24e405682fd0606 0x8f42d388d90326 0x249c144851f0002 0x230c00786610016) (w 0x1d52008c003000a 0x1f8c14e8a030906 0xcf43328afd0fba 0x147c00880159802)) (q (w 0x1984000800b0bae 0x3c00289271186 0x1b440b40118006 0xca40c78005003a) (w 0x64c00f8157067e 0x5c06a80fc802f 0x20e400280770326 0x1446c80111262))))) (q (q (q (q (w 0x5e22289708023 0x169c008801b921a 0x19840028001124e 0x46001800b001e) (w 0x61c0cf84fd0669 0x1ec386805d00b6 0xdec1ac80710c4a 0x12bc0c1800b0bea)) (q (w 0x8d45af401d8022 0x175c00f801d0296 0x3c00588cf0b4e 0xc008818306b2) (w 0x198400a8000803b 0x5628f800b0bae 0x209400a82fd0039 0x76001800f119e))) (q (q (w 0x7e0018137105d 0x6f46908dcd0681 0x5417e814b027e 0x19c574801f0b4e) (w 0x60c007800b003a 0x203a00ac011095e 0x54468883102e2 0x5600881830db6)) (q (w 0x2c00a81ab115d 0x5a00ac011001e 0x446788cb0b4e 0x4d4001800b0cc2) (w 0x3e0088015001e 0x864006800712ed 0x414f87ff0256 0x20e2003c00f000a)))) (q (q (q (w 0x6a006c0050102 0x1c49385a70cc2 0x14000800d0016 0x9c468400d8006) (w 0x3c05688cf11a6 0xc00686db000e 0x56001882e8023 0x5441980271061)) (q (w 0x1c00780ad0102 0x25c2007c00d0db6 0x169c4e48905169e 0x19840008481003e) (w 0x30436d800b000e 0x1e007800d0022 0x30445d89c903c5 0x230c45788b90db6))) (q (q (w 0x14000800b000e 0x1409540078006 0x10401b8022801b 0x236441c832d0012) (w 0x6540728013000a 0x19844b84009800e 0x249c005800d0b4e 0x14004890d088a)) (q (w 0x2362000c0030002 0x300441c82fd0032 0x169c00385d7197e 0x40028927001a) (w 0x62001c0030016 0x236406282af021e 0x24c4000800701ca 0x600288390006))))))) (q (w 0x431d816d1c41 0xe 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h12 h14 h16 h28 h44 h52 h58 h59 h63 h64 h100 h112 h122 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u14 (R u12 Z778 12) 14) 16)
  have u8 := (R u16 (R u14 (R u12 Z788 12) 14) 16)
  have u32 := (R u16 (R u14 (R u12 Z789 12) 14) 16)
  have u48 := (R u16 (R u14 (R u12 Z790 12) 14) 16)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3902 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z331,Z4021,Z331,Z331⟩,(R (R Z1311 u28 28) u58 58),Z2170,(R Z3182 u64 64)⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4114,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,Z1507,(R u112 Z2415 112),Z3519⟩,⟨Z959,Z1785,Z2686,Z3755⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3964 u15 15),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1156 85),Z2009,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z434 65),Z4042,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1358,(R u112 Z2250 112),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z763,Z4142,Z763,Z763⟩,(R u63 Z1566 63),Z2511,Z3570⟩,⟨Z989,(R u100 Z1848 100),(R u101 (R u85 Z2745 85) 101),Z3787⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1214,(R u112 Z2057 112),(R u121 Z3041 121)⟩,⟨⟨(R u12 Z473 12),Z4061,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1390,(R u37 Z2291 37),Z3337⟩,⟨⟨Z894,Z4162,Z894,Z894⟩,(R Z1654 u128 128),(R Z2589 u122 122),Z3641⟩,⟨Z1032,(R u37 Z1880 37),Z2793,Z3837⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4003,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1235,Z2117,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z528,Z4083,Z528,Z528⟩,(R Z1445 u76 76),(R u14 Z2349 14),Z3488⟩,⟨Z925,Z1732,Z2643,Z3703⟩,⟨(R u85 Z1066 85),(R u37 Z1908 37),(R u63 Z2824 63),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3907 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1111 85),(R u37 Z1972 37),(R Z2907 u128 128)⟩,⟨⟨Z346,Z4027,Z346,Z346⟩,Z1325,(R (R Z2193 u44 44) u59 59),Z3194⟩,⟨⟨Z657,Z4119,Z657,Z657⟩,(R u14 Z1519 14),(R Z2434 u127 127),Z3525⟩,⟨Z969,(R u100 Z1797 100),(R u100 Z2690 100),Z3767⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3968 u15 15),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1167 85),(R u100 Z2043 100),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z443 65),Z4046,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1366 u28 28) u59 59),(R u112 Z2255 112),Z3317⟩,⟨⟨(R Z774 u80 80),Z4146,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1582,Z2547,Z3577⟩,⟨Z1001,(R u100 Z1855 100),Z2765,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3987 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1218,(R u57 Z2074 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u14 Z478 14),(R Z4066 u32 32),(R u14 Z478 14),(R u14 Z478 14)⟩,Z1421,(R u101 Z2311 101),Z3353⟩,⟨Z899,(R (R Z1658 u80 80) u128 128),Z2594,Z3649⟩,⟨Z1039,(R u101 Z1890 101),Z2797,Z3854⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4007,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u57 Z1248 57),(R (R Z2140 u44 44) u58 58),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z551,Z4089,Z551,Z551⟩,(R u21 Z1458 21),(R u112 Z2366 112),Z3496⟩,⟨Z930,(R u100 Z1750 100),Z2674,Z3710⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),Z2842,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3912 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),(R u101 Z1986 101),(R Z2911 u128 128)⟩,⟨⟨(R Z401 u80 80),Z4031,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1336 u122 122),Z2214,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4125,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,Z1533,(R (R u112 Z2482 112) u128 128),Z3557⟩,⟨Z979,(R u100 Z1801 100),Z2695,Z3775⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3974 u15 15),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1171 85),(R u112 (R u100 Z2048 100) 112),(R u121 Z2943 121)⟩,⟨⟨Z455,Z4051,Z455,Z455⟩,Z1375,(R u100 Z2263 100),Z3322⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4151,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1591,(R (R Z2562 u52 52) u58 58),Z3610⟩,⟨(R (R Z1014 u28 28) u52 52),(R u100 Z1866 100),Z2770,Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3991,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1222,Z2086,Z3086⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4072 u32 32),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1427,Z2325,Z3422⟩,⟨Z904,(R u37 (R u1 Z1677 1) 37),(R (R Z2615 u52 52) u59 59),Z3665⟩,⟨(R u21 Z1052 21),(R u101 Z1895 101),Z2803,Z3861⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4011,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u121 Z1268 121),Z2148,(R u121 Z3150 121)⟩,⟨⟨Z557,Z4093,Z557,Z557⟩,(R u85 Z1482 85),(R Z2380 u78 78),Z3505⟩,⟨Z941,(R u100 Z1754 100),Z2678,Z3716⟩,⟨(R u21 Z1080 21),(R u101 Z1937 101),(R Z2856 u127 127),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3916 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1142 21),(R u101 Z1997 101),(R u57 Z2926 57)⟩,⟨⟨Z406,Z4036,Z406,Z406⟩,(R Z1340 u122 122),Z2219,(R u63 Z3226 63)⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4129,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,Z1544,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3564⟩,⟨Z983,Z1817,(R u37 (R u21 Z2719 21) 37),Z3782⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3978 u15 15),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1195,(R u112 Z2052 112),(R u121 Z3028 121)⟩,⟨⟨(R u14 Z465 14),Z4057,(R u14 Z465 14),(R u14 Z465 14)⟩,Z1386,(R u37 Z2281 37),Z3327⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4156,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1634,Z2579,Z3620⟩,⟨Z1024,(R u100 Z1870 100),Z2778,Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3997,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1226,(R u121 Z2102 121),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u12 Z516 12),(R Z4076 u32 32),(R u12 Z516 12),(R u12 Z516 12)⟩,Z1435,(R u14 Z2339 14),Z3433⟩,⟨Z921,(R u101 (R u65 Z1703 65) 101),(R Z2620 u59 59),Z3689⟩,⟨(R u85 Z1061 85),(R u101 (R Z1904 u69 69) 101),Z2813,Z3866⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4017,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1282,(R Z2166 u122 122),Z3178⟩,⟨⟨(R Z561 u76 76),Z4097,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u85 Z1493 85),(R (R Z2404 u15 15) u48 48),Z3510⟩,⟨Z946,Z1758,Z2682,Z3724⟩,⟨(R u85 Z1103 85),(R u101 Z1941 101),Z2875,(R Z3898 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3903 u8 8) u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1108 85),(R u37 Z1969 37),Z2888⟩,⟨⟨Z334,Z4023,Z334,Z334⟩,(R (R Z1312 u28 28) u58 58),Z2181,(R Z3183 u58 58)⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4116,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,(R u14 Z1510 14),(R u112 Z2417 112),Z3521⟩,⟨Z962,(R Z1787 u36 36),(R u100 Z2687 100),Z3756⟩⟩,⟨⟨⟨Z35,(R Z3965 u15 15),Z35,Z35⟩,(R u85 Z1157 85),Z2011,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z437 65),Z4043,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1363 u28 28) u59 59),(R u100 Z2251 100),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R Z771 u80 80),Z4143,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u63 Z1571 63),(R u121 Z2516 121),Z3572⟩,⟨Z990,(R u100 Z1850 100),(R u101 (R u85 Z2746 85) 101),Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1215,Z2064,Z3052⟩,⟨⟨(R u12 Z474 12),Z4062,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1391,Z2299,Z3339⟩,⟨⟨Z896,Z4163,Z896,Z896⟩,(R (R Z1655 u80 80) u128 128),(R Z2591 u122 122),Z3642⟩,⟨Z1036,(R u37 Z1885 37),Z2794,Z3839⟩⟩,⟨⟨⟨Z139,Z4004,Z139,Z139⟩,(R u57 Z1239 57),Z2122,(R u57 Z3111 57)⟩,⟨⟨Z532,Z4084,Z532,Z532⟩,(R Z1446 u76 76),(R u112 Z2356 112),Z3489⟩,⟨Z927,(R Z1734 u36 36),Z2644,Z3706⟩,⟨(R u85 Z1068 85),(R u37 Z1910 37),Z2829,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3908 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1112 85),(R u37 Z1974 37),Z2908⟩,⟨⟨(R Z349 u69 69),Z4028,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1326,(R (R Z2194 u44 44) u59 59),Z3204⟩,⟨⟨Z660,Z4120,Z660,Z660⟩,(R u14 Z1520 14),(R u112 Z2462 112),Z3540⟩,⟨Z970,(R u100 Z1798 100),Z2691,Z3769⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3970 u15 15),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1168 85),(R u100 Z2044 100),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z447 65),Z4047,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1370,(R u100 Z2257 100),Z3318⟩,⟨⟨(R Z775 u80 80),Z4148,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1584,Z2548,Z3578⟩,⟨(R Z1010 u28 28),(R u100 Z1860 100),Z2766,Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3988 u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1219,(R u57 Z2076 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z479,(R Z4068 u32 32),Z479,Z479⟩,Z1422,(R u101 Z2316 101),Z3359⟩,⟨Z900,Z1659,Z2606,Z3651⟩,⟨Z1040,(R u101 Z1891 101),Z2798,Z3858⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4008,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u57 Z1251 57),(R (R Z2141 u44 44) u58 58),(R u57 Z3124 57)⟩,⟨⟨Z554,Z4090,Z554,Z554⟩,(R u21 Z1461 21),(R u112 Z2367 112),Z3500⟩,⟨Z932,(R u100 Z1751 100),Z2675,Z3712⟩,⟨Z1076,(R u101 Z1933 101),Z2851,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3913 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1133 21),(R u101 Z1987 101),(R u57 Z2923 57)⟩,⟨⟨(R Z403 u80 80),Z4032,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1337 u122 122),Z2215,(R Z3209 u122 122)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4126,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,Z1537,(R u112 (R Z2483 u80 80) 112),Z3559⟩,⟨Z980,Z1808,Z2700,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3975 u15 15),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1180,(R u100 Z2049 100),(R u121 Z2944 121)⟩,⟨⟨Z459,Z4052,Z459,Z459⟩,Z1377,(R u112 (R u100 Z2266 100) 112),Z3323⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4152,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1596,(R (R Z2563 u52 52) u58 58),Z3611⟩,⟨(R (R Z1015 u28 28) u52 52),(R u100 Z1867 100),Z2771,Z3826⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3992,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1223,(R u121 Z2093 121),Z3088⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4073 u32 32),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1429,Z2329,Z3428⟩,⟨Z906,(R u37 (R u1 Z1678 1) 37),(R (R Z2616 u52 52) u59 59),Z3668⟩,⟨(R u21 Z1057 21),(R u101 Z1896 101),Z2804,Z3862⟩⟩,⟨⟨⟨Z179,Z4012,Z179,Z179⟩,(R u121 Z1271 121),Z2152,(R Z3155 u127 127)⟩,⟨⟨Z558,Z4094,Z558,Z558⟩,(R u85 Z1487 85),Z2382,Z3506⟩,⟨Z943,Z1755,(R u100 Z2679 100),Z3718⟩,⟨(R u21 Z1081 21),(R u101 Z1938 101),(R Z2858 u127 127),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3961 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1143 21),(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z408 1),Z4037,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1341,Z2220,(R u63 Z3227 63)⟩,⟨⟨(R u16 (R u14 Z687 14) 16),Z4130,(R u16 (R u14 Z687 14) 16),(R u16 (R u14 Z687 14) 16)⟩,(R Z1550 u78 78),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3566⟩,⟨Z984,(R u100 Z1845 100),(R u37 (R u21 Z2720 21) 37),Z3783⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3979 u15 15),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1203 u8 8) u32 32),(R u112 (R u100 Z2054 100) 112),(R u121 Z3029 121)⟩,⟨⟨Z469,Z4058,Z469,Z469⟩,Z1387,(R u37 Z2284 37),Z3328⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4157,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1637,Z2580,Z3632⟩,⟨Z1027,(R u37 Z1873 37),Z2790,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1228,(R u121 Z2106 121),(R Z3102 u122 122)⟩,⟨⟨(R u12 Z520 12),(R Z4077 u32 32),(R u12 Z520 12),(R u12 Z520 12)⟩,Z1438,Z2346,Z3437⟩,⟨Z922,(R u101 (R u65 Z1704 65) 101),Z2639,Z3690⟩,⟨(R u85 Z1062 85),Z1905,(R u63 Z2814 63),Z3868⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4018,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1288,(R Z2167 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z562 u76 76),Z4098,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1496,(R u112 Z2409 112),Z3512⟩,⟨Z954,Z1763,(R u100 Z2683 100),Z3733⟩,⟨(R u85 Z1104 85),Z1958,(R (R Z2880 u52 52) u64 64),(R Z3899 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3904 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1109 85),(R u37 Z1970 37),Z2895⟩,⟨⟨Z335,Z4024,Z335,Z335⟩,(R (R Z1314 u28 28) u58 58),Z2188,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4117,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,(R u14 Z1517 14),Z2421,Z3522⟩,⟨Z967,(R Z1788 u36 36),Z2688,Z3757⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3966 u15 15) u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1159 85),(R (R (R Z2033 u8 8) u36 36) u48 48),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z440 65),Z4044,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1364 u28 28) u59 59),Z2252,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R Z772 u80 80),Z4144,(R Z772 u80 80),(R Z772 u80 80)⟩,(R (R Z1574 u15 15) u32 32),Z2537,Z3574⟩,⟨Z992,(R u100 Z1852 100),Z2753,Z3791⟩⟩,⟨⟨⟨Z87,Z3985,Z87,Z87⟩,Z1216,(R u57 Z2067 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u12 Z475 12),Z4063,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1392,(R u101 Z2304 101),Z3341⟩,⟨⟨Z897,Z4165,Z897,Z897⟩,(R (R Z1656 u80 80) u128 128),(R Z2592 u122 122),Z3644⟩,⟨Z1037,(R u37 (R Z1888 u5 5) 37),Z2795,Z3840⟩⟩,⟨⟨⟨Z141,Z4005,Z141,Z141⟩,(R u57 Z1242 57),Z2135,(R u57 Z3112 57)⟩,⟨⟨(R Z538 u15 15),Z4087,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u21 Z1449 21),(R u112 Z2358 112),Z3491⟩,⟨Z928,(R Z1735 u36 36),Z2645,Z3707⟩,⟨(R u85 Z1069 85),(R u37 Z1911 37),Z2838,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3910 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,Z1983,(R Z2909 u128 128)⟩,⟨⟨Z389,Z4029,Z389,Z389⟩,Z1328,(R (R Z2195 u44 44) u59 59),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4121,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,Z1527,(R u112 Z2463 112),Z3545⟩,⟨Z971,(R u100 Z1799 100),(R u100 Z2692 100),Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3971 u15 15),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1169 85),(R u112 Z2045 112),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z449 65),Z4048,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1372,(R u112 (R u100 Z2260 100) 112),Z3319⟩,⟨⟨Z830,Z4149,Z830,Z830⟩,Z1585,Z2551,Z3579⟩,⟨(R (R Z1011 u28 28) u52 52),(R u100 Z1862 100),Z2767,Z3817⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3989,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1220,(R u57 Z2080 57),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z495,(R Z4069 u32 32),Z495,Z495⟩,Z1424,(R u101 Z2317 101),Z3378⟩,⟨Z901,(R u37 (R u1 Z1666 1) 37),Z2610,Z3661⟩,⟨Z1041,(R u101 Z1892 101),Z2799,Z3859⟩⟩,⟨⟨⟨Z173,Z4009,Z173,Z173⟩,Z1256,(R Z2142 u58 58),(R u121 Z3137 121)⟩,⟨⟨Z555,Z4091,Z555,Z555⟩,(R u85 Z1475 85),(R u112 Z2369 112),Z3501⟩,⟨Z934,(R u100 Z1752 100),(R u100 Z2676 100),Z3713⟩,⟨(R u21 Z1077 21),(R u101 Z1934 101),(R Z2853 u127 127),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3914 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R u57 Z2924 57)⟩,⟨⟨(R Z404 u80 80),Z4034,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1338 u122 122),Z2217,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u16 (R u14 Z674 14) 16),Z4127,(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,Z1539,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3560⟩,⟨Z981,Z1810,(R u37 (R u21 Z2710 21) 37),Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3976 u15 15),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,(R u100 Z2050 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z462 12),Z4054,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1379,Z2276,Z3325⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4154,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1601 u127 127),(R (R Z2565 u52 52) u58 58),Z3612⟩,⟨Z1016,(R u100 Z1868 100),Z2776,Z3827⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3995,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1224,(R u121 Z2096 121),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z512,(R Z4074 u32 32),Z512,Z512⟩,Z1431,Z2335,Z3430⟩,⟨Z908,(R u101 (R u65 Z1692 65) 101),(R (R Z2618 u52 52) u59 59),Z3670⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),Z2806,Z3863⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4013,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u121 Z1274 121),Z2161,Z3158⟩,⟨⟨(R Z559 u76 76),Z4095,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u85 Z1488 85),(R u63 Z2394 63),Z3508⟩,⟨Z944,Z1756,Z2680,Z3721⟩,⟨(R u21 Z1083 21),(R u101 Z1939 101),Z2859,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3962 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1144 21),(R u101 Z1999 101),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z420 1),Z4039,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1352,Z2221,(R u63 Z3231 63)⟩,⟨⟨(R u14 Z696 14),Z4131,(R u14 Z696 14),(R u14 Z696 14)⟩,(R Z1551 u78 78),Z2488,Z3568⟩,⟨Z985,(R u100 Z1846 100),(R u101 (R u85 Z2736 85) 101),Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3981,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1206 u8 8) u32 32),(R u112 (R u100 Z2055 100) 112),(R u121 Z3039 121)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4059,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,Z1388,(R u37 Z2287 37),Z3331⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4158,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1643,Z2583,Z3635⟩,⟨Z1028,(R u37 Z1875 37),Z2791,Z3833⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4001,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1231,(R u121 Z2109 121),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u12 Z521 12),Z4081,(R u12 Z521 12),(R u12 Z521 12)⟩,(R Z1441 u76 76),(R u14 Z2347 14),Z3439⟩,⟨Z923,Z1712,Z2641,Z3691⟩,⟨(R u85 Z1064 85),(R u37 Z1906 37),(R u63 Z2815 63),Z3873⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4019 u32 32),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,Z1293,(R Z2168 u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z563 u76 76),Z4099,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1500,(R u112 Z2412 112),Z3515⟩,⟨Z956,Z1765,Z2684,Z3752⟩,⟨(R u85 Z1105 85),(R u37 Z1959 37),(R (R Z2881 u52 52) u64 64),(R Z3900 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3905 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1110 85),(R u37 Z1971 37),(R Z2906 u128 128)⟩,⟨⟨Z344,Z4026,Z344,Z344⟩,Z1322,(R (R Z2191 u44 44) u59 59),Z3192⟩,⟨⟨Z656,Z4118,Z656,Z656⟩,Z1518,Z2426,Z3524⟩,⟨Z968,(R u100 Z1796 100),(R u100 Z2689 100),Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3967 u15 15),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1166 85),(R u112 (R u100 Z2042 100) 112),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z441 65),Z4045,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1365 u28 28) u59 59),(R u112 (R u100 Z2254 100) 112),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R Z773 u80 80),Z4145,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1580,Z2541,Z3575⟩,⟨Z995,(R u100 Z1854 100),Z2764,Z3792⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3986,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1217,(R u57 Z2070 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u14 Z476 14),(R Z4065 u32 32),(R u14 Z476 14),(R u14 Z476 14)⟩,Z1393,(R u101 Z2310 101),Z3351⟩,⟨Z898,(R (R Z1657 u80 80) u128 128),(R Z2593 u122 122),Z3645⟩,⟨Z1038,(R u101 Z1889 101),Z2796,Z3841⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4006,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u57 Z1245 57),(R (R Z2138 u44 44) u58 58),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z550,Z4088,Z550,Z550⟩,(R u21 Z1452 21),Z2361,Z3495⟩,⟨Z929,(R u100 Z1749 100),Z2646,Z3708⟩,⟨(R u85 Z1073 85),(R u37 Z1913 37),Z2839,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3911 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),(R u101 Z1985 101),(R Z2910 u128 128)⟩,⟨⟨(R Z400 u80 80),Z4030,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1331,(R Z2196 u59 59),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z4122,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,Z1530,(R u112 Z2472 112),Z3546⟩,⟨Z972,(R u100 Z1800 100),(R u100 Z2693 100),Z3774⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3973 u15 15),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1170 85),(R u112 Z2046 112),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z450 65),(R Z4050 u32 32),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1373,(R u112 Z2261 112),Z3321⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4150,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1587,Z2560,Z3608⟩,⟨(R (R Z1013 u28 28) u52 52),(R u100 Z1865 100),Z2768,Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3990,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1221,(R u57 Z2083 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z505,(R Z4071 u32 32),Z505,Z505⟩,Z1425,(R u101 Z2320 101),Z3408⟩,⟨Z903,(R u37 (R u1 Z1672 1) 37),Z2613,Z3663⟩,⟨(R u21 Z1044 21),(R u101 Z1894 101),Z2802,Z3860⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4010,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u121 Z1265 121),(R (R Z2143 u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z556,Z4092,Z556,Z556⟩,(R u85 Z1481 85),Z2372,Z3503⟩,⟨Z936,(R u100 Z1753 100),Z2677,Z3715⟩,⟨(R u21 Z1078 21),(R u101 Z1936 101),(R Z2854 u127 127),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3915 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1141 21),(R u101 Z1996 101),(R u57 Z2925 57)⟩,⟨⟨(R Z405 u80 80),(R Z4035 u32 32),(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1339 u122 122),Z2218,(R u63 Z3225 63)⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z4128,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,Z1541,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3563⟩,⟨Z982,Z1811,(R u37 (R u21 Z2716 21) 37),Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3977 u15 15),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1189,(R u112 Z2051 112),(R u121 Z3027 121)⟩,⟨⟨(R u12 Z463 12),Z4055,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1384,(R u37 Z2278 37),Z3326⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4155,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1605 u127 127),(R (R Z2567 u52 52) u58 58),Z3613⟩,⟨Z1022,(R u100 Z1869 100),Z2777,Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3996,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1225,(R u121 Z2100 121),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u12 Z515 12),(R Z4075 u32 32),(R u12 Z515 12),(R u12 Z515 12)⟩,Z1433,(R u14 Z2336 14),Z3432⟩,⟨Z920,(R u101 (R u65 Z1698 65) 101),(R (R Z2619 u52 52) u59 59),Z3680⟩,⟨(R u85 Z1060 85),(R u101 Z1901 101),(R u63 Z2811 63),Z3864⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4014,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u121 Z1277 121),(R Z2164 u122 122),Z3166⟩,⟨⟨(R Z560 u76 76),Z4096,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u85 Z1490 85),(R u63 Z2399 63),Z3509⟩,⟨Z945,Z1757,(R u100 Z2681 100),Z3722⟩,⟨(R u21 Z1085 21),(R u101 Z1940 101),Z2863,(R (R Z3897 u8 8) u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3963 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1154,(R u101 Z2000 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z429,Z4040,Z429,Z429⟩,Z1353,Z2222,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z761,Z4141,Z761,Z761⟩,Z1553,(R u57 Z2490 57),Z3569⟩,⟨Z988,(R u100 Z1847 100),(R u101 (R u85 Z2742 85) 101),Z3786⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3982,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1213,(R u100 Z2056 100),(R u121 Z3040 121)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4060,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,Z1389,(R u37 Z2290 37),Z3333⟩,⟨⟨Z883,Z4159,Z883,Z883⟩,(R Z1653 u80 80),(R Z2588 u122 122),Z3639⟩,⟨Z1029,(R u37 Z1879 37),Z2792,Z3835⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1232,Z2112,Z3105⟩,⟨⟨(R u12 Z522 12),Z4082,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1444 u76 76),(R u14 Z2348 14),Z3458⟩,⟨Z924,Z1729,Z2642,Z3696⟩,⟨(R u85 Z1065 85),(R u37 Z1907 37),(R u63 Z2823 63),Z3874⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4020,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R Z1310 u28 28) u58 58),(R Z2169 u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u12 Z567 12),Z4100,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u14 Z1506 14),(R u112 Z2413 112),Z3517⟩,⟨Z957,Z1782,(R u100 Z2685 100),Z3753⟩,⟨(R u85 Z1106 85),(R u37 Z1960 37),(R (R Z2884 u52 52) u64 64),(R Z3901 u8 8)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
