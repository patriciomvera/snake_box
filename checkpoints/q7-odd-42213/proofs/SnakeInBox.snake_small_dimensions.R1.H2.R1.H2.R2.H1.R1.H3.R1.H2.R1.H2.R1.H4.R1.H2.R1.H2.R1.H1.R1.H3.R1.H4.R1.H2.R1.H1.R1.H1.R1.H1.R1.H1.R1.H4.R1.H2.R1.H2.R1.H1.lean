import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2625242 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879686309) (lf 1810525) (lf 3375445)) (node (lf 96217938911367) (lf 4094124059) (lf 1585320401323032608) (lf 105563317338136)) (node (lf 10671562903) (lf 125908377247941) (lf 2056371) (lf 1835104)) (node (lf 53328528777241) (lf 16040714383) (lf 3252619) (lf 53328528777241))) (node (node (lf 13221568645) (lf 16040452263) (lf 123709890978005) (lf 3318163)) (node (lf 14161191059) (lf 33538661785629) (lf 1099008066820260036) (lf 136349911810076)) (node (lf 10805780629) (lf 14027382981) (lf 16712130775) (lf 10805780629)) (node (lf 88521223381137) (lf 6107603027) (lf 3375385) (lf 88521223381137))) (node (node (lf 11208417415) (lf 3557187603) (lf 9298167940976811278492) (lf 3408249)) (node (lf 46732801155093) (lf 1564735) (lf 6913040425) (lf 123156577386536)) (node (lf 103914654638235) (lf 1679437) (lf 138555311210682) (lf 103914654638235)) (node (lf 125906229502117) (lf 12544200348022960848916) (lf 3309867) (lf 125906229502117))) (node (node (lf 9731907717) (lf 1564823) (lf 123710025195735) (lf 3441023)) (node (lf 6641530511650192507012) (lf 1441187619047702576) (lf 16040902862) (lf 138551351017536)) (node (lf 7010483411371519295630) (lf 1695823) (lf 9445872510601273245884) (lf 7010483411371519295630)) (node (lf 2751766537) (lf 1108007568553951382) (lf 3522881) (lf 2751766537)))) (node (node (node (lf 1204357) (lf 11611185293) (lf 68725718605909) (lf 3539285)) (node (lf 6493974569610265067656) (lf 16845856923) (lf 1013431976714698912) (lf 1245208)) (node (lf 14429659287) (lf 1630279) (lf 9224480056518695862450) (lf 1867876)) (node (lf 53328528744465) (lf 53331750395921) (lf 3326211) (lf 53328528744465))) (node (node (lf 13221666949) (lf 1450033) (lf 121510733455517) (lf 3490145)) (node (lf 7748434236364146507923) (lf 106115557187741) (lf 9003074083391570215076) (lf 105563719991326)) (node (lf 10404369013426366930962) (lf 13960265924) (lf 2023639) (lf 10404369013426366930962)) (node (lf 123708011454621) (lf 14430150867) (lf 3522841) (lf 123708011454621))) (node (node (lf 1122313) (lf 1466515) (lf 53332690034719) (lf 3539321)) (node (lf 117108257235091) (lf 4362592287) (lf 68726792429613) (lf 116560312827956)) (node (lf 8117288054694580748428) (lf 6241755205) (lf 1711436586065559612) (lf 8117288054694580748428)) (node (lf 1026919682631049348) (lf 990909030104334484) (lf 3424565) (lf 1026919682631049348))) (node (node (lf 11342585993) (lf 1482921) (lf 123710025097375) (lf 86871082516496)) (node (lf 1237015) (lf 12953559217) (lf 679987) (lf 126458065109076)) (node (lf 8191210140077751713934) (lf 6375989319) (lf 210014103650366) (lf 8191210140077751713934)) (node (lf 163831125229612) (lf 6376104027) (lf 3293509) (lf 163831125229612)))) (node (node (node (lf 872488965) (lf 1433647) (lf 68725987057741) (lf 3490135)) (node (lf 7674638256168252833928) (lf 68723839311931) (lf 1153045214430625952) (lf 92369446043676)) (node (lf 14429708439) (lf 14430101703) (lf 16712114357) (lf 136354877866086)) (node (lf 88521357631633) (lf 14027448465) (lf 3514795) (lf 88521357631633))) (node (node (lf 4764803079) (lf 35737416605713) (lf 123709890928797) (lf 3309933)) (node (lf 46730922074131) (lf 139101174472885) (lf 127008828350631) (lf 125354929586206)) (node (lf 120407194820755) (lf 13960265864) (lf 2056315) (lf 120407194820755)) (node (lf 1351717) (lf 14430134419) (lf 3359007) (lf 1351717))) (node (node (lf 22541666230281) (lf 1387141674136125460) (lf 6510338127) (lf 3391869)) (node (lf 86321931657349) (lf 12953575611) (lf 130307497500845) (lf 136351522422836)) (node (lf 34636831121435) (lf 14832771277) (lf 141304224768221) (lf 34636831121435)) (node (lf 11342766215) (lf 1098999269653250196) (lf 3162431) (lf 11342766215))) (node (node (lf 112710479126669) (lf 1581209) (lf 1008928926708908190) (lf 116557896908816)) (node (lf 47830836387863) (lf 46734412128261) (lf 2007251) (lf 123159664394326)) (node (lf 53328528793629) (lf 14966989007) (lf 141304157634784) (lf 53328528793629)) (node (lf 12483674284) (lf 16846135515) (lf 3195211) (lf 12483674284)))) (node (node (node (lf 4630814725) (lf 11879702695) (lf 68725718556701) (lf 3178845)) (node (lf 82814444134824463330082835) (lf 68723839311925) (lf 7315693637) (lf 117658213859356)) (node (lf 1261025489527685140) (lf 14430036103) (lf 16443547861) (lf 1261025489527685140)) (node (lf 123705863954585) (lf 123709085556881) (lf 3522835) (lf 123705863954585))) (node (node (lf 11208302727) (lf 97318390276241) (lf 139103053717709) (lf 3285391)) (node (lf 29139004497941) (lf 139100905971885) (lf 1108012517094375590) (lf 98967321215016)) (node (lf 51129237069845) (lf 1695949) (lf 1007707) (lf 51129237069845)) (node (lf 10773348923201055662084) (lf 51132995510293) (lf 3424553) (lf 10773348923201055662084))) (node (node (lf 10268778631) (lf 12148056213) (lf 6376087583) (lf 3539325)) (node (lf 117110136316053) (lf 12819325087) (lf 1957999) (lf 125357211287616)) (node (lf 87421577519247) (lf 13758931085) (lf 9445872513900345131228) (lf 87421577519247)) (node (lf 15503581351) (lf 1540278906820018198) (lf 3375425) (lf 15503581351))) (node (node (lf 918828891648401540) (lf 2039961) (lf 1585320401457348688) (lf 136349106503696)) (node (lf 87421443301523) (lf 15369609413) (lf 2023635) (lf 136353804124246)) (node (lf 35736342749201) (lf 16040714439) (lf 3162371) (lf 35736342749201)) (node (lf 7315267629) (lf 14967070875) (lf 3342667) (lf 7315267629))))) (node (node (node (node (lf 155653) (lf 11879686285) (lf 53332555817045) (lf 3391829)) (node (lf 113810124955783) (lf 12819341499) (lf 141302345490653) (lf 117657945423896)) (node (lf 118208171548823) (lf 117111747289221) (lf 1859795) (lf 136354475212896)) (node (lf 35736342732817) (lf 8781650092566125265038) (lf 3260675) (lf 35736342732817))) (node (node (lf 11074117765) (lf 16040583343) (lf 139103322218715) (lf 3375457)) (node (lf 10403111059) (lf 68723570810925) (lf 1099008066820260004) (lf 138548935098396)) (node (lf 720660063086346376) (lf 13356277897) (lf 2040055) (lf 720660063086346376)) (node (lf 123705863938201) (lf 5704933395) (lf 3408153) (lf 123705863938201))) (node (node (lf 13355901063) (lf 1482931) (lf 1826911) (lf 3424633)) (node (lf 29139004465157) (lf 4362592315) (lf 8121016361) (lf 1376296)) (node (lf 121506840682651) (lf 5436448837) (lf 2072701) (lf 121506840682651)) (node (lf 125906229436549) (lf 1531274456545656852) (lf 3326251) (lf 125906229436549))) (node (node (lf 10268778629) (lf 1368215) (lf 123710025195679) (lf 3506559)) (node (lf 7822230220957885309074) (lf 1441187619047702560) (lf 16040706222) (lf 117661971955796)) (node (lf 8191075032088930599054) (lf 5436465223) (lf 210014909087838) (lf 8191075032088930599054)) (node (lf 10920688686960707141640) (lf 1108003719927611542) (lf 3547567) (lf 10920688686960707141640)))) (node (node (node (lf 1204359) (lf 15906218149) (lf 53332555767885) (lf 3359063)) (node (lf 7674566190327676371080) (lf 9224227824150620029082) (lf 1153045214564941984) (lf 136349643374616)) (node (lf 10671546515) (lf 56630687948871) (lf 16980582645) (lf 136354743648356)) (node (lf 53330676293657) (lf 12396644407632502292496) (lf 3350935) (lf 53330676293657))) (node (node (lf 13221798021) (lf 35737416622121) (lf 139103053766813) (lf 3514795)) (node (lf 1220629) (lf 139101174472891) (lf 1099008066820014244) (lf 116558836432926)) (node (lf 87421711769747) (lf 114362498449544) (lf 2039929) (lf 87421711769747)) (node (lf 123708011454617) (lf 14698586323) (lf 3162395) (lf 123708011454617))) (node (node (lf 22541666164743) (lf 1482805) (lf 53332690001999) (lf 3187075)) (node (lf 99516339626131) (lf 4228341791) (lf 1639370194458083372) (lf 117659824472116)) (node (lf 8117414157133615939724) (lf 7315497029) (lf 14020088513050138345532) (lf 8117414157133615939724)) (node (lf 1368103) (lf 1098999269653364884) (lf 3506485) (lf 1368103))) (node (node (lf 11342651529) (lf 1482905) (lf 122610245099679) (lf 92368640737296)) (node (lf 17044108140563) (lf 12953559201) (lf 2023669) (lf 1736788)) (node (lf 1318945) (lf 7449731143) (lf 141304224751841) (lf 1318945)) (node (lf 1433773) (lf 6376087635) (lf 3227975) (lf 1433773)))) (node (node (node (lf 1409359877) (lf 4228259887) (lf 53332555702301) (lf 3539287)) (node (lf 1543675923) (lf 68723570860085) (lf 15504023779) (lf 98966515908636)) (node (lf 14429642887) (lf 15503843527) (lf 16980549861) (lf 2031736)) (node (lf 106113677910173) (lf 123709085573265) (lf 3547567) (lf 106113677910173))) (node (node (lf 1543626759) (lf 35737416572945) (lf 139103322218701) (lf 3162479)) (node (lf 29139004465171) (lf 106115557073053) (lf 131407143297191) (lf 126454441230366)) (node (lf 120409073901723) (lf 13960249480) (lf 1024123) (lf 120409073901723)) (node (lf 29140078370853) (lf 14698569875) (lf 3178789) (lf 29140078370853))) (node (node (lf 9740061023700435124228) (lf 1387137825643986964) (lf 53332689936415) (lf 3416479)) (node (lf 99516339658901) (lf 12953575599) (lf 139104127393965) (lf 116561118134336)) (node (lf 86441664369572614550798358) (lf 15906513101) (lf 141304224653533) (lf 86441664369572614550798358)) (node (lf 15503532199) (lf 1761367) (lf 3211583) (lf 15503532199))) (node (node (lf 95118293049477) (lf 2040001) (lf 1004422578034032798) (lf 123154966773776)) (node (lf 47830433718279) (lf 55531042021381) (lf 2007219) (lf 125358687682646)) (node (lf 18144022437905) (lf 16040730831) (lf 141304157634752) (lf 18144022437905)) (node (lf 1417261) (lf 14832853147) (lf 3244363) (lf 1417261)))) (node (node (node (lf 9463472261) (lf 16040468655) (lf 105180088500219139439820828) (lf 3277149)) (node (lf 10134659219) (lf 35738221912093) (lf 6778560549) (lf 123155772080156)) (node (lf 1261021641035644936) (lf 15503777927) (lf 16443547829) (lf 1261021641035644936)) (node (lf 106113677910161) (lf 15101206673) (lf 3211543) (lf 106113677910161))) (node (node (lf 13355786375) (lf 106114751766673) (lf 121510330736797) (lf 3342703)) (node (lf 46731190542357) (lf 139100905971869) (lf 1108016365720617126) (lf 105564391079976)) (node (lf 85837127663781805736280084) (lf 1794253) (lf 1007675) (lf 85837127663781805736280084)) (node (lf 95119098552453) (lf 1531274456545771588) (lf 3162411) (lf 95119098552453))) (node (node (lf 11342520455) (lf 9002857884217955877012) (lf 6376054863) (lf 3359103)) (node (lf 117108525670533) (lf 12819226783) (lf 7449927759) (lf 126456722931776)) (node (lf 105014032031887) (lf 15906611405) (lf 9445872513900345000124) (lf 105014032031887)) (node (lf 15503515783) (lf 1540282755446259734) (lf 3408193) (lf 15503515783))) (node (node (lf 87420906365063) (lf 16711491737) (lf 1585320401457348640) (lf 85772107743256)) (node (lf 10268893331) (lf 15369674949) (lf 2023603) (lf 138552827412566)) (node (lf 53330676293663) (lf 13893165199) (lf 3187075) (lf 53330676293663)) (node (lf 4094009381) (lf 14698569883) (lf 3178833) (lf 4094009381))))) (node (node (node (node (lf 141838207991812) (lf 15906250925) (lf 68725987057755) (lf 3424597)) (node (lf 113811198828687) (lf 12685107355) (lf 141302345474209) (lf 125354526933016)) (node (lf 10268893319) (lf 125908377182341) (lf 1859763) (lf 138553498501216)) (node (lf 53330676293661) (lf 1712209) (lf 3293443) (lf 53330676293661))) (node (node (lf 13221601413) (lf 16040452239) (lf 123709890977949) (lf 3408225)) (node (lf 14161207443) (lf 68723570810909) (lf 1062975421309026468) (lf 92369580261406)) (node (lf 1269787) (lf 14027382921) (lf 16577781975) (lf 1269787)) (node (lf 106113677893777) (lf 6107619411) (lf 3424537) (lf 106113677893777))) (node (node (lf 13356032135) (lf 12148170899) (lf 53332690034775) (lf 3449251)) (node (lf 46732801187861) (lf 35738356146207) (lf 8120999977) (lf 136350717116456)) (node (lf 103914386186381) (lf 6241787981) (lf 1711436586065690716) (lf 103914386186381)) (node (lf 810742502202318980) (lf 121510330671253) (lf 3375413) (lf 810742502202318980))) (node (node (lf 11342520453) (lf 1107989973884518550) (lf 123710025162959) (lf 3539327)) (node (lf 7822230218758660702340) (lf 1441187619047604256) (lf 1007699) (lf 123159530176596)) (node (lf 8191210140627843104918) (lf 6376005711) (lf 210014909087806) (lf 8191210140627843104918)) (node (lf 792726454291169416) (lf 1108007568553853078) (lf 3178821) (lf 792726454291169416)))) (node (node (node (lf 9798992004) (lf 15906349229) (lf 68725987057749) (lf 3408215)) (node (lf 7674638256168252850316) (lf 1548349) (lf 9445746397716005126304) (lf 138548666662936)) (node (lf 14429642899) (lf 56630687883271) (lf 16712114405) (lf 138553766936676)) (node (lf 53330676293649) (lf 1513254010252525584) (lf 3416479) (lf 53330676293649))) (node (node (lf 7231862348606289805445) (lf 35737416622097) (lf 123709890928845) (lf 3539297)) (node (lf 15944596496403) (lf 139100906021045) (lf 1892455) (lf 117658348077086)) (node (lf 102815008792731) (lf 114362498449544) (lf 3080313) (lf 102815008792731)) (node (lf 123708011454609) (lf 14295916691) (lf 3326235) (lf 123708011454609))) (node (node (lf 13745036271621) (lf 11363464594523139899412) (lf 6510338135) (lf 3219847)) (node (lf 117108525670547) (lf 4228243487) (lf 139104127590605) (lf 125356405981236)) (node (lf 8117414157133615890572) (lf 7315628109) (lf 1711436585126035516) (lf 8117414157133615890572)) (node (lf 11745435815) (lf 1098995421161226388) (lf 3522869) (lf 11745435815))) (node (node (lf 6198790635083801870468) (lf 2039989) (lf 122609976598687) (lf 98965710602256)) (node (lf 47830433718291) (lf 9445602264933595480224) (lf 2056437) (lf 136353669906516)) (node (lf 18144022470681) (lf 7449862223) (lf 141304224751809) (lf 18144022470681)) (node (lf 1532077) (lf 104576584825608357357961242) (lf 3342663) (lf 1532077)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 68725987057693) (lf 3391835)) (node (lf 1812127763) (lf 35738221977645) (lf 15436906723) (lf 105563585773596)) (node (lf 1253401) (lf 13893165191) (lf 16980549845) (lf 2064508)) (node (lf 123705863954589) (lf 15101206733) (lf 3383707) (lf 123705863954589))) (node (node (lf 4764917767) (lf 97318524493969) (lf 123709890863261) (lf 3211631)) (node (lf 46732801122323) (lf 139101174472877) (lf 1108016365720846534) (lf 1294366)) (node (lf 837756402579759250) (lf 745551) (lf 8389615707) (lf 837756402579759250)) (node (lf 29139809902597) (lf 981902380739747986) (lf 3227941) (lf 29139809902597))) (node (node (lf 84122371432583) (lf 1387141674136010772) (lf 6510338079) (lf 3441021)) (node (lf 117108525703317) (lf 12953575583) (lf 130307430383788) (lf 117660629778496)) (node (lf 86441664369572614550798350) (lf 14832738501) (lf 141304224653501) (lf 86441664369572614550798350)) (node (lf 127004935774343) (lf 1540282755446358086) (lf 3309887) (lf 127004935774343))) (node (node (lf 112710479093893) (lf 1384601) (lf 1843297) (lf 125353990062096)) (node (lf 10256524826167014998022) (lf 1459221259950268420) (lf 2056439) (lf 126458199326806)) (node (lf 35736342749209) (lf 14027448463) (lf 141304157438144) (lf 35736342749209)) (node (lf 3288703013) (lf 14967070931) (lf 3260747) (lf 3288703013)))) (node (node (node (lf 10000343173) (lf 12819226791) (lf 105181121531399715726917660) (lf 3293533)) (node (lf 10403094675) (lf 68723839311917) (lf 59930162274341) (lf 125354795368476)) (node (lf 1261025489527685128) (lf 127008023044231) (lf 16443416757) (lf 1261025489527685128)) (node (lf 123705863954577) (lf 1728595) (lf 3277079) (lf 123705863954577))) (node (node (lf 11208351879) (lf 1466419) (lf 139103053717661) (lf 3252619)) (node (lf 29138736029701) (lf 139100905906333) (lf 9076870067985174806694) (lf 116559507521576)) (node (lf 85837127663781805736230924) (lf 1794255) (lf 16980599003) (lf 85837127663781805736230924)) (node (lf 125906229469349) (lf 1531274456545771540) (lf 3195179) (lf 125906229469349))) (node (node (lf 84122371432581) (lf 1466535) (lf 6376054815) (lf 3383707)) (node (lf 117110136348821) (lf 1581121) (lf 7449927727) (lf 1572928)) (node (lf 122608365592731) (lf 15906480269) (lf 9445872513899808129212) (lf 122608365592731)) (node (lf 1035923583082487942) (lf 1108007568553951430) (lf 3440961) (lf 1035923583082487942))) (node (node (lf 96217938927759) (lf 1116998272785121432) (lf 12986944728738600452128) (lf 92369177608216)) (node (lf 118207768879251) (lf 14295801989) (lf 2056419) (lf 125359358771296)) (node (lf 18143888220177) (lf 16040845519) (lf 3195139) (lf 18143888220177)) (node (lf 7315234853) (lf 16846119067) (lf 3211601) (lf 7315234853))))) (node (node (node (node (lf 1106053) (lf 12684992677) (lf 53332555816989) (lf 3490133)) (node (lf 927837190414786694) (lf 12550824091) (lf 1153045214564942032) (lf 126454038577176)) (node (lf 118207768879239) (lf 1026937276964839556) (lf 1728691) (lf 126459138850916)) (node (lf 35736342700049) (lf 53331750412305) (lf 3318163) (lf 35736342700049))) (node (node (lf 11074183301) (lf 8781505959783715618958) (lf 139103053766869) (lf 3440993)) (node (lf 14161240211) (lf 95507501207548606221221916) (lf 1099004218327990436) (lf 98966650126366)) (node (lf 10404369013426501156891) (lf 14027366537) (lf 2023655) (lf 10404369013426501156891)) (node (lf 123705863938193) (lf 5839151123) (lf 3490073) (lf 123705863938193))) (node (node (lf 7305658333200028598407) (lf 1532083) (lf 6510338139) (lf 3506553)) (node (lf 46732801122309) (lf 4362592303) (lf 1941613) (lf 138549740404776)) (node (lf 121506572230797) (lf 7315529805) (lf 1711436586065690684) (lf 121506572230797)) (node (lf 1026915284316102788) (lf 1098999269653364932) (lf 3391797) (lf 1026915284316102788))) (node (node (lf 10268844169) (lf 1581237) (lf 123710025162911) (lf 85771570872336)) (node (lf 7822230220957885309060) (lf 1441187618913386528) (lf 1007667) (lf 125358553464916)) (node (lf 8191210140627843072142) (lf 7449747535) (lf 210014908956734) (lf 8191210140627843072142)) (node (lf 483373) (lf 9076798001593970114710) (lf 3227973) (lf 483373)))) (node (node (node (lf 1089541) (lf 15906218125) (lf 53332555767837) (lf 3424599)) (node (lf 7674638256168252850312) (lf 35738222026805) (lf 1153045214564843680) (lf 86871887822876)) (node (lf 10671546503) (lf 1468229558850871302) (lf 16712114389) (lf 1884262)) (node (lf 88521357631641) (lf 15101206735) (lf 3449251) (lf 88521357631641))) (node (node (lf 1543577607) (lf 35737416605737) (lf 139103322218709) (lf 3178861)) (node (lf 29138736029715) (lf 139100906021021) (lf 7449927751) (lf 123155906297886)) (node (lf 120407194837147) (lf 13289160840) (lf 140754200477940) (lf 120407194837147)) (node (lf 7084274890716363292816) (lf 14698602707) (lf 3440925) (lf 7084274890716363292816))) (node (node (lf 22541666164741) (lf 1387141674136125476) (lf 53332690001951) (lf 3375485)) (node (lf 117110136283283) (lf 11732417495893935505438) (lf 139104127590573) (lf 1474612)) (node (lf 1302559) (lf 14027432133) (lf 141304224768237) (lf 1302559)) (node (lf 96218610196615) (lf 9003002017000365523092) (lf 3178813) (lf 96218610196615))) (node (node (lf 86321394720901) (lf 1581225) (lf 1008928926708973774) (lf 105562780467216)) (node (lf 17044108140551) (lf 1613893) (lf 2007267) (lf 138552693194836)) (node (lf 35736342749213) (lf 14027448519) (lf 141304224555201) (lf 35736342749213)) (node (lf 1532079) (lf 14967087323) (lf 3162443) (lf 1532079)))) (node (node (node (lf 4630585349) (lf 7449600047) (lf 68725718556749) (lf 3440987)) (node (lf 5570224147) (lf 35738221977629) (lf 1876069) (lf 116558702215196)) (node (lf 18143619768341) (lf 15503909063) (lf 16980549813) (lf 138555109113976)) (node (lf 88521357598865) (lf 14027432081) (lf 3178761) (lf 88521357598865))) (node (node (lf 10134560903) (lf 106114751783057) (lf 139103322218653) (lf 3244399)) (node (lf 15944596496389) (lf 139101174472861) (lf 1108016365720846502) (lf 136350046027806)) (node (lf 1286173) (lf 181425459019852) (lf 8389615675) (lf 1286173)) (node (lf 55528894308389) (lf 1744981) (lf 3309861) (lf 55528894308389))) (node (node (lf 9731907719) (lf 12685058213) (lf 6376087639) (lf 3506557)) (node (lf 117108257235077) (lf 106115691307167) (lf 138554371571884) (lf 123158187999296)) (node (lf 88521357615255) (lf 15906480325) (lf 139104127525053) (lf 88521357615255)) (node (lf 11745419399) (lf 1540282755446358038) (lf 3350935) (lf 11745419399))) (node (node (lf 112711552966797) (lf 2039977) (lf 53332690051105) (lf 1179664)) (node (lf 10256777031044682629126) (lf 14295867589) (lf 2023651) (lf 1753174)) (node (lf 53328528793625) (lf 14966972615) (lf 141303889002688) (lf 53328528793625)) (node (lf 4094042157) (lf 16846151899) (lf 3293515) (lf 4094042157)))) (node (node (node (lf 11074084997) (lf 11745419407) (lf 105181121517887267174711324) (lf 3342685)) (node (lf 12013707411) (lf 68723839311901) (lf 130307497681061) (lf 1277980)) (node (lf 1261025489527668744) (lf 1035945575865442438) (lf 16712130791) (lf 1261025489527668744)) (node (lf 123708011454623) (lf 5839167571) (lf 3293463) (lf 123708011454623))) (node (node (lf 13355835527) (lf 3959857203) (lf 139103053652125) (lf 3375481)) (node (lf 46730922074117) (lf 9298023808194401697964) (lf 8121016421) (lf 117659019165736)) (node (lf 88521223397525) (lf 14631420108) (lf 16980598971) (lf 88521223397525)) (node (lf 125905424130181) (lf 1531270608053633044) (lf 3244331) (lf 125905424130181))) (node (node (lf 92918464454789) (lf 1564839) (lf 6375989279) (lf 3408255)) (node (lf 117110136283269) (lf 35738356260897) (lf 1648378493358686254) (lf 136352327729216)) (node (lf 122608365592719) (lf 8707854109071898083468) (lf 9335178535360133824700) (lf 122608365592719)) (node (lf 1384489) (lf 999917328870719638) (lf 3506497) (lf 1384489))) (node (node (lf 113810124972175) (lf 4228358203) (lf 1585320401457250336) (lf 98966247473176)) (node (lf 87421443301511) (lf 15369543813) (lf 2056403) (lf 126458870415456)) (node (lf 35736342732825) (lf 14966972559) (lf 3227907) (lf 35736342732825)) (node (lf 7315365933) (lf 9224371956933029675162) (lf 3293521) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c66185844b07a9 0xf5a38dc5330acd 0x13941dd471d873e 0x13942b3471f8a8a) (w 0x165430583da8e43 0xd6403c47238b42 0x1584276855c86b3 0x158622783da8abb)) (q (w 0x182a392c0c104a1 0x194c32847278cba 0x12aa395c6250e53 0x12da252c4a509de) (w 0x4d2255c4fb0a0a 0x168209fc13f013a 0x1cb61eb84fb8e4e 0x1cbe2348463067d))) (q (q (w 0x32398c4e907ad 0xf2c0148733819a 0x13c41e44735878e 0x13fc1e543c987a2) (w 0x1cde28a855907a3 0x196a39cc39f0779 0x13e41f2473b8cba 0x119418883df87be)) (q (w 0x1cf605c825087cb 0x18fa2b0c0f10ac1 0x14b439fc65b0cba 0x182c32e86008e83) (w 0x172432285ae8e87 0x176a126c24d027a 0x19342f847458ca6 0x196c32e86228be3)))) (q (q (q (w 0x143c297474788fe 0x165432d85668e93 0x19142e4474b8bb2 0x11f6312847c8e9b) (w 0x18943a7c6530c05 0x163c321852c8ea3 0x18a631586288ea7 0x1d142e347558bbe)) (q (w 0x1d5e18b83e28e8b 0x18123acc5330ac5 0xf042d7875b8c8a 0x13942b1413d827a) (w 0x173a3aec3d50783 0x164433145cf8c96 0x189e3a986268cc7 0x15923afc2f7078d))) (q (q (w 0x176c17347618a66 0x1d9632e85d88ec7 0x180c2c686410a59 0x1d4e3a985dc8ecf) (w 0x1764172476985ca 0x3d23b5c65b0b2a 0x1d3412a40f58b36 0x36434b459b8bba)) (q (w 0xbdc1e4476d8d26 0x161e2c3859e8edf 0x167e28585150dd9 0x1dc628b85150d91) (w 0xcdc2e086210bed 0xac42ad477383d2 0x162c2e147758a2e 0x12fc36d45c383d2))))) (q (q (q (q (w 0x194c32046db862e 0xea41e547778b8e 0xaec28b855a8ef3 0x1dee29f81f08577) (w 0x1b223bec18f0245 0x34e3b680d301aa 0x1db621e85150795 0x10a6214843b067d)) (q (w 0xcc23bfc18f0d49 0x171a3c0c32f069e 0x18ac2e547838ca6 0x3341e447858c0e) (w 0x12ea3c3c2f70876 0x1d9432d44bb8a4e 0x1dae3b585688ecb 0x1aba3c4c62b0c0d))) (q (q (w 0x190a3c5c1a3031e 0x1e3e2ee878d8c8a 0x14b41df874f0c81 0x14e42b34791873e) (w 0x1e5627385668f27 0xefa3cbc53d07fd 0x17040f4479989d2 0x159c27382528b83)) (q (w 0x16542c6865b0b8e 0x195232dc5d90bb6 0x10a439a479b8e9a 0x1e7632286548e6b) (w 0x1e6e12a879b0a91 0x48a3cfc3f10a11 0x14cc2a447a180ce 0xe1402483328f47)))) (q (q (q (w 0x1e9e29985468f4b 0x5841bb83f908dd 0xbec25343f982ce 0x1eae1d5833e8f53) (w 0xeb41e480db0019 0xf5239ac7350876 0x165430587ad889a 0x1ec627482508f5f)) (q (w 0x137c19b85f10c69 0x18d631e857e8be3 0x135a3d9c0050b7e 0x1ed625084a70416) (w 0x16e215cc2b903e1 0xab415c45b98c8a 0x1431a85f28573 0x1cac2a44635866e))) (q (q (w 0x1ede18287b48e57 0x18023dcc63d0be5 0x10ac1ff47af8f5e 0x1334250442b825e) (w 0xabc15e81f08f77 0x16262c58588855f 0x1422122c2450151 0x11d42ba458b848e)) (q (w 0x1efe03083328f7b 0x11ec2a482df0e35 0x163c311864f0cc2 0xf54305860f0b2a) (w 0x1f062068533073e 0xef23e1c5330a89 0x14ba3e2c40f018a 0x1d5417147c78a3e)))))) (q (q (q (q (q (w 0x143429747c988f6 0x9443a282e28f97 0x1cae395847a8e8b 0x1baa2d4c5930b51) (w 0x1a4a3e6c7c70a1e 0x1d6c32a47cf8176 0x152427283bc8fa3 0x163c2c886550c0e)) (q (w 0x122c8c5c90b96 0xef22e4c5810afe 0x1954274858f0c0a 0x18162c8854904a2) (w 0x1b52303c50d0941 0x1ebc1de465584e6 0xc5c32a47af873e 0x181414c83090f5e))) (q (q (w 0xef232ac40d0a66 0xbb23e9c25309d2 0x195210cc21d0432 0x1f3410ec6890182) (w 0x1f5609681648cab 0x193c1dd84990a89 0x1eb430585950c02 0xc5c29986cb073e)) (q (w 0xc24288850d0d9a 0x14408e4499881a 0x113422a86ac8a23 0x195424c852e8d9b) (w 0x181224cc51f0f9a 0x18ea32ac0c10532 0xd2c2a247cd8b86 0x1f66096814a8faf)))) (q (q (q (w 0x7a22c9c5930b99 0xbbc25345cd8f66 0x164412847b38362 0xa64060859189ce) (w 0x16fc0f446558caa 0x1f6e2f983368b7f 0x19441dd84e50a91 0x168a301c58d0c06)) (q (w 0x94a3eec5c70ca6 0x3043e747df8182 0x1f8626784a28f9f 0x1a523f1c2ef077d) (w 0x123f2c18b0302 0x158a3f3c57b0af2 0x1eb41b386110cc6 0x112c3ef847f09ce))) (q (q (w 0x17cc17a8337036e 0x15fc2bd85810bca 0x13c07680050af2 0x47c08c83bf0096) (w 0x16842e286010c46 0x102c0c580c1073e 0xe7c3d646118806 0x1fa6207847a8cc7)) (q (w 0x1fae20680c10f5d 0xf6a3e0c44d0f81 0x173c31947ed81d2 0x85c1b384df054e) (w 0x1c6c2b181ff04fe 0x198423c85490a8a 0x16542c786230c9e 0x1eb405d860b0c1e))))) (q (q (q (q (w 0x14cc22687af0f82 0xe7c20684ad0612 0x1b2a05dc3090fd6 0x1c5405d821d04da) (w 0x1e8a05dc689062e 0x1b7210ec58d0ca2 0x163e05d82a78ada 0x30418487af0ded)) (q (w 0x14c1c383368b9f 0x16042cb85f30c22 0x142bc857f0af6 0x11fc07680f3002e) (w 0x188c08c811f077e 0x182c2ca85a10c02 0xc241cf844d0f5a 0x100c20580c10316))) (q (q (w 0x4bc19f45798b9e 0x15fe32285a48af7 0x169608c85818bba 0x1b3a2bcc5790ded) (w 0x163c2bc85cf84da 0x142c2978689062e 0x1f3205dc51f0176 0x159c10b84df0586)) (q (w 0x142c3e345798ac6 0x17ce05d86ea8b1f 0x184622683170ded 0x14f42a8875f067d) (w 0x1e9423f45518a12 0xf243f280ab023e 0x188c2d084390e6a 0x1b2e3d585508c67)))) (q (q (q (w 0x18ce285856d0c66 0x142c31982f70d95 0x1eb41ce85508c67 0x1bdc31985950c16) (w 0xc2412e83170626 0x142c25880450a3e 0x1a242c785f30c22 0x154618284a68963)) (q (w 0x11ea2cac14102d1 0x9cc2ba45f3889a 0x12c4377849908ea 0x139c2a440bb8176) (w 0x171c32882510933 0x192c2d5458d8b1a 0x9cc25887bc8b57 0x5a40a181668963))) (q (q (w 0xeb412485088287 0x33409580a882d3 0x18461d682490b8f 0x1d22319c4e704a1) (w 0x9e405d851f0962 0x17602e808a8177 0xe32258c09d02c5 0x137a2ffc6210bfe)) (q (w 0xd9c10b86518f9a 0x158c38d81ff0526 0x19842a2854908f2 0x1974322864f0c46) (w 0x14cc331860b0c1e 0xea41f0460b881a 0xa2414385088c1f 0xa26226860a850f))))))) (q (q (q (q (q (q (w 0xafa02ec06f00b9 0x87c04342bf850a 0x182e07483d8810f 0x1222322c23305cd) (w 0x1694173464f88ce 0x117416485668b4b 0xa9420c86048cc3 0xef43e885488cc7)) (q (w 0x23a365c5330832 0x10641de408f80fa 0x147c24984b88e6b 0xebc23083dc8f4b) (w 0x1ef61d883e28f5f 0x323e6c529021a 0x1d0c1de47e5821a 0xacc0f847438e3a))) (q (q (w 0xde427142a98552 0x136c26e87728567 0x1fbe24984b68fd7 0x10cc3f8c3950921) (w 0x152e3e8854a8fe7 0x190a3e8c3090971 0x1e762a486438f3a 0xa2a3fac7270c7d)) (q (w 0x136425a47f7825a 0x1b603683308ff3 0xf3201dc03b0971 0x162400247fb81b2) (w 0x124c29284b88b13 0x1ffe26287088ffb 0x19da400c07d02cd 0x178c2f048038466)))) (q (q (q (w 0x2016011814c8bc3 0x2221c1c07f0705 0xf2a403c039007a 0xaac0f84809885e) (w 0xc243fc42ab856a 0x202e06287348ff3 0x1b2a3a1c39f0e85 0x14cc33046cb818a)) (q (w 0xcdc3dc85e68cc3 0x13f425445e785ea 0x1cd438a47b98ab2 0x117438d47358d3e) (w 0xd660128358901b 0x1d2201ec03d010d 0x14643d440878a42 0x1f8628987e08f53))) (q (q (w 0x154202ec1a100b9 0x14743fd41a18a32 0x1ee628987b88aa3 0x1eda331c0c50cc5) (w 0x161400247b78a32 0x15f62be80048b0b 0x262002c5830009 0x16ec0f440998b32)) (q (w 0x7a62de81e88b07 0xcda2ccc5ef066d 0x17dc19b45bb8bea 0xcde2fc83368b7b) (w 0xfb22f7c61507d9 0x19742d843ed8c2e 0x17be32985ee8b63 0x2622d3c62b0b4d))))) (q (q (q (q (w 0x192c2e840998bc6 0x160e32585828ba3 0x15f22ccc64b0b31 0x19340f4457d8c9a) (w 0x16d631e85b483d3 0x122f1c63d0bd5 0x18e42dd40058c72 0x17a631085e88b77)) (q (w 0x16122f5c6210c39 0x18842de45858c42 0x16b62eb85ac8b7b 0xeb42ebc2fd0019) (w 0x10bc1e583c90beb 0xa6435145f78a2a 0x8fc2e645f9852e 0x9440da85cd8482))) (q (q (w 0xbec199461584aa 0x41407d800c8c2f 0x187629384b881f7 0x8342ad462183a6) (w 0xd5c27f862b89aa 0x14541e583c90c73 0xb8a31ec42f0e6e 0x192e164852d0f1e)) (q (w 0x193606480d70019 0x1a4a329c4bf0e1d 0x156232ec299053e 0x74c25b462b8c56) (w 0xe8c1d086348d47 0x1d3c3cc82508f1f 0x8143bd47998f06 0x18123bdc55d0ab6)))) (q (q (q (w 0x8dc0f845918b22 0x111c3c9423b8476 0x1e4e27f83e28c0b 0x11ea3fdc0b7023d) (w 0xebc21544498892 0x1672215c53d08d6 0x11ea002c0f7000a 0x203e201859d888e)) (q (w 0x462224c4030891 0xef2408c0b101d6 0x188c3a7873b0e42 0x1672409c47b0c4a) (w 0xc54195459d880e 0x205e21c875e902b 0x11b440cc46b067d 0x207605685849037))) (q (q (w 0x207e03780610121 0x472410c2cb0acd 0x19a2411c04b01de 0xf7a412c1a50326) (w 0x1ca43e1482788da 0x1f9608987e49053 0x20ae10982150ac9 0x20b610982150ad1)) (q (w 0xe361c685990bf5 0x17ee292831707b9 0x20be02780bf023d 0x156a418c5a90c91) (w 0x14ec2b348338a02 0xc5c25a48358586 0xb0414682e2906f 0xd9c2b148398ab6)))))) (q (q (q (q (q (w 0xb8a41dc45108fe 0xac006483d8586 0x21060ec8264907f 0x462421c3a90ead) (w 0xb042b348458b4e 0x21262288566908f 0x1c7a162c2c505c9 0x20f238fc343068e)) (q (w 0x8bc2e042918522 0x1314379483d8456 0x14a43f283e09097 0xc6408983e2909b) (w 0x1784171484f8a52 0x1d2e3a582e290a3 0x47a429c8350ee5 0x14fc2af48558b02))) (q (q (w 0x17ee1d485fa90af 0x1c4a42cc4d90ac5 0x2154172485b8ffe 0x204441785c890ab) (w 0x14cc39548239046 0x114422385bc8e57 0x114422387da90bb 0x1d563aa847a888f)) (q (w 0x120242fc40d08f5 0x140c25c43898712 0xc4419f486187ce 0x2196067800c90c7) (w 0xf7a433c4c10e1d 0x11b41ee4869862e 0x84194486b8622 0xc1c194486d8662)))) (q (q (q (w 0x21c6136885a90df 0x1dae16484550ed5 0x11ec3a8c7510779 0x21d61f8854090e7) (w 0x44e18c811307bd 0xb1243bc37309c5 0x17a431842c5845a 0x79243cc4cb05ea)) (q (w 0xa642a3487b8092 0x21fe31784ca90fb 0x1fa20e3c2fb038d 0xe3c24747e9830a) (w 0xddc18f488188d2 0x220e22183d4863f 0xea442c42f0791 0x1c9c1eb403b8072))) (q (q (w 0x772443c47b0c46 0x77602282210966 0x71a259c0590019 0x179417a41c785fa) (w 0x2ec25b48898fce 0x113c23f40bb896a 0x124c303488b82f6 0x42c087800c911b)) (q (w 0x71e0e383c8911f 0xf1a448c1db0f49 0x8c04448938752 0x225e17d83c6912b) (w 0x221a44cc42f0ab9 0x221e2028445074a 0xfae1f483eb0779 0x14223fac7f50a59))))) (q (q (q (q (w 0x172a44dc50d0926 0xa41e54845908a 0x227e287889d878e 0x22860c080b90231) (w 0x9423f4c44d0fd1 0x8940b348a38f0a 0x229e31f852c914b 0x22a606d82fd0791)) (q (w 0x20da455c39b0911 0x190241bc4930a4a 0xbec1e6421d843a 0x22be323852c915b) (w 0xf8a458c7f507b1 0x82c0e248b38a4a 0x1d5e2928756916b 0x14b245bc2b70ab5))) (q (q (w 0xc5c197421d843a 0x21be436886e9173 0x202245dc4930f51 0x6c09148098a2a) (w 0x14ba00dc0d1029a 0xddc1f148bd8a42 0x14841f048bf87c2 0x1e860cb87a09183)) (q (w 0x230e285856b0a5d 0x23161e583550799 0x1f2a463c3170f01 0x10c1f048c98a3e) (w 0x142c45e48cb87ba 0x14841d488ca917b 0x233e1be84e2919b 0x205a456c5191159)))) (q (q (q (w 0x23461d488178a2a 0x11ea3c0c3190f01 0xc6c19748d382ee 0x235e1ca848891ab) (w 0x474457c5a7115d 0x236e0ba82e291b3 0x36446ec2fb0791 0x1d4e3a982e681b3)) (q (w 0x22b246fc20f09ad 0x124c25348e1875a 0x2396234848891c7 0x15623cbc4610f2d) (w 0x14cc33148e789fe 0x23a61d887568cc7 0xca23a3c7470ad1 0x6c425248eb85f6))) (q (q (w 0x23be0c282e291db 0xf7c02c83710655 0xbec44948f1820e 0x23d61d783e091e7) (w 0x140c25388b50941 0x32447044f189e2 0x23862948264916b 0xf1a47bc06b0665)) (q (w 0x94247cc42f0a2a 0x8240e248fb847a 0x23fe10d84e291fb 0xc1a458c39f1161) (w 0x210a014c029078a 0x149c2c543078a4a 0x162e01581c4878b 0xe0a421c4930c41)))))))) (q (q (q (q (q (q (q (w 0xabc42b43838722 0x31c2c4485783e2 0x10343014901816a 0x12c604d84b08c07) (w 0x1e5e21183af0f2d 0x240e1c78395067d 0x30434f843d0dd5 0x173412849058172)) (q (w 0x23ce28c88f28b9b 0x792483c2a30a91 0x6ee02f81bb0472 0x15323afc42d0ebd) (w 0x1e0c151824f03fa 0xd8c18749098e52 0xf5c3a087209217 0x1d0622e82c90fea))) (q (q (w 0x1fd6028823310a9 0x20c62968831023d 0x1d0242ac8af0231 0x7643f7474181e2) (w 0x1ff618b87fc8fdf 0x47a1e0c3c107ad 0x7043f0490d80a2 0x24461d488ac921f)) (q (w 0x244e299844d0ac5 0x47a39cc40d0e71 0x62423d491582fa 0x246608b83da922f) (w 0x246e28c82fb079d 0xcca305c3090c15 0x83c26a491d86a6 0x148c297491f86ba)))) (q (q (q (w 0x13fc1e749218a16 0x249616482e29247 0x11ea493c345083d 0x1eb2494c44d0316) (w 0x24ae41d836309ca 0x1fda3f7c5270fdd 0x3f4474492d848e 0x23a61d4880881fb)) (q (w 0xa246fc35d11bd 0x143c3bc402986aa 0x23061d488c086ab 0x225a05dc51f0175) (w 0x147c44d48978a32 0x5e60bc82c49137 0x1fd2162c17b0ed5 0xa94365476b830e))) (q (q (w 0x38c00480e68d97 0x39e20b871e81c7 0x1c1e26184c50e0d 0xcda38fc09b0f79) (w 0x20723dec4030816 0xf4415d40b7816e 0x37628a843d01ba 0x95215dc91f0299)) (q (w 0xe6c24847858f0a 0x46427d871c8feb 0x207607683d689f7 0x37e1e580df10c9) (w 0x1eba3cec79d0a59 0x158a3d7c525062e 0xf0229cc53908ae 0xc3a1e0c0f108ba))))) (q (q (q (q (w 0x8fc39248658bda 0xe641c9833e8e4b 0x13bc28183ce8727 0x11fc1a2847a8733) (w 0x236e16488da923f 0x1d12497c4db0e1d 0xb2422a879502f6 0x24ce2dd861a9263)) (q (w 0x54c0aa80330b11 0x2ce06181390166 0x4a40a9803302a9 0x2cc49380b51202) (w 0xcdc2cc85ad0c32 0x11ec23f891f06ce 0x177c31485d90b62 0x1c6c2b4817b05c6))) (q (q (w 0x11542b3853b0c0a 0x1dca019c9310592 0x1a8a059c38d0462 0x98c25d40b58926) (w 0x1992061c307062e 0xb24019812990a2 0x1f9c2cb403382f6 0x100c439405380a6)) (q (w 0x4341f04139888a 0x94a0a9c3b10a52 0xd441954155836e 0xbdc462889d003a) (w 0x165e05c86968463 0x16b6107820d0299 0x16662cc86190835 0x13ea07ac57d01e9)))) (q (q (q (w 0x18660ba85b181e2 0x111622584450fb5 0x112e17e80d70791 0xbf41e4801d0655) (w 0x117407883d68d47 0x164c3a787d290a3 0x2d23e9c6490c82 0x178c18748c58a4e)) (q (w 0x5cc08e49318fb6 0x24de2d4811a926b 0x1fb2432c58910c9 0x12f43f6c2650612) (w 0x162c25049398a4e 0xea444e458b8946 0x124249dc42f0a2a 0xa542e1493d8ae6))) (q (q (w 0x103432a493f851e 0xb0407482649283 0x25160c582e49287 0x1da22dac5b50b7d) (w 0x6c412a49478452 0x1d563aa82e69293 0x183a4a5c1b7049d 0x93a4a6c5290222)) (q (w 0x136c2b1494f847e 0x160c31744db88a2 0x18be2c2883c8b07 0xeb4124810b0b8d) (w 0x1de628a87788b8f 0x254607680f30b11 0x14de29b82930a8d 0x12324a9c2ef0f21)))))) (q (q (q (q (q (w 0xb0c2e0448d8736 0xd9c3b94955858e 0xe26208838892af 0x256602580f30235) (w 0x1d624adc58512a9 0x116c1ea895d86d6 0x16ec30d841c92bf 0x186e1b4895c8b77)) (q (w 0x1e724aec90b07a9 0x151a4b0c4090a6a 0x25443de44c98992 0x259600b888892c7) (w 0x46c1b480170bcd 0x5c08f496787b2 0x1c741f5896692d3 0xe7c1de83bf0692))) (q (q (w 0x259e10b82ce87d7 0x13d43bd821904c9 0x144c2b7855b05da 0xa7614e84c88433) (w 0x12e2264c36b1261 0xa5412a496b83b6 0x14ec410496d8366 0x86428988329043)) (q (w 0x20ce03d80468433 0x9fe29d827f0acd 0x253a29dc36308fd 0xd24444494f8526) (w 0x1a3a4b7c3bd077e 0x8c47e49718332 0x952254c4a912e7 0x16da150c1b30542)))) (q (q (q (w 0x12824bac2f50bd2 0x133c0e2497789fa 0x3d604980f492f3 0x64e36e81930d3d) (w 0x93a2a6c2990a99 0xa542e0497b89ce 0x25ec2a4497d851e 0x1a2406086ce8a93)) (q (w 0x19ec062867e92f7 0x25c434d467b8f9e 0x9d4361467f8f16 0x25c614a87728f17) (w 0x323bfc77f0d21 0x8d4044497f80c6 0x5240a68159055e 0x1f4044498180de))) (q (q (w 0xb6c16c81f08113 0x3d606380f485b3 0x2060e78081008d 0x17ba0e7c2070ab9) (w 0x644b745ef8a6a 0xb4c16881f09307 0x24410481c8930b 0x2d24c3c1e5103e)) (q (w 0x2d629388430566 0x261a4c4c469067d 0x7c24c3c0690736 0xb823eac2d90faa) (w 0xb6c452482b9056 0x229631084b70566 0x7ee12881fb0371 0x202c20c82a50a95))))) (q (q (q (q (w 0x262e15984b68a97 0x1d422ddc3490b75 0x1d461cf87e9081e 0x11123f4c4cf03e1) (w 0x24dc30944458b92 0x108c219833e926f 0x20ae163882a931b 0x25ea4c7c951066d)) (q (w 0x1e241f549918f16 0x17142e587270b4e 0x265600c87989327 0x132a3a8c0c50ea1) (w 0x257423c45838b06 0xb6e16d826492bb 0x220a4cbc1d3016a 0x5d408c48838612))) (q (q (w 0xc3418586349333 0x25bc00c83be8617 0x18d63c1874f04a6 0x94412982950371) (w 0x267611a81f09337 0xef22dac5b50371 0x265a2ddc3bf0b76 0xbcc4b149978a4e)) (q (w 0x267e1cf83bf077a 0x18624d0c38102cd 0x260c12a461988ba 0x260e3c1874f0f32) (w 0x15624d1c2e70bb6 0x144c26682f912ee 0x269600a825492ef 0x2ea4ccc0f11331)))) (q (q (q (w 0x62428849a790b2 0x3c40bb84fa8a23 0x26ae0c4890c9353 0x95249bc9370e39) (w 0x5b427d49ad851a 0x26a24d7c0f108ba 0xa8430a49a9889e 0xa042d581269363)) (q (w 0x90404c85e504a2 0x1d3c1df896f05ea 0x184c306804f0096 0x24dc4c9840b0806) (w 0x11341cf874307ae 0x95204cc0c11352 0x15b429741278b26 0x9e434042818a16))) (q (q (w 0x1d0e3fb81f08b57 0x1b724c9c49b077d 0x532140c5230502 0x129c25080230aa6) (w 0xfe611283f88a47 0x144c17f80d10a45 0x12844bc84a681a3 0x70c25345238a26)) (q (w 0x24042f6497985fe 0x24061cf83bd12ba 0x1bf24aec2710d11 0x1ffc36149a9898a) (w 0x86e10d87ee9367 0x12e425a82631341 0x26de4c584b8936b 0x1e2140c2810e25))))))) (q (q (q (q (q (q (w 0x1f441ea40798476 0x9940ec87428fa3 0xfe425c47438a4e 0x91c12e84ab03e2) (w 0x26e6120896e87f3 0x7842c9874f0fbe 0x184c306804f0096 0x13141cf871d126e)) (q (w 0x13242b1460d8182 0x139c3d682f10806 0x1c9c39d896f077a 0x190431f874f0c6a) (w 0xbc61cf852d0f22 0xc4c23489a10969 0x8642198423067e 0x1ad4249819f05aa))) (q (q (w 0x131438785270e12 0x3c417887010986 0x183407480f301da 0x132626184c50182) (w 0x1324309c2670d9d 0xcfc18989b48993 0x86c3bd84330846 0x124c0cf82d505da)) (q (w 0x149c38486b50a26 0x1c3c22e844d0e02 0x132422184c3098a 0x132615b869e8437) (w 0x714384851311c5 0xefc4b782ef001e 0x3b44d885cb0f12 0xe7c306870f01e6)))) (q (q (q (w 0x130c10884c503be 0x155c24549a18d9e 0x144c249819f0b16 0x1c3c38486b50e02) (w 0xac43e789af056a 0x110c22684c9056e 0xaac3e784c91342 0xa3415a82b70562)) (q (w 0x77c26284c30436 0x132613786c28437 0x16a44b4421b8436 0x14b43c886491112) (w 0x222607980ed0aaf 0x86e4ae821b0501 0xbc23eec7dd04a9 0x16a4306895901da))) (q (q (w 0x1c044bd8649089a 0x131426186cf0a5a 0x257413786c3022a 0x99c10d856f0502) (w 0xa0617c87ba8437 0x1d0a10dc21b0db9 0x14ec4cf42f185b2 0x1c9c3c486290f5a)) (q (w 0x95427d85c50b96 0x11341cf81b70182 0x18c259453b8316 0x1d0e49681f08c1b) (w 0x1eee060818b10e5 0x128a496c7650f29 0x23f2100c58b0402 0x1a2200dc14d0036))))) (q (q (q (q (w 0xe4404548fd84f2 0x210616c88408723 0x16a43a7882f12dd 0x269a4d0c6650cbe) (w 0x1c224d3c4fd0a62 0x1b0c2c7886790ce 0x3c1b089628b1f 0x27409780e5067e)) (q (w 0x13542d6820f0296 0x134c2008115076e 0x1d3c1b0899e813b 0x269c05d865f09c6) (w 0x7ac04e855f09fa 0x1c24200844d0a16 0xb6428283f8813b 0x153c0ec885681cb))) (q (q (w 0xb6407282f104ca 0x15ac28583d3013a 0x27628f80e90802 0x18b43b9838708fd) (w 0x26ac3b585a9058e 0xa3c04e81910cee 0x1ad429d828d052a 0x4e427d86190e12)) (q (w 0x11343dd840b0316 0x23f4433839f0436 0x1a7a04ec56b0e02 0x274380821b0ea2) (w 0x25ea04ec58f0ad6 0x1b0c04e82f184f2 0xfe629f87e8813b 0x169407980ed1345)))) (q (q (q (w 0xb643a144d3873e 0x255229dc55f099e 0x158c2b3892f0b7a 0x14c40c589a1134e) (w 0x163e417895a8a9f 0x1696079804b126d 0x18d431684e71075 0x161441785a30b52)) (q (w 0x14ec108885312fa 0x142c14682950a9e 0x26843dd840b0802 0xb8a108c4970316) (w 0x8bc2ed85a30b1e 0x3b410884d31306 0x169404c81390d6a 0x9e4344818b0c32))) (q (q (w 0x1a7c2268497073e 0x1c04361821b0ea2 0x27449082f10ad6 0x276025811c8133) (w 0x263424587f30e5d 0x26436741399102 0x8461a9862a8133 0xabc2ad83f90ab9)) (q (w 0x846108855885e3 0x1f8216dc1d905b5 0xbc20e7c4cf039e 0xaf42c543f9886e) (w 0x1c41af44d38aaa 0x133417c843f072e 0x6ce0d9824e887f 0x73c17880e51081)))))) (q (q (q (q (q (w 0x39629384930a26 0xd620e7c92d0e89 0x48c00d80670fc2 0x149c16d401b829a) (w 0x29c1fd83b4849f 0x29e12383c50516 0x218216dc51b12f1 0x30407a43598a4a)) (q (w 0xbc628982f081eb 0x37a1e2c51307f1 0x69c4c340df8a3a 0xfee018896487f3) (w 0x1f1a29dc1911301 0x2622a7c50b0ad6 0x115c2dd409984da 0x1c4c13b80988aab))) (q (q (w 0x74c29388a48133 0x13d428082648b1f 0x12ec1ba84e28b4b 0x75402380810662) (w 0x16419840818636 0x7c429f80a683ab 0x93c48782b905b2 0xae612185170926)) (q (w 0x145e16c88010fa9 0xb8a2ddc17f0231 0xe419641cf839e 0xcb603f83908073) (w 0x1a721c8c4c50d61 0x130c3614619898a 0xb6c44782b88cbf 0x1d0438786b50926)))) (q (q (q (w 0x9f44d986890cbe 0xb7429583b707a6 0x18ca15cc0990436 0x158c2b480f505be) (w 0xd8c1b5888b08fe 0x18a439d86490b26 0xf5c3d680350c8e 0x14b431f8727089a)) (q (w 0x100c498436b873e 0xf5c01a89010816 0x11343d6836b073e 0x1c9c320874f073e) (w 0x14b432386290c7e 0x1e443d9825486d7 0x19242c980c5052e 0x110c3e846338a5a))) (q (q (w 0xe7c1e2848b03b2 0xf1621b85270926 0x3ec3c880ab0035 0x10dc068852305de) (w 0x18cc34f81a3078a 0xdac38085130926 0x14b431f87270d9e 0x1c3c10d82b904d6)) (q (w 0x134c04c89b30cbe 0x18cc34f81a3078a 0x18fc393836b0e02 0x86c13586cf0a5a) (w 0x1c3c24985130572 0x6e04c89b30cbe 0x32068c38f11c9 0xb042b442b98636))))) (q (q (q (q (w 0x12ec28284d904ca 0xf5c18480e90972 0x149c393873b0f5a 0xf16453836b889a) (w 0x134e34284bf0d0d 0x74c04c839f0789 0x61c42a43c58036 0x1a16134801a8c67)) (q (w 0x11fc1fd8363133d 0x1c9c314811f0f5a 0x3b420585a90e9e 0x1924320863f0c8e) (w 0x14b43c884fb10e6 0x13ee226839f0316 0x1b3a397c4bf0d39 0x1d16060874384d2))) (q (q (w 0x1a2400d821b09f6 0x194c38444fb8132 0x13f4277855a8ea3 0x107422b87948ed7) (w 0x2544132861f0582 0x219220ec23d01d2 0x22c401887b388b6 0xa5c20e811b07ae)) (q (w 0xbcc3ef82550482 0x1c9c39d87090936 0x192431f85a90b26 0x13ec25685430a5a) (w 0x6c3a881d30a4e 0x1d9c1df83bd0692 0x2641cf821b0d12 0x1a22179c01b0e86)))) (q (q (q (w 0xbce00d82f30e8a 0xbcc20ec2750035 0x13ee11180b485e7 0x1a1c1f5818b1111) (w 0x18fc39386490b52 0x19043a783bd0692 0x1a1e3c8839f0a5a 0x1a242f3818b12d1)) (q (w 0xf1420186870e32 0x19242d482f3092e 0xef41a4863f0e4e 0xe7c29686410e9e) (w 0x1c0404c821b0f22 0xb044a343c592f6 0xf1620e83c48d0f 0xb7c3ca845b0aa9))) (q (q (w 0x18d42ab898302fe 0x150c1f580f301da 0x16a423a82f3092e 0x18fc39d87270c92) (w 0x19043a783bd0692 0x86c3c8839f0a5a 0x9d4344421b8132 0x1b3c1e2801b0436)) (q (w 0x1a1400d81df1322 0x46210dc6eb0037 0x196c4a242f38e5a 0x3b44228252878b) (w 0x20ec2bc43eb8482 0x18b44b6825309ce 0x16842d487830e76 0xf1220ec1b70b46))))))))) (q (q (q (q (q (q (q (q (w 0xa3c14a883d12aa 0x20f43b143c5836e 0x73c12a82c30f06 0x25640278585078a) (w 0xfac226841d023e 0xbca1e2c18b036e 0x1c22179c3a701da 0x4621e2c4ad078a)) (q (w 0xfae07980310e46 0x1b0a20ec0f307ad 0x1d221e2c6cf078a 0x1c4c37587010ad6) (w 0x1a241e2801b0a4e 0x154c01381c6878b 0x14bc30385230416 0x6c37582fb0f52))) (q (q (w 0x6c2cf851f0926 0x9c44243c5878a 0x124c17d87a90a46 0xf161e2871288b7) (w 0xae2153c2a70a5d 0xeac25c8169113e 0x21dc19f81d90a7a 0x14be28f8373072e)) (q (w 0x155606683ad0ed9 0xa9a2abc0571065 0xf1400d859f0a3e 0x9c40242a78e26) (w 0x10f417d87a90a46 0x9c1e443c58926 0x1dea2bcc3050342 0xaaa303c2ed046e)))) (q (q (q (w 0x66c30382e9011e 0xb5437586770a2a 0x196e0788854811f 0x9f2342c3a50f59) (w 0x1c8e15387198a56 0x1bac396c3c51365 0x1d1615b88250036 0xcdc3b1c92b08fd)) (q (w 0x101c2098589089a 0x3b42f987450d3e 0x256408f8119009e 0x1c9c39d86291356) (w 0x192431f86470b52 0x1c8c361865b0a5a 0xc6c2ab465b854e 0x5ac396455783b6))) (q (q (w 0x1d1611e82648e5b 0x1c6415b872d0435 0x59238cc2a70cb6 0x60434f472d8886) (w 0x1d1232dc65b0e32 0xaac128898503b2 0x1c66293828d056a 0x1b9a32dc65b0d11)) (q (w 0x1ecc1ec4745898a 0x1e5627482410e62 0x1ece03780db0299 0x1fe234807f02cd) (w 0xb5403f898d011d 0x19c4355839b035a 0x12402880e901e2 0x6c35e811f0232))))) (q (q (q (q (w 0x13344d9408f8ade 0x118c19f87190aba 0x15bc03f898d091a 0x864373407f85aa) (w 0x1a5c21b82b7098a 0xb5403f867102fa 0x1b2407480f10d56 0x5ac2b7801b0d7a)) (q (w 0x1e540f0825280ff 0x23c03f811b009e 0x1b2435e86e512b2 0x1c9c32485930b52) (w 0x6c256852d0c7e 0x1dec0ec85a480ff 0x1c02047c2ed0ab6 0x1c64047417d8cb6))) (q (q (w 0x22642678390811f 0xb4c16882ab03e2 0x3a4078808f05aa 0x7862b7842f0a2a) (w 0x6dc3fa845b0ce9 0x144027879504a6 0x10bc25681e10236 0x1a9a0f0c9590ade)) (q (w 0x4e62b780f10272 0x46c02887f50cd9 0x15bc21781e10272 0x23c16a86a48273) (w 0x22720f0c0e901e2 0x10bc28a855b09fe 0xc443242198ade 0x90439883d906d2)))) (q (q (q (w 0xaae146825109d2 0x23c447800f0432 0x15bc0f084ad05aa 0x181a047c515085e) (w 0xf5c15b87210582 0x5b422e866b0d22 0x46c04786a502e6 0x4e435c81e10232)) (q (w 0x1c9c32485930b52 0x1454296863f0e76 0x19a2047c56f085e 0x46407886a500a2) (w 0x5ac0cf81ad023e 0x196c03f817d011e 0xa9c29686490b52 0x1c4a03fc6890e46))) (q (q (w 0x792047c07f04ee 0x93c159413991fe 0x1dac28084b70c42 0x5b60e985270ab6) (w 0x12da0bec2c9039d 0x94491419f90ee 0x36c15d814d0abe 0x25c2012c42f032a)) (q (w 0x1c84128883b058e 0x247c27484e5074a 0x164c226836b106a 0x18a431f873b0c92) (w 0x1b4c0c5852d0c8e 0x6c36481ad8dca 0x10f4494869a839f 0x250c17141e18802)))))) (q (q (q (q (q (w 0x21ea10cc17f0b76 0xa9e173811f0452 0x3a408c82df0ac9 0x136415982230b4a) (w 0x1dac29884b70c42 0x74c29381e10ab6 0x18fc39d86490b52 0x73c14b86470c52)) (q (w 0x5b20f0c52d03a6 0x10f43b586210c16 0xa9c0c5869b0d5e 0x8f427481b10432) (w 0x149c0f0825104aa 0x164c2f081d3039e 0x16a44cc863f0e4e 0x223a0e7c52d0c92))) (q (q (w 0x8d412781e500be 0x1a6c3578673055e 0x864153818b030e 0x94412a823d0362) (w 0x164c4cc81cf051a 0x14b432485e10b52 0x1b7436781d30a4e 0x73e4a482a680bf)) (q (w 0x78614b88fb0431 0x68624981bf0341 0x17c10cc52b0aed 0x1fb202fc07f011e) (w 0xb0426c84bb0956 0xdac27287210ac6 0x1cec3938527089a 0x14540d68770854f)))) (q (q (q (w 0x74c047801b00be 0x10dc34b405f80fe 0x13f42c741ad885e 0x82c0a5855f02ba) (w 0x8a40f281c90412 0x265c160802505ca 0x6540e9852704ca 0x6c41bc813882bb)) (q (w 0x141425582530c42 0x1a7a09cc1d3047a 0x4e40d686eb02ba 0x73c14686b50092) (w 0x6c08c811f01d2 0x17842d481e11332 0x74c29686490b26 0x13f40cf415d8a4e))) (q (q (w 0x82c104855f0122 0x8e40e9852703ca 0x93c33b82d900d2 0x6b40e9852704ca) (w 0x164c2f085a903c2 0x149c0e9852d0c92 0x19400640698036 0x92409c803b0123)) (q (w 0x1a7a09cc5270a0a 0x7841278069055e 0x149c0e985e10b52 0x14b432485930272) (w 0x794096899c80d3 0x14ec03780270296 0x1a5c338800d0376 0xe4c1ae808a804f))))) (q (q (q (q (w 0x157c099815909aa 0x792099c53f0516 0x7c411a807d112a 0x9433381bb0266) (w 0x43c0e9800d0342 0x6b40e980270216 0xaac130810b021e 0x46c024800d001e)) (q (w 0x1a4074810f0216 0x18fc39384ad0036 0x74c2f085a903c2 0x19242c981390a4e) (w 0x13ec46240258a5a 0x16a44cc86b4804f 0x61c012852d0c92 0x1b74367815d02d6))) (q (q (w 0x9602f807f011e 0x3a431983f90ce1 0x1a5c47f82b3049e 0x164c4cc81e10d56) (w 0xde432485e10b52 0x12dc31086d30a5a 0x13cc28a85130ee2 0x6c02f802509de)) (q (w 0x1fc0e98527011e 0x202012c07f04de 0x1a2202fc10f00b6 0x74c1534025804a) (w 0x1fe11f825080d3 0x1a629680690c7d 0x13fc1d688b701c1 0x15bc21788970792)))) (q (q (q (w 0x262c3d2408185f6 0x9540fa82e6811f 0x14543e34133852a 0x237431e41398ada) (w 0x52e01280ab085e 0x1db41e486390e6d 0x3920acc43d0a2a 0x223c112816d0b2a)) (q (w 0x68446280b5004e 0x1a6c357843d02b2 0xf4c221845d0296 0x145401280b90156) (w 0x14c442c8938804f 0x1cec42384fd0a02 0x1d7205ac5310e4e 0x210c462830909b2))) (q (q (w 0xe641ce87d081cb 0x15643158357079e 0x2d40728515087a 0x14b431f87270e76) (w 0x1c0c34d852703a6 0x9405c80ab0296 0xc0419f4027804e 0x86c013827c816b)) (q (w 0x9c0348712804f 0x17c2fb402784fa 0x2ac34a87410d1e 0x140c310405f8172) (w 0x3962fb876d0636 0x9c2bb80ab00be 0x394350405f804a 0x9405c80ab00be))))))) (q (q (q (q (q (q (w 0x1bac13e80270aee 0x1a1449340278036 0x17e2f6861f1216 0x1db2072c9551289) (w 0x52e21e855b09fe 0x52a0acc0b90d3d 0x14540558159056e 0x6c3758025004e)) (q (w 0x52c2b787008297 0xe743b64027804e 0x11fa0a5c44d07ae 0x45c4a885f300be) (w 0x6c2a1814b01e6 0x2f405c80ab095a 0x191c314863f0e4e 0x1bac0ac844d0a5a))) (q (q (w 0x1c4c012801b004e 0x3cc04e40278d9e 0x27613b802680bf 0x52e2aa85d70791) (w 0x1c042b588c90c79 0x56601380250156 0x2ac34f89050295 0x52e15381db0172)) (q (w 0xccc1e5831b0be9 0x10041c2815d8662 0x47423d847f0092 0x188c2d080ab0316) (w 0x14bc01d815c82db 0x140c17e80bb001a 0x19bc1e583c90aaa 0x1a5435d843d0a22)))) (q (q (q (w 0x147c28580ab02da 0x52c2d0844d0172 0xeb401d800c82db 0xf2c1e480210a06) (w 0x10041c2851f02ba 0x5b408b847b08fe 0x142c055814b0c46 0x2740138025089a)) (q (w 0x86c013813902b2 0x9616b86068043 0xb9c17182c31079 0x8601086ce804f) (w 0xee22b83a507ad 0x19da04ec0210d11 0x5bc0c186b50aae 0x76c13282c105c6))) (q (q (w 0x94411e800d020a 0x14b432485e10b26 0x1a7c38982970a4e 0x2ac06480d701aa) (w 0xe0419f4139813a 0xbdc0ed84bd008e 0x149c00680590636 0xeac1d68503110a)) (q (w 0x52e217844b1012 0x52c082844b0019 0x27440483ad085e 0x1b72082c7010272) (w 0x1b3c082809d04e2 0x4e603d808a820b 0x52e1a78373067d 0x86c04e82790209))))) (q (q (q (q (w 0x109c1d583c6820b 0x1cc412841598a2a 0x168c2d087830e4e 0xcfa0aec0b90232) (w 0x1f7408f416d899a 0x6b627f83c6833f 0x3820ddc38f090d 0x6ec3d541c98136)) (q (w 0x239c47c41e1912e 0x10bc28a80b502da 0x5b611582e4816b 0xf2c09183ad0965) (w 0xe34026858883eb 0x47c17983eb066e 0x11fc48f859d0172 0x112c0fa404d889a))) (q (q (w 0x3fc07c800c83eb 0x5b207cc44b03ea 0x2ac48d40ff858e 0x9c4026868882db) (w 0x19242d482b70d3e 0x18a4226847f1256 0x18fc393873b0c8e 0x13615886cf0a5a)) (q (w 0xadc34f818112b9 0x156a026c6dd009a 0x18a423d8401035a 0xbec28a852d0c8e) (w 0x26cc02681ad889a 0x10f401282f083eb 0x62435a869f0cee 0x9c434481770302)))) (q (q (q (w 0x1344d9816b0a2a 0x17fa012c6dd03ea 0x11fc48f89551256 0x1c9c39d862905c6) (w 0x191c11782330bc2 0x14b43a986490c7e 0x136361828d089a 0x17404580550019)) (q (w 0x4bc0a2846f06e2 0x145c16c861102c2 0xaf4178807d0202 0x1ad434f8677087a) (w 0x5ec0c2818d0d12 0xf4c026816b0316 0xf12026c0251366 0x5ac0c2869f01ba))) (q (q (w 0x13432f870f035a 0x9638089b3004a 0x1fea026c933083d 0x1c9c3b14055809e) (w 0x8bc173405d8e76 0x112c291407d8536 0x272045c2fb01b2 0x154c04580d984ce)) (q (w 0x197c38784930942 0x9435d82fb0a2a 0x137a06ec9b308ea 0x24c20c6c563042e) (w 0x6b61ea83d7006a 0x124c25085530115 0x36428a870f05f6 0x37426186dd0e1e)))))) (q (q (q (q (q (w 0x22e4d98475004a 0x92023c1db008d 0x22c16e84750432 0x22e17d88f6804b) (w 0x162206cc5030501 0x24206ec0bd015e 0xae4197405b80b6 0x68403588b505f6)) (q (w 0x14e425787ac8123 0x36440b41a1874a 0x564197836f067e 0xbec28a806b0116) (w 0xf2a035c7510d12 0x26b2045c3ad019e 0x14541cc855f0156 0x9bc01240d989fa))) (q (q (w 0x6e43f385b283eb 0x4cc12a824101e6 0xa5c05c82510232 0x19242c985a90bc2) (w 0x36c1cc41b98a5a 0x1ea40dc869f087a 0x194c0ef800f037e 0x1d4417d82690d9e)) (q (w 0x1ac0fa86dd0316 0x269408f41bf804a 0x16a414b80b90372 0x6e629686490b26) (w 0x8f4283816d04a5 0x13fc41c826482db 0x1b342b3421989f2 0x156c2d282c105b2)))) (q (q (q (w 0x73c129828d09ce 0xf4c10c891b0156 0x5b60b6818b0a2a 0x341eb810f0d99) (w 0x2ac48d839d075a 0x7920e7c0e90232 0x1240e882650d0e 0x46408f800d01d2)) (q (w 0x127c1cc80ab019a 0x19242d484f70a0a 0x7340b640cd8a5a 0x11d4295857705e2) (w 0x19242c985a90bc2 0x133c296863f0e76 0x10f406687a90362 0x77c32981b90d3e))) (q (q (w 0x7d436e818b037e 0x1ac17d82690d9e 0x16a40e780250ea2 0x14b431f87270c92) (w 0x6e434f843d037e 0x1b3c0fa86dd0316 0xf4c035875104d2 0x33601281df0ca6)) (q (w 0x128425281b101b1 0x6e434f843d019a 0x164c0fa86dd0316 0x9a4367852d0c92) (w 0x1d44329806b05f6 0x1ae01281df0a2a 0x9603580690049 0x22ec04881bd0139))))) (q (q (q (q (w 0x1ae06b84f080d3 0x992011c0230389 0x197c3874091821e 0x3cc18683da819b) (w 0x5b61d3881c81b3 0x1c020dcc1a71155 0x240c19941bd804a 0x5641d6805b037f)) (q (w 0x6f421782fb112e 0x41402dc0cd0ea2 0x76c0484025804a 0x27413a89b28123) (w 0x9a44d9410580b6 0xc6c1944105820a 0x564067800d1206 0x70c0de842f038e))) (q (q (w 0x128403484cf004a 0x41424988bb05f6 0x1b12012c51500b6 0xea41ee405b8982) (w 0x33e2b588bc80d3 0x462082c7b10779 0x131c43e41bd8182 0x118c21084888387)) (q (w 0xf2403583c6838f 0x314451880a80d7 0xa140a08134818b 0xb209ac1570146) (w 0x7b4107820b027e 0x13541908325001a 0x13ac28983dd1196 0x55c09a855b0aba)))) (q (q (q (w 0x225c108402d8146 0x28e1d584230a7a 0x1baa09ac6ed0b3e 0x28a09fc01b004a) (w 0x6c37b40a38a2a 0xb429483e08283 0xebc3cb84870916 0x108c29e833b0282)) (q (w 0x121c05186ea805b 0x192a016c02d0846 0x9044c140a382ea 0x5d4334415789d2) (w 0x118401641cd830e 0x2642cf402d8ade 0x130c35e40998df2 0x27400d80250dd2))) (q (q (w 0x73c42586be839f 0x9bc2ad85130132 0x1dd40d5827305d6 0x15bc29e802d0846) (w 0xb601686f68133 0x26413981350921 0x108c2b7802d0036 0x9bc13881ce8133)) (q (w 0x108c3ba802d0132 0x1a8a016c56f0a7a 0x784040838f06ee 0xce428a842f0ade) (w 0xb42b78267016a 0x1c44137805a8103 0x94040870b013a 0x16e375826704e6)))))))) (q (q (q (q (q (q (q (w 0x20635e87450dd9 0xf7204cc4c50df1 0x26437941358622 0x1f3400640998d7e) (w 0x24ec468884f10c6 0x9cc04c802d0752 0x20602d82730102 0x44c0a9886d0019)) (q (w 0x266232838f0622 0xad401141ab931a 0x13341af855d0f72 0x8e2b7839505f2) (w 0x8c19f84650375 0x1b8c01681ab0ade 0x8e040805b04ce 0x24ec42684650169))) (q (q (w 0x15bc01686f70752 0x9bc02d80810046 0x128c104858a8047 0x8e0a0802280b7) (w 0x1c4a040c4650269 0x14449a40b584e6 0x10cc4bb89b2826b 0xb42b78099067e)) (q (w 0x9c401180b504de 0xb627a87928047 0xf7c1f183f508e1 0x47400981188283) (w 0x6ae15181b28027 0xef401780170f1d 0x6ce08c811f0786 0xca0ddc22d0719)))) (q (q (q (w 0x61c32241cf8532 0x139c0e184a483a3 0xa6412a82510362 0x6c01286e48387) (w 0x7961a6859883c3 0xef20fac43511ad 0x10b43f842098746 0x84639f8758841f)) (q (w 0x23a10cc33d0a81 0x1084245408f8a3e 0x8962b9848a8437 0x1072114c1871219) (w 0x106c2c283a508ae 0x2f406080b9015e 0xe6c327422d8bd6 0x2c405f8584846b))) (q (q (w 0x12d411084e28163 0x14343da42398972 0x986273879c847f 0x4e2134c0d70799) (w 0xc4c437413980ae 0x1ca424c894a850b 0x1ca42a4428b8f06 0xa94062429b8f06)) (q (w 0xa9e23588f4818b 0xaae1bc837d07bd 0x952157c4930c39 0x532158c0b9054a) (w 0x23d20a4c149057e 0x143447142b588c2 0x164c39481c2856f 0x9a215cc6490c82))))) (q (q (q (q (w 0x1474045426985fa 0x139c274854a8117 0x39c31384808577 0xcf422040e7881a) (w 0x113439542bd8672 0xce41b98284857f 0x8fa142c4b50472 0x13dc286875f05f6)) (q (w 0x218c1f142d189f2 0xea4468860f08d6 0x1c07042d38222 0xb5e28787c6800f) (w 0xb7e3ac87f907a9 0x1422172c38708f1 0x26c04f83e107ee 0x44429483e6813f))) (q (q (w 0xbc619383c885d7 0xaf2034c52100d1 0x8fa0a1c3750286 0x8fe45682fb0a06) (w 0xc0622a82c90ad1 0xca2192c42b10c5 0xd3e46882fb10c6 0xd7622a817708fd)) (q (w 0x12e21b5c86307bd 0x149418b84930442 0x207a110c4e109c6 0x1bc19643738476) (w 0xaac1c1432d80c2 0x6360c6856686eb 0x1df21bbc31d1165 0x32069c69301a6)))) (q (q (q (w 0xe0e46688c10136 0x1a1c6c45511a5 0xaa43ec40078016 0xf1a11bc2370476) (w 0xe0c1aa423b8a1e 0x1f121c1c3a9113e 0x88c27143918f62 0xbf43f283068727)) (q (w 0x16418d80468733 0x176226805c808f 0x5821cbc3970271 0x91c0968265007a) (w 0x91e254835e807b 0xd7e34180b90d31 0x3ae07580ef0b91 0xe8e293831b12d5))) (q (q (w 0x12da1d7c3b30f3d 0x149c053825f0726 0x9161318244878b 0x7643f7822304c9) (w 0xa0c1e242238a4e 0x149c30e826506f2 0x13fc28d82430926 0xa0e05283b1075a)) (q (w 0x129c251835709ad 0x29c1568257078b 0x13fc0f6851b0926 0x12da053c3b1075a) (w 0x149c053825f0506 0x124c4db40a78926 0xf120f7c1ef0a4e 0x14fc0f7824504b2)))))) (q (q (q (q (q (w 0x7b40538509050e 0x146c12184930a4e 0x190420a8828814f 0x1c4c296869f0e02) (w 0x15cc11c8321090e 0x86419f83f107ee 0x32c05087150a12 0x83412d826704da)) (q (w 0x129c2518357098e 0x7640f881c1121e 0x146c12184930a4e 0xe4c13240cb814e) (w 0x18741bc82430136 0x149c24980cb096e 0x128c106825a8137 0xcfa0e0c51b0382))) (q (q (w 0x8420ecc2810a7a 0x7be380852d0d9a 0x1b7c38187c10df1 0x1bea0f7c1ef0dda) (w 0x7bc38b86ef1162 0x37c3da8321090e 0x150443a833b07ee 0x29428481d90ae6)) (q (w 0x9b4074810d0216 0x7040f8822304ce 0xc241bc84d90136 0x29c065861d096e) (w 0x90c24985270016 0x124c1d1400b8a36 0x124c16d800b001a 0x149c18e896a8017)))) (q (q (q (w 0x1b740e886768137 0xcf427140a58d86 0x149c04840a78a82 0x1bac33d87348123) (w 0xe8420485ee8197 0xdb41f485f081bf 0xb842b38565042a 0x18fc39d86490bc2)) (q (w 0x1e8c299887d069a 0x42e32087290532 0xeb406481310151 0xbf417b800d067e) (w 0x706308897e8263 0x1dfc34881d98246 0xca20f7c64d0d4a 0x7bc09b82bd071e))) (q (q (w 0x94189864d0792 0x9e436283070d7e 0x1084216833e841b 0x84415f86c08423) (w 0x1e84200866b0306 0x1b1c14f86a50792 0x9240984211804a 0x1a9410882fd001a)) (q (w 0x26ca098c1ef0c9a 0x1b1410681ef85f6 0x20c023420d84f2 0xcba106c6a5041a) (w 0x16413c86c503de 0x1b1410681310636 0x1af418382790d7e 0x22ec38541318cfa))))) (q (q (q (q (w 0x176c14d828b0362 0x1c0c119841505ce 0x65c0cc86a10cf2 0x63e14c816b031e) (w 0xc6c26282af0e11 0x57c1ff419783b6 0x52c014809102b6 0xcbc27e85050a06)) (q (w 0xe8c0ea84bb055e 0xa602c81db0636 0xa7c14c80d30d4d 0x63c01481228123) (w 0x11c0cb86b70da2 0x242014c27900b2 0x762023c65d0382 0x1862048c16b01aa))) (q (q (w 0x131433a40d38306 0x19c00688b501a6 0x1934091406780c6 0x19e0b5809100ce) (w 0x35c3d088030ea5 0x63c36840918202 0x35e45a87fe81a7 0x19c06b80910019)) (q (w 0x53c1358029008e 0x1ed2023c101076e 0xbec03584a106b6 0x1872033c5190926) (w 0xf240e584ef0646 0x16e420081e301f2 0xb9c2ed85dd0516 0x3430886a10306)))) (q (q (q (w 0x19e402480630466 0x6dc32687a10246 0x1c2c06980290532 0x77c03380470da2) (w 0x9e4080814f0a86 0x9d4098402984d6 0x4040a783b70052 0x2e448a4029822a)) (q (w 0xce419d846e808f 0x15402f85c880cf 0x1c6c10b875880d7 0x34e3c283be8123) (w 0x8d206bc4671299 0x124c04740f9833a 0x4c61b88142811f 0x2ca0a1c1a5046d))) (q (q (w 0x147c14240b38376 0x1acc25f86b082b7 0x46c1fd88b082bf 0xef41a486490b52) (w 0xe7c29686410e9e 0xda42f341838f22 0x22c40c1871d0006 0x60e296863f0e4e)) (q (w 0x34095872d05bd 0x25bc35a800f05aa 0x3a407980ed01e2 0xef41a484090306) (w 0x1d3c393873b0352 0x1e44320863f0d3e 0x1b3c060852d0cc6 0x124c00585270746))))))) (q (q (q (q (q (q (w 0x33438a8689092e 0x6c138826f1366 0x254c15c40ed873e 0x63e29680c10257) (w 0x63c0cbc00b0d9d 0x26cc066801b0e2a 0x65c4d9418f8dba 0x4ac2964199819a)) (q (w 0xa6c26388ec8257 0x1ca417783b90a9a 0x81c0a641a58532 0x5220ddc9730292) (w 0x48a0a4c8df0b5a 0xbfc49e832701f6 0x10040dd8149094a 0x4ac05581a50776))) (q (q (w 0x92c365869f0346 0x1b740c786890332 0x1d3c1cf89b30e2a 0x6c076852d0c82) (w 0x48e13a80fb8a56 0x60a095c01b0e29 0xd2424d815701e6 0x258412a82510f22)) (q (w 0x1a2414c80c10caa 0x190432485930dba 0x3b4091812b0a5a 0x312076c0fb0e86) (w 0x6c37340c58576 0x19843b288da81f7 0x526152873c8247 0x46a038c071072d)))) (q (q (q (w 0x1ba20abc04f017e 0xe2a0c1c01b004a 0x63e1a28337080a 0x6661b383650eb1) (w 0x22a20d1c4630435 0x10941ff41bb8862 0x108444b412f825e 0x18b402e41c18756)) (q (w 0x16c20e5c5a10b52 0x19c0b341d58182 0x766226809080cf 0x7c20f1c3030791) (w 0x99401e81ef83ae 0xf6239810f05b2 0x17642ef862900b9 0x8362ba88c8840f))) (q (q (w 0x846206839f0775 0x151210ac0130615 0x8662088479068e 0x1584078816d0429) (w 0xf6a10ac44f02ee 0x7dc4ab421b81e2 0x1814410891f08fe 0x18a44928301105a)) (q (w 0x18fc32385e10e76 0xb240bd87690c92 0x7de1a487d682f7 0x3ea111c4010719) (w 0x50c04440fb804a 0x64403840898552 0x8ce1bb800c8323 0x1c220f1c42d03c5))))) (q (q (q (q (w 0x10341de42358982 0x90e22a8812846f 0x4ba122c0d1067d 0x1de4375412f88c6) (w 0x95e05580c1120a 0xcfa12cc34b10f1 0x10b43b7425b86c2 0xa9420a826084bf)) (q (w 0x22bc4d542618292 0x854432426b8cee 0x11fc48f83630062 0x1c9c22788870ac2) (w 0x47432386290c7e 0x5dc32485a90026 0x39c22981b28063 0x5dc060840d10be))) (q (q (w 0x1ca43a786490b52 0x39e32386290c82 0x3c437b83070199 0xd9c0c741b381d2) (w 0x11543ac838d06ba 0x12c2be85890bfa 0x46408e8013015e 0x39c37581b3026a)) (q (w 0x1cec314826f0d86 0x192431f86470b52 0x1c4c380871502ee 0x10a4454401384e6) (w 0x4c296404b801a 0x18d2009c2730e26 0x20ec27384e502aa 0x247c40888230fb6)))) (q (q (q (w 0x464077844908aa 0x1cec31484c902ee 0x18fc32385a90b26 0x95c29686490c82) (w 0x9cc389813f0dee 0x125404f800c81cf 0x23cc3bc889d08e2 0x1004183860f117e)) (q (w 0x18a408c847b01d2 0x14b432486470b52 0xea428a884f08aa 0x14a412b80e70dd6) (w 0x5dc009813f0dee 0x9cc389814f0e02 0x1ce2009c61312ba 0x1c4c09f87150ece))) (q (q (w 0x1ddc13040e792f6 0x2e4135411d8a5a 0x1c4c16e81930336 0x6d40fb8878826b) (w 0x15143e983c302aa 0x103427484e51212 0x1d3c3248593046e 0xb3a0bbc6410e52)) (q (w 0x158c13f82170ba2 0xbd422888490bca 0xc941f3418f8bce 0x11e40c084430d3e) (w 0x63c1a083430902 0x1ad408885290786 0x218c23682ea831f 0x1a7c215843f067e)))))) (q (q (q (q (q (w 0x6d4384818f081e 0xe843ef815504a2 0x1ad427484e5073a 0x179c21f825a831f) (w 0x19dc26281938e12 0x259a0cdc6b50856 0x159c2b1827f0baa 0x3dc23b82550b0e)) (q (w 0x40ab882f036a 0x26ac37b819b0006 0x64a000c4030816 0x139c3ef8155036a) (w 0x102c201842b0002 0x1f141de83bf0d3e 0x19dc0bb8715031e 0x16a416e897b1356))) (q (q (w 0x18fc39d86490b26 0x19043a786470c52 0x1b3c36186890a5a 0x99c13886f704de) (w 0x1c4c38080130d6a 0x171c025400184e6 0xb4c38a811d0d3e 0x1bac1d4884f117e)) (q (w 0x1bdc29481110002 0x1b3c13886890e26 0x1c0400986b504ce 0x246c4d9400184e6) (w 0x58207bc0db0007 0x1c603d80710af6 0x19dc4d580ab0005 0x19242d486c300e2)))) (q (q (q (w 0x47434f84290a5a 0xe375813f0e2a 0xb5400180f70019 0x171c13786c3026a) (w 0x47434f84290d6a 0x1a2409f86cf0e2a 0x407386eb0e26 0x1c04009827104ce)) (q (w 0x1bc044400384e6 0x3433b87b300c2 0x171c074810f0a22 0xaa410f806680df) (w 0x34038867680cf 0x1ee05580db1356 0x1d403b81ef0019 0x19c3fb807b029a))) (q (q (w 0x141c1d58265067e 0x1bc00184f909fe 0x1b0c09a82d50852 0x19242d483d304de) (w 0x47434f85c70a5a 0x1a2409f86cf0e2a 0x407386eb0e26 0x9cc380827104ce)) (q (w 0x1e2001c0130d6a 0xce42b882ed0406 0x14d41d283ec80cf 0x59c19b8443080a) (w 0x14441c4808512a2 0x1cc33b81f10312 0x4b4033800f0f66 0x1e3409f8715024a))))) (w 0x191c31486490b52 0xd8438987010a5a 0xcf 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15033966678),(1,15034073281),(2,3172975101312455720964),(3,810733705035423879),(5,15504023733),(9,15033966623),(13,16979255381),(16,9335092931777203462169),(17,16980385985),(18,139102516093015),(19,14906410399176231034912),(20,8523355116195885850689),(22,138003139313814),(24,933444572132099864946991611922),(25,436884902009806879),(28,936857587298918535),(29,188022595969046),(30,334874905702681146777043628263573313159303),(35,10330415388002196004872),(37,959379980864864390),(38,37480131907821365579317276),(41,1475820599486753849348),(42,10330361346456203501573),(45,73753182891143742128193677),(46,15238595925285077114912),(47,10330568516987066195975),(51,102032532468980067940409550883248797179293515711488617211530387481),(52,1121518367436087494),(53,983009019209883096316450643986),(54,62871448287302216013889668),(56,510088726065682630393776447623),(62,11806208965891655467037),(63,1387141674538803220),(64,1108009217821393103),(67,140754200223957),(69,120960574726291),(71,1121523316177617062),(72,210015110283311),(76,15101255887),(77,127008761372807),(78,1139537711398584407),(79,609140252142318315476731732115),(81,544971293066518553),(82,11806780990671209070617),(83,1135045110847193262),(88,1824004580007124998),(89,27203819665191654117556273),(90,1581176),(91,1823973793681547270),(93,1121527164602957921),(97,130857387614421),(98,4612172453921891459101),(101,102767992781118716983312466),(102,15436415097),(103,139104932864215),(104,1013430876330262687),(105,25692699239116721896062996),(107,123709488275615),(108,12618036868861837647879),(110,1842001386330562566),(111,15385147559110341468186),(113,954862087519273109),(114,122113314134169621962784793),(115,9150395792062258274389),(117,1787946096174227460),(118,123703179010133),(122,3136185199805092503558),(124,1013430876867125393),(125,1139536058171293783),(126,127008022667411),(127,1441187618040913952),(130,102770058275970783923052564),(133,13909408037609878831157),(137,14899929223),(142,4612231007312170688537),(145,4612077867333123825689),(147,1950091627557322772),(148,1724914395572043808),(149,8322211925),(151,9224385467181551575197),(152,623989487800132324496889864342),(153,96725429056282854917668884),(154,614076596096912739612743770137),(156,7674566198024459092103),(158,1866192158128120523177374324523020),(159,16979533911),(160,74357203016031898994720918),(161,66498041319241612252029068),(164,11363757328498918924313),(165,131406270963909),(169,14899929235),(172,139102919499972),(173,9187519005580773195974),(174,232759023736076107085114449942),(175,1035953269224972318),(180,9224480056518695886995),(182,1540282755445891091),(188,1441187618040832017),(189,13909390020464536461343),(190,28412155107918484695408660),(193,1139537157682937943),(198,14094960856854770204750),(200,923325345322639495),(203,15504023604),(204,210015110176847),(207,18135842811238431282331656),(208,14094852760018017280087),(209,9445746396066267529375),(210,1032511208379248949119349596181),(213,11363757328498919055401),(214,846781817947993538733074399308),(220,1013431976714281105),(221,123709353599109),(222,10330559516384881221654),(223,123709689462920),(224,125909182669013),(225,940927525594490895379565289492),(227,8302021238599640678559),(228,6641530511650326749316),(229,1265564827444174880),(230,711647910324084761),(231,563003284097769503),(232,11806208974137992618001),(234,28412966877247718599942169),(236,1720443783642538031),(238,131404995559591),(240,1139533859148005463),(241,1013427027905249413),(242,32946770778245046251143196),(244,216057927548972),(250,1013431975707672733),(253,6247705145132758223095811149037572),(256,73753182891143742128267432),(259,1445708812538994720),(260,1531274456545263635),(262,9298280536465792041152),(263,1153045213960839328),(264,12544348973408069525572),(268,114860939934234693262360653),(269,12617996332615759814681),(270,68727597662268),(272,131407009210574),(273,1585388571379097625),(274,76171477234214174658658464),(276,10330469437794794242065),(278,8215222669483448878810430521417749),(280,9002970490153370960005),(281,8523364151432485945476),(282,15301664809),(284,1108012517094441158),(285,1121517267790217412),(287,9298280535365206507668),(289,29319845709404375378812948),(290,8302025744947778683039),(291,40546241087151246336802813209816236200),(294,1866130252360779871084523250941964),(295,1040429382202810518),(300,490947339595644932),(303,123709353992340),(308,1098995421160874117),(324,37782695435645196773670965),(328,1441220604597854240),(334,14020088513049668362285),(336,11363433064927097757716),(339,1108005919286091926),(340,106115557081245),(341,131406069620886),(344,11363757328497979400217),(345,16040648878),(346,1108009218089869462),(347,1121523316177797284),(354,495449289687171103),(360,9298280545261885071573),(361,1139545960085102751),(363,140754200355029),(370,12986944728738600443921),(376,990909030036832393),(377,3468379716618840866835),(384,1720435537305149471),(387,127008023158934),(399,1035950524204638342),(406,7637672709877845336197),(411,224306412503116),(423,9335083945472898539728),(426,1121517267924459668),(428,8523395679381877997718),(431,7895909108658213396501),(437,999918978473754774),(441,62871263900930671130058885),(442,67103316020917599491768465),(449,1121518367771648213),(452,12987070831176427241489),(456,841892317581220102634742194196),(460,127008023158981),(465,15503999111),(471,74357940935342691024519315),(480,14094852763865636397081),(484,120960574849172),(488,1130537661654278292),(495,122060220711062),(498,123709488226454),(533,1139531116677685405),(543,1139536613564719249),(546,29319956398883712532529156),(547,217709812637772),(549,120960574496901),(574,15348127970173423058976),(600,8191075032088595030158),(605,130857387475110),(612,1581096),(617,1035953268822319128),(621,1720442134777831503),(648,10330613552982870114321),(667,1711436585125765173),(679,139104932913377),(680,959382182505652377),(700,1031448574247477381),(703,3449113),(704,2629913),(705,4021840609816753848364),(706,222652312633348),(709,73753182891143742128226472),(710,15385147558008749203476),(712,4612100396326377136148),(713,3547445),(715,7822122094977765023765),(717,1445688469291827220),(723,3514649),(724,3547417),(725,136902083084312),(730,30225285519868054475153412),(734,222657145061452),(735,217707194990636),(736,222105241501740),(737,224854020571180),(739,117108659953811),(740,218254266122244),(742,762589200042650530362150666244),(743,2039860),(752,3547457),(753,3252551),(756,3318085),(760,4095636601008770613294),(764,1134992872366907445),(765,127008492937429),(769,15385147560759206117436),(774,10268852361),(777,1581108),(778,762589200042650530363560067078),(779,125908377272456),(781,210015110160455),(782,127008761233574),(788,3514721),(789,77380587633871626778149068),(791,19647184611749197334495236),(801,3121529),(808,4095636594410358423596),(810,4612100396326712680473),(816,1720443782971269151),(817,68725181423645),(831,725163659088871452),(877,7932996273582191190080),(899,126459139006505),(909,210015110283326),(910,1540282755446382614),(911,1108003719121903763),(914,11363577188362718978073),(915,3383639),(916,3416445),(919,1026906485068455964),(920,1540282755446104086),(921,959353042293014660),(924,12544348973408069525524),(925,3383679),(929,1384500),(931,4058720597062372016160),(932,140754200477909),(933,4501428928088392564768),(934,3449141),(935,3416405),(937,544971293066657824),(938,29319919527907518755242016),(939,127008023134358),(941,3449173),(943,1099002018432434381),(944,210015110414398),(950,1139527817807241364),(953,3320765255823988736044),(956,1139531666433941652),(960,118211258417287),(961,3416373),(963,117111746961555),(964,3514709),(965,1253416),(972,15384967400829514850324),(973,37783433282875301464145940),(974,563017031751532604),(977,208915598639164),(979,208915598770236),(981,117112150016204),(982,1540284404713799750),(983,127008694296791),(986,9298258017367942070468),(987,9298190461723391656069),(990,1837521980522930254),(991,114362363814021),(993,208915598770268),(996,29319919527907518889558048),(997,140754200477925),(998,14430027923),(999,810733700538114069),(1002,67101803230256677629698198),(1005,217709342736460),(1007,11363577184513824161817),(1009,1531332180906229780),(1010,14429642884),(1011,213856219611140),(1013,4095641104608263618604),(1022,127008962699430),(1025,79169199677481),(1027,6494006103054195196039),(1030,1720443782971244575),(1031,1585320401255964704),(1032,10330559504839942021139),(1034,936862535100989575),(1035,139102516822221),(1036,1004420928229703839),(1037,122609976574111),(1040,210013029621791),(1041,119996218156261733401092121),(1043,968387732626989206),(1045,14094753691269427855407),(1048,544953148775759880),(1049,59847953106111429574983815),(1050,210013029670971),(1051,130857387729111),(1053,14094897806459651350560),(1055,108312969494662),(1063,14430126215),(1064,1540278906819698713),(1066,544953148775776276),(1069,16644866089),(1070,222657614962764),(1073,119861197504711),(1076,127008492937366),(1077,1108003719927685279),(1078,13960265861),(1080,15302303785),(1083,16040730798),(1086,14020088513050138124341),(1087,1747456585514975276),(1089,1540353681462583378),(1094,1121526065091354820),(1096,1121523316177813639),(1097,1098999269787607236),(1099,125908847075538),(1101,9224493560170953719986),(1102,1098999269653364869),(1103,1121517267790217349),(1104,10330613559580208341014),(1108,120960574529669),(1110,125908377288852),(1114,125908376821907),(1116,127008023019656),(1119,1108003719927685270),(1121,139104933036257),(1123,127008023093384),(1124,140754200355045),(1127,16040845486),(1128,139102651064525),(1130,127006747459719),(1132,544953148775776264),(1133,1441187618913247257),(1134,125908847075476),(1135,16913375373),(1136,968378385436033174),(1140,1139534415213011092),(1141,125908377272518),(1143,11806353092076257116189),(1144,7933032305682778628231),(1145,125908847091925),(1150,2039832),(1153,15101280465),(1155,14020088513049064284205),(1156,15385147558008279416877),(1160,125908511531156),(1161,1720443784515035223),(1163,12986944728738600001553),(1164,103366625956788304536084501),(1166,130305886814344),(1167,1585320401457225760),(1181,1139534415213011077),(1183,1842007985816510510),(1184,4612122914324849532953),(1189,11363649245956354228265),(1191,1387177408666705956),(1194,222105711403052),(1196,10330568516986596392967),(1199,14094852772111974023247),(1206,11363487112520941248532),(1210,1319609671501783044),(1213,98966247743509),(1214,1819489987679658030),(1220,1013432526336262303),(1223,27204041026120535947534340),(1225,12544240880419606929428),(1226,126033652911562739270451205),(1229,6247705145133200958469876819853316),(1236,1026943868463743017),(1237,10330613552982870097937),(1241,15302197369),(1244,6896266878942124191754822730432516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2625242,get4 s2625242 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2625242 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1be0b2837f02c1 0x15c4198143100d 0x26ac0068677062a 0x19c0a680ab01b6) (w 0x1c0429686490b52 0x263a033c06f0e26 0x342888405001e 0x75c33b82190f3a)) (q (w 0xdc4113808d0a66 0x2140b3844306fa 0x51414682a905d2 0x19242d4826f0d86) (w 0x191c31486410e52 0x1c5408e869f0a5a 0x1a2409f82670d9e 0xb54037836104e2))) (q (q (w 0x11ec049844480e7 0x14441c489ab00be 0xdcc33b40758312 0x245a007c00f00ea) (w 0x4e40b386770886 0x4c4007800d0106 0x1cc0338401028e 0x4d416a806f025a)) (q (w 0x19242d4826f0d86 0x171c29686470c52 0x1b3c38a811d0d3e 0x1bac3898689027e) (w 0x1c04138826701ce 0x341968676801f 0x3c074810f0a22 0x16a434f85c70006)))) (q (q (q (w 0x1c543758649023a 0x409f80e70a5a 0x1b3c3618689026a 0x1ad4133826f04e2) (w 0x9cc38987010026 0x1f9c1a6887e8003 0x1e8c15087a7036e 0x2e415282b112b2)) (q (w 0xe6c3df40038d9e 0x1c4c07686eb05fa 0x16a40238612801f 0x19dc028852d0c92) (w 0x1bac0dd869f001e 0xa007c71301da 0x5241588241036a 0x19242c985a90e2a))) (q (q (w 0xe36786410e52 0x7d412384d10079 0x240c27c85070a06 0x146417d8897067e) (w 0x1c44d984310382 0x171c068800d021e 0x10c41e981df05aa 0x1bac001869f0352)) (q (w 0x1942009c02301da 0x186c0d58897046a 0xf6c3988091073a 0x11741e0882107ae) (w 0x10c400986b501e2 0x1c5436780030d3e 0x164c07686eb0046 0x18fc39d87270c92))))) (q (q (q (q (w 0x4e02280388007 0x3c13380030a59 0x1d5c06640038e26 0x78c00e8332801f) (w 0xcfa01cc2fd072a 0x216c0e085190ebe 0xf629483a90102 0x21b2022c1df0199)) (q (w 0x11e1ca8045062e 0x1ad446c81730ced 0x3a4088804900c2 0x218c1c783e50656) (w 0x332028c2ff067e 0x77c02380510f5e 0x11e38981df1366 0x3e0ef83b1001d))) (q (q (w 0x99c009897b0fc5 0x1cec2b382c111c2 0x14b4320863f0e9e 0x141c1ce84430a66) (w 0x3c006884f0226 0xf9415a833f072a 0xf437580470fca 0x1c5400186f70a52)) (q (w 0x132408a87130046 0x9cc00082710d12 0x1b3c3e785968003 0x76c0ee806c8007) (w 0x1f3415a8862801f 0x952009c529021a 0x8e15187a703fa 0x1bd201ec91f0099)))) (q (q (q (w 0x78437840478306 0x14629482d2809b 0xb3a033c0fb0de5 0x244a036c1e90ba6) (w 0x1c92037c6010e76 0x25f40134071851e 0xd6c446402781fe 0x124c2bc87b7060a)) (q (w 0x143428f8169001a 0x11d410640738926 0x135c2c5407585ba 0x1c544a086ea80ef) (w 0x98c15540798d12 0x1bdc03dc7fd0442 0x124c05d800b013a 0x226a03ac27900ea))) (q (q (w 0x26c41f82490762 0x30439c40838926 0x2262ba82d6810b 0x2c08a809d08ea) (w 0x1b4c03780848123 0x45404e86e10122 0x2ec26c800b0d9e 0x2ea037c5ab0926)) (q (w 0x1bc36a849300f6 0x22e2037c27300ea 0xadc10581c5003e 0x1f9203ac00b111a) (w 0xb203dc07505fe 0x162c04181eb0566 0x2c249850d0946 0x8e40f582b2805b)))))) (q (q (q (q (q (w 0xd5c380856b00ee 0x20dc46482ab005a 0x143428f807500f6 0xb6037800b0926) (w 0x1b3c37580c50d3d 0x24007808d034e 0x1cc284839d076a 0x224412e833d0702)) (q (w 0x23c2718877014e 0x7ac0f682050566 0x15ac38a88df00ee 0x9e4249850d0a3e) (w 0x2626388c90016 0x1d6378809d0ae9 0x1a52004c3570011 0x1e0c15882550532))) (q (q (w 0x1b3c001811f0b46 0x2340b581a70d12 0x1cc198800f0092 0x21dc05388910702) (w 0x7b4159808f09c6 0x16c0d8802b03d6 0x2410084a30b16 0x143403a856b0e2a)) (q (w 0x9cc13c88c90926 0x139c43e40038016 0x128c12884c70013 0x1e240d885930cae) (w 0xe7c1df80d30c12 0x1ed2007c2990182 0x7c249850d123a 0x2c446820b038a)))) (q (q (q (w 0x15ac378401f856e 0x48c355402b813a 0x3e14c8689001e 0x1b4c354845d03a9) (w 0x5ac0ca800f0d02 0xfdc054848901c6 0xebc1d9889b07fa 0xc4c190800d067e)) (q (w 0x147c17d82f905fe 0xbbc36784930a1a 0x97403a87150dee 0x12dc25a81db04c6) (w 0x2324015801f0006 0x2c249851f04f2 0x9dc037802d04e6 0x2e0b6806a8007))) (q (q (w 0x3e13c82730d01 0xca2004c00904a1 0x69c1cd84891106 0x32c1de86770802) (w 0x1c9c2d387890452 0x34c2e285cb05de 0x9e4344897b04aa 0x1bac38481b7073e)) (q (w 0x1b3c13986dd0532 0x1f9200fc54f0e2a 0x140c1ca875710da 0x1ebc04c815b067e) (w 0x1b0c00f86f7062e 0xea4241823a803f 0xae16b85fb0732 0xe6c0ce81c70489))))) (q (q (q (q (w 0x9543c185db014a 0xb63af83cb0156 0x1a7c32c85930561 0xa6420084310f46) (w 0x176c1cd80a48093 0xac400e87830666 0x6ec17e869f0792 0x140c1d683a3001a)) (q (w 0x48c35a8049005a 0x9e4344802b0dee 0x9cc36e82990a1e 0x6dc2a78715003e) (w 0x9b436187090d9e 0x1b7200fc2770006 0x1f94119402b8002 0x13641648746805b))) (q (q (w 0x110c25d86b5070a 0xf74131811110da 0x56c28183e3005a 0x27437b83170f9a) (w 0x62c367851f00f2 0x9cc36e82790d12 0xfbc1be833e805b 0xc5c2fd80c30462)) (q (w 0x1261d4889f0a1e 0xea402487e50ead 0x1bdc01080888093 0x9cc344802d0092) (w 0xc380826d04f2 0x21c43674003803e 0x3042cd81d0803f 0xb60ba817c8043)))) (q (q (q (w 0x1c5201ac03501e9 0x224a024c01b0e72 0x52c198405b8a1e 0x209a035c32f0976) (w 0x240c436406f8206 0xdc020806a80e7 0x109c21c833e806f 0x225c40b862a8083)) (q (w 0xbec0e081be80d7 0x218c236837480eb 0x14b4078803080ef 0x14b431f872702da) (w 0x1be188806e8063 0x5440cc80df0ee5 0x11e410c81ff059a 0x1f0c38d879d08f6))) (q (q (w 0x1904394840d0a66 0x1cec41086470c52 0x1ee22a852d0c7e 0x1ca041c31111e1) (w 0x11540bd40738f5e 0xc62278030810b 0x1642044c1a50c05 0x2e4099408d8532)) (q (w 0x92c070408f82fe 0x24e125827c8123 0x1b3a04cc24b0389 0x92c4bd409b8aa2) (w 0x276125809c814b 0x1b3a053c24b0391 0x92c003408b8116 0xefc27487de800f))))))) (q (q (q (q (q (q (w 0x1ba2054c017002a 0x95205dc6ed0006 0x164c32080c7132a 0x6c37a40c38c92) (w 0x22a439940bb8176 0x1c9c2bf800a818b 0x2552005c5d90bba 0x1f6c00588ef00fa)) (q (w 0x101c22681850b7a 0x2dc179400b8826 0x25542df805f0b92 0x1f407f80550586) (w 0x2c10381cb11de 0xbca005c44d030a 0x1ca40044055815a 0x7400640098f06))) (q (q (w 0x1d446e83ad000e 0x1b6c38f4007912e 0x1b6436f8039001a 0x97c427852911e6) (w 0x17e1d482f70476 0x1d635b802d0d15 0x134a03ec0d702bd 0x1d4221807d005a)) (q (w 0x8ec05580c90bf2 0xbdc12f805f0f0e 0x4c221831711a2 0xea404581530f9a) (w 0x4e00080d711e6 0x213c00980390019 0x6bc11240398752 0x118400e83330736)))) (q (q (q (w 0xbf449d833f0792 0x35c44f81bb0896 0x41d485290102 0xea4427800d0072) (w 0x14a404040138026 0x1084216833f0752 0x1d3c08240138026 0xd3426540398f06)) (q (w 0x1d641d877280bf 0x22203ec2790df1 0x206206808d0532 0x17a044c0850a59) (w 0x79c4a78537036e 0x190439486490b26 0x22e06a88ac80bf 0x2b645a860d0c2d))) (q (q (w 0x163205bc3510881 0xcfa064c2a5082a 0x1284197835306de 0xeac28182fb0a32) (w 0x2b605688b50c1a 0x10b44818815067d 0x16444b82fb0382 0x2b413488b5001a)) (q (w 0xfbc05b40cb8a32 0x20c1ef832b0082 0x20e02c81070632 0x16446a82750199) (w 0x146413488b5001a 0x11f205bc2fb015a 0x1adc0648171089e 0x9e438186a10e2e))))) (q (q (q (q (w 0x1f4055812102c6 0x10419f83ef07e6 0x26c1b78043007e 0x32c0418401115a) (w 0x146413488b5001a 0xe1405b82fb0116 0xcbc056889706a2 0x9a445a800d00b2)) (q (w 0xccc17d80ad0a32 0xbec45a800d00b2 0xfe056851904d2 0x10140fc829100e9) (w 0x62c41587530822 0x14cc14c87a310fa 0x18fc39d86490bc2 0x10e29686470c52))) (q (q (w 0x5bc33082c90251 0x1f6147807e80eb 0x2552041c4e71211 0x1d0c361408b853a) (w 0x2f4027819e8137 0x2b622882e4809f 0x3205bc2110255 0x8bc2e140c981fa)) (q (w 0x24fc17182e70586 0x84c2e640cb81fe 0x17842c982e3011e 0x21543a98649005e) (w 0x2e414b852d1062 0x33613b86c2811f 0x4aa023c0470175 0x28404f40bb8512)))) (q (q (q (w 0x2614c8008813f 0x2a2050c5331055 0x9ec36140a9817e 0x34e0e986c2817f) (w 0x262032c0650d85 0x77c049409983be 0x128410580988127 0xfc3694099894e)) (q (w 0x190c02140d58db2 0x8c03640d78a5a 0x46c00a825280db 0x13a44dc40db817a) (w 0xefc1a482f481bf 0x192400a812681c3 0xa5c296808f1062 0x1612047c17f0172))) (q (q (w 0x12058c0b10412 0xe42d1811f005e 0x4f204ac0950182 0x5c008824d09d2) (w 0x1d341c84011802a 0x25409d85af0eb6 0xe42d1811f0022 0x213c06240118182)) (q (w 0x1aaa00ac43d0eda 0x11a00bc6e308ce 0x11e1e9809d004a 0x94a04ac2c90215) (w 0x1b9204ec0af0482 0x2be05580c11222 0x1f9440d82a706d5 0x38e29482f905fe)))))) (q (q (q (q (q (w 0x1e2a04cc5030131 0x39e13c87030986 0x1bfc3c581971351 0x3d613c870301ce) (w 0x3de24b81f30b05 0x19fc0d684430fa9 0x198c204895f0d36 0x3dc01f86e5073e)) (q (w 0x1cec05082c30e4e 0xd3432485e10c7e 0x1e74320872910fa 0x40412785330532) (w 0x1b5c08580950d5e 0x1c1429680f504e2 0x9e438183d3009a 0x160a04ac0e70dfe))) (q (q (w 0x1bf404a823d0356 0x1e74050834d098a 0xa64085887d0586 0x1cec07a82710dae) (w 0x18fc2f085930e52 0x1e2c29686490c82 0x1c0c02687050a66 0x13607383d304f2)) (q (w 0x1d8203fc29300fd 0x8ea04ac2c709ba 0x26628782fb0132 0x262206cc44d01b1) (w 0x108448140e78346 0x1bc207ac48f0916 0x5e42df404d809a 0x204407780eb00a6)))) (q (q (q (w 0x25d44cd40538152 0xef41df840b0032 0x4cc03880528033 0x160c00440538182) (w 0x264c00c40eb80fe 0x15c0a9800c8033 0x16a4411405780c2 0xbc406280a680c3)) (q (w 0xca401b806506a2 0xbdc18b8307065e 0x11dc06587bc806f 0x252c2c1406588a2) (w 0x33438940c58356 0xcfc24a809e8197 0x22fc46888f3013f 0x3be1d480a70122))) (q (q (w 0x3de35984c10d61 0x73c07b886b1031 0xe0c02d88f305ee 0x1bac29080030752) (w 0x1004065840d0e26 0x199403085be81ef 0x1fac16283010456 0x62c0198295051e)) (q (w 0x1c4c001870e8067 0x10fc03b833e80c3 0x23cc11a40778856 0x18406586eb0802) (w 0x40606088fc81f7 0x4164d580770ced 0x1dcc23f83870ced 0x25b403280ff00ee))))) (q (q (q (q (w 0x1e0c2ef862d00e2 0x4142d185a70b52 0x102c01986b50316 0xcc35a81110806) (w 0x1c2447e840b0806 0x1a7c08087150982 0x3dc06580fb081e 0x1c02019c0610e26)) (q (w 0xcc37580870ad6 0x1a2401686b480c3 0x1962218299005b 0xd54055870108ce) (w 0x9e437587150706 0x186019840100c2 0x230c043c0330e01 0x16040e840f78a42))) (q (q (w 0xad448140fb8452 0x119c24485210222 0x840dc867681ff 0x8614c81b70d12) (w 0xb207fc19501fd 0x110c34482990182 0x1ca417f81c2805b 0x44c2ed800d0f06)) (q (w 0x200c0e682e702a6 0xa6434480c10372 0x1c22016c0ff005a 0x1a2406080650042) (w 0x1c5420080ff005a 0x9e4043806101ee 0xbdc04f4021819a 0x29c04888bf11e6)))) (q (q (q (w 0x16c1aa889f0a1e 0x1bac29080030752 0x1c040678714805b 0x16c20c869e80b7) (w 0x840198401005a 0x3ba010c71304f2 0x1de41e3889d0732 0xb629485150752)) (q (w 0x8601080b50db9 0xce14982a30b7d 0x47a02dc2c90485 0x2cc072405380a6) (w 0x203c056834310ba 0x1c41e1847b0902 0x1d3c2ef862d0266 0x168c2d385a90f06))) (q (q (w 0x6f2030c0c10316 0x30401c80110b46 0x21ac02540118302 0xea429485c7109e) (w 0x12e153833e8073 0x1961f282b5067d 0x1ca038c5330f35 0x2ac2c64073862e)) (q (w 0x4614b8010810f 0xd3c431837100d1 0xbec47981590082 0x19da034c3a9102e) (w 0x1a7c03b810500c2 0xf4c0a781110022 0x1ad2008c0690dd6 0x1bac052801100b6)))))))) (q (q (q (q (q (q (q (w 0x14843e5857500d2 0x1a240c582dd08ea 0xc010870f046a 0x4601587130196) (w 0x38c1cd80570665 0x74435a867708ce 0xa642c685db11b6 0x15e38080cf0e2a)) (q (w 0x33c38a829900e1 0x29402b8709036e 0x1a2438080130dd6 0x1c4c065802b0042) (w 0x4638982790022 0x572010c4ed07a1 0x151a02bc18b052e 0x16e29987a303ca))) (q (q (w 0x1bda030c2c30c5d 0x6d402740698022 0x13d427c806a809f 0x1c32035c50b0e92) (w 0x182038c68d007e 0x1543e4875501e6 0x13c226800b00ae 0x23f401582970196)) (q (w 0x614007400b8e26 0x1a4389800b0302 0x1aa005c7010d3e 0x6c2b586eb085e) (w 0x1c4c00887150dee 0xb443e5400f8016 0x106432a88fc8037 0x12c4048404f8dd6)))) (q (q (q (w 0x8fc19f837b003a 0x121421688eb0666 0x6c00389030906 0x1ad411a81c105f6) (w 0x1c3c152854300ea 0x1bdc02782790006 0x44007802b0196 0x1e34f800b0e26)) (q (w 0x11ea005c8a90131 0x2c11a400f807a 0x10f4001870f0037 0x1c09586eb0e2a) (w 0x32c00887130dee 0x2fc01f8234803b 0x113437b403d8d12 0x21c312404f8022))) (q (q (w 0x100421d847b047e 0x13c11a85430016 0x1c0401582990316 0x1c4c00180cb0e1e) (w 0x1c3a005c01d000e 0x1c4c001800b007a 0x1c3c00d80cc8017 0x1c4c001800b0862)) (q (w 0x9e403c400b800e 0x150c38987010056 0xca200dc00b003a 0xcfc17c8191063e) (w 0x3441cd81b908c6 0x130407d87090cee 0x1ad420081950196 0xc38781230b22))))) (q (q (q (q (w 0x1bac01582990182 0x6c00886f70016 0x23f43898007003a 0x28430a40038e26) (w 0x1c942da8254800f 0x4604780028017 0x2ac06088e90dd5 0xd3411686308037)) (q (w 0x1904394853700be 0xc296863f0e4e 0x18dc223818c803b 0x141412788ce807b) (w 0x187408884bb06b2 0x1bdc35a831701a6 0x4c375404f8e1e 0x27404b801880ab))) (q (q (w 0xbc05480050482 0x1606081bd023e 0x1b4a00cc4c90db9 0xdc19f40578002) (w 0xde2fd846d08d6 0x13a002c18b0009 0xc2968019010a 0x17e00987008033)) (q (w 0x6c0ba80530231 0x17c02786eb0e02 0x178400c802b0e2a 0x1d3c32485930b52) (w 0x1bdc001852d0c82 0x6402387148033 0x404940198006 0x3e2000c0030a56)))) (q (q (q (w 0x6e3808677086e 0x1a3a000c0010031 0x66028802d0446 0xb407488bf0081) (w 0x14a41d481371142 0xb400a8018805b 0x18a432485a90752 0x56001852d0c8e)) (q (w 0x5404480050dd5 0x1d3c32485930b52 0xac1e9852d0c82 0x9437b40158006) (w 0x1437140198006 0x1740d0800e800b 0x224002812b089a 0x164c2d480190022))) (q (q (w 0x1c9c320874f0c92 0x191c314863f0e76 0x4015818b0a5a 0x2002c003002a) (w 0x1600180050986 0x30406f81fb0fbd 0x2c404b80e0801f 0x16cc2db87e70bd2)) (q (w 0x1bf2007c0c1001e 0x1543804015815e 0xbc0074019800a 0x30408c811f0152) (w 0x1a7c00d86b4801f 0x440078175030e 0x19042d485930e9e 0xac00c852d0c92)))))) (q (q (q (q (q (w 0x400184bf000a 0x1409f86f6800b 0xc00084c30006 0x83c07340018e2a) (w 0x1fc036400581ea 0x186c48c805c801f 0x66226873b0e4e 0xac00dc0430005)) (q (w 0x14b432087290002 0x101410e40258006 0x3742e483370066 0x1c6c10c800f017a) (w 0x113406b803102da 0x14cc06c84db03b2 0x190439486490b26 0x18a431f873b0e4e))) (q (q (w 0x3e001852d0c8e 0x1ca432485930045 0x1cc406d40238c82 0x1ca40418906805b) (w 0x1bc401b86e4805f 0xcfa018c6ff0d5e 0x34401087ab025e 0x12010c43104be)) (q (w 0xc340c640058ae6 0x170430d863b0b0a 0x3cc18740338b86 0x115c1d2803b07aa) (w 0x6540104037866a 0x42c116808a8043 0x18fc39386b10083 0x1e9c1a681230a66)))) (q (q (q (w 0x87429686410e52 0x1a72023c0030532 0x237402380210082 0x1004299863f0e4e) (w 0x190439487a7069a 0xc14c821d0a5a 0x3b437580418156 0xdc20d40478006)) (q (w 0x8c2e185ed0c3e 0x164c076804700fa 0x18fc39d80a10e4e 0x1e9c1a686490bc2) (w 0x87429686410e52 0x1c0400880030532 0x11e00080250056 0x13e256815f0005))) (q (q (w 0x237402780210e5d 0x13e05584010006 0xa6410e81230dd6 0x14605c800301da) (w 0x1f401184bf0b05 0x192439d80950b26 0x1ca43d3834d0c7e 0xa6410e852d0c82)) (q (w 0x14438040538006 0xac012804700a6 0x117c02d40478002 0x176c3a5872908b2) (w 0xa640ba88db0592 0x14629980b90182 0x4c1af80210d59 0x7d403240218156))))) (q (q (q (q (w 0x1aac29481950222 0x5e34b86e3002e 0x30402880b90042 0x4012802b008e) (w 0x14425f80308043 0x30401086f1002a 0xac01280010006 0x28c0014015808e)) (q (w 0x65400240218532 0x1600986990d5a 0x95424e80a10015 0x164c00487990e76) (w 0x190431f80230bc2 0xa6429680c30c92 0x1400b40098006 0x8416e85430a56))) (q (q (w 0x11c00880090006 0x16000802b002a 0x178446d80390d5d 0x14b400886490d36) (w 0x2400286f10dca 0xac14c80250006 0x1600a80470002 0x3aa004c0130ded)) (q (w 0x1cec12a80a1036e 0x18fc01185e10b26 0x23420b86490c82 0xa6400180c10a5a) (w 0x2c01080168017 0x4002802b0022 0xe434d40098012 0x6c37886af0022)))) (q (q (q (w 0x19242f0829911b6 0xc29686410e52 0x131400140138056 0x1b94005802a802b) (w 0x10c015400b8026 0xc29686410e52 0x2400080050016 0x1e14c80068013)) (q (w 0x164c320802301d5 0x13c020400b8c92 0x284008834d0016 0xac14c87a310fa) (w 0x19242f08533002a 0x18fc39d86410e52 0x2e00184750a5a 0xb3410d81ab0065))) (q (q (w 0xb439883a70596 0x3c4428880d08ba 0x164c2d485330016 0x18fc39d87270c92) (w 0x1a005c0030a5a 0x16a42f089590046 0x18fc39d86490b26 0x16a003c0030a5a)) (q (w 0x45c274803b12be 0x8b400e8027018a 0x284008834d000e 0x15c14c87a310fa) (w 0x19242c985e10a66 0x18fc39d87270e52 0x3b4296864108ea 0x14000800b0006))))))) (q (q (q (q (q (w 0x1c015400b8012 0x17c42f18036800f 0x3c00c8219007a 0x14cc0ec8913089a) (w 0x1cec39386410e52 0x14b432386290c7e 0x2c00387010006 0x1a2400280010012)) (q (w 0x1c72002c78b0003 0x1d3c3938049006a 0x14b403d86410c7e 0x12a003c44d0006) (w 0x2ea004c10300de 0x1640004007800e 0x1bfc04486b28017 0xdc40a08525001f))) (q (q (w 0x130c18c83df0662 0x408380050006 0x3c00140118016 0x18c00680fd001f) (w 0x1400184c30002 0x4e03180c8801b 0x3a00ac0730191 0x3e00280030986)) (q (w 0x21a419883710281 0x44006800f062e 0x2e0058780801b 0x19400580150e1d) (w 0x14a400280030986 0xa007c0010212 0x231a008c005008a 0x2400580110026)))) (q (q (q (w 0x424294800f001a 0x413886dd0002 0x2e01f86b08013 0x19a006c0090ded) (w 0x13140048001007e 0x1bca007c0050006 0x13140048001007e 0x2008c0050006)) (q (w 0xa40054013807e 0xedc13880d50cc2 0x44296863f0e76 0x454262800f00e2) (w 0xc00987070002 0x4fc38a400b800a 0x1b52007c00d0006 0x4371808104e2))) (q (q (w 0x2c2968641001e 0x312008c0090006 0x35414c887d106a 0xc243d684e904e2) (w 0x149c10c84d9096a 0x11340ec89130926 0x131400086e90a66 0x19242c9800f0986)) (q (w 0x1cec39386410e52 0x14b432386290c7e 0x44001800b000a 0x31c12c87c28027) (w 0x103402480b7005e 0x1d3c39480110026 0x14262852d0c82 0x1baa007c00f0006))))) (q (q (w 0x3c026800d01da 0x24001800b0002 0x3b4003804c801b 0x1b9c03386f30e2a) (w 0x1314261800b001a 0xc00080050012 0x114001c09b0003 0x173c3898001032e)) (w 0x400f40058002 0x50006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h44 h52 h56 h58 h59 h63 h64 h91 h92 h100 h108 h120
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2625242 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1103 85),Z2329,Z3707⟩,⟨Z343,(R u21 Z1455 21),(R (R Z2461 u44 44) u64 64),Z3925⟩,⟨(R u91 Z544 91),Z1755,(R u121 Z2941 121),(R (R Z4137 u56 56) u120 120)⟩,⟨Z790,(R u101 Z2000 101),Z3322,Z790⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1168 85),Z2356,Z3756⟩,⟨(R u65 Z441 65),Z1517,(R Z2588 u116 116),Z3958⟩,⟨(R u92 Z603 92),(R u100 Z1845 100),(R u121 Z3028 121),(R u92 Z603 92)⟩,⟨Z814,(R u57 Z2070 57),Z3432,Z814⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1245 57),Z2379,Z3859⟩,⟨Z475,Z1553,(R u52 Z2651 52),Z4025⟩,⟨Z700,Z1905,(R (R Z3155 u117 117) u127 127),Z700⟩,⟨Z927,(R Z2142 u58 58),Z3524,Z927⟩⟩,⟨⟨(R u100 Z180 100),(R u92 (R u91 Z1373 91) 92),Z2409,Z3883⟩,⟨Z506,(R (R Z1628 u28 28) u64 64),(R (R (R Z2853 u117 117) u120 120) u127 127),Z4077⟩,⟨Z771,Z1958,Z3210,Z771⟩,⟨(R u52 Z1005 52),(R Z2219 u108 108),Z3619,(R u52 Z1005 52)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1108 85),Z2335,Z3715⟩,⟨Z400,(R u85 Z1493 85),(R Z2483 u108 108),(R (R Z3936 u56 56) u120 120)⟩,⟨(R u91 Z548 91),Z1765,(R u121 Z2945 121),(R (R Z4144 u56 56) u120 120)⟩,⟨Z795,Z2026,Z3327,Z795⟩⟩,⟨⟨(R u65 Z70 65),Z1182,Z2362,Z3762⟩,⟨Z455,Z1529,Z2592,Z3966⟩,⟨(R Z643 u5 5),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 (R u91 Z3041 91) 121),(R Z643 u5 5)⟩,⟨Z819,(R u121 Z2093 121),Z3439,Z819⟩⟩,⟨⟨Z141,(R u121 (R u91 Z1277 91) 121),Z2386,Z3864⟩,⟨Z489,(R u63 Z1563 63),Z2771,Z4039⟩,⟨Z719,(R u37 Z1910 37),(R (R Z3181 u58 58) u64 64),Z719⟩,⟨(R Z934 u81 81),(R Z2165 u108 108),Z3566,(R Z934 u81 81)⟩⟩,⟨⟨(R u100 Z186 100),(R u92 (R u91 Z1422 91) 92),Z2417,Z3897⟩,⟨Z512,(R u92 Z1643 92),(R u57 Z2928 57),Z4117⟩,⟨Z776,(R u37 Z1969 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z776⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2278 37),Z3639,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1129,Z2343,Z3722⟩,⟨Z405,Z1504,(R Z2487 u108 108),Z3943⟩,⟨(R u91 Z557 91),(R u100 Z1796 100),(R u121 Z2976 121),Z4151⟩,⟨Z805,(R u100 Z2044 100),Z3337,Z805⟩⟩,⟨⟨(R u1 Z92 1),Z1196,Z2368,Z3816⟩,⟨Z463,Z1539,Z2636,Z3973⟩,⟨Z657,(R (R (R u100 Z1869 100) u108 108) u116 116),Z3105,Z657⟩,⟨Z883,(R u121 Z2106 121),Z3460,Z883⟩⟩,⟨⟨Z158,(R (R Z1311 u28 28) u58 58),(R u63 Z2390 63),Z3874⟩,⟨Z496,(R u91 Z1580 91),Z2798,Z4047⟩,⟨Z727,(R u101 Z1933 101),Z3187,Z727⟩,⟨(R u91 Z970 91),(R Z2169 u108 108),Z3606,(R u91 Z970 91)⟩⟩,⟨⟨Z288,(R u92 (R u91 Z1426 91) 92),(R Z2432 u127 127),Z3907⟩,⟨Z519,Z1730,(R u121 Z2933 121),Z4124⟩,⟨Z781,(R u101 Z1986 101),(R (R Z3311 u120 120) u127 127),Z781⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2310 101),Z3663,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1156 85),Z2348,Z3742⟩,⟨Z429,Z1513,(R u52 Z2553 52),Z3951⟩,⟨(R (R Z588 u28 28) u44 44),(R u100 Z1800 100),(R u121 Z2980 121),(R (R Z588 u28 28) u44 44)⟩,⟨Z810,Z2052,Z3410,Z810⟩⟩,⟨⟨(R u65 Z117 65),Z1220,Z2372,Z3823⟩,⟨Z471,Z1544,(R Z2644 u116 116),Z4017⟩,⟨Z678,(R u101 Z1889 101),(R u63 (R u57 Z3117 57) 63),Z678⟩,⟨(R Z906 u17 17),Z2135,Z3510,(R Z906 u17 17)⟩⟩,⟨⟨(R u100 Z176 100),(R u92 Z1328 92),(R u63 Z2398 63),Z3879⟩,⟨Z501,(R u91 Z1591 91),Z2806,Z4071⟩,⟨Z761,(R u101 Z1938 101),Z3205,Z761⟩,⟨(R u91 Z980 91),(R (R Z2194 u44 44) u59 59),Z3614,(R u91 Z980 91)⟩⟩,⟨⟨(R Z296 u69 69),(R u92 (R u91 Z1430 91) 92),(R (R Z2456 u44 44) u64 64),Z3915⟩,⟨Z539,(R u100 Z1750 100),(R u121 Z2937 121),Z4130⟩,⟨Z785,(R u101 Z1996 101),Z3317,Z785⟩,⟨(R u21 Z1080 21),(R u101 Z2317 101),Z3670,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1105 85),Z2330,Z3708⟩,⟨Z344,(R u85 Z1475 85),Z2464,Z3930⟩,⟨Z545,Z1756,(R u121 Z2942 121),Z4138⟩,⟨Z791,Z2009,Z3323,Z791⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1170 85),Z2358,Z3758⟩,⟨(R u65 Z443 65),Z1518,(R Z2589 u116 116),Z3959⟩,⟨(R Z613 u108 108),(R u100 Z1848 100),(R u121 (R u91 Z3029 91) 121),(R Z613 u108 108)⟩,⟨Z816,(R u57 Z2074 57),Z3433,Z816⟩⟩,⟨⟨(R u65 Z129 65),(R u121 (R u91 Z1265 91) 121),Z2382,Z3860⟩,⟨Z476,(R u63 Z1557 63),(R u52 Z2656 52),(R (R Z4030 u56 56) u120 120)⟩,⟨Z701,(R u37 Z1906 37),Z3158,Z701⟩,⟨Z929,(R (R Z2143 u44 44) u58 58),Z3525,Z929⟩⟩,⟨⟨(R u100 Z182 100),(R u92 (R u91 Z1375 91) 92),Z2412,Z3885⟩,⟨Z508,(R (R Z1629 u28 28) u64 64),(R (R (R Z2856 u117 117) u120 120) u127 127),Z4114⟩,⟨Z772,(R u37 Z1959 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z772⟩,⟨(R Z1010 u28 28),(R Z2220 u108 108),Z3620,(R Z1010 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1109 85),Z2340,Z3716⟩,⟨Z401,Z1496,(R Z2484 u108 108),Z3937⟩,⟨(R u91 Z550 91),Z1782,(R u121 Z2973 121),Z4145⟩,⟨Z796,(R Z2033 u36 36),Z3328,Z796⟩⟩,⟨⟨(R u65 Z71 65),Z1187,Z2365,Z3763⟩,⟨Z459,Z1530,(R Z2593 u116 116),Z3970⟩,⟨Z645,(R (R u100 Z1866 100) u108 108),Z3052,Z645⟩,⟨Z822,(R u121 Z2096 121),Z3441,Z822⟩⟩,⟨⟨Z149,Z1288,Z2387,Z3866⟩,⟨Z491,(R u63 Z1569 63),(R (R Z2776 u53 53) u56 56),Z4040⟩,⟨Z721,(R u37 Z1911 37),(R Z3183 u58 58),Z721⟩,⟨Z936,(R Z2166 u108 108),Z3569,Z936⟩⟩,⟨⟨(R u100 Z187 100),(R u92 (R u91 Z1423 91) 92),Z2421,Z3900⟩,⟨Z513,(R u92 Z1644 92),(R u121 Z2930 121),(R (R Z4120 u56 56) u120 120)⟩,⟨Z777,(R u37 Z1970 37),Z3302,Z777⟩,⟨(R u85 Z1060 85),(R u37 Z2287 37),Z3645,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1131 21),Z2344,Z3724⟩,⟨(R u1 Z408 1),Z1507,(R u121 Z2516 121),Z3944⟩,⟨(R u91 Z558 91),(R u100 Z1797 100),(R u121 Z2977 121),(R (R Z4162 u56 56) u120 120)⟩,⟨Z806,Z2046,Z3339,Z806⟩⟩,⟨⟨(R u1 Z99 1),Z1199,Z2369,Z3818⟩,⟨Z465,Z1540,Z2639,Z3974⟩,⟨Z660,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u63 (R u57 Z3106 57) 63),Z660⟩,⟨Z894,(R u121 Z2109 121),Z3488,Z894⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1312 u28 28) u58 58),Z2391,Z3875⟩,⟨Z497,(R u91 Z1584 91),Z2799,Z4068⟩,⟨Z747,(R u101 Z1934 101),Z3198,Z747⟩,⟨(R u91 Z971 91),Z2170,Z3608,(R u91 Z971 91)⟩⟩,⟨⟨Z290,(R u92 (R u91 Z1427 91) 92),(R Z2434 u127 127),Z3909⟩,⟨Z521,Z1732,(R u121 Z2934 121),Z4125⟩,⟨Z782,(R u101 Z1987 101),(R (R Z3312 u120 120) u127 127),Z782⟩,⟨Z1076,(R u101 Z2311 101),Z3665,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1159 85),Z2351,Z3746⟩,⟨(R u65 Z434 65),Z1514,(R u52 Z2557 52),Z3952⟩,⟨(R (R Z589 u28 28) u44 44),(R u100 Z1801 100),(R u121 Z2981 121),(R (R Z589 u28 28) u44 44)⟩,⟨Z811,(R u100 Z2055 100),Z3424,Z811⟩⟩,⟨⟨(R u65 Z118 65),Z1222,Z2373,Z3825⟩,⟨Z472,Z1545,(R Z2645 u116 116),Z4019⟩,⟨Z694,(R u101 Z1891 101),(R u63 (R u57 Z3118 57) 63),Z694⟩,⟨Z921,(R (R Z2138 u44 44) u58 58),Z3517,Z921⟩⟩,⟨⟨(R u100 Z177 100),Z1339,(R u63 Z2399 63),Z3880⟩,⟨Z503,(R u91 Z1596 91),(R u63 Z2823 63),Z4072⟩,⟨Z764,(R u101 Z1939 101),Z3207,Z764⟩,⟨(R u91 Z982 91),(R (R Z2195 u44 44) u59 59),Z3615,(R u91 Z982 91)⟩⟩,⟨⟨Z331,(R u92 Z1440 92),(R (R Z2458 u44 44) u64 64),Z3918⟩,⟨(R u91 Z541 91),(R u100 Z1752 100),(R u121 Z2938 121),Z4131⟩,⟨Z787,(R u101 Z1997 101),Z3318,Z787⟩,⟨(R u21 Z1081 21),(R u101 Z2320 101),Z3689,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1106 85),Z2332,Z3710⟩,⟨Z346,(R u85 Z1481 85),Z2477,Z3932⟩,⟨(R u91 Z546 91),Z1758,(R u121 Z2943 121),Z4139⟩,⟨Z793,Z2011,Z3325,Z793⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1171 85),Z2359,Z3759⟩,⟨(R u65 Z447 65),Z1519,(R Z2590 u116 116),Z3963⟩,⟨Z618,(R u100 Z1851 100),(R u121 Z3039 121),Z618⟩,⟨Z817,(R u57 Z2076 57),Z3434,Z817⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1271 121),Z2383,Z3861⟩,⟨Z478,Z1561,(R u52 Z2662 52),Z4031⟩,⟨Z705,(R u37 Z1907 37),(R (R Z3179 u58 58) u64 64),Z705⟩,⟨(R Z930 u81 81),Z2161,Z3563,(R Z930 u81 81)⟩⟩,⟨⟨(R u100 Z183 100),(R u91 Z1393 91),Z2413,Z3886⟩,⟨Z509,(R (R Z1631 u28 28) u64 64),(R u57 Z2924 57),Z4115⟩,⟨Z773,(R u37 Z1960 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z773⟩,⟨(R Z1038 u116 116),(R Z2221 u108 108),Z3632,(R Z1038 u116 116)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1111 85),Z2341,Z3718⟩,⟨Z403,Z1500,Z2485,Z3938⟩,⟨(R u91 Z554 91),Z1785,(R u121 Z2974 121),Z4146⟩,⟨Z797,(R (R Z2034 u36 36) u56 56),Z3331,Z797⟩⟩,⟨⟨Z87,Z1190,Z2366,Z3764⟩,⟨Z460,Z1533,Z2594,Z3971⟩,⟨Z647,(R (R u100 Z1867 100) u116 116),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z647⟩,⟨Z823,(R u121 Z2100 121),Z3449,Z823⟩⟩,⟨⟨Z152,(R Z1309 u28 28),(R u63 Z2388 63),Z3868⟩,⟨Z492,(R u63 Z1573 63),Z2796,Z4042⟩,⟨Z723,(R u37 Z1913 37),(R (R Z3184 u58 58) u64 64),Z723⟩,⟨(R u91 Z967 91),(R Z2167 u108 108),Z3570,(R u91 Z967 91)⟩⟩,⟨⟨Z188,(R u92 (R u91 Z1424 91) 92),Z2426,Z3901⟩,⟨Z516,Z1656,(R u121 Z2931 121),Z4121⟩,⟨Z778,(R u37 Z1972 37),Z3303,Z778⟩,⟨(R u85 Z1062 85),Z2299,Z3651,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1133 21),Z2345,Z3735⟩,⟨(R u1 Z417 1),Z1511,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3946⟩,⟨Z565,(R u100 Z1798 100),(R u121 Z2978 121),(R (R Z4163 u56 56) u120 120)⟩,⟨Z807,(R u100 Z2048 100),Z3341,Z807⟩⟩,⟨⟨(R u1 Z103 1),Z1214,Z2370,Z3820⟩,⟨Z469,Z1541,(R Z2641 u116 116),(R (R Z3977 u56 56) u120 120)⟩,⟨(R Z665 u69 69),(R u37 Z1879 37),(R u57 Z3111 57),(R Z665 u69 69)⟩,⟨Z897,(R Z2112 u97 97),Z3491,Z897⟩⟩,⟨⟨Z172,(R (R Z1314 u28 28) u58 58),(R u63 Z2392 63),Z3876⟩,⟨Z498,(R u91 Z1585 91),(R (R Z2802 u117 117) u120 120),Z4069⟩,⟨Z748,(R u101 Z1936 101),Z3199,Z748⟩,⟨Z972,(R (R Z2191 u44 44) u59 59),Z3611,Z972⟩⟩,⟨⟨Z291,(R u92 (R u91 Z1428 91) 92),Z2435,Z3910⟩,⟨(R Z533 u27 27),(R (R Z1735 u33 33) u36 36),(R u121 Z2935 121),Z4126⟩,⟨Z783,(R u101 Z1988 101),(R (R Z3314 u120 120) u127 127),Z783⟩,⟨(R u21 Z1077 21),(R u101 Z2313 101),Z3666,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1166 85),Z2353,Z3747⟩,⟨(R u65 Z437 65),Z1515,Z2560,Z3953⟩,⟨(R (R Z590 u28 28) u44 44),Z1811,(R u121 Z2982 121),(R (R Z590 u28 28) u44 44)⟩,⟨Z812,Z2064,Z3427,Z812⟩⟩,⟨⟨(R u65 Z126 65),Z1235,Z2374,Z3854⟩,⟨Z473,Z1546,Z2646,Z4023⟩,⟨Z697,(R u101 Z1895 101),(R u121 Z3137 121),Z697⟩,⟨Z924,(R (R Z2140 u44 44) u58 58),Z3519,Z924⟩⟩,⟨⟨Z178,(R u92 (R u91 Z1369 91) 92),(R u63 Z2401 63),Z3881⟩,⟨Z504,Z1606,(R u63 Z2824 63),(R (R Z4075 u56 56) u120 120)⟩,⟨Z766,(R u101 Z1941 101),Z3208,Z766⟩,⟨(R Z985 u81 81),(R Z2217 u108 108),Z3616,(R Z985 u81 81)⟩⟩,⟨⟨Z334,(R u92 Z1446 92),(R Z2459 u64 64),Z3922⟩,⟨Z542,(R u100 Z1753 100),(R u121 Z2939 121),Z4133⟩,⟨Z788,(R u101 Z1998 101),Z3319,Z788⟩,⟨(R u21 Z1083 21),(R u101 Z2322 101),Z3690,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1107 85),Z2333,Z3713⟩,⟨(R Z349 u69 69),(R u85 Z1490 85),(R Z2482 u108 108),Z3933⟩,⟨Z547,(R Z1763 u97 97),(R u121 Z2944 121),Z4141⟩,⟨Z794,Z2020,Z3326,Z794⟩⟩,⟨⟨(R u65 Z69 65),Z1180,Z2361,Z3760⟩,⟨(R u65 Z450 65),Z1521,(R Z2591 u116 116),Z3964⟩,⟨(R Z642 u5 5),(R u100 Z1857 100),(R u121 (R u91 Z3040 91) 121),(R Z642 u5 5)⟩,⟨Z818,(R u57 Z2080 57),Z3437,Z818⟩⟩,⟨⟨Z139,(R u121 (R u91 Z1274 91) 121),(R u63 Z2385 63),Z3863⟩,⟨Z479,(R u63 Z1562 63),Z2753,Z4032⟩,⟨Z706,(R u37 Z1908 37),(R (R Z3180 u58 58) u64 64),Z706⟩,⟨(R Z932 u81 81),(R Z2164 u108 108),Z3564,(R Z932 u81 81)⟩⟩,⟨⟨(R u100 Z185 100),(R u92 (R u91 Z1421 91) 92),Z2415,Z3896⟩,⟨Z511,(R (R Z1632 u28 28) u64 64),(R u57 Z2925 57),Z4116⟩,⟨Z775,(R u37 Z1961 37),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z775⟩,⟨(R u21 Z1046 21),Z2222,Z3635,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1112 85),Z2342,Z3719⟩,⟨Z404,Z1501,(R Z2486 u108 108),Z3940⟩,⟨(R u91 Z555 91),(R (R Z1788 u33 33) u36 36),(R u121 Z2975 121),(R (R Z4150 u56 56) u120 120)⟩,⟨Z804,(R u100 Z2042 100),Z3333,Z804⟩⟩,⟨⟨(R u1 Z90 1),Z1193,Z2367,Z3810⟩,⟨Z462,Z1536,(R u52 Z2600 52),Z3972⟩,⟨Z648,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R Z3099 u108 108) u116 116),Z648⟩,⟨Z824,(R u121 Z2102 121),Z3454,Z824⟩⟩,⟨⟨Z155,(R (R Z1310 u28 28) u58 58),Z2389,Z3873⟩,⟨Z495,(R Z1574 u27 27),Z2797,(R (R Z4046 u56 56) u120 120)⟩,⟨Z724,(R u101 Z1932 101),Z3186,Z724⟩,⟨Z968,Z2168,Z3598,Z968⟩⟩,⟨⟨Z284,(R u92 (R u91 Z1425 91) 92),(R Z2429 u127 127),Z3903⟩,⟨Z517,Z1712,(R u121 Z2932 121),Z4122⟩,⟨Z780,(R u101 Z1985 101),Z3306,Z780⟩,⟨(R u85 Z1066 85),(R u101 Z2304 101),Z3661,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1144 21),Z2346,Z3737⟩,⟨(R u1 Z421 1),Z1512,Z2541,Z3950⟩,⟨Z566,(R u100 Z1799 100),(R u121 Z2979 121),Z4165⟩,⟨Z808,(R u100 Z2050 100),Z3351,Z808⟩⟩,⟨⟨(R u65 Z116 65),Z1216,Z2371,Z3821⟩,⟨Z470,Z1542,(R Z2642 u116 116),Z3978⟩,⟨Z671,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3112 57),Z671⟩,⟨Z898,Z2117,Z3495,Z898⟩⟩,⟨⟨(R u100 Z174 100),(R u92 Z1325 92),(R u63 Z2394 63),Z3878⟩,⟨Z500,Z1587,(R (R Z2803 u117 117) u120 120),Z4070⟩,⟨Z751,(R u101 Z1937 101),Z3204,Z751⟩,⟨(R u91 Z979 91),(R (R Z2193 u44 44) u59 59),Z3613,(R u91 Z979 91)⟩⟩,⟨⟨Z293,(R u92 (R u91 Z1429 91) 92),Z2439,(R (R Z3914 u56 56) u120 120)⟩,⟨(R Z538 u27 27),(R u100 Z1749 100),(R u121 Z2936 121),(R (R Z4129 u56 56) u120 120)⟩,⟨Z784,(R u101 Z1995 101),(R (R Z3315 u120 120) u127 127),Z784⟩,⟨(R u21 Z1078 21),(R u101 Z2316 101),Z3668,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1167 85),Z2354,Z3749⟩,⟨(R u65 Z440 65),Z1516,Z2574,(R (R Z3957 u56 56) u120 120)⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1817 u97 97),(R u121 Z3027 121),(R (R Z591 u28 28) u44 44)⟩,⟨Z813,(R u57 Z2067 57),Z3428,Z813⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1242 57),Z2375,Z3858⟩,⟨Z474,Z1548,(R u52 Z2649 52),Z4024⟩,⟨Z698,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3138 121),Z698⟩,⟨Z925,(R (R Z2141 u44 44) u58 58),Z3521,Z925⟩⟩,⟨⟨Z179,(R u92 (R u91 Z1372 91) 92),(R u63 Z2402 63),Z3882⟩,⟨Z505,Z1609,(R (R Z2829 u53 53) u56 56),Z4076⟩,⟨Z770,Z1957,Z3209,Z770⟩,⟨Z989,(R Z2218 u108 108),Z3618,Z989⟩⟩,⟨⟨Z335,(R u21 Z1449 21),(R (R Z2460 u44 44) u64 64),Z3923⟩,⟨Z543,(R u100 Z1754 100),(R u121 Z2940 121),Z4134⟩,⟨Z789,(R u101 Z1999 101),Z3321,Z789⟩,⟨(R u21 Z1085 21),Z2325,Z3694,(R u21 Z1085 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
