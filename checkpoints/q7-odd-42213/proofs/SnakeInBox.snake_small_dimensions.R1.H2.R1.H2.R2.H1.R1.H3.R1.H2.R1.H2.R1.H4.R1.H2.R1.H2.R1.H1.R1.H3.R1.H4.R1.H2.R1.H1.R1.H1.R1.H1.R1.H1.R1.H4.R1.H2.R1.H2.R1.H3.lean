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
private def s2676425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490133) (lf 57349) (lf 57349)) (lf 53330676293663) (lf 106115557105825) (lf 15504023779)) (node (node (lf 11342520453) (lf 138548129792016) (lf 11342520453) (lf 11342520453)) (lf 1384489) (lf 7315497029) (lf 17248919729)) (node (node (lf 29138736029715) (lf 2031651) (lf 29138736029715) (lf 29138736029715)) (lf 35737416605713) (lf 8043744303020015894674) (lf 1711436585126035516)) (node (node (lf 1261021641035644936) (lf 125358687682646) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16845856923) (lf 139103322218715) (lf 3490073))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (lf 123705863954585) (lf 15369609413) (lf 6912794663)) (node (node (lf 112711552966797) (lf 15771828248) (lf 112711552966797) (lf 112711552966797)) (lf 1417379) (lf 7449747535) (lf 2007251)) (node (node (lf 99516339626131) (lf 138549740404776) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 1098999269653250196) (lf 9445872510601273245884)) (node (node (lf 102814874558611) (lf 138553766936676) (lf 102814874558611) (lf 102814874558611)) (lf 95507501207548606221221916) (lf 8265136760400524181660) (lf 3457321))) (node (node (node (lf 1543577607) (lf 3391859) (lf 1543577607) (lf 1543577607)) (lf 417827) (lf 15503843527) (lf 1007723)) (node (node (lf 113810124955783) (lf 16644276252) (lf 113810124955783) (lf 113810124955783)) (lf 7315365933) (lf 53331750412305) (lf 16712114357)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 9002857884217955877012) (lf 6376087635) (lf 3162371)) (node (lf 103914654638221) (lf 9298023808194401697964) (lf 6375989279) (lf 3424565))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (lf 125906229502117) (lf 647235) (lf 139104127590573)) (node (node (lf 7674638256168252850312) (lf 12080021539) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228243495) (lf 1843409) (lf 1024123)) (node (node (lf 10268893319) (lf 15435874371) (lf 10268893319) (lf 10268893319)) (lf 2039977) (lf 68725718605909) (lf 3178765)) (node (lf 122608365592719) (lf 106115691307167) (lf 53332689952801) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (lf 35736342732817) (lf 581699) (lf 7315693637)) (node (node (lf 11342651529) (lf 10939990040) (lf 11342651529) (lf 11342651529)) (lf 3288670245) (lf 14027432133) (lf 130857723101360)) (node (node (lf 15944596496389) (lf 98967321215016) (lf 15944596496389) (lf 15944596496389)) (lf 11879702697) (lf 12544200348022960848916) (lf 141304224719085)) (node (node (lf 10268876937) (lf 16644751446) (lf 10268876937) (lf 10268876937)) (lf 35738222026781) (lf 139103053766813) (lf 3293467))) (node (node (node (lf 10000343173) (lf 3424615) (lf 10000343173) (lf 10000343173)) (lf 88521223381137) (lf 15369543813) (lf 135805726941383)) (node (node (lf 1171471) (lf 10469269532) (lf 1171471) (lf 1171471)) (lf 1532079) (lf 7449731087) (lf 2023635)) (node (node (lf 99516339658901) (lf 116560312827956) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 1540282755446358038) (lf 1720442135247568958)) (node (node (lf 120409073901723) (lf 138553901154406) (lf 120409073901723) (lf 120409073901723)) (lf 103916399665309) (lf 53332690034775) (lf 3195179))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 1859747) (lf 15503777927) (lf 2056427)) (node (node (lf 927837191354310790) (lf 105563719991326) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906250925) (lf 15101206735) (lf 16443547861)) (node (node (lf 47830836387863) (lf 12885778496) (lf 47830836387863) (lf 47830836387863)) (lf 1368215) (lf 14832853203) (lf 3252619)) (node (lf 8117414157133615939724) (lf 35738356244511) (lf 123710025162911) (lf 3277117))) (node (node (node (lf 22541666164741) (lf 86871082516496) (lf 22541666164741) (lf 22541666164741)) (lf 8412526037914533249156) (lf 1679555) (lf 7449927727)) (node (node (lf 1812111379) (lf 1597475) (lf 1812111379) (lf 1812111379)) (lf 91277957943850287122137102) (lf 1728595) (lf 1007675)) (node (node (lf 118208171532435) (lf 2031811) (lf 118208171532435) (lf 118208171532435)) (lf 16711688361) (lf 68725987057749) (lf 3326223)) (node (lf 8191210140627843104910) (lf 1581121) (lf 1585320401457250336) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (lf 53328528744465) (lf 1728707) (lf 125909316706469)) (node (node (lf 42333143965709) (lf 10201096216) (lf 42333143965709) (lf 42333143965709)) (lf 11342766217) (lf 15906480325) (lf 1007699)) (node (node (lf 46730922074117) (lf 116559507521576) (lf 46730922074117) (lf 46730922074117)) (lf 11879686313) (lf 1531274456545656852) (lf 141304224522429)) (node (node (lf 17044376608787) (lf 15033262176) (lf 17044376608787) (lf 17044376608787)) (lf 35738221977629) (lf 139103322218701) (lf 3490077))) (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (lf 123708011454621) (lf 125908377182341) (lf 1108012517094375590)) (node (node (lf 9961593105863934074886) (lf 10469531676) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1417261) (lf 14966972615) (lf 2056371)) (node (node (lf 99516339626117) (lf 126455917625396) (lf 99516339626117) (lf 99516339626117)) (lf 33538661834773) (lf 999917328870719638) (lf 141304224751809)) (node (node (lf 51129237069845) (lf 16913358972) (lf 51129237069845) (lf 51129237069845)) (lf 106115557073053) (lf 53332690001951) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (lf 29139809902597) (lf 13356277897) (lf 13429720636300764741676)) (node (node (lf 82208726765350394861289480) (lf 123155906297886) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12684992653) (lf 123709085573265) (lf 16712130775)) (node (node (lf 10256524826167014998022) (lf 14227767363) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1581237) (lf 16846151899) (lf 3350935)) (node (lf 34636696870935) (lf 4362592287) (lf 1008928926708973774) (lf 3408193))) (node (node (node (lf 92918464454791) (lf 9664225296) (lf 92918464454791) (lf 92918464454791)) (lf 56627600613383) (lf 1794243) (lf 16040911023)) (node (node (lf 10403094675) (lf 14362001443) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 6107619411) (lf 1135045110511911098)) (node (node (lf 14429708439) (lf 123159530176596) (lf 14429708439) (lf 14429708439)) (lf 4094124059) (lf 68725987057693) (lf 3522833)) (node (lf 18144022470681) (lf 1441187619047702576) (lf 141302345474209) (lf 3293515)))) (node (node (node (node (lf 873787397950718084) (lf 3318163) (lf 873787397950718084) (lf 873787397950718084)) (lf 88521357631633) (lf 55531042021381) (lf 1099004218327990436)) (node (node (lf 95118293082253) (lf 123155503644696) (lf 95118293082253) (lf 95118293082253)) (lf 876591) (lf 8707854109071898083468) (lf 1666398938913718322)) (node (node (lf 46732801187861) (lf 126455112319016) (lf 46732801187861) (lf 46732801187861)) (lf 11879653521) (lf 990909030104334484) (lf 9445872513900345131196)) (node (node (lf 10404369013426366930962) (lf 126459138850916) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723839311901) (lf 121510330736797) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (lf 7084274890716363292816) (lf 47834057990151) (lf 24160026664)) (node (node (lf 113809185431687) (lf 125354795368476) (lf 113809185431687) (lf 113809185431687)) (lf 7315267629) (lf 14966972559) (lf 9224480056518695862450)) (node (node (lf 6641530511650192507012) (lf 138550545711156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387137825643986964) (lf 9076798001593970114710) (lf 17249018081)) (node (lf 85837127663781805736230924) (lf 139100905971885) (lf 52232909938719) (lf 3227955))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (lf 88255274414894044026257412) (lf 114362498449544) (lf 16980484301)) (node (node (lf 6493974569610265067656) (lf 16644292638) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433647) (lf 14027432081) (lf 2023639)) (node (node (lf 118207768879251) (lf 15033172035) (lf 118207768879251) (lf 118207768879251)) (lf 1581225) (lf 1810525) (lf 3547567)) (node (lf 122606352326811) (lf 12953575611) (lf 1004422578034032798) (lf 3522881))) (node (node (node (lf 84122371432581) (lf 125353990062096) (lf 84122371432581) (lf 84122371432581)) (lf 11745419399) (lf 6241787981) (lf 16040960209)) (node (node (lf 14161240211) (lf 15302156388) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 14295916691) (lf 1711436586065690684)) (node (node (lf 18143619768341) (lf 15772319828) (lf 18143619768341) (lf 18143619768341)) (lf 12685107355) (lf 68725718491165) (lf 3375385)) (node (lf 18144022437905) (lf 12953575601) (lf 9445746397716005126304) (lf 3293521))))) (node (node (node (node (node (lf 548869) (lf 3539285) (lf 548869) (lf 548869)) (lf 18143888220177) (lf 12953460897) (lf 8634112179769926238370)) (node (node (lf 92919001391241) (lf 85772107743256) (lf 92919001391241) (lf 92919001391241)) (lf 22542605918217) (lf 5167947789) (lf 17248690353)) (node (node (lf 46730922074131) (lf 2031779) (lf 46730922074131) (lf 46730922074131)) (lf 35737416572945) (lf 1744981) (lf 141304224768237)) (node (node (lf 1261025489527685128) (lf 126458199326806) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 9224227824150620029082) (lf 123709890977949) (lf 3522841))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (lf 106113677910161) (lf 13758931077) (lf 61029808365639)) (node (node (lf 918820095555379332) (lf 16644243480) (lf 918820095555379332) (lf 918820095555379332)) (lf 1532077) (lf 5436465167) (lf 2007219)) (node (node (lf 117108525670547) (lf 105565196386356) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 1761367) (lf 210014909087838)) (node (node (lf 120407060603027) (lf 15435915366) (lf 120407060603027) (lf 120407060603027)) (lf 95509714816837451367415836) (lf 9298167940976811278492) (lf 3506473))) (node (node (node (lf 4764803079) (lf 3506547) (lf 4764803079) (lf 4764803079)) (lf 811043) (lf 13893165191) (lf 1941739)) (node (node (lf 113811198828687) (lf 138548935098396) (lf 113811198828687) (lf 113811198828687)) (lf 11879686309) (lf 53331750395921) (lf 16980549861)) (node (node (lf 17044108140563) (lf 123158187999296) (lf 17044108140563) (lf 17044108140563)) (lf 1466535) (lf 6376087579) (lf 3187075)) (node (lf 6936696433977169445004) (lf 9298023808194401697948) (lf 123710025195735) (lf 3506485))) (node (node (node (lf 13745036271623) (lf 3539327) (lf 13745036271623) (lf 13745036271623)) (lf 125906229436549) (lf 745551) (lf 9298226494919463764140)) (node (node (lf 7674638256168252833928) (lf 12080930868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243471) (lf 15101206673) (lf 8389615707)) (node (node (lf 118207768879239) (lf 15436636262) (lf 118207768879239) (lf 118207768879239)) (lf 2039961) (lf 51133398294557) (lf 3326221)) (node (lf 7010483411371519295630) (lf 12819325087) (lf 1585320401457348688) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (lf 53328528777233) (lf 680003) (lf 7315693605)) (node (node (lf 6198790635083801870468) (lf 92369177608216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288670217) (lf 14832771277) (lf 1153052362329948336)) (node (node (lf 29139004497941) (lf 105564391079976) (lf 29139004497941) (lf 29139004497941)) (lf 12953460911) (lf 1531274456545771540) (lf 141304224719069)) (node (node (lf 10805780617) (lf 138552827412566) (lf 10805780617) (lf 10805780617)) (lf 68723839311931) (lf 123709890928845) (lf 3326235))) (node (node (node (lf 11074084997) (lf 3228009) (lf 11074084997) (lf 11074084997)) (lf 123705863938201) (lf 125908377247941) (lf 131407143297191)) (node (node (lf 17043571204103) (lf 92369446043676) (lf 17043571204103) (lf 17043571204103)) (lf 1925295) (lf 14027448519) (lf 2023603)) (node (node (lf 117108525703317) (lf 117659824472116) (lf 117108525703317) (lf 117108525703317)) (lf 1532083) (lf 1540278906820018198) (lf 210014103650366)) (node (node (lf 981886983818403986) (lf 2031723) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021045) (lf 6510338139) (lf 3244331))) (node (node (node (lf 79187223900077411688054791) (lf 3219847) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1351717) (lf 127008023109831) (lf 1941613)) (node (node (lf 26939175837705) (lf 10603749406) (lf 26939175837705) (lf 26939175837705)) (lf 12684992677) (lf 1712335) (lf 16443547829)) (node (node (lf 47830433718279) (lf 15772155968) (lf 47830433718279) (lf 47830433718279)) (lf 2023575) (lf 16846135515) (lf 3260675)) (node (lf 8117414155484147122316) (lf 4362592315) (lf 123710025097375) (lf 3211583))) (node (node (node (lf 22541666230281) (lf 92368640737296) (lf 22541666230281) (lf 22541666230281)) (lf 1368103) (lf 1794253) (lf 7449731119)) (node (node (lf 1812127763) (lf 1597603) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 5839167571) (lf 16980599003)) (node (node (lf 14429642899) (lf 16912449603) (lf 14429642899) (lf 14429642899)) (lf 16711491737) (lf 53332555767837) (lf 3440913)) (node (lf 8191210140627843072142) (lf 35738356260913) (lf 1585320401323032608) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (lf 53330676293657) (lf 1859779) (lf 1099008066820260036)) (node (node (lf 9887797121270329483268) (lf 13087473688) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318121808009) (lf 13758931085) (lf 1007667)) (node (node (lf 46732801155093) (lf 117659019165736) (lf 46732801155093) (lf 46732801155093)) (lf 12953460909) (lf 121510330785989) (lf 139104664527069)) (node (node (lf 32437673631771) (lf 15772418144) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311925) (lf 123709890863261) (lf 3522845))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (lf 123705863905425) (lf 8412670172895966150788) (lf 1108016365720617126)) (node (node (lf 9961593105864873598982) (lf 116558702215196) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3288703013) (lf 16040714439) (lf 1859795)) (node (node (lf 117108525670533) (lf 12080472116) (lf 117108525670533) (lf 117108525670533)) (lf 11363464594523139899412) (lf 1108007568553951382) (lf 17249050849)) (node (node (lf 51131384569869) (lf 16913465468) (lf 51131384569869) (lf 51131384569869)) (lf 139101174472877) (lf 6510338127) (lf 3359023))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (lf 55528894308389) (lf 14027382921) (lf 16980484325)) (node (node (lf 82209907429036952849072136) (lf 125354929586206) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906349229) (lf 14027448465) (lf 2040055)) (node (node (lf 10256777031044682629126) (lf 14228676692) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1482921) (lf 14967070875) (lf 3416479)) (node (lf 86441664369572614550798358) (lf 4228341791) (lf 1008928926708973726) (lf 3440961))) (node (node (node (lf 9731907719) (lf 116557896908816) (lf 9731907719) (lf 9731907719)) (lf 11745435815) (lf 1053962173398220994) (lf 16040714415)) (node (node (lf 12013707411) (lf 14362632278) (lf 12013707411) (lf 12013707411)) (lf 12819226767) (lf 5839151123) (lf 2072701)) (node (node (lf 14429642887) (lf 125358553464916) (lf 14429642887) (lf 14429642887)) (lf 4228341811) (lf 68725718556749) (lf 3211543)) (node (lf 18144022470673) (lf 1441187619047702560) (lf 1153045214564942032) (lf 3342667)))) (node (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (lf 106113677910173) (lf 11953868503918561476612) (lf 1099008066820014244)) (node (node (lf 112710479126669) (lf 125354526933016) (lf 112710479126669) (lf 112710479126669)) (lf 876603) (lf 1695823) (lf 2023669)) (node (node (lf 46732801122309) (lf 11275165736) (lf 46732801122309) (lf 46732801122309)) (lf 12953460881) (lf 1098999269653364884) (lf 9445872513900345000124)) (node (node (lf 87421711769747) (lf 15301697636) (lf 87421711769747) (lf 87421711769747)) (lf 33538661785629) (lf 139103053717661) (lf 3375401))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8265006124671490523280) (lf 56630687883271) (lf 893035)) (node (node (lf 96217938927759) (lf 126454307012636) (lf 96217938927759) (lf 96217938927759)) (lf 3020201997) (lf 16040714383) (lf 16980582645)) (node (node (lf 7822122132367603810436) (lf 12885450816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387141674136010772) (lf 1794139) (lf 17249018049)) (node (lf 121506572230805) (lf 139100905971869) (lf 6376087583) (lf 3309875))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (lf 125905692598437) (lf 13289160840) (lf 16980484269)) (node (node (lf 7674566190327676371080) (lf 138549069316126) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228259887) (lf 15101206733) (lf 17249018101)) (node (node (lf 87421443301511) (lf 15033983072) (lf 87421443301511) (lf 87421443301511)) (lf 1581209) (lf 53332555817045) (lf 3358983)) (node (lf 122606352326807) (lf 106115691405471) (lf 1843297) (lf 3547567))) (node (node (node (lf 92918464454789) (lf 126453501706256) (lf 92918464454789) (lf 92918464454789)) (lf 15503581351) (lf 7315529805) (lf 17248936145)) (node (node (lf 7748434236364146507923) (lf 15436374118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622121) (lf 14698602707) (lf 1711436586065559612)) (node (node (lf 13745439023113) (lf 16644735060) (lf 13745439023113) (lf 13745439023113)) (lf 12819325083) (lf 105181121531399715726917660) (lf 3408153)) (node (lf 35736342749209) (lf 12953559217) (lf 1153045214564843680) (lf 3375445))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35736342732825) (lf 9445602264933595480224) (lf 1876069)) (node (node (lf 10268844169) (lf 86871619387416) (lf 10268844169) (lf 10268844169)) (lf 3288670247) (lf 7315628109) (lf 140753462198480)) (node (node (lf 29139004465171) (lf 16912449571) (lf 29139004465171) (lf 29139004465171)) (lf 11215841098488869093392) (lf 51132995510293) (lf 141304224768221)) (node (node (lf 1261025489527668744) (lf 14362173526) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1548349) (lf 139103053766869) (lf 3244315))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (lf 123705863954577) (lf 15369674949) (lf 13208364209366475784230)) (node (node (lf 918828892453732493) (lf 138548666662936) (lf 918828892453732493) (lf 918828892453732493)) (lf 1925293) (lf 6375989319) (lf 2056439)) (node (node (lf 117110136283283) (lf 12080144436) (lf 117110136283283) (lf 117110136283283)) (lf 11289668610479358230546) (lf 52232641372183) (lf 210014909087806)) (node (node (lf 120409073885339) (lf 15772467302) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 9298154428528259072156) (lf 3522857))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (lf 1351843) (lf 15503909063) (lf 1958123)) (node (node (lf 783713206245908614) (lf 92369580261406) (lf 783713206245908614) (lf 783713206245908614)) (lf 12685025453) (lf 1513262256791076940) (lf 16980549845)) (node (node (lf 47830433718291) (lf 125357211287616) (lf 47830433718291) (lf 47830433718291)) (lf 1564839) (lf 104576584825608357357961242) (lf 3195139)) (node (lf 8117288054694580748428) (lf 9298023808193998979228) (lf 123710025195679) (lf 3522869))) (node (node (node (lf 22541666164743) (lf 83572547584016) (lf 22541666164743) (lf 22541666164743)) (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 1957999)) (node (node (lf 1204243) (lf 12885426211) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 1712273) (lf 8389615675)) (node (node (lf 14429659287) (lf 1597547) (lf 14429659287) (lf 14429659287)) (lf 12148088985) (lf 68725718605853) (lf 3211535)) (node (lf 8191075032088930599054) (lf 12819226783) (lf 1585320401457348640) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (lf 53330676293661) (lf 1614019) (lf 6778560549)) (node (node (lf 15944059559941) (lf 98966247473176) (lf 15944059559941) (lf 15944059559941)) (lf 10920688686960707141640) (lf 15906513101) (lf 140753461969072)) (node (node (lf 46731190542357) (lf 11274838056) (lf 46731190542357) (lf 46731190542357)) (lf 11879702673) (lf 1531270608053633044) (lf 141304224719037)) (node (node (lf 720660063086346376) (lf 125359358771296) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570860085) (lf 139103322218709) (lf 3391773))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (lf 106113677893777) (lf 117111747289221) (lf 1108016365720846534)) (node (node (lf 25840603766799) (lf 98966515908636) (lf 25840603766799) (lf 25840603766799)) (lf 1532067) (lf 14966989007) (lf 2056419)) (node (node (lf 117108257235077) (lf 123157382692916) (lf 117108257235077) (lf 117108257235077)) (lf 1466515) (lf 1540282755446259734) (lf 17249050873)) (node (node (lf 981886983952621714) (lf 2031851) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021021) (lf 53332690001999) (lf 3260715))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (lf 29140078370853) (lf 127008023044231) (lf 68726792429645)) (node (node (lf 44532435656713) (lf 116558836432926) (lf 44532435656713) (lf 44532435656713)) (lf 11611185293) (lf 14027448465) (lf 16443416757)) (node (node (lf 47830836371475) (lf 16644571200) (lf 47830836371475) (lf 47830836371475)) (lf 12819161239) (lf 14832853147) (lf 3293443)) (node (lf 8117414157133615890572) (lf 35738356146207) (lf 122610245099679) (lf 3350935))) (node (node (node (lf 9740061023700435124228) (lf 98965710602256) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 25841275035655) (lf 1695939) (lf 13503516619794991923246)) (node (node (lf 5570224147) (lf 14227767331) (lf 5570224147) (lf 5570224147)) (lf 16040468655) (lf 6107603027) (lf 16980598971)) (node (node (lf 10671546503) (lf 16913031292) (lf 10671546503) (lf 10671546503)) (lf 1116998272785121432) (lf 68725987057741) (lf 3457297)) (node (lf 8191210140077751713934) (lf 35738356260897) (lf 123710025113761) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (lf 53330676293649) (lf 1613893) (lf 1099008066820260004)) (node (node (lf 9887797121271134789636) (lf 116558433779736) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11342749833) (lf 15906611405) (lf 811091)) (node (node (lf 29139004465157) (lf 123156577386536) (lf 29139004465157) (lf 29139004465157)) (lf 11879686289) (lf 121510330671253) (lf 139104664527037)) (node (node (lf 50029859676187) (lf 16644833376) (lf 50029859676187) (lf 50029859676187)) (lf 35738221912093) (lf 139103322218653) (lf 3359007))) (node (node (node (lf 11074183301) (lf 3162479) (lf 11074183301) (lf 11074183301)) (lf 123708011454617) (lf 1630279) (lf 6913040425)) (node (node (lf 87420906365063) (lf 117658213859356) (lf 87420906365063) (lf 87420906365063)) (lf 4094042157) (lf 13893165199) (lf 1859763)) (node (node (lf 117110136348821) (lf 15772057652) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136125476) (lf 1108003719927611542) (lf 17249050817)) (node (lf 85837127537679366701088780) (lf 139101174472861) (lf 6510338079) (lf 3178801))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (lf 55528894341157) (lf 13960265924) (lf 15906676941)) (node (node (lf 82209907429036952849055752) (lf 126454441230366) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906218125) (lf 15101206733) (lf 16577781975)) (node (node (lf 87421443301523) (lf 14362001475) (lf 87421443301523) (lf 87421443301523)) (lf 1482905) (lf 14698569883) (lf 3449251)) (node (lf 86441664369572614550798350) (lf 4228243487) (lf 1008928926708908190) (lf 3473729))) (node (node (node (lf 10268778631) (lf 117657408552976) (lf 10268778631) (lf 10268778631)) (lf 11342766215) (lf 1679437) (lf 1076488969238724782)) (node (node (lf 14161191059) (lf 15033172003) (lf 14161191059) (lf 14161191059)) (lf 16040583343) (lf 14430150867) (lf 68726792364093)) (node (node (lf 7895918115861830975622) (lf 126458065109076) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4228341787) (lf 51132995575837) (lf 3277079)) (node (lf 35736342749213) (lf 1441187619047604256) (lf 1013431976714698912) (lf 3178833)))) (node (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (lf 123705863954589) (lf 11953940561512599404548) (lf 1892455)) (node (node (lf 95118293049477) (lf 126454038577176) (lf 95118293049477) (lf 95118293049477)) (lf 10994736881380318609442) (lf 5436465223) (lf 2056437)) (node (node (lf 86321931657363) (lf 15771959336) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 1098995421161226388) (lf 9445872513899808129212)) (node (node (lf 102815008792731) (lf 15772450916) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810925) (lf 139103053652125) (lf 3408169))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 1335331) (lf 12027736546106338197510) (lf 909419)) (node (node (lf 113810124972175) (lf 10469859356) (lf 113810124972175) (lf 113810124972175)) (lf 7315234853) (lf 8781650092566125265038) (lf 16712114405)) (node (node (lf 7822230220957885309074) (lf 13087801408) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12685058213) (lf 6376104027) (lf 17248821441)) (node (lf 103914386186381) (lf 139100905906333) (lf 6376054863) (lf 3375413))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (lf 125906229469349) (lf 13960265864) (lf 15906480301)) (node (node (lf 7674638247921714299016) (lf 11274616867) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288719375) (lf 123709085556881) (lf 140754200477940)) (node (node (lf 10671562903) (lf 15301640259) (lf 10671562903) (lf 10671562903)) (lf 2040001) (lf 68725987057755) (lf 3383707)) (node (lf 122606218076311) (lf 12953575599) (lf 53332690051153) (lf 3178821))) (node (node (node (lf 9731907717) (lf 9664552976) (lf 9731907717) (lf 9731907717)) (lf 15503515783) (lf 5436448781) (lf 17248936113)) (node (node (lf 1220629) (lf 1335403) (lf 1220629) (lf 1220629)) (lf 35737416622097) (lf 14430134419) (lf 14020088513050138345532)) (node (node (lf 10330320810210796666888) (lf 138552693194836) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16845889723) (lf 105181121517887267174711324) (lf 3424537)) (node (lf 53328528793625) (lf 12953559201) (lf 1153045214430625952) (lf 3391829))))) (node (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (lf 53328528777241) (lf 565315) (lf 59930162520133)) (node (node (lf 11342585993) (lf 10200834072) (lf 11342585993) (lf 11342585993)) (lf 26940786647049) (lf 7315496973) (lf 140753462198448)) (node (node (lf 46732801122323) (lf 16912769148) (lf 46732801122323) (lf 46732801122323)) (lf 11215908654132681342992) (lf 1531274456545771588) (lf 139105067180253)) (node (node (lf 10805780629) (lf 15772336214) (lf 10805780629) (lf 10805780629)) (lf 35738222026805) (lf 121510733455517) (lf 3277083))) (node (node (node (lf 9463472261) (lf 3391845) (lf 9463472261) (lf 9463472261)) (lf 123708011454623) (lf 14295801989) (lf 127008828350631)) (node (node (lf 918828892453707908) (lf 86871887822876) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433763) (lf 7449731143) (lf 2023651)) (node (node (lf 86321931657349) (lf 13087703092) (lf 86321931657349) (lf 86321931657349)) (lf 1482931) (lf 1540282755446358086) (lf 210014908956734)) (node (node (lf 102815008776339) (lf 16644882534) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472891) (lf 1826911) (lf 3162411))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (lf 1368227) (lf 14430036103) (lf 1925347)) (node (node (lf 927837190414786694) (lf 98966650126366) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686285) (lf 1513254010252525584) (lf 16980549813)) (node (node (lf 17044108140551) (lf 126456722931776) (lf 17044108140551) (lf 17044108140551)) (lf 2023615) (lf 14967087323) (lf 3227907)) (node (lf 8117414157133615939732) (lf 1564735) (lf 123710025162959) (lf 3178813))) (node (node (node (lf 13745036271621) (lf 85771570872336) (lf 13745036271621) (lf 13745036271621)) (lf 8412490009117514285188) (lf 1695949) (lf 7449927759)) (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (lf 7449468943) (lf 15101206673) (lf 1007707)) (node (node (lf 10671546515) (lf 2031683) (lf 10671546515) (lf 10671546515)) (lf 16711590041) (lf 53332555767885) (lf 3244303)) (node (lf 8191210140627843104918) (lf 864796144299262110) (lf 12986944728738600452128) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (lf 35736342700049) (lf 1630403) (lf 13134568224772871192612)) (node (node (lf 24740957921293) (lf 105563317338136) (lf 24740957921293) (lf 24740957921293)) (lf 11342766245) (lf 14832738501) (lf 140753327751344)) (node (node (lf 29138736029701) (lf 13087604776) (lf 29138736029701) (lf 29138736029701)) (lf 97318390276241) (lf 12544200348022960848916) (lf 141304224653533)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (lf 35738221977645) (lf 123709890928797) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3178861) (lf 10000375941) (lf 10000375941)) (lf 123705863938193) (lf 125907840311429) (lf 1108016365720846502)) (node (node (lf 9961593097067841052678) (lf 105563585773596) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 1053944579064430754) (lf 16040730831) (lf 2056403)) (node (node (lf 117110136316053) (lf 125356405981236) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 1108007568553951430) (lf 141304224751841)) (node (node (lf 1286173) (lf 16912449643) (lf 1286173) (lf 1286173)) (lf 139101174472885) (lf 6510338135) (lf 3309867))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (lf 55528357437477) (lf 8486466157489704943750) (lf 68726792429613)) (node (node (lf 44533509398537) (lf 117658348077086) (lf 44533509398537) (lf 44533509398537)) (lf 15906218149) (lf 15101206735) (lf 16712130791)) (node (node (lf 47830836371463) (lf 138551351017536) (lf 47830836371463) (lf 47830836371463)) (lf 1107989973884518550) (lf 14967070931) (lf 3326211)) (node (lf 1302559) (lf 4362592303) (lf 122609976598687) (lf 3375425))) (node (node (node (lf 84122371432583) (lf 105562780467216) (lf 84122371432583) (lf 84122371432583)) (lf 56628003282983) (lf 1794255) (lf 16040911055)) (node (node (lf 10134659219) (lf 14228414548) (lf 10134659219) (lf 10134659219)) (lf 11745419407) (lf 5704933395) (lf 16846119099)) (node (node (lf 118208171532423) (lf 117661971955796) (lf 118208171532423) (lf 118208171532423)) (lf 4228358203) (lf 53332555702301) (lf 3490065)) (node (lf 1318945) (lf 11806208975238779502624) (lf 141302345474257) (lf 3260747)))) (node (node (node (node (lf 1597587) (lf 3342685) (lf 1597587) (lf 1597587)) (lf 88521357631641) (lf 55531042086981) (lf 1062975421309026468)) (node (node (lf 86321394720901) (lf 117657945423896) (lf 86321394720901) (lf 86321394720901)) (lf 385069) (lf 15906480269) (lf 679987)) (node (node (lf 46731190509573) (lf 125355600674856) (lf 46731190509573) (lf 46731190509573)) (lf 12953460905) (lf 1098999269653364932) (lf 9445872513900345131228)) (node (node (lf 10404224882845128286226) (lf 138553498501216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723839311917) (lf 139103053717709) (lf 3522847))) (node (node (node (lf 13221666949) (lf 3211631) (lf 13221666949) (lf 13221666949)) (lf 123708011454609) (lf 56630687948871) (lf 24160026724)) (node (node (lf 96216999387271) (lf 123155772080156) (lf 96216999387271) (lf 96216999387271)) (lf 3288702989) (lf 16040845519) (lf 1728691)) (node (node (lf 117110136283269) (lf 16644472884) (lf 117110136283269) (lf 117110136283269)) (lf 1387141674136125460) (lf 1108007568553853078) (lf 141304224555201)) (node (lf 85837127663781805736280084) (lf 103915996946589) (lf 6376087639) (lf 3211569))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (lf 55528894275589) (lf 114362498449544) (lf 15906676909)) (node (node (lf 97317584773257) (lf 10604077086) (lf 97317584773257) (lf 97317584773257)) (lf 8707709976289488437388) (lf 1712333) (lf 2023655)) (node (node (lf 10268893331) (lf 14362894422) (lf 10268893331) (lf 10268893331)) (lf 2039989) (lf 9224371956933029675162) (lf 3514795)) (node (lf 86441664369572614550765582) (lf 11732417495893935505438) (lf 1008928926440472734) (lf 3506497))) (node (node (node (lf 11342520455) (lf 123154966773776) (lf 11342520455) (lf 11342520455)) (lf 15503532199) (lf 5436448837) (lf 17248936173)) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (lf 16040452239) (lf 14698586323) (lf 1711436586065690716)) (node (node (lf 1253401) (lf 14227955796) (lf 1253401) (lf 1253401)) (lf 12819341499) (lf 68725718556701) (lf 3326231)) (node (lf 53328528793629) (lf 1441187618913386528) (lf 1153045214564941984) (lf 3211601)))) (node (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (lf 88521357598865) (lf 14295867589) (lf 7449927751)) (node (node (lf 112710479093893) (lf 10201423896) (lf 112710479093893) (lf 112710479093893)) (lf 1433773) (lf 6376005711) (lf 2007267)) (node (node (lf 117108257235091) (lf 16644374568) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 9003002017000365523092) (lf 9335178535360133824700)) (node (node (lf 120407194837147) (lf 16644866148) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810909) (lf 9298167940976811344076) (lf 3424553))) (node (node (node (lf 1006706695) (lf 3359091) (lf 1006706695) (lf 1006706695)) (lf 303139) (lf 14430101703) (lf 876643)) (node (node (lf 96217938911367) (lf 15771861020) (lf 96217938911367) (lf 96217938911367)) (lf 4094009357) (lf 1712209) (lf 16712114389)) (node (node (lf 7822230220957885309060) (lf 116561118134336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148056213) (lf 6241869851) (lf 1157563659344150720)) (node (lf 121506572230797) (lf 7084401006900703232156) (lf 6376054815) (lf 3391797))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125905424130181) (lf 13960249480) (lf 139104127590605)) (node (node (lf 7674638256168252850316) (lf 11275624488) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449485359) (lf 14027432081) (lf 2056315)) (node (node (lf 118208171548823) (lf 15302418532) (lf 118208171548823) (lf 118208171548823)) (lf 1384601) (lf 53332555816989) (lf 3178761)) (node (lf 105014032031887) (lf 12953575583) (lf 53332690051105) (lf 3227973))) (node (node (node (lf 10268778629) (lf 16644177936) (lf 10268778629) (lf 10268778629)) (lf 8486285992611741450374) (lf 6241755205) (lf 17248919761)) (node (node (lf 15944596496403) (lf 1925283) (lf 15944596496403) (lf 15944596496403)) (lf 35737416605737) (lf 14698569875) (lf 14020088513050138345532)) (node (node (lf 1261025489527685140) (lf 123159664394326) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12550824091) (lf 123709890978005) (lf 3473689)) (node (lf 35736342749201) (lf 17248559293) (lf 6913040483) (lf 3424597))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26d621b85ad0a4d 0xe4438f859b1181 0x211c40f49b7870a 0x5fc2f289b98efa) (w 0x1c9a4ddc1130ad2 0x13ac29449bd8dc2 0xb2c16681c2937f 0x1bdc34885068387)) (q (w 0x270e34887269383 0x14b2413c851104d 0x60c3bc875d100a 0x1c8434e871c938b) (w 0x1c862d8852c8e3b 0x20124e3c113066d 0x214442749c990b6 0x1bdc4e6c81d1397))) (q (q (w 0x15b44e8c5e5139f 0x1a400249d38c9a 0x1a7c30d49d580ca 0x1ad431746178c2e) (w 0x2e406e461b8d56 0x1de205cc473014e 0x276629489d79392 0x624edc6970a51)) (q (w 0x145c28d80370246 0x1484350851893bb 0x1486357851a8a33 0x21624efc4eb0a15) (w 0x278e42689e190b6 0x14c629886a90a6d 0x147229bc5c7087e 0x279e09b89e5884e)))) (q (q (q (w 0xe444f4c10b066d 0xcac0d549eb8d2e 0x52439041ab865a 0x1d7442c872a8e43) (w 0x1b0436389b293db 0xf6c1f082ae93df 0xf86428878c87b7 0x20143c6c85b0ff5)) (q (w 0x2364113894c93e3 0x27c429349f3932a 0x1f04423878e93eb 0x1f42199c3330372) (w 0x212c3f549f790a2 0x2cc232876513f3 0x17ca000c0030002 0x216c40d400389c2))) (q (q (w 0x17a44fdc8590167 0x1d7441f869893fb 0x27fe35d86dc907f 0x247a500c6bf0db9) (w 0x1c9a1b2c36506ce 0x280e3e7875d10b2 0x179a502c8470f81 0x21643914a07903a)) (q (w 0x21443fe4a098eba 0x2012506c81d1417 0x283e29380b38166 0x18c2508c9ed1035) (w 0x208c4104a13888a 0x1efa50bc7d7142b 0x111429a4a1993ee 0x287637087229437))))) (q (q (q (q (w 0x1e3c50fc8470ffd 0xce2510c1b90a1e 0x288e40087570f86 0x1c8a512c5c90a65) (w 0x21243e34a278d22 0x28a63ab88608f8f 0x1ff43a9881d0bd5 0x28b64fe87269457)) (q (w 0x1c92517c41f0a2d 0xdac49b4a318dc2 0x14221b2c3651212 0x111c298450989d6) (w 0x28d642d87ce9467 0xfd251bc4e108b9 0x28e642c875d0f9e 0x1dcc0a84a3b8e4a))) (q (q (w 0x150c29f85e682a3 0x150e10b81e28a7f 0x1dce3e98a050675 0x107c28c4a3d87de) (w 0x290610b81e4947f 0x17a2521c4e10bf9 0x1c8a522c753103a 0x4bc4844a478d26)) (q (w 0x1aec49c4a499222 0x194c38e4a4b8d82 0x1e463ab8790949b 0x293e35d86c512f5) (w 0x11943d788190fe1 0x1aec49b4a51853a 0x111c00c4a538d8e 0xa743a887b094ab)))) (q (q (q (w 0x295e27a851a8f63 0x29661dd86c70e35 0x63252dc6ed055d 0x1b1428d4a5d842e) (w 0x16642394a5f8b36 0x122422e4a618b0e 0x1d443bb448988b6 0x298e42887be8eef)) (q (w 0x25a648189690031 0x1c72532c6a10e35 0x29a62ce8a678cb2 0x29ae40088230f85) (w 0x14d2511ca230a19 0x48c28c4a6d888e 0x18ca537c41f0b32 0x28d442c4a718dae))) (q (q (w 0x29d651c872a94e7 0x2002515ca2b0a21 0x103c52a4a779046 0x8ac10b88d094ab) (w 0x29ee373872694f3 0x1ccc27086530d09 0x29fe349872694fb 0x1432540c5910be5)) (q (w 0x1ebc14e4a838d2e 0x2a162ac85fc8f5f 0x1a12543c4b30ce9 0x123c2394a898922) (w 0x17ec2fe84b10a8e 0x2a3635187169517 0x2a3e27f81a30aad 0x2a4639386930671)))))) (q (q (q (q (q (w 0x2a4e32d83110d1d 0x201442c89c30a51 0x15c40dc4a958eba 0x2a665028852952f) (w 0x15c41cf86fb066e 0x29844ee4a9b8216 0x298654c86fa93bb 0x15c437d4a9d8676)) (q (w 0x1cb44c586e1153f 0xcec3e0875510a6 0x2a8613b891304a6 0xe444c587311281) (w 0x12542394731873e 0xd428e851909ee 0x186414782cf04ca 0x2a844c084250c26))) (q (q (w 0x91c495810b0e62 0x1b3c35f86dd130e 0x1cc62a586b8851f 0x166420f81330a31) (w 0x13dc27c84730032 0x166451f49dd93ba 0x2a8e042818c9543 0xfda552c6e10df5)) (q (w 0x1be2553c2f903de 0x15443784aa98dc2 0x25ca555c2ab0552 0xd5c4464aad8c2a) (w 0xd8c44a4aaf86c6 0x2ace4fb884e9563 0x154c2e84ab587e6 0x2ade0f581e30962)))) (q (q (q (w 0x226c55cc4250c31 0x1ae255dc24b04a6 0x1d6442b4abd8dde 0x298419a4abf8df6) (w 0x1b84560c39f0ae2 0x1cb445286bf1576 0x2b0e2d785269577 0x2134562c75d100a)) (q (w 0x15c455d86930df6 0x222c1c8872d114a 0x22341ae8361111e 0x2aec34b86bf0dba) (w 0x223436e83611116 0xcda55dc4350d7e 0xd5c55d4ac78d2e 0x110444b89dd1106))) (q (q (w 0x91c367840f088a 0x1afc450862700ba 0x2b2610088849577 0x19b423289f9106d) (w 0x20224fcc3cf106f 0x2b3642f8acb908e 0x2b3e10083d107e9 0x1eac568c8450e8d)) (q (w 0xee41574ad3800a 0x1e7e423879e95ab 0x1fb21d5c3ab15a9 0x2b46232800515a2) (w 0x1bea4e7c9cf0bc5 0x2b5e2f58ad5939a 0x1fea56cc8450fd9 0x16242ab4ac5958a))))) (q (q (q (q (w 0x197c3094adb833e 0x2b7e04d80da95bb 0x2b861d683bd055d 0x28b2571c9fb0e4d) (w 0x1d3a516c3d10b6a 0xca407d474f8ea2 0x2b9619586b88ea3 0x202a573c9c91099)) (q (w 0x1f422f4ae99046 0x1bec1f689bc95d7 0x206c426885f0bca 0x2014404875d0eaa) (w 0x1b842b483ed8a4e 0x1cb444788a50b5e 0x111444b84eb0e76 0x2bb655d8895086a))) (q (q (w 0x15a437084eb07d9 0x3a6074819687db 0x1ae2577c445112d 0x4642854af18dd6) (w 0x1b3c36e4af38ad6 0x1a62576caed15eb 0x142c28383310c0e 0x15a437086fb0dee)) (q (w 0x1aec35e88a51136 0x1d7442687fb15da 0x201c3a98841100a 0x13ac21a85af0a4e) (w 0x181e5578abb112a 0x17aa55dc24b0671 0x181c5774aed939a 0x179450b83f28c0f)))) (q (q (q (w 0x283e50785e495df 0x1b7257bca0d0bc9 0x2ad437d4af98d7a 0xcdc50c83f295f7) (w 0x2b5656a85e495fb 0x2bfe34682c90d09 0x198a580c0b30bc9 0x1be257fc68515fe)) (q (w 0xe4c1fb8b039566 0x7f455b88c8960b 0x22c255bc5db03de 0x2ab2458c8710432) (w 0x1efc19a824b04a6 0xfdc32587d10ea6 0x1e0a556c393160a 0x2c1e0c287838eb2))) (q (q (w 0x2c1418184e510e5 0x1b8434686870c96 0x16bc299896e9613 0x12fc41085e90b4e) (w 0x192c3eb86850eae 0x2c2417c8b0507ee 0x24fc10983930692 0x1b8413b891106ba)) (q (w 0x1a8436086bf1252 0x181c31586cf15ea 0x2c2e08688ac9613 0x1444586ca1f10a5) (w 0x186432584150dee 0x1a442854b0f8c2a 0x214c40086fb1623 0x1f043e187550eae))))))) (q (q (q (q (q (q (w 0x1d243a380048eaf 0x1d543ff850a8f83 0x1bec19b88530d2e 0x1af430947ff8eae) (w 0x2c4e3bd81849003 0x142a58ac35d1281 0x2c52562c4eb158a 0xe4c21a8ac5088a)) (q (w 0x2c5e2b486e10ffe 0x2c5a58cc6970a15 0x2c2458bc6070226 0x1a3424686629637) (w 0x6740f34b1d8d0e 0x141c30486f6963f 0x20143ae87fb109a 0x1b8449584eb1586))) (q (q (w 0x1b0435e892f088a 0x60a590c569086a 0x2c8436e4b2380d6 0x2c263678b091636) (w 0x1ffa55ec4fb1579 0x20ea58dc1130726 0x192c3444b218f62 0x1bda593c4bf164b)) (q (w 0x3f42884b298902 0x1e963ac87a49657 0x1f12596c19d055d 0x2b4c14e47598eb2) (w 0x2b4e32586f68f8b 0x1d5e3498757066d 0x2c6e58d83930226 0xa72597c90b1212)))) (q (q (q (w 0x2c342854b318f56 0x1fb42324b338dee 0xedc1d482ae8fdb 0x2cd655987008753) (w 0x213c28386910df5 0x61259bc7530ffa 0x21443bd4b3980c2 0x2a0c19c4b3b8f7e)) (q (w 0xce259ec7bf0ffa 0x44c5854b3f8226 0x2d0604c82d69617 0xfd25a1c0970399) (w 0x198430a4b458fa6 0x2d2620a850c968f 0x2d2e1098207115d 0x14345a6ca0b0ef5))) (q (q (w 0x1d0c3a08004969f 0x1d0e0cd81e68e83 0x1af452582531341 0x1d4c3fe850a96a3) (w 0x27243de4b538ef6 0x1e8641e87a096ab 0x2d5e0c2828d0efe 0x117a5acc4351585)) (q (w 0x1ac4408b5b89ca 0x2cf40c2841500c2 0x201c3ae87530ef2 0x253c1098b59100a) (w 0x13ac13b835d1242 0x15440f34b3d8226 0x13fc0d182190d72 0xe4423980191186))))) (q (q (q (q (w 0x22041fb84410852 0x61446d806b050e 0x20143bd87d10e42 0x1fec3fe875d0ea6) (w 0x185420a84910a1a 0x248412989a10c32 0x9dc1a483450686 0x1b3c21a840f0426)) (q (w 0x26c4313805d048e 0x2cf4125811309d6 0x11144c583571272 0xd744a742878c0e) (w 0x1c8a143c2870e43 0x2b0a514c80b1452 0x15ac2f24b5d89d6 0x2d8610385e496bf))) (q (q (w 0x9dc4908b511679 0x181c4c582871496 0x44c5624287888a 0x16bc1f64b3d8ad2) (w 0x2d460a0852c87db 0x2d8e2858b4d02fd 0x19b41d087c71069 0xdbc31d82e50942)) (q (w 0x1bdc4de87230582 0x213442f85e30df6 0x20243ae87551036 0xfb4561810d100a) (w 0x10d437085af158a 0xe8627585690c3a 0x1f1e11f8241167d 0xe8621a8b3d0741)))) (q (q (q (w 0xe8458b83571255 0xa1e3038445050e 0xe863a9884f1549 0x1f4c41ac8470ef9) (w 0xe0a59ec17f162f 0x1cb41434b658656 0x2da62d78a0e96cf 0x1ff25b5c24b0519)) (q (w 0x2d9c36e47fd93ee 0xa1e36782870d76 0xb9433683cb1641 0xce24fbc7230e4e) (w 0x20125b3c1851676 0x1aec57a4a35946a 0x2dbe222896e96db 0x146a5b6c72d16d9))) (q (q (w 0x18625b8c0fd0ab2 0x2c5c0c14b738862 0x2dde2d785e496eb 0x24fa55fcabf0fb1) (w 0x43c0c24b7986ba 0x144ea877d16f7 0x1d2440f87470eaa 0xa7425087ab0bd2)) (q (w 0x1b6c55682ff13ee 0x26f439183cb079e 0x25dc4a888ed0c3a 0x1b8439d893f0426) (w 0x1be417c8b268e8f 0x206c42683f70bd2 0x52c3a347498f9e 0x149c296869709e6)))))) (q (q (q (q (q (w 0x1d243ae880510b2 0x84c1c986e10b5e 0x9dc488873b127e 0x181c313862b086a) (w 0x25f458483571252 0xa1c5b78b6d050e 0x91c20789dc850f 0x71a3a3c6bf00ba)) (q (w 0x11043a347558336 0xcdc34986fa8efb 0x1d4c3df884f0f57 0x27563e883f2903f) (w 0x17a24eec2f91649 0x2da2059c52d0166 0x1b842b88a9b0d2e 0x2ab618a80de9537))) (q (q (w 0x66c1578019013a 0x22ba04ec1e507c6 0x181c21a8a9b0efa 0xd744a0894b050e) (w 0x103c04e8ab68efb 0x7bc4a5805d048e 0x21bc0fe88c91696 0x2ab4157409d8422)) (q (w 0x7a400c819d012e 0x12c404e834d02ce 0x21bc3a384b50956 0x7f41088b4b1192) (w 0x91c207877d03de 0x9ec143860700ba 0x1c84222835d1296 0x10c428c409d96da)))) (q (q (q (w 0x1efc4f58ac2869b 0x1dec3ae8753100a 0xa2c1fb477d8ef2 0xcec3df87530fa2) (w 0x117c21289a104a6 0x184035888109ca 0xe44109877d030a 0x11043a388c30216)) (q (w 0x27414384351316 0x9dc49089b10c0e 0x2c4a3bec44516da 0x117c42780610ea6) (w 0x156424580fd0df6 0x1abc20f85170a3a 0x128452247538dbe 0xcec4fb87230f7e))) (q (q (w 0x22e43ae825310b2 0xac407e84250e92 0xabc28d85170b5e 0x1d4c23986ef0a96) (w 0x22d445488bd1156 0x1afc123840f0e8e 0x1abc32483930426 0x18ac30e84410dbe)) (q (w 0x181c13d8277050e 0x1d26222809d0efa 0x1ae23a9c5af1225 0x3ea3aec4f9065a) (w 0x213e09187bf8336 0x179407e8b071049 0x192c37086fc93d7 0xc0c43684e50d12))))) (q (q (q (q (w 0x1f5c42a83f705f2 0x16bc2f288211046 0x84c45685710732 0x24d448489230e8e) (w 0xd5c303862b1256 0xd741b084450882 0x1f0c3d5462b850e 0x2a6c14746fd90aa)) (q (w 0xd5c313840f086a 0x2743038213088a 0xa3e31582870882 0xa4410c4d708bd) (w 0x11cc5b485590a32 0x6427484f7084e 0x1d2445a875d0d72 0x10d41238747051e))) (q (q (w 0xd0c2228627081e 0x110404e86070426 0xa1c35f86cf00ba 0x4cc45f428f8c56) (w 0x2da42ac85710a32 0x1ae400c84e9084e 0xa3c32489870eba 0x91c315809d0426)) (q (w 0x181c313840f086a 0x1b3c1a1844500ba 0x24e204ec2870d7e 0x2db41ab809d0efa) (w 0x1e406d409d86c6 0xa3e2cd851a850f 0x2b52303c19f038d 0x2c82313c39f03ee)))) (q (q (q (w 0xb9434c866d0486 0xb041c683310942 0x178c39189bd0c76 0x217c42186f70df6) (w 0x211c411884d1036 0x2014404880b10b6 0x1b842758b5d158a 0x13d429943318ad2)) (q (w 0x1d1e2ac86f68c57 0xdfe1c0837f0d71 0xa1a198c5af0661 0xde41e04287812e) (w 0x1d2617780c68703 0xf123bec30307ed 0x17d21e1c3c30546 0xac22f43c58b92))) (q (q (w 0x202659e83f6900b 0x202e1cc820507ed 0xf8c0b381a703d9 0x16fc1e88726834f) (w 0xe7c2bb87fe917f 0x2a6e58686fa948b 0xbbc0644ab793be 0x4342bb89de958b)) (q (w 0x15dc54d850a960f 0x382584c6e11537 0x15dc2854b138176 0xa7c15183e69643) (w 0x13ec2e1852e87cf 0x2c9e27e8534964b 0x25a25b7c6d902d6 0x27c42854b7d82d6)))))))) (q (q (q (q (q (q (q (w 0xec415749f1937e 0x19a452843a5874a 0x18043174b7f8cce 0x164426a85fc9703) (w 0x2e1658686fe9707 0x2e1e20b864d0a1e 0x17ea3c6c78d10b1 0x171c2fd48598b92)) (q (w 0x164c2fe4b89899e 0x170c2c185f69717 0x2ac05687c4971b 0x74c0eb81930322) (w 0x10d431840ab83e6 0x6460ce8382815b 0x18c25c7c6530e31 0x4bc28e4b9180a6))) (q (q (w 0x2e4e270868c825f 0x18c23a7c74f0009 0x7aa5cac6010daa 0x2d40704b978176) (w 0x2e6e2bb86fa9733 0x38a3ecc7db0fb1 0x2b342944b9d89ce 0x1b84566c5bf117e)) (q (w 0x3c003813a973f 0x20a642388288277 0x184a423c58d0a35 0xaba5d0c6550842) (w 0x2c825d1c3b3074e 0x18043164ba58232 0x27c627589f0974f 0x28da3cbc7db0f2d)))) (q (q (q (w 0x1b8445f4ba98892 0x119456c87de9757 0xf4451c4ad9883a 0xb341334a399756) (w 0x15456242cd8062 0x1d2602a8748958b 0x1bc2166c2450599 0x191433a46498c92)) (q (w 0x113e207844e8ceb 0x1402301c4130c05 0x103421945018822 0x9fe123827e8867) (w 0x99a331c6430cc5 0x9141324267848a 0x9a6122826884cb 0x2802378c645150d))) (q (q (w 0x18ec3284a878da2 0xc9612083248ca3 0x10f220ec4070839 0x101c20d443d8812) (w 0x19b631e866c8837 0x2ae212cc23f04b1 0x1b0c5a34ab98d92 0xa1e1148286968f)) (q (w 0x4ba5b9c6c916e5 0x1034545412f8d9a 0x291608c8a449517 0x26da5c3c573170d) (w 0x15c431349b78d8a 0x2dfe31e8b7e8c4f 0x1205cc0130171 0x1d14002474d8e9a))))) (q (q (q (q (w 0x163a580048e8b 0xa72025c75b0095 0x1ea414e474b8f4e 0xa763d6829c8eb7) (w 0xc92174c7b305d1 0x1eec19247a78f72 0x1ea63f48464864b 0x11923d6c7eb08c9)) (q (w 0x1fc423247b38fde 0x11963f984648f73 0x15123ddc80f0a89 0x210434c45459022) (w 0x1a6642186988fd3 0x12a3cac85b0f29 0x216c174404b90b6 0x1eee42d87ba85d3))) (q (q (w 0x1fa22a2c8510a89 0x20f43b647e990a2 0x1dbe411876e8edb 0x1e4a3c0c8230f01) (w 0x1f6c3b847938fb6 0x1d2e424874a8ee3 0x1d123d4c8490f51 0x212c3ad47459096)) (q (w 0x1eb642587ac8eb7 0x1f7a3ccc8450f31 0x21143f247db908a 0x1f96422882a8fbf) (w 0x123d3c8450f4d 0x20e414e40059072 0x1ece41c87b2853b 0x1f823c4c8190f11)))) (q (q (q (w 0x20643fc47e19032 0x1d3640c874c8fd7 0x1da23dcc8190f71 0x1f343c547698f9a) (w 0x1d8e3e687628f17 0x62236c46d0031 0x103400c44118822 0x1f364748018881b)) (q (w 0x623f7c9650031 0x104c00c440f881e 0x11a623480188827 0x62238c4710031) (w 0x257c00c47f1921e 0x1fe64a980188fe7 0x62407c93d0031 0x255c00c481192da))) (q (q (w 0x208e4b180189033 0x62415c8930031 0x249c00c483992b6 0x5e00b84728033) (w 0x11ca41ec8eb08e5 0x4c239400d801a 0x11ce47f883c8027 0x1f32301c2490c05)) (q (w 0x23f43f7423d847a 0x104e12484128f9b 0x1fca3f7c8df0fe1 0x23bc3fc47f191f2) (w 0x1fe6473880e8fe7 0x2062407c9071021 0x23ec411481191e6 0x208e444882a9033)))))) (q (q (q (q (q (w 0x62415c8f71071 0x804516401991c6 0x2e600380b89073 0x104241ec0751751) (w 0x146c28c84f9084e 0x230a420c6c50b1a 0x1f12421c3910726 0x944422c3230642)) (q (w 0x117a424c33b066e 0x2146270884b884a 0x34009801712d1 0x10a422f485b935a) (w 0x55c4b4489389c2 0x1b5c318415782c2 0xefa473c27702c3 0x1c5c34786ed0622))) (q (q (w 0x23a636186530e3a 0x23ae08f812d0fdd 0x23e61c983991159 0x288247dc4cf0be5) (w 0x18ba47fc419011a 0x13b4568490f84ee 0x434515492789de 0x254e5a68510927b)) (q (w 0x255e2b5810d030a 0x298c5058a83066d 0x1c6c1648a5a92b7 0x1d5c3ff42c98e3a) (w 0x9bc13887c48eaf 0x9c62d58a7a84df 0xe0a3e2c1090309 0xabc0cd83290dd6)))) (q (q (q (w 0x2f405d896910b6 0x25c04d8099016a 0x26b448180e301c2 0x173427d8ada8fff) (w 0x136442d495f8dd6 0x1ffe03087ff099a 0xca427e816901f5 0x1dd24b1c1210336)) (q (w 0x17923bac153000a 0x16ac138896593f6 0x156c283496d8ab6 0x28b62d585e49457) (w 0x50c0bf4a7b8ab6 0x270c2854adb8206 0x207440d8a0b13c2 0x1bb438d4b4d8bca))) (q (q (w 0xe8c14e87c89753 0xe8e2af8a2c853b 0x166c3e4c1350a35 0x123c42d4a2d8d8e) (w 0x2ebe2cb8a2e975b 0x216a5d8c1370a35 0x14cc5d9c5cf0b9a 0x2ebc36c8171176b)) (q (w 0x3fc3a64bb789ea 0x4c00b87f89773 0x1f40714bbb801a 0x1cc5cc4bbd812e) (w 0x1940a381829733 0x28ce0b78a32977f 0x26ba5e0c5690bd5 0x2f0e31d86410df2))))) (q (q (q (q (w 0x29b25e2c6410ded 0x173c2984a6d82de 0x1b9637286fa978f 0x2f265de8b9912d1) (w 0x25a24f3c6cd13cd 0x2df25e5c16902de 0xb7c3924b7d82e6 0x101c2834bcd85b6)) (q (w 0xb7c3954bcf8816 0xc9c1a042df85b6 0xc1c3a587b497a3 0x131c3d487f4860f) (w 0x1b54222852e97a7 0x106c3a787e297ab 0x2cc2011c4070046 0x203a1b9c3730f4e))) (q (q (w 0x2f1220dc17302d6 0x17fc3f447a78c76 0x2f1615a87008fc7 0x612372c38b0dc9) (w 0x249a5ebc0690222 0x2f3c2858511082e 0x12e0258778979f 0x1d125ecc19903a9)) (q (w 0x2f6e5df81830286 0x205408180ff0af9 0x2f763f687b30f82 0x1c6a5efc65b07b5) (w 0x1c8a5f0c3410d62 0x1c9a5f1c6410c7a 0x2f825f2c3cb0dd2 0x1b344be4be18d8e)))) (q (q (q (w 0x2fa60cc81d297cf 0x7525f5c4450c59 0x2cc41e483f306e2 0x1c8a1b8cbbf0f82) (w 0xf262d985e90942 0x1f225f6c3cb07e5 0x10325f7c6cd09ea 0xb745ec4bf18072)) (q (w 0x40c076850a97b3 0x2fce2da85e481db 0x286a5e2c2b91789 0x1b1c5f34bf589ea) (w 0x2fde3c0817e97cf 0xd3a5f8c24517e1 0x252c5dd4bf982e2 0xf361e683f49777))) (q (q (w 0x2fee28e848f0b45 0x2ff605e84d301bd 0x134c337844b0979 0x103a5ffc5cf017a) (w 0x11ec4e04c01802e 0x20c43284c0388ee 0x20ec3364c058f72 0x20ee25f845c8cdb)) (q (w 0x1a3a603c6ed0321 0x2fb25efc40517be 0xbfc3d74bed8716 0xf3c5284c0985f6) (w 0x18ba605c3f5072e 0x2042606c67104f6 0x261c00b800d0026 0x303e3ec8bec930f))))))) (q (q (q (q (q (q (w 0x258c608c2191791 0x2cb260ac8d91827 0x8645e481e7062a 0x2fb2596c9ad1206) (w 0x2a9260bc6e51566 0x302c1fb4c19870a 0x25ec5f788c09817 0x2fbe2ac85690ae2)) (q (w 0x2f443e883850741 0x302401580291816 0x135c21187b908b2 0x9f442d896908ea) (w 0x13ec31686310cde 0x14e435086b309fa 0x16ac2da88d902e2 0x24042d38c170b66))) (q (q (w 0x1b544a689671356 0x21fa1d0cbef088a 0xbe4181868f09ca 0x2ecc24781cc9817) (w 0x25c596821908b2 0x1ac098887f09ca 0x9f4146896900c2 0x258c1a7826b04f6)) (q (w 0xf1c1e888d902e2 0x182c4608c0b07ea 0x1bdc1c283990c96 0x272c3708aa50e7e) (w 0x209440e87d90f4a 0x176c19383a10bca 0x111436a894d0de6 0x267c5f78635134e)))) (q (q (q (w 0x2df429943a19312 0x5cc29a473f8db2 0x2eb25f7c6d9088e 0x146c28e8553087e) (w 0x5ac09280fb16de 0xc9c39f8bef12d2 0x2eb627a89e70d9a 0x1eba605c7d907e5)) (q (w 0xfdc1e583cf072a 0x280c1f94c1b87ea 0x29421c4c389183b 0x1f4c1f94be597ca) (w 0xf8c1574c1f906a 0x2f2418a830d165a 0x26b448184e50432 0xafc0008094965b))) (q (q (w 0xfdc06a80d3079e 0x63e9876b07ea 0x2f741a0804716d5 0x60c0c28bd701fa) (w 0x43b5c8350f3e 0x2cb443f806b0606 0x23043b083bb12c6 0x17742b3856b0f52)) (q (w 0xc9c4b389ab1202 0x5c42d585b30b4e 0x16d446c8bb712f6 0x2cb2000c9ef1366) (w 0x6d2596c17112c6 0x2f4c07581b588fa 0x20740bf85eb0eea 0x200c50587830f26))))) (q (q (q (q (w 0x2cb4460810d179e 0x1a4032806b10fe 0x26244b389ab1202 0xc0c0694b6b91b2) (w 0x23040228b2d10fe 0x2f5c076810d0eea 0x1dc45058183030a 0x17ac412881d0f06)) (q (w 0x23644c489671202 0x105c4ab88c09843 0x26ac43f8bd3165a 0x167424c495792ce) (w 0x25a432c8423013e 0x18c4337827d10b6 0x111429c86b30c5a 0x258c4af8635134e))) (q (q (w 0x26cc0b886d91182 0x309658b81849847 0x1ee4611810d1836 0x12fc4ab83030986) (w 0x25ec0008b6b1842 0x16ac2da88d9176e 0x26ac48085a70b66 0x27bc4d9898912ce)) (q (w 0xa7437487288003 0x2b6c1b883f30952 0x1e5c3c187d907a2 0xbec40d89e1104a) (w 0xcbc17c8c1505fe 0x23044b389ab1202 0x296e52d871e92af 0x1ffc32c8b6b861a)))) (q (q (q (w 0x257c10c82b11766 0xf3c46c829d165a 0xfdc1e383d10796 0x20943ec895707ea) (w 0x26ac4808903065e 0x2eb44bd89ef135a 0x1ac43f84e500d2 0x306e4d988c10776)) (q (w 0x218c3ec879706e1 0x1f0459886e90e52 0xbec032806915b6 0x1de2394c3d105fe) (w 0x30541e8872913da 0x259c4d5890105f2 0x2daa394c06b10fe 0x2ecc3ff8659062a))) (q (q (w 0x2364596895f0432 0x26b448183c707a2 0x1ffe1dd806b10fe 0x1284251872914e9) (w 0x21fc2728c1b0bd2 0x15ac46087ff00d6 0x27bc2ac8bad12f6 0xbfc5f247299366)) (q (w 0x1f644f083f505f6 0x2f4c2f488251036 0x15ac46087ff0e52 0x24042ac855b0ace) (w 0x27bc4d989671356 0x1ca60358bad12f6 0x5fc1e884ef0ee9 0x20943c18b4d0a16)))))) (q (q (q (q (q (w 0x27b62f2881d1416 0x2dae2ce858910b5 0x23044d9849b1836 0x8641b888d8982b) (w 0xbec17f80e30162 0x1d9c43f89ab05f2 0x1d9e48089670f82 0x23642ce8bb31659)) (q (w 0x1d9c1fa83d10ffe 0xeec1a08c15059a 0x3f4081810d1182 0x1f643c1879713da) (w 0x139439485e5104a 0x1a4032806b10fe 0x26cc4b3890100c2 0xa04000832713de))) (q (q (w 0x2eb44bd894d0742 0x2f5a394c99f1312 0x20944ab87678f06 0xdc23ffc30310fe) (w 0x1e0c3cb8bd715b6 0xf4439588630fb2 0x12842518c1311b2 0x21fc27287ff0bd2)) (q (w 0xbe418182fb05fe 0x23044b389ab1202 0x9ac127828c8fff 0xf3c0a0834f053a) (w 0xfdc0c183c70796 0x1f643c187a507ea 0x255e376871e8f4b 0xc34164868114b5)))) (q (q (q (w 0xf4446c8c13062a 0x12842608a7510fe 0x1e9441285e9097e 0x15ac46083bb0ffe) (w 0x2404481832f0ab2 0x27bc4d989ad1356 0x2eb44bd83270db2 0x4343ff87a48593)) (q (w 0x17944128783030a 0x26ac480832f0592 0x2eb44bd83270db2 0x2f4c4fe8be48593) (w 0x1a0618182fb05fe 0x2f7415f804501a1 0x60c0c28bd707ee 0x1e843b787810faa))) (q (q (w 0x9ac127828d0f46 0xf2c1e7834f0f62 0x2362127c465078e 0xf4412782bf82e2) (w 0x2f4c3b587d307ea 0x1a043d288250bd2 0x159c2b588c10776 0x26ac480832f0ab6)) (q (w 0x1b644f789b312ce 0x1d94058424f864e 0x23645df8bdb06e2 0xbfc43f84e51826) (w 0x1e9417c830305f6 0x2f5c076810d1182 0x1e5c5058183030a 0x209440e87d90f06))))) (q (q (q (q (w 0x1ca4164824f0bca 0xc9c0008bad12f6 0x26ac480832f0db2 0x26241d0899f12ce) (w 0x2ecc2984001929a 0x1bac42d40b19796 0xc6c1118404849f 0x13941118bde8593)) (q (w 0x21b8c7350636 0x13d45ea400186a2 0x1a0633287228743 0x18c431682f1055d) (w 0x1c6c32d86ad0dda 0x111422e47298e3a 0x139431a89a70ecb 0x1dae030806b10fe))) (q (q (w 0x1dbe26584d710b5 0x216a3d2c635134d 0x13945e447ff94d2 0x236443f89630636) (w 0x7f410888c1129a 0x40f782070426 0x2ad455240019312 0x296e376871893db)) (q (w 0x236a4b2c9651379 0x30941fa4ab58b6a 0x2b6c5eb87c0965b 0x1b8456a4bad977e) (w 0x2fc25e4c5b5177f 0xe6457d4bd58026 0x2c0c1f94afb8ae2 0x16cc2d587b897b7)))) (q (q (q (w 0x15ac0868b4c97bb 0x28ae2768a2a97bf 0x17924f5c55913d5 0x15a42f24a17942e) (w 0x30562b885e49827 0x306e189830b055d 0x30860c289b90bd1 0x30024e7c6e1139d)) (q (w 0x37a600c43f088e 0x108c22f4c23861a 0x1b8c37b4c2789b2 0x2cd659a83f69853) (w 0x14ba559cab307ed 0x1172615c43f0b9e 0x10cc22d4c2d80e6 0x20d45a244898912))) (q (q (w 0x309e03e8c26968b 0x30be03984e508b9 0x1152301c6470c05 0x1152618c45d005a) (w 0xd5c0004c338866 0xf442da8a748003 0x30de092851c986b 0x179461cca0d0a15)) (q (w 0x30f626c84569877 0x14c261fc54b0c91 0x1042620c44702e6 0x27ec3914c4389fa) (w 0x2ec06f4c458bca 0x10d422e4c47861a 0x27ee4fd89bc9893 0x216a1e6c2fd0799))))))))) (q (q (q (q (q (q (q (q (w 0x1f844184c4b817a 0x27023f0c651083a 0x272c505864d082e 0x38401380de9383) (w 0x313618083f6804f 0x313e20c81110a21 0x103a628c3930df1 0x162c2bf80ef001a)) (q (w 0x314e02d85170a3a 0x99a1bec37d0c91 0x8345af4c55884a 0x315e26185e696bf) (w 0x31662e584c90bf5 0x79c0f282f3018d 0x316e258844e818f 0x2dba62ec6bf0a39))) (q (q (w 0x56c3f74c5f888a 0x1ccc38b4c6182aa 0x3196329871698c7 0x1a3a5c8c0511721) (w 0x27242944c678caa 0x179a635c81b18d3 0x31ac2f249cd939a 0x31b60b2853298d7)) (q (w 0x189e2da86e10c4d 0x3152637c0750821 0x1f7420e4c55884e 0x2bb438047dd8e82) (w 0x31c627b851e95db 0x31ce32b82610c29 0x18ba63ac9c9137d 0x185263bc62d013a)))) (q (q (q (w 0x18044004c798c02 0x31f627a853498f7 0x20e440d869118d1 0x2b8c2f248398bd2) (w 0x31a6222845495c7 0x6da63fc4f50a2d 0x109428b4c81831e 0x3216270868e9907)) (q (w 0x36263ec17318f9 0x13c463540d9858a 0xfda643c55d0b52 0x17ea5e2c397178a) (w 0x15042854c8989c2 0x180435c45418a7a 0x1f0a646c6bd1917 0xdc28d4bf797ee))) (q (q (w 0x324635f8c8f8a2e 0x81c2b5895302fd 0x1e0c0bf4953821a 0x3256085817e9927) (w 0xcda5afc5af16bd 0x109c28c4c9794d6 0x138c2fa4c998266 0x327627385f89937)) (q (w 0x18b264fc4e10be9 0x1e40c64ca18882 0x1b545f54079824e 0x328e212851c97d7) (w 0xcda652c6e1107d 0x1b5429a4ca78232 0x32ae16782649953 0x1c6a50dc6d51435))))) (q (q (q (q (w 0x166c38f4cad876a 0x30c46194caf8d8a 0x321427086591867 0x32ce1d987189963) (w 0x327e2e4821d193d 0x185a65ac6011571 0x1b144234cb7884a 0x32e636886dc908f)) (q (w 0x14d265dc4d10bf5 0x14ca65ec5330962 0x87c5514cbf8da2 0x1aec39786dc843f) (w 0x146c247851c9547 0x2fee5fd851a9983 0xfd2661c8571549 0x1b3c57c4cc58606))) (q (q (w 0x14bc02d8532998f 0x332e35d8cb89993 0x333636884f51991 0x14e2667c63512b9) (w 0x1ce436e4cd182de 0x194c30a4cd38da2 0x335e10e85f699ab 0x101c20581130a19)) (q (w 0x336e2d385f299b3 0x337620584091585 0x2eba651c6c91945 0x337e27a8baf8d8a) (w 0xa3e362812b051d 0x132c22f4ce189ea 0x29963578a6499c7 0x33962aa854d0a35)))) (q (q (q (w 0x116a673c1fd0bc9 0x1b0c6324ce98892 0x33ae2e48a3298cb 0xfca676c4d50be9) (w 0x109428c4cef83f6 0x33ce27c851a99e3 0x224a52dc65314b5 0x13e46514cf580fe)) (q (w 0x33e62e585f499ef 0x1c5a5c7c6c3171d 0x11143194cfb8d5e 0x1b8452246338daa) (w 0x33f61c98334948b 0x1caa67fc4fd1435 0x4ac52b49fd93fa 0x26c0714d018d7e))) (q (q (w 0x1a32682c4df1a07 0x1a1a683c6730996 0x184a684c68f095e 0x109422a4d0b8c02) (w 0x343e21f84cb1a1b 0xfca688c24b0c2d 0x109463f4d13841a 0x345e27d85329a2b)) (q (w 0x19d268cc6b30c25 0x32ac3094d1b85da 0x347635086b30c32 0x33da68fc4e108bd) (w 0x97c30c4cf7823e 0x1b641a74d218c02 0x34962a385d49a47 0x349e270808908bd)))))) (q (q (q (q (q (w 0x34a62c686c50a2d 0x1752695c6a11435 0x16c42934d2d88d6 0xcda697c40b0812) (w 0x59450d4d31863e 0x13fc0d180fa9a67 0x34d61b189668347 0x10ca69bc39307e5)) (q (w 0x34e622a8c310922 0x4c00680170fe5 0x11346214d3b92f2 0x310e36a85310a66) (w 0x117c2598053089d 0x14f42324d3d88aa 0x1b545fa4d3f890a 0x2b9636b8ae497eb))) (q (q (w 0x27462b486e113a1 0x31126a0c03904c9 0x2b226a1c5690dc2 0x2b844ab4ac98426) (w 0x46c3a74957855e 0x15a459b4d45820e 0x4c00b8822966f 0xaba6a3c8a1001a)) (q (w 0x7c464a437786ee 0x21164228336992b 0x297268ac6c91a29 0xe7c54f4a5d82b6) (w 0xe7437d4a9f8dc2 0x28be2c58a2e9a93 0x33f611f824119f9 0x352e2b8839915a9)))) (q (q (q (w 0x2cb260fcc1f02fd 0x2e02596c06b0606 0x11145ca4b8184f6 0x35361ab8900972b) (w 0x353e273823301c1 0x612513ca270a51 0x9845a34d5180d6 0x354e27a8ca2968f)) (q (w 0x1c8a6aac6b31571 0x277a6abc6e10b5e 0x80c0c249df8ad2 0x353467e88e09ab3) (w 0x35761ae89009ab7 0x357e5318d5b11ca 0x84c1fb828b0309 0x146c07e873911ea))) (q (q (w 0x156427486bf0dba 0x9043708aa5107e 0xe4c3bd87d10486 0x33f43ac88570f7a) (w 0x35344708d5f1202 0xd8436988dd11da 0xa2e6ae88e51202 0x221c46ec3631201)) (q (w 0x1ef43e3428b8516 0x9046528d4d11c2 0x237444384eb0486 0x194c38f42438516) (w 0xcc24984330d86 0x10542838559039a 0x1b4c36e428b8a06 0x90c48286bb0927))))) (q (q (q (q (w 0xd8c44348dd9202 0x1f1e6a688e10f8e 0x2414480872d11b9 0x165438d42438486) (w 0x237625685fc910f 0x15f2652c3d107e5 0x1a445614d5d88f2 0x2e026afc3c9093a)) (q (w 0x2a9c2fe4b818dae 0x23d42708aa7990a 0x1be42ac85690c96 0x1d643e88857154a) (w 0x1afc4768cfd14c6 0x1b846a688e10726 0x356a6b0c6bb120a 0x15a437d88570eb2))) (q (q (w 0x1b846b0873911ea 0x1aec47689050726 0x356e6a688e10d7e 0x15a466144938926) (w 0x241447a87590726 0x124c39687390f8e 0x8f2249cd4d11c2 0x295c647812317de)) (q (w 0x215c4548aa50ab2 0x33f437087591582 0x1ce448288f50726 0x356c11f82410e5a) (w 0x23c424988ed09ea 0x2a1c6a688e10486 0x90c478849311da 0x8f41ae88e4847b)))) (q (q (q (w 0x8fe2b48756847b 0x33fa120c3931551 0x12bc33a424382b2 0x1a3a249c6870d1e) (w 0x17ea257c65909b6 0x211a3e3c23309ce 0xed453448a989ea 0x8f611e890091c3)) (q (w 0x295a448cd351121 0x13d465f48e58d7e 0x23c666c889091db 0x31da470c73511c1) (w 0x1b2464148f58d9e 0x24163688a249203 0x3232512c6c314b5 0x1b6463e4a5b8d9e))) (q (q (w 0x2b063668bb09553 0x27025d8c63b1a7d 0x7fc1e649c18ae6 0x2ede3628bb6879b) (w 0x30d257dc20d15f5 0x83c5964c358402 0x45e08b88fe965b 0x20e247fc20717bd)) (q (w 0x1ccc65848398b5e 0x4f4004813e97bf 0x174c23785d6827b 0x174e2b98c02827f) (w 0x122622d80370911 0x21e48f808710fd 0x11922ebc0ef164d 0x2ee2593c55b0ace))))))) (q (q (q (q (q (q (w 0x2f52084c23d0212 0x95c19c4bb9802e 0x1f7611e87dc97ab 0x6b2535ca6b0675) (w 0x72c0e68009043a 0x29620d6c2cd04ce 0x27fa601c6eb0b12 0x32e44a049ff8e5a)) (q (w 0x1ae263bc72d0d76 0x1fac4184c7d8c06 0x20c6248871c8fd7 0x14aa641c4e30bf9) (w 0x17e2646c4f3028a 0x275c4df4cb189c2 0x2c8265fc17f1973 0x1a4c34b86fb161a))) (q (q (w 0x196c1dc871c961b 0x60c07380229643 0x14a2011c23d030a 0x8c42fe4cc3828a) (w 0x336639e84e10b1e 0x149c0a2843715a1 0x141a568c23d137e 0x272c50585731652)) (q (w 0x237646e85f69653 0x313267ec3970df5 0xb441bb4c4d841e 0x29040e281c705e6) (w 0x17429842d183ce 0x1114592405980b2 0x16dc39142f38daa 0x8940f243778dce)))) (q (q (q (w 0x5242dc8528964b 0x33fe3f3843c8b73 0x8f42db85bd14a1 0x34fe19089c69a6b) (w 0x353634f86b30a3d 0x356e0a481fb0305 0x35862f484790bc9 0x27da6b1c6d113fd)) (q (w 0x8f405549f7847a 0x2dfe11e8b7e8157 0x9ba424c23d1091 0x8f43a0426f847a) (w 0x1611e80048e83 0x249a3a2c23d0e89 0x8f43a74927847a 0x1f0611e87c08e9f))) (q (q (w 0x1eba3a6c23d0e99 0x8f43d847af847a 0x2cc611e8b308f63 0x1d6a3a5c23d0e95) (w 0x8f45e7475b847a 0x1dd611e8774979f 0x29425f2c23d17c9 0x8f41b94a51847a)) (q (w 0x302611e8c0886e7 0xa72183c23d060d 0x8f45d6429d847a 0x211611e8844975b) (w 0x33ba11ec23d1a89 0x5c44824cef87a2 0x3596396897c9a8b 0x359e08e812712d1))))) (q (q (q (q (w 0x16d453f820115f9 0x35842324d6987a2 0x1ece3d988149ad7 0x1143a748159aba) (w 0x6c408281d303aa 0x1140ea4105822a 0x41c11e819903a6 0x1e2c40981051aba)) (q (w 0x358425084650f52 0x1e5431e85e50bd2 0x4163eb8a150f9e 0x1cac10083f312ce) (w 0x1c9c3748271137a 0x4566b483d10b6a 0x29420d8c74d0f5d 0x23920e9cbd30602))) (q (q (w 0x17944aa89510ab2 0x282c50a8d2f11e2 0x1f443eb81051392 0x3f408a83f30f9e) (w 0x9c439386e91ad2 0xf443958201137a 0xd2453841058b6a 0x8f65fa8445022b)) (q (w 0x204e4c082531225 0x4144aacc0b10c5 0x1a22082c20107a2 0x1d7a605c2cf0586) (w 0x2f62036c06d0e82 0x1d343e087af0f0a 0x2f662d78b4c8ebf 0x34be2d4855b1875)))) (q (q (q (w 0x5c00680131055 0x135c3424d5d9326 0x1d3c2324d698cb2 0x30561068c149adb) (w 0x13f436c816b0a65 0x1384329868e9adf 0x72c0ec81cc9ae3 0x76624788308397)) (q (w 0x2a32418c2530671 0x42c4594a8d8d62 0x17f26bac1131ae7 0xb4c0e64d77846a) (w 0x1d140a84d7985aa 0x1d160a48cbe82a3 0xaa41df4d7b83f6 0x16a43f643bf853e))) (q (q (w 0x4643d54d7d8b5a 0x1eae4e58a630aee 0x329a052c2d50149 0xa422b4ca78722) (w 0x360621385191aff 0x360e35686b50705 0x36162df81490a51 0x10f2487c6d7121d)) (q (w 0x33423efc7ed0fbe 0x16ec5bf4cd1889a 0x60a6c3c725137a 0x1e0c0c04d8983f2) (w 0x3636129833a9b17 0x26b26c7c6351239 0x1d3c67f4d9186ba 0xd3c21a8b5099ff)))))) (q (q (q (q (q (w 0x18546a0861296a3 0x191c32182a51b27 0x1fa627987e89b2b 0x1a122d0c5a10e3d) (w 0x23d44c9873909ce 0x365e32386430c8a 0x366601b80f1081d 0xa9418e8d971359)) (q (w 0x103a6cbcd910556 0x8a40c68127023a 0x191c322890e9b37 0x367627a8d28921f) (w 0x163436284f5191d 0xf440fd83f49b3f 0x243e4878d969b43 0x365e1c3838f0f61))) (q (q (w 0xbe0e4802f038d 0x26b26d1ca1907e1 0x18d44ce4da586c2 0xc84191826e9b4f) (w 0x1b6c6ca8da684df 0x243e48e890f134a 0x264c48ec5691635 0x1afc27389b112f2)) (q (w 0x243c36e86850d76 0xd8c1ab88a1126a 0xc744a586430c8a 0x1b4c1558d91054a) (w 0xd3a152c9ad1b4a 0xfd2155c3c70282 0x17455448a18426 0xa94343490f84fe)))) (q (q (q (w 0x363a152c6430c8a 0x191c47a89a506c2 0x15745bf46438c8a 0xd5c1b08d948c8b) (w 0xa9436d8643133a 0x190c39c89928c87 0x92c19d42a5854a 0x191e089895a8c87)) (q (w 0xcd249aca1707ed 0x5c4315494b84a6 0xa944d649798db2 0x264e5bf8722854b) (w 0x1c8a4cec3210669 0x20ba4d2c5b30cce 0x59c42749ad8e96 0x1fb2427c4f9065a))) (q (q (w 0x1b1452b49b18b7a 0x295e0768774942f 0x1bda6c7c0690e99 0xce26c8c6e30a7a) (w 0x52c3a74d9593b6 0x84c69b4da5828a 0x2d862b88b609a6f 0x1eba6d3c3c707e5)) (q (w 0x2ca26d4c3cf0796 0x9344244b2989d6 0xb428c4dab8676 0xd36099834c9b5b) (w 0x294252ec06f14b9 0x12fc22b4daf8982 0x1efe19687be9b63 0x7926d9c2151989))))) (q (q (q (q (w 0x52c0c0405780ae 0x1d346d44db580ca 0x1ccc1dd88869b6f 0x149c2538a1c910f) (w 0x118c21e4db98b7a 0x8143f388170af6 0x6040c2814b1b4a 0x10f621a845b00c2)) (q (w 0x1be2231c5b708c9 0x164c5dd457b8c9e 0x369459347e78b06 0x1c7c36f8722902f) (w 0x36f601087dc9b77 0x604252802115b1 0x11fc4df85410a56 0x1506275850b0a1a))) (q (q (w 0x19046dfcc511291 0xe4419d4dc18c76 0x1d341924dc384a6 0xe3c12a833a864b) (w 0x15ee1cb857a84ab 0x18c26e2c4e108a9 0x18fc41f4dc784fa 0xe3c19d483f8c82)) (q (w 0x2d402f4dc9849a 0x1ba41b787269b97 0x373624e85e886df 0x185a6e7c22b1485) (w 0xe344ce4dd18ca6 0x143423f87dc933b 0xed42024dd38a16 0x373e2ca8dce9bab)))) (q (q (q (w 0xcea6ebc221114d 0x184a6ecc24d0736 0xa941574ddb8d5a 0x2e615280b8855f) (w 0xf6a545c2a51515 0xa9458e43db854a 0x2b861528ae0963b 0xe921d4c2a50751)) (q (w 0xa9457f43a5854a 0x2e8e1528ba295ff 0x321d5c2a50755 0xa94009400d854a) (w 0x5e15280168027 0x1ca21b8c2a506e1 0xa9460d4729854a 0x314e1528c529837))) (q (q (w 0x255a600c2a51801 0xa941684957854a 0xa961528bb885a3 0x39e44880e702a1) (w 0x203a5dcc00d0031 0x19943464ddd802e 0x5c0098bb89bbf 0x378632b86149773)) (q (w 0x378e12d86570c2d 0x379600680170fdd 0x379e4428113118d 0x1c026f4c0970075) (w 0x1a4c19a4deb8726 0x340098ddc9bdb 0xe1c1c787ae9bbb 0x37c61cc88aa9bdf)))))))) (q (q (q (q (q (q (q (w 0x37ce44c81131259 0x22326f6cded0df5 0x37d658588830232 0x24bc6fbc1131135) (w 0x29e46eb88b69bf3 0x375e031818294f3 0x37ee1848311055d 0xaba64ac1491929)) (q (w 0x7340e38099033a 0x8c44644dfd95c2 0xf8c1574dff843a 0x1846d84e0187ca) (w 0x39a6d8c1850bd2 0xbb41d54e038236 0x135c6b487190d1e 0x1c7a702c6c70cb2))) (q (q (w 0x66c1684d799af2 0x1516371854485a3 0x3792703c0251ba5 0xf641574de58026) (w 0x369424e84649c13 0x4442f48a7b1ac2 0x382e20485af02f2 0xc5e18b8d3d1725)) (q (w 0x3822168c15505a1 0x5b441543dd87ba 0x4443a74b9382ce 0x541684e098206) (w 0x1ccc26785f885a3 0x380458f82ae9c1b 0x2f365e683f0963f 0xf947008ae11af1)))) (q (q (q (w 0x1ab434f86b5069e 0x194c3618dda9af3 0xbb46b44e0f98ca 0x1012708cae1095e) (w 0xe7c5c24e139836 0x25a25c2cba50aee 0x228a70ac16d02ce 0x116270bc8c1021a)) (q (w 0x382c2934e19882a 0x13ac5748a15137e 0x2e7e0a48b9e9c17 0x13ac5af856b1871) (w 0x1b841cc8a9a9873 0x105c0488a209537 0x56c4b44e1b8aea 0x19c4317415582aa))) (q (q (w 0x38762c1885a82b7 0x387e2d8820118d5 0x1ffe37585cb0ffd 0x32c2710c5cb10b5) (w 0x27bc44387330ffe 0x1ffe10e89b30776 0x2d8a443c5cb1c19 0x228c4608e17040a)) (q (w 0x38363998c6493df 0x35f2711c661055d 0x362c4064e258f82 0x38a62b48b629c4f) (w 0x38ae2c18593002d 0x1ffa02bc05b00ad 0x215437b47ff8b2a 0x2d165a281829c5b))))) (q (q (q (q (w 0x3872717c59519ad 0x108430b4e1d8b26 0x80c5b14e318caa 0x16f402187de9c67) (w 0x201c0c089bf0a56 0x2f3271ac4eb0ef6 0x95c4228bcd879e 0x200c3ac833b04aa)) (q (w 0x14344ad87d110ba 0x117c255844e9c6f 0x10a430b4e3988b6 0x66c4b44e3b84be) (w 0x38fe26a885a9c7b 0x27243c08a770a81 0x18622a0c7bd0f86 0x26fa720c69b0d4e))) (q (q (w 0x15a42d78aa515ce 0x390e08c8c3895cf 0x39160b3816d101d 0x391e2b9856114a1) (w 0x2bda4d6c9ad0ca1 0x2bde579856b040e 0x178a724c3e5069d 0xfca506c50b141a)) (q (w 0x164c6a34c25984a 0x31d663a87fa9a8f 0x35b2725c1fb02fd 0x2f926b6c43b086e) (w 0x75c39584a305ce 0x2034574879710c2 0x20e470f89bf08f2 0x8044b685af09d6)))) (q (q (q (w 0x1dbc70c44a387a2 0x20e62ac85890a0e 0xce46e980250a19 0x26526e9ca631416) (w 0x38664a687370b5e 0x205a6dbc0671b6d 0x13ac286850b0832 0x2f5440b85e49c3f)) (q (w 0x200c5058759103a 0x205e10981131c3e 0x2d72726c2fd14e9 0x84c65f4e4f9b9a) (w 0xd644a64e518226 0x10d441d4e519ca2 0x6145ae85e900c2 0x282c3c189c9103a))) (q (q (w 0xd3a41dc8030ff6 0x255c35386b504e6 0x15646f186131c02 0x20ec286850b082a) (w 0x1b0c48184eb0ca6 0x2bdc46081130426 0x23640a0899f09d6 0x216a139ce510292)) (q (w 0x216a6f1c5810b22 0x2e0c2fb8c590b02 0x2e0e5c189949ca3 0x394e62c85c510b5) (w 0x128e082838f0945 0x6643e7879503a9 0x228c1108e509cab 0x1ab466a4e51932a)))))) (q (q (q (q (q (w 0x394a72bc6c31c1a 0x228c1108e511706 0x38445344b83932a 0x221c65885c510b6) (w 0x384610e85951206 0xfba6bdc5bf1af5 0x34fc6d487b105fa 0x1e0453187d704aa)) (q (w 0x8141c881130ef6 0x6140338da49ca3 0x11943dc8e5102fe 0xe4408984eb1c36) (w 0x394e2db85bd040a 0x2f43c98c811649 0x142c42d81411006 0x15642c0859113de))) (q (q (w 0x394c43f8225193a 0x5dc4b384eb0b4e 0x230410283910226 0x1b5c13b834e93df) (w 0x35a454986751c02 0x196438e8a8d077e 0x221c2e2885b09b6 0x3802443c9031962)) (q (w 0x6dc0c781e71526 0x200c2e584cf0f26 0x16042c8850b10b6 0x240c27588870ab2) (w 0x19c5bd418f9182 0x11943dc8da51ca2 0x44c10283911c36 0x36a41f7488789d6)))) (q (q (q (w 0x9540dc80cb151b 0x1e0c3ac8793030a 0x45c401874d0fb2 0x8141c881130a16) (w 0x2c960ad82ae822f 0x38041a786b50656 0x1f6c20e4c818dae 0x133c26d82a4883b)) (q (w 0x395c4748e0f0dd6 0x381c19d47db9c1a 0x23a65318a0b12b6 0x197c2108ddb0e2d) (w 0x156461d4cb18d86 0x15ac1038b629bb7 0x38360a48e4a9c0f 0x2bda707c24519a9))) (q (q (w 0x23d270dc5af09d6 0x29dc57946818d02 0x2c8e1088b229c97 0x39460a481fd197d) (w 0x377a729c2111aa1 0x26fa6efc31b09ca 0x5242df8e279c4e 0x16fc0f88cbe9caf)) (q (w 0x16c47284e598292 0x1d646ec88489ca3 0x36aa72dc14b1006 0x44c713854100ca) (w 0x36ae33288f48a83 0x389e220866f14e1 0x320272ec191055d 0x18342864e5f84f6))))) (q (q (q (q (w 0x398e1b0890a9cc3 0x25224ffc6d313fd 0x19bc3464e6586ba 0x216c3b78c1b1ccf) (w 0x39a648186eb0dda 0x216c3b7866f0d09 0x1c4e2c487131cd7 0x474244844912d1)) (q (w 0xaba244c189024e 0x39a465940bf817e 0x184c30a84211a82 0x32ce30086c30ca6) (w 0x184c018870f0399 0x1b0c21481270c32 0x27fc1ad88a28063 0x39a603a89689a83))) (q (q (w 0x39b621482630c31 0x306c2108d090549 0xa9630a86130dd6 0x186266ac6c319a9) (w 0x1ab415246438c86 0x194c3618b8f144a 0x34262148d20854b 0x240c31a82a5133d)) (q (w 0x321472889949a43 0xf741ef865b11b2 0x394446c4e6f9206 0x3946118821b132a) (w 0x9ac2fc81dd1901 0x2bcc1468559132a 0x1dfc50587a10a16 0x1dbc10181850ef6)))) (q (q (q (w 0x23640ce81a91182 0x21fc1c1806b1cae 0x306c18d86ed0656 0xbe41fc84030626) (w 0x267c129811309d6 0x394a0eec903054a 0x2bcc43f88030f06 0x396446c89f30446)) (q (w 0x44c2758e511182 0x77473784048407 0x269c6a082030226 0xd6448f41dd93fe) (w 0x7764ff81dd0627 0x16042c88c4b01c1 0x1ac43f8c9d09c6 0xd4449b43f980c2))) (q (q (w 0x149a0eec9ff03ba 0xd3c2de86b5015a 0x38d46d2814108ca 0x14342b185750832) (w 0x298c4e48a770a16 0x94c19d87bd0f86 0x259c4d584eb133e 0x269c13d86d71182)) (q (w 0x20341fc8d8a815b 0x13ac2a0852b0b4e 0x6aa1fcc9671356 0xd3c0f581e30b8a) (w 0x386c4ca83f90282 0x2e0431882f7086a 0xb6449b86050c02 0x23045858e5911b2))))))) (q (q (q (q (q (q (w 0xfec056827b0dae 0x24dc5d18385134e 0x2c2c72c88d907b6 0xecc1d783b51182) (w 0xebc49b82031206 0xc4c6a089ff03ba 0x9ec72e40ad93fe 0x2b20d5c6d7069e)) (q (w 0x27fc69040ad8e6a 0x80e361899e83bb 0x1cd44ff81dd0625 0x396c57941dd815a) (w 0x35c217bc4eb1c0e 0x240c31a899f1836 0x2e8c16c82f7132a 0x2c2c46089371206))) (q (q (w 0x259c1c283af076a 0x7741d38d411356 0x27fc18989ff015a 0x386457b8994815b) (w 0x230449b80ad0e6e 0x13ac0ee83b5075e 0xcea056cd4113fe 0x15645a941dd9676)) (q (w 0x2b44ff894c85ef 0xe9e306833a815b 0x2034403875912b6 0x15062108adc87f3) (w 0x1ca2306c4cb1ccd 0x1bac383885b0882 0x162473547079206 0x162438d47298e3a)))) (q (q (q (w 0x19bc157885b0dda 0x1e8653489030ce2 0x2362383c6a50e0d 0x1f641438acf017a) (w 0x20e422c88030866 0xbe4175831d010a 0x216c3468e270882 0x1c1c38d85890ede)) (q (w 0xfa4281865b0f42 0x2304534872914d2 0xa1e05684eb1c86 0xbe421a8d390d1d) (w 0xe441fc8a3d0a4e 0x16fc0fa83d10232 0x13846e788d91182 0x94c14389951706))) (q (q (w 0x140c57a89371146 0x3572143c0ad09d6 0x2bd41b647078882 0x1ca6056817707d2) (w 0xa1a3d0ce010355 0x196c15742878e52 0x1bb4606871d0e53 0x267a56ec71b0d5a)) (q (w 0xa1e1438af795ea 0x2f8c4788dcd1c3d 0x278453b8a151586 0x32fc3de87c31392) (w 0x13ac12981130676 0x27ba59dc2130b5e 0x10f429385a719ae 0x105c2ac8b3b132a))))) (q (q (q (q (w 0x142c46c84150832 0x1e0453b8e0d0a1a 0xcec3de87c31392 0x187437984eb0226) (w 0x94c05689671356 0xef40ae8e5e882f 0x41446088d915c2 0x240c1c280ad1c86)) (q (w 0x3240428d4e887b 0xbe4181860d10fe 0xf4408c81f5147a 0x20f446c88c1077e) (w 0xfa44ca8b831b9e 0x18364518937070a 0x1832589c30d1625 0x94c20b88a3087a))) (q (q (w 0xe140568af5126e 0x29d2143c28715ee 0x30246d487af0cd6 0x387c28684190e9a) (w 0xe1c41d814b028a 0x2cec1098cbf071e 0x259c4d584eb0226 0x1bb40d54af78b5e)) (q (w 0x320413d8343055e 0x255a0d5c15d1c02 0x31259dc6770ce2 0x110425e846d012e) (w 0x6941a7885b04fa 0xabc195837b0342 0x25a2062c6d71206 0x216c224801b151e)))) (q (q (q (w 0x1ebc7138a710e9a 0x196406282d904f6 0x259c4d587030cfe 0x1ab460640c58e5a) (w 0x68636b871f12ae 0x3160e380c50399 0x10d46d98a351585 0x62c114845d10fe)) (q (w 0x2cec0d0867f018a 0x5040a7814d0ab2 0x128c1c7838717b2 0x4fc1e881050402) (w 0x140c24481ab11b2 0x259c4d584eb0a46 0x228c72188c11206 0x267c399899515ee))) (q (q (w 0x3952062c72d015a 0x1e1c61a8acf05ce 0x1d340028c090f5e 0xe3c1c3896d029e) (w 0xf4408282010946 0x41c08d8e430b5e 0x140d588d8800b 0x240c4b389ab018a)) (q (w 0x2bdc4518e431182 0x2b44cf8733132a 0x28442d40c58e5a 0x62e0e381cd033e) (w 0x8546ed41a196d6 0xc54163887f039a 0x684265866f0d12 0x1d7a0d5c65b042e)))))) (q (q (q (q (q (w 0x282c567850d0832 0x218c42e87d90f2e 0x156438f86df117e 0x2f641c3814f029a) (w 0x41410084a312da 0x13ac0d588d907a2 0x23042d789671356 0x196c15880ad1c86)) (q (w 0x31ac0248cfe829b 0x73410a855916d2 0x1a2418a82c710fe 0x68424d84cb0cde) (w 0x41c00288d9042e 0x1874275814d0236 0x23042d789671356 0x2b457b88a31c86))) (q (q (w 0x140c06284890cb6 0x2bdc4518e431182 0x2b44cf8733132a 0x1fc73440c58e5a) (w 0x24da0a7c19b029b 0x10f4143872d018a 0x267c4ca8af71146 0xa1c3968733126e)) (q (w 0x6942ab40c5815a 0x32820d5c6a10d3a 0xf8c09f42878cde 0xabc0d281ab0706) (w 0x1c4c42d871d0cb6 0x176c72188c114d2 0x1a8c34e80ad0a46 0xa1c35d890314a6)))) (q (q (q (w 0xb9e34d869f181a 0xabc46c85c50355 0x216c089865b1af6 0x165453488a30e3a) (w 0x240c52980ad1b9e 0x10d46e2443d8d76 0x14342df84150a4e 0x2e0c4e48a7711b2)) (q (w 0xcec20b87bd0f86 0x10f446081190722 0x13ac60682e7132a 0xa1c5298253015a) (w 0xb9e34d869f0d76 0x56c21ec2eb0d0d 0x390c4608ae10ce2 0xe1438a84170c1a))) (q (q (w 0x1a7c34d80ad05ce 0x1aec52982531206 0x1e84244818a85cf 0x105e481815d042e) (w 0x21fc04282291a05 0x199433e8c350606 0x2141148ade8913 0x18bc3448ac5063a)) (q (w 0x6ac3b7885b0912 0xa1c48183e9055e 0x6ae46c869b0d3e 0x21fc23882291779) (w 0x30d442d8303151e 0x199433d867d0912 0x218454844899206 0x149c4068ae90eb2))))) (q (q (q (q (w 0x9f4244862d086a 0x5040d583e7069e 0x4fc1e880050946 0x140c606841711b2) (w 0x1a741f484eb0a46 0x94c4b389ab0d46 0x16bc34d869f050e 0x2bdc4518e431182)) (q (w 0x1c34384899f132a 0x267c17387330e16 0x2b406286bb14a6 0x44c1098c3a818b) (w 0x227431a889a8357 0x263431a898e85cf 0x122631a8930882f 0x29fa21ec2f10879))) (q (q (w 0x18361f984a394e6 0x3144ff87a5133d 0x1a1e161868e818b 0x2e3c6c982cb0c29) (w 0x194c36186a50d4e 0x1b0c39686dd0e5a 0x1a1c30a42cb818a 0x1624356876f1b26)) (q (w 0x194c361871d0e32 0xd3c0ae836c8d0f 0x236435386b51c02 0x2b840828d93087a) (w 0x23043438385077a 0x1b0c05683e91c86 0x10f649b89030ca6 0x1a1e6c982c30c29)))) (q (q (q (w 0x12dc18e87c706d9 0x18045c78675058a 0x1a1417686870d5a 0x1b0c4ca8d7109c2) (w 0x2b41f4843d0ca6 0x1c7a21ec0c50596 0xe0a2c4c6eb0b12 0x6fc35a82af1c02)) (q (w 0x36c343830d062a 0x236405e808501c2 0x85410088a310fe 0x30ec0d5885b03de) (w 0x240c2ac87050b3a 0x1dbc3998995126e 0x6fe36186530b12 0x14343328a090ff5))) (q (q (w 0x184c30a84151816 0x1c7c35686df1b26 0x1b0c2c4876f037e 0x5dc1b641bf8ca6) (w 0x67c3b7468787d2 0xbbc17885430d12 0x5741a7854385d6 0x1ad470086871146)) (q (w 0x4146c988d90d4e 0x6fc1c283bd15c2 0x240c32986c309d6 0x2b472188c10b5e) (w 0x6fe49b8733132a 0x10341a2807500bd 0x12ec25b819b03d6 0x68460581c30966)))))))))) (q (q (q (w 0x364c30986150062 0x1dbc10b815d1206 0xc636186530b12 0x19cc0d0c2eb0d11) (w 0x38041a78191055e 0x39c63a88388387 0x9fc01e807500ba 0x20e2073c8a309d6)) (q (w 0x1994378872b0f1a 0xa2c3fe8db285d7 0x302c18a861710fe 0x2902145c6530d12) (w 0x12ec25b82eb029e 0x39c1a783c70516 0x167442d81c3053e 0x1ab435a86010e3e))) (q (w 0x16243b780310d4e 0x240c32986c309d6 0x57408d80fd0b5e 0x230408988a3042e) (w 0x6fc00288d91c86 0x259c49b8733132a 0x18c0ad1356 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,140752589668572),(2,17614238553308948472592525979749179413),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,810728206269186100),(17,693271812246240726328182636550),(19,7674638256168252850309),(23,8117414157133615939717),(24,42706581428307623715160126348832972841),(37,84929621543246900267909127),(43,8191250673024489439367),(44,122060220457095),(54,19948751844240868136501252),(60,5903665252851260727429),(67,136348636086288),(78,1121523314164293729),(82,1067465272343003277),(85,389300641935207681905832873525591345864708),(86,139094060081216),(88,9150553446643297149060),(89,29319919505397767626555414),(92,4422080338314117699579800034803847),(95,6862963503626974257287),(98,76472970616663204598292521),(99,549707643026093256057979797638),(108,57128128270896396512624776),(116,10404224882845128286229),(118,12544200348019135275027),(130,436884902009806879),(132,14942159953224739758086),(138,130857387475095),(139,9683574660187793367249644087812301420015674073094),(151,959382182505652377),(157,954848893111279751),(158,954862087519273109),(159,123160269340830),(166,136349710696585),(168,19948382936384840604368900),(170,1116980129031184516),(171,136349710737540),(173,1108012517094187174),(176,127008761233574),(197,5030582337589516297595698359279764),(199,12857055425155464893480620596348989056155071931378850383265812),(200,75564874335441879278280861),(208,1071986467646333095),(209,8080475631340185878675),(211,999901932284960910),(213,240188780772708477731258933273),(214,310374907631947240924395466014091417723028),(216,262463237744553761983627837444),(218,703177750596666467320108105748),(223,5213205740760207937006608086376468),(229,67405731857672160349945996),(233,17614096561584327188230061121174118446),(236,1153060606586691772),(238,1265544484197007380),(257,139104865919076),(271,716156463458975889),(286,130857387614421),(287,4612122914324513988628),(288,1711436585125814325),(289,127008022667411),(295,1139548711078707404),(298,11363649248705133256724),(300,10773348927599370608644),(306,810742502202318980),(307,1026915284316102788),(308,1026919682362613892),(311,2150190453584401461496005454520324),(312,210013231210558),(313,344406964819833897761904003842399483109401),(319,1035923583082487942),(323,135255434215631),(327,1139527817807241369),(334,307041168527758110209454997532),(338,9445872502352050094242),(341,1107983376008601623),(343,102266259734690),(351,136353871487006),(356,9445602264933595340945),(357,76473745379914300399460393),(358,125355601207437),(360,549711874266461908909560070291),(367,210013029539887),(371,1035953268821663768),(372,124825649438156246720233486),(377,127008694296791),(379,1265632997030903828),(387,32038895664264827462058000),(393,16644579368),(395,633894821650741259777816928425),(402,19949416080169151068422148),(408,37782695435645196773670965),(409,1866130252360779871084523250941964),(422,1031445275242373253),(434,10268082216),(439,210013029638203),(440,9334921799390081573009),(441,32038858743756181790359570),(443,210014103625815),(446,138555311210687),(447,9076897086833086128283),(448,9298023808193998979227),(452,36875705778900111823470621),(464,127008492937429),(465,1585320401255530525),(466,869298643609600157),(467,11363649250904626339860),(468,851279847053607069),(469,1139514621721690274),(479,864795044384989340),(481,1135012671898681500),(482,8302025743298779676831),(484,14094897806459651350560),(486,1441187618040832017),(493,869299742987010207),(494,106115691282594),(496,3416349),(499,105565935476894),(502,4612122915425703477313),(508,12654921344860387975188),(518,887298196832829572),(519,896305396087570564),(520,950348591616016516),(521,124804368744580),(523,1035953273653952553),(525,1135025313731870844),(526,1787984032748314628),(537,1026937276964839556),(542,77380587318577861956902953),(551,1035945575865442438),(561,123314344738325600836091970),(562,15053020595190753755202),(564,923326993851793540),(566,932334193106534532),(568,986377388634980484),(569,119860593524899),(580,1035926877120135209),(585,1153051262415405230),(593,176477924999219),(599,1153060607928934576),(640,981902380739747986),(644,12544200349122673803284),(652,120960574849172),(656,1130537661654278292),(664,122060220711062),(667,123709488226454),(671,12986944727088527310875),(672,1139544861513105613),(673,5030621946834590508937914329800854),(674,126035128804232467466305562),(701,14020088513049668362285),(708,9335151509363181977757),(720,42041906573284951457934968668837871772),(732,12617982821817683009561),(745,14021056788617746849869),(747,1108003719121903763),(769,15436906723),(771,66499000599473590939918484),(774,3468280653922062196768),(779,129757741613220),(781,130857387319462),(787,563003283292282909),(789,1108007568553975958),(793,130857387614374),(801,762644817124417448748444459028),(802,2535576054278599099717986134999084),(803,15384967400829514850329),(804,138555311210682),(808,1639370194458083372),(817,1135037413527748780),(822,1837529677708247086),(826,131407076245678),(832,115461603292201560465743966),(844,1927607717301207090),(882,1711436584052072507),(888,131407076188334),(894,15790975927630359339028),(899,8523404688230803103840),(910,1153060608667254972),(912,138555176222784),(916,1139541010336301218),(920,74357940935342691024781490),(927,1117014767808692356),(928,1751936540138848260),(929,67102393472023290916814995),(930,28412966877236173660692500),(931,1711489362825265260),(932,113260906021007),(933,1751958533056086060),(934,1823994134176776196),(935,1842008532686258180),(936,7748447747163028619411),(937,963862685744357416),(938,66497856775239681491239059),(939,4612100396326377136148),(940,3547445),(941,1769972931565568044),(942,9224480056518695886995),(943,1753254225954763819422961832527388271059811970501207703556),(945,3350797),(946,127008023117960),(947,15975263196342934249477),(948,3350799),(949,9150553390007911129097),(950,3481873),(951,16644784337),(952,3547409),(953,1445688469291827220),(954,25994340227052891329839108),(955,3350807),(958,11806208974137992675345),(960,3514649),(961,3547417),(964,3318043),(965,3350811),(968,3514653),(969,3547421),(970,3383583),(971,3547423),(972,3252517),(975,3449129),(978,136354877710377),(979,208915598762076),(980,14352044320389790793794),(981,15385147554160458506269),(982,14499618272979467206722),(983,1819512527466643500),(984,1842030525603495980),(985,12876304794493026664514),(988,14942340130748496445506),(989,124826092304153396034289690),(991,7748348669620493910163),(992,1787965337157812228),(994,10330320812410021150725),(996,9003002017000365400221),(998,80273342496875),(1004,3547457),(1005,5192923325414011229617768054988956),(1006,30225949706249592599789572),(1007,262474119257666047147430658054),(1008,4021840609817492029444),(1009,15385134053259932745778),(1010,3252585),(1011,8302030241949530955840),(1012,15385134050510213890067),(1013,2990417),(1014,14610298737421724516418),(1015,756685010740740136),(1016,1026900988382969956),(1017,954843394345042004),(1020,864771401797632064),(1023,76473708689095287870038140),(1024,1121526064957112516),(1026,114362363977861),(1028,19647258394216945212899348),(1029,11806479192864883712025),(1031,1134987379439861884),(1032,963850593599782998),(1033,8412679160296561352741),(1034,20605184100368234344513846969725632540),(1035,9683574666994936188622765056676698160219438653463),(1036,1035908187637710950),(1039,15385147558008749203476),(1040,13758922888),(1041,684627416702812184),(1043,3416421),(1044,3449191),(1045,1008886589873487968),(1048,11363649242107862130708),(1050,3449113),(1051,274854729019115366590001463342),(1053,844304426712134747995058151444),(1054,127008693756039),(1055,227056332455986),(1056,9335065928322052685958),(1057,1134992872366907445),(1058,51177427936563469212387987540404125700),(1059,1139534415078768788),(1060,51177427936563469212387987541813526534),(1061,125908377272456),(1063,117108659953811),(1064,125909182619784),(1068,9445746393866908729503),(1069,136354073264332),(1091,9683574657465866799758022283645675760782804181009),(1096,548888),(1097,125909181988997),(1104,11806353092076257017881),(1108,1139534415213011092),(1112,725166955677581328),(1119,1720442133703827487),(1134,1153045214430617760),(1136,139101979811997),(1138,1121517267924459668),(1139,127008761233577),(1140,69288037731723697135210547218877661190),(1141,7859069664260307075112),(1142,1121518367436087446),(1144,186922681524277),(1146,1121527164602957921),(1148,810733703222796349),(1149,1153045214564942031),(1151,3579091735398031007769),(1152,125908847075538),(1154,9187491976835109216406),(1159,8486470664935945076903),(1166,4612122914324849532953),(1171,262468981064678267941168398340),(1178,29319919527907518755242016),(1182,240188176051521727687804821529),(1189,11363649245956354228265),(1193,3579051193653321211926),(1194,1724914395572043808),(1195,626471413061253001856599474333),(1197,15384967400829514850324),(1199,1139531116677685405),(1201,968373436358566035),(1202,4612122919274463871008),(1204,136349240836228),(1206,436899197338763296),(1212,122060220833951),(1219,981902380337037398),(1225,7748182557097831983063236356816940),(1230,1387177408666705956),(1234,1720442134777831503),(1238,32947139744644019507281964),(1240,119687567279483363183394882),(1242,12618036870511105556559),(1243,626473226892776360596723966005),(1244,2892057),(1245,309514329740841444447195701270),(1246,210015110283326),(1247,1540282755446382614),(1248,1878069770868924493),(1249,210013029818430),(1250,28412966809682178847457288),(1251,11363577188362316300313),(1252,3383639),(1253,3416445),(1254,14056855885013754445856),(1255,4612172460519766851664),(1256,4612172460519766794272),(1257,37783433323428041827393568),(1258,1873533183275270176),(1259,2810137),(1260,1265563178176757782),(1261,1540282755446104086),(1262,130855843242033),(1263,12544348973408069525524),(1264,3383679),(1265,3137917),(1266,1098995421160833157),(1267,117112082702469),(1268,11363464594523139842073),(1269,66798649100343070398029832),(1270,4612100385331395133472),(1271,191585055368475087366784322924941922401098783389032473),(1272,3468402264857574031380),(1273,1116981224716894238),(1274,1535779155818987590),(1275,945823066162697938683457708076),(1276,2251609940124593083105291987853375),(1277,194072191680574),(1278,4058720597062372016160),(1279,2072825),(1280,140754200477909),(1281,176479804309566),(1282,3449141),(1283,15348127970173423058976),(1285,3416405),(1286,29319919527918515348176916),(1287,29319919527919614859722784),(1288,194071185047614),(1289,1108012517094514854),(1290,3514721),(1291,1139531666433941652),(1292,2629941),(1293,127008023134358),(1294,210015110414430),(1295,3449173),(1296,1866192158128120523177374324523020),(1297,25692699239112873404039188),(1298,1153060608197230779),(1299,14094852763866106617878),(1300,188574432346206),(1301,1531277205727518788),(1302,1139527817807437981),(1303,1099002018432434381),(1304,210015110414398),(1305,122060220391559),(1307,15101116552),(1308,4612077867332318527519),(1309,4501500985682430394400),(1310,160950945671151468505186172948),(1311,120960574922900),(1313,140752589652128),(1314,68725181423645),(1315,210014103650355),(1316,6198795141428650868776),(1317,136905640345652),(1318,1153060608197492924),(1319,16980549716),(1320,262470492037476332793191841836),(1321,16980549684),(1322,968383332164452484),(1323,56494056015493839417948360825565659140),(1324,9445872513898734067869),(1325,9224493560170953719986),(1326,5866771764703707406471),(1327,1139527817807241364),(1328,1391681012522254396),(1329,3416373),(1330,1153060607593439420),(1331,1153060607593390268),(1332,1153060606586618013),(1333,1535760461839237140),(1334,1108003719927292039),(1335,117111746961555),(1336,130857387475110),(1337,3137857),(1338,4058707070319363227680),(1339,3514709),(1340,725163659088871452),(1341,1585320401255964704),(1342,139104194699489),(1343,210013029646387),(1344,9445872500154973159629),(1345,1531270607113969684),(1346,1153045213624926301),(1347,140754200223957),(1348,1153052360450875589),(1349,9445746390018014355616),(1350,1000352269719158943043243311136),(1353,1153060606787821737),(1354,1860038328989499414),(1355,703187724824897537175839735820),(1356,3121461),(1357,4612068869480053448724),(1358,37783433282875301464145940),(1359,1711436584387518493),(1360,117111746961556),(1361,139104933036257),(1362,208915598639164),(1363,792359005102975345869925654588),(1364,118211795796103),(1365,138555311251631),(1366,7674624745369370738828),(1367,16710533144),(1368,136903425425432),(1369,1715907196182986784),(1370,1134993975838253151),(1371,37783433282890147018801172),(1372,125909249728676),(1373,1387199398496583700),(1374,74357940935341591244529842),(1375,1445724208050700348),(1376,990909030104211589),(1377,1540284404713799750),(1379,1387154318989631508),(1380,711652310518341665),(1381,3449175),(1382,4501397412237050896406),(1383,1441205211434975263),(1384,31240779577655527425639675988981227375052806209540),(1385,1711498158918287452),(1386,37783433305411993916112928),(1387,37783433305410893599178784),(1388,262473514794756239832709087236),(1389,10330559504839942021139),(1390,633901773749102415626188062882),(1392,1139514621251829917),(1393,4501442454832206561312),(1394,9224471042172615540923),(1395,4612122915425703395350),(1396,3514711),(1397,114362363814021),(1398,37782916796576829731733536),(1399,29319919527907518889558048),(1400,76473634987712128990462130),(1401,12544222866021097578525),(1402,140754200461543),(1404,140754200477925),(1405,4612235510912603635741),(1406,19647332235247982129446932),(1407,9445868003702574022860),(1408,1544788004811014176),(1409,1445724208050831420),(1410,37783433354935644281241632),(1411,12544348967910376710169),(1412,4612068869479717904404),(1413,810733700538114069),(1414,37782326446705681365180436),(1415,4949474988139360190908788021829652),(1416,1531291499445788692),(1417,7674633752569565028488),(1418,136903559659584),(1419,2629913),(1420,1531274456545517588),(1421,4612100396326712680473),(1422,9445868003702573760684),(1423,549697972062271710891632468118),(1424,1153060607593193645),(1425,10330613552982870114321),(1426,74357461319977529968476322),(1427,123314344747336099095494722),(1428,15385147574503235821645),(1429,1531305793096949828),(1430,2398355975300804935697),(1431,475423382946137693177195593753),(1432,1783483730447679532),(1433,37783433354950489835978772),(1434,37782916774043986845630496),(1435,15385147560759206117436),(1436,1261083214357930004),(1438,1445673074249875476),(1439,11363577184513824161817),(1440,71333560125763489279221905),(1441,66497856775238581375606917),(1442,19647332181193240051105800),(1443,1139536614974202029),(1444,1531332180906229780),(1445,864776896871931929),(1446,29319919527918514005606420),(1447,1265558230038773780),(1448,846825343151766330858523050071),(1450,2810165),(1451,118854636663162253121731854344),(1452,1540340480477945938),(1453,13154525320),(1454,1540284404713824326),(1455,12986944724889839869981),(1456,12987070831177568067609),(1457,27808430166941764950343700),(1458,1126004373065261210),(1459,16020111946448387969286152),(1460,3579082729299630407712),(1461,1139547059999326365),(1462,16980582631),(1463,14430027923),(1464,1098995421160382485),(1465,1031448573777313925),(1466,1445673074249875464),(1467,1585320401323089952),(1468,136903425425472),(1469,10330415389651463372805),(1470,136353871487108),(1471,33551491928950896100589612),(1472,130857387729071),(1474,37783433354946641343717405),(1475,309521885785468468857410125844),(1476,1153045214095073440),(1477,9445746390018416705693),(1478,9445746396066401747101),(1479,1153060609606852796),(1480,1108012517093875847),(1481,1008893737839919200),(1482,127008962699430),(1483,67102393539577835217404049),(1484,7674638256169192398983),(1485,14020088513048594579485),(1486,8301827554674377588872),(1487,4612077876679308206105),(1488,134155788370125),(1489,1139516821281816738),(1490,12544348966810663952413),(1491,1108016365720871110),(1492,9445872510600199241915),(1493,1720443782971269151),(1494,983009019136208714960300400665),(1495,139102516822221),(1496,15053034108739421585474),(1497,1117015317564457119),(1498,74962477582580656228262038),(1499,1139547059596730527),(1500,981897982156111924),(1501,981897982156210240),(1502,7674638256169058181253),(1503,4612122919274463854624),(1504,12987070831176964505632),(1505,208924121587772),(1506,114859759342597481028755488),(1507,968387732626989206),(1508,4612122918172804513823),(1509,1117010915759415428),(1510,14094753691269427855407),(1511,6896281739058667973788143892611076),(1512,1098981675319459988),(1513,32039854998555396720312336),(1514,11363649242107861958661),(1515,10330559509787811454981),(1517,37783433354935644885319712),(1518,14942340134597927993410),(1519,9335079445721360416944),(1520,77380587498732848476881044),(1521,25636462686),(1522,63472786966907651102848931733105393708),(1523,134702322122836),(1524,389329884951174371177438968872876080545810),(1525,130857387704535),(1526,1441220604597854240),(1527,14430126215),(1528,108312969494662),(1529,1585320401322639391),(1530,127008023158934),(1531,1391629878721429524),(1532,9076766462650535428255),(1533,623995532539951397781544075412),(1534,7637744768021773295756),(1535,1040449725315408017),(1536,8043748802220791185540),(1537,1153060607526084765),(1538,269902968788186869195566759980),(1539,76471568700152851159310493),(1540,14905446628855839596585),(1541,130855843766437),(1542,135255434215599),(1543,1950127362490720288),(1544,74961075454362628134158481),(1545,12987070831177568526368),(1546,12987070831177568362525),(1547,563000535318749216),(1548,208919893876828),(1549,106115355779234),(1550,4501428928088392564768),(1551,19647332235236435579551764),(1552,29319919473846178935898120),(1553,7674633752568625479820),(1554,19647332235236435579535368),(1555,13758505093),(1556,1711436585126035547),(1557,1108003719927685279),(1558,114362498031751),(1559,13288743047),(1560,13960265861),(1561,1026937277233332422),(1562,495449289687171103),(1563,9002970490152766840979),(1564,3579060210200840740884),(1565,29319919527918515347783700),(1566,923346788416626824),(1567,138555311235258),(1568,14899929223),(1569,8523395679379461947524),(1570,4501501003276764282912),(1571,7674633752569565028492),(1572,13959757895),(1574,11806208974138261053457),(1575,12544240884268098854917),(1576,14020088513050138124341),(1577,4949465080691734459407733284421783),(1578,959375034069352613),(1579,106389051217826614702506001),(1580,1153045213557817503),(1581,1035950524204638342),(1582,1121513419298078868),(1583,15503909011),(1584,6198822165229935296552),(1585,9335178535360133865692),(1586,1153060609606852828),(1587,1153047412648550576),(1588,127008023118020),(1589,29319919527919614859411478),(1590,1108007568553951385),(1591,7785255666367503343748),(1592,9003002020299101733012),(1593,1099004218327867565),(1595,1139547607808000064),(1596,1099008066954502308),(1597,1121526065091354820),(1598,75566940623003356736667826),(1599,1098999269787607236),(1600,8523170472460058615958),(1601,1153045214430232721),(1602,140753327890608),(1603,4612122917624860639254),(1604,140752589668512),(1605,75566940623003906559590578),(1606,1540278906014343187),(1607,1098999269653364869),(1608,1121517267790217349),(1609,1950076232515371028),(1610,10330568523584068886553),(1611,1535760461839351828),(1612,120960574529669),(1613,1013431976714305681),(1615,1013430876867125405),(1617,125908377288852),(1618,1441187618913255455),(1619,11363577191111095369757),(1620,1040449725517054102),(1621,1067452079008948356),(1622,77380587633871626241056925),(1623,9335178530960543547549),(1624,1153060608197492941),(1625,633901773822830844024546820264),(1626,127008962683044),(1627,129757741752484),(1628,1265563178176782358),(1629,9445746397715132317841),(1630,1108003719927685270),(1631,28412966877236173258014740),(1632,1098995421161300116),(1633,12617996332616565071891),(1634,11806208975237504303121),(1635,140754200355045),(1636,1108007568553951367),(1637,140754468937943),(1638,1121518367436087431),(1639,125351238328361),(1640,74357461301979076927676551),(1641,136905574064343),(1642,139103590695076),(1644,123709353894045),(1645,1153045214430625887),(1646,188022998622275),(1647,139102651064525),(1648,1139528917520195737),(1649,13893140616),(1650,1098998719897100436),(1651,12986944728738600050713),(1652,127006747459719),(1653,123709487833223),(1654,1013431976714674336),(1655,1441187618913247257),(1656,125908847075476),(1657,1098999269652856979),(1658,125909182128261),(1659,125908376821907),(1660,8302025739450421870751),(1661,9445872510601273245907),(1662,14020088513049064382509),(1664,9187469458837173674137),(1665,62871706577752443885592712),(1666,7563957791726800871560),(1667,140751381332143),(1668,1099005318040723589),(1669,1099008066954502340),(1670,125908377272518),(1671,125908511531215),(1672,129757741613093),(1673,11806353092076257116189),(1674,125908847091925),(1675,1108007568822427798),(1676,1099008066820137156),(1677,131407076245681),(1678,8449559153044570308740),(1679,15101100168),(1681,968378385436033174),(1682,1008928926910234782),(1683,123708212846745),(1684,1139534415078768836),(1685,134705678311574),(1686,1008928925903593630),(1687,29319808824936074953621524),(1688,1387207095547764756),(1689,127008023134361),(1690,262472003526792244406432153644),(1691,96718677692073663508422681),(1692,1067478470241157318),(1693,981901280825409620),(1694,1076486769141743812),(1695,11363577188362718978073),(1697,4612181467719021535264),(1698,1121520016703504543),(1699,68010231796101449700802584),(1700,14020088513049064284205),(1701,37783433305411992103944221),(1702,1022438075987951764),(1703,8301827550826086908040),(1704,10330361346455935025169),(1705,125908511531156),(1706,125908377297060),(1707,1720443784515035223),(1708,10330307299411780313096),(1709,10330568530181138620424),(1710,1008926177124515936),(1711,945892588104166460805685567520),(1712,1585320401457225760),(1713,16980582615),(1714,1157562007659970644),(1715,1116979029519540358),(1716,140754468847821),(1717,8276094660117651752209828521984032),(1718,2150190460839210870385628521054212),(1719,14899929235),(1720,1153060608197533872),(1721,7822122094977765023765),(1722,954848886466486293),(1723,9445746396615688069273),(1724,344406633689511835010640628095389443211412),(1725,3210116310529996955668),(1726,119687567288493311217205314),(1727,936857587298771077),(1728,990909029970133125),(1729,1022421581635739802),(1730,1540278906819698713),(1731,63473172402018691619650015179443634207),(1732,10330316306611169271816),(1734,11363649245956354154516),(1735,122406174390860263425384454),(1736,1711436585126060123),(1737,73753182891143742128226472),(1738,846844077627690162641904517140),(1739,15089914069593136472110),(1740,7342691439533838475398),(1741,492749102924242514252317917318),(1742,1139534415213011140),(1743,1139534415213011077),(1744,1441187618107940889),(1745,1391648023146627120),(1746,15089828501747556081668),(1747,1441256888481579040),(1748,1819512527936544812),(1749,1121523315975774305),(1750,990909025943101573),(1751,17614238560735380151424580822902341649),(1752,7140101486756447433685257303564308),(1753,11806353092076256960529),(1754,10330568516986596392967),(1755,17613609744135223638407868587557593094),(1756,14094852772111974023247),(1757,945862663575195233759448121438),(1758,30225949706249592599814150),(1759,114855036976131106944147509),(1760,1711473419906539573),(1761,93091014645392451370721300),(1762,15101116612),(1763,1108012517094375559),(1764,11363487112520941248532),(1765,59847953106111429574983815),(1767,1153060607928541337),(1768,139103590449316),(1769,69288037731723697135179020372218626054),(1770,77380587377136757713928349),(1771,10330320810210796642311),(1772,11363433064927097757716),(1774,1135026966690889852),(1775,140750441554031),(1776,1099004218327802020),(1777,1139547060267884750),(1778,981897982156013608),(1779,6641539518845151330325),(1780,59243416400319521383055493),(1781,14020088505352482988085),(1782,114859316620739711664037924),(1783,14905446628856040955950),(1784,6198808639032118452264),(1785,8264952076524132671509),(1786,810733705034899477),(1787,8412399899736201928725),(1788,8412526029114077519893),(1789,102266461036706),(1790,5131994375935408803559223275454609),(1791,1013398437381013534),(1792,105014904504479),(1793,25691629156803867679301638),(1794,9445872513897727434914),(1796,15089819494548301324294),(1797,1062184593820167800035664404501),(1798,10330568530181138620436),(1799,1139544861513105571),(1800,9445872512799557804189),(1801,77378373754336014845100192),(1802,136350113390724),(1803,1116978479696093205),(1806,1117016417478754461),(1807,462801633332184017079218392570527962292244),(1808,9150598493086273863839),(1809,9335119980315284979874),(1810,2150175607069896720337864199553028),(1811,15503843494),(1812,309514329408786528776199782420),(1813,1013431426018943123),(1814,1927609368179474524),(1815,9445872500154972758173),(1816,15369609380),(1817,227806659927573427674333478929),(1819,1360489753617170144185781189860499247757164550),(1820,1035945575193837702),(1821,129757741392005),(1822,9150301219222755262596),(1823,1117016417277452494),(1824,135805055565988),(1825,3579060210200840937501),(1826,1134994527406293116),(1827,2535563671855448907461402672087084),(1828,9076599821217180147862),(1829,15827743311141397766173),(1830,33248928320056223494045713),(1831,871613154393576500822507380768),(1833,10330613552982870097937),(1836,3210116291838165065748),(1840,12544240880419606929428),(1841,136902083084328),(1842,16710983744),(1846,1099004218327867525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676425,get4 s2676425 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676425 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x380435385431af1 0x1c441de8ae11b26 0x23640ae82170062 0x3f408980051146) (w 0x26ac32986c3037e 0x390c460890312ce 0x24dc3998995015a 0x1606282cb087a)) (q (w 0x205c19b8b551369 0x2b42018c11309d6 0x1a4c71b841907f2 0x247a018cd2f0062) (w 0x2dfa002c00513fe 0x31639387230796 0x1ab43768c0d055d 0x53e21a89c481cf))) (q (q (w 0x1a020dfce0103d5 0x17f20e1c6ad0dbe 0x172c2f9428b843a 0xd8c44542cb8992) (w 0x10f63768e2285d7 0x1c5a2a1c77b1ca5 0x60a340c65f0b3a 0xc84528468780ca)) (q (w 0x1c1611585fc8e07 0x2b8438d843d0e39 0x1c2613d8e48887b 0x126221ec5950879) (w 0x10842ce84d90136 0x49c5a1459d8cbe 0x1c361f4836c8e17 0x1c22251c4a315f9)))) (q (q (q (w 0x155428047098dae 0x29fc19b40f981f2 0x1f3c3e889e114c6 0x3e41c1450187e2) (w 0x2922aac32b15ca 0x1ccc25740a5892e 0x1c463998dce895f 0x3222389c2491c1d)) (q (w 0x1b2c73647158e72 0x1e363998d708f0f 0x1a023d0c6d71819 0x102c49346818d86) (w 0x16e627885b88f8f 0x5423eec4070fb9 0x10246de41519122 0x205e0898e028ffb))) (q (q (w 0x2c3221ec6c30879 0x101c56c48398aee 0x1f7e20487de880f 0x2f7a493c4091ad9) (w 0x13c46974a098f1a 0x27de5f189f6946b 0x1ff2389c6c30e25 0xe7c3d540438086)) (q (w 0x47608e82d08f57 0x2bd2168c10d1cb1 0x11523fec6bb0e5e 0x12520c415086a) (w 0x169c38a4a8f86ae 0x1cb457a4a9183de 0x17142c085f2958b 0x1c74376872895a3))))) (q (q (q (q (w 0xc2394cae10e36 0x52c27581ab0ace 0xc62d78213197e 0xce20d5c361151d) (w 0x1d645058dd31cc2 0x347a56cc80d100e 0x29fa56fc061082a 0x2ba456c8da910c2)) (q (w 0x18e401889b5071e 0x10646d2874d105a 0x52c28682731c3e 0x16bc65f883b028a) (w 0x26ac140896709d6 0xc605682130356 0x2652139cb5911cd 0xc60d588a30062))) (q (q (w 0x32fc68489ef133d 0x23040a08e15040a 0x35ec46c8e111902 0x9dc2708a931206) (w 0x228c4d580ad0e66 0x221a56cc1ab0062 0x89443f81170ac6 0x5140a58437031e)) (q (w 0xfe465f85270282 0xfa44b384eb13de 0xe4410289a71356 0x35ec46c8e111182) (w 0x228c05680050e66 0x7b208bc1ab126e 0x12ec25b8a2506f2 0x1a146fd885b1c2a)))) (q (q (q (w 0x1e342c085911c76 0x45c4cf87db0ca6 0x35ec46c8e111c02 0x138454983e91206) (w 0x1401880ad0e66 0x45e0d589371146 0x6ac49b800515b2 0x5041028cbe831f)) (q (w 0x384464089ef1182 0x240c13b8d7b11b2 0x228c4d580ad0e66 0x1b0c4cf81170356) (w 0x13843998a93031e 0x6ac49b80050062 0x1a94358834e8063 0x63e2e28e20822f))) (q (q (w 0xc6018835f0009 0xde63b7867f0b11 0x10d40c289d71585 0xde422f845500c2) (w 0x1ca441d850d082a 0x23042ac87090776 0x18d461c8c3b134e 0xc9c363890309d6)) (q (w 0x236410985af0062 0xde60d580ad1af6 0x13ac2848a4116d1 0x45c17881a087f3) (w 0x1bb45a38e01055e 0xfe42ac871f0d5a 0x240c1dd85890ede 0x194c01886c70356)))))) (q (q (q (q (q (w 0x1e0c729887e8343 0x2d7c1fc882509ca 0x20ec0d088c10ad6 0x84c2d78379133e) (w 0x6ac0568d7b11b2 0x228c1098cbf0282 0x2b40d589950b5e 0xde61aa80308343)) (q (w 0xde40d08353123d 0x1ffa0d0c1ab0062 0x18462443798de6 0x1e0c4e481850a4e) (w 0x39a1fcc8030ff6 0x35a4702844f0c52 0x347c22a885b00a6 0x156420a8b210596))) (q (q (w 0x148c1fc850b0a1a 0xc40d5890309d6 0x236439984e115a2 0x228c0d080ad1af6) (w 0xde446042cb8356 0x228c0fd820511b2 0x6cc0478a8c87f3 0x1e043b687d701aa)) (q (w 0x1ac18181850efe 0x8943fb887f098a 0x15d42fc87ad0f72 0x176c4b389ab0ab2) (w 0x8942fd408f923e 0x1e0c0c2806b10fe 0x247c047850b1006 0x228c270873309d6)))) (q (q (q (w 0x23042db85bd0b4e 0xb2c2df88d906f2 0xc40d080ad07f2 0x23e01883530356) (w 0x23a06ac07508b9 0x1552018c03106aa 0xeac70082af0dda 0x1b1c3008709168e)) (q (w 0x2e5c58f408f864e 0x132400641a19c02 0x8140bf41b389aa 0xde601e89688597) (w 0xfca1fcc2510671 0x84c44144a38946 0x83c5a244bb841a 0xdbc14e44c580d6))) (q (q (w 0x22841f982fb05fe 0x3024146429d8426 0x52c1a7874d04d6 0x21fa26ac14102f6) (w 0x1e0c0e68b230432 0x14a4635880d0ab2 0x135436b87a48a13 0x3f44cf82cd0a12)) (q (w 0x247c10989671356 0x18845b442cd8496 0x302438f828d0ab2 0x52c26a874d0d4a) (w 0x2f4a0bdc21302f6 0x36ec59185e90cce 0x156c2b387831036 0x31ac40689c90ab2))))) (q (q (q (q (w 0x84c2d784eb0a52 0x23c4d3817b015a 0x240c27585030a46 0x1e8c52981030222) (w 0xf4446c83cb078e 0x1f5c430829d064e 0x1bcc2d7810d1c16 0x2b43298113126e)) (q (w 0x38544d589670062 0x236419382cd04c6 0xa741e383d10796 0x21841dd8bd10496) (w 0x24dc52987d70f46 0x44c08681031c16 0x1bcc4518e170222 0x26ac01880fd09d6))) (q (q (w 0x23e05685af123e 0x23c0bdc3550009 0x1162047ca8f132a 0xb3c0d6429d80c2) (w 0x300c38e8be10dda 0xb3610e85f8835b 0xeec2ca81ad14b1 0x23c01880fd0e66)) (q (w 0x5ec70b41ad800a 0x5ee5478031035a 0x6b610e818f0bf1 0x7aa26ac1491599) (w 0x38040c780c31c2a 0x216c26a88d9043a 0x1c7436f82630cbe 0xeec52c8c0317c2)))) (q (q (q (w 0x10f40568937053e 0x228c70b81130b2a 0x23c01880fd09d6 0xd540bd8a8f1206) (w 0x160478733000a 0x12047c43b02a1 0x24dc08988a306be 0x12018c1ab0062)) (q (w 0x33e2002c03106a6 0x11dc3ee40318992 0xd3c1e3872a815b 0x18c453886b50cca) (w 0x2b0c29484350282 0x16bc36b89c913c2 0x54630f85268187 0x1b1c1d58ba9055d))) (q (q (w 0x5c006841282f7 0x1a7c38d41ab8026 0x1cb436e43ab8d5a 0x293c36e870c887b) (w 0x1c32284c0050dae 0x2802284c5090e5a 0xf244fc45638e5a 0x35845f189c30e46)) (q (w 0x102c348882510c6 0x15d61298b668817 0x5042fcc9d902fd 0x5145fb83388c43) (w 0xf244fb46298646 0x13cc0a285f88d8f 0xcec12b88448bf3 0x36a41f946ed84aa))))))) (q (q (q (q (q (q (w 0x145278ac48e13 0x1dfe27b885a8e1b 0x1d644f08a470671 0x297a3d6c8251036) (w 0x372a3edc12309f2 0x9f4224816d00e6 0x1ffe4dc817e8fef 0x20ee2d881490bd2)) (q (w 0x1ac3d68ddf10fd 0x1eb61298c210bd2 0x2e8c443c6710d19 0x2b721b8c3710636) (w 0xcec2f283850ab2 0x1dec3c18a63104a 0xdc446c49b98dae 0x394c0bf887f0292))) (q (q (w 0x293c3d684bf1372 0x94c2d78903000a 0xf7c18d8dd486e3 0x81c46c887f1182) (w 0xdc40f781fd0422 0x228c49b8cb3133e 0xd428c4371923e 0x26e62188b730f5b)) (q (w 0x14244a6873506e1 0x100444343718e1a 0x13845218add1746 0x293c39b858d0dae) (w 0x2654002897b1206 0x14243868371129a 0x14266af85e886e3 0xfd2386c31f069d)))) (q (q (q (w 0x36524ebcda91812 0x7324ecc2530b4e 0x7aa4f7c0970266 0x25ea4fcc5cb017a) (w 0x1c32512c00506c2 0xe445778337078e 0xd844a688c10b5e 0x2dda386c2770dae)) (q (w 0x5043864a41904a 0x1c362cd8b4b0ab2 0x1c340bf87831481 0x1c362ac859b1696) (w 0x1d3412b8653133d 0x196c15782d91bde 0xcac38f8339066e 0x1b5c1a78117063e))) (q (q (w 0x253448189671356 0xb5c34b8aba822f 0x216c56580a104e6 0x18bc39384b310be) (w 0x1ab436f86eb11ce 0x37ec1c8871f1182 0xf8c2d784a30cb6 0x236408b83c71c02)) (q (w 0x5040a481450296 0x9dc36b8005149e 0x45e4a682131206 0x14a412bc4f10815) (w 0x1e0c4e4894d0b5e 0x84c08b817f0ef2 0x18743868361129a 0x149a08bc371144a))))) (q (q (q (q (w 0x165c42d42739452 0xf1c251440b8b0a 0xc7c34b8621069e 0x9dc36b85af066e) (w 0xe141b0894d0426 0x30a08bc371022e 0x253413b861d04ae 0xd844a682130b5e)) (q (w 0xdc408b87bd0eb2 0x95e1b08994822f 0x24da08bc371022e 0x45e1b8811706c2) (w 0x1c5c25784cf049d 0x320416983111526 0x240c13b86d715ba 0x76c001424f86c2))) (q (q (w 0x25ec2c6824f1486 0x93e0028a4f06c2 0x22fa2cbc38519dd 0x1634527871b0dbe) (w 0x1f5c2cb800512f6 0x38343bc878113c2 0x165c12788d88b2f 0x128a127c361129a)) (q (w 0x1ccc127459787a2 0xdc41ac8371022e 0xb2c15583f2822f 0x93e1c88d31040a) (w 0x1994538861b16a1 0x1a444e18723078e 0x272436b85af0186 0x37bc37640c393c2)))) (q (q (q (w 0x2ebc3578c628557 0xc8419b461b8cb2 0x45c1b088a28c43 0x32b409c411786e2) (w 0x240428c86af09f2 0xdc621287370b1a 0x1d52386c1230031 0x48c4b447178246)) (q (w 0xcec15983f68e4f 0x32d444d4755871e 0x28966ff88ae91cf 0x1ca43d086b30a35) (w 0x1032394c59b0d8a 0x10ac2398013002e 0x1ca446044318862 0x45c08580fd1206))) (q (q (w 0x1c7a394c00512f6 0x56c3178ae10cee 0x166c52f86af0d66 0x1b5c13b89031182) (w 0x25ec08580fd0d8a 0x36a4450415b800a 0x1ca40ad836c9453 0x1cd43944117822e)) (q (w 0x52c3434117822e 0x45e08b893682b7 0x13e427b8473081d 0x11042248427083e) (w 0x1a1e22e845f0a36 0x18c45c882470821 0xb422886b309f2 0x1b3c343851b0a32)))))) (q (q (q (q (q (w 0x45e5b6811688a3 0xfdc1f983cb1811 0x1ca620f851e8d0f 0x16dc520c4f10a51) (w 0x92c12988e6948f 0x294e10c8dfc91cf 0x2b1252cc1171145 0x1444a8a590d8a)) (q (w 0xd6c4a64a59822e 0x2a3e05a80da951b 0x2a4e399858d1485 0x2122336c7b10cd9) (w 0x1b0c63c4849807a 0x2b166d1894a9577 0x194c2128d191945 0x13dc28b4acd8d8a))) (q (q (w 0x2b66362858515a3 0x298c4e489db066d 0x267a4edc77b0ef2 0x276c0bf4add8c6a) (w 0x216a57bc10b13b7 0x1e0c5914b0d9a0e 0x196c162868a963f 0x104409c851e858b)) (q (w 0x11cc00b800d0026 0x197e362865f0862 0x61259dc6971585 0xe4408581dd83ba) (w 0x2de05b80dc9687 0x4e206ec4cb08b9 0x23ec3bf4b4581de 0x94c5a1477f9202)))) (q (q (q (w 0x33ec6944b43840a 0x163436284310cbe 0x2d1e23984108cbf 0xd3435786810026) (w 0x10c432f8d290fb6 0x2c840bd465f8b1a 0xf3c17d83f482f7 0x2d2e18682ae8d03)) (q (w 0x8645de8b990fdd 0x15f63d9857c96a3 0x1f123d9c0691b49 0x1a45bd47c580d2) (w 0x27844e4850896a7 0x217c5658ac28a13 0x16bc2f483c9093a 0xe5417f83f696ab))) (q (q (w 0x14a402487de96b3 0x13346f24b5f8a4e 0xf5439544cd89b2 0x43c080874e96cf) (w 0x2dee212845896ef 0x13c41bb861f1585 0x13c40a883768c3f 0x13e4092851a9707)) (q (w 0x93e085824e9723 0x2e5e12282491571 0x186e2c686c50c35 0x2e6622f805308a9) (w 0x17e20b6c16d069d 0x135c0064ba98202 0x43c3a64baf8996 0x52c21d852c97a3))))) (q (q (q (q (w 0x2f7e2798cc297b3 0x117a5f0c22f1935 0xf645b24bf7852a 0x5b613e816c87b3) (w 0x2d9639687351299 0x1ed2601c6351289 0x247a3dac3050e96 0x10ec4e24c0d8c6a)) (q (w 0x252a61cc14b00ca 0x8341c883f71432 0x39e35280e69433 0x1f32624c39317b5) (w 0x312e009800d002e 0x24ca631c4f50a5d 0x29cc3924c759b7e 0x32061b189aa98f3))) (q (q (w 0x13246b78c310f99 0x326e4c28c41087e 0x14ba5d3c66f174d 0x109c3e64c9d8d42) (w 0x18ac6318ccd18a6 0x23f647e84f50d7e 0x111448d86351345 0xe4c4994c5386c2)) (q (w 0x7ec5ed4ca186ae 0x190431d8ca107a2 0x235c650ce65135e 0x314e629853102e2) (w 0xf1c39289e318a1 0xd7469189331292 0x16466486b706ae 0x190431d87cd02e6)))) (q (q (q (w 0x1666b786d90c7a 0xd5c49981130c85 0xe4c42b87590d7a 0xd74499894918a2) (w 0x1acc625842f06ae 0x235c0b889051a2e 0x314c4cd80591942 0x18ec6b788fd12ee)) (q (w 0x26ac4d786d90c82 0x326c4c28c81113e 0x16455189aa80b3 0x332a02cc9850db2) (w 0x1cbe4d586438e5e 0x23f60fd83d11891 0x26ac44f872f1941 0x320402c85c911ae))) (q (q (w 0x5cc3e64059930a 0xd5c4d5472f82d6 0x3126563850a93c7 0x2d6a625c2131cc9) (w 0x2c14181887d00fa 0x1af436e872d135e 0x252431a899b0852 0x18ec1b0835d1236)) (q (w 0x268c62586d90c82 0xa1453a4b5b888a 0xd741e3891b1292 0x1894135834f06c2) (w 0x169c5f1885f1052 0x1cbc3e6832d1ade 0x111422389a316b6 0x1b6431f863d086a)))))))) (q (q (q (q (q (q (q (w 0x1d1c64842859896 0x26ec42e89771396 0x1f340a085a717c6 0x18ec5f785350a5e) (w 0x312c1428b6f0c82 0x15a459946258db2 0x13a427a89770226 0x1896320863b0c4a)) (q (w 0x16d4298817111ad 0x2d246d8463f8b4e 0x13a427a89770226 0x217450588630f06) (w 0x5fa397c861142a 0x12b46bf47478226 0x109c56c800d18ba 0x5043a3897719be))) (q (q (w 0x2fbc29a852f0f9a 0x2f8c43187830e5e 0x312c5b78625135e 0x26ac142863f0db2) (w 0x1644c889e31266 0x1664c28c81113e 0xa162b8839f15a9 0x35bc2274625840e)) (q (w 0xa4237854708e2 0x115422f85a300a6 0x1acc33f8ca30a2e 0x2ae471886170492) (w 0x168a31fc425196a 0x1acc27b86130caa 0x1cbe2128ca30a32 0x119c26b86751815)))) (q (q (q (w 0x8ec06347cd853e 0x151c33a8c0b09ca 0xf9c3e685a308de 0x195c63d827f069e) (w 0x3bc0788517053e 0x3474132800f065a 0x109431f80350272 0x992063c6bd0e5e)) (q (w 0x390430980350cae 0x1cbc21280c70d4e 0x296c22740c78d7a 0x11bc2a3854b11da) (w 0x3bc07985170b46 0x204029840f09f2 0x19fc32a845508be 0x1ce435e872f084a))) (q (q (w 0x151c2994053972e 0x12ac26b8017089e 0x3c077845b08be 0xdac28b8139052a) (w 0x185c35386b304ba 0x14c71d8c7b1002 0x1ce435e872f084a 0xcfc1b180c680a7)) (q (w 0x1cbc212873b0c2e 0x14e02987390d7a 0x1942063c739132d 0xc54157423b8902) (w 0x2f40f28d4f06f6 0x8cc2678b1313f2 0x1a94355819084bb 0x46464b8ba48323))))) (q (q (q (q (w 0xf9e3698af886f7 0xa2a5c69b0a65 0x7ec434463f8b02 0x1741a746a5841e) (w 0x18fe2e1863e80bb 0xecc38e46ab8e6e 0x1449543b38cb6 0x14527472f9252)) (q (w 0xd741fe871b1312 0x1cdc37586ab0b02 0x1aae1ae897a87fb 0x160439b83fd1485) (w 0x13242588d8087fb 0x163439b877f06e2 0xd4432f84670d8a 0xdc61ae83fd0e6e))) (q (q (w 0x197e4d383591819 0xd741b8899f14b2 0x14ba1b8c6ab06a2 0x4e442346ab887e) (w 0x11ca3bfc4f51b3e 0xed411881d911ba 0x23bc6ce877f0b1a 0x76639b801511e6)) (q (w 0x2fbc6008b6f0819 0x13d46ce8d9f19be 0x25ec1ae898907fa 0xdc41a881d906ba) (w 0x171c47d41d987fa 0x141ae898886e3 0x171c355477f83b2 0x2824200871c8d57)))) (q (q (q (w 0x1dbc22285fd1a72 0x1cdc4cf8635134e 0x32c41b8885a8803 0x100648f87370802) (w 0x31046b78c310821 0x1b64264843f0d56 0x10046f1871d8b8e 0x76428183fd1206)) (q (w 0x7663bf835d06b2 0x37121fec06b1b11 0x5c006840d1802 0xd6c0ec44018026) (w 0x1cde359852e83b3 0x32723bfc5c71975 0x153c2ea48298d36 0x1442423c5310a6a))) (q (q (w 0x1e0c08881850042 0x237640e8a0b104a 0x23be0b9816b0819 0x5fc0c28041179d) (w 0x11045d348fb989e 0x1adc66049858daa 0x157423249bb8d46 0x10401087c693c7)) (q (w 0x5fc0c285110a16 0x2d2617e8bd29627 0x13f4196816b01f5 0x103c208852e96b7) (w 0x2f3e1c88104974b 0x412606cdab1439 0x83c3be4c4b8726 0x31ee2d38a1c98a7)))))) (q (q (q (q (q (w 0x92612382490c61 0x320647986d5088a 0x200264bc73915e9 0x326e35e86191956) (w 0x1fc264ec58308e5 0xd8c4814ca18c6a 0x194c55d48899112 0x32762c98c9c9577)) (q (w 0x2a7a655c59319d9 0x15746144cad9532 0x216611388589853 0xd3a658c20f1aa1) (w 0x32ce36c817107be 0x1d3265dc1710341 0x145a661c1030222 0x163c28b4ccb8d9a))) (q (q (w 0x7fc51c4cd78d7e 0x31c63668c709473 0x146c33d86b311e9 0x1472676c6bf08a2) (w 0x1cc5474cf9825a 0x33fe2208c3299f7 0x37b23bec2150ef9 0xdea683ca631396)) (q (w 0x94c314437b873e 0x15e45284d098202 0x3486030845c9a33 0xa7c16182cf0925) (w 0x323c21282688587 0xe43d644938a2e 0x34a62128d1c8f5b 0x1eb413486bf0926)))) (q (q (q (w 0x1eb66948ca28927 0x3172694c5cd1a2d 0x2dc419d4d2f89ea 0x16642c3800c96e3) (w 0x34e63318c849a63 0xcea61bc6cd186d 0x30da6a0c10b073e 0x375c1824c3789f2)) (q (w 0x1d6c3a687b70296 0xfdc1f982db0f5e 0x47610b811c860b 0xe060e283810399) (w 0x1ede1cc820907ed 0x17ca6a7c5c31a2d 0x10c26a8c4cf0e72 0x11146e24d5f8b9a))) (q (q (w 0x33e62138cf89ad3 0x18626b6c5870a35 0x35c62128ca30d66 0x2e426bcc58f0be9) (w 0x1a5c5c24b918d9a 0xacc19d4b858d26 0x1aec10142b3856a 0xad607e8dc28407)) (q (w 0x347a662c1ff1989 0x2f743d74d7b810a 0x11bc2d14d7f8d02 0x16bc5df4d8188ce) (w 0x36261b08908977f 0x3006600843f0019 0x151c256848b1771 0x13742688bb89b17))))) (q (q (q (q (w 0x36561e889ec89a3 0x28e26cec7391485 0x1afc5684a398606 0x24e4369843c95a3) (w 0x18d4497443d9496 0x368e26f8c469497 0x310c0b781691749 0x2e96003813882df)) (q (w 0x17dc2fe85c309a1 0x1dfc2c98bb889a3 0x134611784d10b06 0xc2e342830b0ce9) (w 0x30ea3bfc44d1551 0x1012554c56909d6 0x3e41bf4db1874a 0x36f61ae893681f3))) (q (q (w 0x2c72185c30b0d1d 0xec61d283b10ce2 0x178a58ec4d718cd 0x154435c4c678982) (w 0x3ce07780f30a66 0x11526dfc6551a15 0x372e1d084451b16 0x31b23ffc7ff0bd5)) (q (w 0x86c0f34c6d8db2 0x13245dc4dcd82e2 0x37d455b44c98916 0x15fc2c1892911f2) (w 0x1b841b185590992 0x24dc21e8dbd1246 0x1bec64988568993 0x23e46fa8141040a)))) (q (q (q (w 0x160c68b8929115a 0xd8c44685590afe 0x2ade368843d0dc2 0x2ee425588290db9) (w 0x132449586d1156e 0x248c49b848b1b16 0x132649685ef1b7a 0x16d41e889fb0bcd)) (q (w 0x27ee0b888c68bdf 0x24a4552858711f1 0x2ade2d78559137e 0x231a649c3631119) (w 0x57c68b45ef8bde 0x1b446314dcf8da2 0x342e32b8d0a98c7 0x29426e9c6e11651))) (q (q (w 0x2a40f64dd5936a 0x231c0a083c701a6 0x36cc181806b0a9a 0x2ee437088bf156e) (w 0x362c27284cb10da 0x272441287710fb2 0xd84484881b13c2 0x17ac245881d1396)) (q (w 0x132410984bf0ab2 0x36f44918937087a 0x167a054c9371926 0x122c23784ab18c6) (w 0x22346e788c68b3f 0x345a3b8c2130402 0x167c5dc86d102e2 0x13242ed80a91256))))))) (q (q (q (q (q (q (w 0x362c49b843d0de6 0x2ee43b885ef0916 0x176c054892b0b3e 0x10f449186f30992) (w 0x362c24589371b7a 0x1c6a054c4bf0ab2 0x2fac357871f0cee 0x1caa264c6a10d66)) (q (w 0x2ee22f7c5b507a2 0x2ee23b8c5cd0b9e 0x3764718c0101ba 0x2ade379843d126d) (w 0x34b2637c07f18dd 0x27c24c4c9388ce 0x86465d4d2d8846 0x17ec05485f69977))) (q (q (w 0x32a62268ca89b17 0x2dee03b844316f5 0x36b26d9c4f517dd 0xd8c49b4dad825a) (w 0x1c36099870c9bb7 0x24c449786351b11 0x2d142a38d169b13 0x117c24a80290b46)) (q (w 0x36cc38680a900a6 0x376c6a98d15084a 0x1ce421e86f30da2 0x23b4077840e80a7) (w 0x36226efcc63199a 0x2fd2029ca8700a6 0x32446d9870d168a 0x1c360298ddb09ea)))) (q (q (q (w 0x14c38685151b95 0x5c45e488c68a2b 0x112c5dc858711f2 0x84c21e8c6311da) (w 0x36f44918ddb111a 0x19bc08a444b8ab2 0x151c5dc8cbd0962 0x1454660851b0896)) (q (w 0x2a1c39c892d00a6 0x14e27a86bf0da2 0x2e9208ac5b519cd 0x36642ab400f801e) (w 0x171c5dc444b8a2e 0x14c49b45158b86 0x1c3635f851680a7 0x13d46488ddf11c9))) (q (q (w 0xa163708284974b 0x464563cac715e5 0x207450588250eb2 0x109c4778bf495e7) (w 0x36a424287b89793 0x1c9437c86fb0b7a 0x278442b8377143a 0xdde37087bd0eb2)) (q (w 0x33ea284c5af0a11 0x1d240f1472589b2 0x1d26195819d069e 0x1f02673c20d1a95) (w 0x320a67dc143028e 0x1f726a5c22f0b1e 0x11fe286850b08fe 0x362636b84491b8d))))) (q (q (q (q (w 0x1d42398c4ff0e61 0xbd41a747518692 0xbd636b827b1702 0x2e062598ba1002d) (w 0x13fc365860102c2 0x124414380169b33 0xcf46d9c6190c2a 0x1b2c30086d70aaa)) (q (w 0x13fc27e84f90d5e 0xd146cc862e89ff 0x13fe30086d709fe 0x1bbc0b08b810c5d) (w 0x180419384ff0d72 0x36ca2aac6cb0dae 0x1bbc2aa8751067e 0x1b5c27f86b906fe))) (q (q (w 0xdfe36583270c02 0x180413d8c73055d 0x13fe1bf80150d96 0xbd4157833f1bc1) (w 0x54365832701de 0xd02077c60106fe 0x1b2c130861505a6 0x13fc0778b2505a7)) (q (w 0x180436b801506fe 0x18046c440ef864e 0x1fcc002881085eb 0x18043c380ef05ea) (w 0x13fe1228aba86ff 0x228c2d782131a85 0xd444bd894d132a 0x241a2aac98906aa)))) (q (q (q (w 0xdfc4d944ff89fe 0x1e1c207437f8aaa 0x18bc316824704fa 0x155607786010dae) (w 0x186401b8d890819 0xc9c300826105a6 0xdfa01bc0ef0d96 0x103c20683571b8a)) (q (w 0x155433280ef05ea 0x240a169c6010f0e 0x31ca169c2d306ae 0x2dcc20642f58d96) (w 0x9f420782630c32 0x1b2c300862f0c5a 0x1b5c1698b9701de 0x184c33c845486ff))) (q (q (w 0x36243c38425081e 0x18041698b9706fe 0x371a169c0ef0d96 0x321bfc6d7089a) (w 0x10be206842f0cde 0x1864131835712d1 0xdc1578abd085e 0x18c4316824904f6)) (q (w 0x3bc36583270dae 0x111430082d306fe 0x13ec578403785a6 0x9841dc834081df) (w 0x1b5c0b642498d96 0x36840fd8b7482db 0x2254002889685a7 0x244400289128773)))))) (q (q (q (q (q (w 0x1b242188612885f 0x25ec00289888863 0x145c2c3800e889b 0x15122aac4f70a3a) (w 0x33b22a2c4ed0ac2 0x341c19d855901fa 0x26f4431885d0eb2 0x18c639c88990b5e)) (q (w 0xa447a86b318b9 0x116c272867b0116 0xc0c3db467988aa 0x1b242128d0a8ea3) (w 0x2bc620f88208f6f 0x1c0416d847b14a1 0x2f1437283f707e6 0x2c960858d588e03))) (q (q (w 0x2dce3e2815b0f81 0x1be25bac6c91915 0x2e061cb83f10572 0x31ce4de82e51439) (w 0x216a535ca6b0a19 0x7a2645c57f0b16 0x17244bc4ced833a 0x342e2e68dce92f3)) (q (w 0x1502114c2290e15 0x8944fc45418d86 0x27e635f8d708e17 0xa925fcc6d917f1) (w 0x1afc22842a58e6a 0x5be36a816e88a3 0x167a6acc3df1b99 0x18f4336459f895a)))) (q (q (q (w 0x68610c81a08cdb 0x33fa200c4730801 0xc0c262447388ce 0x20ee0fe883a898b) (w 0x2052314c1010c51 0x172c12e447988f2 0x74c14c8b4884bb 0xa663d3870083a7)) (q (w 0x1c0645281131271 0x37ac683864b1a21 0xe4c4e584150a0a 0xe940d283d88a0b) (w 0x8d464441a58dde 0x8746f343a58e7a 0x18ec63a43d99bea 0x20562108dbe8f4f))) (q (q (w 0x29e62ed8a790be9 0x68a1bdcb8506f5 0x151c52141a3865a 0x2d2639e8235074a) (w 0xb362c185c50599 0x31320a8c1511439 0x105414e4b85872e 0xc9441f8464853b)) (q (w 0x31440a581451b4a 0x119431d86410536 0x2a2457f429b9b4a 0xbcc2108400864b) (w 0x1bea320cd69130a 0x25ca29ec6e30a7a 0x33ba41fc981000a 0x320a544cbab14e6))))) (q (q (q (q (w 0x197424c4c758e72 0xe7c4f4465d8142 0x1c9604d872493d3 0x308a641c12319e5) (w 0xf442804c2389ce 0xf445018ca48a03 0x23b46a785a49913 0x11144d445a58da2)) (q (w 0x33ce1b08920994b 0x30ca67fc2951571 0x2682688c455091e 0x2b7c2864d698c6a) (w 0x201c3c18a0b0302 0x13ac21a852b101a 0x5c4722898b1862 0x1c0427088a50282))) (q (q (w 0x28044be836306ae 0x2b7e2ed80c70da6 0x1f4545ca8b1a3d 0x35c62708c31044a) (w 0x282c10e8a850a15 0x32c45a1877b1186 0x253c2708cf300d6 0xd5c380893906ba)) (q (w 0x262c2758af91342 0x1b743508adf120a 0x31c3698a0112fa 0x2d0e1b188a50bb6) (w 0x169c285843513e9 0x31d438a85591a22 0x13ac5a18881044a 0x138456f89051316)))) (q (q (q (w 0x25f41b183570e02 0x1b743508af91402 0x24162ed80c70da6 0x203a4fac6351949) (w 0x2fbc4fa8b6f1862 0x1a8457c89a109c2 0x176c06386d30dba 0x27642f949f599e6)) (q (w 0x1de42ac8a631392 0x5247068b630ef6 0x7ec4fa898b09d6 0x1c044d0890511b6) (w 0x2be44be894f1272 0x2804270835d06ae 0x229467985db018e 0x3262482c6d306c6))) (q (q (w 0x32ac60049d98b1e 0x67c2c1855693eb 0x13dc2bf8900833f 0x1e0c41285088aaf) (w 0x20947274adf8ef2 0x24e25a1c5af101a 0x11fc03683571062 0x1a4c28680211366)) (q (w 0x2d7457488610792 0x142424e84c10ff6 0x16bc275896b0bd2 0x2482652cb430eb2) (w 0xd5c1b089391062 0x1a4c28680431366 0x27845ae84a70e46 0x207440d8a0b1392))))))))) (q (q (q (q (q (q (q (q (w 0x13ac5a18759194a 0x24144d940438b5e 0x2f5c0a287dc9687 0x20d4286874702b6) (w 0x13ac3e887d31416 0x2f5c4938b5c8fbb 0x2f5a5aec77b100e 0x11fc1c38a5115be)) (q (w 0x298c50588e91b92 0x52c3ee868116ba 0x28d465f85f90ace 0x16bc27582131876) (w 0x25ac4d789390e02 0xd5c4528b43132e 0x18d41b1835d129e 0x200a23fc9b31242))) (q (q (w 0x6123eecda50ece 0x52c2fc8adf0086 0x2d0c4cb85af197e 0x36943b3880c8087) (w 0x159c021846516be 0x84c61d8a35197e 0x16bc275896b135e 0x2292021cb43132e)) (q (w 0x26cc021876786c6 0x23a61b189b28087 0x10c47483570e01 0x1c8423f89b31242) (w 0x108461e40439366 0x1c86089874488ff 0x26ca155c74d0555 0x2dd23a2c04306c2)))) (q (q (q (w 0x377419586ef09ee 0x1b5c3d08287055e 0x20543db8601120e 0xaec04a47b78d92) (w 0x11c022828d01a2 0x194025815a808b 0x11e0888e091b4a 0x11c28587dd1c51)) (q (w 0x302445082e105c6 0x84c23287b914a2 0x11e2d485ad09d6 0x2074025c5af1825) (w 0x207204ac2131416 0x141c23b8bc11ba6 0x1d142758213012a 0x256494892b0e5e))) (q (q (w 0x2f140ad8cc313ad 0x249449987d90f06 0x1b94275850b0426 0x24ac39789290e8a) (w 0x344412804a81a3 0x24ac39787450426 0x3894609404b9252 0x21543c18a1502b6)) (q (w 0x40c088804b10ae 0x84c49289330a16 0x24ac397874509d6 0x5fa025c0951252) (w 0x16a429284651c12 0x304c37280470b5a 0x207442a8bc502b6 0x282c53b87d90f06))))) (q (q (q (q (w 0x1d1404a804b1006 0x249449989290e5e 0x612023c92b0426 0x248a025c17f0f66) (w 0x2cd204acdbd182e 0x34617f83970c9e 0x36f449182130d01 0x182c6148bd285c3)) (q (w 0x9b40c1828d008a 0x23ec0868e0900ca 0x313c6098bc1093e 0x1e7c41a876d142a) (w 0x1f5c50589cb1382 0xb843e887d30faa 0x24cc3b187b105f6 0x84c04a80d1124a))) (q (q (w 0x24e42b48dbd1246 0x182411d4045956e 0x174c2328d911456 0x20cc6098bc1093e) (w 0x28543e889cb1416 0x14c494410d8fae 0xb5424b86628477 0xb562d78c7284db)) (q (w 0x1b4c170c7391401 0x30b224bc93705c7 0x15a402345258892 0x52c66140478a06) (w 0x193e1098bc08c17 0x1462331c5690475 0x23e4584442d885a 0x248c21e88ad1bea)))) (q (q (q (w 0xc545a5472f9b7a 0x1e7e10e8b8a8ec7 0xb343cf8c591771 0x1354463872f043a) (w 0x125c49484eb0dc2 0x248c21e873909c2 0x125e1b1888d1b7a 0x20a435e84b315fd)) (q (w 0x160c5dc873919a6 0x14542f9843d0de6 0x1cbe24b892b0e72 0x10f40b88d95118d) (w 0x362c0f78dbd1246 0x1ce424b892b0a2a 0x156439788f90b4a 0x10f437985150be6))) (q (q (w 0x125c4958dbd1246 0x1af466945158e72 0x21b426888f88b4b 0x24ac21e8cc507e6) (w 0x36f449181fb092e 0xf445018363111a 0x24ac2d385c9118e 0x248c21e86e1092e)) (q (w 0x309c11c44d19b7a 0x35bc2c981710032 0x13446c585f30a66 0x242466986a117de) (w 0xd8c6de851506c2 0x1ce424b892b0da2 0x16d4571449789c2 0x198c21e44d18402)))))) (q (q (q (q (q (w 0x134228ac497125a 0x2a463444d187a2 0x31404f89310396 0x65c01e85450032) (w 0x3f40818cc3082a 0x11d42748c3b0a0e 0x231c0b887710a6a 0x2cc43d78bad0f12)) (q (w 0x1e0c50589e10d02 0x209440e881b0fb2 0x179416083850716 0x223410989d115aa) (w 0x24cc67388ad06c6 0x248c24b892d124a 0x242428a86d11b7a 0x1b845b785a706c2))) (q (q (w 0x27e21e80531252 0x11d432884450911 0x2eb441788c70ee2 0xe2c3408b310e96) (w 0x2b5416087d90f06 0x84c60989d1104a 0x24b44928933111a 0x14546de8923092e)) (q (w 0x27c2d383611212 0x10f402989290dc2 0x15140748c3a80a7 0x36a45bf878909da) (w 0x350c40e838b072e 0x179456a8ce715c6 0x2146cd409f8dc2 0xd8c02940c5888e)))) (q (q (q (w 0x642148a4a80a7 0xd8402989091ade 0x3a62228931088e 0x23bc016842301b9) (w 0x3a4297853109f6 0xb602986d111c6 0x3a626b88051c61 0x1acc29984d113f5)) (q (w 0x248c24b892d0c32 0x14c28a86d11b7a 0x72e21e86e10d7a 0xc0c03582d3118d) (w 0x345c436814102e2 0xac22f80dd09ca 0x310400c80e90396 0x14c48486d11ade))) (q (q (w 0xd846de8923005a 0x2c7a00cc363111a 0x21b468b88250282 0x135c2728c010c9e) (w 0x238c22f845b097e 0xb402989090da2 0x36f4491843d0476 0x223424b892d06c2)) (q (w 0x35fc609402d86c6 0x1e0c4e087d7104a 0x24cc0c1877b0f02 0x145410980d1124a) (w 0x36f4491843d0476 0x27a06ec497125a 0x1b84268810d1afe 0x1114600893108ea))))) (q (q (q (q (w 0x3740a085311a2e 0x114068802d00c2 0x8ec04a8019125e 0x10f4492893311c6) (w 0x14c48485150da2 0xd8c446821306c2 0x36f44918497125a 0xb637084d08033)) (q (w 0x12ac26c8ad11771 0x117c22d886d0152 0x11c494806100d6 0x10f400c8dbd1246) (w 0x3552022c497125a 0x2ae2029c70d0926 0x2563598d1d0056 0x129c33683730fc5))) (q (q (w 0xe2c1e78145103a 0x2b8c63585e5141e 0x84c62280d1177e 0x2f9204fc5af0dc2) (w 0x2784340857b1b72 0x206c3ec89cb1392 0x3763708825103a 0x2f945288c0f10c5)) (q (w 0xbfc559857a81d3 0x29cc340410d872e 0x36a407489bd0397 0x157406e8b550f72) (w 0x274c4928933013e 0x84c370810d0b5e 0x36f44918497125a 0x29cc16a409f887a)))) (q (q (q (w 0x2854284423b8d02 0x2ee2160c7cf0fae 0x3f428d8cc10b0e 0x2cc43e08069030a) (w 0x2b7c0ad82c117da 0x13cc11d80e90936 0x43404f84e909e2 0x16bc4e98ce7115a)) (q (w 0x84c49289330dc2 0x11c49486bf1256 0x36f449183611212 0x10f424b892d0032) (w 0x328c4f58052813f 0x84c56184e9084a 0x24bc49585af1392 0x24240238929013e))) (q (q (w 0x646de892306c2 0xb4e24b892d087a 0x343421280a900a5 0x27c49782d3086a) (w 0xd8448480471252 0x24b421e8dbd1246 0x33c2054c019092e 0x6142f280fd0ab2)) (q (w 0x84c05487791036 0x24a404f892f0b5e 0x248c1b08909008e 0x125c496843d1b7a) (w 0x112054c0191256 0x27c49780a9084a 0xd8448480471252 0x24b46de8923087a))))))) (q (q (q (q (q (q (w 0x24dc5578019092e 0x1cf41138a428033 0x11e04c8aac808b 0x33d43e68d2704c9) (w 0x1c7a04fce310842 0xa642f540a98d46 0x1bda113c5710732 0xa662b685e308f6)) (q (w 0x20da169c7351c25 0x1cdc5f5443d8aba 0x27da244c6d5088a 0x261a249c6e70b56) (w 0x134624684978956 0x6218bc4e1062d 0xb7c18343af875e 0x13662b5897c85bf))) (q (q (w 0x8640f481bd188d 0x1ccc54041e98176 0x13ce2c3860689db 0x32a2283c2190e49) (w 0x36e45af451582c6 0x1d144be452f8b5e 0x4cc4f245459316 0x181e40e81148bc7)) (q (w 0x25ca11fc113047d 0xd464d46638c6a 0x1a8e2128ca31572 0x27c21d8c3fb0761) (w 0x94c6a047258226 0x1cde2da8b4c8e5f 0x2aa23b8cb7f0cd9 0x1240d847b38b5e)))) (q (q (q (w 0x2b8c1ce838d05ca 0x350c63581070236 0x1ecc5b486e1177e 0x6c62b484eb0b5e) (w 0x16bc635869115c5 0x1f8e6568d408fbb 0x1f820cfc5c5033d 0x15dc53047e18902)) (q (w 0x162c51f4805873e 0x20ce22184549053 0x62056c4ef0159 0x12e40f1435186a2) (w 0xc8c3f444b983ce 0x1fa62228c3089df 0x35ca436c06b1649 0x347a446c0191616))) (q (q (w 0x347a456c42300fe 0x17f2463c5190052 0x1152471c5fb0a8e 0x5cc0b588ef081e) (w 0x2dbc6a78c0091d3 0xa0b5c6d902d6 0xaf419d48fb8b86 0x131c3f58650920f)) (q (w 0x15c445947eb88f6 0x300429c49098ad2 0x248e6b0857c8a73 0xf5a322c56d0c89) (w 0x355a1ebc75b0f96 0x1d6e4ef87fb13c2 0x1d645658b3b0669 0x1f2e6ab886310be))))) (q (q (q (q (w 0x1a1a492c3871a7d 0x1032343c6811bde 0x1edc6c4854518be 0x185401c84ff0c02) (w 0x331c33b88010d7a 0x5ba27fc60111ea 0x21746ab889718f6 0x312c44283931a0e)) (q (w 0x225c1bb833a82df 0x2fc428d837f01fa 0x220c218884f09ee 0x15642b48571112a) (w 0x227c625888502de 0xdc00c83931122 0x185401c824b048a 0x1274602416f8c02))) (q (q (w 0x28545e186f90bd2 0x10242ae856d1396 0x1f2c5df885d10c2 0x1ede3708d570b5e) (w 0x1922448c42512dd 0x296c29985518aa2 0x23bc5f8832d09fa 0x84c3db889106fe)) (q (w 0xa8c158816f123a 0x364c122824b0072 0x331c33b88010c2a 0x13fc1c9836106c6) (w 0x1af430286cf0cde 0x23d433280370032 0x341c40e416f8c02 0x1b8458242458bca)))) (q (q (q (w 0x5be5b6816e89ff 0x2fc419684fd14b5 0x14d23dbc60106fe 0x111427d88918692) (w 0x277a494c6cf172a 0x13dc351492b8226 0x2174505892b127e 0x2eec49489411aae)) (q (w 0x2db440a888f129e 0xd74337836106c6 0x199401b80190d7a 0x5be0b7860111ea) (w 0x192c351c69318a1 0x1d6442a8615066e 0x29ac4018a770496 0xe4c08984eb0a1a))) (q (q (w 0x24b654488cc9253 0x23f2497c905132d 0x2a6462848fd8dc2 0x2254496896e9263) (w 0x24ce51c8864925b 0x23244a082d1115d 0x296a168c88f127e 0x310a2a4c6ef0a92)) (q (w 0xe43db88ef0aa2 0xa8c32b88010c2a 0x35722a8c6010d7a 0xabc32a832b157a) (w 0x1b3c4c285511b26 0x2db430087a1006e 0x154635e8c9711ee 0xe0c2a781a10785)))))) (q (q (q (q (q (w 0x38040d486ef15ca 0x26e407c41a98656 0x12d40d381ed1056 0x21dc0d48d5d0962) (w 0x215c1a487d918a6 0x3144317862d02da 0x192c32a86770656 0x1e846c982af1c02)) (q (w 0xe4c48a88f70c02 0x3e601b80191286 0x1054494842512e1 0x1b3c07c86571002) (w 0x2a2446886e1198e 0x180444c855112fe 0x2db449789430726 0xdc00c835d06c6))) (q (q (w 0x1ae207cc6bd192e 0xcd44b8831f0a26 0x185420a824b1252 0xa8c32b8c3f1002) (w 0x2a9442b87590d7a 0x69e49783930ab2 0xcac31685490e0d 0x364c15786550cee)) (q (w 0x15444bf80f9034e 0x325c44c88f71286 0x1e845b68363198e 0x180435e86cf06ba) (w 0xd840b780370032 0x5be50885e481f3 0x2e7a0d3cb3d1141 0x260446981a989d6)))) (q (q (q (w 0xa8e580852c83db 0x17f2195cbdf16e5 0xd74447433589ba 0x1a8c19b44dd86c6) (w 0x29dc3ac88550a27 0x2c6a2a4c3931006 0xd5c00c454f8ab2 0x18062e48e2e8aa3)) (q (w 0x114233bc7fd1209 0x17942f48559097e 0x600080188d47 0xc841c383cb1589) (w 0x82e10582848d73 0x30bc2728c311055 0x298c3e88c5310ee 0x24bc5b783930676))) (q (q (w 0x94c0898d63088a 0x1c1e1b188988ddf 0x19ec63446ef8dde 0x25c45438bc9047a) (w 0x3e44c688f70dde 0x298c5b88d06847b 0x83c1c983f70fa2 0x158c27b8899018e)) (q (w 0x1bbe35f83631402 0x1dce089877318a5 0x1402183930e0e 0x357418186ef12e2) (w 0x132c27284d710ee 0x902377c2810d9e 0x29ac3ac88570c12 0xe4c38381130676))))) (q (q (q (q (w 0x25c4002804309d6 0x94c11e897f0502 0x2772021c0f9131a 0x9064058c510cca) (w 0x4343e8885706ee 0x370c1028a630eb2 0xdde37083930216 0x1494415842715d5)) (q (w 0x156407e84508a4b 0x1f445318d070676 0x213c292887718a6 0x2a244688377116e) (w 0x158c44c80c70726 0x1bbc02183631402 0x94c4c889590d9e 0x8f44bf80f9131a))) (q (q (w 0x10c1ae89428087 0x10c1b089148087 0x1e7c00640438aa2 0x1a743508175033e) (w 0x138457a8e270fd2 0x31e00380090e72 0x8f62c985830019 0x11461a48363018d)) (q (w 0x21943d587d10ea1 0x83c40445259106 0x21f41bb46098606 0x21e443a886710e2) (w 0x14961c985250c12 0x21bc2bb84eb1c65 0x149445784dd162a 0xd741b180191bea)))) (q (q (q (w 0x25441bb88b28a4b 0x2ac449f897312ee 0x5d46b8852512de 0xd7422884e10fd2) (w 0x3e41ab801906c6 0x50436787391402 0x2a2a004c0070012 0x2433b437789c2)) (q (w 0x31c58488aa8013 0x1ff4482891309d6 0x1b3c39c8a011222 0xf440fd8c1e818f) (w 0xe4c0638171118a 0x222c48589110226 0xd8c1ae83610692 0x640a086cf1402))) (q (q (w 0x1ff4482873906ae 0x156414540098012 0x24b46fa8756818f 0x59c71582d111f2) (w 0x1492145c5590032 0x1fbc3f98c9d044a 0x17cc145840f02ea 0x1ce41ab81410e2a)) (q (w 0x13841b0835d06c6 0x2a14392428b80b6 0x5d43f9882303b6 0x5d62d381411022) (w 0xf443c1817d1109 0x31445ed8df510ae 0xb4447c864b125a 0x22c06b822f190a)))))))) (q (q (q (q (q (q (w 0x10cc0f7845f00c2 0x59c2ec846b11c6 0x504270828b02ea 0xd8c39c83570032) (w 0x1b8402d836106ba 0x18bc482866f088a 0x3e434f86bb02c2 0x1ce400486cf1402)) (q (w 0xe4c54440098692 0x1ce40048af482c3 0x192c55340098086 0x215c5528c510ab2) (w 0x138453187590fa2 0x34ea0bac3930dc2 0x2234496879f033e 0x76e00c83930226))) (q (q (w 0x2c6c46280c71155 0x204c4888a891072 0x76c19b833b04a6 0x138400c839302ea) (w 0x1f042b089b083b7 0x36d42858527191a 0x27243c08a77086a 0x10643de87c31b8a)) (q (w 0x2e1c535833b082a 0x94c27581130dc2 0x28942d387208517 0x1f9c2fe85f303de) (w 0x2524145839f115e 0x24fc58a890b1276 0x1384239801903b6 0x241407c86cf1402)))) (q (q (q (w 0x2bd4350869d0ffa 0x31c45c41db8e72 0xe4c5848b1b03da 0x25cc6fc894509d6) (w 0x280407c81db1302 0x241427080190d9e 0xd5c1b187390ffa 0x31e1b0835d0086)) (q (w 0x334a0edc1fb0b2d 0x10c00480c71a56 0x1aec66983b8818f 0x238c6a385fc83db) (w 0xf6411789328517 0x286c6fa88970516 0x11cc0ba86a10676 0x24141c98c9709c2))) (q (q (w 0x2ac426e825303da 0x3e4063888b1136 0x1b3c500800906c6 0x10c39c83570032) (w 0x3745aa400986c2 0x17944e9843c8087 0x16bc6ab82d50a12 0x285442689e10dc2)) (q (w 0x1d6c4a040c790aa 0x217206ec91d0226 0x94c6ab83931a0e 0x222c44d889709ba) (w 0x15a406e81ed86c6 0x2f4419d428b86ba 0x1e0c3ac868702b6 0x94c4318d090fb2))))) (q (q (q (q (w 0x24446ab82130726 0x25dc4a8896f127e 0xd741458ab112e6 0x6407c85450517) (w 0x1aec35f836106ae 0x2434f88f50cca 0x1b3c04e889085a3 0x312c46643b98012)) (q (w 0x1b3c1dc8a1287b3 0xb46168869f0d42 0x1a041e487b1164d 0x1f5c4128dc90a16) (w 0x1e0c5318a0b13c2 0xc843bd87790f02 0x15d40c286930d2e 0x2bd221ec2130226))) (q (q (w 0x217436342d185a2 0x10e43a64451903a 0x1e9c3d78a51021e 0x298c4e5899d0676) (w 0x8ec4e9855d08a2 0x84c6848ad5021a 0x94c2d786e10726 0x10a204c4090032)) (q (w 0x252c336869708c2 0x18f42288a63133a 0x10243e5810d13a6 0x2b542ae823b04a6) (w 0x6437083930426 0xb9433640438b5e 0x10262118c688477 0xa1c5dd867b0ff2)))) (q (q (q (w 0x1acc27d88f506fe 0xb4439d80090d9e 0x29c2211c44516de 0x1fe4618867b0772) (w 0x11145b7842317de 0xb521dcc2d10e76 0x129c33687fb13c2 0x24ac11f839d071a)) (q (w 0xd5c00c83310516 0x2407c861d06c2 0xee44a0872d129e 0xa2e168873b127e) (w 0x326435982871a61 0x3f435144238bc6 0x1de440d82111ca6 0x9f43fb80c310de))) (q (q (w 0xd84485884f0ff2 0x6431288af0846 0xee44a085af06ae 0x1cb44a786e10012) (w 0xb4439d828b0d7e 0x1de459144398d9e 0x112461780c310de 0x129c336446184fa)) (q (w 0xa8c6a4838d05ca 0x156437d8c450fba 0x31c23087f91906 0x10e4464814903fa) (w 0x6431288af0846 0x1afc1b083571216 0xee44a085af0516 0x24ec00486cf0c3a)))))) (q (q (q (q (q (w 0x1b8407c89451292 0xb4439d872d129e 0x29cc4de428b89ba 0x16bc172cd370547) (w 0x1d340ad83048773 0x1bb2182c10f0202 0xc140c289db0082 0x36a407482c115be)) (q (w 0x298c1dc83cf0796 0x2b542bd855d08a2 0x16bc10989d3018e 0x2ac44bb895112e6) (w 0x31e1c986e112de 0x14a4074c049102d 0x312c27583ed0a16 0xd8c44b43058ad2))) (q (q (w 0x10e42d783048873 0x213442989c9143e 0x31c2b4891d0df6 0x31e2a286e10726) (w 0x14c435985a71819 0x21340b889e11436 0x15a448e86fb110a 0x243708c4b0726)) (q (w 0xc161458363088a 0x1ac3b284e51101 0x1d9c490843d00c2 0x3e418289a112d6) (w 0x164168872d0012 0xd5c00c83610a46 0x102420843058516 0x23d41bf8d3b0cf6)))) (q (q (q (w 0x34a429886b30b9e 0x312c46681711436 0x32045b7830512fa 0x18740638523088a) (w 0x1cb400480f90d9e 0xd5c00c828b05a2 0x32045e48678818f 0x2429184450efe)) (q (w 0xc161b0836305a2 0x21d43328c7918a5 0xf1c2248c2f14e2 0x9f46c486b502da) (w 0x22d442784231022 0x312c1c988cf0fc6 0x10e448988130dc2 0x1cb400480f91316))) (q (q (w 0xd5c00c828b05a2 0x31c18286cf06c2 0x117407e8b388813 0x1de440d867b0d46) (w 0x9f422480c314e2 0x84c2d780c705a2 0x9f600484090516 0x1a44b589af0555)) (q (w 0x17e400c80430d02 0x1fba021c5af0426 0x10c46288ab109e 0x1047068019049e) (w 0x10e109817f030a 0x266c48b8d8f0d0d 0x117c213804312ba 0x17e40bf80610082))))) (q (q (q (w 0x17a407e84bf030a 0x1de43de881b0d46 0x3e430e80c30f9e 0x64168873b0e5a) (w 0x1b3c063836106ae 0x102414582130b5e 0x612021c27d0012 0x17a407e84bf1a42)) (q (w 0x243bc881b0d46 0xe0c16b82ae849f 0x48c07883c30146 0x28c67280fa8147) (w 0x1394341867f002e 0x2efa051c4f90996 0x356c46d82ab8726 0x20945fd8783109e))) (q (q (w 0x3ec351855919ca 0x13e400c85db0a36 0x70c051845d00c2 0xa2c109824f13c2) (w 0x9a420684090b5e 0x19e4213841f01f2 0xd0c1b1827d06c2 0x91c13d83450692)) (w 0xb44396873b06ae 0x31c0048043013a 0x5af 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412152194057900466201),(1,140752589668572),(2,16979255381),(4,16711999584),(6,119860593524869),(7,810733705035423879),(9,119860593524871),(11,119860593524883),(12,1474612),(17,693271812246240726328182636550),(19,7674638256168252850309),(22,563003285909807135),(23,8117414157133615939717),(24,1013430876330262687),(27,15504023733),(33,1121530463137349657),(34,123709823656095),(35,7674624745370176069774),(37,1012719580152844817852717539348),(41,75264081870705454264778920),(43,8191250673024489439367),(44,876630),(46,9076694405056497369223),(54,19948751844240868136501252),(60,5903665252851260727429),(67,136348636086288),(71,255041944848937734465030078468),(74,69218862436280206116585609),(78,1121523314164293729),(79,8486533721929878503577),(81,105736323977664170557885248872107615882732301877028647954648555652),(82,130302598054029),(84,9335178530961013309619),(85,389300641935207681905832873525591345864708),(86,30226281810701563914665988),(88,9150553446643297149060),(89,29319919505397767626555414),(91,62870636662084321626095751),(92,4422080338314117699579800034803847),(95,6862963503626974257287),(97,1860113650837889111),(98,64987105338097116107686033),(99,16711999700),(104,37782658519626953905217568),(106,114362498097287),(108,57128128270896396512624776),(110,529896369865665727575628357657),(115,1139548709937578146),(116,3136266277243238670357),(118,12544200348019135275027),(119,76473634987712128990503090),(121,609140252142318315476731732115),(124,16711999717),(130,436884902009806879),(132,14942159953224739758086),(134,37783433323410446352719904),(138,1585320401322631193),(139,9335092931777203462169),(142,8191345248066774179987),(151,959382182505652377),(157,954848893111279751),(158,954862087519273109),(159,123160269340830),(166,136349710696585),(167,60147527905544420282515464),(168,115465033909150088096833618),(170,1116980129031184516),(171,136349710737540),(173,10330568516987066195975),(176,4612077867332654063641),(181,1013428127349883027),(182,1040435979473903751),(183,4058720597063177322528),(186,11401240882760557010997),(189,9445872497403442348194),(197,5030582337589516297595698359279764),(199,1117016417612955807),(200,9113547359708362563741),(207,9224385467181551575197),(208,67101729398243836627697809),(209,986374640124461203),(210,8080543201828881580189),(211,240180014953544966570481205268),(212,4612077878328575647769),(213,124809201172684),(214,633900261816956547207403921565),(216,309517049934625066598818816032),(217,123709689569413),(218,703177750596666467320108105748),(223,67101729398244386517729422),(225,14094443012725268029534),(229,1724914394565255200),(233,2150158271677774314969489882955825),(236,16980385985),(237,28412155107918484628250644),(238,18135842811238431282331656),(244,549708248595942827329437540497),(246,41376846288084255435735694525568819224),(257,16980549732),(261,4612122919271846354961),(271,716156463458975889),(275,517287690242321588260864942443869596024861),(276,8117414155484079988869),(285,4095636594410694066220),(286,1013431426018943109),(287,4612122914324513988633),(288,63144820685877512273553139284926767129),(289,127008022667411),(290,309514329740872973494287368224),(292,9335083925129450070164),(295,1020137856526779494815406227481),(298,11363649248705133256724),(299,15033770080),(300,10773348927599370608644),(302,557135585567047417109750620296),(306,810742502202318980),(307,1026915284316102788),(308,1026919682362613892),(310,138554371768461),(311,2150190453584401461496005454520324),(312,210013231210558),(313,4501501001627026997318),(318,1121530463137095705),(319,1035923583082487942),(322,4612122919271846379549),(323,135255434215631),(325,16711999552),(327,1139527817807241369),(332,114860939934234693262360653),(333,37729248325347791434723999827214144285145443786756),(334,114362497409033),(337,176480005636158),(338,1139536612759666850),(341,37782510945686460198985760),(343,102266259734690),(345,1387137825576951828),(346,93092785694959711948185629),(351,136353871487006),(352,1445708812538994720),(353,140752924811429),(354,9445872507300859060397),(356,9445602264933595340945),(357,10330469431197724491796),(358,9445746396065931976861),(360,17181909223),(361,76471679389625042964070560),(362,1720443783642538031),(363,1121530463137202201),(367,945818230016526465818733936656),(368,136905708282069),(369,16711950549),(370,37782510954681564624494617),(371,1035953268821663768),(372,124825649438156246720233486),(373,136900472274968),(377,127008694296791),(378,125909249466541),(379,1265632997030903828),(386,136904701567189),(387,32038895664264827462058000),(389,9445795941709147390145),(393,16644579368),(395,77379738971037750632390825),(402,9445868003702574022853),(405,65969876568185734030741041998471602201),(408,37782695435645196773670965),(409,1866130252360779871084523250941964),(410,9445746396615486472337),(422,1031445275242373253),(424,1581108),(434,10268082216),(439,210013029638203),(440,1153045214430683343),(441,32038858743756181790359570),(443,1153045213020946568),(444,136349240819719),(445,4612172453921891459101),(446,138555311210687),(447,127008761372807),(448,5111711971772587458231506138464396),(452,36875705778900111823470621),(464,127008492937429),(465,1585320401255530525),(466,123709957873817),(467,11363649250904626339860),(468,851279847053607069),(469,1153060608063275196),(471,139101174472756),(472,633901470964173111270768394397),(473,1153060607593291949),(476,37782510923156367232901145),(479,864795044384989340),(481,1135012671898681500),(482,8302025743298779676831),(484,14094897806459651350560),(486,1441187618040832017),(491,32038895686787773401235486),(492,64078898173705923850674229),(493,869299742987010207),(494,106115691282594),(496,3416349),(499,17181909221),(502,4612122915425703477313),(508,11363433067675876753413),(510,10330361345906179227665),(512,1013429777355882700),(515,32040223973969267557703684),(516,136905574113366),(517,1139547059999383758),(518,887298196832829572),(519,896305396087570564),(520,950348591616016516),(521,124804368744580),(523,1035953273653952553),(525,1135025313731870844),(526,1787984032748314628),(529,9076897089582066278533),(534,990909029768396933),(535,1139528367697362984),(536,8707894651365021622478),(537,1026937276964839556),(540,136903559659544),(549,340322912878049595222002457726033773895814),(550,139104865665236),(551,1035945575865442438),(561,123314344738325600836091970),(562,15053020595190753755202),(564,923326993851793540),(566,932334193106534532),(568,986377388634980484),(572,2515281262251981731508037960089628),(575,1031437027898433672),(580,130857387671767),(585,115456179345887319801995308),(587,8043744301370278731862),(593,28412155116929533650141204),(599,139103322087600),(604,7637807818416556556438),(605,702645111263600673),(610,2398355975300804952081),(612,9335092953771664892092),(614,981899629007347752),(616,8744738593318865789014),(618,4501397412237050896409),(620,9298113844446847803421),(630,1139534415682732237),(631,15385134050510213914643),(633,66196547783641049131622548),(639,4612172442924828983328),(640,28412155107918485769150484),(642,1032511208379248949119349596181),(643,923325345322639495),(644,15238595925285077114912),(649,940927521757171778295085572116),(650,1040449725516685447),(652,120960574849172),(656,1130537661654278292),(663,63477573692331231921579323170702901324),(664,122060220711062),(667,123709488226454),(668,609133602755144512689226924182),(670,1711436584253612092),(671,12986944727088527310875),(672,139103590695117),(673,15348127941031868137489),(674,138552828133500),(676,12581242467601325924372),(677,1103503968926580886),(679,8154023877266649817113),(680,2039860),(682,73752555629771149290963079),(683,125909182669013),(689,139104933036245),(698,250079908047615781915729231880),(701,14020088513049668362285),(702,2515281262251981731506388558430236),(708,9335151509363181977757),(718,1139536613564719249),(719,76171514123198172359172303),(720,42041906573284951457934968668837871772),(722,136904567431383),(732,1540281106178498585),(745,14021056788617746849869),(747,1108003719121903763),(753,1098995421160906885),(759,1720435537305149471),(764,3468379716618840866835),(768,9445872500154502996125),(769,15436906723),(771,1873550777474342937),(773,122406949352292283289100309),(774,3468280653922062196768),(779,129757741613220),(781,139103322153165),(783,14094852760018017280087),(784,1387141674538803220),(786,37783433305411991298613273),(787,563003283292282909),(788,3209972179399069605907),(789,1108007568553975958),(792,2865984717634417236303527039673331847084146712),(793,130857387614374),(799,1153060607929049303),(800,127008962781399),(801,139104932864215),(802,309518561313305554164122075180),(803,15384967400829514850329),(804,138555311210682),(807,106390084249001693230407705),(808,1639370194458083372),(814,8117504253867792375965),(815,136354878464101),(817,1026937270185918505),(822,4095636594410358423596),(826,131407076245678),(828,42706500256574412438503981769150218337),(832,1441187618040913952),(835,122113314174702018944639008),(844,1927607717301207090),(850,711647910324084761),(853,1108009217821393103),(860,3726535069304258691113),(882,1711436584052072507),(886,51177428023221085793878941840464576518),(888,131407076188334),(894,15790975927630359339028),(896,9297969744653746610197),(897,2150158270771006118239079124811820),(898,9445746396615687774361),(900,122113314174702019414425632),(901,8301967182756440096913),(902,1121517267790217412),(904,139103321694361),(905,16980418723),(907,66498779238544706425299091),(910,123709488226466),(912,28412966877247718599942169),(914,28413151353713248545480726),(915,9150544413602230616196),(916,9003002017000365596820),(919,93091900251237576014536729),(920,74357940935342691024519315),(923,29319845709404375378812948),(927,1117014767808692356),(928,1751936540138848260),(929,67102393472023290916814995),(930,138546787311701),(931,10330559516384881221654),(932,4989982851225372735606097517396112),(933,1751958533056086060),(934,1823994134176776196),(935,1842008532686258180),(936,11806479192864413949969),(937,963862685744357416),(938,96725429056282854917668884),(939,4612100396326377136148),(940,3547445),(942,9224480056518695886995),(943,1753254225954763819422961832527388271059811970501207703556),(945,102266460979345),(946,127008023117960),(948,3350799),(949,9150553390007911129097),(950,3481873),(951,16644784337),(952,274849892430330135542183084076),(953,210469453936931386624741416977),(954,25994340227052891329839108),(955,3350807),(958,11806353092076122742801),(960,3514649),(961,3547417),(963,125909249466501),(964,3318043),(965,3350811),(966,139103590686896),(968,3514653),(969,3547421),(970,3383583),(971,3547423),(972,3252517),(975,9445746390018416697501),(976,15503999151),(978,136354877710377),(980,14352044320389790793794),(981,1878069769794920477),(982,8449568151446926557316),(983,1819512527466643500),(984,1842030525603495980),(985,4612122915425703165972),(986,32038674262801896899411984),(988,14942340130748496445506),(989,124826092304153396034289690),(991,7748348669620493910163),(992,1787965337157812228),(994,10330361346456203501573),(995,32039670540121858879045636),(996,9003002017000365400221),(997,309518258860444672981253660708),(998,126457595928741),(1004,3547457),(1005,139102516387987),(1006,3579082729298287919126),(1007,32040297760945562395926534),(1008,490947339595644932),(1009,4612122896730717134873),(1010,3252585),(1012,127008023117957),(1013,4021840612566875078672),(1014,14610298737421724516418),(1015,756685010740740136),(1016,1026900988382969956),(1017,954843394345042004),(1019,127004264505479),(1023,29319845686869884097708052),(1024,1121526064957112516),(1026,11400650854581838192669),(1029,11806479192864883712025),(1031,1134987379439861884),(1034,134155922612429),(1036,1035908187637710950),(1039,15385147558008749203476),(1040,13758922888),(1041,684627416702812184),(1043,3416421),(1044,123709353992340),(1045,1008886589873487968),(1048,11363649242107862130708),(1049,114363102429319),(1050,3449113),(1051,274854729019115366590001463342),(1053,3579060207449779937300),(1054,127008693756039),(1055,1139536064413335652),(1056,9335065928322052685958),(1057,1134992872366907445),(1058,51177427936563469212387987540404125700),(1059,74357203016031898994720918),(1060,51178016225478991900676069276831260692),(1061,125908377272456),(1063,117108659953811),(1064,125909182619784),(1068,9445746393866908999839),(1069,136354073264332),(1078,10330415394599534272529),(1091,1153048512159940783),(1092,1335320),(1097,125909181988997),(1104,11806353092076257017881),(1108,1139534415213011092),(1110,123708816695429),(1112,725166955677581328),(1119,1720442133703827487),(1123,1013430876733210757),(1134,13023815693936053395461),(1136,139101979811997),(1137,1153045214363517088),(1138,1121517267924459668),(1139,69823325080296518278488088),(1140,968388279966818436),(1141,7859069664260307075112),(1142,1121518367436087446),(1144,186922681524277),(1146,1121527164602957921),(1149,1153045214430716119),(1150,4612172442924828844057),(1151,3579091735398031007769),(1152,125908847075538),(1155,11363685274753373151252),(1156,954848891298914397),(1159,8486470664935945076903),(1166,4612122914324849532953),(1169,3925099952609621029030692009547774545323360284),(1170,11363577191111498047513),(1171,262474421489161483201370275844),(1173,102763306790158905553362969),(1175,138555176222816),(1176,11400650854583381794869),(1178,29319919527907518755242016),(1182,240188176051521727687804821529),(1189,11363649245956354228265),(1193,3579051193653321211926),(1194,1724914395572043808),(1195,626471413061253001856599474333),(1197,15384967400829514850324),(1199,1139531116677685405),(1201,968373436358566035),(1202,4612122919274463871008),(1204,136349240836228),(1206,436899197338763296),(1212,123709488275615),(1225,7748182557097831983063236356816940),(1234,1720442134777831503),(1238,32947139744644019507281964),(1242,12618036870511105556559),(1243,626473226892776360596723966005),(1244,1031448574247477381),(1245,117111747141780),(1246,210015110283326),(1247,1540282755446382614),(1249,210013029818430),(1250,28412966809682178847457288),(1251,11363577188362316300313),(1252,3383639),(1253,3416445),(1254,14056855885013754445856),(1255,4612172460519766851664),(1256,4612172460519766794272),(1257,37783433323428041827393568),(1258,1873533183275270176),(1260,123709353599109),(1261,232759023736076107084845989908),(1263,12544348973408069525524),(1264,3383679),(1265,1010196854899879905402200621122),(1267,117112082702469),(1268,11363757328498918924313),(1270,4612100385331395133472),(1271,66498779238544706290983045),(1273,1116981224716894238),(1274,557140121105158535093331165341),(1275,115456917238169915588354092),(1276,1121522215592165524),(1278,4058720597062372016160),(1279,2072825),(1280,140754200477909),(1282,3449141),(1283,15348127970173423058976),(1284,1139534415011561648),(1285,3416405),(1286,29319919527918515348176916),(1290,3514721),(1291,1139531666433941652),(1292,250093206785087918140614320157),(1293,127008023134358),(1294,210015110414430),(1295,3449173),(1296,1866192158128120523177374324523020),(1297,25692699239112873404039188),(1299,14094852763866106617878),(1300,1000352269719303060980098236441),(1302,1139527817807437981),(1303,1099002018432434381),(1304,210015110414398),(1305,122060220391559),(1307,15101116552),(1308,4612077867331848757265),(1309,4501500985682430394400),(1310,160950945671151468505186172948),(1312,1540282755714834454),(1314,68725181423645),(1315,188022595969046),(1316,6198795141428650868776),(1318,1153060608197492924),(1319,16980549716),(1320,262470492037476332793191841836),(1321,626464157218677831915835392145),(1322,968383332164452484),(1323,56494056015493839417948360825565659140),(1324,1139537711398584407),(1326,5866771764703707406471),(1327,1139527817807241364),(1328,1391681012522254396),(1329,3416373),(1330,1153060607593439420),(1331,1153060607593390268),(1332,1153060606586618013),(1333,25692699239116721896062996),(1334,1108003719927292039),(1335,117111746961555),(1338,4058707070319363227680),(1339,3514709),(1340,68010268698597895616839708),(1341,1585320401255964704),(1342,139104194699489),(1343,210013029646387),(1345,1531270607113969684),(1347,140754200223957),(1348,4612077867333123825689),(1350,16644251712),(1351,62870046294216368882516103),(1352,136904297930785),(1353,139103322153120),(1354,1860038328989499414),(1355,703187724824897537175839735820),(1357,4612068869480053448724),(1358,37783433282875301464145940),(1359,1711436584387518493),(1360,117111746961556),(1361,139104933036257),(1362,208915598639164),(1365,138555311251631),(1368,136903425425432),(1369,1715907196182986784),(1370,1134993975838253151),(1372,125909249728676),(1373,139103724937380),(1375,1445724208050700348),(1376,990909030104211589),(1378,250083535267882063511752671273),(1379,841892317581220102634742194196),(1380,711652310518341665),(1381,3449175),(1382,139103590588564),(1383,1441205211434975263),(1384,1121517268192895172),(1385,1711498158918287452),(1386,37783433305411993916112928),(1387,37783433305410893599178784),(1388,139102919499972),(1389,10330559504839942021139),(1390,136354743509033),(1391,1265564827444174880),(1392,1139514621251829917),(1393,4501442454832206561312),(1395,4612122915425703395350),(1396,3514711),(1398,37782916796576829731733536),(1399,29319919527907518889558048),(1400,14295867528),(1401,13023838211936069525533),(1403,232759023736076107085114449942),(1404,140754200477925),(1405,4612235510912603635741),(1406,19647332235247982129446932),(1407,9445868003702574022860),(1409,1445724208050831420),(1411,12544348967910376710169),(1412,4612068869479717904404),(1414,9445849978307337388207),(1415,4949474988139360190908788021829652),(1416,1531291499445788692),(1417,56497869158019043824780075127055523860),(1418,136903559659584),(1419,2629913),(1420,1531274456545517588),(1421,4612100396326712680473),(1422,140752857964720),(1424,1153060607593193645),(1427,123314344747336099095494722),(1428,15385147574503235821645),(1429,1531305793096949828),(1430,2398355975300804935697),(1431,475423382946137693177195593753),(1432,1783483730447679532),(1433,37783433354950489835978772),(1435,15385147560759206117436),(1439,11363577184513824161817),(1440,71333560125763489279221905),(1442,6641530511650326749316),(1443,65894242622850078675615876),(1444,123709756547225),(1446,29319919527918514005606420),(1447,1265558230038773780),(1448,515036255277603405470345863208),(1449,10330415394599735599109),(1451,118854636663162253121731854344),(1452,11806208965891655467037),(1453,118207835963539),(1455,6936846558568276579038940627583052),(1456,12987070831177568067609),(1457,27808430166941764950343700),(1458,17249050688),(1459,1720435537103675423),(1461,1139547059999326365),(1463,14430027923),(1465,8052809885368284702762095335383058),(1467,15089733919008555704326),(1468,136903425425472),(1469,8449568166842706763911),(1470,136353871487108),(1471,33551491928950896100589612),(1472,114859759342613973703311405),(1473,14094852760017815953495),(1474,11806479192864682352657),(1476,1153045214095073440),(1478,9445746396066401747101),(1479,1153060609606852796),(1480,120960574726291),(1481,1008893737839919200),(1483,15369674915),(1484,13960249479),(1485,14020088513048594579485),(1486,8301827554674377588872),(1487,4612077876679308206105),(1488,134155788370125),(1489,1139516821281816738),(1490,9187478468785342161058),(1491,1108012517295775942),(1492,3468379728164182761491),(1493,1720443782971269151),(1494,983009019136208714960300400665),(1495,14631444613),(1496,15053034108739421585474),(1497,1117015317564457119),(1498,74962477582580656228262038),(1499,1139547059596730527),(1502,7674638256169058181253),(1503,4612122918174616682528),(1507,968387732626989206),(1508,1040449725718372514),(1509,1117010915759415428),(1510,14094753691269427855407),(1511,436884901539864605),(1513,32039854998555396720312336),(1514,11363649242107861958661),(1515,10330559509787811454981),(1516,12618036868861837647879),(1517,37783433354935644885319712),(1518,14942340134597927993410),(1519,1540282755445891091),(1520,1013431976714281105),(1521,25636462686),(1522,63472786966907651102848931733105393708),(1523,134702322122836),(1524,389329884951174371177438968872876080545810),(1526,1441220604597854240),(1527,14430126215),(1528,108312969494662),(1529,1585320401322639391),(1530,127008023158934),(1531,114362364010661),(1532,968378385436033183),(1533,623995532539951397781544075412),(1534,7637744768021773295756),(1535,1040449725315408017),(1536,981902929958592674),(1537,1026926275069476905),(1538,269902968788186869195566759980),(1539,76471568700152851159310493),(1540,14905446628855839596585),(1541,130855843766437),(1544,74961075454362628134158481),(1545,12987070831177568526368),(1546,12987070831177568362525),(1548,208919893876828),(1549,106115355779234),(1550,4501428928088392564768),(1552,29319919473846178935898120),(1553,8301823051074750234764),(1554,19647332235236435579535368),(1555,13758505093),(1557,1108003719927685279),(1560,13960265861),(1561,1026937277233332422),(1562,495449289687171103),(1563,117111143178387),(1564,31133308234798268361678855),(1570,4501501003276764282912),(1571,7674633752569565028492),(1572,102770058275970783923052564),(1573,563003284097769503),(1574,11806208974138261053457),(1576,14020088513050138124341),(1577,11806208974137992618001),(1578,959375034069352613),(1579,106389051217826614702506001),(1580,1153045213557817503),(1581,1035950524204638342),(1582,1121513419298078868),(1584,6198822165229935296552),(1585,1121518367436087494),(1586,1153060609606852828),(1587,12986944728738600443921),(1589,29319919527919614859411478),(1590,122060220809369),(1591,950348592085876873),(1592,8117553797861740028052),(1593,210015110283311),(1594,1121520017038639249),(1595,1139547607808000064),(1598,75566940623003356736667826),(1599,1098999269787607236),(1600,15503482966),(1601,1098999269652930707),(1602,140753327890608),(1603,4612122917624860639254),(1604,4501428928088258117663),(1605,1117016417478811854),(1607,1098999269653364869),(1608,1121517267790217349),(1609,123160269267102),(1610,10330568523584068886553),(1612,120960574529669),(1613,75264081897717705106325636),(1615,1013430876867125405),(1616,8412372896833289904169),(1617,125908377288852),(1619,11363577191111095369757),(1621,1013431975707672733),(1623,9335178530960543547549),(1624,10330469437794794242065),(1625,968380034703474847),(1626,127008962683044),(1627,129757741752484),(1628,1265563178176782358),(1629,67103315863271821324558481),(1630,1108003719927685270),(1631,28412966877236173258014740),(1632,1098995421161300116),(1633,14942245541958624911366),(1634,11806208975237504294929),(1636,1108007568553951367),(1637,990909030104334517),(1638,1121518367436087431),(1639,125351238328361),(1640,74357461301979076927676551),(1641,136905574064343),(1642,139103590695076),(1643,9187491975735597891741),(1644,123709353894045),(1645,1153045214430625887),(1646,188022998622275),(1647,139102651064525),(1648,1139528917520195737),(1649,13893140616),(1650,1098998719897100436),(1651,4612235510914549817373),(1652,127006747459719),(1653,123709487833223),(1654,67102393593621030745907342),(1655,1441187618913247257),(1659,125908376821907),(1660,1098995421160874117),(1661,14647012049144898576388),(1662,14020088513049064382509),(1663,1031448573777354889),(1664,9187469458837173674137),(1665,62871706577752443885592712),(1666,7563957791726800871560),(1669,1121516718168203417),(1671,125908511531215),(1672,1026942225304125638),(1673,11806353092076257116189),(1674,125908847091925),(1676,20771337599841348607198328976205774877),(1677,131407076245681),(1678,8449559153044570308740),(1679,15101100168),(1681,968378385436033174),(1682,1008928926910234782),(1684,1108005919286091926),(1686,8707854109071897763973),(1687,1121514519011033236),(1688,995412629462950021),(1689,127008023134361),(1690,262472003526792244406432153644),(1691,96718677692073663508422681),(1692,77380550641293840585457836),(1694,1076486769141743812),(1695,11363577188362718978073),(1696,11363757328497979400217),(1697,4612181467719021535264),(1698,1121520016703504543),(1701,1153045213960446097),(1702,1022438075987951764),(1703,1108009218089869462),(1704,1121520017173348559),(1705,125908511531156),(1707,1720443784515035223),(1708,8191322748760469250202),(1711,69219231389185426411004063),(1712,1585320401457225760),(1713,16980582615),(1714,1157562007659970644),(1715,1116979029519540358),(1716,1135032458745274409),(1717,8276094660117651752209828521984032),(1718,9002997513400737833108),(1719,14899929235),(1722,954848886466486293),(1723,9445746396615688069273),(1724,8302034749398522790045),(1725,123708212715665),(1726,119687567288493311217205314),(1728,1135030266232430748),(1729,1022421581635739802),(1730,1540278906819698713),(1731,63473172402018691619650015179443634207),(1734,11363649245956354154516),(1738,4612100385331260686367),(1739,15089914069593136472110),(1742,136904298954912),(1743,1139534415213011077),(1744,1441187618107940889),(1745,7563953288127307718796),(1746,15089828501747556081668),(1747,1441256888481579040),(1748,1819512527936544812),(1749,1121523315975774305),(1750,990909026278645893),(1751,17614238560735380151424580822902341649),(1752,633883637795466583818462560413),(1755,17613609744135223638407868587557593094),(1756,14094852772111974023247),(1757,945862663575195233759448121438),(1760,1711473419906539573),(1761,93091014645392451370721300),(1764,11363487112520941248532),(1768,139103590449316),(1770,3813571725788089097428966604677465285943738412),(1771,10330320810210796642311),(1772,11363433064927097757716),(1777,1139547060267884750),(1778,981897982156013608),(1780,59243416400319521383055493),(1781,14020088505352482988085),(1784,6198808639032118452264),(1785,8264952076524132671509),(1786,810733705034899477),(1787,8412399899736201928725),(1792,105014904504479),(1797,1062184593820167800035664404501),(1798,10330568530181138620436),(1802,136350113390724),(1803,1116978479696093205),(1806,1117016417478754461),(1811,15503843494),(1814,1927609368179474524),(1816,15369609380),(1820,1035945575193837702),(1822,9150301219222755262596),(1823,1117016417277452494),(1824,135805055565988),(1827,2535563671855448907461402672087084),(1829,15827743311141397766173),(1830,33248928320056223494045713),(1833,10330613552982870097937),(1841,136902083084328),(1842,16710983744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676425 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x358424983cb03a5 0x209415883f307ee 0x1e0c56f82af0fae 0xf0c42183830f02) (w 0x48c07881851842 0x117403082d701fa 0x33745f181c30146 0x103412789c913c2)) (q (w 0x19e4213841f04d2 0x2741a283490686 0x9f4021824704f6 0x1cb407c861d0426) (w 0x6414582d10e76 0x31c1b0836306ae 0x10e20480090b5e 0x1fdc42784230825))) (q (q (w 0x1994432888311ea 0x215c50e877d153e 0x298c3ac89e10fa2 0x222c20485af0f7a) (w 0x22141c986cf06c2 0xb4439688a51896 0x241ab80190516 0x27602180c706c6)) (q (w 0x15643598dab03d9 0x2407c85190a3a 0x27419d80fd060a 0xb4439688a50726) (w 0x10c44588e70516 0x64063836306c2 0x33945fd40a386ae 0x13e40b3884f01f6)))) (q (q (q (w 0x5b405184271046 0xcec4a580fd063e 0x18c444283c7013a 0x222c4738c4b0726) (w 0x102402188a51136 0x64063836306c2 0x242ed80f906ae 0x2614582d10e5a)) (q (w 0x22021c8e91435 0x1d12004c2d10db6 0x89a04ec00513be 0x4941a040a38a7a) (w 0xdd452840c78652 0x1e4037841081f3 0x2f406c406f831a 0x16a452040798702))) (q (q (w 0x3ee35f8c7e81b3 0x10b20e1ca150df9 0x2f1a0f6c00d1a62 0x16bc4e7422782be) (w 0x93e27b8d6c848f 0x22d2134c12b1155 0x6cc618427b8b36 0x9f60068b468367)) (q (w 0x31e0638c0b18a9 0x1762145cdf11241 0x242a168c5f30f3e 0xb1c05342d78516) (w 0xcd206dc0e101b6 0x4c13e42c7845e 0xc161c38afc84fb 0x2602194c91d12dd))))) (q (q (q (q (w 0x34e219ac8d30b92 0x2bfc37882ed053e 0x320a176c4e11866 0x5a429943438b1e) (w 0x153c2fa416989fa 0xe7c53089e8868b 0x2fdc71843758aee 0x5421c1c4d70842)) (q (w 0x1eb20a8c9c913c2 0x31bc1b38e39000e 0x33dc212800918ba 0xb1e2c982c686cf) (w 0x146a1e1c59b1931 0x1bac2c286c50896 0x108e0b888c48813 0x1d4a216c763004d))) (q (q (w 0x2b5448885a7174a 0x10f637088df047e 0x2a8202bc057089d 0xc6c68144498256) (w 0x10fc113444b845a 0x11461ae891e844f 0x1fba230c2f30365 0x1542239c9ef0e2e)) (q (w 0x9a444544938726 0x4d609a801884d3 0x242c37982d70726 0x13f62e38d5089bb) (w 0x245a276c4db09d9 0x191407d857b0856 0x218c55287230ab2 0x2448c890d10ae)))) (q (q (q (w 0x169c25183cb0dc2 0x312c462817111da 0x13d466080fd0726 0x10ae1ae890b0d7e) (w 0xaa4718864918f9 0x92c18f8d23121e 0x10ac3ac833b066e 0x23b42d384a3078e)) (q (w 0x1b44235800902e2 0x248462588c50726 0x330407e835d1216 0x9a2154c6bf09ea) (w 0x3304154820d0426 0xd7448586bf09ea 0x244448e82ea84d3 0x24841ae890b04d2))) (q (q (w 0x2a8445542698aa2 0x35f400e87c08553 0x2d8454b814b028a 0x20743c8817f030a) (w 0x42c40f86fd0ef6 0x13345a8442b8ae2 0x24343e0806710d6 0x26c10c8a8e899b)) (q (w 0x17a425f80cf10d6 0x243417c84cd1afa 0xf423584751236 0x1840a488c5028a) (w 0x7c4da829a8a3b 0xcdc19d855d0d2e 0x272453189cb103e 0xa6e1c987cf0fa2)))))) (q (q (q (q (q (w 0xcdc15983211661 0x147426688250eb2 0x34dc1fb82f905b6 0x11ac00489190536) (w 0xe4c109842b1156 0x246c23a835d1216 0x23140a2803d121a 0xb6c6ea42b38292)) (q (w 0x34dc1fb86970642 0x1f5c19b87550aba 0x1e04531881f1392 0x84c1c9877b0ef2) (w 0x5fc1598184899b 0x4cc09187ef099a 0x10ac4558aa101fa 0x246448d890d0426))) (q (q (w 0x242c1c984750012 0xadc07c42b386ba 0x6dc16d85a90b5a 0xfcc1fb8c15152e) (w 0x1bf43e8881d0f22 0x3e61c98571103e 0x243407c84491155 0xd7448584751236)) (q (w 0x242a215c2b31116 0x15c428ec35d0556 0x244c21580fd0552 0x320c630806e8553) (w 0x4ac2cc81ed1982 0x85446288ab10d6 0xaa40f78201041a 0x1afc2a882b31116)))) (q (q (q (w 0xd74485892111be 0x9a4489846b08ce 0x9a62828b3680df 0xd8c4458357165d) (w 0x2484154c56906ba 0x1be03782b39222 0x207410987531825 0xd74485809d1416)) (q (w 0xe4c3ab442b9226 0x8340518c148a0b 0x6409488ab05ae 0x207442a89b50a0a) (w 0x282c53b87d91392 0x15a404e88030ff6 0x2464490890d09d6 0x3f41ae890b0012))) (q (q (w 0x17ac23e81b8813b 0x207c37e881d0f22 0x22ac2b8820d01f2 0x244452484dd0256) (w 0x248448d890d013a 0x27607e835d1216 0x37942e68c4b1189 0x23ac6648163197a)) (q (w 0x28e4888a4909ea 0x3e668582271bc9 0x28c2b485050aa1 0x248404e89130da2) (w 0x3f4037835d1216 0x248448e8550813b 0xd74485809d1116 0x33bc1e882a28147))))) (q (q (q (q (w 0x169c6f285cd118a 0xd7448588ed197a 0xa8a094c4f50da2 0x108c67783d10b6a) (w 0xd7426e890b0252 0x1bc49080a31222 0x207a051c09d1116 0x4a63bd84cd0ada)) (q (w 0x246448d890d0aa2 0x1374489890b0012 0xd7407e842b1222 0xae449887548547) (w 0x10dc00f87ca8847 0x36a452886450e9a 0x15b414d83f70846 0x2efc1e583cf0aba))) (q (q (w 0x51437085510772 0xa8c0bf81850296 0x244c215891109ba 0x2448c891b121a) (w 0xd74485821301fa 0x248404e888b0146 0x231407c888a813b 0xd7448582010426)) (q (w 0x3e615489108147 0xa8e2a385cf1bc9 0x1fbc60080f70e61 0x237c4768ccd18c6) (w 0x31a07bc6bf0da2 0x27b400c87ef070a 0x11741e88c4b009e 0x231465e859f096e)))) (q (q (q (w 0x151c1518de51802 0x354c213860301ee 0x13d469788e50ab2 0x1b4405182b30d7e) (w 0x242c004892111be 0x27403785db06ba 0xd5c15580188147 0x242c03a888b0426)) (q (w 0x12b4258845d06ba 0x1fbc427813e818f 0x244c4908c31018e 0x176c2d185590146) (w 0x151c6f284ad0962 0xd9444540c780de 0x3de1ae890b0426 0x4fe10984cd0309))) (q (q (w 0x4fc14d842307ed 0x29442328da5021e 0xf2c1e7855d0ada 0x243421e86e10772) (w 0xe4c00489191236 0xd7448582130936 0xf464c87ee827f 0x15b445584650e9e)) (q (w 0x31ac080810b021e 0x84c09f8c8713b6 0xe4c2d3891b121a 0x4fe24d835d1216) (w 0xb6c3aa8703066d 0x2b5214dc3f307ee 0xbaa151c6e30aba 0x146c27484f9027e))))))) (q (q (q (q (q (q (w 0x13dc6f289130d7e 0x1afc06385510a36 0x28c04e806f1242 0x1542063c92101f2) (w 0xd7448588c51896 0x1f646d3834e81f3 0x13c0288d5710c6 0x132c25e845d0cca)) (q (w 0x1adc6f280c10886 0x93c64187ef0d52 0xd744858c990a36 0x244c06380f900de) (w 0x22ac2ac809d0146 0x15a448886bf0ae2 0x124c485413f9242 0x4fe490813f06ba))) (q (q (w 0x37946d6803300f1 0x146412787ef08e6 0x222c197811d14ba 0x85410980f710d6) (w 0x22ac35f813f03de 0x15642b485711222 0x3e4037835d1216 0xce490809d018e)) (q (w 0xd74485821305d5 0x19342618aec80df 0xcc037851c80f3 0x154405189131242) (w 0x1be39a83b28067 0x276102810b0ea9 0x28e04d8c4715c1 0x62063c3b70031)))) (q (q (q (w 0xcbc09c40f78682 0x476098801881f3 0x62090c1210031 0x4dc00c4125824a) (w 0x4de19f80188263 0x6209cc6c10031 0x1b2c00c413f8d9a 0xaae1a980188553)) (q (w 0x62159c3550031 0x98400c42eb864e 0x98e131801884c3 0x992193c32f06d9) (w 0xcbc1e04265865e 0xcf619e8018867f 0x621a0c3bb0031 0x4bc00c43538752))) (q (q (w 0xd565168018825f 0x621abc9630031 0x279c00c436597ce 0xea61978d1c86db) (w 0x4f21d9cb210031 0xcbc1df413d865e 0xee61978df2876f 0x621ddc32f1be9)) (q (w 0xcbc08b43bf8f0e 0x5ee0bd8018822f 0x29621e0c32f1935 0xcbc5a24423865e) (w 0x10f65c880188857 0x621c0c32f0701 0x30dc00c44739996 0x12b663880188927))))) (q (q (q (q (w 0x62258c32f0e01 0x92400c42f585ea 0x12de19785548493 0x62007c32f001d) (w 0xcbc04f4037806e 0x14e1978052813f 0x6204ac32f0129 0xcbc3d644bd9582)) (q (w 0x663e48018865f 0x133620c8a8317a9 0x7c2868697167d 0x244ba44dd8042) (w 0x108424c451d92f6 0x93419d45258136 0x194c35688008a7b 0x43c1fc454f971e))) (q (q (w 0x155611888c087f3 0x38745c68e3f0bf9 0xebc4a645979712 0x15c44e68a9e875f) (w 0x16b664c87268b3f 0x1f4c4e488350655 0x2d646d4432b8f9e 0x1ee43f6832b1a26)) (q (w 0x15bc2af85af041a 0x1f0408485f88bb3 0xf2c6d48b3102b6 0x344c5ac86810f8a) (w 0x8342ec82c115be 0x35845f241098b5e 0x2b7c4f088250746 0x1a045ac87790f06)))) (q (q (q (w 0x182607f85f88bb3 0x26ac19585d916e5 0x144a195c60912ce 0x2532289ca631396) (w 0x176627a841f0e1a 0x1c3468a865f133d 0x175c22284f5083e 0x231a2ebc8290db2)) (q (w 0x2fbc4b4862f884e 0x5aa318c35d09ea 0x175e31880150bae 0x18c646c81db1145) (w 0x1c3407e811f1086 0x107c41485d914de 0x35bc0b585a719be 0x25e427a8015087a))) (q (q (w 0x1afc669416b8bae 0x13d45f7862f12d2 0x1b846c3416b82d6 0x13d436c86aa8baf) (w 0x5ac2bf858b0802 0x39046a7800c82d7 0x224c214802b1c62 0x16042c88c008803)) (q (w 0x138439e88588aff 0x4e609c8cd28b03 0x1f042c5cd610fd9 0x1d120bcc10f02f2) (w 0xe7c5cd45d9800a 0x6d62f081b48c5f 0x31222f0c1f717e5 0x17f2324ca631416)))))) (q (q (q (q (q (w 0x99232fcb891bc6 0x200462e8035059e 0x19de35386a91c82 0xe4c1c8827b1315) (w 0x139469e8c0a84f7 0x298c3e88c5310ea 0x244c12582650676 0x1d64144833a8cf3)) (q (w 0x37ac3e8885707ee 0x192c387898b103e 0x9ec2ac84250c2e 0xd433c467b92de) (w 0x244c00480fd0cf6 0x9ec35f86770dba 0x9ee4b7842500a6 0x27e4003802b1c71))) (q (q (w 0x1094004827b065e 0x335c4bf427b92de 0x10e41028213116a 0x2ae435985170cf6) (w 0x109435f8e410dba 0xd84489467992de 0xd744a086790cf7 0x12dc24584968cf3)) (q (w 0xa5471c845f08b6 0x22d21b5c00906d6 0x84c102897f0b1e 0x10e413dc96f04f6) (w 0x10941ae894106d6 0x10e607e867912de 0x117c22d84d11001 0x2b4438682950d66)))) (q (q (q (w 0x3f433c843900a6 0x225a029c96f084a 0x14641b5827b06ce 0x2504479805313f2) (w 0x15444b7842506ba 0x3144242865080a7 0x117a13dc3930df6 0xd8c4c44367975e)) (q (w 0x14141c9826886d7 0x4ac65142698ad2 0x2e5c637884a8873 0x122c2d1449799ee) (w 0xe7c2b8881e89a3 0x1234255827c8cf3 0x1094364861308b6 0x2e5c63784f70d66))) (q (q (w 0x281a246c49719ee 0x236433c81f70b62 0x7de4ca88c11366 0x117c22a8075081d) (w 0x116c04483c0892f 0x2e5c20789690826 0x33e4212812f19ee 0x7da1e0c6c9091a)) (q (w 0xdac07e818700ae 0x15342c2844706c6 0x4c674845b0a8e 0x10e409783c100ea) (w 0x122c25f85591946 0x125c26584e11202 0x33dc364848d19f2 0x10c202bcb97084a))))) (q (q (q (q (w 0x1d62d181ab0ca6 0x230443f85af0415 0x139433f8a011366 0x4bc14a8cb6825f) (w 0x140c0298988825f 0x4bc12b40538d92 0x33fc35384e100a6 0xa4045842b0a62)) (q (w 0x13dc2a385851946 0x138427284cb00ea 0x109422d84550916 0x2b6403a412f80ae) (w 0x61e687842519be 0x22a0d5c73d062d 0x25411b8ca30052 0x109462d81ab0bf6))) (q (q (w 0x1cf442884e100ae 0xa404a8ca28357 0x99204ac4250102 0x16d415f41f78526) (w 0x265446082070b3e 0x19fc54388a31366 0x390430b84bf0c56 0x1094014803508be)) (q (w 0x82e0b58d5300ae 0x2e5c1058d6f081d 0x1f341c182648417 0x38c422f802b1c62) (w 0x82c2a385a309a2 0x10940b58445030e 0x192c6f5402b825e 0xa4c3ac868910ae)))) (q (q (q (w 0x302c4a682651a82 0x2546c084b30356 0x109471c844f08a6 0x228c015812f0ab2) (w 0x26cc12588c100ae 0x26541038bbe830f 0xe7c0c384411916 0x228c09785591366)) (q (w 0xac4c488c100ae 0x302c0fb8688830f 0x1dbc01a84b31c72 0x2b34329840b022e) (w 0x4bc212818715b2 0xac4c480571146 0x192c17c84fe806b 0x217445f88d8822f))) (q (q (w 0x17c440f86e103ca 0x61e1cf810b0ab2 0x8140c381170d19 0x6ac21580f1129a) (w 0x36042598ca3081e 0x1acc2298095096a 0x38e462d844f1366 0x32d46e88ab90c2e)) (q (w 0x228c4608989006a 0x4bc02b8425172e 0x19dc50040358056 0x3c621283610e72) (w 0x3604329872d0d09 0x113c22984b301e2 0xac01a80091c72 0x168a015c425025e)))))))) (q (q (q (q (q (q (q (w 0x1acc03b8ba110a2 0x12dc6518acd065e 0x1b240158007001e 0x3e2007c057084a) (w 0x146435984f91372 0x1094364800f0a2e 0x338c009400f80ae 0xea42088ba100ee)) (q (w 0xd3464186b309ee 0x10943648b970a2e 0x132c5bd402b801e 0x13e413e83a90822) (w 0x20ca01ac425172e 0x22a03bc0130996 0x115455c84e5052a 0x48c207841308b6))) (q (q (w 0x15c5cb80351946 0xac2cc858700ee 0xd9a01ac425001e 0xac2c38035012a) (w 0x11b2007c425001e 0x1acc13e8077077e 0x4d45508ca3049e 0x3c24986c9172e)) (q (w 0x138403a402b884a 0x11b4208845508e6 0x124c5cb840f08d2 0xae0158425001e) (w 0xd603b84d71731 0x15e1df86b306d9 0x15c21280350055 0x4dc30b402b801e)))) (q (q (q (w 0x10940078ca3006b 0x265203ac02b09ee 0x192c02989b3048e 0x156456c855700ea) (w 0x1a9c6648b99097e 0x124c5cb805708e2 0x109400784730a8e 0xd2029c02b09ee)) (q (w 0x1a9c02986dd0cfe 0x2e5c02b84711732 0xac27b8ca30926 0xd63648425001e) (w 0x328c01a81371571 0x3e007802b09ee 0xae27c84f704f9 0xd3a01ac2f91015))) (q (q (w 0x13e22c8051009e 0x13c029c05b00b9 0x15e0e983f6809f 0x20d45b980ff0095) (w 0x12c0ad8b7680b7 0x27242d78a2680bb 0x9bc19c407593c2 0xcc48f40778506)) (q (w 0x13846bc408b922a 0x8942fa4095843a 0x3fe0bc833681e3 0x3da08bc4511215) (w 0xb8c48f412f84c2 0x2eac1e88954826f 0x1b4c2b1418783ea 0x245448f80330357))))) (q (q (q (q (w 0xd8c48f4137826e 0x7de39c83e683eb 0x1a4c1c289c70681 0x732105c7231b76) (w 0xa123c097023a 0x2e8429c40038e66 0x1b0c35686af0dd6 0x17e060805e84af)) (q (w 0x2c4a137cd63085d 0x9ba141c51108ee 0x9be48f8033026e 0x1542149cb2b01ed) (w 0x7dc48f42958226 0x26f2137c26f122a 0x358c01942bf87a2 0x247a18bc91f0067))) (q (q (w 0x164c66d432f9ac6 0x44c1c982ed03b6 0x247c00481390e72 0x222c09b891104de) (w 0x1384228890b03ea 0xcbc4908317122a 0x27d40b8853083eb 0x172410e83c50b06)) (q (w 0x138446f81f5118a 0x13320fac317122a 0x33c1fb43178236 0x1ce417640cd819a) (w 0x11ac176432f8012 0x9bc09b832e8673 0x119c2c982d0865f 0x9bc2708339065e)))) (q (q (q (w 0x247c39c8009085e 0x10bc04581f5026e 0x1542045c13703ea 0x22ac09b89110232) (w 0x247c58481f58116 0x176427580050516 0x22c45581371222 0x20146534117822e)) (q (w 0x29dc28786970d22 0x5d41d3428b8dfa 0x4e439c85770516 0x24540fa892105ae) (w 0xd7448580331ac6 0x4dc488826f122e 0x45c489808b1156 0x16445334033923e))) (q (q (w 0x45e549844c8117 0x225209bc5c310b5 0x1a1a0facd750776 0x25a2137cb530e9a) (w 0x1c6019807b00e2 0x5cc13c83e51a45 0x5ce155803280f7 0x147213cc4e51815)) (q (w 0x187400489b30ad2 0x242426c88c28557 0x1854356871885a3 0x77216bc6530e5a) (w 0xa2a197c10f00d2 0x16cc633428b8232 0xd365d784568673 0xd9e42386b3050d)))))) (q (q (q (q (q (w 0x25a21b6c9e10bad 0x25ea0acc15902c6 0x136c6bb41639562 0x102460043838b26) (w 0xe9e22384f519be 0xfdc1e582ff0f61 0xea63408d9707e6 0x7ac0f380b51c79)) (q (w 0xf9e00489828783 0x2b2446881fb1131 0x103e0288a8e8813 0x7ee46c81fb1145) (w 0x81646082051145 0x812212cbdf0f81 0x228a217c2b30aa2 0x91a218c2b30aa2))) (q (q (w 0x10e61e081a1018e 0xd4c123840f12d1 0x10e40c7809b188e 0xbac1a7870b1c3a) (w 0x38740e4440f89ce 0xc540238bfd03be 0xf9470083530132 0x311c15741df89ce)) (q (w 0x63c02381910136 0x38541e080b5081e 0x77c273824712d2 0x308c04d818e8783) (w 0x139c1a981e90176 0x3854676842c881f 0x38740c7870b017a 0x71a21cc4e70b26)))) (q (q (q (w 0xf04220c19b0242 0x21fc0ef840f0872 0x15442178431041e 0x26542a8890303de) (w 0x7ec2a884310426 0xca0efc2b30aa2 0x16ec3f643c186c2 0x22e399808a881f)) (q (w 0x1ce46b186750649 0xa9c21984671206 0x5ac20685231902 0x16944b4432589c2) (w 0x19d43424325864a 0x10c65cb840c885f 0xb8e20682e31205 0x10e620681f71205))) (q (q (w 0x17f418e80d708b9 0xd741b0868f089e 0x1384233848f0922 0x2439c84390866) (w 0xa8419282e31206 0xf0206bc40d054e 0x2440c82a18c6a 0xa9e3f8840d1206)) (q (w 0xa5458742e38862 0x1b8420686bd1112 0x35c41587f30ad2 0x2fc41538cd5101e) (w 0x35e17189690826 0x176213ec01704f9 0xfb42ec4295960e 0xa9638982a4854f))))) (q (q (q (q (w 0x1efa0d2c2ad0349 0x24ac2ec42ad82ce 0xc963d985d885c7 0x62099c13303d9) (w 0x137c2254019827e 0xd86396854e83db 0x1762198c3310bb1 0x2ca42ec43ed9826)) (q (w 0x10b6005842c881b 0x2822218c63b1359 0x3d4079443382d6 0x3d631e883681e7) (w 0x144a21cc63b1809 0x17740da444b8726 0x113e2d78e0a836b 0x17621f1c3e30e91))) (q (q (w 0x1b845e641b18362 0x95e389825688a3 0xec20d3c213034d 0x44426e43b187fe) (w 0xa2e1cf828a88a7 0x18bc42a84eb1c95 0xca22dc5d90dc2 0xc44019430f861e)) (q (w 0xda61b480328623 0xca1acc3590065 0xc2401943198632 0x20e04180328613) (w 0xca044c0890065 0x9dc019435f86be 0x96e12d803284ef 0xca12fc25f0065)))) (q (q (q (w 0xa4401940818102 0xce13a80328523 0x99a13ac28104fd 0xa0413242678502) (w 0x9fe140831c84cb 0xcaa140c281064d 0xe4c094431d8426 0x186416782648253)) (q (w 0x3284167c6bd1002 0x1fc41678968864f 0xb3e20980d70c6a 0xb3c40c800912d1) (w 0x2e1438442cf8782 0xc9c1e0432b841e 0x35c4b480091032 0x15444b443278826))) (q (q (w 0x8bc5ce4327864e 0x25e04b8319045f 0x3da209c00f1ad1 0x1a9c5da4469827e) (w 0x11ae30b86150842 0x2f2c2358bb30a95 0x11ae30b84210852 0x10400f8cef0ee9)) (q (w 0xcec19b81850646 0xd044a681130e8e 0x1f640028385076a 0x24f2191c7590f06) (w 0x159c0dc847d0906 0x143ba4337870a 0x6dc07581b9003a 0x23042b583850f26))))))) (q (q (q (q (q (q (w 0x385c0bf81850082 0x11b63c181770646 0x32c5d183ef1299 0xe143d7809305b2) (w 0x24e00e89031356 0xaec1f7833b075d 0x64c19b8093056e 0x1d343b0846d03a2)) (q (w 0x6dc00e80eb0e82 0x5fc020856b0372 0xc8c4608e17030a 0x1f643c187590f26) (w 0x1dd2049c38502ee 0x19243bd81850082 0x2882065c0eb0226 0x8400e83330d2e))) (q (q (w 0x2814563401d803e 0x32c0db878f143e 0x19243bd8185003a 0x39944d540cb8226) (w 0xd7463b894e8327 0xade5fa87a483a3 0xaee1888309055d 0x37aa184cb651499)) (q (w 0xe4c31843118ad2 0x171c09b43239366 0x297c5f785ac826f 0x1d7a199c4f50b36) (w 0x29ec3a381470286 0x2b3c199897b062e 0x1e5c3ac8a0b142a 0x217443087d90f06)))) (q (q (q (w 0xf444b389ab10c6 0xe3c1c38c4b1366 0x50e5e788c1020a 0x37246e1841d1661) (w 0x25bc2e488cc862f 0x2d605a8274866f 0x136071804d01bd 0x10aa1d7cd311931)) (q (w 0x1f34132441d991e 0x11c6210882088db 0x11a239c69b0a2d 0xc9a0f0ce0103c2) (w 0x7ac0cd819d017e 0xd8c4ca40bf83ce 0x122e1c6862088fb 0x123629584a50a51))) (q (q (w 0x28c2242c4850861 0x2f62247c3cf0cd2 0x9fc34544918b5e 0x99213fc675058a) (w 0x8c46d842c58072 0x4c00683268927 0x3e44dd400d802e 0x2ec05a4013865a)) (q (w 0x2e341c1800c802f 0x3205ac2351712 0x2e2447185fd092a 0x198412d86148707) (w 0x37044d7425b8d86 0x125e05e800c892b 0x33ec03683cd1661 0x23c42298adb028e))))) (q (q (q (q (w 0x51e0898755124a 0xa4a1e6c4291bd1 0x185c30a84150d6a 0xddc51b42938552) (w 0x22621bbc089046a 0x136c006447d88fa 0x26418780e2894b 0x31c097430f8432)) (q (w 0x19845a040c78552 0xf32097c34104c2 0x9d21e6c26300fa 0x1204218405580aa) (w 0x12ae3c18bac8903 0x1202259c0fd0701 0x15a41888b370dca 0x2cc2188c3931396))) (q (q (w 0x34b41324481975a 0x2c0088326896b 0x3ac0cc400b802a 0x382008c1d703aa) (w 0x5610c8d05092e 0x134c00640e18632 0x66618c8d05002a 0x320eac36f1a7d)) (q (w 0x78c2e781bd1b46 0xef41f280bb1976 0x257c10c817115c2 0x173c0df40bb8016) (w 0x5c426980bd008e 0x2c9a0dec00b0432 0x6fe2d985df0752 0x78e5bf8b6714a1)))) (q (q (q (w 0xb4c006819d0971 0x86c1da895f11c2 0xd7c45142d38016 0xc84182436f8782) (w 0x282c0a38746860b 0x20743ec87830eb2 0x44c2f48c21104a 0x9420341478426)) (q (w 0x1f643ac8754804b 0x298c3eb829a877b 0x66214dc77b0f02 0x21fc46c808312be) (w 0x20e0f782150402 0x218c16e87970021 0xa5c33481e314ea 0x2a635880a88023))) (q (q (w 0x20e10980831145 0x256c19d82550049 0x5443f402594c6 0x313417c8015810e) (w 0x365c01287d107ee 0x159c2ad8b2714a2 0x1dbc08989671356 0xcc07283268333)) (q (w 0x365c01289d4842b 0x159c2ad8b2714a2 0xbf400a4255860a 0x34b200ac76f05f2) (w 0x11646008a550cb2 0x1f1c072850d082a 0x184020845302a6 0x298c5058835030a)))))) (q (q (q (q (q (w 0x22840d387d10fa6 0x73c4af876f002a 0x44c04189ab0a46 0x199431940e58016) (w 0x74c4d38c3504ee 0x23642da81470022 0x2c9c3c5877701ca 0x159c2ad81af0ab2)) (q (w 0x20c18289671356 0x52008c36f0226 0x560a188d912be 0x1c7c4ab86ad04b5) (w 0x2b844cf82030ca6 0xe3c3da40e58016 0x27f42518a750982 0xc1412a85b30cce))) (q (q (w 0x21c070887e828f 0x8545fc40e18ede 0x24c3a380a90eea 0x209403180670f06) (w 0x38426085e91842 0x16cc42d86591a5a 0x257c3b781990936 0xf1c1e583d111b2)) (q (w 0x156404189670a46 0x20b2049c36f0226 0x16cc31c84a31b2e 0x26ac0498255028e) (w 0xdbc089808312ce 0x1cac00a8a748127 0x4407285b30cd6 0xdbc04982d9079e)))) (q (q (q (w 0x461e085590106 0xf04008833312f5 0x2ecc1d380b08023 0x2f3c46c8cdf191e) (w 0x5600584f51182 0x13d408f8515064d 0x293c00a897a8107 0x442ac88c10ad6)) (q (w 0x180c07940118782 0x337c68a8015801a 0x13d421580f9197a 0x2fbc42783268127) (w 0x156462588d91932 0x25ec27a85711182 0xf0400889b30ad2 0x23645e582b68023))) (q (q (w 0x3c64c899f020a 0x2a61c9897b1182 0x2c646a863511a5 0x2c461585cd0019) (w 0x3ec68a841f1896 0x1b4400484f5174a 0x197425a40e58016 0x1084718865501e7)) (q (w 0x135c31a8973028f 0x13fa0a9c5cf001a 0x34b4439864b0606 0xc9c6008c27175e) (w 0x54c51981690a62 0x312c46681711a52 0x84c07282d10a3a 0x15c405486d10de6))))) (q (q (q (q (w 0x2c2ac80110ad2 0x22ec095889c81cb 0x226c09588b882a7 0x6662e78d5e82d3) (w 0x664442812b114d 0x54c31a81691896 0x245d280fb11ca 0x2a407281630016)) (q (w 0x442ac85690ae2 0x2a419989b28153 0x3c56e40e59182 0x285c20e8bf482a7) (w 0x6bc36284f502ee 0x5a60a989a682c7 0x442ac80e502c6 0x15d2072c0a91366))) (q (q (w 0x66c1934163853a 0x26c2838d2d0392 0x257c10c885b0cb2 0x58c51141a789ca) (w 0x94c0a189c314fe 0x50e1e881130426 0x194c40a85890019 0x50c4cf8ba70406)) (q (w 0xe14596887f09ca 0x1b54089810507a2 0xf3c6d74143888a 0x2cb435c838f1842) (w 0x84c181877300d6 0x320b1c2530226 0x2ffc0d382190146 0x28e005895f0ede)))) (q (q (q (w 0x18dc26087e50fd9 0x21fc03581631842 0x26ac0a188d90146 0x269c089821312ce) (w 0x28c658887e8287 0x16d43e988d9106a 0x259c4d58143037e 0x230408985670ab6)) (q (w 0x3944bd89a70ad6 0x156400880a91366 0x218c2558b308147 0x2dfc61a85ef05f6) (w 0x84c082838f070e 0x10840798e308287 0x37245bf820a81e7 0x1f444f08a6303aa))) (q (q (w 0x126c59383a90f9e 0x80c32980f310b6 0x84c2ac8635133e 0x23644af876f0226) (w 0x259c2ad85670286 0x28c2b588c11356 0x2a44d980e512f6 0x2bc17441638022)) (q (w 0x29446d4806500ee 0x6146588b7f1812 0x1da44928dc916a6 0x1f4c5938a63106a) (w 0x16cc5ee87cf0fa2 0x440a18163037e 0x156c10989671356 0x3944bd81130ace))))))))) (q (q (q (q (q (q (q (q (w 0x66463640778146 0x267c27a8bcf11b2 0x26cc67088c10c6a 0x323c28b8083134e) (w 0x293c4bd84f50a36 0x2a44d980110ab2 0x34ca051c0771146 0x2be08283850992)) (q (w 0x1dbc50d8c6f0ec9 0x2bc46c895f02be 0x2a44d985590486 0x15ac46080771146) (w 0x2be00589a70146 0x56436c80c5108d 0x294443f849b0452 0x2dfc61a82fb0606))) (q (q (w 0x4141c2838f070e 0x259c4d585db039e 0x3cc56e40e58016 0x89c3b7800d0cb2) (w 0x156407288d912be 0x228c05489b30022 0x23042b3855b00ee 0x1de05780a30ad6)) (q (w 0x1ab466a82c51001 0x26a2051c65318ca 0x1dc00480a91ac6 0x3960088635015f) (w 0x358c4be800f1341 0x39607280a900ee 0x13d44728c910125 0x3ce35d86d10012)))) (q (q (q (w 0x32051c72d0145 0x220403081bd08e2 0x320acce53030a 0x294425f849b028e) (w 0x372434081bf0bd2 0x298c3eb8825124a 0x5643bd87810f06 0x50c46d81711a52)) (q (w 0x159c2ad86d10ab2 0x268425889af12d6 0x18d46b188a50426 0x358c168414386c6) (w 0x2bc07285030286 0x4600880a900ee 0x1cb45438cd312e1 0x234203bc0110d76))) (q (q (w 0x22644c681db0332 0x226a054c5a70726 0x1694057c33503b6 0x169c1c985230152) (w 0x18d4669898e8153 0x239435f80fd0152 0x2c0048ba501f6 0x39639c88fa8153)) (q (w 0x14744b885a50cc5 0x39425240a98152 0x25c427e87390e0a 0x2a41e041439a02) (w 0xe4c28040a98286 0x169c1c980ae8287 0x1dc054892e815f 0x314a03bc0110ab2))))) (q (q (q (q (w 0x7845fc40a9962e 0x9d41938d6f065a 0x26c6138507188e 0x13940de8219001a) (w 0x2a465841478016 0x5c469481468153 0xdb20a3c6d10012 0x17043e787d1004a)) (q (w 0xf440ed8cef060a 0x21dc0a388d10812 0x15cc2b083930152 0x263c4ac8991125e) (w 0xf0444c83b90012 0xd8c00880771ac6 0x2be6fb80ae82b3 0x3224442877310d1))) (q (q (w 0xe4c37080af04a6 0x1e7c2fe81ef0b4e 0x3426d82c70be6 0x169427e873901ca) (w 0x358c49785590a46 0xd8c0ac80770022 0x190c4b840778782 0x52057c92f01e6)) (q (w 0x3e465e8d15083e 0x239464886bf0856 0x1b4400484f501f6 0x169c15f8336802b) (w 0x136c3de85f313c2 0x3944b9800d1b86 0x148c2d284fd0e72 0x22cc44a8d750782)))) (q (q (q (w 0x2be00a80af12e2 0x22dc2bb8d63125d 0x394321892e81cb 0x3ee0ba8d8c81e7) (w 0xe4c2d287391172 0xeec079857702b3 0x156405783c101ca 0x1de1b180770022)) (q (w 0x2654057c16b12f5 0x1f42072c0770022 0x12641f784150c8e 0x197c43f81c10606) (w 0x196426d82c7070a 0x7ec42d83d114d2 0x180431f837111b2 0x12ba079c7331146))) (q (q (w 0x216c53483ad0576 0x2c399863f06e2 0x265407280f302c7 0x3ce03b85590022) (w 0x327a0ccc4e10789 0x1dc00889950ab2 0x2dfc24489a6837f 0x28c419d8665057a)) (q (w 0x1f3c3e889e114c6 0x23f467783050b4e 0x23640fd863107a2 0x228c0898967037e) (w 0x3942b985610726 0x39603b80f31366 0x3072079c22b0331 0x4da0dfc87f03fe)))))) (q (q (q (q (q (w 0x1ccc32f85f709b6 0x32414f83808383 0x341402680df0312 0x12cc0a1404d8136) (w 0x1341f482f9062a 0x26cc46c83e90136 0x136c37083d1037e 0x23642d385c7026e)) (q (w 0x7044d9839301e6 0x13ec636404d8456 0x17d426784db10b6 0x394026c22b009a) (w 0x1dc2ac8011132a 0x3260ed88d88137 0x42c1c885a70b92 0x3206fc8c11146))) (q (q (w 0x1ccc276863f06e2 0x26cc2bb80ae81cb 0x37c46080e5015f 0x1dc00889950136) (w 0x20c21740f38ab2 0x1ccc4bd88a91b3e 0x19640e085ed0b8e 0x267a041c0e5026e)) (q (w 0x28f412582531576 0x21fc1f4830304fe 0xedc041835f0232 0x236432c808b07a2) (w 0x4dc0f782330bda 0x70439985c70b92 0x23041c883e901ca 0x3cc04d85590107)))) (q (q (q (w 0x2bc0088077132a 0x1dc4ca809b1182 0x2fbc16740118022 0x324435f80151906) (w 0x445bc84f50ab2 0x250c2b4894e802b 0x446b1801506ba 0x1de1ce853c802b)) (q (w 0x145c6478bc90125 0x1b6436284f5142e 0x2ecc05f408b8016 0x1564045409387b6) (w 0x253204dc0150666 0x39600880af8626 0x216a049c0990125 0x1e8414382af034a))) (q (q (w 0xc4c36c8635134e 0x238418483ab133e 0xed42ac8b6500de 0x26c4bd856b1182) (w 0x4400a894d132a 0x1b54668406f8016 0x13d464c83270f4a 0x15c4460800f133e)) (q (w 0x26e2ac856912f6 0x3ce2e685cf0265 0xc9c20f847314d9 0x13d404d8bb301e6) (w 0x25ec2b888c101ca 0x265403789b30ad2 0x230442780150ab2 0x26cc2b4897b0ae2))))) (q (q (q (q (w 0x26e00a899500de 0x15a44bd85591931 0x3964d985711182 0x25ec0728b7d0c55) (w 0x26cc4ca86d90ad2 0x3002072c01500de 0x16b452a80f38346 0x32645be853517de)) (q (w 0x26c36c80e51926 0x13d42b888c10ab2 0x1bc4d9856912f6 0x560058015132a) (w 0x25ec2fe85770aa9 0x26cc2ac816b09c2 0x444a6873d03b2 0x26e1ae806f802a))) (q (q (w 0x3964a286351cc5 0x242d2809b128e 0x56008801500de 0x4600a80111519) (w 0x32f4299855310b5 0x26e39e80b480df 0x4600a83630021 0x562cc85870019)) (q (w 0x119c64983af0e7d 0x10fc1a640b589ea 0xebc040842708de 0x50e1e887368267) (w 0x207446e8a0b14ad 0x26cc2d382848313 0x23640b88bb70c56 0x253410986d9179e)))) (q (q (q (w 0x1d641de88448347 0x200c16d8041003a 0x344c1fb8747030a 0x1f443bd849f0506) (w 0x2bcc32485e50bd6 0x26ac00881a312f6 0x25341c8821312ce 0x29bc079401d8216)) (q (w 0x2df419385350246 0x13d409986d917de 0x106005801d1182 0x11dc5ee81d31451) (w 0x17942f58a7b0672 0x20943aa89250a22 0x1e0c5318a0b0fae 0x44c109877b0f02))) (q (q (w 0xef45ee8a2881e7 0x200c26180cf0fb2 0x62407685e50bd6 0x61403180670eea) (w 0x257c07080f30e8e 0x26ac0088523039e 0x26cc089821312ce 0x50c46c40cf923a)) (q (w 0x25ec08980cf0247 0x253410980110082 0x2654451801d1182 0x1dec3a340418626) (w 0x81c08986490196 0x282c58c88308197 0xe843d240cf94c6 0x337c007899f1766))))))) (q (q (q (q (q (q (w 0x50e31a866c8267 0x1b640458cbd0815 0x50a045c4f50282 0x29fc39183d50942) (w 0x20c42f386930642 0x298c4f088251bb2 0x443bd87790f06 0x50e2da800f133e)) (q (w 0x22c0a1876b02f9 0x81c020813311b2 0x267c451810b132a 0x26ca045c8c1001e) (w 0x267c129808b0fc6 0x265445188c1001e 0xf7c164408b8082 0x30ac1d783268267))) (q (q (w 0x13d436c884f17de 0x30ac1d78bca8287 0x18d44d386d517ea 0x68e007899f09ea) (w 0xebc2d68b5b064d 0x18ac65e806f1a4a 0x13d45f780b50db2 0x10fc265845480df)) (q (w 0x1bc5be83af084e 0x1be020808b0346 0x267c43f80cf0a85 0x32c1c282a50266) (w 0x44c4b38523039e 0x26cc5b2894d0022 0x1044518995148a 0x1202045c06f12f6)))) (q (q (q (w 0xf4c1ea87830736 0x178447f882515e6 0x22c46c82070b6a 0x26544b389ab0022) (w 0x1bc4bd80411146 0x22c1f4801c8117 0xb4a00ec8a3132a 0x10e2045c3df02e2)) (q (w 0x17ac53d84770b66 0x209428886f71826 0x1dec3c18a0b1396 0x2ef404940b58dc2) (w 0x139418d81ed01c6 0x6140a0887f00c2 0x86c08987471ca6 0x33c05a40938016))) (q (q (w 0x259c00880930ef6 0x24e11f839d0226 0x1bdc34b83f90fc1 0x282c4e5850b0a22) (w 0x1caa05ac11314c6 0xa34332830705b6 0x184125826504f2 0x32cc0f68e3104d6)) (q (w 0x356419685a71766 0x267c05a879d10ba 0x1b8445189ab0022 0x86c5de808b1366) (w 0x253418d8c110336 0xa32099c87f09ca 0x7b4135806105be 0xcb42d38bb31966))))) (q (q (q (q (w 0x33c3ce885d1ab2 0x30440cd813304a6 0x84443f84e50636 0x8fc1c6839d0126) (w 0x26ac008808b1366 0x25ec08989950082 0x7446088a300de 0x33c303408b929a)) (q (w 0x441da82a5133e 0x33c05a40938226 0x44c08a86e1103a 0x2d208ac23f073a) (w 0x2d60898a0b1622 0x236404981151365 0x104008894d0116 0x228c037897b132a))) (q (q (w 0x69a045c01d1182 0x2ec049c1bd16d6 0x4ce054887f0177 0x13a459f824b08d5) (w 0x298c505850b0d2e 0x21fa0d1c1130022 0xe143bd8e530126 0x44c48e89b30266)) (q (w 0x267c32981a28127 0x26cc0898093019e 0x2d32049c011123a 0x24c09140cf87a2) (w 0x74460808b0426 0x44037897b0226 0x7602089951146 0x10629b8d4f0019)))) (q (q (q (w 0xd4a037c00b055d 0x2c420408b8016 0x48e00584108127 0x3002099c00b1835) (w 0x2c4ab41a38016 0x6f600583dc834f 0x39a0dfc00b1c01 0x2c0d040e78016)) (q (w 0x7060058a528343 0x1c720bdc00b02f5 0x2c12e41c98016 0x7860058cba83ab) (w 0x3120ffc00b18dd 0x2c02140c58016 0x82e00583b08087 0x2fa10ac00b0afd))) (q (q (w 0x2c24940bf8016 0xf542e080aa8017 0x23404884310872 0x1dc24586ff032a) (w 0x272c3ca81b70372 0x1dec3bc83e114c6 0x1b841cf810b02fa 0x10443f814100d6)) (q (w 0xc2c1c18655046e 0x1cf44b389ab0022 0x1b6430281f109c2 0x160446c86410392) (w 0x25340ec89b3015e 0x17f2046c01d1146 0x11146888c850806 0x1bfc3258635134e)))))) (q (q (q (q (q (w 0x5ac39e80110dc2 0x26cc460839f09c2 0x1d6442b899f03b2 0x2344cf82531a82) (w 0x2bc0ec89b31182 0x236451801d129a 0x1cf404682310b2d 0x292046c01d129a)) (q (w 0xec22f861709c6 0xee040842904be 0x37c2a086b30e7d 0x23436c8b7d0082) (w 0x5ac09e803b003a 0x68c219403b803a 0x206399863f095e 0x172400182151a21))) (q (q (w 0xec04083190472 0xfa439984e10cbe 0xee00e816b011a 0x10545fc82911a3d) (w 0xa2c1e388d9063e 0x1b844f68d9506ea 0x81401d89b30722 0x740b5897b1182)) (q (w 0xee008808d1146 0x58a040c44508c1 0x29601d801d0b2a 0x33bc70e8c9f11b1) (w 0x2a9442b87d90392 0xec05289b30726 0x228c00e808d0022 0x7604683e90502)))) (q (q (q (w 0x2a3400e403b86be 0x20e6f18082811b 0x11c4718807f08d9 0x216c1af807f95ba) (w 0x57c11386d91a52 0x269c00e810511b2 0x265404688c10722 0x1dbc0ff8764814b)) (q (w 0x1b540af8d291436 0xd9c69940ab8486 0x2ac22286d502ca 0x29600e80a50157) (w 0x216c1bb809f15b9 0x8d45a4873d1712 0x37e4d380a5003a 0x740b285370105))) (q (q (w 0x10541454083814a 0x7400880891a3e 0x2940b5897b1182 0x267a044c0831366) (w 0x2246e18041013e 0x2a9442b87590db2 0xe440b280831366 0x7400880df129a)) (q (w 0x5ac4bd88c10232 0x1fa44b44083814a 0x13840418243107a 0x1622041c01d014a) (w 0x2264cf82030ca6 0x89c694807f10b5 0xec36c801d02ca 0x10fc22e409f934e))))) (q (q (q (q (w 0x315c0f140a58996 0x199c4f08a1504e2 0x331461a87cf0fae 0xf442da82010606) (w 0x314052884681bf 0xe1c06f887f010a 0x27c46c8105071e 0x259c00881650db2)) (q (w 0x744ca80831356 0xee04689a70076 0x20c01d809b1299 0x59429b408d803a) (w 0xec046804d1c3a 0x2ac01dc083003a 0x6cc4b4404d803a 0x111402682f3107a))) (q (q (w 0x7600e803b0486 0x398a01dc3910195 0x1cc40d1404d86d2 0xc540d04083865a) (w 0x25d448e89a8811b 0x136026801c8137 0x2dbc6418a6f0105 0x1f8c45785e3064e)) (q (w 0x180c4a2825317de 0x2400784f50d7e 0x148c0e8835d0da2 0x51c729886e8107) (w 0x44c30280b50ef6 0xe741ae8a45115e 0x300c29181d1047e 0x20c49f81151192)))) (q (q (q (w 0x244a38011009a 0x7429181d106ba 0x250c2d280e4809b 0xd740048947009a) (w 0x33c46d404d803a 0x84c4be84b1156a 0x20c48e83d88107 0x2aac13a8d228107)) (q (w 0x3e4009875d06fa 0x345fd8af10052 0x30ac0a188ed1a52 0x180c35f8d6302e2) (w 0x1b445f78009001e 0x1cc42ea401389ea 0x23b465e8c83065a 0x230c2f1841b064e))) (q (q (w 0x176c36888db179e 0xa627a8bef0d7e 0x4c0148c4b0161 0x358c004800f0c06) (w 0x394a014c5db0782 0x230c0a3888101e6 0x25ac4be84b10076 0x358c29180590782)) (q (w 0x2a7201dc1cf0052 0x21cc0a381f50512 0x215c3ec8c5307ee 0x24741c98aa50dc2) (w 0xa410983c10076 0xa66b180290106 0x4c46884091b29 0x358c497839302d6)))))))) (q (q (q (q (q (q (w 0x20e58d89708077 0xb1c0898dc302b1 0x33bc43488cd11a6 0x5d442b87d918a6) (w 0x1ce42d28393154a 0x1ce435082ed1a8a 0xec0418cd30b4a 0x1341e08029125e)) (q (w 0x746b180090022 0x176c00983c08053 0x358c4528c4b110a 0xc5a009c35d111e) (w 0xa2c0dc82510906 0x12ec441833b0916 0x1df4432814703ea 0x221400988950782))) (q (q (w 0x1d643ec889f1896 0x278424788570f26 0x1b841c986fb109a 0x2444e8d63114a) (w 0x3512009c35d111e 0x26f201dccd30d42 0x22141e88d951522 0x278400988990076)) (q (w 0x1b841c986fb109a 0x44014888f114a 0xd8c00e835d1ac6 0x5c0f54011803a) (w 0x25446c40138692 0x169c2d785bf132a 0x760c780f0802f 0x31cc1eb40298a0e)))) (q (q (q (w 0x27244f085b9137a 0x1a74290403b8b6e 0x20e094817e809b 0x256109839115ed) (w 0x604010848d080d 0x112c286877b100e 0x15cc27581130a92 0x27e2ec8b1b0ac2)) (q (w 0xf8a052c1a500dd 0xc6c099819d0972 0x3042055c21b07be 0x8446eb40b189ca) (w 0x2c6058887e816b 0x1192062c169015d 0x1fac24381b70a7e 0x18d41cf804b0372))) (q (q (w 0x1e4c2b4820706f6 0x1e0c7298a0b103a 0x1764401875900ee 0x1fec4e489b50226) (w 0x2dfa025c4eb05c6 0x1b846ab853b0532 0x12e40f385a70ba2 0x2ef46088e150336)) (q (w 0xc6c111804b1182 0x1dc245887f09ca 0x278440e88551ca6 0x282c53b87830eb2) (w 0x176417188030ff6 0x2bc062897b0226 0xf7c4d58967134e 0x262445185db129a))))) (q (q (q (q (w 0x34c4017404b8022 0x6746c18e15050e 0x82c20281330156 0x3c10d86d707be) (w 0x278401d852e818b 0xe341ce86971392 0x394c0ee85750ef2 0x8444e9806b04a6)) (q (w 0x1ba065c5af0dc2 0x1a2433786710316 0x7343b7819d04da 0x33e00784f3038e) (w 0x126c1c6839d0475 0x545df8965188a 0x32c07e80cf0ab2 0x86c30e89ab0422))) (q (q (w 0xffc007899f06b2 0x16bc31288c1018a 0x228c21189b30dc2 0x253402580111312) (w 0x1894460884f0162 0x108c4d986e10b5e 0x444c488a30096 0x844035814e802b)) (q (w 0x6746c1862d0282 0x4cc33e80ab10fe 0x3141ff80150636 0x189446086d707be) (w 0x108c4d986e10b5e 0xd6400889891146 0x1f7a00ac94d0096 0xe7424e847b0076)))) (q (q (q (w 0x2ccc3fd8049071a 0xcc4392823f141a 0xaac08984eb05c6 0x1b842d7801512f6) (w 0x12c30e84231366 0x228c00889891356 0x11462c8c8a802b 0x21b443f403b8e7a)) (q (w 0x192c3c18c850636 0x1cf414a837b1006 0x262427581d91366 0x2c32022c8a30022) (w 0x2c31a899f163a 0xbdc01740498e7a 0x2ac0a08e150302 0x21fc0ce819100d6))) (q (q (w 0x12418d813307f6 0x138402288c1059a 0x44c1ef873d06b2 0x262401d897b09d6) (w 0x2a024c8a30022 0x8f2005c73d110e 0x38541a4802f1c4e 0x4cc05583fb033a)) (q (w 0x1b5c02288c10016 0xec4bd8049134e 0x26544f984e106b2 0x25340e783df002a) (w 0x1c840a9897a802b 0x16c445181fd134e 0x444c4801511b2 0xb5407a402f815e)))))) (q (q (q (w 0x1de456f89e100ea 0x1a2433880a48077 0x38c42d809904da 0xc6c11681ed0936) (w 0x18443f846509ca 0xec0c183fd00ba 0x2304007899f13a6 0x6c43138c8712f6)) (q (w 0x187421189b30dc2 0x7f42d880af005e 0x5244a689ab12ce 0x444c4801511b2) (w 0x195c0de402f9146 0x2e39e800b0d1e 0x3c531872f133d 0x11464a897b0ef6))) (w 0x236445180111312 0x26540ec89b3002a 0x116057894d005e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8412152194057900466201),(1,139103322226908),(2,16979255381),(4,2040039),(5,69823915704954872135024797),(6,14631420108),(7,1876181),(8,1761333),(9,569519520464778475491795542057),(10,1116980128963362869),(11,1117009816113111127),(12,990909030104014900),(14,74961702841846459052318865),(17,693271812246240726328182636550),(18,567608602120696844904411353793161001803796),(19,7674638256168252850309),(20,614086269680406167817450299527),(21,117112150016204),(22,563003285909807135),(23,1116976276981678133),(24,1013430876330262687),(25,11208286248),(26,11806713413031996661785),(27,15504023604),(29,46691668905714714280698235456837648406),(32,1108009217821343894),(33,1040449725517136004),(34,1116976274766995485),(35,7674624745370176069774),(38,138003474981012),(39,9076734940752484122759),(41,1107994922492248199),(42,1035923583015182377),(43,435579043755362817560307727573784619073568),(44,876630),(45,8539907198078586317027548869140505),(47,62569216823395208158838919),(54,19948751844240868136501252),(55,12483674284),(56,1116972981668618280),(59,11363757328498583478292),(60,309515538777373061912037949457),(61,968371788164882567),(63,74961887241702958388650025),(64,127008694263941),(65,1393940871747516479138353448536959618516172820),(67,136348636086288),(68,9335169514413761994852),(69,103915527053364),(70,8191151593282797224081),(71,255041944848937734465030078468),(73,1139534415078260870),(74,240188780588150949056281255958),(75,8301741978034516303912),(77,623991300856338407472222347289),(78,96725429056282854917644313),(79,2190762710709064513080842594230294),(81,76473745600619275146928169),(84,2398346968101550194705),(86,30226281810701563914665988),(87,16643522600),(88,9150377781516066504720),(89,29319919505397767626555414),(90,10330613544186575724551),(91,62870636662084321626095751),(92,4422080338314117699579800034803847),(93,9335169512212792582289),(95,549702807765541161659186462852),(97,1860113650837889111),(99,8449410521610939695156),(100,614066015523704047024447102996),(102,11806281034482084618249),(104,37782658519626953905217568),(106,114362498097287),(107,108311694327940),(108,1540284404982276118),(109,515044717463179285298995593348),(110,529896369865665727575628357657),(112,9150566932700415197200),(115,139105067131052),(116,3136266277243238670357),(118,12544200348019135275027),(119,76473634987712128990503090),(123,9002857882567748780084),(125,5192853969335164447681216659136532),(127,2157984204184902108055627590249609728241708569649328832518),(130,436884902009806879),(132,17614238568164833406926900441416704025),(134,37783433323410446352719904),(139,1139547060267827360),(142,86321663090740),(144,86321663205428),(145,116008275722372),(146,117107988783156),(151,76473007492139706985095220),(152,117107988668468),(154,117108525670452),(155,1117016417613045964),(156,136904298913844),(157,954848893111279751),(159,16443416628),(166,136349710696585),(168,15237573611468668723282),(170,1116980129031184516),(171,136349710737540),(173,10330568516987066195975),(176,4612077867332654063641),(182,1040435979473903751),(183,4058720597063177322528),(185,426024),(186,11401240882760557010997),(188,32154218092820564943392167222132992806042644660230),(189,1153060607593136180),(195,4612077867333123825693),(196,58654051508644327711426057246689386502),(199,1117016417612955807),(201,876608),(204,1013430876867133599),(207,9224385467181551575197),(208,8191129075284660371601),(209,119861197504711),(211,76473561164703735578198173),(212,4612077878328575647769),(213,16980582613),(214,633900261816956547207403921565),(216,32040113279997874037760032),(218,703179262270467858807965040660),(223,12819202207),(224,76472675441731484377055377),(225,13023964316573926596628),(228,15101255887),(229,1724914394565255200),(233,2150158271677774314969489882955825),(234,68009715021525870290542728),(236,16980385985),(237,28412155107918484628250644),(239,4362502177),(240,8191322737215597158545),(244,549708248595942827329437540497),(251,16711983329),(253,1116979579207557153),(258,1116978479695929377),(271,716156463458975889),(279,8301827553025110147208),(287,4612122914324513988633),(288,63144820685877512273553139284926767129),(290,309514329740872973494287368224),(291,66497856775238581174181940),(292,9335083923479846879284),(295,1098998719897116820),(299,76473819464161714809528470),(300,10773348927599370608644),(304,125905692565556),(305,125905155432500),(306,774709854475821097),(307,1026915284114505769),(308,126038965866614135877804085),(310,138554371768461),(311,435607954788752551007933974169184330989574),(312,210013231210558),(313,4501501001627026997318),(314,1035923583015108649),(315,15503515688),(317,940944446718709452740103675948),(318,119860929085644),(320,1116998270905131049),(321,56497869158019043824793587025449263124),(323,135255434215631),(325,37782326446710080351412253),(327,1139527817807241369),(329,841870561786871402707760619572),(333,382494994515688989014953727337641728540692),(336,16710951013),(337,4612122919274396745760),(339,436896998315573313),(340,16443547700),(342,945843343459516563),(345,1253428),(346,93092785694959711948185629),(352,1445708812538994720),(353,140752924811429),(357,10330469431197724491796),(363,9335174031760036429988),(368,136905708282069),(370,37782510954681564624494617),(371,1035953268821663768),(373,1466420),(374,77380550650302690517221580),(378,125909249400884),(391,62870525909568882736169000),(392,8458074319959292453412463599534124),(396,11879456808),(398,8052730660229118212312928069328921),(401,623996739030503491674978033684),(402,436896998315261972),(403,9798992004),(404,529902414494705247877689942041),(405,1000352270420319868178512683025),(407,18135842833758628912242693),(414,12684927028),(415,9298023808194401632309),(416,139100905775156),(417,1099002018432000147),(418,4564091869069114695291177919750169),(424,1581108),(426,1139527817807241268),(427,968361341596360756),(431,1253416),(432,1139547610291929276),(434,134698496589876),(437,14362550358),(441,32038858743756181790359570),(444,136349240819719),(447,127008761372807),(452,36875705778900111823470621),(465,1585320401255530525),(466,123709957873817),(473,1153060607593127988),(479,125909249073204),(480,2039848),(481,139102516387973),(484,14094897806459651350560),(486,8449315932274064138292),(497,609128765907920195582329798800),(499,136903559790678),(502,12986944728738264948768),(512,8449622213886458642565),(515,32040223973969267557703684),(518,1878068120661958733),(519,119687567279476765375348767),(521,1135024212408066089),(523,1035953273653952553),(529,1139537709519003701),(530,983027757818548724374880436228),(534,7674683292164526555269),(536,4021840609816753848364),(540,32946918338680239438708780),(542,120960574447668),(544,66497856775239681491230772),(548,117111746961561),(549,15385147566805177770004),(550,139104865665236),(551,129661205300309603727384597),(552,14094753692918695297071),(557,436896998315434013),(561,123314344738325600836091970),(562,15053020595190753755202),(564,7859159749997756579892),(565,74962108710752326002180255),(568,15369609352),(572,2515281262251981731508037960089628),(574,15033171992),(575,1031437027898433672),(578,4021840619162602684460),(581,1387177408666705940),(583,1720443784045010991),(584,12618036870511105089543),(586,1711506409751666741),(593,28412155116929533650141204),(598,8117553797861739757620),(606,990909030103818292),(610,2398355975300804952081),(618,4501397412237050896409),(631,15385134050510213914643),(639,4612172442924828983328),(642,4612100396326712680468),(644,15238595925285077114912),(658,71335072956955161271705745),(674,138552828133500),(680,2039860),(689,139104933036245),(701,14020088513049668362285),(702,2515281262251981731506388558430236),(708,9335151509363181977757),(709,8032705744873831707122461506551840),(718,1139536613564719249),(720,42041906573284951457934968668837871772),(745,14021056788617746849869),(748,8322211925),(764,3468379716618840866835),(772,3468379716619109343251),(773,122406949352292283289100309),(774,3468280653922062196768),(779,129757741613220),(781,139103322153165),(783,14094852760018017280087),(788,3209972179399069605907),(802,309518561313305554164122075180),(807,106390084249001693230407705),(808,1639370194458083372),(826,131407076245678),(829,136903559659560),(832,1441187618040913952),(835,122113314174702018944639008),(844,1927607717301207090),(850,711647910324084761),(886,51177428023221085793878941840464576518),(888,131407076188334),(894,15790975927630359339028),(901,8301967182756440096913),(904,139103321694361),(912,28412966877247718599942169),(914,28413151353713248545480726),(916,9003002017000365596820),(929,67102393472023290916814995),(933,1751958533056086060),(934,1823994134176776196),(935,1842008532686258180),(936,11806479192864413949969),(938,96725429056282854917668884),(939,4612100396326377136148),(940,3547445),(950,3481873),(951,16644784337),(952,274849892430330135542183084076),(954,25994340227052891329839108),(958,11806353092076122742801),(960,3514649),(961,3547417),(964,3318043),(966,139103590686896),(968,3514653),(969,3547421),(970,3383583),(971,3547423),(972,3252517),(975,9445746390018416697501),(980,14352044320389790793794),(981,1878069769794920477),(984,1842030525603495980),(988,14942340130748496445506),(989,124826092304153396034289690),(992,1787965337157812228),(1004,3547457),(1005,139102516387987),(1006,3579082729298287919126),(1009,4612122896730717134873),(1014,14610298737421724516418),(1019,127004264505479),(1023,29319845686869884097708052),(1039,15385147558008749203476),(1043,3416421),(1044,123709353992340),(1050,3449113),(1053,3579060207449779937300),(1054,127008693756039),(1055,1139536064413335652),(1060,51178016225478991900676069276831260692),(1063,117108659953811),(1069,136354073264332),(1104,11806353092076257017881),(1110,123708816695429),(1112,725166955677581328),(1119,1720442133703827487),(1151,3579091735398031007769),(1155,11363685274753373151252),(1166,4612122914324849532953),(1169,3925099952609621029030692009547774545323360284),(1171,262474421489161483201370275844),(1178,29319919527907518755242016),(1193,3579051193653321211926),(1202,4612122919274463871008),(1206,436899197338763296),(1225,7748182557097831983063236356816940),(1234,1720442134777831503),(1243,626473226892776360596723966005),(1246,210015110283326),(1247,1540282755446382614),(1250,28412966809682178847457288),(1252,3383639),(1253,3416445),(1256,4612172460519766794272),(1257,37783433323428041827393568),(1260,123709353599109),(1261,232759023736076107084845989908),(1264,3383679),(1265,1010196854899879905402200621122),(1270,4612100385331395133472),(1275,115456917238169915588354092),(1279,2072825),(1280,140754200477909),(1285,3416405),(1286,29319919527918515348176916),(1290,3514721),(1292,250093206785087918140614320157),(1294,210015110414430),(1303,1099002018432434381),(1308,4612077867331848757265),(1309,4501500985682430394400),(1314,68725181423645),(1315,188022595969046),(1319,16980549716),(1320,262470492037476332793191841836),(1329,3416373),(1330,1153060607593439420),(1333,25692699239116721896062996),(1339,3514709),(1340,68010268698597895616839708),(1341,1585320401255964704),(1342,139104194699489),(1348,4612077867333123825689),(1350,16644251712),(1354,1860038328989499414),(1357,4612068869480053448724),(1358,37783433282875301464145940),(1361,139104933036257),(1362,208915598639164),(1368,136903425425432),(1369,1715907196182986784),(1375,1445724208050700348),(1378,250083535267882063511752671273),(1381,3449175),(1385,1711498158918287452),(1386,37783433305411993916112928),(1387,37783433305410893599178784),(1390,136354743509033),(1391,1265564827444174880),(1393,4501442454832206561312),(1395,4612122915425703395350),(1396,3514711),(1399,29319919527907518889558048),(1400,14295867528),(1404,140754200477925),(1405,4612235510912603635741),(1409,1445724208050831420),(1418,136903559659584),(1421,4612100396326712680473),(1430,2398355975300804935697),(1432,1783483730447679532),(1433,37783433354950489835978772),(1440,71333560125763489279221905),(1447,1265558230038773780),(1451,118854636663162253121731854344),(1455,6936846558568276579038940627583052),(1457,27808430166941764950343700),(1463,14430027923),(1465,8052809885368284702762095335383058),(1467,15089733919008555704326),(1471,33551491928950896100589612),(1472,114859759342613973703311405),(1473,14094852760017815953495),(1481,1008893737839919200),(1487,4612077876679308206105),(1488,134155788370125),(1492,3468379728164182761491),(1493,1720443782971269151),(1494,983009019136208714960300400665),(1496,15053034108739421585474),(1497,1117015317564457119),(1502,7674638256169058181253),(1503,4612122918174616682528),(1511,436884901539864605),(1513,32039854998555396720312336),(1515,10330559509787811454981),(1516,12618036868861837647879),(1517,37783433354935644885319712),(1519,1540282755445891091),(1520,1013431976714281105),(1521,25636462686),(1524,389329884951174371177438968872876080545810),(1526,1441220604597854240),(1532,968378385436033183),(1537,1026926275069476905),(1539,76471568700152851159310493),(1540,14905446628855839596585),(1544,74961075454362628134158481),(1546,12987070831177568362525),(1548,208919893876828),(1550,4501428928088392564768),(1552,29319919473846178935898120),(1554,19647332235236435579535368),(1560,13960265861),(1562,495449289687171103),(1564,31133308234798268361678855),(1573,563003284097769503),(1574,11806208974138261053457),(1577,11806208974137992618001),(1589,29319919527919614859411478),(1593,210015110283311),(1594,1121520017038639249),(1602,140753327890608),(1605,1117016417478811854),(1612,120960574529669),(1621,1013431975707672733),(1623,9335178530960543547549),(1628,1265563178176782358),(1631,28412966877236173258014740),(1633,14942245541958624911366),(1639,125351238328361),(1642,139103590695076),(1644,123709353894045),(1651,4612235510914549817373),(1653,123709487833223),(1654,67102393593621030745907342),(1662,14020088513049064382509),(1676,20771337599841348607198328976205774877),(1677,131407076245681),(1679,15101100168),(1690,262472003526792244406432153644),(1696,11363757328497979400217),(1697,4612181467719021535264),(1701,1153045213960446097),(1702,1022438075987951764),(1707,1720443784515035223),(1712,1585320401457225760),(1714,1157562007659970644),(1715,1116979029519540358),(1717,8276094660117651752209828521984032),(1719,14899929235),(1724,8302034749398522790045),(1725,123708212715665),(1730,1540278906819698713),(1742,136904298954912),(1744,1441187618107940889),(1746,15089828501747556081668),(1748,1819512527936544812),(1755,17613609744135223638407868587557593094),(1756,14094852772111974023247),(1798,10330568530181138620436),(1802,136350113390724),(1803,1116978479696093205),(1806,1117016417478754461),(1814,1927609368179474524),(1816,15369609380),(1827,2535563671855448907461402672087084),(1830,33248928320056223494045713),(1833,10330613552982870097937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676425 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x218403b848b1325 0x15844068ae90eb2 0x16fc3928d850ae6 0x44c27581490dc2) (w 0x1144608cd912f6 0x26244b389a7015e 0x5446c88a30022 0xbc4ca81d91366)) (q (w 0xe7c4ed4045929a 0x1260a4810b03e2 0x2c030826d045d 0x1e0c18d8181190a) (w 0x26fc0fc880d10fe 0x33644bd81130e42 0x1142df80491182 0x5446c814909c2))) (q (q (w 0x1cf445180111312 0xbc4ca81d91366 0x84c041400b929a 0x114404e8d18802b) (w 0xe4c2db85bd154a 0x1f5c3bc89e11396 0x298c085848b0f02 0x1e440dc402f8ef6)) (q (w 0x16f43f685790dfa 0x1ec2022c3930b6e 0x2fb41fb8bb10572 0x1f5c55286f9091e) (w 0x1de43c089cb13c2 0x1212024c6e10ef6 0x112c3eb87550dda 0x1dec3c08a63103e)))) (q (q (q (w 0x25a025c393030a 0x1760b38e1500e2 0xa038c5c50341 0x112001c44d0b1a) (w 0x36943e084650122 0x6142de85b700ce 0x5140a5810b005e 0x36c05e8c8a808b)) (q (w 0x11443f8225003a 0x25ec68f8af1084e 0x16fc46c8a450596 0xbc0c2806109c2) (w 0x16bc4ca80031366 0x42c4b389ab0b4e 0x228c00582051182 0x1132017c0111312))) (q (q (w 0x5e4c489b3002e 0x30943bd80251b51 0xa6a012c113030a 0x8453540458726) (w 0x1140bf8da5003e 0x13ac0898393004a 0x2c6c2b984650f72 0x35e41a2897a803f)) (q (w 0x169c2df88d9043a 0x5c2d7899509c2 0x228c0088989005e 0x15b403c40178016) (w 0x860318b7708ca 0x358428483a300ad 0x298c50a87d10bd2 0xf2c37687bd0f86))))) (q (q (q (q (w 0x961c884a3079e 0x259c226800f133e 0x52c08582051356 0x2c4608017012a) (w 0xbe45180111312 0x26cc2b881c31829 0x2c1c88017005e 0xbe45188c10216)) (q (w 0xc30d818f0191 0xe4400b8011089a 0x228c460810b0016 0x2872022c02f132a) (w 0x27843e888570482 0x1bb43de8a630eb2 0x29144bd800f133e 0x259c37084a3079e))) (q (q (w 0xbc4ca84e11356 0x276c0a580451366 0xe4400b82050216 0x444c4800b1182) (w 0x14ec070402f9146 0x142413780cd0afa 0x6142f48d610bca 0x298c3c08a150fa2)) (q (w 0xf3c37687bd0f86 0x414251814b11b2 0x6bc4d5896713b6 0x3c4cf85d9005e) (w 0x2c10985f9089a 0x444c489b31146 0x2e0c2be4045802e 0x27244f088250bca)))) (q (q (q (w 0x130426187790f06 0x84c2ec8c21030a 0x11e44e48a4680af 0x38343ee877915be) (w 0x17640a4883b07a2 0xc6460840758426 0x15c25f887f00ef 0x213c10980171842)) (q (w 0x26ac0d7807511b2 0x269c226802f12ce 0x444c489b30846 0x38202bc8a30016) (w 0x15f429d82711b6e 0x20942488d610bca 0x1e0c56f89c913c2 0x6bc4d589670ef2))) (q (q (w 0x393203cc2130bb2 0x1d345988da90cd2 0x1da041c0670f82 0x20c43f807789ca) (w 0x15c03c817f0296 0xe3c00b82130bf2 0x23644278045070e 0x259c4d581af00ea)) (q (w 0x108c4d3844d005e 0x2c00889891366 0x267c4d386351146 0x26cc211844d001e) (w 0x5f2022c0111312 0x21743c184ef0106 0x1c6c36f88bf10c6 0x76c1c2838f070e)))))) (q (q (q (q (q (w 0x1a9446c803d0292 0x352c0d6832710fe 0x1ccc30d89d90686 0x17fc022899509c2) (w 0x166c4d3800f133e 0x1764211844d149e 0x26244d589671366 0x5c451800b0022)) (q (w 0x15ec3b84045805e 0x285442b8a1d0a12 0x1ef43e1875913c2 0xf3c1e589d30dda) (w 0x26ac4b382e50dc2 0x84c4ed814b0546 0x444c48393002e 0x24744bd800f133e))) (q (q (w 0x15e45180450016 0x1f4427f8a63120d 0x1d34598832b0602 0x19e1c980670f82) (w 0x1384070830f00e1 0x19c140807190fe 0x5040a5804b00c2 0x26ac4b389db0bf2)) (q (w 0xc8c008898907d2 0x15c4ca802f0de6 0x228c25183cb079e 0x2c00b80450726) (w 0x21c02e80708097 0x1954292405d90fe 0x83c140805c80cf 0x5c19188a30096)))) (q (q (q (w 0x15c4ca80450de6 0x11600583e9005e 0x20945bb80d91ad5 0x1e0c56f843b1392) (w 0x12e0c189c50ef2 0x2cc40687d90199 0x116427484350a52 0x17a02bc0610a3e)) (q (w 0x93c42d405d8886 0x35c70a803300ba 0xce427841f084e 0x13dc3b7805701c1) (w 0x12c03080330a3e 0x3f400b89ab12ce 0x25ec2cd8a4f0426 0x269c01780450226))) (q (q (w 0x2c00889890846 0x31346d440579146 0x187c0bc405d87e6 0xb044e489e1142a) (w 0x52c08087cf0fae 0x17417c80b080bf 0x52c3a6805f07ee 0x5c4d5896700ae)) (q (w 0x213c1098101021e 0x262421189a7005e 0x44c4bd800b0022 0x20a02bc8a3008a) (w 0x13dc070806380c6 0x259c03080330a3e 0x21fa019c59b1356 0xb6445081c105fa))))) (q (q (q (q (w 0x1f043a68b311b52 0xcc025814b00be 0x259c02b838f070e 0x43c07e80171356) (w 0x166c52782130202 0xbc022811312f6 0x444c48423134e 0x75a019c8a30016)) (q (w 0x2f6401f880d0f2e 0xe3c1c3806300da 0x5241e881050096 0x269c31a803311b2) (w 0x5c4d589670846 0x3c4cf8101021e 0x2624022811312f6 0x2c45182130022))) (q (q (w 0x1d343e7832a8067 0xec13b80b50186 0x84c4d58967134e 0x2cc26080208077) (w 0x259c01d89270096 0xa8c080810f1356 0x262437089d30726 0x5c00582130022)) (q (w 0x44c4bd800f133e 0xcc4d988a3008a 0x1194160832a8043 0x840a58da50e9a) (w 0x26ac4b3807710fe 0x274c1518101021e 0x267c00b82130dc2 0x2a2446c884f001e)))) (q (q (q (w 0xcc4d9802f0726 0x25ec00889890016 0x8645180450226 0x29443a68adf02b5) (w 0xf2c010810d1b52 0xb9415189d3079e 0xcc4d983930dc2 0x2c4d589670426)) (q (w 0x267c080810f002e 0x114089897b001e 0x8600889891146 0x1e5437386e917d1) (w 0x5241e887cf183a 0x21fc1c2878500ba 0x1c6c3e0874d11b2 0x1ccc01e818f1a96))) (q (q (w 0x259c52780930006 0x20a40d789891356 0xce4bd858f009a 0xee10e818f1af1) (w 0x7ec01981611365 0x1384414803b11b2 0x444c48021132a 0x3f401780170016)) (q (w 0x44c4bd8101021e 0x2a34005c8a3008a 0x861af800a802f 0x157c4e4863516bd) (w 0x1f3c16086970ade 0xc0c3be8a19126a 0xbe1c8820d0b5e 0x47c09683790049))))))) (q (q (q (q (q (q (w 0xbc43f821f01fa 0x116c4bd800f133e 0x16bc4d58967041a 0x5c01080111312) (w 0x632012c00b02ba 0x25ec427812b029a 0x1412017c21702ba 0xe4c2b48ae701d2)) (q (w 0x230401785d9054e 0x444c481cf004a 0x352012c0170016 0x29944db84430cfe) (w 0x1124357802b0246 0x166c14787db0786 0x26cc460838512f6 0x312c5e781050362))) (q (q (w 0x259c01288d90402 0x2c00889891356 0x94c1884017802e 0x91440e82db05fe) (w 0x15a41f68aef126a 0xa2a012c5d90726 0x3040f2402f8aee 0x1132019cd670376)) (q (w 0xad44cf403b8b1a 0x49c0aa8032807f 0x11651c8a8c8067 0x2afc3a8404b9366) (w 0xe942fa894d0ab2 0xfc414405789c2 0x298c3d5897b001e 0xc0c10483f70fa2)))) (q (q (q (w 0x15c0c7835b129a 0x45c4d9839f0dc2 0x2c01080110442 0x230443f8017132a) (w 0xf443068ac4807f 0x25344cf83910606 0x8422681d9001e 0x26242df8017132a)) (q (w 0xfc46c81f30022 0x2364025887f1182 0x26240058021007e 0x1d0a01fc87f0022) (w 0x6341f8814d078e 0xcc42b815d0fb2 0x38741818393154a 0xe9453c894d0ab2))) (q (q (w 0x8ac0d784e10042 0x5c4ca87111366 0x269a019c1cf0016 0x846b3883d00fe) (w 0xfc43f8033031e 0x12e0058017132a 0x1aa405083e3067d 0x66c15681c5038e)) (q (w 0x1cf4025818d029a 0x22b42c9879f02aa 0x21fc019818f0b96 0xfc388822b09c2) (w 0xce0058017132a 0x26cc019804511b1 0x2c43f803f0e22 0x262400b89950042))))) (q (q (q (q (w 0x10546bd40338022 0x754645897b005e 0x25340c388d902ba 0x45c4d9839f06b6) (w 0x21400889891182 0x5c4ca80330466 0x2bc44bd402f8016 0x267c1298a9d0aee)) (q (w 0x3f4017801d08e2 0x61c46c815d031a 0x23041cf835b129a 0x21427180211312) (w 0x8cc08b89b30dc2 0x2c00b89950066 0xa46b3402f8022 0x5740ea818d1c3a))) (q (q (w 0xcc119808509c6 0xbc0058017132a 0x3f44248d668053 0xbec5de8157031a) (w 0x272c1f88b8105f2 0x218c42e87d90eb2 0x25341c98bab07a2 0xbc01488d906b6)) (q (w 0x8cc08b89b30dc2 0x259c01984e3010a 0x8400889891356 0x2e00b89950016) (w 0x2a00bc251065d 0xdac44b40218782 0x2c0088b148053 0xce4ff898a805f)))) (q (q (q (w 0x25fa01fc9230bc9 0x26c4c740458652 0x14a404785268097 0x2c008867a80af) (w 0x25bc007898080bb 0x244c186350022 0x17e008800b00ba 0x1b4c57c80fb1301)) (q (w 0xbc1c980450e72 0x17c281811300ba 0xbe00580110066 0x21841fb89a503a5) (w 0x14b44068ae90fb2 0x43c08089270166 0x15b415186e1002a 0xb941e58393177e))) (q (q (w 0xb0434340158b5e 0xc9a019c4650e9a 0x36a464c874d007a 0x43445d884f0ab2) (w 0x18a400b8245183a 0x84c2d787e311aa 0xe4c370898f1512 0x26644d4873904a6)) (q (w 0x251c00785631402 0x244b089a306ba 0xbc00586d30042 0x11631a8020807b) (w 0xd7401e800f128a 0x6ac005405d8016 0x15b46d2803280bf 0xa8c00b81450296)))))) (q (q (q (q (q (w 0x84c1c98015177e 0x17c20940158b5e 0xbc01e8021002a 0x3c667403380ba) (w 0x21744e5849480bb 0x1740198be30ac6 0xbc36980210b5e 0xce005835d007a)) (q (w 0x18d400782e11319 0x1b4c010803d0066 0x1d2c3fa40338016 0x11ec263838d073a) (w 0x8443348667047e 0x3743708b33141a 0x13ac08981b10ad2 0x251c49d893f0bb2))) (q (q (w 0xcc00480110326 0x2c1ae802f0b5e 0x24d42ac80a2807b 0x25f46d48c090562) (w 0x25d44bb8951002a 0x94019800b0012 0xbc01085af0426 0x3fa02ec03d0796)) (q (w 0x298c50a86930dce 0x1f5c1608c1d152a 0x1a1c02e87cf0fa2 0x25444bb80170e9a) (w 0x944ba8c391752 0x84c019800b0012 0xbc01085af007a 0x10a41618264802f)))) (q (q (q (w 0x5c1c2836105ae 0x544be86bb1aca 0x244ba897712a2 0x16bc10980250066) (w 0x2c017803d0042 0x5c31a883e802f 0x25dc4a8801512fa 0xf4109802512ea)) (q (w 0x2c00480110b5e 0x56019802f0042 0x250c39c8af91805 0x84004835d128e) (w 0x5e00a800b0da6 0x3504466879f1165 0x94c1c981751512 0x2a8c17689730a8a))) (q (q (w 0x25c4270873915f2 0x8401780090022 0x54019800b0da6 0x87463a4025802e) (w 0x22ec46a887b007b 0xcc00580090096 0x13ac26a8a9b000a 0x1d5c2ac80a90dc2)) (q (w 0x176408980170726 0x16010802f004a 0x16f4333843704e5 0xac442b827a8067) (w 0x2e4c19d81a10eb2 0x12e1c9801b04a2 0x29ac04f824d0ca1 0x119427584071b4a))))) (q (q (q (q (w 0x15842b987a9105e 0x176408983930eae 0x169c0a887bc80bb 0x174128804b0676) (w 0x2a6c46888b710ee 0x20bc31a80a909aa 0x1b8401985730f52 0xe4c3ab856109d6)) (q (w 0x7bc6ce85d90226 0x156400a800b003e 0x44c1c987570ac2 0x5c00280330042) (w 0x9427585d90dc2 0xf443e4005805e 0x7e4c888d7117a 0x232c43888b118e9))) (q (q (w 0x156400f800512b2 0x2a6c26a80a90eae 0x13ac00a80210016 0x176437083930226) (w 0x1600b802f004a 0x227431a800f1135 0xd8c00580050012 0x2ac200ac0210016)) (q (w 0x5600a800b000a 0x201c083811b00ad 0x4142d782690a0a 0x2444e84eb0ad2) (w 0x542ec889b0726 0xd7444780110052 0x2a008c0050016 0x4423e401583ee)))) (q (q (q (w 0x114002889b002a 0x140058009113a 0x141b1800a800b 0x2e1bf8326800b) (w 0x278a008c1bf17f1 0x2f7c0cb40158ada 0x16a427886e30f76 0x67c00640179392)) (q (w 0x20a4018804d0056 0x5143e0401f8b1e 0x7e10e801e8043 0x10c2012c1c91a35) (w 0xd04657402988ea 0x1adc234402b800a 0x1409a834106aa 0x166c026802a805f))) (q (q (w 0x10e2018c005026a 0x14159403388f6 0x1160028172807b 0x62025c00506a1) (w 0xca00cc0050b1e 0xf242f285eb0b56 0x272c56982928067 0x1bda026c0051416)) (q (w 0x1acc23540338066 0x38b202bc65319aa 0xa0c5e98a7708f6 0x195c5a0405d9ca6) (w 0xf3c1b9869880bf 0x40c22783970c46 0x2efc15389651a86 0x84c37085af064a)))))))) (q (q (q (q (q (q (q (w 0xf32031c00509d6 0x1f4193406d800a 0x1407b407180e6 0x1d6002813480e7) (w 0x4c203bc0050249 0x1409f4079800a 0x1fe00282a880fb 0x962041c00505d5)) (q (w 0x141304085800a 0x23e0028262810f 0xd02048c0050679 0x140454095800a) (w 0x25e00285508117 0xd9204cc00506ad 0x14000409b800a 0x27600283b28003))) (q (q (w 0x5ea04fc005077d 0x1421e40a1800a 0x29600284ac8147 0x922054c00505e9) (w 0x1401b40ab800a 0x2be00284bc806f 0x472058c0050241 0x1412340b5800a)) (q (w 0x30e00281388183 0x77a062c0050881 0x1423440c9800a 0x336002812e8197) (w 0x132002c005018d 0x13637089cb1832 0xc9c2c181a31861 0x138467581991956)))) (q (q (q (w 0x31e10e80990b92 0xc9a067c3e71311 0x89400940d5818a 0x366007897a81af) (w 0x19cc0d340db812e 0x3340b7800d0ab2 0x1a2443f86650b3a 0x11403f82f90606)) (q (w 0x16d41e886530192 0x181404a80890ede 0x28545d6858a8113 0x1f4c3eb8667106a) (w 0x25b42da8da1186a 0x23fc46040cd87a2 0xf442da80cd0112 0x148c02c80c9008a))) (q (q (w 0xdc4d3896701b6 0x11bc05580b88113 0x19d409d805108fe 0x1a2417882750de2) (w 0xc0c43f84e50176 0xdc041800f05f2 0x1ba028c653008a 0x264193807b180e)) (q (w 0x1e4c0da406f8106 0x17ac40185b317a6 0x3b40758a7b0bca 0x15ac02c87750312) (w 0x2d8c05687fe80f7 0x194034807b12a6 0x15ac022860500d6 0x3bc12b85a080f7))))) (q (q (q (q (w 0x116423f86111766 0x1bc329800f00fe 0x5c436c80830122 0x15c043808f037e) (w 0xbc4344409989ca 0x2642238275061a 0x184035887f09ca 0x443298045006e)) (q (w 0x2d5c0418057010e 0x144048806f1c2e 0x23c00881bf04d6 0x236402b824b010e) (w 0x32402280830112 0x36c01e88a3132a 0x35bc19340119366 0x5c42e48ceb0802))) (q (q (w 0x29f4012878c80a3 0x4600889b3006e 0x21fc0f0808700bd 0x9602282f90606) (w 0x285432785d316fd 0x1f443eb8a0b1396 0xe2c01283f51476 0x23042d38385072e)) (q (w 0x2bec571896d13da 0x236437089670192 0x15a401e88a3005a 0xdc4d380db0022) (w 0x86470b4025932a 0x1242d5805d0026 0x2b5456b85a70b66 0x32418183eb10fe)))) (q (q (q (w 0x1b844b3852300b2 0x941e38bf9008a 0x228c01688d90106 0x36c0088569007a) (w 0x1264ca8037134e 0x272c4f08a150065 0x1b843ce879b0f46 0xe5c5598cfc8067)) (q (w 0x2f84033813680af 0x15642bb88c100bb 0x387402e405f89c2 0x17c4f683991182) (w 0x138406d80110192 0x14446c405d8392 0xdc06b405187a2 0x1dec5eb405f808a))) (q (q (w 0x18141258085009a 0x2302026c0450192 0x330c009807b0432 0xa34035806510fe) (w 0x2cc40198799009a 0x16406486051b52 0xf445189670a46 0xf2c1e78049008a)) (q (w 0xb446c8bf904d6 0x36c00889950ad2 0x20c01283c7006e 0x2ecc01489d08027) (w 0x236402b80130b4e 0x15a401683cf0796 0x18144ca80250092 0x4437080db0192)))))) (q (q (q (q (q (w 0x172402f8bf88027 0x1741e383d111b2 0x103a012c0130106 0x236423a89bd175a) (w 0x31c02089e1106a 0x5043e787d30cce 0x13141fa8a3b1c2e 0x16436c80c9165a)) (q (w 0x1b844b380db0a46 0x269c01e88a30022 0x21fc1818013006e 0x7240288045004a) (w 0x1470b40118026 0x1ca009c08301fa 0x42012c08f016a 0x11342a24011812e))) (q (q (w 0x228a014c011001e 0xce04b802d807a 0x6a4008c0111311 0xcc007802912f6) (w 0x25c008400f812e 0xa654d88c08023 0x26ac4ca856900c5 0x17640168037134e)) (q (w 0x2fa019c01101b2 0x385c0144041843a 0x2a40c780be8053 0xd1c1a5809f1742) (w 0x12610e807f0d4e 0x10842c9804f01a9 0x92026c21d0106 0x3042012c08300fe)))) (q (q (q (w 0x2cb4058887f062a 0xf1c0df8013000a 0x23640bb80450106 0x63c0f54005801e) (w 0x2440458e3105de 0x192c5818c528027 0x9430b887f070a 0x23c21480b500da)) (q (w 0x7ac14f8054809f 0x94026818f0082 0xd3c10e8045006e 0x20c1a780130106) (w 0x4e02484e1043a 0x4a012c04f0089 0x138400280251c2a 0x1b8401988d90052))) (q (q (w 0x17640168177001e 0x25c00880d909d6 0x1604b804b129a 0xc9a007c0010089) (w 0x228a008c07700f2 0x144ca803d001e 0xb9a009c3c1001f 0x3c00980010012)) (q (w 0x41b1800e8003 0x3c0048417000a 0x99a000c0050026 0xf0c018802f0cb6) (w 0x2dcc3f6400f800a 0x84c6b085d9007e 0x960028adc8027 0xbfc1ca81091269))))) (q (q (q (q (w 0x2cc2017c2130b5e 0x9f2018c3cf0796 0x35340528659050e 0x39c01c80af0056) (w 0x32c2cd86d704ce 0xce0028083012a 0x1abc14387290019 0x196c2c4802b0d5a)) (q (w 0x1b5c04a859b0066 0xae3748388801b 0x20d450a82710025 0x1f4c3eb82c113c2) (w 0xac59886810f9e 0xbc10985af0c12 0x16bc18e802f0062 0x269a009c9ab12ce))) (q (q (w 0x176404d8025001a 0x400988c100ea 0x114016894d1366 0x3600085d912f6) (w 0x1a434a80230c1d 0x127412587c10a4e 0x2cc40ad8bdf0bd2 0x2b2c50a8a510196)) (q (w 0xe2c37a8783104e 0x217c430855d070a 0x259460e886310ba 0x16bc4e98503137a) (w 0x4e3708213021a 0x19142f280171035 0x8200bc5af16fe 0xc9c0ad80b30036)))) (q (q (q (w 0x5b456f84a70942 0x355c00b89a713ee 0x84c08689d312ce 0x16bc4cf8ce70106) (w 0x5e00288d90dc2 0x21fc19387f7134d 0x54260801b0c6a 0x2f7c2f285e90e9a)) (q (w 0x1e0c5658a1502b6 0x5c431885f10c2 0x2cc43d88789109e 0xf441e58da911b2) (w 0x26ac4b38013078e 0x1d40418213021a 0x16bc4cf8ce71182 0x31ca009c0050dc2))) (q (q (w 0x84c00980158396 0xb44a680010b5e 0x36a2009c00d008a 0xc9463589650c16) (w 0x84c275856901a2 0x259c4d5899f12f6 0x34009894d005a 0x1402280010b5e)) (q (w 0x2632000c04b012e 0x4004898f0542 0x60008995000a 0x7a004c097133d) (w 0x14004400d80ea 0x2dbc359800a800b 0x138404084450086 0x2e00880928013))))))) (q (q (q (q (q (w 0x11431a8009134d 0x40618001000a 0x262415080ce8013 0x2da004c0050012) (w 0x8e418680a700e2 0x28404e80a3000e 0xec30d800b0bfa 0x2a22003c4e10e66)) (q (w 0x230400389b30732 0x26cc2748b9e800f 0x1c000800f0032 0x23640bb85230002) (w 0x6a42ec4007929a 0x23644a6800712f6 0x2401680450096 0x186c0c78002800f))) (q (q (w 0x128425480d28007 0x15e42328d350e46 0x272c3b686fb0aca 0x1f3c3e887d513c2) (w 0x1b8403583030ea2 0x14a005c7b10732 0x28bc22b80110d52 0x740388829083e)) (q (w 0x3e03e80830146 0x38543ec8035004d 0x2a9405e870b10ae 0x89400785591916) (w 0xf3c1e5800b10fe 0x16c3f6400b878e 0x16dc32687d31762 0x2f6c4f683f30b7a)))) (q (q (q (w 0x143708009183a 0xe64086800b0732 0xc46089b30dc2 0x148c00284e1001a) (w 0x259c4d580450012 0x12c4a680c9005a 0x118a001c001000e 0x278420689bd1b72)) (q (w 0x1f3c3e8874f1392 0xfd408881030296 0x13ac1818b2d098a 0x1092005c5d90dc2) (w 0x2b2c5988bd702b6 0x218c42f838b0f06 0x1b8400a89bd183a 0x234608400d8bb2))) (q (q (w 0x3e06080c51c2a 0x4604583e503d1 0x684676842d1c29 0x387405e8047037e) (w 0x342d38011001e 0x259c4d5800b10fe 0x13ac014821d0192 0x12c4a685d902ee)) (q (w 0x60a000c00109c2 0x2d3c5eb400b9972 0x514661874d0832 0x330a006c4eb0296) (w 0x2e0058cbf00ca 0x2d8c3bd815b1985 0x16f469a8e47081a 0xf2c6d4800d0016))))) (q (w 0x1b8408684eb079e 0x400280090bb2 0x25ec2ec86e1021a 0x12c4a680c90006) (w 0x26ac4b3802d000e 0x25c0048005008a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h44 h52 h58 h59 h60 h63 h64 h91 h92 h100 h108 h120
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3713,(R u1 Z3 1),(R u1 Z3 1)⟩,Z787,Z1646,(R u121 Z2516 121)⟩,⟨⟨(R u100 Z183 100),Z3916,(R u100 Z183 100),(R u100 Z183 100)⟩,Z989,(R u37 Z1911 37),(R u120 Z2900 120)⟩,⟨⟨Z462,(R Z4011 u60 60),Z462,Z462⟩,Z1196,Z2112,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4125,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1493 85),Z2358,Z3437⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,Z810,(R u100 Z1750 100),(R u52 Z2604 52)⟩,⟨⟨Z293,Z3935,Z293,Z293⟩,(R u85 Z1061 85),(R u37 Z1961 37),(R u121 Z2933 121)⟩,⟨⟨Z491,Z4032,Z491,Z491⟩,(R u57 Z1242 57),(R Z2169 u108 108),Z3210⟩,⟨⟨Z650,Z4146,Z650,Z650⟩,Z1521,Z2377,Z3512⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3835,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R u1 Z847 1) 21),(R u100 Z1797 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z344,(R Z3958 u60 60),Z344,Z344⟩,(R u21 Z1085 21),Z2020,(R u121 Z2976 121)⟩,⟨⟨Z512,Z4069,Z512,Z512⟩,Z1339,(R u37 Z2287 37),Z3317⟩,⟨Z711,Z1548,(R u63 Z2402 63),Z3566⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,Z927,(R u37 Z1878 37),Z2797⟩,⟨⟨Z404,Z3983,Z404,Z404⟩,(R u21 Z1140 21),(R u120 (R u100 Z2054 100) 120),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u91 Z546 91),Z4089,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u92 (R u91 Z1429 91) 92),Z2335,Z3372⟩,⟨Z770,Z1587,Z2444,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,Z791,(R u37 (R u1 Z1672 1) 37),(R u52 Z2553 52)⟩,⟨⟨(R u100 Z187 100),Z3921,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u52 Z1002 52),(R u101 Z1932 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z470,Z4017,Z470,Z470⟩,(R u120 Z1215 120),(R Z2139 u44 44),Z3195⟩,⟨⟨(R u92 Z605 92),(R Z4130 u60 60),(R u92 Z605 92),(R u92 Z605 92)⟩,Z1503,Z2365,Z3447⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3787,(R u65 Z63 65),(R u65 Z63 65)⟩,Z814,(R u100 Z1754 100),Z2637⟩,⟨⟨Z300,Z3941,Z300,Z300⟩,(R u85 Z1066 85),(R u37 Z1974 37),(R u121 Z2937 121)⟩,⟨⟨Z497,Z4039,Z497,Z497⟩,(R u121 Z1271 121),(R (R Z2193 u44 44) u59 59),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z660,Z4152,Z660,Z660⟩,Z1532,Z2383,Z3519⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R u65 Z875 65) 85),(R u100 Z1801 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z352 u69 69),Z3966,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1106 85),(R u100 Z2042 100),(R u121 Z2980 121)⟩,⟨⟨Z519,Z4073,Z519,Z519⟩,(R u92 (R u91 Z1375 91) 92),(R u101 Z2307 101),Z3322⟩,⟨Z721,Z1556,Z2415,Z3602⟩⟩,⟨⟨⟨Z155,Z3897,Z155,Z155⟩,Z933,(R u101 Z1890 101),(R u63 Z2824 63)⟩,⟨⟨(R u1 Z411 1),Z3990,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1154,Z2064,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z551,(R Z4098 u60 60),Z551,Z551⟩,(R u92 Z1438 92),Z2341,Z3390⟩,⟨Z774,Z1606,(R (R Z2460 u44 44) u64 64),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,Z795,(R u101 (R u65 Z1703 65) 101),Z2577⟩,⟨⟨Z262,Z3926,Z262,Z262⟩,(R u92 Z1023 92),(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨⟨Z474,Z4023,Z474,Z474⟩,(R u120 Z1221 120),(R (R Z2143 u44 44) u58 58),Z3200⟩,⟨⟨Z619,Z4135,Z619,Z619⟩,Z1512,Z2369,Z3456⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,Z819,Z1758,(R Z2644 u116 116)⟩,⟨⟨(R Z323 u5 5),Z3947,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1076,(R u101 Z1995 101),(R u121 Z2941 121)⟩,⟨⟨Z502,Z4043,Z502,Z502⟩,Z1294,(R Z2218 u108 108),Z3303⟩,⟨⟨Z678,Z4159,Z678,Z678⟩,Z1540,Z2389,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,Z897,(R u100 Z1848 100),(R Z2776 u56 56)⟩,⟨⟨Z374,Z3972,Z374,Z374⟩,(R u85 Z1110 85),Z2046,(R u121 Z3028 121)⟩,⟨⟨(R Z533 u27 27),Z4081,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u92 (R u91 Z1421 91) 92),(R u101 Z2316 101),Z3328⟩,⟨Z736,(R u63 Z1563 63),(R Z2429 u127 127),Z3615⟩⟩,⟨⟨⟨Z173,Z3904,Z173,Z173⟩,Z946,(R u101 Z1898 101),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z437 65),Z3997,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1168 85),(R u57 Z2076 57),(R Z3155 u127 127)⟩,⟨⟨(R u91 Z557 91),Z4115,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u21 Z1455 21),Z2345,Z3399⟩,⟨Z778,(R (R Z1628 u28 28) u64 64),Z2477,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3756,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z805,Z1732,(R Z2591 u116 116)⟩,⟨⟨Z287,Z3931,Z287,Z287⟩,(R u21 Z1052 21),Z1957,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z478,Z4027,Z478,Z478⟩,(R u120 Z1227 120),(R Z2165 u108 108),Z3206⟩,⟨⟨(R Z643 u5 5),Z4141,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1516,Z2373,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,Z824,Z1783,(R (R (R u52 (R Z2672 u36 36) 52) u56 56) u60 60)⟩,⟨⟨Z333,Z3953,Z333,Z333⟩,(R u21 Z1080 21),(R u101 Z1999 101),(R u121 Z2945 121)⟩,⟨⟨Z506,Z4048,Z506,Z506⟩,(R (R Z1312 u28 28) u58 58),Z2222,(R u120 Z3307 120)⟩,⟨Z697,Z1544,Z2395,Z3557⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,Z908,(R (R u100 Z1867 100) u116 116),(R u120 Z2793 120)⟩,⟨⟨Z400,(R Z3978 u60 60),Z400,Z400⟩,Z1129,(R u100 Z2050 100),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z542,Z4085,Z542,Z542⟩,(R u92 (R u91 Z1425 91) 92),Z2329,Z3339⟩,⟨Z754,(R u91 Z1580 91),(R Z2434 u127 127),Z3619⟩⟩,⟨⟨⟨Z178,Z3910,Z178,Z178⟩,(R u91 Z979 91),(R u37 Z1907 37),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z450 65),Z4002,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1182,(R u121 Z2100 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z566,Z4119,Z566,Z566⟩,(R u85 Z1481 85),Z2349,Z3432⟩,⟨Z782,(R u92 Z1637 92),Z2485,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3715,(R u1 Z7 1),(R u1 Z7 1)⟩,Z788,(R u92 Z1649 92),Z2537⟩,⟨⟨Z184,Z3918,Z184,Z184⟩,Z992,(R u37 Z1912 37),(R u120 Z2905 120)⟩,⟨⟨Z463,(R Z4012 u60 60),Z463,Z463⟩,Z1199,Z2117,Z3186⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4126,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1496,Z2359,Z3439⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,Z811,(R u100 Z1751 100),Z2606⟩,⟨⟨(R Z295 u69 69),(R Z3937 u60 60),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1062 85),(R u37 Z1962 37),(R u121 Z2934 121)⟩,⟨⟨Z492,Z4035,Z492,Z492⟩,(R u57 Z1245 57),Z2170,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z651,Z4148,Z651,Z651⟩,Z1525,Z2379,Z3514⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3840,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R u1 Z849 1) 21),(R u100 Z1798 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z346,Z3959,Z346,Z346⟩,(R u85 Z1103 85),Z2026,(R u121 Z2977 121)⟩,⟨⟨Z513,Z4070,Z513,Z513⟩,(R u92 (R u91 Z1369 91) 92),(R u37 Z2291 37),Z3318⟩,⟨Z718,Z1549,Z2409,Z3569⟩⟩,⟨⟨⟨Z146,Z3886,Z146,Z146⟩,Z929,(R u37 Z1879 37),Z2804⟩,⟨⟨Z405,Z3984,Z405,Z405⟩,(R u21 Z1143 21),(R u100 Z2055 100),(R u57 Z3111 57)⟩,⟨⟨Z547,Z4090,Z547,Z547⟩,(R u92 (R u91 Z1430 91) 92),Z2336,Z3380⟩,⟨Z771,(R u91 Z1591 91),(R (R Z2456 u44 44) u64 64),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,Z792,(R u37 (R u1 Z1677 1) 37),(R u52 Z2554 52)⟩,⟨⟨Z188,Z3922,Z188,Z188⟩,(R u52 Z1008 52),(R u101 Z1933 101),(R u120 Z2909 120)⟩,⟨⟨Z471,Z4019,Z471,Z471⟩,(R u120 Z1217 120),(R (R Z2140 u44 44) u58 58),Z3196⟩,⟨⟨(R u92 Z608 92),Z4131,(R u92 Z608 92),(R u92 Z608 92)⟩,Z1504,Z2366,Z3449⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R u65 Z64 65),(R u65 Z64 65)⟩,Z816,Z1755,Z2639⟩,⟨⟨Z305,Z3943,Z305,Z305⟩,(R u85 Z1068 85),(R u101 Z1985 101),(R u121 Z2938 121)⟩,⟨⟨Z498,Z4040,Z498,Z498⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2194 u44 44) u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R Z669 u69 69),(R Z4156 u60 60),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1533,(R u63 Z2385 63),Z3521⟩⟩,⟨⟨⟨Z113,Z3868,Z113,Z113⟩,Z883,Z1808,Z2753⟩,⟨⟨Z365,Z3967,Z365,Z365⟩,(R u85 Z1107 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z2981 121)⟩,⟨⟨Z521,Z4074,Z521,Z521⟩,(R u92 (R u91 Z1377 91) 92),(R u101 Z2310 101),Z3323⟩,⟨Z722,(R u63 Z1557 63),Z2417,Z3608⟩⟩,⟨⟨⟨Z158,Z3900,Z158,Z158⟩,Z936,(R u101 Z1891 101),(R u63 Z2826 63)⟩,⟨⟨(R u1 Z417 1),Z3992,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1156 85),(R u57 Z2067 57),(R u121 Z3137 121)⟩,⟨⟨(R u91 Z554 91),Z4099,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u92 Z1440 92),Z2342,Z3394⟩,⟨Z775,Z1608,(R (R Z2461 u44 44) u64 64),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,Z796,(R u101 (R u65 Z1704 65) 101),(R Z2588 u116 116)⟩,⟨⟨(R Z270 u5 5),Z3927,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1027,(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨⟨Z475,Z4024,Z475,Z475⟩,(R u120 Z1223 120),Z2148,Z3201⟩,⟨⟨Z621,Z4136,Z621,Z621⟩,Z1513,Z2370,Z3458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,Z821,Z1763,(R Z2645 u116 116)⟩,⟨⟨(R Z326 u5 5),Z3950,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1077 21),(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨⟨Z503,Z4044,Z503,Z503⟩,(R Z1309 u28 28),(R Z2219 u108 108),(R u120 Z3304 120)⟩,⟨⟨Z691,(R Z4165 u60 60),Z691,Z691⟩,Z1541,(R u63 Z2390 63),Z3536⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,Z898,(R u100 Z1851 100),(R u120 Z2790 120)⟩,⟨⟨Z378,Z3973,Z378,Z378⟩,(R u85 Z1111 85),(R u120 Z2047 120),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z538 u27 27),Z4082,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u92 (R u91 Z1422 91) 92),(R u101 Z2317 101),Z3331⟩,⟨Z747,(R u63 Z1569 63),(R Z2431 u127 127),Z3616⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3907,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u91 Z967 91),(R u101 (R Z1904 u69 69) 101),(R u120 Z2842 120)⟩,⟨⟨(R u65 Z440 65),Z3998,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1169 85),(R u57 Z2080 57),Z3158⟩,⟨⟨(R u91 Z558 91),Z4116,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u21 Z1458 21),Z2346,Z3424⟩,⟨Z779,(R (R Z1629 u28 28) u64 64),(R Z2482 u108 108),Z3670⟩⟩⟩,⟨⟨⟨⟨Z35,Z3758,Z35,Z35⟩,Z806,(R Z1734 u36 36),(R Z2593 u116 116)⟩,⟨⟨Z288,Z3932,Z288,Z288⟩,(R u21 Z1057 21),Z1958,(R u121 Z2930 121)⟩,⟨⟨Z479,Z4028,Z479,Z479⟩,(R u120 Z1228 120),(R Z2166 u108 108),Z3207⟩,⟨⟨Z645,Z4142,Z645,Z645⟩,Z1517,Z2374,Z3508⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,Z829,Z1785,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z334,Z3954,Z334,Z334⟩,(R u21 Z1082 21),(R u101 Z2000 101),(R u121 Z2973 121)⟩,⟨⟨Z507,Z4065,Z507,Z507⟩,(R (R Z1314 u28 28) u58 58),Z2276,(R u120 Z3308 120)⟩,⟨Z704,Z1545,(R u63 Z2398 63),Z3560⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,Z922,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2794 120)⟩,⟨⟨Z401,Z3979,Z401,Z401⟩,(R u21 Z1131 21),(R u120 Z2051 120),(R u92 Z3091 92)⟩,⟨⟨Z543,Z4086,Z543,Z543⟩,(R u92 (R u91 Z1426 91) 92),Z2330,Z3340⟩,⟨Z757,Z1582,Z2435,Z3620⟩⟩,⟨⟨⟨Z179,Z3911,Z179,Z179⟩,(R u91 Z980 91),(R u37 Z1908 37),(R u120 Z2893 120)⟩,⟨⟨Z455,Z4004,Z455,Z455⟩,Z1187,(R u121 Z2102 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z567,(R Z4121 u60 60),Z567,Z567⟩,(R u85 Z1487 85),Z2353,Z3433⟩,⟨Z783,(R u92 Z1643 92),(R Z2486 u108 108),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z789,Z1656,Z2541⟩,⟨⟨(R u100 Z185 100),Z3919,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u52 Z996 52),(R u37 Z1913 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z465,Z4013,Z465,Z465⟩,(R Z1205 u56 56),Z2135,Z3187⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4127,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1500,Z2361,Z3445⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,Z812,(R u100 Z1752 100),(R Z2620 u59 59)⟩,⟨⟨(R Z297 u69 69),Z3938,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1064 85),(R u37 Z1969 37),(R u121 Z2935 121)⟩,⟨⟨Z495,Z4036,Z495,Z495⟩,(R Z1256 u27 27),Z2188,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z654,Z4149,Z654,Z654⟩,Z1529,Z2380,Z3515⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 (R u65 Z862 65) 85),(R u100 Z1799 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z347 u69 69),Z3963,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1104 85),(R (R Z2032 u36 36) u56 56),(R u121 Z2978 121)⟩,⟨⟨Z516,Z4071,Z516,Z516⟩,(R u92 (R u91 Z1372 91) 92),Z2299,Z3319⟩,⟨Z719,Z1552,Z2412,Z3570⟩⟩,⟨⟨⟨Z149,Z3895,Z149,Z149⟩,Z930,(R u37 (R Z1888 u5 5) 37),Z2806⟩,⟨⟨Z406,Z3987,Z406,Z406⟩,(R u21 Z1144 21),(R u120 (R u100 Z2056 100) 120),(R u57 Z3112 57)⟩,⟨⟨(R u91 Z548 91),Z4093,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u92 Z1434 92),Z2339,Z3384⟩,⟨Z772,(R u91 Z1596 91),(R (R Z2458 u44 44) u64 64),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,Z793,(R u101 (R u65 Z1692 65) 101),(R u52 Z2557 52)⟩,⟨⟨Z258,Z3923,Z258,Z258⟩,(R Z1010 u28 28),(R u101 Z1934 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z472,Z4020,Z472,Z472⟩,(R u120 Z1218 120),(R (R Z2141 u44 44) u58 58),Z3197⟩,⟨⟨(R Z613 u108 108),Z4133,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1507,Z2367,Z3452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,Z817,Z1756,(R Z2641 u116 116)⟩,⟨⟨Z308,Z3944,Z308,Z308⟩,(R u85 Z1069 85),(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨⟨Z500,Z4041,Z500,Z500⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2195 u44 44) u59 59),(R u120 Z3301 120)⟩,⟨⟨(R Z670 u69 69),(R Z4157 u60 60),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1536,Z2387,Z3522⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,Z894,Z1811,Z2770⟩,⟨⟨Z371,Z3970,Z371,Z371⟩,(R u85 Z1108 85),(R u100 Z2044 100),(R u121 Z2982 121)⟩,⟨⟨Z525,(R Z4076 u60 60),Z525,Z525⟩,(R u91 Z1384 91),(R u101 Z2311 101),Z3325⟩,⟨Z723,Z1561,Z2421,Z3613⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3901,(R Z164 u36 36),(R Z164 u36 36)⟩,Z942,(R u101 Z1894 101),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z421 1),Z3995,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1159 85),(R u57 Z2070 57),(R u121 Z3138 121)⟩,⟨⟨(R u91 Z555 91),Z4100,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u92 Z1446 92),Z2343,Z3395⟩,⟨Z776,Z1609,Z2470,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,Z797,Z1712,(R Z2589 u116 116)⟩,⟨⟨(R Z272 u5 5),Z3929,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u92 Z1029 92),(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨⟨Z476,Z4025,Z476,Z476⟩,(R u120 Z1224 120),Z2161,Z3202⟩,⟨⟨Z622,(R Z4138 u60 60),Z622,Z622⟩,Z1514,Z2371,Z3460⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R u65 Z69 65),(R u65 Z69 65)⟩,Z822,Z1765,(R u52 Z2651 52)⟩,⟨⟨Z331,Z3951,Z331,Z331⟩,(R u21 Z1078 21),(R u101 Z1997 101),(R u121 Z2943 121)⟩,⟨⟨Z504,Z4045,Z504,Z504⟩,(R (R Z1310 u28 28) u58 58),(R Z2220 u108 108),(R u120 Z3305 120)⟩,⟨Z693,Z1542,(R u63 Z2392 63),Z3545⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,Z901,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u120 Z2791 120)⟩,⟨⟨Z379,Z3974,Z379,Z379⟩,(R u85 Z1112 85),(R u100 Z2048 100),(R u121 Z3039 121)⟩,⟨⟨Z539,Z4083,Z539,Z539⟩,(R u92 (R u91 Z1423 91) 92),(R u101 Z2320 101),Z3333⟩,⟨Z748,(R u63 Z1573 63),(R Z2432 u127 127),Z3617⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3908,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u91 Z970 91),Z1905,(R Z2858 u127 127)⟩,⟨⟨(R u65 Z441 65),Z3999,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1170 85),(R u121 Z2093 121),Z3178⟩,⟨⟨Z560,Z4117,Z560,Z560⟩,(R u21 Z1461 21),Z2347,Z3427⟩,⟨Z780,(R (R Z1631 u28 28) u64 64),(R Z2483 u108 108),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,Z807,(R Z1735 u36 36),Z2594⟩,⟨⟨Z290,Z3933,Z290,Z290⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),(R u121 Z2931 121)⟩,⟨⟨Z486,Z4029,Z486,Z486⟩,Z1229,(R Z2167 u108 108),Z3208⟩,⟨⟨Z647,Z4143,Z647,Z647⟩,Z1518,Z2375,Z3509⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,Z830,(R Z1788 u36 36),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z335,Z3955,Z335,Z335⟩,(R u21 Z1083 21),Z2009,(R u121 Z2974 121)⟩,⟨⟨Z508,Z4066,Z508,Z508⟩,(R u92 Z1325 92),(R u37 Z2278 37),(R u120 Z3310 120)⟩,⟨Z705,Z1546,(R u63 Z2399 63),Z3563⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,Z924,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 Z2795 120)⟩,⟨⟨Z402,Z3981,Z402,Z402⟩,(R u21 Z1132 21),Z2052,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u91 Z544 91),Z4087,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u92 (R u91 Z1427 91) 92),Z2332,Z3341⟩,⟨Z763,(R u91 Z1584 91),Z2437,Z3632⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3912,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u91 Z982 91),(R u37 Z1909 37),(R u120 Z2894 120)⟩,⟨⟨Z459,Z4007,Z459,Z459⟩,Z1190,(R u121 Z2106 121),(R Z3182 u64 64)⟩,⟨⟨(R Z586 u28 28),Z4122,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u85 Z1488 85),Z2354,Z3434⟩,⟨Z784,(R u92 Z1644 92),(R Z2487 u108 108),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,Z790,(R u37 (R u1 Z1666 1) 37),Z2547⟩,⟨⟨(R u100 Z186 100),Z3920,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1001,(R u37 Z1915 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z469,Z4014,Z469,Z469⟩,(R Z1206 u56 56),(R (R Z2138 u44 44) u58 58),Z3192⟩,⟨⟨(R u92 Z603 92),Z4128,(R u92 Z603 92),(R u92 Z603 92)⟩,Z1501,Z2362,Z3446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R u65 Z62 65),(R u65 Z62 65)⟩,Z813,(R u100 Z1753 100),Z2636⟩,⟨⟨(R Z298 u69 69),Z3940,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1065 85),(R u37 Z1970 37),(R u121 Z2936 121)⟩,⟨⟨Z496,Z4037,Z496,Z496⟩,(R u121 (R u91 Z1265 91) 121),(R (R Z2191 u44 44) u59 59),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z656,(R Z4151 u60 60),Z656,Z656⟩,Z1530,Z2382,Z3517⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R u65 Z868 65) 85),(R u100 Z1800 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z349 u69 69),Z3964,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1105 85),(R (R Z2034 u36 36) u56 56),(R u121 Z2979 121)⟩,⟨⟨Z517,Z4072,Z517,Z517⟩,(R u92 (R u91 Z1374 91) 92),(R u101 Z2304 101),Z3321⟩,⟨Z720,Z1553,Z2413,Z3598⟩⟩,⟨⟨⟨Z152,Z3896,Z152,Z152⟩,Z932,(R u101 Z1889 101),(R u63 Z2823 63)⟩,⟨⟨(R u1 Z408 1),Z3988,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1145 21),(R u120 Z2057 120),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u91 Z550 91),(R Z4097 u60 60),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u92 Z1436 92),Z2340,Z3385⟩,⟨Z773,(R Z1603 u127 127),(R Z2459 u64 64),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,Z794,(R u101 (R u65 Z1698 65) 101),(R Z2566 u58 58)⟩,⟨⟨Z261,Z3925,Z261,Z261⟩,(R u92 Z1017 92),(R u101 Z1936 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z473,Z4021,Z473,Z473⟩,Z1220,(R Z2142 u58 58),Z3198⟩,⟨⟨Z618,Z4134,Z618,Z618⟩,Z1511,Z2368,Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R u65 Z66 65),(R u65 Z66 65)⟩,Z818,Z1757,(R Z2642 u116 116)⟩,⟨⟨(R Z322 u5 5),Z3946,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨⟨Z501,Z4042,Z501,Z501⟩,Z1288,(R Z2217 u108 108),Z3302⟩,⟨⟨Z671,Z4158,Z671,Z671⟩,Z1539,(R u63 Z2388 63),Z3524⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,Z896,Z1817,Z2771⟩,⟨⟨Z372,Z3971,Z372,Z372⟩,(R u85 Z1109 85),(R u120 Z2045 120),(R u121 Z3027 121)⟩,⟨⟨Z530,Z4077,Z530,Z530⟩,(R u91 Z1393 91),(R u101 Z2313 101),Z3327⟩,⟨Z724,(R u63 Z1562 63),Z2426,Z3614⟩⟩,⟨⟨⟨Z172,Z3903,Z172,Z172⟩,Z943,(R u101 Z1895 101),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z434 65),Z3996,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1167 85),(R u57 Z2074 57),(R u121 Z3150 121)⟩,⟨⟨Z556,Z4114,Z556,Z556⟩,(R u21 Z1449 21),Z2344,Z3397⟩,⟨Z777,(R Z1627 u28 28),Z2475,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3749,(R u65 Z32 65),(R u65 Z32 65)⟩,Z804,Z1729,(R Z2590 u116 116)⟩,⟨⟨Z284,Z3930,Z284,Z284⟩,(R u21 Z1044 21),(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨Z477,Z4026,Z477,Z477⟩,(R u120 Z1226 120),(R Z2164 u108 108),Z3205⟩,⟨⟨(R Z639 u5 5),Z4139,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1515,Z2372,Z3467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R u65 Z70 65),(R u65 Z70 65)⟩,Z823,Z1782,(R (R (R u52 (R Z2668 u36 36) 52) u56 56) u60 60)⟩,⟨⟨Z332,Z3952,Z332,Z332⟩,(R u21 Z1079 21),(R u101 Z1998 101),(R u121 Z2944 121)⟩,⟨⟨Z505,(R Z4047 u60 60),Z505,Z505⟩,(R (R Z1311 u28 28) u58 58),(R Z2221 u108 108),Z3306⟩,⟨Z694,Z1543,(R u63 Z2394 63),Z3546⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,Z903,(R (R u100 Z1866 100) u108 108),(R u120 Z2792 120)⟩,⟨⟨Z396,Z3975,Z396,Z396⟩,Z1128,(R u120 (R u100 Z2049 100) 120),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z541 91),Z4084,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u92 (R u91 Z1424 91) 92),Z2325,Z3337⟩,⟨Z749,(R Z1574 u27 27),(R Z2433 u127 127),Z3618⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3909,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u91 Z971 91),(R u37 Z1906 37),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z446 65),Z4000,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1171 85),(R u121 Z2096 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z565,Z4118,Z565,Z565⟩,(R u85 Z1475 85),Z2348,Z3430⟩,⟨Z781,(R (R Z1632 u28 28) u64 64),(R Z2484 u108 108),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,Z808,(R u100 Z1749 100),(R u52 Z2600 52)⟩,⟨⟨Z291,Z3934,Z291,Z291⟩,(R u85 Z1060 85),(R u37 Z1960 37),(R u121 Z2932 121)⟩,⟨⟨Z489,(R Z4031 u60 60),Z489,Z489⟩,Z1235,Z2168,Z3209⟩,⟨⟨Z648,(R Z4145 u60 60),Z648,Z648⟩,Z1519,Z2376,Z3510⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3833,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 (R u1 Z836 1) 21),(R u100 Z1796 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z343,Z3956,Z343,Z343⟩,(R u21 Z1084 21),Z2011,(R u121 Z2975 121)⟩,⟨⟨Z511,Z4068,Z511,Z511⟩,(R u92 Z1328 92),(R u37 Z2285 37),(R Z3313 u127 127)⟩,⟨Z706,Z1547,(R u63 Z2401 63),Z3564⟩⟩,⟨⟨⟨Z139,Z3883,Z139,Z139⟩,Z925,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2796⟩,⟨⟨Z403,Z3982,Z403,Z403⟩,(R u21 Z1133 21),(R u120 Z2053 120),Z3105⟩,⟨⟨Z545,Z4088,Z545,Z545⟩,(R u92 (R u91 Z1428 91) 92),Z2333,Z3351⟩,⟨Z764,(R u91 Z1585 91),Z2439,Z3635⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z3915 u60 60),(R u100 Z182 100),(R u100 Z182 100)⟩,Z985,(R u37 Z1910 37),(R u120 Z2899 120)⟩,⟨⟨Z460,Z4008,Z460,Z460⟩,Z1193,(R u121 Z2109 121),(R Z3183 u58 58)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4124,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u85 Z1490 85),Z2356,Z3436⟩,⟨Z785,(R u92 Z1645 92),(R u57 Z2490 57),Z3710⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
